#!/usr/bin/env python3
"""gate_lean_build -- the Lean proofs, built and audited in CI (Wilson 11-12, approved).

  1. `lake build` in lean/JLane exits 0
  1b. `lake build replay` exits 0 -- the replay executable (Replay.lean, CI ln1's `lake exe
     replay`), which the default target does not build: from 015df45 (11-13) to c9cef14 it did not
     compile (Engine.npf unset) while this gate stayed green (found by ln1, 11-23)
  2. no `sorry` token in lean/JLane/JLane/*.lean outside comments
  3. no `axiom` declaration in those sources
  4. `#print axioms` for every theorem in KEY (the published results) -- run through
     `lake env lean` on a generated file, because a CACHED `lake build` prints no axiom lines
     and their absence would read as a pass. Every KEY theorem must REPORT (presence, not
     absence), and its axioms must be a subset of ALLOWED.
  5. the proof's constants: every Lean value in CONSTS (Params.lean) is EVALUATED in the same
     generated file and must equal model/proof_constants.load() on the tree's
     proof_constants.json -- the primitives stored there, the derivations computed by the
     loader. One source: a JSON edit the proofs were not rebuilt for turns this red.
  6. the premise lists (Wilson 11-19, the registry's premise check): for every run-level
     theorem in PREMISES, the Prop binders of its REAL signature (read in the same generated
     file by a MetaM walk of the constant's type, no parsing of source text) must be exactly
     the binders PREMISES lists for it -- an unlisted premise and a listed binder the signature
     lacks both turn this red. A Pi-shaped conclusion's unnamed arrows are counted, not named:
     each spec declares `anon` and the count must match exactly (11-22). gate_lane_cert check 13 compares each READY_RULES rule's
     `applies` against its theorem's "applies" names here; the "contract" names form the
     run-level contract list, each to be mapped to its RTL contract and must-fire (next step).
ALLOWED = {propext, Quot.sound}. Classical.choice is NOT allowed: the build does not depend on
it today (11-12, measured), and admitting it needs a ruling with its reason.

MUST-FIRES, on a temporary copy of the tree:
  M_LEAN_SORRY   a theorem proved by `sorry` appended to SelfTimed.lean   -> check 2 red
  M_LEAN_AXIOM   an axiom, and a KEY-listed theorem that uses it           -> checks 3 and 4 red
  M_LEAN_CONST   proof_constants.json's pending_slack moved by one          -> check 5 red
  M_LEAN_PREMISE_UNLISTED  an extra hypothesis `hplant` planted in ready_pc1_plain_BK's
                 signature (the proof still builds)                         -> check 6 red
  M_LEAN_EDGE_BUFFERED  BufEng's buffered word never loads and the buffer never clears: the edge
                 word left in the buffer (Wilson 11-22, K3's buffer clause; EdgeBuf rests on
                 WfB.bh and OrdB.o3, which no longer build)                 -> check 1 red
  M_LEAN_SWAP_ALWAYS  SwapRen's RTL step flips the select at every retiring writeback (the
                 no-swap ignored): sim_step no longer builds              -> check 1 red
  M_LEAN_K6_UNTAGGED  EngBK.ftk6 ignores the spare's tag (no swap with an untagged word in the
                 spare): K6Wf.hf6_step no longer builds                    -> check 1 red
  M_LEAN_K6_SURV_INDEX  stepBK6 without K5's survive relabel (the surviving fetch keeps its
                 old index): K6Ord no longer builds (z_psq, the relabel o4_step's survive case
                 uses; checked 11-24)                                         -> check 1 red
  M_LEAN_K6_NOARM  the armed run on K6's placement never arms (stepBT6's arming dropped): a
                 no-swap window lane unarmed: K6Spec.stepBT6_quiet breaks first; with it stubbed,
                 K6Arm (stepBT6_armed, under armB_step) -- checked 11-24   -> check 1 red
  M_LEAN_REPLAY  Replay.lean's toEngine without its `npf` field (the 015df45 break)
                                                                            -> check 1b red
All six are judged by the same `judge` as the clean arm (gate_meta's stub on it turns the gate
red). The other direction (a listed binder the signature lacks) is shown red on the clean
build's binders with a stale name added to a copy of PREMISES (no rebuild); likewise every
declared `anon` count moved by one must be caught (11-22).

POSITIVE TOKEN: `GATE lean-build: PASSED`.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEAN = os.path.join(ROOT, "lean", "JLane")
ALLOWED = {"propext", "Quot.sound"}
#: the published results: what the README / notes claim was proved (SPEC, not a measurement)
KEY = ("dstar", "dstar29", "dstar39", "dstar39_v2", "dstar39_st", "dstar39_hold",
       "hold_window", "runH_nohold", "runH_coinc", "step2_proj", "step2_proj_st",
       "run2_proj_st", "holdCycles_meets",
       "lemmaA_usb", "wb_bound_usb", "dstar_usb", "dstar_usb_rean", "dstar_usb_st",
       "retSpaced2", "retSpaced_of_pairs", "dstar_usb_pairs", "usb_wins", "usb_j2",
       "usb_nostall", "usb_j2_nb", "usb_br1_window",
       "npf_unlock", "pending_bound_optA", "head_valid_optA", "head_late_optA",
       "step2_proj_br", "run2_proj_br", "brP_wn", "head_late_br",
       "pending_bound_gap", "head_late_gap",
       "step3_proj", "arm_step", "run3_proj", "arm_release", "head_late_arm",
       "lemmaA_s", "wb_bound_win", "cnt_sparse_g", "wb_close", "j_interim_D",
       "hsep_words", "hrel_words", "wb_close_arm", "cnt_wb_shift", "wb_close_span",
       "prio_resp", "ts_chain", "rd_eq", "stall_free_bprime", "lemmaA_b",
       "hpri_b", "prio_resp_edf", "br1_empty", "head_valid_no_ret",
       "halfEdge_ok", "arm_release_half",
       "runH_coinc_st", "dstar39_hold_st",
       "stepF_noflush", "stepF_fill", "stepF_kill_set",
       "struct_stepF", "killInv_step", "runF_seg",
       "invF_step", "headFirst_stepF", "restart_hit", "flush_head_refill", "lemmaA_n",
       "relT_step", "step3T_proj", "invT_step", "run3T_proj", "arm_release_T", "disarm_noDec",
       "wb_bound_win_n", "lemmaA_nF", "wb_bound_winF",
       "hit_head", "head_of_hits", "flush_head_late",
       "invF_run3T", "wb_bound_T", "flush_head_late_T",
       "winq_step", "liveFl_noflush",
       "winq2_eq", "winq3_view", "winqT_view", "relT_le_of_ready",
       "branch_ld_D", "branch_j_interim",
       "br1_once", "br1_count", "head_valid_nonbranch",
       "first_stable", "arm_release_bus", "arm_release_T_bus",
       "ord_wbDly", "ord_release", "ord_late_free",
       "cnt_mono_run", "wb_bound_edf", "cnt_le_sum5", "wb_close_edf",
       # RespEdfLe (edf_hfree, 11-23): hfree at or before the release (gap >= L + R + 2)
       "lemA_run_n0", "lemmaA_n0", "wb_bound_edf_le", "wb_close_edf_le",
       # GridPack (edf_hfree, uart_tx_busy piece 1): hM from the release grid
       "decListR_len", "mem_decListR", "dec_spacing", "grid_inj", "pair_decListR", "grid_run",
       "hM_grid",
       # MixedClose (uart_tx_busy piece 2): the closure with one lane on the grid bound
       "wb_close_mixed",
       "arm_release_ge", "arm_rd", "cap_zc", "cap_hn",
       # Slot.lean (Wilson 11-16): the guaranteed slot below USB receive
       "struct_stepS", "chargeS_le", "chargeS_own", "port_wait_boundS", "slot_waitS",
       "slot_once", "usb_once_S", "cntS_once", "slot_count", "usb_count", "slot_wait_bound",
       "usbSum_eq_cnt",
       # P1b from the fill (Wilson 11-16): both requester variants and their margins
       "p1b_capture", "p1b_direct", "p1b_margin_scan", "p1b_margin_direct",
       # Buf.lean (Wilson 11-16): the depth-2 buffer, always two fetches per ARM
       "two_fetch_scan", "two_fetch_direct", "buf_load", "buf_load_margin",
       "p1b2_margin_arm_scan", "p1b2_margin_arm_direct", "p1b2_margin_plain_scan",
       "p1b2_margin_plain_direct", "p1b2_margin_timeout_scan", "p1b2_margin_timeout_direct",
       # HeadS.lean (Wilson 11-16, carry-through C1): the head-valid chain on the slot run
       "spareFill_stepS", "wf_runS", "owed_runS", "head_valid_of_countsS", "pending_boundS",
       "head_valid_when_readyS",
       # BufEng.lean (Wilson 11-17, carry-through C2): the buffer in the engine, cycle-exact
       "wfB_run", "held_run", "head_valid_of_countsB", "port_wait_boundB", "pending_boundB",
       "head_valid_when_readyB", "empty_cycle_after_ret", "empty_cycle_disp", "empty_cycle_load",
       "mask_buf_next", "mask_flight_next", "ordB_run", "order_kept", "issue_index",
       "nr_held_run", "slot_countB", "slot_count_two",
       # FlushKeep.lean (Wilson 11-17, K1): the edge word survives the flush
       "edge_survives_flush", "flush_keeps_only_edge", "flush_buf_empty", "flush_drops_timeout",
       "flush_empty_of_absent", "flush_keep_slot", "stepBK_other", "edge_capture_by_edge",
       "edge_capture_by_edge_direct", "edge_valid_by_release", "ft_edge_margin_scan",
       "ft_edge_margin_direct", "ft_edge_cap_before_edge_direct",
       # FlushKill.lean (Wilson 11-17, K2a): BufEng's invariant across the keep-flush, with K5
       "wfBK_step", "wfBK_run", "wfBK_init", "stepBKK_noflush", "edge_survives_flushK",
       "flushK_keeps_only_edge", "flushK_buf_empty", "kill_files_nothing",
       # FlushHeld.lean (Wilson 11-17, K2b): the buffered armed view; held at the edge
       "heldB_step", "armed_step", "armInvB_step", "flushOk_hit", "edge_held_at_edge",
       "ft_edge_at_release", "edge_held_armed", "ft_edge_at_release_armed",
       # ContendB.lean (Wilson 11-17, C3): the slot under contention, FCFS by capture
       "slot_wait_fcfs", "oldSum_split", "slot_wait_fcfs_two", "slot_wait_fcfs_ret",
       "contend_margin", "contend_per_lane_val",
       # RespWinB.lean (Wilson 11-18, slot_on_composition part A): the window bound on the
       # buffered engine with flushes and kill; A2 for a lane flushed at its own edges
       "stepBKK_ts_y", "ts_ge_startBK", "lemmaA_nBK", "wb_bound_winBK", "wb_bound_winBK_fl",
       # RespWinB.lean (K4, agent 1 11-22): ts = the edge cycle at a flush; the release EngBK.rel
       # (ts + 1 while the ghost reb is set, sticky through zero-delay writebacks) and its laws
       "stepBKK_reb_y", "rel_flush_stepBK", "rel_step_leBK", "rel_wb_stepBK", "rel_flat_stepBK",
       "rel_mono_winBK", "reb_lt_stepBK", "reb_lt_runBK", "rel_le_now",
       # NpfB.lean (Wilson 11-18, slot_on_composition step 1): the no-prefetch hold on runB
       "held_le_one", "want_frozenB", "npf_holdB", "npf_unlockB",
       # GapRunB.lean (Wilson 11-18, slot_on_composition step 2): GapRun on runB, hZC charging
       "ts_monoB", "ts_gapB", "rdB_eq", "pb_defer_gB", "pending_bound_gapB", "head_late_gapB",
       # TrajB.lean (Wilson 11-18, slot_on_composition step 3a): the buffered engine as lane y
       # sees it, along any trajectory that agrees with stepB for y (the flush as a restart)
       "now_T", "ts_monoT", "port_waitT", "window_leT", "window_le_19T", "held_runT",
       "head_valid_of_countsT", "npf_holdT", "npf_unlockT",
       # GapRunT.lean (Wilson 11-18, step 3b): GapRun along a trajectory from 2 words or from
       # the restart's 1 (the start's refill timed from the start cycle); GapRunB's two
       # theorems are its instances along runB (trajY_runB, cntT_runB, chargeSumT_runB)
       "rdT_eq", "ts_gapT", "pb_defer_gT", "pending_startT", "pending_bound_gapT",
       "head_late_gapT", "trajY_runB", "cntT_runB", "chargeSumT_runB",
       # RestartB.lean (Wilson 11-18, step 3c): runBK between y's flushes is a trajectory
       "agree_stepBKK", "trajY_runBK", "wfB_runBK",
       # RestartB.lean (step 3c part 2): at f + 3 the flushed lane holds exactly its edge word
       "frozen_stepBKK", "restart_three", "restart_runBK", "restart_rel_runBK",
       # RestartB.lean: a killed capture for y needs a flush of y one or two cycles before, so a
       # stretch with y unflushed (from two cycles back) is a trajectory
       "kill_prov", "kill_prov_runBK", "trajY_runBK_noflush",
       # SlotReadyB.lean (step 4, R1): slot readiness on the buffered engine along a trajectory --
       # the run-level link behind READY_RULES (counting core, port, FCFS wait, issue in the wait)
       "held_of_head", "held_of_ret", "ready_of_capture_T", "slot_issue_cap_T", "slot_wait_T",
       "slot_issue_within_T", "slot_ready_T",
       # SlotReadyB.lean (R2): READY_RULES pc1_plain on the buffered engine (p1b_margin_scan cited)
       "wb_after_empty_T", "ready_pc1_plain_T",
       # SlotReadyB.lean (R2b): the second fetch, READY_RULES pc2_plain / pc2_arm
       # (p1b2_margin_plain_scan / p1b2_margin_arm_scan cited)
       "head_of_counts_T", "cnt_three_hits", "slot_two_fetch_T", "ready_pc2_plain_T",
       "disp_pick_T", "ready_pc2_arm_T",
       # SlotReadyB.lean (Wilson 11-19): the no-prefetch bridge behind READY_RULES pc1_not_npf
       "npf_no_slot", "npf_no_issue_T",
       # ComposeB.lean (Wilson 11-19, composition L1): the run cut at y's last flush -- the
       # restart window f+1 / f+2, and the stretch from f+3 as a well-formed trajectory
       "last_true", "flush_cut", "restart_head_12", "restart_head_runBK", "stretch_after_flush",
       # ComposeB.lean (composition L2): the first stretch, from a start with no kill pending
       "no_kill_one", "stretch_first",
       # ComposeB.lean (composition L3): the head over a whole run with flushes
       "head_of_cert", "head_valid_runBK",
       # ComposeB.lean (composition L4): hR on a stretch from wb_bound_winBK_fl
       "hR_stretch", "hstart_after_flush",
       # ComposeB.lean (K8 proof (b) on the armed engine runBA): no re-flush at f+1 / f+2
       "no_rehit_two", "armInvB_runBA", "flush_spacing_runBA",
       # ComposeB.lean (the bridge): the armed run IS runBK with winS / flS; FlushOk and K8 on it
       "step_win_eq", "stepB_win_congr", "stepBKK_win_congr", "flushOk_win_congr", "now_runBA",
       "runBA_proj", "flushOk_runBA", "flush_spacing_runBK",
       # ComposeB.lean: hedge (the edge word at every flush) on the bridged run
       "runBA_add", "wfBK_runBA", "armed_origin", "hedge_runBK", "hedge_runBK_armed",
       # ComposeB.lean (ready_ft_edge_T step 2): the slot's capture for y on a stretch, unkilled
       "slot_cap_stretch",
       # ComposeB.lean (ready_ft_edge_T step 3): the first slot capture's fetch index
       "least_or", "least_le", "base_psq", "psqB_keep", "psq_runBK", "slot_cap_index",
       # ComposeB.lean (ready_ft_edge_T step 4): persistence to the edge, the run theorem
       "held_persist_runBK", "ready_ft_edge_T",
       # Count.lean (Wilson 11-19 flag ruling): at most one writeback (so one POST) per cycle
       "wb_unique",
       # OrderK.lean (K6 step 1): fetch order on the flushed run, under the keep premise KeepOk
       "ordBK_init", "ordBK_step", "ordBK_run",
       # OrderK.lean (K6 step 2): the edge word at the edge from the order (no hidx), hord derived
       "hasEdge_of_head", "nr_le_runBK", "hord_runBK", "ready_ft_edge_K",
       # OrderK.lean (K6 option 1): the keep premise from the arming chain, per-arming hidxA left
       "nrB_armed", "nrB_arms", "nr_frozen", "keep_at_hit", "keepOk_runBK", "hkeep_runBK",
       "ready_ft_edge_armed",
       # SpareB.lean (Wilson 11-20, spare_capture): ready_*_T with hempty replaced by the held
       # words retiring first
       "wb_after_wb_T", "arm_wb_spare_T", "cnt_two_hits", "ready_pc1_spare_T",
       "ready_pc2_plain_spare_T", "ready_pc2_arm_spare_T",
       # OrderH.lean (Nate 11-20 option 1): hidxA from the head premise hidxH, order and keep
       # proved together by strong induction on the arming time
       "keep_at_hit_lt", "keepOk_runBK_lt", "hidxA_of_head", "hidxA_runBA",
       "ready_ft_edge_head", "keep_at_hit_edge", "hidxA_at",
       # OrderT.lean (Wilson 11-20 rulings 1a / 1b): the K6 timeout swap as the keep-flush that
       # keeps PC+1; PC+1 captured by the deadline proved, not assumed
       "ft_timeout_captured_T", "ready_ft_timeout_T",
       # HfreeB.lean (composition L4 hfree, 11-21): hfree discharged on a stretch by strong
       # induction -- the gap condition inside, the restart's release before
       "hpre_after_flush", "hrel_of_gap", "hR_stretch_gap", "hR_stretch_nofree",
       # HfreeB.lean (L4 hfree step 3b): an ARM writeback is its stretch's last on the bridged run
       "runBA_succ", "stepBA_armed", "armed_after_arm", "arm_no_dec", "flS_runBK", "hrel_bridged",
       # HfreeB.lean (composition part 2, Wilson 11-21): decision spacing on the bridged run
       "ts_wb_bridged", "ts_mono_bridged", "hsep_bridged",
       # SchedK11.lean (composition L4 hS, Wilson 11-21 ruling (b)): under K11 the masked
       # dispatcher chooses as win while an unarmed lane is ready
       "winA_eq_of_K11", "winA_ne_none_of_K11", "winA_unarmed", "winA_some", "winA_bprime",
       "winA_released", "winS_eq_of_K11",
       # CountBK.lean (closure step 2): the counting lemmas along runBK
       "cntBK_succ_back", "cntBK_add", "cntBK_mono", "cntBK_reach", "cntBK_le_one_sep",
       "cntBK_sparse_g", "cntBK_decOther_split",
       # HfreeR.lean (closure step 3): hnf on every runBK; hfree in run coordinates
       "ts_flush_stepBK", "rel_flush_runBK", "rel_after_flushBK", "hnf_runBK", "flush_or_clearBK",
       "hfree_runBK",
       "hrelR_bridged",
       # CloseBK.lean (closure step 4b): wb_closeBK; hS = 0 under K11 + (b′) on the bridged run
       "cntBK_decAny_split", "cntBK_zero_of", "wb_closeBK", "armed_persist", "unarmed_in_window",
       "noDec_zero_K11", "wb_closeBK_K11",
       # SchedSat.lean (12-15, Lean audit): the unrestricted scheduler contract has no model under
       # (b'); the restricted one (NamesReadyValid) and (b') hold together (winSat)
       "global_names_ready_unsat", "winSat_bprime", "winSat_released", "winSat_names",
       "sched_contract_sat",
       # CloseBKSpan.lean (Wilson 11-21 span ruling): the closure in the certificate's span form
       "dec_sepBK", "wb_iff_decBK", "cntBK_wb_shift", "wb_closeBK_span", "wb_closeBK_span_K11",
       # CloseFSpan.lean (Wilson 11-21 usbdev ruling): the span closure on the flush run (usbdev stamps)
       "cntF_add", "cntF_mono", "cntF_reach", "cntF_zero_of", "cntF_decOther_split", "cntF_decAny_split",
       "dec_sepF", "wb_iff_decF", "cntF_wb_shift", "wb_close_spanF", "wb_close_spanT",
       # PrioRespF.lean (Wilson 11-21 usbdev ruling): the USB lane's own bound on the flush run (hRz)
       "relT_le_fl", "ts_monoF_fl", "ts_flushF", "ts_constF", "idle3F", "prio_respF", "prio_respT",
       # EdfBF.lean (usbdev hpri): the USB lane's priority derived on the flush run
       "dec_tsF1", "hpri_bF", "prio_resp_edfF", "prio_resp_edfT",
       # FlushChain.lean (hspan flush lemma, runF half): the release chain across flushes
       "ts_chainF_ge", "ts_chainT_ge",
       # ChainBK.lean (hspan flush lemma, runBK half): the chain with an ARM's gap counted as the checker's
       "gsumBA_skip", "tsBA_hit", "tsBA_nohit", "relBA_hit", "relBA_le", "relBA_wb", "relBA_flat",
       "rel_chainBA_ge", "rel_chainBK_ge",
       # UsbOn.lean (K13, Wilson 11-22): the slot yields to lane 0 only once usb_on is set
       "usbFirst_off", "runBU_on", "runBU_off", "wfBU_run", "ordBU_run", "heldBU_step",
       # ReadyBK.lean (hRdy, 11-22): the ready theorems on the flush run, stretch by stretch
       "stretch_lift", "ready_pc1_plain_BK", "ready_pc2_plain_BK", "ready_pc2_arm_BK", "ready_pc1_spare_BK", "ready_pc2_plain_spare_BK", "ready_pc2_arm_spare_BK",
       # RestartZS.lean (hZS, 11-22): the restart's start conditions derived from check 20's margins
       "start_rel_runBK", "hZS0_runBK", "hHS0_runBK",
       # EdgeBuf.lean (K3's buffer clause, Wilson 11-22): the edge word never in the buffer
       "oldest_not_buffered", "edge_word_not_buffered_runBK", "edge_word_held_runBK",
       # SecondB.lean (K12 model premise 5, 11-22): a second fetch never lands on an empty lane
       "secB_step", "secB_run", "second_head_valid", "capSlot_second",
       # SwapRen.lean (K12 Part A, 11-22): the RTL no-swap writeback is BufEng up to a renaming
       "ren_portNextB", "ren_capTo", "ren_capBuf", "ren_loadToR", "sim_step",
       # SwapRenK.lean (Part A lift L1 + L2, 11-22): through the flush and the armed step
       "renK_base", "ren_keepSlot", "simK_step", "winA_not_armed", "renA_arms", "simA_step",
       # ArmRel.lean (K11 derived, Wilson 11-22): an armed lane is not released before its edge
       "K11At_of_unreleased", "edgeFirst_step", "edgeFirst_runBA", "armed_unreleased_runBA",
       "K11At_runBA",
       # ArmT.lean (Wilson 11-22: one armed run for both FT paths)
       "hit_tmo_excl", "picked_armed_ends", "K11At_unless_ending", "stepBT_eq_stepBA",
       "armInvT_step", "armInvT_runBT", "arming_cover", "ends_at_edge",
       "keepTs_none", "stepBT_tmo_ts", "stepBT_tmo_reb",
       # RtlRun.lean (piece 5's reference, 11-22): the RTL-side armed run, both FT paths
       "renA_tmo", "renA_ends", "renK_keepTs", "simT_step",
       # ArmP.lean (agent 1's replay 11-23): the plain ARM end, HALF, the plain timeout's halt
       "rebase_none", "haltP_none", "pe_not_fl", "stepBPR_nt_no_tmo", "winA_halt",
       "stepBPR_A_eq", "stepBPR_pe_ts", "stepBPR_pe_reb", "stepBPR_pe_rel", "stepBPR_ph_halt",
       "stepBPR_halt_mono", "ph_hit", "stepBPR_tie_edge", "stepBPR_now",
       # ArmP.lean, the clocked park (Wilson's ruling 11-23: it clears FALLTHROUGH) + watchdog
       "fl_of_not_ft", "stepBPR_park", "stepBPR_wd_halt",
       # the half-range bound, ahead side (11-23, agent 1's time-wrap question)
       "stepBPR_ts", "stepBPR_disp", "stepBPR_halfAhead", "runBPR_halfAhead", "runBPR_ts_ahead",
       # ... behind side item 1: ts / reb / release flat between writebacks
       "stepBPR_ts_quiet", "stepBPR_reb_quiet", "runBPR_now", "runBPR_rel_flat",
       "runBPR_behind_back", "runBPR_behind_back_ts",
       # ... behind side item 2: the response bound re-proved on runBPR (per-cycle masked winner)
       "stepBPR_st_step", "runR_st", "runR_now", "runR_ts_step", "runR_ts_mono", "runR_dec_wb",
       "runR_wb_back", "runR_lemA", "wb_bound_winBPR", "isRun_runBPR", "runR_ts_flat",
       "behind_winBPR",
       # ... item 3: the closure, progress, both sides on runBPR
       "runR_ts_mono2", "runR_wb_prev", "runR_wb_dec", "runR_noWB", "runR_ts_wb", "least_or_none",
       "wb_close_BPR", "behind_all_BPR", "halfRange_BPR",
       # ... item 4: the restart at every arming end, anchored at the release
       "stepBPR_reb", "rel_eq", "runR_rel_step", "runR_rel_mono2", "runR_rel_flat2", "runR_wb_back2",
       "wb_bound_rel", "wb_close_rel", "behind_rel", "winA_mask", "restart_at_edge", "isRun_shift",
       "halfRange_episode",
       # ... item 5: the late-start envelope and the FALLTHROUGH timeout
       "progress_W", "from_anchor", "envelope_rel", "tmo_late", "restart_at_tmo",
       "halfRange_after_tmo",
       # ... item 6: the slack that pays the timeout's lag back
       "cntW_shift", "notMid_after_wb", "reset_at_wb", "halfRange_after_tmo_reset",
       # ... item 7: every included cycle is in a proved case
       "runBPR_halt_mono", "episode_cover",
       # ArmQ.lean (11-24): QUAL -- the latch (the park clears it, Wilson 11-23) and the qualifier
       "stepBPQ_B", "runBPQ_B", "stepBPQ_park_qual", "stepBPQ_arm_qual", "stepBPQ_qual_keep",
       "qual_no_edge", "qual_nt_no_end", "qual_nt_stays_armed",
       # ArmQInv.lean (11-24): an armed lane is not in its own dispatch, kept by stepBPR; the
       # no-timeout QUAL lane off USB stays armed for good
       "armNC_of_unarmed", "disp_ne_masked", "no_arm_park", "armNC_step", "armNC_runBPR",
       "qual_nt_step", "qual_nt_armed_forever",
       # FtDrop.lean (11-24): lemma (b) restated on stepBKKR -- what an FT timeout leaves
       # (probe points 4141 / 4142 / 4143, V2E1)
       "ft_tmo_one_word", "ft_tmo_buf_empty", "ft_tmo_kill", "kill_files_nothingR", "ft_tmo_drop",
       # ... K5 per path (Wilson 11-24): the timeout spares PC+1, the edge kills whatever is in
       # flight
       "pkillR", "ft_tmo_spare", "ft_edge_kill",
       # ArmA.lean (11-24, Wilson's lemma (a) on K6's placement): while FT-armed the edge word is
       # never in the head slot, on the RTL-side run (runBTR) with rule 1 in the engine
       # (SwapRenK.rule1: the edge-tagged fetch / capture / load never into the head; Nate 11-24
       # route 1); the tag's correctness (pett = the RTL's pedge) premised, checked by the replay
       "armNCA_of_unarmed", "disp_ne_armed", "stepBTR_disp", "arms_wb", "armNCA_step",
       "armNCA_run", "not_wb_armed", "stepBTR_sel", "sel_armed", "head_after_arm", "not_self",
       "rule1_quiet", "tag_step", "tagInv_run", "tgtHead_of_cap", "head_step_tag", "port_cap",
       "port_mid", "psq_mid", "baseA_psq", "baseA_bsq", "baseA_sq", "baseA_nokill",
       "lemma_a_tag",
       # ArmL2.lean (11-24, Wilson: every arming kind in the model; the park clears l_arm2): the
       # two-pin level ARM latch over the QUAL run, and its hit condition (QUAL ignored on it)
       "stepBQ2_Q", "runBQ2_Q", "runBQ2_B", "stepBQ2_park_arm2", "stepBQ2_arm_arm2",
       "stepBQ2_arm2_keep", "armOK_arm2", "armOK_plain", "armEdges_qual", "armEdges_level",
       # K6Spec.lean (11-24, Wilson option 2, stage S0): the spec engine's step on K6's placement
       # (the RTL's flush / armed step with the no-swap computed on the state, ft_k6) and its quiet
       # lemma -- off K6's cases it is BufEng's step; the empty renaming is the identity
       "renE_of_false", "ren_of_false", "renK_of_false", "renA_of_false", "nwK_false",
       "stepBK6_quiet", "stepBT6_quiet",
       # K6Wf.lean (11-24, option 2, stage S1a): well-formedness on K6's placement (Wf6) kept by
       # the new step -- HeadFirst / the buffer / SpareFill weakened exactly where the no-swap
       # writeback leaves the head empty (a tagged spare, a tagged fetch into it); premises Ok6
       "fill6_empty", "zact_new", "zact_old", "zact_ret", "issue6", "zsel_cases", "hf6_step",
       "disp6_step", "fe6_step", "fnb6_step", "bh6_step", "sf6_step", "ki6_step", "wf6_step",
       "wf6_of_wfBK", "wf6_run",
       # K6Ord.lean (11-24, option 2, stage S1b): fetch order on K6's placement (Ord6: shape A,
       # or the edge-first window B), kept with Wf6; K5's survive discharged (surv_of_ord)
       "fill_one", "zsq_keep", "zsq_fill", "zcount_nofill", "ol_step", "nofill_bufcap",
       "nofill_kept", "o3_step", "o4_step", "o5_step", "ord6_step", "slot_ne_next",
       "surv_of_ord", "inv6_step", "inv6_run",
       # K6Arm.lean (11-24, option 2, stage S2): the armed run on K6's placement (stepBT6 over
       # stepBK6); Wf6 / Ord6 through the timeout's ts keep; ArmB (window lanes armed) discharges
       # the order's dispatch premise; K3 at the edge = the select flips to the spare-held edge word
       "keepTs_untag", "wf6_keepTs", "ord6_keepTs", "okOrd_disp_of_armB", "edge_flip",
       "edge_flip_ord", "armB_step", "invA_step", "invA_run", "armB_init",
       # K6Wait.lean (option 2, S3a, Wilson 11-25): PC+1 by the round robin after the no-swap
       # writeback -- the charge split into its named terms (K13 USB receive first, slot fetches
       # for other lanes, other lanes' branch 1), the rank on K6's step, the empty head
       # persisting, the wait bound 22 + charges on the armed run
       "chargeB_split", "phi_step6", "fill6_noHit", "empty_step6", "bounded_dec",
       "port_waitT6", "pc1_wait_boundT6", "pc1_capturedT6",
       # K6Ready.lean (option 2, S3b): the capture is PC+1 into the head (an in-flight edge-word or
       # killed fetch spent first), held while armed, the valid head after the timeout's keep
       "good_hit6", "buf_load6", "head_keep6", "buf_bad6", "clean_step6", "edge_survives6",
       "hasEdge_of_head6", "armNCA_step6", "armNCA_run6", "bounded_least", "chargeSumT6_add",
       "pc1_headT6", "pc1_readyT6", "pc1_heldT6",
       # K6Resp.lean (S3 anchor, Wilson 11-29): the response bound on K6's armed run and the
       # FT ARM's writeback-to-deadline margin the lift prices
       "stepBT6_ts_reb", "runA_rel_step", "runA_lemA", "runA_wb_back2", "wb_bound_relA",
       "ft_window_margin",
       # K6Fire.lean (POS-1 item 2, 12-10): the window counter's fire (ts := now, nt cleared) keeps
       # Wf6 / Ord6 / ArmNCA / ArmB; pc1_readyT6 holds on the run after a fire
       "wf6_fireTs", "ord6_fireTs", "armNCA_fire", "armB_fire", "pc1_readyT6_fire",
       # WfY.lean / TrajB (S4a, option 1, Nate 11-29): the trajectory layer on lane-local
       # well-formedness (WfY: disp / fe / fnb global, HeadFirst and buffer-behind-head of y) and
       # the port as y reads it (PortY: the latched slot only when the port serves y)
       "fill_emptyY", "cap_load_exclY", "slot_balanceY", "buf_balanceY", "held_stepY",
       "head_of_heldY", "want_stepY", "held_le_oneY", "agree_prr", "phi_portY",
       # K6Traj.lean (S4b): K6's armed run as lane y's trajectory -- one cycle agrees with stepB
       # for a quiet y, WfY from Wf6 outside y's no-swap window, the stretch and the lift
       "agree_base", "rule1_quiet_y", "loadToR_eq", "agree_stepBT6", "wfY_of_wf6",
       "trajY_runBT6", "k6_stretch_lift",
       # K6Rdy.lean (S4c item 1): the six slot readiness rules on K6's armed run
       "k6_lift", "ready_pc1_plain_K6", "ready_pc2_plain_K6", "ready_pc2_arm_K6",
       "ready_pc1_spare_K6", "ready_pc2_plain_spare_K6", "ready_pc2_arm_spare_K6",
       # K6TrajW.lean (S6 L1/L2 step 1, 11-29): the stretch's conditions weakened (QuietW: no
       # ld; a tagged capture / issue of y off its head), the lift and the readiness rules on it
       "tc_y_false", "rule1_quiet_yW", "agree_stepBT6W", "quietW_of_quietY", "trajY_runBT6W",
       "k6_stretch_liftW", "k6StretchW_of", "k6_liftW", "ready_pc1_plain_K6W",
       "ready_pc2_plain_K6W", "ready_pc2_arm_K6W", "ready_pc1_spare_K6W",
       "ready_pc2_plain_spare_K6W", "ready_pc2_arm_spare_K6W",
       # K6QInv.lean (S6 L1/L2 step 2, 11-29): QuietW's run-invariant fields -- sedge only on a
       # valid slot, bh from ns, ns for an unarmed lane, the kill's provenance (kc)
       "sedge_actv_step6", "bh_of_nef", "nef_of_unarmed", "sedge_actvT6", "pkill_srcT6",
       "sedge_actv_run6", "kill_prov6", "kc_stretch6",
       # K6Tag.lean (step 3): cap / iss from the tag's provenance (TagProv, the converse of
       # edge_tag, a premise until ruled) and K6StretchW assembled from the run
       "portNextB_req_from", "issue_slot", "issW_of_head", "flight_stepT6", "pkill_prevT6",
       "issue_stepT6", "head_flightT6", "cap_backT6", "wait_backT6", "req_backT6", "capW_run",
       "k6StretchW_run",
       # K6StretchRun.lean (step 4): L1 / L2 on K6's armed run -- ns kept along the stretch
       # (nef_flushT6 / nef_stepT6), no tagged capture the two cycles after a flush, the stretches
       "head_stayT6", "nef_flushT6", "nef_stepT6", "flush_tagT6", "cap_after_flush1",
       "cap_after_flush2", "stretch_firstA", "stretch_after_flushA",
       # K6Head.lean (step 5): L3 on K6's armed run -- cut at the last end / FT writeback; the
       # restart window (head, empty buffer, held 1 or 2 at f + 3); headValid or armed at t
       "held12_of_head", "ends_armed", "buf_flushT6", "spare_flushT6", "head_flushT6",
       "buf_stayT6", "spare_stayT6", "no_disp_flush1", "no_wb_flush2", "head_valid_runBT6",
       # K6Spacing.lean (B1): K8 on K6's armed run -- no end of y's arming the two cycles after one
       "no_arms_flush1", "spacing_runBT6", "hit_spacing_runBT6",
       # K6Restart.lean (B2): hZS on K6 -- the release at the restart, with a lag on a timeout
       # (0 after an edge; check 20's margins unchanged at lag 0)
       "start_relT6", "hZS0_runBT6", "hHS0_runBT6", "hlag_hitT6",
       # K6Edge.lean (S4c item 2): ft_edge on K6's placement -- a held word keeps its slot and
       # index while armed, the edge rebases ts, the edge word heads y at f + 1, released
       "inSlot_keep6", "inSlot_keepT6", "ts_at_edgeT6", "ready_ft_edge_K6",
       # K6Keep.lean (S6 B4, 12-06): the kept index on K6 names the TAGGED slot word (the edge
       # word) -- hidxA's K6 form; ft_edge from it at every edge (measured: RTL-6 quick_b7)
       "ready_ft_edge_tag6", "ready_ft_edge_tagRun6", "hasEdge_of_keep6", "hedge_of_keep6",
       # TagUniq.lean (item 4, 12-07): a lane holds at most one tagged word (slots, buffer, the
       # fetch in flight) on every step of the run, given the pet contract; so KeepTagAt names
       # one index (measured: 58 RTL-6 traces, 701,073 rows, no lane-row with two)
       "tagU_step", "tagU_T6", "tagU_run", "slot_tag_unique", "keepTagAt_unique",
       # K6HR.lean (S6 B3, 12-06): L4 hR on ANY stretch of K6's run, from the run-wide
       # response bound (wb_closeA_D); no start-release condition on K6
       "hR_stretchA", "hR_stretchA_D",
       # K6KeepTmo.lean (S6 keep premise, timeout half, 12-06): the head valid at an FT timeout,
       # holding the kept index -- S3b's step exported (no swap: 23 + B < d; swap: held)
       "pc1_head_atT6", "pc1_head_heldAtT6", "tmo_keep_noswapT6", "tmo_keep_swapT6",
       # ... wired over the run: each timeout's window from its arming (armed_originA);
       # head_valid_runBT6's hedge with no head premise at a timeout
       "hT_of_windows6", "hedge_of_windows6",
       # ... the short route: a timeout is the (b') scheduler's pick, so its head is valid
       # (BPrimeWin); measured on RTL-6 quick_b7: 112 of 221 timeouts fire as PC+1 lands
       "head_of_tmo_bprime", "hT_of_bprime6", "hedge_of_bprime6",
       # K6P.lean (12-06): K6's step with the ARM's latches (ArmP.stepBPR on stepBK6) -- the RTL
       # flushes only at a FALLTHROUGH end (plain edge: rebase; plain timeout: halt). On a window
       # where every armed lane is FT-latched (FTWin) the step IS stepBT6; the two cited K6 run
       # theorems lifted onto the RTL-side run (usbdev: lane 0 mixes 2 FT with 21 plain ARMs)
       "stepBPR6_A_eq", "runBPR6_add", "runBPR6_A_eq", "pc1_heldP6", "pc1_readyP6",
       "ready_ft_edge_tagP6",
       # ... POS-4 (Wilson 12-01) in Lean: a HALF FT edge is K6's step then the rebase past the
       # flush (ts = edge + l_t / 2); FTWin = FTWinE + no edge rebase this cycle
       "FTWin_of_off", "stepBPR6_A_reb", "stepBT6_ts_hit", "ready_ft_edge_tagP6H",
       # K6Count.lean (S4c item 3, piece 1a): the closure's counting lemmas for cntA along any
       # run of K6's armed step (CountBK's / CloseBK's, each cycle with its own masked winner)
       "cntA_shift", "cntA_add", "cntA_mono", "cntA_le", "cntA_reach", "cntA_zero_of",
       "cntA_le_of", "cntA_le_one_sep", "cntA_sparse_g", "ite_decA", "cntA_decOther_split",
       "cntA_decAny_split",
       # K6Tmo.lean (S4c item 3, piece 1b): the response bound across an FT timeout -- the pick
       # keeps the release and is one undecided cycle; PC+1 within K + 2 (the certificate's
       # xr = 1) under the same K-window budget, the pick left out of S
       "cntA_or_le", "stepBT6_ts_reb_q", "stepBT6_rel_tmo", "runA_rel_step_q", "runA_rel_tmo",
       "wb_bound_tmoA",
       # K6Free.lean (S4c item 3, piece 1c): hnf / hfree with two kinds of flush -- the edge
       # releases at now + 1, the timeout keeps the release; HrelA per writeback by its gap or
       # vacuously for an ARM not timed out before its edge
       "tmo_of_wb", "armed_stepBT6", "stepBT6_rel_hit", "stepBT6_rel_wb", "runA_rel_hit",
       "runA_rel_nohit", "runA_rel_mono_nohit", "rel_after_hitA", "hnf_runA", "hit_or_clearA",
       "hfree_runA", "hrelA_of_gap",
       # K6Close.lean (S4c item 3, piece 1d): the per-lane bounds closed on K6's armed run in
       # span form -- every writeback within K + 2 of its release (relA after an edge or from the
       # start, tmoA after its own timeout); hM by the span rule (hG: K y + K z <= G z); S = 0
       # while y is unarmed (K11, b', hws); the armed stretch's other-lane picks = hD (the
       # _disarm_S charge; discharge is 1d'); the release chain with the timeout's kept release
       "stA_wb_idle", "arms_wbA", "arms_false_of_st", "cntA_le_of_lt", "noDec_pickO",
       "isRunA_shift", "last_armedA", "last_unarmedA", "runA_armed_succ", "runA_armE_succ",
       "runA_armed_succ_false", "runA_ends_false", "runA_reb_lt", "runA_rel_le_dec",
       "runA_dec_sep", "cntA_wb_shiftA", "runA_armed_wb", "runA_notmid", "armed_originA",
       "dec_spanA", "wb_stepA", "wb_closeA", "gsumA_skip", "runA_rel_wb2", "rel_chainA_ge",
       # K6Disarm.lean (S4c item 3, piece 1d'): hD discharged -- each armed-stretch pick is one
       # other lane's (cntA_pickO_le), a pick ends the arming (pickZ_ends); a timeout pick within
       # K z - 1 of its deadline (pick_boundA, Lemma A on the armed stretch); one lane's picks at
       # most nD z per W-window by the pick-anchored span hspanD (hGD: K y + K z <= GD z + 1);
       # writebacks and picks in one strong induction (closeA_joint)
       "ite_pickO_le", "cntA_pickO_le", "pickZ_ends", "runA_ts_armed", "decOther_spanA",
       "pick_boundA", "pickZ_spaceA", "disarmA", "closeA_joint", "wb_closeA_D",
       # K6Pc2.lean (S4c item 3, piece 1e): PC+2's head after an edge flush on K6 -- released at
       # f + 1, valid within 23 + B of it (S3b's pc1_headT6 from the empty head; unarmed until
       # then, runA_unarmed_after_hit), under ft_flush_late's 25 + B
       "runA_unarmed_after_hit", "pc2_edge_headT6",
       # K6HeadClose.lean (step 2, 12-15): hhead discharged on K6's armed run -- the head of a
       # waiting lane from L3 (unarmed: the stretch certificate with lateness 0, its hR from the
       # closure before t) or the arming window (armed: swap held, or S3b's no-swap window to the
       # deadline); writebacks, picks and heads in one strong induction; the closures with no hhead
       "head_armed_wait6", "head_wait_cert6", "closeA_joint_head", "head_at_release_K6",
       "wb_closeA_D_head", "hR_stretchA_D_head",
       # K6Late.lean (step 2b, 12-15): the same joint induction with late words -- a per-cycle
       # lateness lat (constant off retirements and edges) moves the start of the wait: the
       # writeback within release + lat + K + 2, the head valid once armed or lat past the
       # release; the window lemmas with the lateness carried
       "wb_bound_relAL", "wb_bound_tmoAL", "wb_stepAL", "pick_boundAL", "head_wait_certL",
       "closeA_joint_late", "head_late_K6", "wb_closeA_D_late",
       # K6Rel.lean (step 2c, 12-15): the closure in the certificate's own terms -- the bound
       # release + Rr + 2 with lane_cert's Rr (window path K + lat <= Rr + 1, the first writeback
       # after a timeout K + lat <= Rr: xr = 1), the stretch certificate in release terms (CertCR:
       # lane_cert's Rr / Z / lat literal, the rebase bit carried), m / G / nD / GD per pair
       "cntA_pos_at", "dec_spanAR", "decOther_spanAR", "wb_stepAR", "pick_boundAR",
       "head_wait_certR", "closeA_joint_rel", "wb_closeA_D_rel", "head_rel_K6",
       # K6Prio.lean (step 2c task 2, 12-15): the USB lane's tight bound on K6's armed run --
       # PrioResp.prio_resp's argument with arming, edges and the timeout pick: every writeback
       # within release + Rr + 2, Rr = lat + 2 + tail + xr (lane_cert's USB response), the lane's
       # head alongside (the release-term certificate or the arming window)
       "winA_of_unarmed", "idle3A", "runA_tmo_idle", "runA_rel_flat", "prio_winA", "prio_tmoA",
       "prio_stepAR", "prio_joint_K6", "wb_prio_K6", "head_prio_K6",
       # K6Usb.lean (step 2d, 12-15): the generic closure on a USB image with the USB lane's bound
       # supplied -- the USB lane from K6Prio (its writeback and its timeout pick within
       # release + 2), every other lane at the window bound with its premises asked of it alone;
       # no K11 (it contradicts the priority at the USB lane's timeout pick: k11_prio_conflict /
       # k11_prio_unsat), the disarm count over every other lane's pick (pickOU); the scheduler
       # premises with the priority satisfiable together (usb_sched_sat)
       "ite_pickOU_le", "cntA_pickOU_le", "noDec_pickOU", "disarmAU", "prio_pickA", "wb_stepAU",
       "pick_boundAU", "closeA_joint_usb", "wb_closeA_D_usb", "head_usb_K6", "hpri_of_prioWin",
       "usb_sched_sat", "k11_prio_conflict", "k11_prio_unsat",
       # K6Nk.lean (step 2e, 12-15): every K6 theorem that took hK11 (K11 at EVERY cycle, stronger
       # than the RTL's ArmT.K11At_unless_ending) again with no K11 -- noDec_pickO / pickO /
       # disarmA replaced by K6Usb's noDec_pickOU / pickOU / disarmAU, every other premise as the
       # original's (an external disarm count, hD / hDt / hDp, asked of pickOU)
       "wb_stepA_nk", "wb_closeA_nk", "pick_boundA_nk", "closeA_joint_nk", "wb_closeA_D_nk",
       "wb_stepAL_nk", "pick_boundAL_nk", "wb_stepAR_nk", "pick_boundAR_nk", "hR_stretchA_D_nk",
       "closeA_joint_head_nk", "head_at_release_K6_nk", "wb_closeA_D_head_nk",
       "hR_stretchA_D_head_nk", "closeA_joint_late_nk", "head_late_K6_nk", "wb_closeA_D_late_nk",
       "closeA_joint_rel_nk", "wb_closeA_D_rel_nk", "head_rel_K6_nk",
       # CloseBKNk.lean (step 2e): the bridged run's closures with no K11 -- the no-decision count
       # in a waiting window bounded by the masked picks of other armed lanes (noDec_maskPickS),
       # a budget S on them (hD) in place of S = 0; 0 under K11 (maskPickS_K11)
       "cntBK_le_of_imp", "noDec_maskPickS", "maskPickS_K11", "noDec_le_maskPickS",
       "wb_closeBK_K11_nk", "wb_closeBK_span_K11_nk",
       # K6Timed.lean (step 2f, 12-15): an untimed armed lane is never picked (the RTL's rel_q
       # excludes l_armed & l_notmo) -- premise hut (armed untimed -> not released), the disarm
       # count over TIMED arming ends only (endsT; no hnD1), the K6Nk _rel and K6Usb closures with
       # it; satisfiability lemmas (endsT_notmo_false, hut_of_edgeFirst, untimed_unnamed,
       # untimed_not_pri)
       "endsT_notmo_false", "hut_of_edgeFirst", "untimed_unnamed", "untimed_not_pri",
       "pickZ_endsT", "pickZ_spaceA_t", "disarmAU_t", "closeA_joint_rel_t", "wb_closeA_D_rel_t",
       "head_rel_K6_t", "closeA_joint_usb_t", "wb_closeA_D_usb_t", "head_usb_K6_t",
       # a2/dstar (12-24): K6Edf (the decision count by EDF) and DStarK6 (D* on v2)
       "dec_span_edf", "decOther_edf", "hMw_edf", "hMp_edf", "wb_bound_relALw",
       "wb_bound_tmoALw", "wb_stepAUw", "pick_boundAUw", "closeA_joint_rel_w",
       "closeA_joint_rel_edf", "wb_closeA_D_rel_edf", "head_rel_K6_edf",
       # K6Grid (12-27): the grid route on K6 (GridPack / MixedClose carried to K6's armed run) --
       # one lane's window count from its neighbours' release grid (PackBound), the rest by EDF
       "ts_stepK", "grid_runK", "decOther_sepK", "pair_decListK", "hM_gridK", "unarmed_of_noarm",
       "closeA_joint_rel_w2", "closeA_joint_rel_grid", "wb_closeA_D_rel_grid", "head_rel_K6_grid",
       # K6GapL (12-27): the K6 closure with the gap premise up to the next job's lateness (the
       # RTL's writeback adds the price to the stored timestamp, so a late job may open its next
       # release before it lands; the next job's certified lateness covers it)
       "hrelALg_of_gap", "hfree_runALg", "wb_bound_relALg", "wb_bound_tmoALg", "wb_stepAUg",
       "pick_boundAUg", "closeA_joint_rel_wg", "closeA_joint_rel_gl", "wb_closeA_D_rel_gl",
       "head_rel_K6_gl",
       # HoldInv (12-27): the SDA hold invisible when no lane is released inside its hold window,
       # for any engine (the gated run IS the ungated run), and the certificate's gap rule
       "HoldInv.hrun_origin", "HoldInv.hold_invisible", "HoldInv.gate_open_gap",
       "HoldInv.gap_rule", "HoldInv.gap_rule_chip",
       "certCR_on_time", "certCR_two_part", "two_part_at_dstar", "two_part_tight",
       "edf_sched_sat", "dstar_k6", "dstar20_k6",
       # DStarB0: the budget B = 0 proved on a plain program
       "chargeB_zero", "chargeSumT_zero", "head_wait_certR1", "closeA_joint_rel_wN",
       "nocharge_plain", "dstar_k6_b0",
       # K6SlotCharge (ruling (b)): the slot term of any lane's budget, the USB lane's included
       "charge_le_br1", "chargeB_le_split", "chargeSumT_le_counts", "hB_of_counts",
       "slotCnt_none", "hB_of_counts_sat",
       # K6SlotCount (a checker-side ask): the slot count per window by the RTL's owed-word counter
       "pot_count", "slot_issues_le", "pot_count_sat", "slotIss_le", "slotCnt_le_sum",
       # DStarB0Rtl: DStarB0 on the RTL-side run (unarmed, unhalted, no park, no watchdog)
       "FTWin_of_unarmed", "runBPR6_eq_unarmed", "head_rtl_of_k6",
       # K6RunP (re-host stage R0): the RTL-side run's dispatch view
       "tsNext_haltP", "unarmedP", "isRun_runBPR6", "stepBPR6_disp", "stepBPR6_now",
       "stepBPR6_ts_reb", "runP_st", "runP_now", "runP_rel_step", "runP_rel_mono2",
       "runP_dec_wb", "runP_wb_prev", "runP_wb_dec", "runP_armed_succ",
       # K6InvP (re-host stage R1): Wf6 / Ord6 across a plain edge and a plain timeout
       "wf6_keepTsP", "wf6_rebase", "ord6_keepTsP", "ord6_rebase", "wf6_stepP", "ord6_stepP",
       # K6WinP (re-host stage R2a): Lemma A and the window bound on the RTL-side run
       "viewA_X", "decA_viewA", "runP_wb_back2", "runP_lemA", "wb_bound_relP",
       # K6ArmP (re-host stage R2b): the armed-lane facts on the RTL-side run
       "one_le_rOff", "pe6_hit", "tmoP_nohit", "noendP", "parks_false_of_st", "mask_false",
       "stepBPR6_ts_gen", "stepBPR6_reb_gen", "runP_armed_succ_false", "runP_ends_false",
       "runP_armE_succ", "runP_halt_ph", "runP_halt_mono", "runP_reb_lt", "runP_rel_hit",
       "runP_rel_hit_ge", "runP_rel_tmo", "runP_rel_step_q", "runP_rel_le_dec", "runP_dec_sep",
       "cntA_wb_shiftP", "runP_armed_wb", "runP_notmid", "runP_ts_armed", "armed_originP",
       # K6RunI (re-host R2c-R2f): the run interface RunI; K6's timing layer ported over it
       "runI_of_K6", "isRunA_shift_i", "runA_reb_lt_i", "runI_rel_wb", "runI_ts_reb_q",
       "runA_rel_hit_i", "runA_rel_step_q_i", "wb_bound_relAL_i", "wb_bound_tmoAL_i",
       "dec_spanAR_i", "decOther_spanAR_i", "wb_stepAU_i", "pick_boundAU_i", "wb_stepAR_nk_i",
       "pick_boundAR_nk_i", "pickZ_spaceA_t_i", "disarmAU_t_i",
       # K6RunIP: the RTL-side run is a RunI run (no halt, no park, no-timeout rule)
       "tmoP_eq", "endsP_eq", "maskP_eq", "runI_of_P",
       # K6CloseP (re-host R5, timing part): closeA_joint_rel_t over RunI and on the RTL run
       "hhead_K6", "closeA_joint_rel_t_i", "closeA_joint_rel_t_P",
       # DStarB0Prem: DStarB0's hbr1 (batch pick rule) and hsq0 (owed-word accounting)
       "winq_runBT6", "hbr1_of_pick", "hsq0_of_owe",
       # K6TrajP (re-host R3, steps a-b): the RTL-side step / stretch as a trajectory for a quiet lane
       "agree_stepBPR6W", "trajY_runBPR6W",
       # GapRunT1 (re-host R3 c): GapRunT from a start of any nonzero word count (plain edge keeps 1-3)
       "pending_bound_gapT1", "head_late_gapT1", "head_of_cert1",
       # K6PlainP (re-host R3 c): the restart at a plain ARM's edge on the RTL-side run + start terms
       "stP_sel", "stP_actv", "head_stayP", "held_pos_of_head", "head_plain_edge1", "runP_ts_plain",
       "head_after_plain_edgeP", "plain_start_terms", "head_after_plain_edge_certR",
       # K6HeadP (re-host R3 d): hhead's unarmed half on the RTL run by y's last event; closure w/o hhead
       "endsP_armed", "hitP_of_ends", "flP_of_ends", "head_flushP1", "head_restartP", "armedP_keep",
       "armedP_arm", "head_flushP123", "head_stretch_certR", "hhead_P", "closeA_joint_rel_t_PH",
       # K6ArmHeadP (re-host R3 d): hhead's armed half on the RTL run from hNS (head valid in the window)
       "head_armed_heldP", "head_armed_waitP", "hArm_of_NS",
       # K6HaltP (re-host R4, timing part): RunI and the closure with lanes halting (hnh dropped)
       "winA_mask_eq", "runI_of_PH", "closeA_joint_rel_t_PR4",
       # K6StretchP (re-host R3 e): StretchR at the three restart points on the RTL run, from TagProvP
       "stP_eqK", "sedge_actvP", "flight_stepP", "pkill_srcP", "head_flightP", "nef_flushP",
       "nef_stepP", "flush_tagP", "capW_runP", "cap_after_flush1P", "cap_after_flush2P", "kill_provP",
       "stretchR_run", "nef_runP", "stretchR_firstP", "stretchR_flushP", "stretchR_plainP_ns",
       "stretchR_plainP",
       # K6NoSwapP (re-host R3 f): hNS on the RTL run (S3b refill), hArm, the closure with both discharged
       "stP_head", "stP_portOf", "stP_clean", "chargeSumP_add", "good_hitR", "buf_loadR", "buf_badR",
       "cleanR", "scan_after_capR", "port_waitP", "pc1_wait_boundP", "pc1_headP", "hNS_of_winP",
       "hArm_of_winP", "closeA_joint_rel_t_PS",
       # K6PlainEmptyP (re-host R3 g): hK1 dropped -- a plain edge with an empty head (refill window)
       "before_first_false", "first_le_fill", "runP_ts_step_q", "noWB_plain_empty", "stretchR_shift",
       "plain_refillP", "plain_empty_noneP", "plain_restart_atP", "head_plain_emptyP",
       "plain_start_terms_at", "hhead_PE", "closeA_joint_rel_t_PSE",
       # K6HaltHeadP (re-host R4, head side): hnh dropped -- the trajectory read through a halt mask
       "maskB_wfY", "sreqG_ok", "portNextB_maskB", "agreeY_trans", "agreeY_maskB", "agree_stepBPR6H",
       "stP_winq", "halt_succP", "not_halted_before", "halted_noWB", "armed_not_halted",
       "winq_not_halted", "br1_haltP", "chargeSumT_congr", "cntT_congr", "certT_congr", "sreqR_maskB",
       "trajY_runBPR6M", "head_restartPM", "head_stretch_certRM", "plain_restart_atPM",
       "head_plain_emptyPM", "head_haltedP", "hhead_PEH", "closeA_joint_rel_t_PSH",
       # K6RunI (12-24 FLAG_WAIT): the scheduler premise in prefix / local form
       "noDec_pickOUL", "namesReady_at", "wb_stepAU_iL", "pick_boundAU_iL", "wb_stepAR_nk_iL",
       "pick_boundAR_nk_iL",
       # K6FlagP (12-24, a checker-side ask): the flag gate (fl_ok) and FLAG_WAIT's prefix lemma
       "fcnt_ge", "flOk_noWait", "flagWait_open_of_acks", "flagWait_open_of_FlagAcks",
       "closeA_joint_rel_t_iL", "hwsP_of_global", "hwsP_of_flags", "flags_trivial",
       "closeA_joint_rel_t_PR4F", "closeA_joint_rel_t_PSHF",
       # 12-25: RefillWinP (iii) a theorem (K6StretchP.plain_capP; the closures ask RefillWin3P,
       # K6PlainEmptyP.hwinE_of3P builds RefillWinP); the progress lemma (K6RunI); FLAG_WAIT's acks
       # derived by progress (K6FlagProgP: hacks -> hoblig)
       "plain_capP", "hwinE_of3P", "dec_within_KAL_i", "wb_within_KAL_i", "wb_progress_iL",
       "acks_of_obligs", "closeA_joint_rel_t_iLF", "hwsR_of_obligs", "closeA_joint_rel_t_PR4FO",
       "closeA_joint_rel_t_PSHFO")
#: proof_constants.load() key -> the Lean expression that must evaluate to it (SPEC: the map)
CONSTS = {
    "lemmaA_window": "LEMMA_A_WINDOW", "R_base": "R_BASE", "dispatch_cycles": "DISPATCH_CYCLES",
    "usb_extra_decisions": "USB_EXTRA_DECISIONS", "pending_slack": "PENDING_SLACK",
    "rean_pipe": "REAN_PIPE", "rean_halving": "REAN_HALVING", "R_usb": "R_USB",
    "noWB_min": "NOWB_MIN", "dstar_retire": "DSTAR_RETIRE", "dstar_retire_usb": "DSTAR_RETIRE_USB",
    "usb_deadline_margin": "USB_DEADLINE_MARGIN",
    "n_lanes": "K", "l_refill": "L_REFILL", "usb_br1_per_window": "USB_BR1_PER_WINDOW",
    "dstar": "DSTAR", "br1_budget": "BR1_BUDGET", "coresident_usb": "CORESIDENT_USB",
    "coresident_min_d": "CORESIDENT_MIN_D",
    "head_slack": "HEAD_SLACK", "usb_rr_on_time": "USB_RR_ON_TIME",
    "sop_fetch_slack": "SOP_FETCH_SLACK",
    "br_w_min": "BR_W_MIN", "br_succ_late": "BR_SUCC_LATE",
    "j_interim_head_late_optA": "J_INTERIM_HEAD_LATE_OPTA",
    "flush_refill_late": "FLUSH_REFILL_LATE",
    "usb_other_R": "USB_OTHER_R",
    "branch_j_wmin": "BRANCH_J_WMIN",
    "slot_wait_base": "SLOT_WAIT_BASE", "slot_charge": "SLOT_CHARGE",
    "arm_retire_gap": "ARM_RETIRE_GAP", "p1b_margin_scan": "P1B_MARGIN_SCAN",
    "p1b_margin_direct": "P1B_MARGIN_DIRECT",
    "slot_fetches_per_arm": "SLOT_FETCHES_PER_ARM",
    "p1b2_margin_arm_scan": "P1B2_MARGIN_ARM_SCAN", "p1b2_margin_arm_direct": "P1B2_MARGIN_ARM_DIRECT",
    "ft_edge_margin_scan": "FT_EDGE_MARGIN_SCAN", "ft_edge_margin_direct": "FT_EDGE_MARGIN_DIRECT",
    "contend_per_lane": "CONTEND_PER_LANE",
}
#: THE PREMISE LISTS (Wilson 11-19; SPEC, checked against the Lean signature by check 6). For
#: each run-level theorem a READY_RULES rule relies on (`run_thm`), EVERY Prop binder, in one or
#: more of three kinds:
#:   "applies"  {condition name: binders} -- what the certificate must establish per image for
#:              the rule to apply (gate_lane_cert check 13 compares the rule's `applies`);
#:   "contract" {contract premise: binders} -- properties of the hardware and the run, the same
#:              for every rule (the run-level contract list: each maps to its RTL contract and
#:              that contract's must-fire, Wilson 11-19);
#:   "shape"    (binders,) -- the events the theorem is about (the ARM's capture, the
#:              retirements, the release at t, the counts placing them): its statement, not a
#:              condition anyone checks.
#: A binder may carry two names: the second-fetch requester premises (hq2 / hold2) are the
#: slot_requester contract AND the reason pc1_not_npf is a condition -- BufEng.SReqB requests
#: for y only while its held words are not no-prefetch, so behind a branch PC+1 they cannot be
#: discharged.
_TRAJ_CONTRACT = {"engine_model": ("hT",), "engine_wf": ("hWf",)}
_PC2_SHAPE = ("ht", "hcap", "hcw", "hw12", "hw2t", "hw1", "hw2", "hfirst", "hmid", "hnr", "hrel")
_PC2_SPARE_SHAPE = ("ht", "hcap", "hk", "hcw0", "hw01", "hw12", "hw2t", "hw0", "hw1", "hw2",
                    "hfirst", "hmid", "hnr", "hrel")
#: Wf6 (K6Arm.invA_run) at a cycle of K6's armed run rests on OkA's contracts: one binder, the
#: K6 contract set (as pc1_heldT6's hW)
def _wf6_contract(b):
    return {c: (b,) for c in ("slot_requester", "scan_ok", "ft_writeback", "branch1_unbuffered",
                              "k6_same_cycle_capture", "k6_same_cycle_issue", "ft_arming",
                              "k6_spare_after_arm", "edge_tag", "k6_timeout_keep")}


PREMISES = {
    "ready_pc1_plain_T": {
        "applies": {"arm_capture_empty": ("hempty",), "plain_edge_arm": ("hgap",),
                    "wait_in_margin": ("hC", "hcm")},
        "contract": dict(_TRAJ_CONTRACT, slot_requester=("hq", "hold")),
        "shape": ("ht", "hcap", "hcw", "hw2t", "hw2", "hfirst", "hnr", "hrel"),
    },
    "ready_pc2_plain_T": {
        "applies": {"arm_capture_empty": ("hempty",), "plain_edge_arm": ("hgap",),
                    "pc1_not_npf": ("hq2", "hold2"), "d_ge_min": ("hd", "hd4"),
                    "wait_in_margin": ("hC1", "hW1", "hC2", "hW2", "hcm")},
        "contract": dict(_TRAJ_CONTRACT, slot_requester=("hq1", "hold1", "hq2", "hold2")),
        "shape": _PC2_SHAPE,
    },
    "ready_pc2_arm_T": {
        "applies": {"arm_capture_empty": ("hempty",), "plain_edge_arm": ("hgap1",),
                    "pc1_plain_edge_arm": ("hgap2",), "pc1_not_npf": ("hq2", "hold2"),
                    "wait_in_margin": ("hC1", "hW1", "hC2", "hW2", "hcm")},
        "contract": dict(_TRAJ_CONTRACT, slot_requester=("hq1", "hold1", "hq2", "hold2"),
                         disp_released_only=("hwin",)),
        "shape": _PC2_SHAPE,
    },
    # SpareB (Wilson 11-20): hempty replaced by k held words retiring first -- shape, not a
    # condition (the lane retires in order: the held words, then the ARM)
    "ready_pc1_spare_T": {
        "applies": {"plain_edge_arm": ("hgap",), "wait_in_margin": ("hC", "hcm")},
        "contract": dict(_TRAJ_CONTRACT, slot_requester=("hq", "hold")),
        "shape": ("ht", "hcap", "hk", "hcw0", "hw02", "hw2t", "hw0", "hw2", "hfirst", "hnr",
                  "hrel"),
    },
    "ready_pc2_plain_spare_T": {
        "applies": {"plain_edge_arm": ("hgap",), "pc1_not_npf": ("hq2", "hold2"),
                    "d_ge_min": ("hd", "hd4"),
                    "wait_in_margin": ("hC1", "hW1", "hC2", "hW2", "hcm")},
        "contract": dict(_TRAJ_CONTRACT, slot_requester=("hq1", "hold1", "hq2", "hold2")),
        "shape": _PC2_SPARE_SHAPE,
    },
    "ready_pc2_arm_spare_T": {
        "applies": {"plain_edge_arm": ("hgap1",), "pc1_plain_edge_arm": ("hgap2",),
                    "pc1_not_npf": ("hq2", "hold2"),
                    "wait_in_margin": ("hC1", "hW1", "hC2", "hW2", "hcm")},
        "contract": dict(_TRAJ_CONTRACT, slot_requester=("hq1", "hold1", "hq2", "hold2"),
                         disp_released_only=("hwin",)),
        "shape": _PC2_SPARE_SHAPE,
    },
    # OrderH (Wilson 11-20, K9 / K10): the FT edge word on the armed run. Every premise is a
    # contract or the run's shape (its start from reset -- order, nothing armed -- the flush at
    # f, and L3's valid head there, ComposeB.head_valid_runBK); no per-image condition
    # ArmA (Wilson 11-24, lemma (a)): K6's placement on the RTL-side run with rule 1 in the
    # engine; the no-swap writeback (ft_k6) and the edge tag (pett = the RTL's pedge) premised
    "lemma_a_tag": {
        "applies": {},
        "contract": {"ft_placement": ("hnwk",), "edge_tag": ("htag",),
                     "ft_startup_order": ("hk6",)},
        "shape": ("h0", "harm", "hT0"),
        # the conclusion's antecedent: y armed through cycle t0 + 1 + i
        "anon": 1,
    },
    # K6Wf (11-24, option 2 S1a): Wf6 kept by the spec step on K6's placement. hO bundles Ok6; each
    # field is a contract premise (Ok6's header names the RTL fact behind each)
    "wf6_step": {
        "applies": {},
        "contract": {"slot_requester": ("hO",), "scan_ok": ("hO",), "ft_writeback": ("hO",),
                     "branch1_unbuffered": ("hO",), "edge_tag": ("hO",),
                     "k6_same_cycle_capture": ("hO",), "k6_same_cycle_issue": ("hO",),
                     "k5_survive_landing": ("hO",)},
        "shape": ("hW",),
    },
    # K6Ord (11-24, option 2 S1b): Wf6 + Ord6 together, K5's survive discharged. hB bundles Ok6B
    # (Ok6 less surv), hD the order's two premises (OkOrd: disp, keepT)
    "inv6_step": {
        "applies": {},
        "contract": {"slot_requester": ("hB",), "scan_ok": ("hB",), "ft_writeback": ("hB",),
                     "branch1_unbuffered": ("hB",), "edge_tag": ("hB",),
                     "k6_same_cycle_capture": ("hB",), "k6_same_cycle_issue": ("hB",),
                     "armed_not_dispatched": ("hD",), "k6_timeout_keep": ("hD",)},
        "shape": ("hW", "hR"),
    },
    # K6Arm (11-24, option 2 S2): the armed run; hO bundles OkA (Ok6B under the armed mask, K6's
    # timeout keep, an FT writeback arms, the spare filed behind an empty head only when armed)
    "invA_step": {
        "applies": {},
        "contract": {"slot_requester": ("hO",), "scan_ok": ("hO",), "ft_writeback": ("hO",),
                     "branch1_unbuffered": ("hO",), "edge_tag": ("hO",),
                     "k6_same_cycle_capture": ("hO",), "k6_same_cycle_issue": ("hO",),
                     "k6_timeout_keep": ("hO",), "ft_arming": ("hO",),
                     "k6_spare_after_arm": ("hO",)},
        "shape": ("hW", "hR", "hA"),
    },
    "ready_ft_edge_head": {
        "applies": {},
        "contract": {"engine_wf": ("hI",), "slot_requester": ("hok",),
                     "edge_timing": ("hedge",), "scan_ok": ("hscan",),
                     "fetch_order": ("hidxH",)},
        "shape": ("hO", "hA", "h0", "hfl", "hv"),
    },
    # OrderT (Wilson 11-20, K6 rulings 1a / 1b): the timeout word on the timeout path. Its one
    # per-image condition is the timeout's room (the waits and the fill under T)
    "ready_ft_timeout_T": {
        "applies": {"timeout_room": ("hn", "hC1", "hW1", "hC2", "hW2"),
                    # S3 (Wilson 11-25): hq2 / hold2 also a condition -- the requester stops
                    # behind the empty head after the no-swap writeback (sq_ok), so they hold
                    # only where both requests precede it (lane offset 0)
                    "req_before_wb": ("hq2", "hold2")},
        "contract": {"engine_wf": ("hI",), "engine_model": ("hT",),
                     "slot_requester": ("hok", "hq1", "hold1", "hq2", "hold2"),
                     "scan_ok": ("hF",), "timeout_order": ("hidx2", "hord")},
        "shape": ("hτ", "hnf", "hfl"),
    },
    # K6Ready (Wilson 11-29, S3 lift): ft_timeout_rr's run theorem. rr_room: hd (23 + B < d, from
    # T >= Rr + 26 + B by K6Resp.ft_window_margin) and hB (the window's charges, the certificate's
    # B); hW is Wf6 along the armed run (K6Arm.invA_run under OkA's contracts)
    "pc1_readyT6": {
        "applies": {"rr_room": ("hd", "hB")},
        "contract": {"slot_requester": ("hW",), "scan_ok": ("hW",), "ft_writeback": ("hW",),
                     "branch1_unbuffered": ("hW",), "k6_same_cycle_capture": ("hW",),
                     "k6_same_cycle_issue": ("hW",), "ft_arming": ("hW",),
                     "k6_spare_after_arm": ("hW",), "edge_tag": ("hW", "hsp", "hb0"),
                     "k6_timeout_keep": ("hW", "hkeep"), "k6_pc1_first": ("hpet",)},
        "shape": ("hy", "hnc", "harm", "hfl", "hend", "hh"),
    },
    # 12-06 K6 repoint (READY_RULES ft_timeout, lane offset 0): the swap case. req_before_wb: hv
    # (PC+1 the valid head at the writeback -- both words loaded before it, offset 0); hW is Wf6
    # along the armed run (K6Arm.invA_run under OkA's contracts); hkeep the timeout's keep
    "pc1_heldT6": {
        "applies": {"req_before_wb": ("hv",)},
        "contract": {"slot_requester": ("hW",), "scan_ok": ("hW",), "ft_writeback": ("hW",),
                     "branch1_unbuffered": ("hW",), "k6_same_cycle_capture": ("hW",),
                     "k6_same_cycle_issue": ("hW",), "ft_arming": ("hW",),
                     "k6_spare_after_arm": ("hW",), "edge_tag": ("hW",),
                     "k6_timeout_keep": ("hW", "hkeep")},
        "shape": ("hnc", "harm", "hfl", "hend"),
    },
    # 12-06 K6 repoint (READY_RULES ft_edge): the edge word on K6's armed run. No per-image
    # condition: hK is KeepTag (the kept index names the tagged slot word -- the edge tag and
    # K6's fetch order; measured on RTL-6 quick_b7), hW Wf6 at the edge, hnc / hhit the run's shape
    "ready_ft_edge_tagRun6": {
        "applies": {},
        "contract": {"edge_tag": ("hK", "hW"), "fetch_order": ("hK",),
                     "slot_requester": ("hW",), "scan_ok": ("hW",), "ft_writeback": ("hW",),
                     "branch1_unbuffered": ("hW",), "k6_same_cycle_capture": ("hW",),
                     "k6_same_cycle_issue": ("hW",), "ft_arming": ("hW",),
                     "k6_spare_after_arm": ("hW",), "k6_timeout_keep": ("hW",)},
        "shape": ("hnc", "hhit"),
    },
    # 12-06 K6P (the ARM's latches): the three FT run theorems on the RTL-side run. ft_window:
    # hF (every armed lane FT-latched, nothing halted), hpk (no park), hwd (no watchdog) over the
    # window -- branch_budget.ft_window_drop; every other premise as the K6 theorem's
    "pc1_heldP6": {
        "applies": {"req_before_wb": ("hv",), "ft_window": ("hF", "hpk", "hwd")},
        "contract": {"slot_requester": ("hW",), "scan_ok": ("hW",), "ft_writeback": ("hW",),
                     "branch1_unbuffered": ("hW",), "k6_same_cycle_capture": ("hW",),
                     "k6_same_cycle_issue": ("hW",), "ft_arming": ("hW",),
                     "k6_spare_after_arm": ("hW",), "edge_tag": ("hW",),
                     "k6_timeout_keep": ("hW", "hkeep")},
        "shape": ("hnc", "harm", "hfl", "hend"),
    },
    "pc1_readyP6": {
        "applies": {"rr_room": ("hd", "hB"), "ft_window": ("hF", "hpk", "hwd")},
        "contract": {"slot_requester": ("hW",), "scan_ok": ("hW",), "ft_writeback": ("hW",),
                     "branch1_unbuffered": ("hW",), "k6_same_cycle_capture": ("hW",),
                     "k6_same_cycle_issue": ("hW",), "ft_arming": ("hW",),
                     "k6_spare_after_arm": ("hW",), "edge_tag": ("hW", "hsp", "hb0"),
                     "k6_timeout_keep": ("hW", "hkeep"), "k6_pc1_first": ("hpet",)},
        "shape": ("hy", "hnc", "harm", "hfl", "hend", "hh"),
    },
    # POS-4 (12-06): ft_edge's run theorem -- hF is FTWinE (every armed lane FT, nothing halted);
    # the edge's own rebase is in the conclusion (ts = edge + off)
    "ready_ft_edge_tagP6H": {
        "applies": {"ft_window": ("hF", "hpk", "hwd")},
        "contract": {"edge_tag": ("hk", "hW"), "fetch_order": ("hk",),
                     "slot_requester": ("hW",), "scan_ok": ("hW",), "ft_writeback": ("hW",),
                     "branch1_unbuffered": ("hW",), "k6_same_cycle_capture": ("hW",),
                     "k6_same_cycle_issue": ("hW",), "ft_arming": ("hW",),
                     "k6_spare_after_arm": ("hW",), "k6_timeout_keep": ("hW",)},
        "shape": ("hnc", "hhit"),
    },
    "ready_ft_edge_tagP6": {
        "applies": {"ft_window": ("hF", "hpk", "hwd")},
        "contract": {"edge_tag": ("hk", "hW"), "fetch_order": ("hk",),
                     "slot_requester": ("hW",), "scan_ok": ("hW",), "ft_writeback": ("hW",),
                     "branch1_unbuffered": ("hW",), "k6_same_cycle_capture": ("hW",),
                     "k6_same_cycle_issue": ("hW",), "ft_arming": ("hW",),
                     "k6_spare_after_arm": ("hW",), "k6_timeout_keep": ("hW",)},
        "shape": ("hnc", "hhit"),
    },
    # CloseBKSpan (Wilson 11-21, span ruling; PREMISES widening): the per-lane bound closed on
    # the bridged run in span form -- the composition's L4 closure. Per-image: the non-arming
    # writebacks' R + 3 gap (lane-cert check 22), the span checker's premise and the
    # certificate's fixpoint (branch_budget._decisions, lane_cert.span_min); hS = 0 rests on
    # the three scheduler contracts
    "wb_closeBK_span_K11": {
        "applies": {"nonarm_gap": ("hgap",), "span_min": ("hm1", "hspan"),
                    "span_fixpoint": ("hG", "hK")},
        "contract": {"edge_timing": ("hedge",), "disp_released_only": ("hwin",),
                     "sched_bprime": ("hb",), "sched_names_ready": ("hws",),
                     "head_at_release": ("hhead",), "sched_k11": ("hK11",)},
        "shape": ("hA", "h0", "h0ts", "h0reb"),
        # the conclusion's antecedents: t < T, P.live y, IsWB y (unnamed arrows)
        "anon": 3,
    },
    # ReadyBK (hRdy, 11-22): the six ready_*_T on the flush run. Their per-image premises are the
    # _T theorem's own (inside Rdy*, listed under the _T entry above); here the lift's: the
    # requester, the start's well-formedness, the flushes' FlushOk, and the stretch t lies in
    "ready_pc1_plain_BK": {
        "applies": {},
        "contract": {"slot_requester": ("hok",), "engine_wf": ("hI",), "scan_ok": ("hF",)},
        "shape": ("hstr",),
    },
    "ready_pc2_plain_BK": {
        "applies": {},
        "contract": {"slot_requester": ("hok",), "engine_wf": ("hI",), "scan_ok": ("hF",)},
        "shape": ("hstr",),
    },
    "ready_pc2_arm_BK": {
        "applies": {},
        "contract": {"slot_requester": ("hok",), "engine_wf": ("hI",), "scan_ok": ("hF",)},
        "shape": ("hstr",),
    },
    "ready_pc1_spare_BK": {
        "applies": {},
        "contract": {"slot_requester": ("hok",), "engine_wf": ("hI",), "scan_ok": ("hF",)},
        "shape": ("hstr",),
    },
    "ready_pc2_plain_spare_BK": {
        "applies": {},
        "contract": {"slot_requester": ("hok",), "engine_wf": ("hI",), "scan_ok": ("hF",)},
        "shape": ("hstr",),
    },
    "ready_pc2_arm_spare_BK": {
        "applies": {},
        "contract": {"slot_requester": ("hok",), "engine_wf": ("hI",), "scan_ok": ("hF",)},
        "shape": ("hstr",),
    },
    # ChainBK (11-22, the runBK flush lemma; on EngBK.rel since K4): the release chain with an
    # arming writeback counted as the checker's ARM gap gA. hgw (gA <= dly + ext, less the rebase's
    # cycle; the timeout path) and hge (release + gA <= edge + 1, the edge path) are the ARM gap's
    # per-image facts -- the earliest edge after a
    # release is the peer premise lane_cert prices (premises: arm_floor / arm_j), NOT contract
    # K10 (edge_timing is hedge: the edge after the ARM's writeback)
    "rel_chainBK_ge": {
        "applies": {"arm_gap": ("hgw", "hge")},
        "contract": {"edge_timing": ("hedge",)},
        "shape": ("hA", "h0a", "hwa"),
    },
    # ---- item 5 (12-07): the K6 composition's endpoints (slot_on_composition_k6), the K6
    # counterparts of the BK entries above plus K6's own timeout / edge / tag steps ----
    # K6Rdy: the six rules lifted to K6's armed run. hS (K6Stretch) bundles Wf6 at every cycle
    # (the K6 contracts, as pc1_heldT6's hW) and the stretch's QuietY / spare / buffer shape;
    # the per-image premises are the _T theorem's own, inside Rdy* (listed under the _T entry)
    **{t: {"applies": {}, "contract": _wf6_contract("hS"), "shape": ("hS",)}
       for t in ("ready_pc1_plain_K6", "ready_pc2_plain_K6", "ready_pc2_arm_K6",
                 "ready_pc1_spare_K6", "ready_pc2_plain_spare_K6", "ready_pc2_arm_spare_K6")},
    # K6Edge: ft_edge with the edge word in a slot by c (hin: held by the edge is the
    # certificate's ft_edge timing, FlushKeep.ft_edge_margin_scan; its index kt, fetch order)
    "ready_ft_edge_K6": {
        "applies": {"ft_edge_margin": ("hin",)},
        "contract": dict(_wf6_contract("hW"), fetch_order=("hin",)),
        "shape": ("hcf", "hnc", "harm", "hfl", "hhit"),
    },
    # K6Keep: ft_edge from the tag (hk: KeepTagAt, the edge tag and fetch order, as
    # ready_ft_edge_tagRun6's hK; TagUniq.keepTagAt_unique: it names one index)
    "ready_ft_edge_tag6": {
        "applies": {},
        "contract": dict(_wf6_contract("hW"), edge_tag=("hW", "hk"), fetch_order=("hk",)),
        "shape": ("hnc", "hhit"),
    },
    # K6Disarm: the per-lane response bound on K6's run (wb_closeBK_span_K11's counterpart), the
    # FALLTHROUGH disarms counted (piece 1d'): nD / GD / S are check 18's _disarm_S
    "wb_closeA_D": {
        "applies": {"nonarm_gap": ("hgap",), "span_min": ("hm1", "hspan"),
                    "span_fixpoint": ("hG", "hK"), "disarm_s": ("hnD1", "hspanD", "hGD", "hSD")},
        "contract": {"disp_released_only": ("hwin",), "sched_bprime": ("hb",),
                     "sched_names_ready": ("hws",), "head_at_release": ("hhead",),
                     "sched_k11": ("hK11",)},
        "shape": ("hR", "h0", "h0rel", "h0a", "h0reb"),
        # the conclusion's antecedents: P.live y, IsWB y (unnamed arrows)
        "anon": 2,
    },
    # K6HeadClose (step 2, 12-15): wb_closeA_D with hhead discharged (head_at_release_K6 proved
    # alongside). applies: wb_closeA_D's four, plus head_cert_on_time -- the stretch certificate
    # (GapRunT's CertT less hR / hlate) with lateness 0 on every stretch of each live lane (no
    # late word: lane_cert.certificate's lat = 0 on that lane) -- and rr_room, each arming window
    # that reaches its deadline armed either swapped or meets S3b's no-swap window with
    # 23 + B < deadline (pc1_readyT6's hd / hB; its hpet / hsp ride in hwinA). contract: the
    # scheduler's three, the K6 run contracts (hW, as pc1_heldT6's), the tag's provenance (hT),
    # an FT writeback arms (hft), the edge word at each end (hedge: KeepTag + the timeout keep)
    **{t: {
        "applies": {"nonarm_gap": ("hgap",), "span_min": ("hm1", "hspan"),
                    "span_fixpoint": ("hG", "hK"), "disarm_s": ("hnD1", "hspanD", "hGD", "hSD"),
                    "head_cert_on_time": ("hC0", "hCf"), "rr_room": ("hwinA",)},
        "contract": dict(_wf6_contract("hW"),
                         disp_released_only=("hwin",), sched_bprime=("hb",),
                         sched_names_ready=("hws",), sched_k11=("hK11",),
                         slot_requester=("hW", "hok"), edge_tag=("hW", "hT", "hedge", "hwinA"),
                         ft_arming=("hW", "hft"), fetch_order=("hedge",),
                         k6_timeout_keep=("hW", "hedge"), k6_pc1_first=("hwinA",)),
        "shape": ("h0", "h0rel", "h0a", "h0reb", "h0p", "hk0", "hn0", "hH0") + extra,
        # the conclusion's antecedents (unnamed arrows)
        "anon": anon}
       for t, extra, anon in (("wb_closeA_D_head", (), 2), ("head_at_release_K6", (), 3),
                              ("hR_stretchA_D_head", ("hy",), 2))},
    # K6Late (step 2b, 12-15): wb_closeA_D_head / head_at_release_K6 with late words. applies: the
    # same classes with the lateness carried -- nonarm_gap (hgap: K + lat + 3 + reb <= gap, check
    # 22's gap >= Rr + 3 with Rr = lat + rbase), span_min / span_fixpoint (hspan's bound and hG:
    # K y + K z + lat z <= G z, branch_budget._decisions' rmax z), and head_cert_late in place of
    # head_cert_on_time: the stretch certificate with Rr = K + 1 + lat and L = lat of the next
    # word (hC0, hCf; lane_cert.certificate's lat), lat constant off retirements and edges (hlat).
    # contract: wb_closeA_D_head's
    **{t: {
        "applies": {"nonarm_gap": ("hgap",), "span_min": ("hm1", "hspan"),
                    "span_fixpoint": ("hG", "hK"), "disarm_s": ("hnD1", "hspanD", "hGD", "hSD"),
                    "head_cert_late": ("hlat", "hC0", "hCf"), "rr_room": ("hwinA",)},
        "contract": dict(_wf6_contract("hW"),
                         disp_released_only=("hwin",), sched_bprime=("hb",),
                         sched_names_ready=("hws",), sched_k11=("hK11",),
                         slot_requester=("hW", "hok"), edge_tag=("hW", "hT", "hedge", "hwinA"),
                         ft_arming=("hW", "hft"), fetch_order=("hedge",),
                         k6_timeout_keep=("hW", "hedge"), k6_pc1_first=("hwinA",)),
        "shape": ("h0", "h0rel", "h0a", "h0reb", "h0p", "hk0", "hn0", "hH0"),
        # the conclusion's antecedents (unnamed arrows)
        "anon": anon}
       for t, anon in (("wb_closeA_D_late", 2), ("head_late_K6", 4))},
    # K6Rel (step 2c, 12-15): wb_closeA_D_late / head_late_K6 restated so lane_cert's own numbers
    # discharge them -- gate_lane_cert check 13r evaluates each class below on every
    # window-certified image's generic lanes (CLOSE_EVAL): rr_base (hRr: K + lat <= Rr + 1, hRrT:
    # K + lat <= Rr on the first writeback after a timeout -- Rr = lat + R + xr, R = K - 1, xr = 1
    # on an FT ARM's PC+1), head_cert_rel (hlat, hC0, hCf: CertCR with lane_cert's Rr / Z / lat
    # on the release gaps), nonarm_gap (hgap: Rr + 3 + rebase <= gap, check 22 on the release
    # gap), span_min / span_fixpoint (per pair: m(y, z) = branch_budget._decisions, G its span on
    # the release gaps, hG: K y + Rr z <= G y z, hK: 3 M + S + 3 <= K). disarm_s and rr_room are
    # not evaluated there (CLOSE_NOT_EVAL says where they are / why not). contract: as K6Late
    **{t: {
        "applies": {"nonarm_gap": ("hgap",), "span_min": ("hm1", "hspan"),
                    "span_fixpoint": ("hG", "hK"), "disarm_s": ("hnD1", "hspanD", "hGD", "hSD"),
                    "head_cert_rel": ("hlat", "hC0", "hCf"), "rr_base": ("hRr", "hRrT"),
                    "rr_room": ("hwinA",)},
        "contract": dict(_wf6_contract("hW"),
                         disp_released_only=("hwin",), sched_bprime=("hb",),
                         sched_names_ready=("hws",), sched_k11=("hK11",),
                         slot_requester=("hW", "hok"), edge_tag=("hW", "hT", "hedge", "hwinA"),
                         ft_arming=("hW", "hft"), fetch_order=("hedge",),
                         k6_timeout_keep=("hW", "hedge"), k6_pc1_first=("hwinA",)),
        "shape": ("h0", "h0rel", "h0a", "h0reb", "h0p", "hk0", "hn0", "hH0"),
        # the conclusion's antecedents (unnamed arrows)
        "anon": anon}
       for t, anon in (("wb_closeA_D_rel", 2), ("head_rel_K6", 4))},
    # K6Prio (step 2c task 2, 12-15): the USB lane's response on K6 (prio_resp's counterpart).
    # applies: usb_rr_base (hRr: lat + 2 <= Rr, hRrT: lat + 3 <= Rr on the first writeback after
    # a timeout -- lane_cert's USB Rr = lat + 2 + tail + xr), usb_gap (hgap: Rr + 3 + rebase <= gap
    # on the release), usb_cert_rel (hlat, hC0, hCf: CertCR with lane_cert's USB Rr / Z / lat) and
    # rr_room (hwinA). gate_lane_cert check 13r evaluates the first three on every
    # window-certified USB image (USB_EVAL; USB_CERT_REL_OPEN empty since the 12-15 word_gaps fix).
    # contract: the priority (hpri: usb_priority_k6), (b') for the armed head, the K6 run contracts
    **{t: {
        "applies": {"usb_rr_base": ("hRr", "hRrT"), "usb_gap": ("hgap",),
                    "usb_cert_rel": ("hlat", "hC0", "hCf"), "rr_room": ("hwinA",)},
        "contract": dict(_wf6_contract("hW"), usb_priority_k6=("hpri",), sched_bprime=("hb",),
                         slot_requester=("hW", "hok"), edge_tag=("hW", "hT", "hedge", "hwinA"),
                         ft_arming=("hW", "hft"), fetch_order=("hedge",),
                         k6_timeout_keep=("hW", "hedge"), k6_pc1_first=("hwinA",)),
        "shape": ("h0", "hu", "h0rel", "h0a", "h0p", "hk0", "hn0", "hH0"),
        # the conclusion's antecedents (unnamed arrows)
        "anon": anon}
       for t, anon in (("wb_prio_K6", 1), ("head_prio_K6", 3))},
    # K6Usb (step 2d, 12-15): the closure on a USB image -- K6Rel's classes asked of the lanes
    # other than the USB lane u (rr_base, nonarm_gap, span_min, span_fixpoint, disarm_s: each
    # premise quantified over y != u), K6Prio's classes for u (usb_rr_base: hRrU / hRrTU,
    # usb_gap: hgapU), the release-term certificate for every live lane (hlat / hC0 / hCf: the
    # generic lanes' head_cert_rel and the USB lane's usb_cert_rel), rr_room (hwinA), and the
    # USB lane's pick lag usb_pick_lag (hKu: 4 <= K u, prio_pickA's release + 2 -- the K u that
    # hGD reads for the other lanes' disarm count). gate_lane_cert check 13r places every class.
    # contract: K6Rel's less sched_k11 (no hK11: it contradicts hpri, k11_prio_unsat), plus the
    # priority (hpri: usb_priority_k6)
    **{t: {
        "applies": {"nonarm_gap": ("hgap",), "span_min": ("hm1", "hspan"),
                    "span_fixpoint": ("hG", "hK"), "disarm_s": ("hnD1", "hspanD", "hGD", "hSD"),
                    "head_cert_rel": ("hlat", "hC0", "hCf"), "rr_base": ("hRr", "hRrT"),
                    "rr_room": ("hwinA",), "usb_rr_base": ("hRrU", "hRrTU"),
                    "usb_gap": ("hgapU",), "usb_cert_rel": ("hlat", "hC0", "hCf"),
                    "usb_pick_lag": ("hKu",)},
        "contract": dict(_wf6_contract("hW"),
                         disp_released_only=("hwin",), sched_bprime=("hb",),
                         sched_names_ready=("hws",), usb_priority_k6=("hpri",),
                         slot_requester=("hW", "hok"), edge_tag=("hW", "hT", "hedge", "hwinA"),
                         ft_arming=("hW", "hft"), fetch_order=("hedge",),
                         k6_timeout_keep=("hW", "hedge"), k6_pc1_first=("hwinA",)),
        "shape": ("h0", "h0rel", "h0a", "h0reb", "h0p", "hk0", "hn0", "hH0"),
        # the conclusion's antecedents (unnamed arrows)
        "anon": anon}
       for t, anon in (("wb_closeA_D_usb", 2), ("head_usb_K6", 4))},
    # K6Close: the release chain (rel_chainBK_ge's counterpart); no edge-timing premise on K6
    "rel_chainA_ge": {
        "applies": {"arm_gap": ("hgw", "hge")},
        "contract": {},
        "shape": ("hR", "h0", "h0a", "hwa"),
    },
    # K6Restart: the restart's release and its two margins (start_rel_runBK / hZS0_runBK /
    # hHS0_runBK); hlag, the timeout's lag behind the release, enters the restart margin
    # (lane_cert.restart_margins), 0 after an edge (hlag_hitT6)
    "start_relT6": {
        "applies": {"restart_margin": ("hlag",)},
        "contract": {},
        "shape": ("he", "hlast"),
    },
    "hZS0_runBT6": {
        "applies": {"restart_margin": ("hlag", "hzm")},
        "contract": {},
        "shape": ("hft", "he", "hlast"),
        # the conclusion's antecedents (w0 < .., IsRet, cnt = 0, held = 1)
        "anon": 4,
    },
    "hHS0_runBT6": {
        "applies": {"restart_margin": ("hlag", "hhm")},
        "contract": {},
        "shape": ("hft", "he", "hlast"),
        "anon": 4,
    },
    "hlag_hitT6": {
        "applies": {},
        "contract": {},
        "shape": ("hh",),
        # the conclusion's antecedent: the timeout (unnamed arrow)
        "anon": 1,
    },
    # K6Tmo: the response bound across an FT timeout (xr = 1). hK is the fixpoint K = 3M + S + 3
    # (branch_budget, Kn); hM the window's other-lane decisions (span counts), hS its no-decision
    # cycles = the disarms (_disarm_S); hfree from the non-arm gap (K6Free.hfree_runA)
    "wb_bound_tmoA": {
        "applies": {"span_fixpoint": ("hK",), "span_min": ("hM",), "disarm_s": ("hS",),
                    "nonarm_gap": ("hfree",)},
        "contract": {},
        "shape": ("hR", "h0m", "h0rel", "hwb", "harm", "hq", "htm", "hun"),
    },
    # K6Pc2 / K6Wait: PC+2's head after an edge and PC+1's capture, within 23 + B. hB the
    # window's charges (the certificate's B: rr_room, as pc1_readyT6); hpet no tagged issue of y
    # in the window (k6_pc1_first), hsp a tagged fetch of y finds its spare empty (edge_tag)
    "pc2_edge_headT6": {
        "applies": {"rr_room": ("hB",)},
        "contract": dict(_wf6_contract("hW"), edge_tag=("hW", "hsp"), k6_pc1_first=("hpet",)),
        "shape": ("hy", "h0", "hhit"),
    },
    "pc1_capturedT6": {
        "applies": {"rr_room": ("hB",)},
        "contract": _wf6_contract("hW"),
        "shape": ("hy", "hfl", "hh", "hb"),
    },
    # TagUniq (item 4): at most one tagged word per lane along the run. hU the start's invariant
    # (the reset: tagU_untagged); the per-step PetFresh is the conclusion's antecedent -- the
    # edge_tag contract (pedge, the replay's pett), measured on 58 RTL-6 traces
    "tagU_run": {
        "applies": {},
        "contract": {},
        "shape": ("hU",),
        "anon": 1,
    },
}
#: RestartZS (hZS, 11-22): the stretch after y's last flush (hft, hfl, hedge, hlast: shape) and
#: check 20's margins at its first retirement (applies restart_margin); conclusions Pi-shaped
PREMISES.update({
    "start_rel_runBK": {
        "applies": {},
        "contract": {"slot_requester": ("hok",), "engine_wf": ("hI",), "scan_ok": ("hF",)},
        "shape": ("hft", "hfl", "hedge", "hlast"),
        "anon": 1,
    },
    "hZS0_runBK": {
        "applies": {"restart_margin": ("hzm",)},
        "contract": {"slot_requester": ("hok",), "engine_wf": ("hI",), "scan_ok": ("hF",)},
        "shape": ("hft", "hfl", "hedge", "hlast"),
        "anon": 4,
    },
    "hHS0_runBK": {
        "applies": {"restart_margin": ("hhm",)},
        "contract": {"slot_requester": ("hok",), "engine_wf": ("hI",), "scan_ok": ("hF",)},
        "shape": ("hft", "hfl", "hedge", "hlast"),
        "anon": 4,
    },
})
#: EdgeBuf (K3's buffer clause, 11-22): the run from a primed start (hI, hO: shape), the flushes'
#: FlushOk (scan_ok), K3(a)'s keep (hkeep: fetch_order, as OrderK's) and the edge word present (hE)
PREMISES.update({
    "edge_word_not_buffered_runBK": {
        "applies": {},
        "contract": {"slot_requester": ("hok",), "scan_ok": ("hF",), "fetch_order": ("hkeep",)},
        "shape": ("hI", "hO"),
    },
    "edge_word_held_runBK": {
        "applies": {},
        "contract": {"slot_requester": ("hok",), "scan_ok": ("hF",), "fetch_order": ("hkeep",)},
        "shape": ("hI", "hO", "hE"),
    },
})
#: step 2e (12-15): the K11-free counterparts (K6Nk / CloseBKNk) of the premise-listed theorems
#: that took hK11 -> their originals. Each asks its original's premises less hK11 (contract
#: sched_k11 dropped); the bridged run's also asks hD, the masked-pick budget (applies disarm_s:
#: branch_budget._disarm_S's FALLTHROUGH disarm stalls), in place of S = 0. The binder walk
#: (check 6) compares each derived list with the signature, so a premise the copy got wrong is red
NK_OF = {"wb_closeA_D_nk": "wb_closeA_D", "wb_closeA_D_head_nk": "wb_closeA_D_head",
         "head_at_release_K6_nk": "head_at_release_K6",
         "hR_stretchA_D_head_nk": "hR_stretchA_D_head", "wb_closeA_D_late_nk": "wb_closeA_D_late",
         "head_late_K6_nk": "head_late_K6", "wb_closeA_D_rel_nk": "wb_closeA_D_rel",
         "head_rel_K6_nk": "head_rel_K6", "wb_closeBK_span_K11_nk": "wb_closeBK_span_K11"}
#: premises an _nk theorem asks beyond its original's: {theorem: {applies class: binders}}
NK_EXTRA = {"wb_closeBK_span_K11_nk": {"disarm_s": ("hD",)}}
for _nk, _orig in NK_OF.items():
    assert PREMISES[_orig]["contract"].get("sched_k11") == ("hK11",), _orig
    PREMISES[_nk] = dict(
        PREMISES[_orig],
        applies=dict(PREMISES[_orig]["applies"], **NK_EXTRA.get(_nk, {})),
        contract={c: b for c, b in PREMISES[_orig]["contract"].items() if c != "sched_k11"})
#: step 2f (12-15): the closures with untimed arms never picked (K6Timed) -> the closures they
#: restate. Each asks its original's premises with disarm_s less hnD1 (hspanD over timed arming
#: ends; gate_lane_cert check 13r evaluates the class on every window-certified image) and the
#: contract untimed_unreleased (hut: an armed untimed lane is not released). Check 6's binder
#: walk compares each derived list with the Lean signature
T_OF = {"wb_closeA_D_rel_t": "wb_closeA_D_rel_nk", "head_rel_K6_t": "head_rel_K6_nk",
        "wb_closeA_D_usb_t": "wb_closeA_D_usb", "head_usb_K6_t": "head_usb_K6"}
for _t, _orig in T_OF.items():
    assert PREMISES[_orig]["applies"].get("disarm_s") == ("hnD1", "hspanD", "hGD", "hSD"), _orig
    PREMISES[_t] = dict(
        PREMISES[_orig],
        applies=dict(PREMISES[_orig]["applies"], disarm_s=("hspanD", "hGD", "hSD")),
        contract=dict(PREMISES[_orig]["contract"], untimed_unreleased=("hut",)))
#: a2/dstar (12-24): the _t closures with the decision count by EDF (K6Edf) -> the _t closures.
#: Each asks its original's premises with span_min less hm1 and span_fixpoint replaced by
#: span_edf (hGe: ds y + Rr z + 2 <= ds z + G y z, window-independent; hK: 3 M + S + 3 <= K), and
#: the contract edf_order (hedf: the RTL's EDF with ties). dstar_k6 is head_rel_K6_edf at lat = 0
#: (no hlat; the certificate on time, hC0 / hCf); dstar20_k6 is dstar_k6 at the D* = 20 numbers,
#: its scope dstar20_scope (hdly: every delay >= 20; hnoend / hnotmo: no edge, no timeout)
EDF_OF = {"wb_closeA_D_rel_edf": "wb_closeA_D_rel_t", "head_rel_K6_edf": "head_rel_K6_t"}
for _e, _orig in EDF_OF.items():
    _ap = dict(PREMISES[_orig]["applies"])
    assert _ap.pop("span_min") == ("hm1", "hspan") and _ap.pop("span_fixpoint") == ("hG", "hK"), _orig
    PREMISES[_e] = dict(
        PREMISES[_orig],
        applies=dict(_ap, span_min=("hm1", "hspan"), span_edf=("hGe", "hK")),
        contract=dict(PREMISES[_orig]["contract"], edf_order=("hedf",)))
#: 12-27: K6Grid (the grid route on K6's armed run, GridPack / MixedClose's) -> the EDF closures.
#: Each asks its original's premises -- hm1 / hspan / hGe / hK now of the lanes other than y0 --
#: plus grid_route (hK0, hpack0, hprice, hg0, hQ: y0's window count from the other lanes' release
#: grid, PackBound evaluated exactly, gate_lane_cert check 13r) and grid_scope (hnoarm, hreb0: no
#: ARM word on any lane, so no lane is armed and no rebase bit is set)
GRID_OF = {"wb_closeA_D_rel_grid": "wb_closeA_D_rel_edf", "head_rel_K6_grid": "head_rel_K6_edf"}
for _g, _orig in GRID_OF.items():
    PREMISES[_g] = dict(
        PREMISES[_orig],
        applies=dict(PREMISES[_orig]["applies"], grid_route=("hK0", "hpack0", "hprice", "hg0", "hQ"),
                     grid_scope=("hnoarm", "hreb0")))
#: 12-27: K6GapL (the gap up to the next job's lateness) -> the _t closures. Each asks its
#: original's premises with nonarm_gap replaced by nonarm_gap_late (hgap's middle case: a writeback
#: that does not arm meets Rr + 3 + reb <= dly + ext + lat of the job it opens; gate_lane_cert
#: check 13r evaluates it)
GL_OF = {"wb_closeA_D_rel_gl": "wb_closeA_D_rel_t", "head_rel_K6_gl": "head_rel_K6_t"}
for _g, _orig in GL_OF.items():
    _ap = dict(PREMISES[_orig]["applies"])
    assert _ap.pop("nonarm_gap") == ("hgap",), _orig
    PREMISES[_g] = dict(PREMISES[_orig], applies=dict(_ap, nonarm_gap_late=("hgap",)))
PREMISES["dstar_k6"] = dict(
    PREMISES["head_rel_K6_edf"],
    applies=dict(PREMISES["head_rel_K6_edf"]["applies"], head_cert_rel=("hC0", "hCf")),
    anon=3)
PREMISES["dstar20_k6"] = dict(
    PREMISES["dstar_k6"],
    applies={"span_min": ("hspan",), "head_cert_rel": ("hC0", "hCf"), "rr_room": ("hwinA",),
             "dstar20_scope": ("hdly", "hnoend", "hnotmo")},
    contract={c: b for c, b in PREMISES["dstar_k6"]["contract"].items()
              if c != "untimed_unreleased"})
#: DStarB0 (a2/dstar): B = 0 proved on a plain program (nocharge_plain), and dstar_k6 with it
#: (dstar_k6_b0): dstar_k6's premises with hC0 / hCf replaced by the certificate's arithmetic
#: given the zero budget (hCert) and the plain scope (plain_scope: no arming, no edge, no rebase,
#: no slot request; branch 1's target released with an empty head the cycle before -- pf_q)
for _b, _anon in (("nocharge_plain", 0), ("dstar_k6_b0", 3)):
    PREMISES[_b] = dict(
        PREMISES["dstar_k6"],
        applies=dict(PREMISES["dstar_k6"]["applies"], head_cert_rel=("hCert",),
                     plain_scope=("hunA", "hnoend", "hreb0", "hsq0", "h0b1", "hbr1")),
        anon=_anon)
#: K6HaltHeadP.closeA_joint_rel_t_PSH (12-25): the closure on the RTL-faithful run (runBPR6), lanes
#: halting. applies: wb_closeA_D_rel_t's classes (hwinP -- the NoSwapWinP window -- in rr_room's
#: place of hwinA), plus plain_restart_cert (hCp / hCe: the stretch certificate from a plain
#: edge, held at f + 1 or after the empty head's refill -- their start terms gate_lane_cert check
#: 20p), empty_edge_floor (hLe: check 13p) and nopark_scope (hpk: no lane ever parks -- PSH's
#: scope; check 20p counts the certified images in it). contract: the K6 run contracts (hW),
#: the scheduler's, the tag's provenance (hT, TagRun), the FT ARM facts (hftA / hftFT), untimed
#: arms (hut / hnt), and the RTL-run closure's own: the halt premises (hwinH / hsqH / hwd0 /
#: h0h), the refill window (hwinE) and the spare's tag at an empty-head plain edge (hnsE)
_PSH_APPLIES = {"nonarm_gap": ("hgap",), "span_min": ("hm1", "hspan"),
                "span_fixpoint": ("hG", "hK"), "disarm_s": ("hspanD", "hGD", "hSD"),
                "head_cert_rel": ("hlat", "hC0", "hCf"), "rr_base": ("hRr", "hRrT"),
                "rr_room": ("hwinP",), "plain_restart_cert": ("hCp", "hCe"),
                "empty_edge_floor": ("hLe",), "nopark_scope": ("hpk",)}
_PSH_CONTRACT = dict(_wf6_contract("hW"),
                     disp_released_only=("hwin",), sched_bprime=("hb",), sched_names_ready=("hws",),
                     slot_requester=("hW", "hok"), edge_tag=("hW", "hT", "hedge", "hwinP"),
                     ft_arming=("hW", "hftA", "hftFT"), fetch_order=("hedge",),
                     k6_timeout_keep=("hW", "hedge"), k6_pc1_first=("hwinP",),
                     untimed_unreleased=("hut", "hnt"), sched_live=("hwinH",),
                     requester_live=("hsqH",), no_watchdog=("hwd0",), start_live=("h0h",),
                     refill_window=("hwinE",), refill_spare=("hnsE",))
_PSH_SHAPE = ("h0", "h0rel", "h0a", "h0reb", "h0p", "hk0", "hn0", "hH0")
PREMISES["closeA_joint_rel_t_PSH"] = {"applies": _PSH_APPLIES, "contract": _PSH_CONTRACT,
                                      "shape": _PSH_SHAPE, "anon": 0}
#: K6FlagProgP.closeA_joint_rel_t_PSHFO (12-25): PSH with FLAG_WAIT -- hws replaced by hwsF (names
#: ready through the flag gate: flag_names_ready) and the acks from hoblig (flag_obligations,
#: ObligAcks since 12-26: each ack a POST already written back before the WAIT's cycle, or a SET
#: lane whose next writeback is the POST, derived by progress -- a program-order fact the
#: compiler discharges, placed, not evaluated here)
PREMISES["closeA_joint_rel_t_PSHFO"] = {
    "applies": dict(_PSH_APPLIES, flag_obligations=("hoblig",)),
    "contract": dict({c: b for c, b in _PSH_CONTRACT.items() if c != "sched_names_ready"},
                     flag_names_ready=("hwsF",)),
    "shape": _PSH_SHAPE, "anon": 0}
#: the M_LEAN_EDGE_BUFFERED plant (Wilson 11-22): BufEng's buffered word never loads and the buffer
#: never clears -- the edge word stays in the buffer. (file, [(text, replacement)])
EDGEBUF_PLANT = ("BufEng.lean", [
    ("def loadTo (x : EngB) (l : Lane) (s : Slot) : Bool :=\n  x.buf l && decide (s = !x.e.sel l) && !x.e.actv l s",
     "def loadTo (x : EngB) (l : Lane) (s : Slot) : Bool :=\n  false && (x.buf l && decide (s = !x.e.sel l) && !x.e.actv l s)"),
    ("  else if (x.buf l && !x.e.spareValid l) = true then false\n",
     "  else if (x.buf l && !x.e.spareValid l) = true then x.buf l\n"),
])
#: the M_LEAN_SWAP_ALWAYS plant (K12 Part A): the RTL step flips the select at every retiring
#: writeback, the no-swap ignored. (file, [(text, replacement)])
SWAP_PLANT = ("RtlStep.lean", [
    ("  if nw l = true then x.e.sel l else selNext P x.e l\n",
     "  selNext P x.e l\n"),
])
#: the M_LEAN_K6_UNTAGGED plant (option 2, S1a): ft_k6 no longer reads the spare's tag -- the
#: no-swap writeback may leave an untagged word behind the empty head. (file, [(text, replacement)])
K6_PLANT = ("RtlStepK.lean", [
    ("  !((X.x.e.actv l (!X.x.e.sel l) && !X.sedge l (!X.x.e.sel l)) ||\n",
     "  !((X.x.e.actv l (!X.x.e.sel l) && false) ||\n"),
])
#: the M_LEAN_K6_SURV_INDEX plant (option 2, S1b): the survive relabel removed -- the in-flight
#: index after a survive is no longer the lane's next. (file, [(text, replacement)])
K6S_PLANT = ("K6Spec.lean", [
    ("      psq := if X.survK fl tm k = true then Z.x.nr X.x.e.pl else Z.x.psq } }\n",
     "      psq := if X.survK fl tm k = true then Z.x.psq else Z.x.psq } }\n"),
])
#: the M_LEAN_K6_NOARM plant (option 2, S2): stepBT6 without the arming. (file, [(text, repl)])
K6A_PLANT = ("K6Spec.lean", [
    ("      else if A.arms P isArm l = true then true else A.armed l\n",
     "      else A.armed l\n"),
])
#: the M_LEAN_PREMISE_UNLISTED plant: (file, theorem, the signature text it extends, the binder)
#: ⚠ planted in a theorem NOTHING calls: a planted premise in a theorem with a caller breaks the
#: caller's build, so check 6 never runs (moved 11-22 from ready_pc1_plain_T, which ReadyBK now
#: calls)
PREMISE_PLANT = ("ReadyBK.lean", "ready_pc1_plain_BK",
                 "theorem ready_pc1_plain_BK (hok : SReqB P sreq)", "(hplant : (0 : Nat) = 0)")
PLANT_THM = "planted_by_gate"
#: gate_mutant_kills' scratch-mutant registry (ruling AC2): this gate is the killer
SCRATCH_MUTANTS = {
    "M_LEAN_SORRY": "a theorem proved by `sorry`, planted in a temp copy of the tree",
    "M_LEAN_AXIOM": "an axiom and a theorem using it, planted in a temp copy of the tree",
    "M_LEAN_CONST": "proof_constants.json's pending_slack moved by one, in a temp copy of the tree",
    "M_LEAN_PREMISE_UNLISTED": "an extra hypothesis planted in ready_pc1_plain_BK's signature, "
                               "in a temp copy of the tree",
    "M_LEAN_SWAP_ALWAYS": "SwapRen's RTL step flips the select at every retiring writeback (the "
                          "no-swap ignored), in a temp copy of the tree",
    "M_LEAN_EDGE_BUFFERED": "BufEng's buffered word never loads and the buffer never clears (the "
                            "edge word left in the buffer), in a temp copy of the tree",
    "M_LEAN_K6_UNTAGGED": "EngBK.ftk6 ignores the spare's tag (no swap with an untagged word in the "
                          "spare), in a temp copy of the tree",
    "M_LEAN_K6_SURV_INDEX": "stepBK6 without K5's survive relabel, in a temp copy of the tree",
    "M_LEAN_K6_NOARM": "stepBT6 (the armed run on K6's placement) without the arming, in a temp "
                       "copy of the tree",
}


def _strip_comments(src):
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    return re.sub(r"--[^\n]*", " ", src)


def scan(tree):
    """-> (sorry hits, axiom declarations), outside comments."""
    s, a = [], []
    d = os.path.join(tree, "JLane")
    for f in sorted(os.listdir(d)):
        if not f.endswith(".lean"):
            continue
        body = _strip_comments(open(os.path.join(d, f), encoding="utf-8").read())
        if re.search(r"\bsorry\b", body):
            s.append(f)
        if re.search(r"(?m)^\s*axiom\s", body):
            a.append(f)
    return s, a


def _binder_walk(thms):
    """Lean source: print `PREMISE <thm> <binder>` for every Prop binder of each theorem's type
    (forallTelescope, no unfolding: exactly the signature's binders), `NOTHM <thm>` if absent,
    then `PREMISES-DONE` (its absence means the walk did not run)."""
    lst = ", ".join("`JLane.%s" % t for t in thms)
    return ("open Lean Meta in\n#eval show MetaM Unit from do\n"
            "  for n in [%s] do\n"
            "    match (<- getEnv).find? n with\n"
            "    | none => IO.println s!\"NOTHM {n}\"\n"
            "    | some ci =>\n"
            "      forallTelescope ci.type fun xs _ => do\n"
            "        for x in xs do\n"
            "          let d <- x.fvarId!.getDecl\n"
            "          if <- isProp d.type then\n"
            "            IO.println s!\"PREMISE {n} {d.userName}\"\n"
            "  IO.println \"PREMISES-DONE\"\n" % lst)


def premise_problems(binders, done, premises=None):
    """check 6: each PREMISES theorem's listed binders against its signature's Prop binders"""
    premises = PREMISES if premises is None else premises
    if not done:
        return ["premise walk did not run (no PREMISES-DONE line)"]
    probs = []
    for thm, spec in sorted(premises.items()):
        if thm not in KEY:
            probs.append("premise list for %s, which is not in KEY" % thm)
        if thm not in binders:
            probs.append("premise list for %s: no such theorem in the build" % thm)
            continue
        listed = set(spec["shape"])
        for kind in ("applies", "contract"):
            for bs in spec[kind].values():
                listed |= set(bs)
        # ⚠ the walk's telescope runs on into a Pi-shaped CONCLUSION (`∀ t, t < T → ...`): those
        # arrows are unnamed (hygienic). Each spec declares how many it has (`anon`) and the
        # count must match exactly -- an unnamed premise added to a signature changes it (red)
        real = [b for b in binders[thm] if "_hyg" not in b]
        anon = len(binders[thm]) - len(real)
        if anon != spec.get("anon", 0):
            probs.append("%s has %d unnamed binder(s), its premise list declares %d"
                         % (thm, anon, spec.get("anon", 0)))
        for b in real:
            if b not in listed:
                probs.append("premise %s of %s is unlisted (not applies / contract / shape)"
                             % (b, thm))
        for b in sorted(listed - set(real)):
            probs.append("premise list for %s names %s, which its signature lacks" % (thm, b))
    return probs


def axioms(tree, names, prem_thms=()):
    """-> ({name: [axioms]}, missing names, raw output, {Lean constant: evaluated value},
    ({theorem: [Prop binder names]}, the binder walk ran))."""
    fd, path = tempfile.mkstemp(suffix=".lean", prefix="gate_lean_axioms_")
    with os.fdopen(fd, "w") as fh:
        fh.write("import Lean\nimport JLane\n"
                 + "".join("#print axioms JLane.%s\n" % n for n in names)
                 + "".join('#eval IO.println s!"CONST %s {JLane.%s}"\n' % (c, c)
                           for c in CONSTS.values())
                 + (_binder_walk(prem_thms) if prem_thms else ""))
    try:
        r = subprocess.run(["lake", "env", "lean", path], cwd=tree, capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
    finally:
        os.remove(path)
    out = r.stdout + r.stderr
    got = {}
    # a name in a nested namespace carries a dot (JLane.HoldInv.gap_rule)
    for m in re.finditer(r"'JLane\.([\w.]+)' depends on axioms: \[([^\]]*)\]", out):
        got[m.group(1)] = [x.strip() for x in m.group(2).split(",") if x.strip()]
    for m in re.finditer(r"'JLane\.([\w.]+)' does not depend on any axioms", out):
        got[m.group(1)] = []
    consts = {m.group(1): int(m.group(2)) for m in re.finditer(r"(?m)^CONST (\w+) (\d+)\s*$", out)}
    binders = {}
    for m in re.finditer(r"(?m)^PREMISE JLane\.(\w+) (\S+)\s*$", out):
        binders.setdefault(m.group(1), []).append(m.group(2))
    done = bool(re.search(r"(?m)^PREMISES-DONE\s*$", out))
    return got, [n for n in names if n not in got], out, consts, (binders, done)


def const_problems(tree, consts):
    """check 5: the Lean values against proof_constants.load() on THIS tree's JSON."""
    sys.path.insert(0, HERE)
    import proof_constants
    want = proof_constants.load(os.path.join(tree, "proof_constants.json"))
    probs = []
    for key, lean in CONSTS.items():
        if lean not in consts:
            probs.append("constant %s: no value evaluated in Lean" % lean)
        elif key not in want:
            probs.append("constant %s: proof_constants has no %r" % (lean, key))
        elif consts[lean] != want[key]:
            probs.append("constant %s = %d in Lean, %s = %d in proof_constants"
                         % (lean, consts[lean], key, want[key]))
    return probs


def judge(tree, names=KEY):
    probs = []
    r = subprocess.run(["lake", "build"], cwd=tree, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    if r.returncode != 0:
        return ["lake build failed: %s" % (r.stdout + r.stderr)[-300:]], {}
    r = subprocess.run(["lake", "build", "replay"], cwd=tree, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    if r.returncode != 0:
        probs.append("lake build replay failed: %s" % (r.stdout + r.stderr)[-300:])
    s, a = scan(tree)
    if s:
        probs.append("`sorry` in %s" % ", ".join(s))
    if a:
        probs.append("an `axiom` declaration in %s" % ", ".join(a))
    got, missing, raw, consts, (binders, done) = axioms(tree, names, tuple(sorted(PREMISES)))
    if missing:
        probs.append("no axiom report for %s (%s)" % (", ".join(missing), raw.strip()[-200:]))
    for n, ax in sorted(got.items()):
        extra = set(ax) - ALLOWED
        if extra:
            probs.append("%s depends on %s, outside {%s}" % (n, sorted(extra), ", ".join(sorted(ALLOWED))))
    probs += const_problems(tree, consts)
    probs += premise_problems(binders, done)
    got["_consts"] = consts
    got["_binders"] = binders
    return probs, got


CRLF, LF = chr(13) + chr(10), chr(10)


def _mutant_tree(kind):
    tmp = tempfile.mkdtemp(prefix="gate_lean_%s_" % kind)
    dst = os.path.join(tmp, "JLane")
    shutil.copytree(LEAN, dst)                    # .lake included: an incremental rebuild
    if kind == "const":
        import json
        jp = os.path.join(dst, "proof_constants.json")
        k = json.load(open(jp, encoding="utf-8"))
        k["pending_slack"] += 1
        with open(jp, "w", encoding="utf-8") as fh:
            json.dump(k, fh, indent=2)
        return tmp, dst
    if kind in ("edgebuf", "swap", "k6", "k6s", "k6a"):
        f, reps = {"edgebuf": EDGEBUF_PLANT, "swap": SWAP_PLANT, "k6": K6_PLANT,
                   "k6s": K6S_PLANT, "k6a": K6A_PLANT}[kind]
        p = os.path.join(dst, "JLane", f)
        src = open(p, encoding="utf-8").read().replace("\r\n", "\n")
        for a, b in reps:
            assert src.count(a) == 1, a
            src = src.replace(a, b)
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(src)
        return tmp, dst
    if kind == "replay":
        p = os.path.join(dst, "Replay.lean")
        src = open(p, encoding="utf-8").read().replace(CRLF, LF)
        a = "    cur := toLane r.cur" + LF
        i = src.index(a) + len(a)
        j = src.index("    npf := fun _ _ => false }", i) + len("    npf := fun _ _ => false }")
        src = src[:i - 1] + " }" + src[j:]
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(src)
        return tmp, dst
    if kind == "premise":
        f, _thm, sig, plant = PREMISE_PLANT
        p = os.path.join(dst, "JLane", f)
        src = open(p, encoding="utf-8").read()
        assert src.count(sig) == 1, sig
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(src.replace(sig, sig + " " + plant))
        return tmp, dst
    p = os.path.join(dst, "JLane", "SelfTimed.lean")
    src = open(p, encoding="utf-8").read().rstrip()
    assert src.endswith("end JLane")
    if kind == "sorry":
        plant = "theorem %s : (1 : Nat) = 2 := sorry\n" % PLANT_THM
    else:
        plant = "axiom planted_axiom : (1 : Nat) = 2\ntheorem %s : (1 : Nat) = 2 := planted_axiom\n" % PLANT_THM
    with open(p, "w", encoding="utf-8") as fh:
        fh.write(src[:-len("end JLane")] + plant + "\nend JLane\n")
    return tmp, dst


def main() -> int:
    # Lean's build output carries non-cp1252 characters (✔): a survived must-fire prints one, and
    # under a cp1252 console that print crashed the gate instead of reporting it (found 11-22)
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:                                   # noqa: BLE001
        pass
    print("Lean build audit: lean/JLane, %d published theorems, axioms within {%s}"
          % (len(KEY), ", ".join(sorted(ALLOWED))))
    probs, got = judge(LEAN)
    for n in KEY:
        print("    %-18s %s" % (n, got.get(n, "*** NO REPORT")))
    print("    constants (Lean = proof_constants): %s"
          % ", ".join("%s %s" % (c, v) for c, v in sorted(got.get("_consts", {}).items())))
    binders = got.get("_binders", {})
    for thm in sorted(PREMISES):
        spec = PREMISES[thm]
        print("    premises %-18s %d in the signature: applies {%s}; contract {%s}; shape %d"
              % (thm, len(binders.get(thm, ())), ", ".join(sorted(spec["applies"])),
                 ", ".join(sorted(spec["contract"])), len(spec["shape"])))
    for p in probs:
        print("  ***", p)
    for kind in ("sorry", "axiom", "const", "premise", "edgebuf", "swap", "k6", "k6s", "k6a",
                 "replay"):
        tmp, tree = _mutant_tree(kind)
        try:
            mp, _ = judge(tree, KEY + ((PLANT_THM,) if kind in ("sorry", "axiom") else ()))
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
        # each arm must be killed by ITS check: the sorry scan, the #print axioms limit
        # (not merely by the source grep for `axiom`), the constants comparison, and the
        # premise list (the planted binder named as unlisted)
        want = {"sorry": "`sorry` in", "axiom": "outside {", "const": "in proof_constants",
                "premise": "premise hplant of %s is unlisted" % PREMISE_PLANT[1],
                # the planted step breaks the invariants the lemma rests on: the tree no longer
                # builds (BufEng's WfB / OrdB proofs, EdgeBuf downstream)
                "edgebuf": "lake build failed",
                # sim_step's select no longer matches: the tree does not build
                "swap": "lake build failed",
                # Wf6's HeadFirst exception needs the tag ft_k6 reads: the tree does not build
                "k6": "lake build failed",
                # Ord6's flight clause needs the survive relabel: the tree does not build
                "k6s": "lake build failed",
                # ArmB's window lanes are armed by the no-swap writeback's arming
                "k6a": "lake build failed",
                # the replay executable no longer compiles; the library still builds
                "replay": "lake build replay failed"}[kind]
        name = {"premise": "PREMISE_UNLISTED", "edgebuf": "EDGE_BUFFERED",
                "swap": "SWAP_ALWAYS", "k6": "K6_UNTAGGED", "k6s": "K6_SURV_INDEX",
                "k6a": "K6_NOARM", "replay": "REPLAY"}.get(kind, kind.upper())
        hit = [p for p in mp if want in p]
        red = bool(hit)
        print("  must-fire M_LEAN_%-6s %s  %s" % (name, "RED (killed)" if red else "*** SURVIVED",
                                                  (hit[0] if hit else (mp[0] if mp else ""))[:100]))
        if not red:
            probs.append("must-fire M_LEAN_%s survived" % name)
    # the other direction, on the clean build's binders: a listed name the signature lacks
    stale = {t: dict(v, shape=tuple(v["shape"]) + (("hstale",) if t == PREMISE_PLANT[1] else ()))
             for t, v in PREMISES.items()}
    sp = premise_problems(binders, True, stale)
    red = any("names hstale, which its signature lacks" in p for p in sp)
    print("  premise list, stale name (other direction): %s  %s"
          % ("RED (caught)" if red else "*** NOT CAUGHT", (sp[0] if sp else "")[:100]))
    if not red:
        probs.append("a stale premise-list name was not caught")
    # the unnamed-binder count (11-22), on the clean build's binders: every theorem with an
    # `anon` count declared one too many -- each must be caught
    anon_thms = sorted(t for t, v in PREMISES.items() if v.get("anon"))
    off = {t: dict(v, anon=v.get("anon", 0) + 1) if t in anon_thms else v
           for t, v in PREMISES.items()}
    sp = premise_problems(binders, True, off)
    red = bool(anon_thms) and all(any(p.startswith("%s has " % t) and "unnamed binder" in p
                                      for p in sp) for t in anon_thms)
    print("  premise list, unnamed-binder count off by one: %s  %s"
          % ("RED (caught)" if red else "*** NOT CAUGHT", ", ".join(anon_thms) or "no anon spec"))
    if not red:
        probs.append("a wrong unnamed-binder count was not caught")
    if probs:
        print("GATE lean-build: FAILED (%d)" % len(probs))
        return 1
    print("GATE lean-build: PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
