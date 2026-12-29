"""rtl_contracts -- the run-level contract list (Wilson 11-19, the registry's premise check, step 2).

The run-level theorems behind READY_RULES (gate_lean_build.PREMISES) take two kinds of premise
besides the theorem's own events: the conditions a rule must establish per image ("applies",
compared by gate_lane_cert check 13) and CONTRACT premises -- properties of the hardware and the
run, the same for every rule. This file closes the chain for the second kind:

    theorem  ->  contract premise (PREMISES[thm]["contract"])  ->  RTL contract (CONTRACT_PREMISES)
             ->  that contract's RTL must-fire (RTL_CONTRACTS[...]["must_fire"])

gate_lane_cert check 21 turns red on (problems() below):
  - a contract premise some PREMISES theorem uses that is not listed here, or listed with no RTL
    contract;
  - a listed premise naming an RTL contract that RTL_CONTRACTS does not define;
  - an RTL contract with no must-fire entry, a must-fire "present" with no name, or a "present"
    must-fire not registered with its killer in gate_mutant_kills (KILLERS / SCRATCH);
  - a must-fire status other than "present" / "owed (RTL batch)".
Until the RTL exists a contract's must-fire is "owed (RTL batch)": the gap stays visible, never
blank. Agent 1: this list is the index for the RTL design note -- each K-contract there names the
premise it discharges (CONTRACT_PREMISES, read backwards).
"""
from __future__ import annotations

OWED = "owed (RTL batch)"
PRESENT = "present"

#: RTL contract -> what the RTL must do, the Lean it is modelled by, its must-fire.
#: must_fire: {"status": PRESENT, "name": <mutant registered in gate_mutant_kills>} or
#:            {"status": OWED, "name": None}
RTL_CONTRACTS = {
    "bufeng_cycle": {
        "what": "the lane's fetch path is BufEng cycle for cycle: a one-word buffer per lane "
                "(Wilson 11-20 depth ruling; 'depth 2' = two fetches per ARM), first fetch to "
                "the latched slot, a second into capSlot (head, spare, buffer), filed in capture "
                "order (HeadFirst); the replay compares the RTL's run against stepB",
        "lean": "BufEng.stepB / WfB (wfB_run)",
        # PRESENT (12-24): S_BUFENG_RR_REVERSE (the refill round robin's idle step walks the
        # lanes downward), a scratch copy of pe_engine; the K6 model replay (replay_k6) of its
        # tb_arm2 traces diverges -- test/run_contracts.py. The replay includes plain-ARM images
        # (parkpp, plain1, plain2: a plain edge keeps its spare, the RTL flushing only at a
        # FALLTHROUGH end), with the model-side must-fire M_RK6_PLAIN_FLUSH (step_b
        # PLAIN_FLUSH_MUT: the spare dropped at a plain edge) red on them
        "must_fire": {"status": PRESENT, "name": "S_BUFENG_RR_REVERSE"}},
    # K1-K6: must-fires PRESENT with the slot buffer's piece 3 (Wilson 11-22; entries updated by
    # agent 1 with the RTL, the DRIVE_SAMPLE precedent -- agent 2's file, theirs to reword).
    # ⭐ THE EDGE TAG IS THE RTL FORM OF hidxA's KEPT INDEX (the ARM's index + 1): one bit per
    # head / spare / buffer place (pe_engine `tg_s`, `tg_b`), set when the edge word (PC+2) is
    # filed and moved with it; the flush keeps the tagged word. Its own must-fire is
    # M_FT_TAG_LOST (the tag dropped on a buffer -> spare load), killed by test/run_ftflush.py.
    "K1": {
        "what": "at a FALLTHROUGH edge the edge word (its fetch index; in the RTL its edge tag) "
                "is kept, in a slot, the buffer, or being captured",
        "lean": "FlushKeep.edge_survives_flush, FlushKill.edge_survives_flushK",
        "must_fire": {"status": PRESENT, "name": "M_FT_DROP_EDGE"}},
    "K2": {
        "what": "every other word of the flushed lane (the timeout word and behind it) is cleared; "
                "the buffer is empty after the flush cycle",
        "lean": "FlushKeep.flush_keeps_only_edge / flush_drops_timeout / flush_buf_empty",
        "must_fire": {"status": PRESENT, "name": "M_FT_KEEP_TMO"}},
    "K3": {
        "what": "a word already in a slot stays in that slot (only the head select moves); a "
                "buffered edge word moves to the head in the flush cycle (reachable: an FT ARM "
                "captured during start-up whose writeback is delayed, Wilson 11-22)",
        "lean": "FlushKeep.flush_keep_slot",
        "must_fire": {"status": PRESENT, "name": "M_FT_LOAD_LATE"}},
    "K4": {
        "what": "the flushed lane is released the cycle after the edge (FlushStep.tsF)",
        "lean": "FlushKeep (K4), RestartB.restart_runBK",
        "must_fire": {"status": PRESENT, "name": "M_FT_REL_LATE"}},
    # K5 PER PATH (Wilson 11-24, agent 1's reading of 07a1150; the 11-22 ruling allowed it)
    "K5": {
        "what": "a fetch for the flushed lane in flight at a FALLTHROUGH flush, per path. At an "
                "EDGE: any fetch in P_REQ / P_WAIT is killed whatever word it carries (the edge "
                "word's own too: it is refetched, 5432); a P_CAP landing is kept iff it is the edge "
                "word. At a TIMEOUT: a fetch in P_REQ / P_WAIT is killed iff it is the edge word "
                "(PC+2) -- an in-flight PC+1 refill survives (4141); a P_CAP landing is dropped "
                "iff it is PC+2 (4142 slot / 4143 buffer). A killed fetch files nothing (the RTL's "
                "pkill); in flight under issue path (A) (Wilson 11-20): the held slot request plus "
                "REQ / WAIT",
        "issue_path": "(A) scan issue (Wilson 11-20)",
        "lean": "FlushKill.kill_files_nothing, RestartB.kill_prov_runBK; RTL-side step "
                "SwapRenK.stepBKKR (tm, per path): FtDrop.ft_tmo_kill / ft_tmo_spare / "
                "ft_edge_kill / kill_files_nothingR; model must-fires model/mf_k5.py (overkill, "
                "underkill)",
        "must_fire": {"status": PRESENT, "name": "M_FT_NO_PKILL"}},
    "K6": {
        # K6's PLACEMENT (Wilson 11-22, restated 11-24 -- it replaced the 11-20 "swap at the
        # timeout"; the RTL is on it: agent 1 11-24, pe_engine.v ft_k6 / cix / ft_kv)
        "what": "at an FT ARM's writeback the timeout word (PC+1) takes the head and the edge "
                "word (PC+2) is held as the spare: the freed slot takes PC+1 and the select does "
                "not flip while the spare holds or is receiving the edge word (no-swap, ft_k6); "
                "the edge word is never filed into the head (spare, else the buffer: cix = pedge "
                "? six). At a timeout nothing moves: the head already holds PC+1, and the held "
                "PC+2 is invalidated. At the edge the select flips to the spare-held edge word "
                "(K3: only the select moves); a buffered or capturing edge word goes into the "
                "head. This is hord: the edge word is never the head a retirement consumes. The "
                "fetch order stays edge word first. The model's spec engine (BufEng / OrderT) "
                "describes the same run with head and spare exchanged on a no-swap lane: the "
                "renaming (SwapRen / SwapRenK / RtlRun) maps the RTL-side run onto it, and its "
                "keep-flush at the timeout (the select moving to PC+1) is that mirror, not a "
                "swap in the RTL. If the path reaches PC+2 it is refetched normally (11-20 1a). "
                "PC+1 captured by the deadline is a lemma (from T >= FILL + L, ruling 1b), so no "
                "late PC+1 exists to kill. THE DROP COVERS A WORD THAT LEAVES THE BUFFER IN THAT SAME CYCLE (V2E1, "
                "Wilson 11-24): a buffered PC+2 the load moves into the emptied spare that cycle is "
                "dropped too -- the drop wins over the load for the winner. Must-fire (agent 1): "
                "PC+2 left valid after the swap, caught; V2E1's in 07a1150 (work/v2-final): the "
                "drop's same-cycle-load guard removed, killed by the start-up-order image "
                "run_ftflush.dw_image(1, 2, 8), timeout 2",
        "lean": "spec engine on K6's placement (option 2): K6Spec.stepBK6 (no-swap = ft_k6 on "
                "the state), K6Wf.wf6_step (Wf6: HeadFirst only behind a tagged spare); "
                "OrderT.ready_ft_timeout_T / ft_timeout_captured_T (READY_RULES ft_timeout): "
                "the swap is the keep-flush keeping PC+1; FtDrop.ft_tmo_one_word / "
                "ft_tmo_buf_empty (the flushed lane rebuilt from the start-of-cycle state, so the "
                "drop wins over the load by construction); lemma (a) ArmA.lemma_a_tag "
                "(placement on the RTL-side run with rule 1 in the engine; premises "
                "ft_placement, edge_tag); model must-fires model/mf_rule1.py and "
                "model/mf_v2e1.py "
                "(--fixed: one hand-built V2E1 state, caught every run; random: 42 / 1000)",
        "must_fire": {"status": PRESENT, "name": "M_FT_TMO_KEEP"}},
    "K7": {
        "what": "one fetch pointer per lane, shared by the slot fetches and the base refill; the "
                "replay compares fetch indices (Wilson 11-19)",
        "lean": "BufEng fetch indices (issue_index, order_kept); on the flushed run "
                "OrderK.ordBK_run",
        # PRESENT (12-24): S_K7_OWN_PTR (the slot requester's successor read from l_pc + 1 word,
        # its own pointer, not the shared l_fpc), a scratch copy of pe_engine; the engine's
        # SLOTORD assert reports the refetched word -- test/run_contracts.py (window: second
        # fetches on run_slotbuf's fcfs / usb / mask)
        "must_fire": {"status": PRESENT, "name": "S_K7_OWN_PTR"}},
    "issue_at_capture": {
        "what": "an ARM's slot request is raised in the CAP cycle of the ARM's own fetch, held as "
                "a flag, cycle by cycle, and issued by the next scan (Wilson 11-20 ruling: the "
                "wait at capture is rem .cap = 1, the 1 in P1B_FILL_SCAN; SLOT_WAIT_BASE = 3 "
                "bounds only requests raised outside the CAP cycle, which this design never "
                "raises). Must-fire (agent 1): a raise delayed by one cycle is caught -- the "
                "cycle-exact check measures the raise cycle, not only the arrival",
        "issue_path": "(A) scan issue (Wilson 11-20); in flight under (A): the held request "
                      "plus REQ / WAIT",
        "lean": "Slot.RaiseAtCapture / p1b_capture (from pst = .cap); "
                "SlotReadyB.slot_issue_cap_T / slot_issue_within_T (sreq requests y)",
        # PRESENT (12-24, named): M_SLOT_RAISE_LATE, the engine's SLOTRAISE assert, killed by
        # test/run_slotbuf.py on slotbuf_fcfs
        "must_fire": {"status": PRESENT, "name": "M_SLOT_RAISE_LATE"}},
    "slot_fcfs_capture": {
        "what": "the slot serves requesters first come, first served by capture: only lanes "
                "captured earlier are ahead of y",
        "lean": "ContendB.slot_wait_fcfs_two (hold: w = y or old w)",
        # PRESENT (12-24, named): M_SLOT_LIFO, SLOTFCFS, killed by test/run_slotbuf.py (slotbuf_usb)
        "must_fire": {"status": PRESENT, "name": "M_SLOT_LIFO"}},
    "slot_below_usb_rx": {
        "what": "the slot's priority is below USB receive only; nothing else preempts it",
        "lean": "Slot.slot_wait_bound / SlotForB (usb charged separately)",
        # PRESENT (12-24, named): M_SLOT_OVER_USB (the slot ahead of USB receive), SLOTUSB; the
        # other half, M_SLOT_BELOW_BR1 (another lane's branch 1 ahead of the slot), SLOTUSB too --
        # both killed by test/run_slotbuf.py
        "must_fire": {"status": PRESENT, "name": "M_SLOT_OVER_USB"}},
    "no_fetch_past_branch": {
        "what": "no slot fetch while the lane holds a no-prefetch (branch) word: the requester "
                "is BufEng.SReqB (Wilson 11-19)",
        "lean": "BufEng.SReqB (hq2 / hold2 dischargeable only for a non-npf PC+1)",
        # PRESENT (12-24, named): M_SLOT_PAST_NPF, SLOTNPF, killed by test/run_slotbuf.py (slotbuf_npf)
        "must_fire": {"status": PRESENT, "name": "M_SLOT_PAST_NPF"}},
    # K12 (Wilson 11-22; entry added by agent 1 with the RTL, the DRIVE_SAMPLE precedent --
    # agent 2's file, theirs to reword)
    "K12": {
        "what": "no slot issue before the engine is primed: a request raised at a capture "
                "during start-up is held, so start-up is the slot-less engine's bit for bit "
                "(measured by test/run_slotbuf.py on slotbuf_fcfs)",
        "lean": "BufEng port holds slot issue until primed (agent 2, owed for piece 5's replay)",
        "must_fire": {"status": PRESENT, "name": "M_SLOT_BEFORE_PRIME"}},
    # K13 (Wilson 11-22; entry added by agent 1 with the RTL, the DRIVE_SAMPLE precedent --
    # agent 2's file, theirs to reword)
    "K13": {
        "what": "the slot yields to lane 0's branch-1 refill only while usb_on is set: off at "
                "reset, set when lane 0's first USB receive executes, never cleared; before it "
                "(and on every non-USB image) the slot outranks lane 0's branch 1 "
                "(measured by test/run_slotbuf.py on slotbuf_fcfs and slotbuf_usb)",
        "lean": "BufEng port with usb_on as state (agent 2, owed for piece 5's replay)",
        "must_fire": {"status": PRESENT, "name": "M_SLOT_YIELD_UNGATED"}},
    "disp_released_only": {
        "what": "the dispatcher picks only a live lane whose release time has passed "
                "(ts <= now)",
        "lean": "hwin (SlotReadyB.ready_pc2_arm_T, disp_pick_T); its live half is also premise "
                "hwinH of K6HaltHeadP.closeA_joint_rel_t_PSH (`(P n).halt l -> win (P n) != some "
                "l`: the scheduler never names a halted lane -- every lane the header loads is "
                "live, pe_engine.v l.4420, so a lane not live is halted; the release rel_q takes "
                "live_n, l.6269-6274, ready_hd l.2021)",
        # PRESENT (12-24) from the TEST side: test/contract_mon.v DISPREL checks every decision
        # (winner live, now - ts not negative, from l_live / l_timestamp, not rel_q); its `ifdef`
        # M_CMON_DISP_UNREL forces `ready` to offer unreleased lanes -- test/run_contracts.py.
        # hwinH (12-25) maps HERE, not to a new contract: DISPREL's `!live[win]` half, on every
        # ck_dec & dec_v cycle (timeout picks included); its own plant S_HALT_NAMED (rel_q without
        # the live term: a halted, head-valid lane named) is red on arm2 plain1_t2 (DISPREL);
        # window: 211 decision cycles with a halted lane on the sweep (CMON dech)
        "must_fire": {"status": PRESENT, "name": "M_CMON_DISP_UNREL"}},
    # step 2f (12-15): the untimed arm. Measurement evidence (lostcyc, 12-15, test side, src/
    # untouched): over the clean benches a waiting lane lost a decision cycle to another lane's
    # arming ONLY when that arming was timed (an FT ARM, or a plain ARM with a delay); plain
    # untimed ARMs and parks never (by construction: never in rel_q). No window-certified image
    # carries a plain timed ARM (gate_lane_cert check 13r counts them)
    "untimed_unreleased": {
        "what": "an armed lane whose arming is untimed (l_notmo: an ARM with delay 0, a windowed "
                "ARM, a park) is never released, so the scheduler never names it and its arming "
                "ends only at its edge, with no pick: pe_engine.v's release rel_q excludes "
                "l_armed & l_notmo (notmo set at the ARM's writeback from a_dly == 0, by a "
                "windowed ARM and by a park), its edge rebases the stamp. The model's release is "
                "ts <= now, so it enters as: armed untimed -> now < ts (not Ready). The K11 "
                "assertion (*** ASSERT pe_engine K11: a decided winner armed and l_notmo, or "
                "armed before its deadline) checks it from the scheduler's side on every run; "
                "M_NOTMO_WRAP (an untimed armed lane released once its stale stamp reads as "
                "future) makes that assertion fire (test/monitor_mustfire.py, killed by "
                "test/run_pair.py). It already covers this contract; listed owed until it is "
                "named as this contract's must-fire",
        "lean": "premise hut of K6Timed.pickZ_spaceA_t / disarmAU_t / closeA_joint_rel_t / "
                "wb_closeA_D_rel_t / head_rel_K6_t / closeA_joint_usb_t / wb_closeA_D_usb_t / "
                "head_usb_K6_t, with notmo the RTL's l_notmo (abstract, like isArm): a pick is a "
                "timed end (pickZ_endsT), so the disarm count counts timed arming ends only "
                "(EngBA.endsT, no hnD1). The per-arming form of ArmRel.EdgeFirst "
                "(hut_of_edgeFirst); consistent with the scheduler premises (untimed_unnamed, "
                "untimed_not_pri)",
        # PRESENT (agent 1, 12-15): M_NOTMO_WRAP releases an untimed armed lane (a hidden timeout at
        # 2^15); the engine's K11 assert reports the armed lane chosen (test/monitor_mustfire.py,
        # killed by test/run_pair.py). The lostcyc measurement (12-15) found no untimed armed lane named
        "must_fire": {"status": PRESENT, "name": "M_NOTMO_WRAP"}},
    # DRIVE_SAMPLE (Wilson 11-20, option (A); entries added by agent 1 with the RTL, per the
    # ruling -- agent 2's file, theirs to reword)
    "ds_sample_before_drive": {
        "what": "DRIVE_SAMPLE's sampled bit is pinb's pad as latched clock.DS_SAMPLE_AGE edges "
                "before the edge its own drive reaches the pad -- the sample comes before the "
                "drive, never its own bit (measured by test/run_drive_sample.py)",
        "lean": "the order lemma (agent 2, owed); DRIVE_SAMPLE an ordinary word of the fragment",
        "must_fire": {"status": PRESENT, "name": "M_DS_SAMPLE_AFTER"}},
    "ds_tx_advance": {
        "what": "DRIVE_SAMPLE with mod[1] drives the TX register's next bit and advances it as "
                "SHIFT does (byte load, underrun, tx_bitp): a full-duplex byte goes out bit for bit",
        "lean": "none (a writeback effect of an ordinary word)",
        "must_fire": {"status": PRESENT, "name": "M_DS_NO_TXADV"}},
    "K8": {
        "what": "a lane is never flushed again within 2 cycles of its last flush (Wilson 11-19). "
                "Must-fire (agent 1): a simulation assertion firing on any lane flushed twice "
                "within the window, plus a planted case it catches",
        "lean": "ComposeB (flush_spacing behind hedge); proof (b) from FALLTHROUGH arming owed",
        # PRESENT (12-24, named): M_FT_REFLUSH, the engine's K8 assert, killed by
        # test/run_arm2.py A4-K8
        "must_fire": {"status": PRESENT, "name": "M_FT_REFLUSH"}},
    "post_at_wb": {
        "what": "an event-flag POST counts only at a lane's writeback, so (one writeback per "
                "cycle) at most one POST per cycle (Wilson 11-19 flag ruling). RTL side: agent "
                "1's 93ddd43, sim assertion FLAG1, planted M_FLAG_POST2 -- present once "
                "registered in gate_mutant_kills on the merged tree",
        "lean": "Count.wb_unique",
        # PRESENT (12-24): registered in gate_mutant_kills (KILLERS, test/run_flags.py)
        "must_fire": {"status": PRESENT, "name": "M_FLAG_POST2"}},
    "K9": {
        "what": "ScanOk (Wilson 11-20 ruling 2: the RTL text is the Lean premise transcribed). "
                "LEAN (FlushHeld.ScanOk, verbatim): `def ScanOk (A : EngBA) : Prop := "
                "forall l, A.hit l = true -> A.X.x.e.pst = .scan -> "
                "(stepB P (winA win A.armed) usb sreq A.X.base).e.pst != .scan -> "
                "(stepB P (winA win A.armed) usb sreq A.X.base).e.pl != l` -- in a cycle where "
                "lane l is flushed (its edge hits) and the port is at its scan, if the scan "
                "issues a fetch, that fetch is not for l. RTL MEANING (agent 1, to write and "
                "confirm): the 11-14 scan fix -- the scan never selects a lane whose slots are "
                "being flushed. Must-fire (agent 1): a planted scan selection of a flushed lane, "
                "caught",
        "lean": "FlushHeld.ScanOk; premise of ComposeB.flushOk_runBA / flush_spacing_runBA, "
                "OrderH.ready_ft_edge_head",
        # PRESENT (12-24, named): M_FT_SCAN_RACE, the engine's K9 assert, killed by
        # test/run_ftflush.py (timeout side: M_FT_TMO_SCAN, K9TMO -- V2E7, 12-28; until then
        # M_FT_USB_NORAISE, which the timeout's scan guard now keeps off K9TMO). A guard too WIDE is
        # SLOTUSB's: M_FT_TMO_WIDE, 12-29
        "must_fire": {"status": PRESENT, "name": "M_FT_SCAN_RACE"}},
    "K10": {
        "what": "edge timing (Wilson 11-20 ruling 3): a lane's edge detector fires only when its "
                "armed flag was set in an earlier cycle, so the earliest edge a lane can act on "
                "is its arming writeback + 1 (Lean: hedge, forall t l, t + 1 <= edge t l). A "
                "hardware property, separate from the peer-side 'armed before the earliest SOP' "
                "premise. Must-fire (agent 1): a planted edge recognised in the arming writeback "
                "cycle itself, caught",
        "lean": "hedge (ComposeB.flushOk_runBA / flush_spacing_runBA / armInvB_runBA, "
                "OrderH.ready_ft_edge_head)",
        # PRESENT (12-24, named): M_K10_EARLY, the engine's K10 assert, killed by
        # test/run_ftflush.py
        "must_fire": {"status": PRESENT, "name": "M_K10_EARLY"}},
    "K11": {
        "what": "the scheduler never chooses an armed lane before its deadline (Wilson 11-22 "
                "ruling (b), rewording 11-21's 'while an unarmed lane is ready'). RTL: the "
                "registered release rel_q (TF2-R3), masked ~(armed & notmo): an untimed ARM is "
                "never a candidate; a timed ARM's timestamp is set by its writeback to its "
                "deadline, so it is not released before then; at the deadline it competes in EDF "
                "and that pick is the timeout -- one ST_IDLE cycle, armed cleared, no drive, no "
                "writeback (agent 1 11-22, read from the code; sim confirmation offered), charged "
                "once as an idle cycle by branch_budget._disarm_S. The armed run (runBA) covers "
                "edges before the deadline, where SchedK11.K11At follows (owed: the armed-release "
                "invariant). Must-fire (agent 1, piece 4): a release that ignores the deadline "
                "for an armed lane. The keep-flush replay referees it: every chosen lane checked "
                "against the model's",
        "lean": "SchedK11.K11At, DERIVED (11-22): ArmRel.K11At_runBA from the armed-release "
                "invariant and disp_released_only; premise of SchedK11.winA_eq_of_K11 / "
                "winS_eq_of_K11",
        # PRESENT (12-24, named): M_K11_EARLY (a timed armed lane released at once), the
        # engine's K11 assert, killed by test/run_ftflush.py
        "must_fire": {"status": PRESENT, "name": "M_K11_EARLY"}},
    # Nate 11-24 route 1 (rule 1 in the RTL-side engine): the edge tag the model reads
    "pedge": {
        "what": "the RTL's pedge marks the in-flight fetch of an FT ARM's edge word (cix = pedge "
                "? six; cap_tobuf = pb & cap_sv & (cap_hv | pedge)): every fetch of a lane "
                "carrying its edge word's index issues tagged. The model reads it as the run "
                "input pett (SwapRenK.rule1); piece 5's replay compares pett with the trace's "
                "pedge cycle by cycle. Must-fire (agent 1): a planted edge-word fetch issued "
                "untagged, caught",
        "lean": "premise htag of ArmA.lemma_a_tag (with TagInv at the start, hT0)",
        # PRESENT (12-24): S_PEDGE_UNTAGGED (the slot requester's edge-word fetch issued
        # untagged), a scratch copy of pe_engine; test/contract_mon.v PEDGE (the ARM's address
        # + 2 words, tracked from its capture) reports it -- test/run_contracts.py
        "must_fire": {"status": PRESENT, "name": "S_PEDGE_UNTAGGED"}},
    # Wilson 11-21 (closure ruling, ask 1): the two scheduler premises wb_closeBK_K11 rests on
    "sched_bprime": {
        "what": "(b') the dispatcher's winner always has a valid head -- the (b') readiness fix in "
                "RTL since 9c0df0c. Must-fire (agent 1): a planted dispatcher that can pick a "
                "lane with an empty head, caught",
        "lean": "BPrime.BPrimeWin; premise hb of CloseBK.noDec_zero_K11 / wb_closeBK_K11 "
                "(through the mask: SchedK11.winA_bprime); with no K11 (12-15, step 2e), of "
                "K6Usb.noDec_pickOU (K6Nk's _nk closures) and CloseBKNk.noDec_maskPickS",
        # PRESENT (12-24, named): M_GLOBAL_STALL (readiness without the head-valid term), the
        # engine's BPRIME assert on test/run_slotbuf.py; also killed by test/run_mutants.py
        "must_fire": {"status": PRESENT, "name": "M_GLOBAL_STALL"}},
    # Wilson 11-29 (S3 lift, item 3): agent 1's case C reading, as an RTL contract
    "pc1_first": {
        "what": "after an FT ARM's no-swap writeback (ft_k6), the lane's next fetch issued is "
                "PC+1, not the edge word: no fetch of the lane issues tagged (pedge) until PC+1 "
                "is captured (agent 1 11-24, case C: PC+1 first by the round robin, the edge "
                "word after into the spare). Must-fire (agent 1, RTL batch): a planted edge-word "
                "issue for an armed lane with an empty head before PC+1's capture, caught; the "
                "probe (Wilson 11-25: at each no-swap writeback, was PC+1's request pending; "
                "PC+1's capture against the 23 + B bound) cross-checks the bound",
        "lean": "premise hpet of K6Ready.pc1_headT6 / pc1_readyT6",
        # PRESENT (12-24): S_PC1_TAGGED (the round robin's fill of an empty head owing its
        # timeout word issues tagged), a scratch copy of pe_engine; test/contract_mon.v PC1FIRST
        # (a tagged issue after a no-swap writeback, before the head is valid) reports it --
        # test/run_contracts.py
        "must_fire": {"status": PRESENT, "name": "S_PC1_TAGGED"}},
    "sched_names_ready": {
        "what": "in an idle cycle with some lane ready AND head-valid, the dispatcher names a "
                "lane (12-15: the restricted form, SchedSat.NamesReadyValid -- the unrestricted "
                "'some lane ready' form contradicts (b') once a lane is live, "
                "SchedSat.global_names_ready_unsat). Must-fire (agent 1): a planted idle cycle "
                "with a ready, head-valid lane and no decision, caught",
        "lean": "premise hws (NamesReadyValid) of CloseBK.noDec_zero_K11 / wb_closeBK_K11 and "
                "K6Close.noDec_pickO / wb_closeA; with no K11 (12-15, step 2e), of "
                "K6Usb.noDec_pickOU (K6Nk's _nk closures) and CloseBKNk.noDec_maskPickS",
        # PRESENT (12-24, named): M_SCHED_SKIP, the engine's NAMES assert (ck_rdy: released,
        # head valid, flag), killed by test/run_ftflush.py
        "must_fire": {"status": PRESENT, "name": "M_SCHED_SKIP"}},
    # 12-15 (agent 1, Lean audit): what the restricted hws leaves to the refill
    "head_at_release": {
        "what": "in an idle cycle where a live lane waits released and undecided, its head is "
                "valid: the prefetch refilled it by its release (the refill-spacing claim D*). "
                "Holds only for a lane with no late word (lane_cert.certificate's lat = 0 on "
                "it): a word the certificate makes late is, by design, released before its "
                "refill lands. Must-fire (agent 1): a planted late refill -- a released lane "
                "waiting with an empty head -- caught",
        "lean": "premise hhead of K6Close.wb_closeA / K6Disarm.wb_closeA_D / "
                "CloseBKSpan.wb_closeBK_span_K11. PROVED on K6's armed run (12-15, step 2): "
                "K6HeadClose.head_at_release_K6, with wb_closeA_D_head / hR_stretchA_D_head "
                "(no hhead), from the stretch certificate with lateness 0 (head_cert_on_time) "
                "and each arming window's refill (rr_room); still a premise on runBK. Late words "
                "(12-15, step 2b): K6Late.head_late_K6 -- a waiting lane's head is valid once it "
                "is armed or its lateness lat past its release, and wb_closeA_D_late bounds each "
                "writeback by release + lat + K + 2 (head_cert_late: the certificate with "
                "Rr = K + 1 + lat). In the certificate's own terms (12-15, step 2c): "
                "K6Rel.head_rel_K6 / wb_closeA_D_rel -- release + Rr + 2 with lane_cert's Rr, "
                "the stretch certificate in release terms (head_cert_rel: lane_cert's Rr / Z / "
                "lat literal), evaluated per image by gate_lane_cert check 13r. Each again with "
                "no K11 (12-15, step 2e): K6Nk's _nk counterparts, CloseBKNk's on runBK",
        # PRESENT (12-24): S_HEAD_LATE_REFILL (the refill lands only after the release: no
        # spare prefetch, an empty head fetched only once released), a scratch copy of pe_engine; test/contract_mon.v HEADREL (a released,
        # undecided lateness-0 lane with an empty head, the lanes from lane_cert on the corpus
        # images) reports it -- test/run_contracts.py
        "must_fire": {"status": PRESENT, "name": "S_HEAD_LATE_REFILL"}},
    # 12-15 (step 2c task 2): the USB lane's priority, in K6's terms
    "usb_priority_k6": {
        "what": "in an idle cycle where the USB (priority) lane is released (release <= now) with "
                "a valid head, the scheduler names it -- unarmed (it is decided) or armed past "
                "its deadline (its timeout pick). PrioResp.usb_wins / hpri_b derive it on run from "
                "EDF with the deadline margin and (b'); on K6's armed run it is a premise. "
                "Must-fire (agent 1, RTL batch): a planted scheduler that passes over the "
                "released, head-valid USB lane for another lane, caught",
        "lean": "premise hpri of K6Prio.prio_winA / prio_tmoA / prio_stepAR / prio_joint_K6 / "
                "wb_prio_K6 / head_prio_K6, and of K6Usb.prio_pickA / closeA_joint_usb / "
                "wb_closeA_D_usb / head_usb_K6 (the closure on a USB image, which takes no K11: "
                "K11 at every cycle contradicts this contract at the USB lane's timeout pick, "
                "K6Usb.k11_prio_unsat; satisfiable with (b') / names-ready / hwin, "
                "K6Usb.usb_sched_sat)",
        # 12-15: PRESENT from the TEST side (src/ untouched): test/usbpri_mon.v watches the
        # engine on every USB bench (test/run_usbpri.py, with its non-vacuity counts) and its
        # `ifdef` forces `ready` to pass the lane over -- the USBPRI check reports it
        "must_fire": {"status": PRESENT, "name": "M_USB_PRI_PASSOVER"}},
    # a2/dstar (12-24): the EDF order the D* closures count decisions by (K6Edf)
    "edf_order": {
        "what": "when the dispatcher names a lane w and another lane u is ready (released, not "
                "armed before its deadline) with a valid head, ts w + d_sched w <= ts u + "
                "d_sched u: the argmin tree over the registered keys key_q = l_timestamp + l_d "
                "- now (pe_engine.v l.3412, the tree proved equal to the serial `<` loop by "
                "formal/argmin_equiv.sby), ties to the lowest index -- hence <=. Must-fire: a "
                "planted pick of a later-deadline lane, caught",
        "lean": "premise hedf (K6Edf.EdfLe) of K6Edf.closeA_joint_rel_edf / wb_closeA_D_rel_edf / "
                "head_rel_K6_edf, K6Grid.closeA_joint_rel_grid / wb_closeA_D_rel_grid / "
                "head_rel_K6_grid and DStarK6.dstar_k6 / dstar20_k6; satisfiable with (b') / "
                "names-ready / hwin by DStarK6.edf_sched_sat",
        # PRESENT (12-24): S_EDF_LATER (the argmin tree's lane 1 / lane 0 compare inverted, a
        # later-deadline pick), a scratch copy of pe_engine; test/contract_mon.v EDFORDER (the
        # serial argmin over `ready` of l_timestamp + l_d - now, recomputed, ties to the lowest
        # index) reports it; S_EDF_TIE_FLIP (every compare <=) too -- test/run_contracts.py
        "must_fire": {"status": PRESENT, "name": "S_EDF_LATER"}},
    # a2/dstar (12-24, a checker-side ask): PROPOSAL -- the owed-word counter the slot count rests on
    "slot_owe": {
        "what": "PROPOSED. The requester names lane u only while sq_n[u] != 0 (pe_engine.v 3592, "
                "sq_ok); sq_n[u] is set to 2 only by the capture of an ARM of u (cap_raise 3668, "
                "4603), loses 1 at every capture for u (4605), and is cleared at a FALLTHROUGH "
                "flush and at reset (248). So Phi = sq_n[u] less a fetch of u in flight obeys "
                "Phi(n+1) + [slot issue of u at n] <= Phi(n) + 2 [ARM capture of u at n], Phi <= 2: "
                "lane u's slot fetches per window <= 2 + 2 x its ARM captures, flushes or not. "
                "Must-fire (owed): a planted refill of sq_n other than at an ARM capture, caught",
        "lean": "premise hstep of K6SlotCount.pot_count / slot_issues_le (the potential's step), "
                "feeding K6SlotCharge.hB_of_counts's hNS through slotCnt_le_sum",
        # PRESENT (12-24): S_SLOT_OWE_NODEC (a capture no longer takes an owed word off sq_n), a
        # scratch copy of pe_engine; test/contract_mon.v SLOTOWE (a shadow sq_n from the capture /
        # timeout / flush / reset events) and SLOTCNT (slot issues <= 2 x ARM captures) report it
        # -- test/run_contracts.py
        "must_fire": {"status": PRESENT, "name": "S_SLOT_OWE_NODEC"}},
    # 12-24 (Nate: "we can name it"): slot traffic iff ARM, in its TRUE form
    "slot_traffic_iff_arm": {
        "what": "ONLY IF: only an ARM's capture raises a lane's slot request (sq_n set to 2) -- "
                "slot_owe and issue_at_capture, not re-checked here. IF, the true form (a plain "
                "iff is false): on a slot-buffer build (EN_SLOTBUF = 1, pe_engine.v l.529), every "
                "capture (P_CAP, not killed, l.4557-4560) of a word whose opcode is OP_ARM (plain "
                "or FALLTHROUGH) made while NEITHER ft_ne NOR ft_nt (l.3560) is pending for that "
                "lane raises the lane's slot request on that capture: cap_raise = cap_arm | "
                "cap_armft (l.3668, cap_isarm l.3659) is 1 and sq_n[lane] <= 2 (l.4603). "
                "EXCLUDED, by design, no raise: (1) an EN_SLOTBUF = 0 build raises nothing; (2) an "
                "ARM captured while ft_ne is pending (an FT ARM's edge word, PC+2, still owed); "
                "(3) one captured while ft_nt is pending (its timeout word, PC+1, still owed). So "
                "an ARM at an FT ARM's PC+1 / PC+2 gets no slot request and its next words come "
                "by the round robin: the root of the empty-head plain-edge patterns B and C "
                "(hK1). A same-clock timeout pick or edge flush of the lane clears the raise "
                "(the RTL's write order). Must-fire: a planted in-scope ARM capture that raises "
                "nothing, caught",
        "lean": "no premise yet: the slot request's raise condition, for the hK1 work "
                "(K6HeadP.hK1, the plain-edge head) -- the excluded cases (2) / (3) are where a "
                "plain ARM's head can be empty at its edge",
        # PRESENT (12-24): S_ARM_NORAISE (cap_raise = cap_armft only: a plain ARM raises
        # nothing), a scratch copy of pe_engine; test/contract_mon.v ARMRAISE (the captured
        # word's opcode, ft_ne / ft_nt and EN_SLOTBUF, against cap_raise and sq_n the next cycle;
        # excluded captures counted apart) reports it -- test/run_contracts.py
        "must_fire": {"status": PRESENT, "name": "S_ARM_NORAISE"}},
    # 12-25 (R3 (g), K6PlainEmptyP.RefillWinP): the refill window after an empty-head plain edge,
    # asked at a = f + 1 over j < 23 + B. Fields (i), (ii), (iv) are contracts here. Field (iii)
    # (a tagged capture of y meets an empty spare) is NOT a premise any more: restated 12-25 to
    # head-empty, unkilled captures, it is a theorem (K6StretchP.plain_capP, K6PlainEmptyP.
    # hwinE_of3P), and the closures ask RefillWin3P. (The whole-window form broke on the clean RTL
    # on arm2 plain1_t2 at j = 35, B >= 13, after the head had refilled.) contract_mon RWCAP
    # still judges the restated form on the sweep
    "refill_buf_untagged": {
        "what": "the cycle after a plain ARM edge (arm_hit with l_armft clear, pe_engine.v l.1771 / "
                "l.6087), the lane's buffered word, if any (l_bufv, l.3555), carries no edge tag "
                "(tg_b, l.3559 / l.4573). Judged at f + 1 of EVERY plain edge (the Lean asks only "
                "the empty-head ones). Measured 12-25: no plain edge on the sweep has a buffered "
                "word at f + 1 (the ARM's retirement drains the buffer first), so the plant must "
                "both tag and hold one. Must-fire: a tagged buffered word held at f + 1, caught",
        "lean": "premise hwinE of K6HaltHeadP.closeA_joint_rel_t_PSH, field (i) of "
                "K6PlainEmptyP.RefillWin3P: (P a).A.X.x.buf y -> (P a).A.X.bedge y = false",
        # PRESENT (12-25): S_RW_BUFTAG (tg_b <= 1 on every buffered capture, and no buffer ->
        # spare load), a scratch copy of pe_engine; test/contract_mon.v RWBUF -- run_contracts.py
        "must_fire": {"status": PRESENT, "name": "S_RW_BUFTAG"}},
    "refill_issue_untagged": {
        "what": "inside the refill window after a plain ARM edge whose head is empty at f + 1 (the "
                "window closes at the lane's next edge, timeout pick, edge flush, FT arming or "
                "halt), every fetch issued for the lane (P_SCAN -> P_REQ with pl = y, "
                "pe_engine.v l.4502-4533) from a scan cycle where its head is empty is untagged "
                "(pedge, l.3561; set only by the slot requester's ft_ne edge-word fetch, l.4526, "
                "and the round robin's, l.4531). Judged on j < 23 + B (B the certified B, else "
                "12). Must-fire: a tagged refill issue, caught",
        "lean": "premise hwinE of K6HaltHeadP.closeA_joint_rel_t_PSH, field (ii) of "
                "K6PlainEmptyP.RefillWinP (pett at an issue for y while headValid y = false)",
        # PRESENT (12-25): S_RW_ISSTAG (branch 1's head fill issues tagged), a scratch copy of
        # pe_engine; test/contract_mon.v RWISS -- run_contracts.py (window: arm2 plain1_t2)
        "must_fire": {"status": PRESENT, "name": "S_RW_ISSTAG"}},
    "refill_charge_le_b": {
        "what": "over the refill window's 23 + B cycles the lane's charge is <= B, the charge "
                "being L_REFILL = 4 for each scan cycle whose port goes to another lane by "
                "branch 1 or the slot requester (pbr1, pe_engine.v l.4502-4526; the round robin "
                "charges nothing), B the image's CERTIFIED budget (branch_budget's window "
                "scheme). NOT MONITORABLE GENERICALLY: B is a per-image certificate; the runner "
                "passes it (+RWB) where the image is certified and only then is it asserted. On "
                "the 12-25 sweep the only windows open on arm2 plain1_t2, which has no "
                "certificate: there the charge is reported (0) with B* (the least B the window "
                "would need: 0). Must-fire: a window charged past B, caught at B = 0",
        "lean": "premise hwinE of K6HaltHeadP.closeA_joint_rel_t_PSH, field (iv) of "
                "K6PlainEmptyP.RefillWinP: chargeSumP y a (23 + B) <= B",
        # PRESENT (12-25): S_RW_SQANY (lanes holding a branch / chaining head request slot words
        # without end), a scratch copy of pe_engine; test/contract_mon.v RWCHG at +RWB=0 (charge
        # 24 over 23 cycles) -- run_contracts.py
        "must_fire": {"status": PRESENT, "name": "S_RW_SQANY"}},
    # 12-25 (R4 head side): the halt premises of K6HaltHeadP.closeA_joint_rel_t_PSH (hwinH is
    # disp_released_only's live half, above)
    "slot_req_live": {
        "what": "the slot requester never names a halted lane: whenever the FCFS requester holds "
                "a request (sq_v, pe_engine.v l.3617-3636), its lane sq_w is live -- sq_ok gates "
                "l_live (l.3592). Measured 12-25: no halted lane ever owes slot words with its "
                "head valid and no buffered word (CMON sqho 0), so the plant both drops the gate "
                "and leaves owed words at a halt. Must-fire: a halted lane named, caught",
        "lean": "premise hsqH of K6HaltHeadP.closeA_joint_rel_t_PSH: sreq (P n).A.X.base = some "
                "w -> (P n).halt w = false",
        # PRESENT (12-25): S_SQ_HALTED, a scratch copy of pe_engine; test/contract_mon.v SQLIVE
        "must_fire": {"status": PRESENT, "name": "S_SQ_HALTED"}},
    "no_watchdog_fire": {
        "what": "on the certified scope the clock-stretch watchdog never fires: it halts only a "
                "lane under l_ckpark whose count reaches CK_STRETCH_TO (pe_engine.v l.6041-6051), "
                "raising clk_stretch_err (l.1358). Checked as: clk_stretch_err never rises and no "
                "lane leaves live while parked. Measured 12-25: lanes park (parkft / parkqual, "
                "corpus_all5 / i2c) and the watchdog count never leaves 0. Must-fire: a watchdog "
                "fire, caught",
        "lean": "premise hwd0 of K6HaltHeadP.closeA_joint_rel_t_PSH: wdt (P n).A.X.x.e.now l = "
                "false",
        # PRESENT (12-25): S_WDOG_SHORT (the bound cut to zero ticks), a scratch copy of
        # pe_engine; test/contract_mon.v WDOG (arm2 parkft)
        "must_fire": {"status": PRESENT, "name": "S_WDOG_SHORT"}},
    "start_all_live": {
        "what": "no lane is halted at cycle 0: the header load sets every lane live "
                "(pe_engine.v l.4420), so at the run's first cycle (ck_live & hdr_done rising) "
                "every lane is live. Must-fire: a lane left not live by the load, caught",
        "lean": "premise h0h of K6HaltHeadP.closeA_joint_rel_t_PSH: (P 0).halt l = false",
        # PRESENT (12-25): S_H0_HALT (the load leaves the last lane not live), a scratch copy of
        # pe_engine; test/contract_mon.v H0LIVE (pair fcfs)
        "must_fire": {"status": PRESENT, "name": "S_H0_HALT"}},
    # 12-25 (PREMISES for closeA_joint_rel_t_PSH / PSHFO): the two premises no contract covered
    "refill_spare_untagged": {
        "what": "the cycle after a plain ARM edge whose head is empty (arm_hit with l_armft "
                "clear, pe_engine.v l.6075), the lane's spare slot (six, l.1466) carries no edge "
                "tag (tg_s[six]: set only by a capture, l.4580, cleared at retirement and flush). "
                "Measured 12-25: on the clean sweep the spare is EMPTY at every such f + 1 (rwsp "
                "2, rwspv 0), where the engine's own TAGSTALE assert (a slot holding no word "
                "carries no tag) already covers it. Must-fire: the spare tagged at every plain "
                "edge, caught",
        "lean": "premise hnsE of K6HaltHeadP.closeA_joint_rel_t_PSH (and PSHF / PSHFO): "
                "(P (f + 1)).A.X.sedge y (!sel) = false at an empty-head plain edge",
        # PRESENT (12-25): S_RW_SPARETAG, a scratch copy of pe_engine; test/contract_mon.v
        # RWSPARE (and pe_engine TAGSTALE) on arm2 plain1_t2 -- run_contracts.py
        "must_fire": {"status": PRESENT, "name": "S_RW_SPARETAG"}},
    "flag_gate": {
        "what": "FLAG_WAIT's gate: a lane whose head is a WAIT is ready only while its flag has a "
                "count (ready = ready_hd & fl_ok, pe_engine.v l.2034; fl_ok = no WAIT head or "
                "fl_post != fl_cons, l.2027 / l.1858), the count moved by a POST at a writeback "
                "(post_at_wb) and a consume at the WAIT's pass -- the RTL side of the Lean's flOk "
                "(flPost / flCons mod 8). Must-fire: WAIT not holding the lane, caught "
                "(test/run_flags.py; M_FLAG_NOCONSUME / M_FLAG_POST2 for the counts)",
        "lean": "premise hwsF of K6FlagP.closeA_joint_rel_t_PSHF / K6FlagProgP."
                "closeA_joint_rel_t_PSHFO, with sched_names_ready: an idle cycle with a "
                "flag-open, head-valid waiting lane names one",
        "must_fire": {"status": PRESENT, "name": "M_FLAG_NOGATE"}},
    # 12-26 (the checker's FLAG_WAIT finding, option a): OBSERVE as a CONTRACT, not a model. The
    # Lean reads the flag counts through setF (the written-back word is a POST on f) and waitH
    # (the head word is a WAIT on f) only; OBSERVE is neither, so the closure needs it to move
    # neither count
    "observe_no_consume": {
        "what": "OBSERVE (OP_OBSERVE 23) writes the count fl_post - fl_cons into RX at its "
                "writeback and consumes nothing (pe_engine.v l.5605-5613; fl_cons moves only at a "
                "WAIT's pick, l.4741-4743). Must-fire: OBSERVE also consumes, caught "
                "(test/run_flags.py: two POSTs, two OBSERVEs, CMP_BRANCH on 2 not taken)",
        "lean": "K6FlagP.flConsB / flCons: only a picked head WAIT on f (waitH) counts -- the "
                "consume half of OBSERVE's neutrality, read by flOk in hwsF and ObligAcks",
        "must_fire": {"status": PRESENT, "name": "M_OBSERVE_CONSUMES"}},
    "observe_no_post": {
        "what": "OBSERVE posts nothing: fl_post moves only at an OP_FLAG_SET writeback "
                "(pe_engine.v l.5588-5592). Must-fire: a scratch copy of pe_engine.v where "
                "OBSERVE also POSTs one count, caught (test/run_flags.py, the same image: the "
                "second look sees 3)",
        "lean": "K6FlagP.flPostB / flPost: only a written-back POST on f (setF) counts -- the "
                "post half of OBSERVE's neutrality, read by flOk in hwsF and ObligAcks",
        "must_fire": {"status": PRESENT, "name": "S_OBSERVE_POSTS"}},
}

#: contract premise (the names in gate_lean_build.PREMISES[thm]["contract"]) -> the RTL
#: contracts that provide it, and how the Lean side uses it
CONTRACT_PREMISES = {
    # 12-25: the RTL-run closure's own premises (K6HaltHeadP.closeA_joint_rel_t_PSH; PSHFO's
    # flag premise beside them)
    "sched_live": {
        "rtl": ("disp_released_only",),
        "why": "hwinH: the scheduler never names a halted lane -- DISPREL's live half"},
    "requester_live": {
        "rtl": ("slot_req_live",),
        "why": "hsqH: the slot requester never names a halted lane"},
    "no_watchdog": {
        "rtl": ("no_watchdog_fire",),
        "why": "hwd0: the stretch watchdog never fires, so no halt but a timeout's"},
    "start_live": {
        "rtl": ("start_all_live",),
        "why": "h0h: nothing halted at cycle 0"},
    "refill_window": {
        "rtl": ("refill_buf_untagged", "refill_issue_untagged", "refill_charge_le_b"),
        "why": "hwinE: RefillWin3P's fields (i), (ii), (iv) after an empty-head plain edge -- the "
               "refill lands by f + 1 + 23 + B (pc1_headP); field (iii) is a theorem (plain_capP)"},
    "refill_spare": {
        "rtl": ("refill_spare_untagged",),
        "why": "hnsE: at an empty-head plain edge's f + 1 the spare carries no edge tag, so the "
               "refill's capture is the head's (head_plain_emptyP)"},
    "flag_names_ready": {
        "rtl": ("sched_names_ready", "flag_gate", "post_at_wb", "observe_no_consume",
                "observe_no_post"),
        "why": "hwsF: an idle cycle with a released, head-valid lane whose flag is open names a "
               "lane -- names-ready through the RTL's flag gate (ready = ready_hd & fl_ok), the "
               "count the POSTs at writebacks (and nothing else: OBSERVE moves neither "
               "count)"},
    "engine_model": {
        "rtl": ("bufeng_cycle", "K1", "K2", "K3", "K4", "K5", "K7"),
        "why": "hT: y's run agrees with stepB along the trajectory; between flushes runBK is "
               "such a trajectory (RestartB.trajY_runBK), the flush entering as a restart"},
    "engine_wf": {
        "rtl": ("bufeng_cycle", "K1", "K2", "K3", "K5"),
        "why": "hWf: WfB at every cycle; Lean discharges it from the engine (wfB_run, "
               "FlushKill.wfBK_run), so its RTL side is the engine's own contracts"},
    "slot_requester": {
        "rtl": ("issue_at_capture", "slot_fcfs_capture", "slot_below_usb_rx",
                "no_fetch_past_branch"),
        "why": "hq / hold (and hq1 / hold1 / hq2 / hold2): the requester asks for y on every "
               "cycle of the wait, with only y or older lanes ahead; for the second fetch only "
               "behind a non-npf PC+1 (SReqB). S3 (Wilson 11-25): the RTL requester issues "
               "only behind a valid head (sq_ok), so after an FT ARM's no-swap writeback "
               "(from capture + 3) PC+1's hq2 / hold2 can fail -- ft_timeout counts PC+1 only "
               "for an FT ARM at lane offset 0 under ft_timeout; past the primed prefix "
               "PC+1 is ft_timeout_rr's (K6Ready.pc1_readyT6, the port's refill, no requester "
               "premise)"},
    "disp_released_only": {
        "rtl": ("disp_released_only",),
        "why": "hwin: win picks only live, released lanes (pc2_arm's PC+1 ARM picked at release)"},
    "untimed_unreleased": {
        "rtl": ("untimed_unreleased",),
        "why": "hut: an armed lane whose arming is untimed (notmo) is not released (now < ts), so "
               "with hwin it is never named and never picked (K6Timed.pickZ_endsT): the disarm "
               "count charges timed arming ends only (hspanD over EngBA.endsT, nD z = 0 for a "
               "lane with no timed ARM) -- branch_budget._disarm_S's FALLTHROUGH-only count, "
               "which gate_lane_cert check 13r evaluates for the _t closures"},
    # DERIVED (Wilson 11-22, K11's three checks, item 2): K11At follows from the armed run's
    # scope (an armed lane's edge before its deadline, EdgeFirst) and disp_released_only (the
    # scheduler names only released lanes) -- ArmRel.K11At_runBA. No longer an RTL contract of its
    # own: the premise maps to disp_released_only; K11's RTL must-fire stays and checks that
    # contract from another angle (a timed ARM chosen before its deadline).
    "sched_k11": {
        "rtl": ("disp_released_only",),
        "derived": "on the armed run with both FT paths (ArmT, Wilson 11-22): "
                   "ArmT.K11At_unless_ending -- K11 holds at every idle cycle where no arming "
                   "ends; the scheduler names an armed lane only on the cycle its arming ends "
                   "(picked_armed_ends; the timeout ends at the pick, ruling 1b): the timeout "
                   "picks (and the edge-on-pick tie), the cycles branch_budget._disarm_S "
                   "charges. On edge-first armings, "
                   "ArmRel.K11At_runBA (every cycle). Both from disp_released_only",
        "why": "hK: K11At at every cycle of the armed run, so winA win armed chooses as win "
               "whenever an unarmed lane is ready (SchedK11.winS_eq_of_K11): the window bound's "
               "no-decision count S has no masked-pick stall (composition L4 hS). Derived: an "
               "armed lane is unreleased (now <= armE < ts), and win names only released lanes. "
               "NOT NEEDED by any closure since 12-15 (step 2e): K11 at EVERY cycle is stronger "
               "than K11At_unless_ending and contradicts usb_priority_k6 (K6Usb.k11_prio_unsat); "
               "every theorem taking hK11 has a K11-free counterpart -- K6Nk's wb_closeA_nk, "
               "closeA_joint_nk, wb_closeA_D_nk, hR_stretchA_D_nk, closeA_joint_head_nk, "
               "head_at_release_K6_nk, wb_closeA_D_head_nk, hR_stretchA_D_head_nk, "
               "closeA_joint_late_nk, head_late_K6_nk, wb_closeA_D_late_nk, closeA_joint_rel_nk, "
               "wb_closeA_D_rel_nk, head_rel_K6_nk (and their step lemmas), where an undecided "
               "cycle while y waits is another armed lane's pick, armed y or not "
               "(K6Usb.noDec_pickOU), counted by the same disarm count (disarmAU); and "
               "CloseBKNk's wb_closeBK_K11_nk / wb_closeBK_span_K11_nk on runBK, where S = 0 "
               "becomes a budget on the masked picks (hD; 0 under K11, maskPickS_K11). Their "
               "scheduler premises (hwin, hb, hws) are met together by "
               "SchedSat.sched_contract_sat. The K11 forms stay proved, cited by older records"},
    "sched_bprime": {
        "rtl": ("sched_bprime",),
        "why": "hb: the winner's head is valid (BPrimeWin), so with an unarmed ready lane no idle "
               "cycle goes undecided (CloseBK.noDec_zero_K11: hS = 0)"},
    "sched_names_ready": {
        "rtl": ("sched_names_ready",),
        "why": "hws: an idle cycle with a ready, head-valid lane names one "
               "(CloseBK.noDec_zero_K11: hS = 0, with hhead)"},
    "head_at_release": {
        "rtl": ("head_at_release",),
        "why": "hhead: a lane waiting released and undecided in an idle cycle has a valid head, "
               "so hws applies to it and no idle cycle of its wait goes undecided"},
    "edf_order": {
        "rtl": ("edf_order",),
        "why": "hedf: a decision made while another lane is ready with a valid head is EDF-earlier "
               "or tied, so in a waiting lane's window another lane z is decided only for jobs "
               "whose deadline is at most the waiting lane's -- at most m(y, z) of them when "
               "ds y + Rr z + 2 <= ds z + G(y, z) (K6Edf.dec_span_edf), whatever the window"},
    "usb_priority_k6": {
        "rtl": ("usb_priority_k6",),
        "why": "hpri: the USB lane is named at an idle cycle where it is released with a valid "
               "head, so it is decided (or, armed, timed out) at the first such cycle -- the "
               "response lat + 2 (+ 1 after a timeout pick) that lane_cert prices"},
    "flush_spacing": {
        "rtl": ("K8",),
        "proof": "contract K8; proof (b) proved on the armed run (ComposeB.flush_spacing_runBA, "
                 "carried to runBK by runBA_proj: flush_spacing_runBK) under hedge-timing and "
                 "ScanOk; K8 stays as the RTL check (Wilson 11-19)",
        "why": "the composition restarts from y's LAST flush (ComposeB.flush_cut), so "
               "restart_runBK's 'no flush at f+1, f+2' holds by construction; the spacing enters "
               "through hedge -- y's edge word present at every flush restarted from -- which a "
               "second flush within 2 cycles could break (composition L1, d03bf22)"},
    "scan_ok": {
        "rtl": ("K9",),
        "why": "hscan: the scan never issues for a lane in the cycle its edge flushes it "
               "(FlushHeld.ScanOk), so the flush's FlushOk holds on the armed run "
               "(flushOk_runBA) and no flush comes within 2 cycles of another (flush_spacing)"},
    "edge_timing": {
        "rtl": ("K10",),
        "why": "hedge: an arming's edge is at least one cycle after its writeback, so the armed "
               "invariant holds (armInvB_runBA) and the ARM has retired before its edge"},
    # Wilson 11-24 (lemma (a), agent 1's rules 1-3 at pe_engine.v): ArmA.lemma_a_latch's premises
    "ft_placement": {
        "rtl": ("K6",),
        "why": "ArmA.lemma_a_tag (the edge word never in the head while FT-armed, on the "
               "RTL-side run): hnwk -- the run input nw equals ft_k6 at the FT ARM's writeback "
               "(EngBK.ftk6 on the state: not ft_spt = the spare holds a valid untagged word or "
               "an untagged first fetch is in flight into it; per-slot tag sedge = the RTL's "
               "tg_s), checked by piece 5's replay. The filing (rule 1: never into the head) is "
               "in the engine since 11-24 (SwapRenK.rule1), so it is proved, not premised"},
    "ft_startup_order": {
        "rtl": ("K6",),
        "why": "ArmA.lemma_a_tag's hk6: at the arming writeback ftk6 holds -- the spare neither "
               "holds nor is receiving an untagged word, i.e. not the inverted start-up order "
               "(offset 0, PC+1 primed into the spare; agent 1's dw_image). OWED as a model "
               "proof with K12 / EdgeBuf (the model starts primed); the certificate already "
               "refuses that case (READY_RULES ft_edge_startup)"},
    "edge_tag": {
        "rtl": ("pedge",),
        "why": "ArmA.lemma_a_tag's htag: a fetch of y carrying the edge word's index issues with "
               "the run input pett set -- the model's copy of the RTL's pedge, checked against "
               "the trace by piece 5's replay. K6Wf.Ok6.tgi (wf6_step's hO): a tagged first-fetch "
               "issue targets an empty spare (the edge word fetched into the spare, cix = pedge ? "
               "six). TagUniq.PetFresh (tagU_run's per-step antecedent, item 4 12-07): a tagged "
               "issue goes to a lane holding no tagged word after the step -- measured on 58 RTL-6 "
               "traces (701,073 rows, no lane-row with two tagged words)"},
    # K6Wf (11-24, option 2 S1a): wf6_step's hO (Ok6), the fields not listed above
    "ft_writeback": {
        "rtl": ("K6",),
        "why": "K6Wf.Ok6.hftw: the FT ARM writeback the no-swap reads (ft_k6, 3263: a_op == "
               "OP_ARM && a_mod[1]) is a retiring writeback of the dispatched lane"},
    "branch1_unbuffered": {
        "rtl": ("K11", "disp_released_only"),
        "why": "K6Wf.Ok6.hbr1: branch 1 never targets a lane holding a buffered word. Branch 1 "
               "serves only the registered dispatch winner (4013); the one lane with a buffered "
               "word behind an empty head is an FT-armed lane the cycle after its no-swap "
               "writeback, which is not picked before its deadline (K11). Was WfB.bh's consequence "
               "before K6's placement weakened bh"},
    "k6_same_cycle_capture": {
        "rtl": ("K6", "pedge", "issue_at_capture"),
        "why": "K6Wf.Ok6.scap: at a no-swap writeback a capture into that lane's spare in the "
               "same cycle is the edge word (tagged). ft_spt reads the registered spare. Agent 1 "
               "11-24 (pe_engine.v f04d66b), for every FT ARM: an untagged second fetch is the "
               "timeout word, issued after the edge word's capture (requester order, 3205; buffer "
               "empty, 3185), so the spare holds the tagged edge word until the ARM retires and "
               "the registered cap_sv sends the capture to the buffer (cap_tobuf, 3268)"},
    "k6_same_cycle_issue": {
        "rtl": ("K6", "pedge", "issue_at_capture"),
        "why": "K6Wf.Ok6.siss: at a no-swap writeback a first-fetch issue for that lane in the same "
               "cycle is the edge word (tagged). Agent 1 11-24: for a RAISED FT ARM the requester "
               "holds the port with its first word, the edge word (pedge <= ft_ne, 4030), and the "
               "round robin is reached only with no issuable slot request. NOT for a nested FT ARM "
               "(at another FT ARM's PC+1 / PC+2: not raised, cap_isarm 3251) -- the RTL "
               "mishandles it (agent 1: duplicated PC+1, untagged PC+2 past the K6 drop); refused "
               "per image by lane-cert check 27 (branch_budget.ft_nest_reason)"},
    "k5_survive_landing": {
        "rtl": ("K5", "K7"),
        "why": "K6Wf.Ok6.surv: at K5's survive (a timeout meets its kept word, PC+1, in flight) "
               "the kept word is not also held, and the surviving fetch lands in the head slot "
               "or is tagged. DISCHARGED (S1b, 11-24): K6Ord.surv_of_ord from Wf6, Ord6 and K6's "
               "timeout keep (k6_timeout_keep); inv6_step / inv6_run carry no surv premise. Still "
               "a premise of wf6_step alone"},
    # K6Ord (11-24, option 2 S1b): the order invariant's two premises (OkOrd)
    "armed_not_dispatched": {
        "rtl": ("K11", "disp_released_only"),
        "why": "K6Ord.OkOrd.disp: the dispatcher never names a lane in shape (B) -- the "
               "edge-first window after PC+1 lands, an FT-armed lane, masked by winA / not "
               "released before its deadline (K11); at the deadline the pick ends the arming "
               "(ruling 1b) without a dispatch. Narrowed 11-24 (S2): NOT 'never a lane with a "
               "tagged spare' -- the ARM's own dispatch has the edge word in its spare already. "
               "DISCHARGED on the armed run (K6Arm.okOrd_disp_of_armB: ArmB.w2 + winA)"},
    # K6Arm (11-24, option 2 S2): the armed run's two new premises (OkA)
    "ft_arming": {
        "rtl": ("K6",),
        "why": "K6Arm.OkA.armft: an FT ARM writeback (the one ft_k6 reads: a_op == OP_ARM && "
               "a_mod[1], 3263) is an arming writeback of the lane (EngBA.arms)"},
    "k6_spare_after_arm": {
        "rtl": ("K6", "pedge", "issue_at_capture"),
        "why": "K6Arm.OkA.fillE: a word filed into a lane's spare behind an EMPTY head is for an "
               "armed lane. Before the FT ARM's writeback the ARM (or an older word) is the head, "
               "so the edge word -- fetched at the ARM's capture, tagged -- lands behind a valid "
               "head; behind an empty head only after the no-swap writeback armed the lane "
               "(agent 1 11-24, pe_engine.v 3261-3269); a nested FT ARM is refused (check 27)"},
    "k6_pc1_first": {
        "rtl": ("pc1_first", "pedge"),
        "why": "K6Ready.pc1_headT6's hpet: no fetch issued for y in the window after its no-swap "
               "writeback, while y's head is still empty, carries the edge word's tag (12-15: the "
               "Lean premise asked it over the whole 23 + B window, stronger than this contract; "
               "after PC+1 lands the edge word may issue tagged) -- PC+1 is fetched first (case "
               "C), so every "
               "later capture of y fills the head (Clean). The tag is the run input pett (pedge)"},
    "k6_timeout_keep": {
        "rtl": ("K6",),
        "why": "K6Ord.OkOrd.keepT: at a FALLTHROUGH timeout the kept word (index k) is the head "
               "whenever the head is valid -- K6: 'at a timeout nothing moves: the head already "
               "holds PC+1'. With Ord6 it gives K5's survive (surv_of_ord)"},
    # Wilson 11-24 (option 3 ENFORCED, until option 2 -- K6's placement in the spec engine -- retires
    # the renaming): the renaming simulation's premises, each refused per image by a sound static
    # condition (branch_budget.ft_premise_rows, lane-cert check 26)
    "hnpf": {
        "rtl": ("K6",),
        "why": "SwapRen.sim_step P3 / SwapRenK.simK_step / RtlRun.simT_step / simA_step: an armed "
               "no-swap lane's BufEng head (the edge word) is not a no-prefetch word (ruling 2b's "
               "case: the RTL refills past it, BufEng's wantFetch does not). Enforced per image by "
               "lane-cert check 26 (PC+2 of every FT ARM not in BRANCH_OPS); retired with option 2. "
               "RETIRED 12-07 (item 6): on K6 the edge word waits behind an empty head, so the "
               "refill ignores its npf; measured on the RTL -- check 26's planted hnpf image traced "
               "at 15 edge phases, replay_k6 GREEN on every row (15 edges, 209 timeouts)"},
    "hsrn": {
        "rtl": ("K6", "issue_at_capture"),
        "why": "SwapRen.sim_step P2 (and the sims above): the requester never picks a renamed lane "
               "(ruling 3b's case: the edge word's slot request issued after the round robin "
               "refilled the head). Enforced per image by lane-cert check 26 (offset 0 -- never "
               "renamed -- or beyond the primed prefix at a free port: issued at the ARM's capture "
               "before its writeback); retired with option 2. RETIRED 12-06 (K6 run of record): "
               "the case is K6's edge-first window in the spec engine (K6Ord, K6Arm); check 26 "
               "no longer refuses it and asserts no run theorem cites it"},
    "hsurv": {
        "rtl": ("K5",),
        "why": "SwapRenK.simK_step / RtlRun.simT_step: no timeout flush meets its kept word (PC+1) "
               "in flight (K5 per path: the RTL lets it survive, BufEng's stepBKK kills it; 4141). "
               "Enforced per image by lane-cert check 26 (T >= FILL + 2 * wait + L, "
               "OrderT.ft_timeout_captured_T: PC+1 captured before the deadline); retired with "
               "option 2 (and k5_timeout_survive). RETIRED 12-06: k5_timeout_survive proved "
               "(K6Ord.surv_of_ord -- the survivor lands in K6's step); check 26 no longer refuses "
               "it and asserts no run theorem cites it"},
    "timeout_order": {
        "rtl": ("K6", "K7"),
        "why": "OrderT.ready_ft_timeout_T's hidx2 / hord: the K6 swap keeps the word fetched "
               "SECOND after the ARM (PC+1; kept index = the second slot fetch's) and no "
               "retirement consumes it before the deadline (the armed lane is not dispatched; "
               "on the armed run as hord_runBK does for the edge). K6 as ruled 11-20 + K7"},
    "fetch_order": {
        "rtl": ("K1", "K7"),
        "why": "OrderK's keep premise (K6 build, Nate 11-20): KeepOk at every flush and hkeep at "
               "the edge -- the kept word's fetch index is the lane's retirement count, i.e. the "
               "edge word is the lane's oldest unretired word and the lane does not retire in "
               "the edge cycle (agent 1's 'K3(a): the edge word heads the lane at f+1'). Under "
               "it the order holds on the flushed run (OrderK.ordBK_run), hord is proved "
               "(hord_runBK) and hidx is not needed (ready_ft_edge_K). Proved from the arming "
               "chain (Nate 11-20 option 1, OrderK keep_at_hit / keepOk_runBK / hkeep_runBK: the "
               "ARM retires at its arming and the armed lane is frozen) down to one premise per "
               "arming, hidxA, itself proved (OrderH.hidxA_of_head: order and keep together, by "
               "strong induction on the arming time) from the hardware's part, hidxH: AT AN FT "
               "EDGE THE FLUSH KEEPS THE WORD FETCHED IMMEDIATELY AFTER THE ARM (kept index = "
               "the ARM's fetch index + 1) -- K1 made exact, with K7 (one fetch pointer per "
               "lane, consecutive indices) and the edge-first order (the requester fetches the "
               "edge word first). ready_ft_edge_head asks hidxH only at the arming whose edge "
               "it is, so other armings may end in a K6 timeout swap (fetch order holds across "
               "both, OrderK.ordBK_run)"},
}

#: THE MILESTONE (Wilson 11-18 / 11-19): slot_on_composition -- GapRun on the buffered engine with
#: flushes, one certificate over a whole run. status "proved" only when every step is; a proved
#: step names its theorems (each at the Lean gate, gate_lean_build.KEY); an owed step says what it
#: owes. gate_lane_cert check 21 turns red on a proved milestone with an owed step, a proved step
#: with a theorem not at the Lean gate or none, or an owed step with no "what".
COMPOSITION = {
    # proved 11-22 (Nate's go): all 25 steps proved at the Lean gate. The Lean side only: the RTL
    # contracts it rests on (RTL_CONTRACTS) still have their must-fires owed (RTL batch, agent 1),
    # and the buffer's configuration of record also waits on the harden at 3 coefficients
    # SUPERSEDED as the run of record by slot_on_composition_k6 (12-06): this milestone is the old
    # spec engine through the renaming (runBK / runBA); its files still build and stay until their
    # retirement is ruled (Nathan)
    "slot_on_composition": {
        "status": "proved",
        "of_record": False,
        "steps": [
            {"step": "trajectory between flushes (3a-3c)", "status": "proved",
             "theorems": ("trajY_runBK", "trajY_runBK_noflush", "kill_prov_runBK")},
            {"step": "the restart (3c part 2)", "status": "proved",
             "theorems": ("restart_runBK",)},
            {"step": "certificate from either start (3b)", "status": "proved",
             "theorems": ("head_late_gapT", "pending_bound_gapT")},
            {"step": "L1 cut at the last flush", "status": "proved",
             "theorems": ("flush_cut", "restart_head_runBK", "stretch_after_flush")},
            {"step": "L2 the first stretch", "status": "proved",
             "theorems": ("stretch_first",)},
            {"step": "L3 head_valid_runBK", "status": "proved",
             "theorems": ("head_of_cert", "head_valid_runBK")},
            {"step": "L4 hR on a stretch", "status": "proved",
             "theorems": ("hR_stretch", "hstart_after_flush")},
            # L4 hfree split 11-21: the induction and the gap case proved; HrelS for an ARM
            # writeback (by its edge, not its gap) on runBK owed
            {"step": "L4 hfree: the stretch induction and non-ARM writebacks (gap >= Rr + 3, "
                     "lane-cert check 22)", "status": "proved",
             "theorems": ("hpre_after_flush", "hrel_of_gap", "hR_stretch_gap",
                          "hR_stretch_nofree")},
            {"step": "L4 hfree: ARM writebacks on runBK (vacuous: armed until the edge, which "
                     "flushes y)", "status": "proved",
             "theorems": ("armed_after_arm", "arm_no_dec", "flS_runBK", "hrel_bridged")},
            # L4 hM / hS split 11-21 (Wilson ruling: wb_closeBK in four parts; part 4 by K11)
            {"step": "L4 hM part 2: decision spacing on the bridged run (hsepBK)",
             "status": "proved",
             "theorems": ("ts_wb_bridged", "ts_mono_bridged", "hsep_bridged")},
            {"step": "L4 hS: the K11 scheduler lemma (contract K11, must-fire owed by agent 1)",
             "status": "proved",
             "theorems": ("winA_eq_of_K11", "winA_ne_none_of_K11", "winA_bprime",
                          "winA_released", "winS_eq_of_K11")},
            # closure 11-21: counting on runBK (CountBK), hnf / hfree in run coordinates
            # (HfreeR), hS handed the decision + no-flush (4a), the closure + hS = 0 (CloseBK)
            # Wilson 11-21 (span ruling): the certificate counts other-lane decisions by the span
            # rule (branch_budget._decisions: span_min(m) >= K + 1 + R_z), so the closure that
            # backs it is the span form (CloseBKSpan), not the sigma form (wb_closeBK_K11, kept
            # proved but not the backing theorem). hspan on runBK (anchored at a writeback) is
            # the span checker's premise, as under RespSpan.wb_close_span; nonarm_gap is the R + 3
            # part only (check 22) -- no sigma + R <= gap condition remains.
            {"step": "L4 hM / hS closure in span form: wb_closeBK_span; hS = 0 under K11 + (b')",
             "status": "proved",
             "theorems": ("cntBK_add", "cntBK_reach", "cntBK_decOther_split",
                          "cntBK_decAny_split", "hnf_runBK", "hfree_runBK", "hrelR_bridged",
                          "dec_sepBK", "cntBK_wb_shift", "wb_closeBK_span", "unarmed_in_window",
                          "noDec_zero_K11", "wb_closeBK_span_K11",
                          # step 2e (12-15): the same with no K11 -- S = 0 becomes a budget on
                          # the masked picks of other armed lanes (CloseBKNk)
                          "cntBK_le_of_imp", "noDec_maskPickS", "maskPickS_K11",
                          "noDec_le_maskPickS", "wb_closeBK_K11_nk", "wb_closeBK_span_K11_nk")},
            {"step": "bridge: the armed run is a runBK run", "status": "proved",
             "theorems": ("runBA_proj", "flushOk_runBA")},
            {"step": "flush spacing (K8), proof (b)", "status": "proved",
             "theorems": ("flush_spacing_runBA", "flush_spacing_runBK")},
            {"step": "hedge on the bridged run", "status": "proved",
             "theorems": ("armed_origin", "hedge_runBK", "hedge_runBK_armed")},
            {"step": "hword: the edge word in time", "status": "proved",
             "theorems": ("slot_cap_index", "held_persist_runBK")},
            {"step": "fetch order on the flushed run (K6 steps 1-2)", "status": "proved",
             "theorems": ("ordBK_run", "hord_runBK", "ready_ft_edge_K")},
            {"step": "keep premise KeepOk / hkeep", "status": "proved",
             "theorems": ("keep_at_hit", "keepOk_runBK", "hkeep_runBK", "ready_ft_edge_armed")},
            {"step": "hidxA: the edge word is the ARM's next fetch", "status": "proved",
             "theorems": ("hidxA_of_head", "hidxA_runBA", "ready_ft_edge_head")},
            {"step": "contracts for hedge-timing and ScanOk (K10, K9; Wilson 11-20)",
             "status": "proved",
             "theorems": ("flushOk_runBA", "flush_spacing_runBA", "ready_ft_edge_head")},
            {"step": "spare-capture readiness (ready_*_spare_T)", "status": "proved",
             "theorems": ("ready_pc1_spare_T", "ready_pc2_plain_spare_T",
                          "ready_pc2_arm_spare_T")},
            {"step": "ready_ft_edge_T", "status": "proved",
             "theorems": ("ready_ft_edge_T",)},
            # Wilson 11-21 (hspan ruling): on run hspan stays the span checker's premise; on runBK a
            # flush can lower a timestamp (FT deadline D, then edge + 1 < D), so span_min =>
            # hspan there is its own lemma, owed
            # 11-21 (flush lemma): on runF flushes only add (FlushChain, proved). On runBK there is
            # no view: an arming writeback sets ts + dly + ext (ts_wb_bridged), and the edge's
            # flush sets ts to the edge cycle and releases at now + 1 (K4: ts_flush_stepBK,
            # rel_flush_runBK) -- an FT ARM whose edge precedes its deadline D drops the release
            # from D to edge + 1. "Flushes only add" does not hold there.
            # proved 11-22 (ChainBK, Nate's go): the release chain on the bridged run with an
            # arming writeback counted as the checker's ARM gap gA, not dly + ext: hgw (gA <=
            # dly + ext, the timeout path) is the checker's per-word gap fact, the standing the
            # per-word gaps have on run; hge (release + gA <= edge + 1, the edge path) is the
            # same gap's other half: the earliest edge after a release, the peer premise lane_cert
            # prices (arm_floor / arm_j) -- a per-image fact, NOT contract K10 (corrected 11-22:
            # edge_timing is hedge, the edge after the ARM's writeback; gate_lean_build.PREMISES
            # rel_chainBK_ge lists hgw / hge as applies arm_gap). armed_origin ties each flush to
            # its ARM; the chain is anchored
            # at a writeback of the lane, so it never starts inside an armed stretch.
            {"step": "span_min => hspan on runBK (the flush lemma)", "status": "proved",
             "theorems": ("gsumBA_skip", "relBA_hit", "relBA_le", "relBA_wb", "relBA_flat",
                          "rel_chainBA_ge", "rel_chainBK_ge")},
            # proved 11-22 (ReadyBK, Nate's go): each ready_*_T on y's stretch of the flush run
            # (from the start, or from f + 3 after the last flush with the edge word present;
            # the restart window is the kept edge word, K1); a capture before the stretch is
            # not covered (a flush clears the slots but the edge word)
            {"step": "hRdy", "status": "proved",
             "theorems": ("stretch_lift", "ready_pc1_plain_BK", "ready_pc2_plain_BK",
                          "ready_pc2_arm_BK", "ready_pc1_spare_BK", "ready_pc2_plain_spare_BK",
                          "ready_pc2_arm_spare_BK")},
            # proved 11-22 (RestartZS, Nate's go): hZS0 / hHS0 derived on the flush run from
            # check 20's margins at the stretch's first retirement (the margins stay the
            # checker's, applies restart_margin): the release after the flush is never below the
            # stretch start less 2 (restart_runBK + ts_monoT)
            {"step": "hZS", "status": "proved",
             "theorems": ("start_rel_runBK", "hZS0_runBK", "hHS0_runBK")},
        ]},
    # THE RUN OF RECORD (12-06, Nathan's go "repoint"): the composition on K6's armed run
    # (runBT6, the RTL's own step -- K5's survive built in, no renaming). Every old step has its
    # K6 theorem (docs/S6_K6_REPOINT_MAP.md), plus the K6-only steps. Measured against the RTL:
    # the RTL-6 replay of quick_b7 matches the model on every field of every row (model/replay_k6.py)
    "slot_on_composition_k6": {
        "status": "proved",
        "of_record": True,
        "steps": [
            {"step": 'trajectory between flushes (K6: the stretch lift)', "status": "proved",
             "theorems": ('k6_stretch_lift', 'k6_lift')},
            {"step": 'the restart (the window at f + 3: head valid, buffer empty, held 1 or 2)', "status": "proved",
             "theorems": ('buf_flushT6', 'spare_flushT6', 'head_flushT6', 'held12_of_head')},
            {"step": 'certificate from either start (the same theorems, on K6 trajectories)', "status": "proved",
             "theorems": ('head_late_gapT', 'pending_bound_gapT', 'head_of_cert')},
            {"step": 'L1 cut at the last end', "status": "proved",
             "theorems": ('stretch_after_flushA', 'head_valid_runBT6')},
            {"step": 'L2 the first stretch', "status": "proved",
             "theorems": ('stretch_firstA',)},
            {"step": 'L3 head valid or armed', "status": "proved",
             "theorems": ('head_valid_runBT6',)},
            {"step": 'L4 hR on any stretch (from the run-wide bound)', "status": "proved",
             "theorems": ('hR_stretchA', 'hR_stretchA_D', 'hR_stretchA_D_nk')},
            {"step": 'L4 hfree: non-ARM and ARM writebacks', "status": "proved",
             "theorems": ('hfree_runA', 'hrelA_of_gap')},
            {"step": 'L4 hS: the K11 scheduler lemma (engine-level, as is) and the pick of another armed lane', "status": "proved",
             "theorems": ('winA_eq_of_K11', 'winA_ne_none_of_K11', 'winA_bprime', 'winA_released', 'noDec_pickO',
                          'noDec_pickOU')},
            {"step": 'L4 hM / hS closure in span form, the disarm count discharged', "status": "proved",
             "theorems": ('wb_stepA', 'wb_closeA', 'wb_closeA_D', 'wb_stepA_nk', 'wb_closeA_nk',
                          'wb_closeA_D_nk')},
            {"step": 'K6 is the run of record: Wf6, Ord6 and the armed invariant along it (no bridge)', "status": "proved",
             "theorems": ('invA_run', 'inv6_run')},
            {"step": 'flush spacing (K8)', "status": "proved",
             "theorems": ('spacing_runBT6', 'hit_spacing_runBT6', 'no_arms_flush1')},
            {"step": 'hedge: the arming behind every armed cycle', "status": "proved",
             "theorems": ('armed_originA',)},
            {"step": 'hword: a held word keeps its slot and index', "status": "proved",
             "theorems": ('inSlot_keep6', 'inSlot_keepT6')},
            {"step": 'fetch order on K6 (shapes A / B)', "status": "proved",
             "theorems": ('inv6_run', 'ready_ft_edge_K6')},
            {"step": 'keep premise: the kept word present at every end (tag at an edge, head at a timeout)', "status": "proved",
             "theorems": ('hasEdge_of_keep6', 'hedge_of_keep6', 'edge_survives6', 'ts_at_edgeT6')},
            {"step": 'hidxA on K6: the kept index names the tagged slot word', "status": "proved",
             "theorems": ('ready_ft_edge_tag6', 'ready_ft_edge_tagRun6')},
            {"step": "the tag's provenance at a capture (TagProv, ret narrowed to the RTL)", "status": "proved",
             "theorems": ('capW_run', 'k6StretchW_run')},
            {"step": 'spare-capture readiness', "status": "proved",
             "theorems": ('ready_pc1_spare_K6', 'ready_pc2_plain_spare_K6', 'ready_pc2_arm_spare_K6')},
            {"step": 'ready_ft_edge', "status": "proved",
             "theorems": ('ready_ft_edge_K6',)},
            {"step": 'span_min => hspan, the release chain', "status": "proved",
             "theorems": ('rel_chainA_ge',)},
            {"step": 'hRdy', "status": "proved",
             "theorems": ('ready_pc1_plain_K6', 'ready_pc2_plain_K6', 'ready_pc2_arm_K6')},
            {"step": 'hZS (a timeout restart carries a lag, 0 after an edge)', "status": "proved",
             "theorems": ('start_relT6', 'hZS0_runBT6', 'hHS0_runBT6', 'hlag_hitT6')},
            {"step": "the FT timeout's extra response cycle (xr = 1)", "status": "proved",
             "theorems": ('wb_bound_tmoA',)},
            {"step": 'PC+1 after the no-swap writeback', "status": "proved",
             "theorems": ('pc1_capturedT6', 'pc1_headT6', 'pc1_readyT6', 'pc1_heldT6')},
            {"step": 'PC+2 after an edge flush', "status": "proved",
             "theorems": ('pc2_edge_headT6',)},
            {"step": "the timeout pick's lateness and the disarm count", "status": "proved",
             "theorems": ('pick_boundA', 'pickZ_spaceA', 'disarmA', 'closeA_joint', 'pick_boundA_nk',
                          'disarmAU', 'closeA_joint_nk')},
            # step 2 (12-15, Lean audit): the head at release (hhead, contract head_at_release)
            # proved with the closure in one induction, for a lane with no late word
            {"step": "the head at release (hhead) and the closure without it", "status": "proved",
             "theorems": ('head_armed_wait6', 'head_wait_cert6', 'closeA_joint_head',
                          'head_at_release_K6', 'wb_closeA_D_head', 'hR_stretchA_D_head',
                          'closeA_joint_head_nk', 'head_at_release_K6_nk', 'wb_closeA_D_head_nk',
                          'hR_stretchA_D_head_nk')},
            # step 2b (12-15): the same with late words -- the lateness moves the start of the
            # wait (bound release + lat + K + 2; the head valid once armed or lat past release)
            {"step": "late words: the head after its lateness and the closure with it",
             "status": "proved",
             "theorems": ('wb_bound_relAL', 'wb_bound_tmoAL', 'wb_stepAL', 'pick_boundAL',
                          'head_wait_certL', 'closeA_joint_late', 'head_late_K6',
                          'wb_closeA_D_late', 'wb_stepAL_nk', 'pick_boundAL_nk',
                          'closeA_joint_late_nk', 'head_late_K6_nk', 'wb_closeA_D_late_nk')},
            # step 2c (12-15): the closure in the certificate's own terms -- release + Rr + 2 with
            # lane_cert's Rr, the release-term certificate, m / G per pair (check 13r)
            {"step": "the closure in the certificate's terms (lane_cert's Rr / Z / lat literal)",
             "status": "proved",
             "theorems": ('dec_spanAR', 'decOther_spanAR', 'wb_stepAR', 'pick_boundAR',
                          'head_wait_certR', 'closeA_joint_rel', 'head_rel_K6',
                          'wb_closeA_D_rel', 'wb_stepAR_nk', 'pick_boundAR_nk',
                          'closeA_joint_rel_nk', 'head_rel_K6_nk', 'wb_closeA_D_rel_nk')},
        ]},
    # step 2c task 2 (12-15): the USB lane's certified figure on K6 (the model of record). The
    # lane's own bound and head are proved (prio_resp's counterpart, under usb_priority_k6); the
    # certificate's chain values on usbdev closed 12-15 (word_gaps fix); the composition with the
    # generic closure on a USB image proved 12-15 (step 2d, K6Usb) -- every step proved
    "usb_lane_k6": {
        "status": "proved",
        "of_record": False,
        "steps": [
            {"step": "the USB lane's response and head on K6 (priority, lane_cert's USB Rr)",
             "status": "proved",
             "theorems": ('idle3A', 'runA_tmo_idle', 'prio_winA', 'prio_tmoA', 'prio_stepAR',
                          'prio_joint_K6', 'wb_prio_K6', 'head_prio_K6')},
            # step 2d (12-15): K6Usb -- the USB lane's writeback from prio_stepAR and its timeout
            # pick within release + 2 (prio_pickA, hKu: 4 <= K u for the other lanes' disarm
            # count), every other lane at the window bound with its premises asked for y != u
            # only; no K11 (it contradicts the priority at the USB lane's timeout pick:
            # k11_prio_conflict / k11_prio_unsat); the scheduler premises with the priority
            # satisfiable together (usb_sched_sat)
            {"step": "the generic closure on a USB image with the USB lane's bound supplied",
             "status": "proved",
             "theorems": ('ite_pickOU_le', 'cntA_pickOU_le', 'noDec_pickOU',
                          'disarmAU', 'prio_pickA', 'wb_stepAU', 'pick_boundAU',
                          'closeA_joint_usb', 'wb_closeA_D_usb', 'head_usb_K6',
                          'hpri_of_prioWin', 'usb_sched_sat', 'k11_prio_conflict',
                          'k11_prio_unsat')},
            # closed 12-15 (Nate's ruling): word_gaps takes the edge's rebase on every word type;
            # usbdev Z w29 / w38 / w41 9 -> 10, lat / Rr / B / the record unchanged
            {"step": "the USB certificate's chain values on the release gaps (usbdev): lane_cert's "
                     "(b') Rr / Z / lat discharge CertCR (lane-cert check 13r, USB_CERT_REL_OPEN "
                     "empty)", "status": "proved",
             "theorems": ('wb_prio_K6', 'head_prio_K6')},
        ]},
    # Wilson 11-21 (usbdev ruling, top priority): the two shipped images have a FALLTHROUGH ARM
    # on the USB lane, so their slot-off run is run3T -> runF (flushes, disarm cycles), not run;
    # wb_close_span does not reach them
    # proved 11-21 (Nate's go): backs the slot-off stamps; a slot-on figure for these images
    # rests on slot_on_composition's runBK flush lemma (owed) -- agent 1 to confirm which run ships
    "usbdev_flush_stamps": {
        "status": "proved",
        "steps": [
            {"step": "usbdev_dev.hex / usbdev_fpga.hex: hM from the span rule on the flush run",
             "status": "proved",
             "theorems": ("cntF_reach", "cntF_wb_shift", "dec_sepF", "wb_close_spanF",
                          "wb_close_spanT")},
            # 11-21 (hRz check): the USB lane's own R is PrioResp.prio_resp's, stated on run only;
            # on usbdev the USB lane is the flushed lane -- re-derived with flushes (PrioRespF)
            {"step": "USB-lane bound on the flush run (wb_close_spanT's hRz)", "status": "proved",
             "theorems": ("relT_le_fl", "ts_monoF_fl", "ts_constF", "idle3F", "prio_respF",
                          "prio_respT")},
            {"step": "hpri on run3T (prio_respT's: the USB lane wins when ready, head valid)",
             "status": "proved",
             "theorems": ("dec_tsF1", "hpri_bF", "prio_resp_edfF", "prio_resp_edfT")},
            # the flush lemma, runF half (Wilson 11-21 hspan ruling): flushes only add, so on the
            # flush run span_min => hspan stands as on run (the release chain vs the checker's
            # per-word gaps)
            {"step": "the flush lemma for hspan on runF: the release chain across flushes",
             "status": "proved",
             "theorems": ("relT_le_fl", "ts_flushF", "ts_chainF_ge", "ts_chainT_ge")},
        ]},
    # 11-21 (hfree_measure, RTL traces): the EDF theorems (EdfB, RespEdf) carry their own hfree;
    # the gap route does not give it on two EDF-certified images although the RTL meets it
    "edf_hfree": {
        "status": "proved",
        "steps": [
            # proved 11-23 (Nate's go): hfree at or before the release suffices (the strictness
            # only kept y out of its own dispatch at the window's first cycle; Lemma A's step
            # identity needs neither Ready nor NotMid): gap >= L + R + 2. pair_busy lane 0 (gap 40,
            # EDF R 38) meets it exactly; gate_lane_cert check 22e
            {"step": "hfree under the EDF response bounds, gap >= Rr + 2 (pair_busy)",
             "status": "proved",
             "theorems": ("lemA_run_n0", "lemmaA_n0", "wb_bound_edf_le", "wb_close_edf_le")},
            # proved 11-23 (Nate's go): uart_tx_busy lane 0 (REARM gap 20, EDF R 158; window with
            # jitter ~38) on the grid route: lanes 1-4 release together every 20 cycles, so at
            # most 4 other-lane decisions in any 15-window (PackBound, exact), R0 = 14 (RTL worst
            # 14) < gap 20 - 3; gate_lane_cert check 22g
            {"step": "hfree under the EDF response bounds: uart_tx_busy lane 0 (the grid route)",
             "status": "proved",
             "theorems": ("decListR_len", "mem_decListR", "pair_decListR", "grid_run", "hM_grid",
                          "wb_close_mixed")},
        ]},
    # K5 per path (Wilson 11-24): the RTL-side step follows the RTL (SwapRenK.stepBKKR with tm);
    # the spec engine FlushKill.stepBKK -- every composition theorem's -- still kills every
    # in-flight fetch of a flushed lane, so simK_step / simT_step carry `hsurv` (no timeout meets
    # its kept word in flight). A run where a PC+1 refill survives a timeout (4141) is not yet
    # covered by the composition
    # CLOSED 12-06 (Nathan's go): on K6 the spec engine IS the RTL's step -- K6Spec.stepBK6 lets the
    # surviving PC+1 refill land (survK, its ghost index relabelled), and K6Ord.surv_of_ord derives
    # Ok6.surv from Wf6 / Ord6 / keepT, so the composition of record (slot_on_composition_k6) has no
    # hsurv premise. On the chip a survive has not been seen (agent 1: 0 of ~1,900 FT timeouts).
    "k5_timeout_survive": {
        "status": "proved",
        "steps": [
            {"step": "the RTL-side step follows K5 per path; the simulation premised on hsurv",
             "status": "proved",
             "theorems": ("simK_step", "simT_step", "ft_tmo_kill", "ft_tmo_spare",
                          "ft_edge_kill")},
            {"step": "the spec engine under K5 per path (a PC+1 refill surviving a timeout, "
                     "4141): stepBKK / runBK with the timeout flag, or a bound showing the "
                     "survivor's earlier capture never raises a certified figure",
             "status": "proved",
             # on K6's step (the RTL's): the survivor lands, Ok6.surv derived -- no hsurv
             "theorems": ("surv_of_ord", "ord6_step", "inv6_step", "inv6_run")},
        ]},
}

#: must-fire switches (gate_lane_cert M_RC_PREMISE_ORPHAN / M_RC_CONTRACT_NO_MF /
#: M_RC_COMP_EARLY: the milestone marked proved with steps owed)
ORPHAN_MUT = False
NO_MF_MUT = False
COMP_EARLY_MUT = False


def composition_problems(key, comp=None):
    """check 21 (Wilson 11-19): [problem] in COMPOSITION. `key`: gate_lean_build.KEY."""
    comp = COMPOSITION if comp is None else comp
    if COMP_EARLY_MUT:
        # the must-fire plants its own owed step (11-23: every real step is proved, so a mutant
        # that only relabels milestones would find nothing to catch)
        comp = dict(comp, planted_by_gate={"status": "owed", "steps": [
            {"step": "planted", "status": "owed", "what": "must-fire M_RC_COMP_EARLY"}]})
    probs = []
    for m, v in sorted(comp.items()):
        st = "proved" if COMP_EARLY_MUT else v.get("status")
        owed = [s["step"] for s in v["steps"] if s.get("status") != "proved"]
        if st == "proved" and owed:
            probs.append("%s marked proved with %d step(s) owed (%s)"
                         % (m, len(owed), "; ".join(owed[:2])))
        for s in v["steps"]:
            if s.get("status") == "proved":
                th = tuple(s.get("theorems") or ())
                if not th:
                    probs.append("%s / %s: proved, no theorem" % (m, s["step"]))
                probs += ["%s / %s: %s not at the Lean gate" % (m, s["step"], t)
                          for t in th if t not in key]
            elif s.get("status") == "owed":
                if not s.get("what"):
                    probs.append("%s / %s: owed, says nothing owed" % (m, s["step"]))
            else:
                probs.append("%s / %s: status %r" % (m, s["step"], s.get("status")))
    return probs


def _registered():
    """{mutant name}: every must-fire gate_mutant_kills ties to a killer"""
    import gate_mutant_kills as MK
    return set(MK.KILLERS) | set(MK.SCRATCH)


def problems(premises, contracts=None, cprem=None, registered=None):
    """check 21: [problem] for the chain theorem -> contract premise -> RTL contract -> must-fire.
    `premises`: gate_lean_build.PREMISES (or a copy)."""
    contracts = RTL_CONTRACTS if contracts is None else contracts
    cprem = CONTRACT_PREMISES if cprem is None else cprem
    if ORPHAN_MUT:
        premises = dict(premises)
        t0 = sorted(premises)[0]
        premises[t0] = dict(premises[t0],
                            contract=dict(premises[t0]["contract"], orphan_premise=("hT",)))
    if NO_MF_MUT:
        contracts = dict(contracts)
        contracts["K6"] = {k: v for k, v in contracts["K6"].items() if k != "must_fire"}
    probs = []
    used = {}
    for thm, spec in sorted(premises.items()):
        for p in spec["contract"]:
            used.setdefault(p, []).append(thm)
    for p, thms in sorted(used.items()):
        if p not in cprem:
            probs.append("contract premise %s (%s) has no RTL contract listed"
                         % (p, ", ".join(thms)))
        elif not cprem[p].get("rtl"):
            probs.append("contract premise %s maps to no RTL contract" % p)
    for p, v in sorted(cprem.items()):
        for c in v.get("rtl", ()):
            if c not in contracts:
                probs.append("contract premise %s names RTL contract %s, which is not defined"
                             % (p, c))
    reg = None
    for c, v in sorted(contracts.items()):
        mf = v.get("must_fire")
        if not mf:
            probs.append("RTL contract %s has no must-fire entry" % c)
        elif mf.get("status") == PRESENT:
            if not mf.get("name"):
                probs.append("RTL contract %s: must-fire present but unnamed" % c)
            else:
                if reg is None:
                    reg = registered if registered is not None else _registered()
                if mf["name"] not in reg:
                    probs.append("RTL contract %s: must-fire %s is not registered in "
                                 "gate_mutant_kills" % (c, mf["name"]))
        elif mf.get("status") != OWED:
            probs.append("RTL contract %s: must-fire status %r is neither %r nor %r"
                         % (c, mf.get("status"), PRESENT, OWED))
    return probs


def summary(premises):
    """(premises used, contracts, must-fires present, must-fires owed, contracts no premise uses)"""
    used = {p for spec in premises.values() for p in spec["contract"]}
    via = {c for p in used if p in CONTRACT_PREMISES for c in CONTRACT_PREMISES[p]["rtl"]}
    st = [v["must_fire"]["status"] for v in RTL_CONTRACTS.values() if v.get("must_fire")]
    return (sorted(used), len(RTL_CONTRACTS), st.count(PRESENT), st.count(OWED),
            sorted(set(RTL_CONTRACTS) - via))
