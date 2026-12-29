"""Ruling MU -- every mutant is KILLED by a named killer that actually runs, or
is a DECLARED survivor. Nothing in between.

⛔⛔ WHY. `gate_mutant_arms` holds the STRUCTURE of each `ifdef M_*` (minimal
delta, no comments, non-empty, no drift). Nothing held the KILL. Answering MU
measured it, over the 29 mutant defines in `src/` and the bench includes:

  * `test/run_mutants.py` -- 12 kills -- was run by NOTHING: not CI, not
    `run_a2`. Its kills were as old as the day each was last typed.
  * SIX clocked mutants (`M_CK_NEVER_RETIRE`, `M_CK_NO_ALTERNATE`,
    `M_CK_NO_PARK`, `M_CK_HOLD_RETIRES`, `M_CK_REBASE_2D`, ...) were named by
    no script at all -- each killed once by a hand-run probe and recorded in a
    spec. So were `M_ACK_DRIVES_SDA`, `M_BUS_NO_PULLDOWN` and the in-CI
    meaning of `M_PFETCH_NOWAIT`; `M_COMB_OUT` was priced only by hand.
  * And the clean design FAILED Layer R under iverilog (a cross-block race in
    the bench), which no runner had ever shown because none ran it.

⇒ `KILLERS` names, per mutant, the file that kills it. The gate checks that
  the killer EXISTS, that it is ACTUALLY RUN (in `ci/run_gates.sh`'s GATES or
  `model/a2/run_a2.py`'s), and that it names the mutant -- for `run_mutants.py`
  in one of its RUN lists, not merely in prose. `SURVIVORS` names, per mutant,
  why it cannot be killed. A define in neither is RED; an entry for a define
  that no longer exists is RED (stale).
⇒ The kill VERDICTS themselves are the killers' own: this gate holds the
  inventory and the wiring, and each killer reds on a survivor.

⚠ A MUTANT IDENTICAL TO CLEAN is `gate_mutant_arms` rule 3 (empty preprocessed
diff). It is priced here too, on a synthetic arm, because MU names it.
"""

from __future__ import annotations

import glob
import os
import re
import sys
import tempfile

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "test")):
    sys.path.insert(0, _p)

import gate_gates_complete as ggc                                 # noqa: E402

RUN_MUTANTS = "test/run_mutants.py"

#: mutant -> killer. ⛔ The killer must be RUN somewhere (checked) and must
#: name the mutant (checked); `run_mutants.py` must hold it in a RUN list.
KILLERS = {
    # -- run_mutants.py, double buffer / prime / rebase (bench tb_smoke) ----
    "M_BUF_NOINVAL": RUN_MUTANTS, "M_BUF_SWAP": RUN_MUTANTS,
    "M_BUF_CHAINFLIP": RUN_MUTANTS, "M_NO_PRIME": RUN_MUTANTS,
    "M_NO_REBASE": RUN_MUTANTS,
    # -- v2 R1: the word-organised store's addressing (bench tb_smoke) ------
    "M_STORE_BANK_SWAP": RUN_MUTANTS, "M_STORE_ROW_OFF1": RUN_MUTANTS,
    "M_STORE_WRONG_BANK": RUN_MUTANTS,
    # -- v2 step 2: the load's magic check (the equivalence gate's load section)
    "M_NO_MAGIC": "model/gate_v2_equiv.py",
    "M_PREDECODE_STALE": "test/run_branch_check.py",
    # -- v2 PIT chunk 1: the SNIFF capture, bit for bit vs the golden encoder
    # -- the s12 note (11-11): pe_pit_s12's registered step flags / divisor mask,
    # killed on run_pit_gcd's CI subset (assertion arm + record arm) --------
    "M_BX_LOW": "test/run_pit_gcd.py", "M_BX_K4": "test/run_pit_gcd.py",   # the byte engine (Wilson 12-02)
    "M_SPARE_ROW_LOW": "test/run_pit_s3.py",  # the store's spare half (Wilson 12-02)
    # run_pit_s3 is a CI gate since 11-12 (Wilson: GATE); both die there, each
    # red on its own case (Linux Verilator, 11-12)
    "M_S3_LAST_KEEP": "test/run_pit_s3.py", "M_SRAM_WBUF_OVF": "test/run_pit_s3.py",
    # the re-anchor floor (Wilson 11-12): the writeback visible a cycle early must
    # land exactly one cycle under the floor at both d
    "M_REAN_FLOOR_EARLY": "test/run_rean_floor.py",
    # the rest of the 11-07 orphans: run_pit_s12 / run_pit_clk are CI gates since
    # 11-12; each mutant red on its own case (Linux Verilator, 11-12)
    "M_S12_NO_RIVAL": "test/run_pit_s12.py",
    "M_S12_NO_REF2": "test/run_pit_s12.py",
    "M_S12_NO_R2": "test/run_pit_s12.py",
    "M_S12_NO_BODYCHK": "test/run_pit_s12.py",
    "M_S12_NO_IRREG": "test/run_pit_s12.py",
    "M_S12_NO_SPAN": "test/run_pit_s12.py",
    "M_CK_ACK_KEEP": "test/run_pit_clk.py",
    "M_CK_EDGE_INV": "test/run_pit_clk.py",
    "M_CK_NO_SR": "test/run_pit_clk.py",
    "M_CK_CS_INV": "test/run_pit_clk.py",
    "M_CK_LSB": "test/run_pit_clk.py",
    "M_CK_NO_REFUSE": "test/run_pit_clk.py",
    "M_CK_WHY_SWAP": "test/run_pit_clk.py",
    "M_CK_CPOL_INV": "test/run_pit_clk.py",
    # a second SNIFF run without a reset (Wilson 11-17): st_done left set across
    # !run -- killed by pit-clk's two-run checks (store and table cycle)
    "M_PIT_STALE_DONE": "test/run_pit_clk.py",
    # the round-trip bench's load check (12-06): tb_rt's I2C ACK target live during the
    # emulator's image load rewrites program bytes -- i2c_sr's round trip red on the B line
    "M_RT_ACK_IN_LOAD": "test/run_pit_rt.py",
    "M_PIT_K_OFF1": "test/run_pit_capture.py", "M_PIT_MASK_DROP": "test/run_pit_capture.py",
    "M_PIT_NO_OVERRUN": "test/run_pit_capture.py", "M_PIT_WHY_DROP": "test/run_pit_capture.py",
    "M_PIT_NO_SAT": "test/run_pit_capture.py",
    "M_PIT_NO_BUDGET": "test/run_pit_capture.py", "M_PIT_LV0_INV": "test/run_pit_capture.py",
    # v2.1 (12-10), package A: the capture prescaler -- each red on its own pre_* case
    "M_PIT_PRE_AFTER_SAT": "test/run_pit_capture.py", "M_PIT_PRE_RECORD_ONE": "test/run_pit_capture.py",
    "M_PIT_PRE_PHASE": "test/run_pit_capture.py", "M_PIT_PRE_ECHO_DROP": "test/run_pit_capture.py",
    # v2.1, package B: the width class -- each red on its own s12_pw_* (or named v2) case
    "M_S12_PW_POOL": "test/run_pit_s12.py", "M_S12_PW_C16": "test/run_pit_s12.py",
    "M_S12_PW_NO_78": "test/run_pit_s12.py", "M_S12_PW_ONE_LEVEL": "test/run_pit_s12.py",
    "M_S12_PW_NO_V2": "test/run_pit_s12.py", "M_S12_PW_FIRST": "test/run_pit_s12.py",
    "M_S12_PW_NO_GAP": "test/run_pit_s12.py", "M_S12_PW_NO_VAR": "test/run_pit_s12.py",
    # -- v2 PIT chunk 2: stage 0, the role table bit for bit vs the frozen model
    # -- v2 latch store (Wilson 10-31): the power-up fill's must-fires, killed by
    # gate store-latch (its "must-fire" rows: FILL NOT RANDOM, a narrow read of 0)
    "M_STORE_NO_FILL": "test/gate_store_latch.py",
    "M_STORE_DROP_ROW0": "test/gate_store_latch.py",
    # the shared row-read tree (Wilson 11-01): a reversed node, killed by the tree arm
    "M_ROWMUX_NODE": "test/gate_store_latch.py",
    # the pre-decode (Wilson 11-03): registered one cycle late, the wrong row
    "M_PREDECODE_LATE": "test/gate_store_latch.py",
    "M_S0_PAIR_ORDER": "test/run_pit_s0.py", "M_S0_MED_OFF1": "test/run_pit_s0.py",
    "M_S0_NO_MOD9": "test/run_pit_s0.py", "M_S0_NO_FLOOR": "test/run_pit_s0.py",
    "M_S0_NO_AMBIG": "test/run_pit_s0.py",
    # CE1: the rebase at the observed rise (an `elsif` arm, undiscovered
    # until 10-27) -- killed on t_HIGH >= d by the UM10204 gate
    "M_CK_RISE_ELIGIBLE": "model/a2/gate_um10204.py",
    # -- v2 primitive 1: BRANCH_BIT (bench tb_equiv +BRCHECK) ---------------
    "M_BR_TGT_OFF1": "test/run_branch_check.py", "M_BR_ALWAYS": "test/run_branch_check.py",
    "M_BR_NEVER": "test/run_branch_check.py", "M_BR_LVL_INV": "test/run_branch_check.py",
    "M_BR_FETCH_PAST": "test/run_branch_check.py", "M_BR_W_ZERO": "test/run_branch_check.py",
    # -- v2 primitive 2: CMP_BRANCH (same bench) ------------------------------
    "M_CMP_ORDER_IGN": "test/run_branch_check.py", "M_CMP_IMM_OFF1": "test/run_branch_check.py",
    "M_CMP_MASK_IGN": "test/run_branch_check.py", "M_CMP_INV": "test/run_branch_check.py",
    "M_LOOP_OFF1": "test/run_branch_check.py", "M_LOOP_NOEXIT": "test/run_branch_check.py",
    "M_LOOP_NORESET": "test/run_branch_check.py",
    # -- v2 primitive 3 bundle 1: the two-pin level ARM (bench tb_arm2) -------
    "M_ARM2_ONEPIN": "test/run_arm2.py", "M_ARM2_EDGE": "test/run_arm2.py",
    "M_ARM2_POL": "test/run_arm2.py", "M_ARM2_UNGUARDED": "test/run_arm2.py",
    # -- v2 primitive 3 bundle 2: the pair, SHIFTI, the self-timed byte (tb_pair)
    "M_PAIR_COPY": "test/run_pair.py", "M_PAIR_SE0_SHIFT": "test/run_pair.py",
    "M_ST_EARLY": "test/run_pair.py",
    # progress.vh's per-action liveness bound (Wilson 11-14): run_pair P6
    "M_ST_NEVER_LAST": "test/run_pair.py", "M_ST_LATE8": "test/run_pair.py",
    # the ARM/dispatcher batch (Wilson 11-14)
    "M_GLOBAL_STALL": "test/run_mutants.py",     # progress.vh layer S, corpus_all5
    "M_HALF_NOW": "test/run_usbrx.py",           # M14's phase walk without the nop
    "M_QUAL_IGNORED": "test/run_usbaddr.py",     # Q1 glitch
    "M_QUAL_GT": "test/run_usbaddr.py",          # Q3b EOP 26 (RTL-13, timer T4)
    "M_FT_TMO_LATE": "test/run_usbaddr.py",      # T6c reply +1 (RTL-14, timer T6); run_arm2 T2c too (RTL-20)
    "M_ARM_TMO_LATE": "test/run_arm2.py",        # T1c edge one past the deadline (RTL-19, timer T1)
    "M_ARM_TIE_TMO": "test/run_arm2.py",         # T1b edge on the deadline (V2E5, Wilson 12-02)
    "M_V2E6_NOCLEAR": "test/run_arm2.py",        # V2E6 iter2-4: an FT edge exit past the LOOP word (12-03)
    # -- 12-01 blocks: registered here 12-01 (the gate was red on them since they landed) --
    "M_FT_USB_NORAISE": "test/run_usbaddr.py",   # POS-4: A8 via FTUSB
    "M_CAN_CRC_STALE": "test/run_can.py", "M_CAN_STUFF6": "test/run_can.py",
    "M_CAN_STUFF_NOFLAG": "test/run_can.py", "M_CAN_NO_SJW": "test/run_can.py",   # RTL-17 glitch
    "M_CAN_SJW_FIXED": "test/run_can.py",   # 12-06: the worst-case drift frame (r->d every 10 bits, ERR -22)
    "M_RECV_NO_REANCHOR": "test/run_recv.py",
    "M_V2E2_NO_BACKSTOP": "test/run_v2e2_backstop.py",
    "M_V2E2_WIDE": "test/run_v2e2_backstop.py",   # V2E8 (12-29): an FT ARM at byte 504, PC+2 = byte 0
    "M_WIN_LATE_PASS": "test/run_window.py", "M_WIN_NOTE_SIDE": "test/run_window.py",
    "M_WIN_NO_BLIND": "test/run_window.py", "M_WIN_NO_EARLY": "test/run_window.py",
    "M_WIN_PRESCALE_X1": "test/run_window.py", "M_WIN_STALE": "test/run_window.py",
    # -- the CRC unit, opcode 15 (Nathan 12-06): each red on exactly its predicted arms --
    "M_CRC_NO_INIT": "test/run_crc.py", "M_CRC_POLY_BIT": "test/run_crc.py",
    "M_CRC_EMIT_HOST": "test/run_crc.py", "M_CRC_CHECK_ALWAYS_OK": "test/run_crc.py",
    "M_CRC_DIR": "test/run_crc.py",
    "M_WIN_HI_GT": "test/run_window_top.py",     # top_never x4096 hi 1023 (RTL-15, timer T8)
    "M_FT_HALTS": "test/run_usbaddr.py",         # A7 pending
    "M_FT_NOSKIP": "test/run_usbaddr.py",        # A13b OUT to 7
    # (moved from run_arm2 A4 with slot buffer piece 3, 11-22: the kept edge word left
    # that image no refetch to race; run_ftflush's busy-port sweep reaches both)
    "M_FT_SCAN_RACE": "test/run_ftflush.py",     # the scan selects a flushing lane
    "M_FT_NO_PKILL": "test/run_ftflush.py",      # K5 the in-flight fetch filed after the flush
    # the slot buffer, piece 3 (Wilson 11-22): the FALLTHROUGH flush, K1-K6 + the edge tag
    "M_FT_DROP_EDGE": "test/run_ftflush.py", "M_FT_CAP_LOST": "test/run_ftflush.py",
    "M_FT_KEEP_TMO": "test/run_ftflush.py", "M_FT_LOAD_LATE": "test/run_ftflush.py",
    "M_FT_REL_LATE": "test/run_ftflush.py", "M_FT_CAP_FILES": "test/run_ftflush.py",
    "M_FT_TMO_KEEP": "test/run_ftflush.py", "M_FT_TAG_LOST": "test/run_ftflush.py",
    # piece 4 (Wilson 11-20 / 11-22): the scheduler contracts' must-fires
    "M_K10_EARLY": "test/run_ftflush.py", "M_K11_EARLY": "test/run_ftflush.py",
    "M_SCHED_SKIP": "test/run_ftflush.py",
    # what a clocked park leaves behind (Wilson 11-23)
    "M_PARK_KEEPS_FT": "test/run_ftflush.py", "M_PARK_KEEPS_QUAL": "test/run_ftflush.py",
    "M_PARK_STUCK": "test/run_ftflush.py", "M_TAG_STALE": "test/run_ftflush.py",
    "M_FT_TMO_LOADRACE": "test/run_ftflush.py", "M_TMOPICK_DISPATCH": "test/run_ftflush.py",
    "M_PARKARM_MARK": "test/run_ftflush.py", "M_FT_TMO_CAPKEEP": "test/run_ftflush.py",
    "M_TMO_TAG_KEEP": "test/run_ftflush.py",
    "M_FT_TMO_WIDE": "test/run_ftflush.py",      # 12-29: the timeout's scan guard blocks every lane (SLOTUSB)
    "M_FT_TMO_SCAN": "test/run_ftflush.py",      # V2E7 (12-28): the scan fetches in an FT timeout's cycle
    "M_N2_NOGUARD": "test/run_ftflush.py",       # N2 (ruling 12-03): a park's rise runs the SOF writes (TB_N2_BYPASS)
    "M_FT_REFLUSH": "test/run_arm2.py",          # A4-K8 a second flush at f + 1 (K8's check)
    # the slot buffer, piece 2 (Wilson 11-21): pe_engine's SLOT assertions
    "M_SLOT_RAISE_LATE": "test/run_slotbuf.py", "M_SLOT_LIFO": "test/run_slotbuf.py",
    "M_SLOT_OVER_USB": "test/run_slotbuf.py", "M_SLOT_BELOW_BR1": "test/run_slotbuf.py",
    "M_SLOT_YIELD_UNGATED": "test/run_slotbuf.py", "M_SLOT_BEFORE_PRIME": "test/run_slotbuf.py",
    "M_SLOT_FILE_NONE": "test/run_slotbuf.py",
    # usb_priority_k6 (12-15, Lean premise hpri): a TEST-SIDE plant -- the `ifdef` is in the
    # monitor test/usbpri_mon.v, which forces the engine's `ready` from outside (src/ untouched):
    # the scheduler passes over the released, head-valid USB lane; USBPRI reports it
    "M_USB_PRI_PASSOVER": "test/run_usbpri.py",
    # disp_released_only (12-24, Lean premise hwin): a TEST-SIDE plant -- the `ifdef` is in the
    # monitor test/contract_mon.v, which forces `ready` to offer unreleased lanes; DISPREL reports it
    "M_CMON_DISP_UNREL": "test/run_contracts.py",
    "M_SLOT_PAST_NPF": "test/run_slotbuf.py", "M_SLOT_NOMASK": "test/run_slotbuf.py",
    "M_SG_NOSPARE": "test/run_symgen.py",        # the spare codes read as HOLD: nrzi, biphase
    "M_SG_LAT_LONG": "test/run_symgen.py",       # lat_* arms, first edge SG + LAT + 3 (RTL-10, timer T9)
    "M_FLAG_AV_LATE": "test/run_flags.py",       # t11 before / at / c0, the WAIT picked POST + 2 (RTL-10, timer T11)
    "M_NOTMO_WRAP": "test/run_pair.py",          # P7 hold_2p15 / 2p16 / 3p15, the untimed ARM times out at 2^15 (RTL-10, timer T12)
    "M_FLAG_NOGATE": "test/run_flags.py",        # WAIT does not hold the lane
    "M_FLAG_NOCONSUME": "test/run_flags.py",     # WAIT never consumes its count
    "M_FLAG_POST2": "test/run_flags.py",         # a POST counts two flags: the FLAG1 assertion
    "M_OBSERVE_CONSUMES": "test/run_flags.py",   # OBSERVE consumes: the second look sees 1
    "M_WAIT_NO_CAP": "test/run_flags.py",        # V2E4: the late arms stall to release + 2^16
    "M_DS_SAMPLE_AFTER": "test/run_drive_sample.py",  # the round trip: RX gets our own byte
    "M_DS_NO_TXADV": "test/run_drive_sample.py",      # the round trip: the target gets 0x01
    "M_PRIME_NEWPRIO": "test/gate_batch_equiv.py",  # the one-cycle earlier start
    # -- bundle 3: the USB receive -- NRZI, unstuffing, re-anchoring (tb_usbrx)
    "M_NO_REANCHOR": "test/run_usbrx.py", "M_UNSTUFF_KEEP": "test/run_usbrx.py",
    "M_STUFF_NOFLAG": "test/run_usbrx.py", "M_REAN_NOCOMP": "test/run_usbrx.py",
    # -- bundle 4: the RX CRC16 + the flags as virtual pins (tb_usbrx)
    "M_CRC_ALWAYS_OK": "test/run_usbcrc.py", "M_CRC_NO_PRIME": "test/run_usbcrc.py",
    # -- bundle 5: the response buffer, READY, IN -> DATA -> ACK (tb_usbbuf)
    "M_READY_ALWAYS": "test/run_usbbuf.py", "M_READY_CLR_ON_SEND": "test/run_usbbuf.py",
    "M_BUF_NO_REFUSE": "test/run_usbbuf.py", "M_TAG3_ALWAYS_BUF": "test/run_usbbuf.py",
    # -- bundle 6 (step 7a): the address, the token check, the commits (tb_usbdev)
    "M_ADDR_EARLY": "test/run_usbaddr.py", "M_ADDR_NOCHECK": "test/run_usbaddr.py",
    "M_ADDR_ACK_ONLY": "test/run_usbaddr.py", "M_EP_NOCHECK": "test/run_usbaddr.py",
    "M_CRC5_OK": "test/run_usbaddr.py", "M_ADDR_OK_EARLY": "test/run_usbaddr.py",
    "M_COMMIT_ON_DATA": "test/run_usbaddr.py", "M_CTL_AS_QUEUE": "test/run_usbaddr.py",
    # -- bundle 6 (step 7a): the bus reset, the fence (tb_usbdev)
    "M_RST_NEVER": "test/run_usbrst.py", "M_RST_SHORT": "test/run_usbrst.py",
    "M_RST_KEEP_ADDR": "test/run_usbrst.py", "M_RST_KEEP_READY": "test/run_usbrst.py",
    "M_RST_NO_FENCE": "test/run_usbrst.py", "M_RST_ANY": "test/run_usbrst.py",
    "M_RST_EARLY": "test/run_usbrst.py",         # R4a SE0 N_RST - 1 (RTL-21, timer T5)
    # silicon fix #2: killed on VALUE by Layer V1 (tb_trace, corpus_i2c)
    "M_TX_LOAD_ANYPHASE": RUN_MUTANTS,
    # silicon fix #3: killed on VALUE by Layer V-RX (tb_trace, corpus_spim)
    "M_CKRX_HEADER_PIN": RUN_MUTANTS,
    "M_CKRX_PP_OBSERVED": RUN_MUTANTS,
    # -- run_mutants.py, other benches ---------------------------------------
    "M_SHIFT_CLK_ALIAS": RUN_MUTANTS, "M_TX_IGNORE_TAG": RUN_MUTANTS,
    "M_TIMEOUT_PROCEED": RUN_MUTANTS, "M_UNGUARDED_ARMPIN": RUN_MUTANTS,
    "M_UNGUARDED_SAMPLE": RUN_MUTANTS, "M_SHARED_BITP": RUN_MUTANTS,
    "M_RX_NO_LANE": RUN_MUTANTS,
    # -- run_mutants.py, the clocked family (MU) -----------------------------
    "M_CK_NEVER_RETIRE": RUN_MUTANTS, "M_CK_NO_ALTERNATE": RUN_MUTANTS,
    "M_CK_NO_PARK": RUN_MUTANTS, "M_CK_HOLD_RETIRES": RUN_MUTANTS,
    "M_CK_REBASE_2D": RUN_MUTANTS, "M_CK_HOLD_INVAL": RUN_MUTANTS,
    "M_PFETCH_BOTH_INVAL": RUN_MUTANTS, "M_PFETCH_NOWAIT": RUN_MUTANTS,
    "M_ACK_DRIVES_SDA": RUN_MUTANTS, "M_BUS_NO_PULLDOWN": RUN_MUTANTS,
    # -- dedicated gates ------------------------------------------------------
    "M_NO_STORE_FULL": "model/gate_store_full.py",
    # RULING TF4: the naive retiming of TF1. The smoke bench PASSES on it;
    # only an exact schedule comparison sees a one-cycle shift.
    "M_TF1_LATE": "test/run_lockstep.py",
    # TF2-R3: a lane halted this cycle stays eligible one more
    "M_TF2_LIVE_LATE": "test/run_lockstep.py",
    "M_CK_OD_CLK_DRIVE": "test/gate_corpus_trace.py",
    "M_COMB_OUT": "model/gate_f2_local.py",
    # ruling CDC5: structural, on the M_CDC_RAW netlist; ui_in[7] -> run named
    "M_CDC_RAW": "model/gate_cdc.py",
    # CDC-Q (Wilson 11-10): equiv_induct leaves the mutated capture UNPROVEN
    "M_CDC_UB_UNGATED": "model/gate_cdc_qual.py",
    "M_CDC_RAW_WR": "model/gate_cdc_qual.py",
    # macro inputs (Wilson 11-10): the raw byte back on the SRAM data pins
    "M_MACRO_RAW_BWD": "model/gate_macro_inputs.py",
    # ruling RX2: rx_e2e on corpus_all5 seed 1, 200k cycles (corpus gate, CI)
    "M_RX_NO_CAPGATE": "test/gate_corpus_trace.py",
    # ruling EX1: the d = 4 SPI read -- EARLY fails EX1 + rx_e2e; LATE has no
    # functional failure and is killed by never using the exact edge
    # (boundary consumes 0 against 1,016 clean)
    "M_RX_CAPGATE_EARLY": "test/gate_corpus_trace.py",
    "M_RX_CAPGATE_LATE": "test/gate_corpus_trace.py",
    # ruling CS1: inv_cdc.vh on corpus_sptgt (run_mutants' clocked family)
    "M_CS_RAW_D": "test/run_mutants.py",
    # -- WF2: a reload is a clean slate (run_reload: each red for its OWN
    # reason, matched on the FAIL text, not merely "some FAIL") --------------
    "M_NO_RELOAD_RESET": "test/run_reload.py",
    "M_NO_HALT_IDLE": "test/run_reload.py",
    "M_NO_RELOAD_FLUSH": "test/run_reload.py",
    "M_HALT_KEEP_CKBIT": "test/run_reload.py",
    "M_HALT_KEEP_HOLD": "test/run_reload.py",
    # reset-network halt: the twins on the halting reset -- the `keep` arm
    "M_KEEP_ON_HALT": "test/run_reload.py",
    "M_ONE_PHASE_HALT": "test/run_reload.py",
    # silicon fix #8 undone: moves the 9 TX images' digests (and reproduces
    # the pre-fix ones exactly -- the re-record's proof)
    "M_TX_PRELOAD": "test/run_lockstep.py",
    # -- rulings K and U --------------------------------------------------------
    "M_SHIFTIN_UNHELD": "model/gate_sda_hold.py",
    "M_HOLD_CLOCKED_ONLY": "model/gate_sda_hold.py",
    # -- ruling W -----------------------------------------------------------------
    "M_NO_HOLD_GATE": "model/gate_sda_hold.py",
    "M_SHIFTIN_UC_UNHELD": "model/gate_sda_hold.py",
    # ⚠ LOCAL ONLY: judged by sigrok's foreign I2C decoder, which CI does not
    # install -- so it runs under `run_a2.py` with the other sigrok gates.
    "M_IGNORE_ORDER": "test/run_i2c.py",
    # RTL-12 (timer T3): the stretch watchdog compare as >, a real stretch of bound + 1
    # completes (run_ckack wd_p1; local, sigrok, like the rest of run_ckack)
    "M_CK_WDOG_GT": "test/run_ckack.py",
    # -- rulings CE1 / CE2 -------------------------------------------------------
    # HALF_HIGH ignored: CI's phase measurement (`half_mutant` arm) runs a
    # full-d HIGH where the lane is HALF_HIGH; `run_ckack` (local) also kills
    # it on Layer B gaps and the SCL period. The gl_test arms kill both.
    "M_HALF_IGNORED": "model/a2/gate_um10204.py",
    # CLK_INV ignored: the READs stop being mode 1 at the pins and the chip
    # receives 5B C4 one bit early (`run_spifram`, local, sigrok).
    "M_CLKINV_IGNORED": "test/run_spifram.py",
}

#: mutant -> why no killer exists. Each is recorded at its site too.
SURVIVORS = {
    # v2.1 (12-10): the build switch's own must-fire. No bench builds EN_PITW = 0, so no simulation
    # can kill it; its killer is the split equivalence of the EN_PITW = 0 build against v2
    # (model/eqsplit, gate param EN_PITW=0), which must end NOT PROVEN with it defined.
    "M_PITW_LEAK": "EN_PITW = 0 with the prescale latch and the width class still live; no bench "
                   "builds EN_PITW = 0, so its killer is the EN_PITW = 0 split equivalence against "
                   "v2 (model/eqsplit), which must end NOT PROVEN under it -- a proof must-fire, "
                   "not a simulation one.",
    "M_NOOP_DRIVES": "out-of-range writes are silently ignored by the "
                     "simulators, so removing the guard changes nothing a "
                     "bench can see; the guard is real logic (3 cells in the "
                     "netlist) kept for synthesis portability.",
    "M_CK_NO_PHASE_RESET": "every clocked action already leaves the phase at "
                           "LOW and power-on resets it; the reset is defensive "
                           "(a lane halted mid-action).",
    "M_OD_CLK_PUSHPULL": "equivalent in the clocked path: every open-drain "
                         "clocked HIGH routes through the release arm; D2's "
                         "live must-fire is M_CK_OD_CLK_DRIVE.",
    # ⭐ RULING TM1 / TM2: EQUIVALENT BY REQUIREMENT. These are the timing
    # fixes' old forms; the ruling demands the new form be cycle-identical,
    # so a bench that COULD kill one would be reporting a failed fix. Their
    # evidence is the lockstep (pin + dispatch streams byte-identical vs the
    # pre-fix RTL), and for the argmin rewrite the SymbiYosys miter.
    "M_TM1_UNREG": "the old direct hold-counter load; TM1 records the load "
                   "and lands it a cycle later as SDA_HS - 1, so `l_hcnt` is "
                   "equal in every cycle -- equivalent by requirement.",
    # ⭐ RULING PR2: same standing. Its evidence is the lockstep vs 94cebb7
    # and `test/inv_curck.vh` in every bench (priced by S_PR_CKSTALE).
    "M_PR_CURSEL": "the old `l_clkpin[cur]` select; PR2 registers the same "
                   "value as `cur_ck` at dispatch and on a header write to "
                   "the current lane, so every clock-pin access reads the "
                   "same pin in the same cycle -- equivalent by requirement.",
    # ⭐ W6 (Wilson 11-13): TF3's old form, kept as an INSTRUMENT CONTROL, not a
    # defect -- run_dstar_check builds it and REQUIRES arm C RQ > 0 under it.
    "M_PF_LIVE_WINNER": "the pre-TF3 prefetch priority (the LIVE winner served "
                        "first); functionally a valid engine, so no bench kills "
                        "it -- its role is test/run_dstar_check.py's control, "
                        "which goes red if it stops showing a refill wait.",
}


#: ⛔⛔ RULING AC2 -- SCRATCH MUTANTS, REGISTERED. A mutant built into scratch
#: from `src/`'s own text (so lock hygiene charges no harden for a test-only
#: change) has no `ifdef` for `discover()` to find, and a mutant nothing
#: tracks decays quietly -- this project has seen it. So each killer DECLARES
#: its scratch mutants in a module-level `SCRATCH_MUTANTS = {name: what}`, and
#: this table names the killer. Red if a declared one is unlisted, a listed one
#: is declared nowhere (stale), the declaring file is not the listed killer,
#: or the killer is run by nothing. The KILL is the killer's own verdict, as
#: for `KILLERS`: each one reds when its scratch mutant survives.
SCRATCH = {
    # ruling W4: the slow-refill copy; the live subset kills it in CI
    "S_W4_SLOW_REFILL": "test/run_w_sweep.py",
    # ruling PR2: the registered clock pin left stale; inv_curck.vh must fire
    # (W live subset, CI)
    "S_PR_CKSTALE": "test/run_w_sweep.py",
    # ruling ACK (b): the wrong-instant SHIFTIN sampler; local (sigrok)
    "S_CK_COMMANDED_RISE": "test/run_ckack.py",
    # ruling CI5: the clocked SHIFT drives the header pin; V2 on the action
    # pin must catch it (a header-pin checker would not); CI
    "S_TX_HEADER_PIN": "test/run_cktx.py",
    # Wilson (WF2 #8 follow-up): the queue head read from the NEWER slot --
    # tb_tx's per-byte order check kills it (CI, run_mutants)
    "S_HEAD_NEWER": "test/run_mutants.py",
    # Wilson: two queues' heads swapped -- tb_tx's cross-queue diagnosis
    # (distinct per-queue data); also V2 pins-only red in run_cktx
    "S_QUEUE_SWAP": "test/run_mutants.py",
    # Wilson 11-03: the bound store's clock-gate enable inverted -- the bound
    # arm of gate store-latch, on the PDK's own models, must fail (CI)
    "S_ICG_POLARITY": "test/gate_store_latch.py",
    # the Lean proofs (Wilson 11-12; a2 f0a3454): a sorry, an axiom, a moved
    # constant -- each planted in a temp copy; gate lean-build reds on each (CI, lean shard)
    "M_LEAN_SORRY": "model/gate_lean_build.py",
    "M_LEAN_AXIOM": "model/gate_lean_build.py",
    "M_LEAN_CONST": "model/gate_lean_build.py",
    # the premise lists (Wilson 11-19): an extra hypothesis planted in a run-level theorem's
    # signature -- gate lean-build check 6 reds on the unlisted premise (CI, lean shard)
    "M_LEAN_PREMISE_UNLISTED": "model/gate_lean_build.py",
    # K3's buffer clause (Wilson 11-22): a planted step leaving the edge word in the buffer --
    # the invariants EdgeBuf rests on no longer build, gate lean-build reds (CI, lean shard)
    "M_LEAN_EDGE_BUFFERED": "model/gate_lean_build.py",
    # K12 Part A (11-22): the RTL step swapping at every writeback -- SwapRen.sim_step no longer
    # builds, gate lean-build reds (CI, lean shard)
    "M_LEAN_SWAP_ALWAYS": "model/gate_lean_build.py",
    # option 2, S1a (11-24): ft_k6 ignoring the spare's tag -- K6Wf.hf6_step no longer builds,
    # gate lean-build reds (CI, lean shard)
    "M_LEAN_K6_UNTAGGED": "model/gate_lean_build.py",
    # option 2, S1b (11-24): stepBK6 without K5's survive relabel -- K6Ord (z_psq, under o4_step)
    # no longer builds, gate lean-build reds (CI, lean shard)
    "M_LEAN_K6_SURV_INDEX": "model/gate_lean_build.py",
    # option 2, S2 (11-24): the armed run on K6's placement without the arming -- K6Spec.stepBT6_quiet
    # and K6Arm (stepBT6_armed / armB_step) no longer build, gate lean-build reds (CI, lean shard)
    "M_LEAN_K6_NOARM": "model/gate_lean_build.py",
    # the USB sweep (Wilson 11-13 condition 4; a2 02bf147): the deadline margin at 1
    # -- gate usb_sweep's J <= 2 reds (CI, sim2)
    "M_USB_MARGIN1": "model/gate_usb_sweep.py",
    # the RTL contracts' must-fires (12-24, model/rtl_contracts.py): scratch copies of pe_engine,
    # each red on its own check in test/run_contracts.py (CI, shard trace)
    "S_PEDGE_UNTAGGED": "test/run_contracts.py",       # pedge: contract_mon PEDGE
    "S_PC1_TAGGED": "test/run_contracts.py",           # pc1_first: contract_mon PC1FIRST
    "S_K7_OWN_PTR": "test/run_contracts.py",           # K7: pe_engine SLOTORD
    "S_BUFENG_RR_REVERSE": "test/run_contracts.py",    # bufeng_cycle: the K6 replay diverges
    "S_HEAD_LATE_REFILL": "test/run_contracts.py",     # head_at_release: contract_mon HEADREL
    "S_EDF_TIE_FLIP": "test/run_contracts.py",         # edf_order (ties): contract_mon EDFORDER
    "S_EDF_LATER": "test/run_contracts.py",            # edf_order (a later deadline): EDFORDER
    "S_SLOT_OWE_NODEC": "test/run_contracts.py",       # slot_owe: contract_mon SLOTOWE / SLOTCNT
    "S_ARM_NORAISE": "test/run_contracts.py",          # slot_traffic_iff_arm: contract_mon ARMRAISE
    "S_RW_BUFTAG": "test/run_contracts.py",            # refill_buf_untagged: contract_mon RWBUF
    "S_RW_ISSTAG": "test/run_contracts.py",            # refill_issue_untagged: contract_mon RWISS
    "S_RW_SQANY": "test/run_contracts.py",             # refill_charge_le_b: contract_mon RWCHG
    "S_HALT_NAMED": "test/run_contracts.py",           # disp_released_only (hwinH): DISPREL
    "S_SQ_HALTED": "test/run_contracts.py",            # slot_req_live: contract_mon SQLIVE
    "S_WDOG_SHORT": "test/run_contracts.py",           # no_watchdog_fire: contract_mon WDOG
    "S_H0_HALT": "test/run_contracts.py",              # start_all_live: contract_mon H0LIVE
    "S_RW_SPARETAG": "test/run_contracts.py",          # refill_spare_untagged: contract_mon RWSPARE
    "S_OBSERVE_POSTS": "test/run_flags.py",            # observe_no_post: the OBSERVE image's CMP
}


def discover_scratch():
    """{name: file} for every `SCRATCH_MUTANTS` dict declared at module level
    in model/ and test/ (probe_* excluded)."""
    import ast
    found = {}
    for base in ("model", "test"):
        for p in sorted(glob.glob(os.path.join(ROOT, base, "**", "*.py"),
                                  recursive=True)):
            if os.path.basename(p).startswith("probe_"):
                continue
            with open(p, encoding="utf-8") as fh:
                tree = ast.parse(fh.read(), filename=p)
            rel = os.path.relpath(p, ROOT).replace(os.sep, "/")
            for node in tree.body:
                if (isinstance(node, ast.Assign) and isinstance(node.value,
                                                                ast.Dict)
                        and any(isinstance(t, ast.Name)
                                and t.id == "SCRATCH_MUTANTS"
                                for t in node.targets)):
                    for k in node.value.keys:
                        if isinstance(k, ast.Constant):
                            found[k.value] = rel
    return found


def audit_scratch(found, table, ran):
    probs = []
    for m, f in sorted(found.items()):
        if m not in table:
            probs.append("scratch mutant %s (declared in %s) is UNLISTED"
                         % (m, f))
        elif table[m] != f:
            probs.append("scratch mutant %s is declared in %s but listed "
                         "against %s" % (m, f, table[m]))
    for m, k in sorted(table.items()):
        if m not in found:
            probs.append("scratch mutant %s is listed but declared nowhere "
                         "-- stale" % m)
        if k not in ran:
            probs.append("scratch mutant %s's killer %s is run by NOTHING "
                         "(not CI, not run_a2)" % (m, k))
    return probs


def discover():
    """Every `ifdef`/`ifndef`/`elsif M_*` in the RTL and the bench includes.
    ⛔ `elsif` added 10-27 (v2 primitive 1): an `elsif` mutant arm was never
    discovered, so M_CK_RISE_ELIGIBLE (killed by gate_um10204) sat outside
    this audit since CE1 -- found when BRANCH_BIT's taken-test chain was."""
    found = set()
    pats = [os.path.join(ROOT, "src", "*.v"), os.path.join(ROOT, "test", "*.v"),
            os.path.join(ROOT, "test", "*.vh")]
    for pat in pats:
        for p in glob.glob(pat):
            if os.path.basename(p).startswith("probe_"):
                continue
            with open(p, encoding="utf-8", errors="replace") as fh:
                found |= set(re.findall(r"`(?:ifn?def|elsif)\s+(M_[A-Z0-9_]+)", fh.read()))
    return found


def run_mutants_runs():
    """The defines `run_mutants.py` actually BUILDS (its RUN lists)."""
    import run_mutants as rm
    runs = set()
    for fam in ("MUTANTS", "TX_MUTANTS", "EDGE_MUTANTS", "HALF_MUTANTS",
                "PINRANGE_MUTANTS", "CLOCKED_MUTANTS"):
        for e in getattr(rm, fam, []):
            runs.add(e[0])
    return runs - {"M_COMB_OUT", "M_NOOP_DRIVES"}       # structural, not built


def run_somewhere():
    """Files run by CI's GATES or run_a2's GATES (repo-relative)."""
    return set(ggc.ci_gates()) | set(ggc.a2_gates())


def audit(found, killers, survivors, ran, rm_runs, read):
    probs = []
    for m in sorted(found):
        if m in killers and m in survivors:
            probs.append("%s is BOTH a kill and a declared survivor" % m)
        elif m not in killers and m not in survivors:
            probs.append("%s is UNREGISTERED: no killer, no declared survivor"
                         % m)
    for m in sorted((set(killers) | set(survivors)) - found):
        probs.append("%s is registered but no such `ifdef` exists -- stale" % m)
    for m, k in sorted(killers.items()):
        if m not in found:
            continue
        if k not in ran:
            probs.append("%s's killer %s is run by NOTHING (not CI, not run_a2)"
                         % (m, k))
        txt = read(k)
        if txt is None:
            probs.append("%s's killer %s does not exist" % (m, k))
        elif not re.search(r"\b%s\b" % re.escape(m), txt):
            probs.append("%s's killer %s never names it" % (m, k))
        elif k == RUN_MUTANTS and m not in rm_runs:
            probs.append("%s is named by run_mutants.py but in no RUN list -- "
                         "named is not built" % m)
    return probs


def _read(rel):
    p = os.path.join(ROOT, rel)
    if not os.path.isfile(p):
        return None
    with open(p, encoding="utf-8", errors="replace") as fh:
        return fh.read()


def identical_arm_is_red():
    """MU's second must-fire: a mutant whose arms are identical to clean."""
    import gate_mutant_arms as gma
    src = ("module mu_same(output wire y);\n"
           "`ifdef M_MU_SAME\n  assign y = 1'b1;\n`else\n  assign y = 1'b1;\n"
           "`endif\nendmodule\n")
    fd, path = tempfile.mkstemp(suffix=".v")
    with os.fdopen(fd, "w") as fh:
        fh.write(src)
    try:
        a, b = gma.preprocess(path), gma.preprocess(path, "M_MU_SAME")
        if a is None or b is None:
            return False, "preprocess failed"
        d = gma.diff_lines(a, b)
        _a, _d, _c, flags = gma.arm_flags("M_MU_SAME", d)
        return (any(f.startswith("EMPTY") for f in flags),
                "%d diff line(s), EMPTY rule %s"
                % (len(d), "fired" if any(f.startswith("EMPTY")
                                          for f in flags) else "silent"))
    finally:
        os.remove(path)


def main() -> int:
    print()
    print("=" * 78)
    print("  MU -- EVERY MUTANT KILLED BY A RUN KILLER, OR A DECLARED SURVIVOR")
    print("=" * 78)
    found = discover()
    ran = run_somewhere()
    rm_runs = run_mutants_runs()
    probs = audit(found, KILLERS, SURVIVORS, ran, rm_runs, _read)
    by = {}
    for m in sorted(found):
        by.setdefault(KILLERS.get(m, "DECLARED SURVIVOR" if m in SURVIVORS
                                  else "*** NONE"), []).append(m)
    print("  %d mutant define(s) in src/ and the bench includes" % len(found))
    for k in sorted(by):
        where = ("CI" if k in ggc.ci_gates() else "run_a2"
                 if k in ggc.a2_gates() else "-")
        print("    %-28s [%-6s] %2d  %s" % (k, where, len(by[k]),
                                         " ".join(by[k])))
    rc = 0
    for p in probs:
        print("  *** %s" % p)
        rc = 1
    if not probs:
        print("  every mutant is killed by a killer that runs, or declared")

    # ---- AC2: scratch mutants ------------------------------------------
    sfound = discover_scratch()
    sprobs = audit_scratch(sfound, SCRATCH, ran)
    print("  %d scratch mutant(s) declared by their killers" % len(sfound))
    for m in sorted(SCRATCH):
        k = SCRATCH[m]
        print("    %-24s %-24s [%s]" % (m, k, "CI" if k in ggc.ci_gates()
                                       else "run_a2" if k in ggc.a2_gates()
                                       else "-"))
    for p in sprobs:
        print("  *** %s" % p)
        rc = 1

    print()
    print("  --- must-fire ---")
    checks = []
    p1 = audit(found | {"M_MU_UNREGISTERED"}, KILLERS, SURVIVORS, ran,
               rm_runs, _read)
    checks.append(("an unregistered dummy mutant",
                   any("M_MU_UNREGISTERED is UNREGISTERED" in x for x in p1)))
    k2 = dict(KILLERS, M_MU_GHOST=RUN_MUTANTS)
    p2 = audit(found | {"M_MU_GHOST"}, k2, SURVIVORS, ran, rm_runs,
               lambda r: (_read(r) or "") + " M_MU_GHOST")
    checks.append(("named by run_mutants but in no RUN list",
                   any("M_MU_GHOST is named" in x for x in p2)))
    k3 = dict(KILLERS, M_ACK_DRIVES_SDA="test/run_spl_compare.py")
    p3 = audit(found, k3, SURVIVORS, ran, rm_runs, _read)
    checks.append(("a killer that nothing runs",
                   any("run by NOTHING" in x for x in p3)))
    p4 = audit(found, dict(KILLERS, M_MU_STALE=RUN_MUTANTS), SURVIVORS, ran,
               rm_runs, _read)
    checks.append(("a stale registry entry", any("stale" in x for x in p4)))
    same, why = identical_arm_is_red()
    checks.append(("a mutant identical to clean (empty diff, %s)" % why, same))
    checks.append(("an unlisted scratch mutant",
                   any("UNLISTED" in x for x in audit_scratch(
                       dict(sfound, S_MU_GHOST="test/x.py"), SCRATCH, ran))))
    checks.append(("a stale scratch entry",
                   any("stale" in x for x in audit_scratch(
                       sfound, dict(SCRATCH, S_MU_GONE="test/x.py"), ran))))
    checks.append(("a scratch killer nothing runs",
                   any("run by NOTHING" in x for x in audit_scratch(
                       dict(sfound, S_MU_IDLE="test/run_spl_compare.py"),
                       dict(SCRATCH, S_MU_IDLE="test/run_spl_compare.py"),
                       ran))))
    # ⛔ A SCRATCH LANDMARK IN DEAD CODE: `S_CK_COMMANDED_RISE`'s landmark once
    # matched exactly once inside `ifdef M_CKRX_PP_OBSERVED`, so its mutant was
    # the clean RTL. Every scratch builder goes through `scratch_sub`, which
    # must refuse that -- and must still accept the same line when it is live.
    sys.path.insert(0, os.path.join(ROOT, "test"))
    from toolchain import scratch_sub
    dead = ("`ifdef M_MU_X\n  assign h = a & b;\n`else\n  assign h = c;\n"
            "`endif\n")
    try:
        scratch_sub(dead, "  assign h = a & b;", "  assign h = a;", "plant")
        refused = False
    except SystemExit:
        refused = True
    checks.append(("a scratch landmark inside a mutant `ifdef", refused))
    try:
        live_ok = "a;" in scratch_sub(dead, "  assign h = c;",
                                      "  assign h = a;", "plant")
    except SystemExit:
        live_ok = False
    checks.append(("... and the live branch is accepted", live_ok))
    for label, hit in checks:
        print("    %-50s %s" % (label, "ok" if hit else "*** MISSED"))
        if not hit:
            rc = 1

    print()
    print("=" * 78)
    print("  GATE mutant-kills: %s" % ("PASSED" if rc == 0 else "FAILED"))
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
