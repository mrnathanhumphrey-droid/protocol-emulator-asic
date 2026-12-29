"""THE COVERAGE GATE -- no uncovered RTL point outside a written justification.

⛔⛔ WILSON'S RULING, VERBATIM IN EFFECT: "Every uncovered branch, FSM state,
opcode arm and peer branch gets either a test that reaches it, or a written
reason why it's unreachable, checked like the reset allowlist. It becomes a
gate: new uncovered RTL fails CI unless justified."

⇒ This is that gate. `test/coverage_sweep.sh` produces the measurement over
every bench in `test/benchset.py`; this file adjudicates it against the table
below, and goes RED on an uncovered point nobody has classified.

⚠⚠ WHAT THIS GATE CLAIMS, AND WHAT IT DOES NOT. It claims: no uncovered
line-or-branch point in the design or the peer models outside `CLASSIFIED`. It
does NOT claim the 30 points marked `OWED` are acceptable -- they are DEBT,
each named with the test that would reach it, and listing them is how the debt
stays visible instead of dissolving into a percentage. ⛔ The honest reading of
a green here is "nothing NEW went uncovered", which is exactly the gating
property the ruling asks for, and not "the design is covered".

⛔ "UNCOVERED" IS PER ARM, NOT PER LINE, and reading it as "never ran" would be
flatly wrong for several entries. A branch point is one ARM of a condition:
`fram_i2c.v:235` executes 28 times and `fram_i2c.v:251` 2,845,919 times, and
both appear below because their TRUE arm is never taken. The count is in each
reason where it matters.

⚠ TOGGLE COVERAGE IS RATCHETED, NOT ADJUDICATED PER POINT, and that is a
declared choice rather than an omission. There are ~390 uncovered toggle points
against 37 line/branch points, most of them single bits of wide buses whose top
bits are unreachable by the parameter set (a 4-bit pin index against 12 pins).
Demanding 390 written reasons would bury the 37 that name real behaviour -- the
`gate_reset_audit` lesson in reverse. So toggle is held at a per-file CEILING
that may only fall, and the ruling's named subjects (branches, FSM states,
opcode arms, peer branches) are all line/branch points, which ARE adjudicated.
"""

from __future__ import annotations

import collections
import os
import re
import sys

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

DAT = os.environ.get("PE_COVERAGE_DAT", os.path.join(ROOT, "probe_cov",
                                                     "merged.dat"))

# ⛔⛔ THE KEYS ARE LINE NUMBERS AND THEY DRIFT. Adding the `rx_bit` guard
# to `pe_engine.v` moved four anchors by +24 and this gate reported all four
# as NOT IN THE DATA while their new line numbers came back UNCLASSIFIED --
# loudly, from both directions at once, which is the behaviour to keep. A
# coverage point IS identified by file and line, so the fragility cannot be
# designed away; what matters is that a drifted anchor can never read as a
# pass. ⚠ On an RTL edit above a classified line, expect to re-anchor.
#: the subject of the gate: the design, and the peer models Wilson named
SUBJECT = ("src/", "test/fram_")

UNREACHABLE = "UNREACHABLE"
OWED = "OWED"
DEAD_CONFIG = "DEAD_CONFIG"
#: ⛔⛔ A POINT WHOSE COVERAGE STATUS DEPENDS ON THE VERILATOR RELEASE.
#: Established, not assumed: the same 19 arms on 5.020 and 5.032 produce
#: IDENTICAL point totals for every file and IDENTICAL uncovered toggle counts
#: for every file. The whole difference is two branch arms in `pe_engine.v`,
#: which 5.032 credits and 5.020 does not. ⇒ These are exempt from the stale
#: check -- being covered is EXPECTED on some versions -- and they are counted
#: as uncovered, which is the safe direction.
TOOL_DIVERGENT = "TOOL_DIVERGENT"
#: ⚠⚠ TESTED, BUT BY THE UNSWEPT BENCH. A point the cocotb suite EXECUTES and
#: the Verilator sweep never reaches. ⛔ IT IS NOT "OWED": owed means no test
#: reaches it, and this one is reached 48 times. Calling it owed described a
#: gap in ONE BENCH as a gap in the DESIGN.
#: ⛔⛔ AND IT IS NOT SILENTLY DROPPED EITHER, which is the point of giving it
#: a name: the cross-check still reports it, the entry still has to carry a
#: reason, and what it costs is stated -- cocotb is NOT swept across the three
#: rand-reset modes and is NOT ratcheted, so a point resting on it has WEAKER
#: evidence than a swept one. The ruled resolution is still to bring the
#: stimulus into a swept bench; this records the debt honestly until that
#: happens, instead of a red gate or a deleted finding.
COCOTB_ONLY = "COCOTB_ONLY"
#: ⛔⛔ AND EVERY `COCOTB_ONLY` ENTRY MUST NAME THE SWEPT STIMULUS THAT WILL
#: RETIRE IT -- a ruled condition, so the status cannot become a permanent
#: home for a point nobody intends to cover. The reason text has to contain
#: a `test/tb` bench name; `check_reasons` enforces it.
#: ⭐ ITS FIRST AND ONLY MEMBER HAS ALREADY LEFT: `src/project.v` 411 named
#: `test/tb_fifo.v`, that bench was built, and the point is COVERED in the
#: sweep. The class is empty by resolution rather than by never being used.
COCOTB_ONLY_NEEDS = "test/tb"

# ---------------------------------------------------------------------------
# THE CLASSIFICATION. (file, line, kind, arm) -> (status, reason)
# ⛔ An uncovered point that is not here FAILS the gate.
# ⛔ A point here that is now COVERED also fails -- see `check_stale`.
# ---------------------------------------------------------------------------
CLASSIFIED = {
    # ⭐⭐ RETIRED BY ruling (a) item 1, and TWO OF THEM WERE NEVER DEBT.
    #   1143, 1145  the open-drain `pin >= N_UIO` refusal. ⛔ I REPORTED THESE
    #               AS "never fired" AND THAT WAS WRONG: `cfgerr_image.hex` is
    #               `hdr(UO0, UO0, 0, ...)` and `test/test.py` has run it as
    #               `test_config_error_refuses_to_run` all along. They read as
    #               uncovered because the cocotb toplevel `tb.v` is the ONE
    #               bench `benchset.py` excludes. `tb_pinrange +MODE=0` now
    #               runs that image where the sweep can see it, and asserts
    #               both the flag AND that nothing was emitted.
    #   1158, 1352, 1446  the reserved index PIN_NONE on a HEADER, an OP_SHIFT
    #               and an OP_SHIFTIN. These WERE genuine: `build_noop` only
    #               ever put PIN_NONE on an `OP_LEVEL` action, which is why
    #               1339's arm was already covered and these three were not.
    #               `pinnone_image.hex` + `tb_pinrange +MODE=1` reach all three.
    # ⚠ AND THAT ARM FOUND A NEW DEFECT, recorded in the bench header and the
    # spec doc: `pin_in[a_pin]` is read UNGUARDED, so SHIFTIN on PIN_NONE
    # samples out of range and puts X on `ser_d`. Not a coverage point, so it
    # is not in this table -- it is an owed RULING.

    # ---- the tool-divergent point(s) -------------------------------------
    # ⛔ RETIRED BY RULING TF2: the EDF arbiter's serial-loop condition
    # `ready[k] && (!winner_v || edf_key_off[k] < best)` (old line 1021),
    # which 5.020 reported uncovered and 5.032 recorded taken 5,231,510 times.
    # For N_LANES = 5 the select is now a tree (proved equal to that loop,
    # formal/argmin_equiv.sby); the loop survives only in the generate branch
    # for other lane counts, which is not elaborated, so the point no longer
    # exists to classify.
    ("src/pe_engine.v", 4192, "v_branch", "if"): (
        TOOL_DIVERGENT,
        "`if (hdr_done && !prime_unp) primed_q <= 1'b1;` -- the prime scan's "
        "COMPLETION test, which sits AFTER the `for` over lanes, not inside "
        "it. 5.020 reports this arm uncovered; 5.032 records it taken 34 "
        "times on byte-identical stimulus, and the per-file point totals are "
        "the same on both, so the count is being attributed to an adjacent "
        "line of the same statement group. ⚠ I CANNOT RUN 5.020 HERE to say "
        "WHICH line absorbs it, so that part is inference and is labelled as "
        "such; what is measured is the two counts and the equal totals. "
        "⛔⛔ THIS ENTRY WAS MIS-ANCHORED ONCE, AND THE WAY IT HAPPENED IS THE "
        "LESSON. Its original line was 942; the `rx_bit` guard shifted the "
        "file by +24, so the new line is 966 -- but I re-anchored it to 965 by "
        "GREPPING FOR A STATEMENT I REMEMBERED as the anchor instead of "
        "applying the measured shift, and 965 is a different statement "
        "(`l_live[pi] && want_fetch`, inside the loop, covered on both). CI "
        "caught it: `*** UNCLASSIFIED src/pe_engine.v line 966`. Copy the "
        "number out of the artefact; do not reconstruct it from memory."),

    # ---- src/pe_engine.v --------------------------------------------------
    ("src/pe_engine.v", 4343, "v_branch", "else"): (
        UNREACHABLE,
        "H_IDLE (line 1134) with `hdr_done` ALREADY SET. Every assignment that puts the "
        "header FSM into H_IDLE clears `hdr_done` in the same non-blocking "
        "block -- the reset arm (`hst <= H_IDLE` at 1001 beside "
        "`hdr_done <= 1'b0` at 1005) and the `!run` arm (1070 beside 1071). "
        "So the state is never OCCUPIED with the flag set, and the `else` is "
        "the arm of a condition that is true on every entry. ⭐ Checked "
        "structurally by `check_h_idle_clears` below rather than asserted, "
        "because the claim is about two specific lines and would rot."),
    ("src/pe_engine.v", 4754, "v_branch", "else"): (
        UNREACHABLE,
        "ST_IDLE's `if (w_hv)` with no else: a dispatch winner whose HEAD is EMPTY. Since "
        "(b') (9c0df0c; agent 2 729111f) the dispatcher never picks a lane with an empty head: "
        "`ready_hd[g] = rdy_rel[g] & l_actv[hix[g]]` and, since the event flags (11-19), "
        "`ready[g] = ready_hd[g] & fl_ok[g]` -- and `hv[g]` is that same "
        "`l_actv[hix[g]]`. `winner` / `winner_oh` are COMBINATIONAL from this cycle's `ready` "
        "(both the argmin tree and the serial scan), and `w_hv = OR(winner_oh[k] & hv[k])`, "
        "so in ST_IDLE with `winner_v` the one-hot names a ready lane and `w_hv` is 1. "
        "Reachable ONLY under `M_GLOBAL_STALL` (`ready_hd = rdy_rel`, the old global stall -- "
        "its must-fire build), which the coverage sweep does not build. ⭐ Checked "
        "structurally by `check_whv_ready` below, because the claim rests on three lines "
        "that a refactor could separate."),
    ("src/pe_engine.v", 4636, "v_line", "case"): (
        UNREACHABLE,
        "The prefetch FSM's defensive `default`. `pst` is declared `[2:0]` and "
        "its four encodings P_SCAN/P_REQ/P_WAIT/P_CAP are 3'd0..3'd3, all "
        "handled by name; 3'd4..3'd7 are assigned NOWHERE in the file. "
        "⭐ Verified mechanically by `check_full_case` below, which reads the "
        "encodings out of the source -- a hand-counted enumeration is the sort "
        "of claim that survives the addition of a fifth state."),
    ("src/pe_engine.v", 5187, "v_line", "case"): (
        UNREACHABLE,
        "The opcode `case`'s `default`. ⭐ v2 (Wilson 10-26): the opcode is 5 "
        "bits and the EIGHT BUILT opcodes are named in arms (OP_LEVEL .. "
        "OP_REARM); every opcode outside BUILT_OPS is REFUSED AT LOAD -- "
        "src/project.v `bad_op` tests each action word's opcode as it "
        "streams in and an image holding one sets CONFIG_ERR and never starts "
        "the engine -- so no value that can reach dispatch reaches the "
        "default. Must-fires: gate_v2_equiv's opcode 8 in the first and in the "
        "last action word, both refused. ⭐ Checked by `check_full_case`'s "
        "third mechanism: the arms must be exactly the BUILT_OPS set and the "
        "loader check present, so a primitive built without its arm, or a "
        "limit raised without the loader, makes this waiver false."),
    # ⭐ RETIRED (ruling (a) item 1): the host underrun path at 1627 is now
    # covered by `tb_status +MODE=0`, which starves the TX lanes with `hf_en`
    # never enabled and asserts `lane_underrun` SETS on lanes 0 and 1 and on no
    # other lane, with the lane still LIVE -- the flag must report, never
    # stall. The entry is removed rather than kept, because a stale OWED claim
    # says something is untested when it is tested.
    ("src/pe_engine.v", 5892, "v_line", "case"): (
        UNREACHABLE,
        "The dispatch FSM's defensive `default`. `st` is declared `[1:0]` with "
        "three encodings ST_IDLE/ST_DRIVE/ST_WB = 2'd0..2'd2 at line 666; "
        "2'd3 is assigned nowhere, so it is reachable only by corruption of a "
        "reset-bearing flop. ⚠ The arm stays in the RTL on purpose -- it "
        "returns to ST_IDLE rather than latching -- and `gate_reset_audit` is "
        "what underwrites `st` being reset at all."),

    # ---- src/project.v ----------------------------------------------------
    # ⭐ PIT chunk 2, stage 0 (Wilson 10-29, both proofs accepted)
    ("src/project.v", 2009, "v_branch", "if"): (
        UNREACHABLE,
        "stage 0's clock_like guard: each level needs >= 4 intervals. P_CLVL "
        "is entered only from P_CNEXT, which requires cnt[ci] >= "
        "MIN_CLOCK_EDGES = 16 edges on the candidate c. One wire's edges "
        "ALTERNATE level (each edge toggles it), so 16 edges give 15 "
        "intervals split 8 / 7 between the two levels: nlv0, nlv1 >= 7 > 4. "
        "The guard mirrors the frozen model's own check and stays."),
    ("src/project.v", 2192, "v_line", "case"): (
        UNREACHABLE,
        "stage 0's sequencer `default`. `ph` is [4:0] with 19 named states "
        "P_IDLE .. P_DONE = 5'd0 .. 5'd18; every `ph <=` writes a named P_* "
        "or m_ret / w_ret, and those two are written only with named P_* "
        "states, so 5'd19 .. 5'd31 is reachable only by corruption of a "
        "reset-bearing flop. The arm stays as a defensive return to P_IDLE. "
        "NOT in the structural check, which reads pe_engine.v only and would "
        "read m_ret / w_ret as unnamed encodings."),
    # ⭐⭐ COVERED NOW, AND IT PASSED THROUGH `COCOTB_ONLY` TO GET HERE.
    # `src/project.v` 411 -- a host PUSH and an engine POP on the SAME queue
    # in one cycle -- was tabled OWED, then the cocotb cross-check reported
    # it EXECUTED 48 times (so nothing was missing, the SWEPT benches could
    # not reach it), then it was tabled COCOTB_ONLY while a directed bench
    # was built, and `test/tb_fifo.v` now reaches it IN THE SWEEP.
    # ⛔ THE INTERIM STATUS DID ITS JOB AND EMPTIED: it kept the point
    # visible and honest instead of being reported as debt that did not
    # exist, and it did not become a permanent home.
    # ⚠ tb_fifo WALKS the push phase rather than computing it, asserts that
    # both pointers flip, the count holds and order is preserved, and
    # FAILS if no phase ever hits the corner.
    # ⭐⭐ DEBT PAID BY THE **OTHER BENCH**, and the cross-check is what
    # found it: `src/project.v` 411 -- a host PUSH and an engine POP landing
    # on the SAME queue in one cycle -- was OWED here, and cocotb executes
    # it 48 TIMES. The gate reported "FALSE GAP" and refused to keep the
    # entry. ⛔ IT ONLY BECAME TRUE WITH THE SHARED BUS MODEL: once cocotb
    # drove the resolved bus instead of a constant, its runs reached a
    # push/pop alignment the Verilator sweep never produces. ⚠ So "OWED"
    # had been describing a gap in ONE bench as a gap in the DESIGN -- which
    # is exactly what the cocotb cross-check exists to catch, and the second
    # false gap it has caught.
    # ⭐ RETIRED (ruling (a) item 1): `tx_full_sticky` at 412 is now set by
    # `tb_status +MODE=1`, which pushes three bytes into QUEUE 2 -- drawn by no
    # lane of `tx_image`, so it fills and is never drained -- shows `tx_cnt[2]`
    # at the depth, and asserts both stored bytes survive the refused third.
    # ⚠ The first draft held the chip in LOAD mode to stop the engine popping
    # and pushed nothing at all: the host strobe IS `ui_in[6]` = `PIN_WR`, so
    # in LOAD mode those pushes went to the image loader.
    # ⭐⭐ RETIRED BY DELETION, and it is the only point in this table that
    # retired that way rather than by a test reaching it. The `DEAD_CONFIG`
    # entry here was `src/project.v` 557, the implicit `else` of
    # `if (RX_SERIAL != 0)`: a parameter overridden NOWHERE in the tree, so the
    # arm was shipped source no configuration executed. It named two honest
    # resolutions -- sweep it as a build arm the way `SPL_CFG = 1` is, or
    # delete the parameter and the arm -- and DELETE was ruled. The parameter,
    # the branch and the rows that froze it in the Part 1 contract and the S2
    # freeze all went together.
    # ⛔ SO `DEAD_CONFIG` NOW HAS NO MEMBERS, and the status is deliberately
    # KEPT in the vocabulary rather than removed with its last user: it is the
    # classification that says "this arm cannot be reached because no build
    # selects it", and the next unexercised parameter needs somewhere to land
    # that is not `UNREACHABLE`. ⚠ An empty class is not a dead one -- it is a
    # class whose only member was resolved, which is the outcome it exists for.

    # ---- the self-clocked arms: redundant-by-construction guards ---------
    # ⛔ ALL FIVE ARE UNREACHABLE **STRUCTURALLY**, not by argument, and each
    # names the enclosing condition that makes it so. They exist because the
    # index gate requires a program-indexed write's guard to be LOCAL (within
    # 60 lines and inside its own case arm), so the clocked arms repeat guards
    # their enclosing conditions already imply. Synthesis folds them; the
    # locality is for the reader and the gate.
    # ⭐ THE SDA HOLD EXPIRY'S RANGE GUARD (ruling H). The expiry writes
    # `pin_out[l_pin[i]]` / `pin_oe[l_pin[i]]` at block level, outside
    # `case (st)`, so none of the dispatch arm's own guards dominate it --
    # which is why it carries its own, and why `gate_program_index` classifies
    # both writes as members of the program-indexed family.
    ("src/pe_engine.v", 5993, "v_branch", "else"): (
        OWED,
        "The `l_pin[i] < N_PINS` guard on the hold expiry. Its `else` is "
        "REACHABLE, not unreachable: a lane may legally name the RESERVED data "
        "index (PIN_NONE = 15), and `pinnone_image.hex` exists precisely to do "
        "that. What no image yet does is name it on a lane that is ALSO "
        "open-drain, clocked, and running a delay greater than SDA_HOLD -- the "
        "three conditions that put a hold in flight at all. ⇒ THE TEST THAT "
        "WOULD REACH IT: a `build_pinnone` variant declaring mode 0, a real "
        "clkpin distinct from the data pin, and `d = 33`, run in a bench with "
        "a bus model (`tb_trace`, not `tb_csat`, because an open-drain clocked "
        "lane parks on an observed rise). ⚠ IT IS OWED RATHER THAN WAIVED "
        "BECAUSE THE GUARD IS NEW AND UNPRICED: every other member of this "
        "family was added after a measured out-of-range read, and a guard that "
        "has never been seen to fire has unknown strength."),
    # ⛔⛔ PAID ONLY BY A DEFECT, LIKE TX5's SEVEN. Until silicon fix #3b every
    # push-pull clocked SHIFTIN consumed a bit it never captured (`uo_out` has
    # no input path, so the observed rise never came), and THAT is what covered
    # this branch on every sweep. With the fix it went dark -- which is the fix
    # working, and also a branch nothing legitimate is known to reach.
    ("src/pe_engine.v", 5516, "v_branch", "if"): (
        OWED,
        "`ck_consume & ~l_ckgot`: a clocked SHIFTIN consumes a bit that was "
        "never captured, and reports it (`clk_stretch_err`). Covered before "
        "silicon fix #3b ONLY by that defect: every push-pull clocked consume "
        "was uncaptured. Why the clean build does not reach it: an open-drain "
        "lane PARKS on the rise after its HIGH phase, so its next dispatch "
        "waits for the capture (reached under `M_CK_NO_PARK`); a stretch "
        "watchdog HALTS the lane rather than letting it consume; a push-pull "
        "capture fires 2-3 cycles after the HIGH writeback (the `ppc` slot), "
        "while the lane's next dispatch is `d` later. ⚠ NOT CLAIMED "
        "UNREACHABLE: a push-pull clocked SHIFTIN with `d` of a few cycles "
        "has not been ruled out and is the candidate stimulus (`tb_cktx`, a "
        "pindiv variant at small d). `M_CKRX_PP_OBSERVED` reaches it."),
    # ⭐ THE UNCLOCKED SITE'S OPEN-DRAIN DIRECT DRIVE (ruling H). Its
    # clocked twin IS covered -- every clocked open-drain image runs at d = 9,
    # so the clamp sends them all down the direct path -- and the asymmetry is
    # the whole reason this one is debt rather than a waiver.
    ("src/pe_engine.v", 4997, "v_branch", "else"): (
        OWED,
        "The `if (l_mode[cur])` inside the UNCLOCKED SHIFT's direct-drive arm, "
        "open-drain side. Reaching it needs an unclocked open-drain SHIFT whose "
        "delay CANNOT fit the SDA hold, because a fitting delay routes to the "
        "hold path instead -- and `i2cframe_image.hex`, the only unclocked "
        "open-drain shifting program, runs at d = 62. ⇒ THE TEST THAT WOULD "
        "REACH IT: `build_i2cframe(d=12)`, which is an ILLEGAL I2C delay and "
        "that is precisely what makes it the right witness -- the clamp exists "
        "for programs like it, and the arm would show the clamp choosing the "
        "old zero-hold behaviour instead of pushing data past the rise. "
        "⚠ NOT waived as unreachable: it is reachable, by exactly the class "
        "of program the clamp was written for, and leaving the clamp's own "
        "fallback untested is how a safety path rots."),
    ("src/pe_engine.v", 4868, "v_branch", "else"): (
        UNREACHABLE,
        "The local `if (pin_real)` inside the SELF-CLOCKED SHIFT's LOW phase. "
        "Its `else` cannot be taken: the enclosing case label is "
        "`OP_SHIFT: if (pin_real)`, so `pin_real` is already true on every "
        "path that reaches here. Written locally anyway because "
        "`model/gate_program_index.py` bounds its guard search at 60 lines and "
        "at the enclosing arm -- and widening that window is refused, since the "
        "gate's own docstring records a `clk_real` 30 lines away falsely "
        "guarding a deliberately unguarded mutant arm."),
    ("src/pe_engine.v", 4901, "v_branch", "else"): (
        UNREACHABLE,
        "The `if (clk_real)` around the LOW phase's CLOCK write. Unreachable "
        "`else`: this block runs only under `ck_shift`, which is DEFINED as "
        "`clk_real & a_lvl & (a_op == OP_SHIFT)` -- so `clk_real` is a "
        "conjunct of the condition that got us here. ⚠ It is still written, "
        "because the guard must be visible at the indexed write rather than "
        "inferred through a wire's definition."),
    ("src/pe_engine.v", 4921, "v_branch", "else"): (
        UNREACHABLE,
        "The same `if (clk_real)` around the HIGH phase's clock write, "
        "unreachable for the identical reason -- `ck_shift` carries "
        "`clk_real`. Both phases guard separately because a guard shared "
        "across two write groups is how the 1.6x refusal first failed: it "
        "suppressed the data write and let the clock write run anyway."),
    ("src/pe_engine.v", 4991, "v_branch", "else"): (
        UNREACHABLE,
        "The local `if (pin_real)` inside the UNCLOCKED SHIFT body. Same "
        "structure as the clocked one at 1621 and unreachable for the same "
        "reason. ⭐ IT WAS ADDED BECAUSE THE INDEX GATE CAUGHT THE EXISTING "
        "CODE: inserting the clocked arm pushed the case label's own guard "
        "more than 60 lines away from five writes that were fine the day "
        "before, which is exactly the drift that window exists to detect."),
    ("src/pe_engine.v", 5131, "v_branch", "if"): (
        UNREACHABLE,
        "`if (ck_shiftin & ack_drv[1]) pin_out[a_pin] <= ack_drv[0];` -- the "
        "TRUE arm cannot be taken in a clean build, because `ack_drv` is "
        "`2'b00` and only `M_ACK_DRIVES_SDA` makes it `2'b11`. ⭐ THE LINE IS "
        "IN THE COMMON PATH ON PURPOSE: keeping it outside the `ifdef` is what "
        "makes that mutant ONE LINE against one, which `gate_mutant_arms` "
        "requires -- an arm that wrapped this write too would wrap more than "
        "its delta. ⚠ So this point is uncovered BY DESIGN and its coverage "
        "would mean the mutant had leaked into the shipped build."),

    # ---- test/fram_i2c.v (the peer model Wilson named) --------------------
    # ⭐⭐ NINE OWED POINTS WERE PAID BY THE SELF-CLOCKED CORPUS, and the gate
    # REFUSED to let their entries linger: "DEBT PAID, ENTRY STALE". They were
    # the I2C peer's clock-stretch counter arms (fram_i2c 235, 251) and most of
    # the SPI peer's COMMAND DECODER (fram_spi 134-160) -- which was the single
    # largest OWED item on the list. The old corpus idiom clocked two payload
    # bits per clock and never completed a byte, so the peers' decoders were
    # never driven past their first state; whole-byte clocked shifts drive them
    # properly. ⚠ THE DEBT WAS NOT PAID BY WRITING A TEST FOR IT. It was paid
    # by fixing a program that had been under-exercising the peer all along,
    # which is worth more than the nine points: it means the earlier "the peer
    # model is exercised" claims were measuring less than they sounded like.
    # ⭐⭐ THE READ TRANSACTION IS PAID (ruling ACK / TX9): the R/W = 1 arm,
    # the shout load, and the read-data presentation (old 207, 208, 239) are
    # covered by `tb_ckack`'s swept arm, which addresses the peer with A1 and
    # reads -- the first program ever to. The gate retired the entries
    # ("DEBT PAID, ENTRY STALE"), as it should.
    # ⭐ RETIRED by ruling (a)2: `P_ALO` is reached by `i2caddr_image.hex`
    # (`dev | addrhi | addrlo`, 3 bytes) under `tb_i2c +TXB=3`, and the claim
    # is stronger than the count -- the bench asserts the peer's assembled
    # address reads 0x0123, from `addrhi 0x01` at P_AHI and `addrlo 0x23` at
    # P_ALO, a value only BOTH phases can produce.
    # ⛔ `P_WDATA` (228, below) STAYS OWED AND IS NOT REACHABLE WITH THIS
    # IDIOM: the framing costs `51 + 60n` bytes, so a fourth byte is 291
    # against a 256-byte store. That is a ruling, not a missing test.
    # (266 -> 281 on 10-21: the PEER_DLY_NS block above it added 15 lines,
    # MEASURED -- the anchor text below moved with it)
    ("test/fram_i2c.v", 281, "v_line", "case"): (
        OWED,
        "⛔ P_WDATA -- SO NO BYTE HAS EVER BEEN WRITTEN INTO THE PEER'S "
        "MEMORY. `mem[addr] <= shin` lives here and its count is 0. The "
        "sigrok-certified transaction reads `Address write 50 | ACK | Data "
        "write 5B | ACK`, and that second byte is consumed by the model as "
        "`addr[AW-1:8]` at P_AHI, not as data. ⚠ THE CERTIFICATION STANDS for "
        "what it claimed -- framing and byte values on the wire, adjudicated "
        "by a foreign decoder -- but the FRAM write itself has never "
        "completed, and the two are easy to conflate. ⇒ One more address byte "
        "and one more data byte in the program reaches this and 223."),
    # ---- test/fram_spi.v --------------------------------------------------
    # ⛔⛔ ONE FINDING, EIGHTEEN POINTS: the SPI peer's ENTIRE command decoder
    # has never executed. `byte_done` never becomes 1 at an `negedge sck` with
    # the part selected, so the `case (phase)` at 124 and everything under it
    # is dark -- WREN, WRDI, RDSR, RDID, READ, WRITE, and the P_AHI/P_ALO/
    # P_DATA phases alike. Bits ARE shifted in (the assembly block at 104 is
    # covered), so the peer is wired up and clocked; it simply never completes
    # a byte. ⚠ THIS IS THE SAME SHAPE AS THE I2C PEER DEFECT sigrok found --
    # a corpus program that drives the bus without assembling a byte the peer
    # accepts -- and it is the largest single item the sweep produced.
    # ⇒ The test: an SPI-master program that clocks eight coherent bits per
    # byte with CS asserted, then a certified decode of it, exactly as the
    # I2C frame was certified. Per-point entries follow so that a partial fix
    # cannot close the family.
    # ⭐⭐ AND THE FAMILY WAS PARTIALLY PAID EXACTLY THAT WAY: the
    # self-clocked corpus now drives WHOLE BYTES through this peer, and SEVEN
    # of the eighteen points went covered -- the READ/WRITE opcode arm, the
    # P_AHI, P_ALO and P_DATA phases, the WRITE arm, and two not-taken forks.
    # The gate refused to let their entries linger ("DEBT PAID, ENTRY
    # STALE"), so they are gone and ELEVEN remain owed. ⛔ THE DEBT WAS NOT
    # PAID BY WRITING A TEST FOR IT: it was paid by fixing a corpus program
    # that had been clocking two payload bits per clock and never completing
    # a byte. That is worth more than the seven points, because it means the
    # earlier "the peer model is exercised" claims were measuring less than
    # they sounded like -- the same shape as the I2C peer defect sigrok found.
    # ⚠ STILL OWED: the taken READ fork and the honoured write-enable latch,
    # which need a program that actually READS and one that WRITES with WREN
    # set -- i.e. the FRAM write and random read that come next.
}

# ⭐⭐ RULING SP1 -- THE DECODER IS PAID BY A REAL TRANSACTION. `corpus_spim` is
# now the MB85RS64V's WREN / WRITE / READ, fed its own opcodes in order, and
# the peer was brought to the datasheet's mode 3 (it was mode-0-only: deselect
# needed an SCK edge, and a transaction's last byte never acted). MEASURED,
# Verilator 5.053: fram_spi went from 11/17 lines and 7/12 branches UNCOVERED
# to 4/18 and 2/18. The eighteen-point "never executed" family and the seven
# points ruling TX5 retracted (paid only by silicon fix #2's misaligned bytes)
# are now paid by the bytes the program MEANT, and their entries are retired.
# What remains is what this program does not send:
_SPI_LEFT = (
    "Not in the swept SPI FRAM transaction (`corpus_spim`: WREN, WRITE, "
    "READ). Owed to a program that sends it -- the pe_asm front-end's SPI "
    "FRAM sequences (RDSR to poll status, WRDI to drop WEL, RDID to "
    "identify). This point is ")
for _k, _what in (
        ((177, "v_line", "case"), "the WRDI opcode arm"),
        ((178, "v_line", "case"), "the RDSR (read status) opcode arm"),
        ((183, "v_line", "case"), "the RDID (read id) opcode arm"),
        ((210, "v_branch", "else"), "a WRITE with WEL clear -- the refused "
                                    "write (the program always WRENs first)"),
        ((212, "v_branch", "else"), "the data phase of an opcode that is "
                                    "neither WRITE nor READ (RDSR/RDID)")):
    CLASSIFIED[("test/fram_spi.v", _k[0], _k[1], _k[2])] = (
        OWED, _SPI_LEFT + _what + ".")
CLASSIFIED[("test/fram_spi.v", 217, "v_line", "case")] = (
    UNREACHABLE,
    "the phase case's `default`: `phase` is 2 bits and P_OP, P_AHI, P_ALO, "
    "P_DATA enumerate all four values, so no phase reaches it. Defensive.")


# RETIRED 11-14: the three LATCH-store tripwires (read-after-write wide / narrow, shared read)
# are no longer elaborated by the sweep -- the swept benches build the shipped MEM_TYPE "sram" --
# so they are not in the data; their must-fires (ARM_RAW_WIDE, ARM_RAW, ARM_SHARED) stay in gate
# store-latch, which builds the latch arm alone. The SRAM arm's own tripwires are below.

# ---- coverage step 2 (Wilson 11-14, item 4): the 97 points left after the v2 benches joined
# the sweep (ac3443d) and the anchors were re-measured (model/reanchor.py, +442 on pe_engine.v).
# Measured on the LOCAL sweep (Verilator 5.053, rand-reset +0); CI's three-mode union is the
# list of record, and any entry it covers turns PAID and leaves.
CLASSIFIED[('src/pe_store.v', 477, 'v_branch', 'cond_then')] = (
    OWED, "the SRAM store's write-buffer FORWARDING (fw_q): a narrow read of a row whose write still sits in the one-entry buffer, answered from the buffer. No swept arm reads a row in the cycles its own write is buffered (the loader writes, the engine reads much later; the PIT reads records it wrote earlier). Owed to a store arm that writes a row and reads it back at once -- the SRAM analogue of tb_store_latch's read-after-write arms.")
CLASSIFIED[('src/pe_store.v', 499, 'v_branch', 'if')] = (
    UNREACHABLE, "the SRAM store's one-port contract check (simulation only): a wide read with a write, a narrow read or a buffered non-buffer-row write in the same cycle. The modes are exclusive, so a passing run never reaches it; it $finishes the run. A tripwire, not a path.")
CLASSIFIED[('src/pe_store.v', 515, 'v_branch', 'if')] = (
    UNREACHABLE, 'the SRAM write-buffer overflow check (simulation only): a write while the one-entry buffer is full and the port is reading. A passing run never reaches it ($finish); its must-fire is M_SRAM_WBUF_OVF, killed by test/run_pit_s3.py (s3_crc32_full).')
CLASSIFIED[('src/pe_store.v', 529, 'v_branch', 'if')] = (
    OWED, "the bench-visible `peek` of a byte whose row's write is still in the write buffer (merged from pd / pbm). Benches peek after the run, when the buffer has drained; owed to a peek taken mid-run during a write burst (e.g. a tb_pit snapshot while the PIT is still writing).")
# PAID 11-18 (Wilson 11-18 ruling, removed): project.v 1728 / 1729 (dirty-rise / dirty-fall data
# edge), 2062 (CS active high), 2064 (CS level unclear). Pinned 5.053, three-mode sweeps: count 0
# at fdb3074, 144 / 151 / 2 / 2 with the st_done batch's run_pit_clk cases.
# PAID 12-08 (removed): project.v 2928 / 2935 / 2936 / 2939 / 2979 (an OVF interval in PRE, at the
# stage-1 divide, at refine 2, as a stage-2 idle run, and S_ASYNC's saturated run length) by
# run_pit_s12's s12_long_gap (UART, one 70000-clock gap); 3053 (S_HARM's p_end) by the same sweep.
# Pinned 5.053, three-mode sweep 12-08: counts 1 / 499 / 1 / 5 / 4 / 1 at reset +0.
CLASSIFIED[('src/project.v', 3227, 'v_branch', 'else')] = (
    OWED, "OWED: a stage 1-2 corner that none of run_pit_s12's 17 cases (swept since ac3443d, +S0WAIT=2) drives at reset +0. Owed to a run_pit_s12 case whose capture makes this true: refine 2 with NO hit at refine 1's P_hat (acc_bk[74:52] == 0): no divide is started.")
CLASSIFIED[('src/project.v', 3235, 'v_branch', 'else')] = (
    OWED, "OWED: a stage 1-2 corner that none of run_pit_s12's 17 cases (swept since ac3443d, +S0WAIT=2) drives at reset +0. Owed to a run_pit_s12 case whose capture makes this true: refine 2's result not taken because it had no hit (acc_bk[74:52] == 0) -- the same capture as 2933.")
CLASSIFIED[('src/project.v', 3267, 'v_branch', 'else')] = (
    OWED, "OWED: a stage 1-2 corner that none of run_pit_s12's 17 cases (swept since ac3443d, +S0WAIT=2) drives at reset +0. Owed to a run_pit_s12 case whose capture makes this true: S_SPAN with the walk ending on a span close (no open span to count, acc_s2[21:9] == 0).")
CLASSIFIED[('src/project.v', 3269, 'v_branch', 'if')] = (
    OWED, "OWED: a stage 1-2 corner that none of run_pit_s12's 17 cases (swept since ac3443d, +S0WAIT=2) drives at reset +0. Owed to a run_pit_s12 case whose capture makes this true: S_SPAN's final OPEN span being the longest span of the walk (acc_s2[21:9] > acc_s2[34:22]).")
CLASSIFIED[('src/project.v', 3422, 'v_branch', 'if')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: a frame bound below S3_MIN_FB: the refusal s3_why 1, straight to the GCD init.")
CLASSIFIED[('src/project.v', 3822, 'v_branch', 'if')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: the fl = fb * p16 shift-add overflowing (acc_s3[29] or hi5[4]): the sticky high flag S3_HLE.")
CLASSIFIED[('src/project.v', 3432, 'v_branch', 'if')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: fl saturated (all ones) after an overflow -- the same capture as 3070.")
CLASSIFIED[('src/project.v', 3451, 'v_branch', 'if')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: T_LOC outside a message advancing on a valid interval (x_v) before the scan is exhausted.")
CLASSIFIED[('src/project.v', 3465, 'v_branch', 'else')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: T_SPL closing a message with the message count already saturated at 255.")
CLASSIFIED[('src/project.v', 3488, 'v_branch', 'if')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: T_XE's position saturating (al[25]) -- a sum past 2^25.")
CLASSIFIED[('src/project.v', 2815, 'v_line', 'case')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: the multiply's saturating fill U_ONFL (fl := all ones), entered only from T_MULE on S3_HLE | bx_nz -- the overflow capture of 3210 (12-03, the stage-3 store's byte engine).")
CLASSIFIED[('src/project.v', 2841, 'v_line', 'case')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: the saturating fill U_ONX (x := all ones), entered only from T_XE2 on bx_bl -- the position overflow of 3266 (12-03, the stage-3 store's byte engine).")
CLASSIFIED[('src/project.v', 2899, 'v_line', 'case')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: FN_ONES, the byte function of U_ONFL / U_ONX and of nothing else -- reached with 2688 or 2714 (12-03, the stage-3 store's byte engine).")
CLASSIFIED[('src/project.v', 3417, 'v_branch', 'if')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: a frame bound with fb bit 8 set (byte 1's bit 7): no swept capture sets it (the else arm, count 3 at 5.053, 12-03). A long frame -- a slow clock against the interval counter -- reaches it.")
CLASSIFIED[('src/project.v', 3836, 'v_branch', 'cond_then')] = (
    UNREACHABLE, "a COUNT-DOWN step in the swap's second write (B_W2 with u_dn). B_W2 is entered only for an op with u_w2, and the only two are U_SWAB and U_SWUV (src/project.v micro-op table, 12-03), neither of which sets u_dn (default 0): a swap always walks its bytes upward. The ternary is shared text with B_W's step (3609), where u_dn is live; this copy's count-down arm cannot fire.")
CLASSIFIED[('src/project.v', 3846, 'v_branch', 'if')] = (
    UNREACHABLE, 'the `if (bx_hr)` inside `BX_RET` at the bit-loop return (LP_BIT / LP_BITJ finishing). bx_hr is set only by BX_CALLH; the bit-loop routines are U_LF8, U_LFJ and U_LFX (the only ops with u_lp = LP_BIT / LP_BITJ) and every call to them is a plain BX_CALL (P_D4, P_P2, P_P5, P_Y4, P_X4, 12-03). The engine has one return register, so no held call is outstanding when one of them returns; the visible condition is covered (LP_BIT true 16,926 times at 5.053).')
CLASSIFIED[('src/project.v', 3495, 'v_branch', 'else')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: T_END with no message open: the decode ends between messages.")
CLASSIFIED[('src/project.v', 3497, 'v_branch', 'else')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: T_END closing a message with the count saturated at 255.")
CLASSIFIED[('src/project.v', 3662, 'v_branch', 'cond_then')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: the GCD record says no polynomial and stage 3 found frames, with the GCD skipped and not tried -> s3_why 2 (else 3).")
CLASSIFIED[('src/project.v', 3682, 'v_branch', 'if')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: P_E3: the length count no greater than the data-bit count -- `no data bits: not a length`.")
CLASSIFIED[('src/project.v', 3746, 'v_branch', 'if')] = (
    OWED, "OWED to the sweep: stage 3's ASYNC decode / GCD record path past what tb_pit's swept arms reach; test/run_pit_s3.py (gate pit-s3) runs stage 3 but is not in the sweep. Retired by a run_pit_s3.coverage_arms(), or -- if no pit-s3 case reaches it -- a case that drives: P_V2D: the verification remainder non-zero (a != 0, the byte engine's NZ scan) -> the refusal s3_why 5.")
CLASSIFIED[('src/project.v', 3865, 'v_line', 'case')] = (
    UNREACHABLE, "pe_pit_s12's sequencer `default`. `st` is [4:0] with 18 named states S_IDLE .. S_S3 = 5'd0 .. 5'd17, every one with its own case arm, and every `st <=` in the module writes a named S_* state, so 5'd18 .. 5'd31 is reachable only by corruption of a reset-bearing flop. A defensive return to S_IDLE.")
CLASSIFIED[('src/project.v', 3902, 'v_branch', 'if')] = (
    UNREACHABLE, 'check s12-7 (12-02, the byte engine) as a simulation assertion: every pass is five bytes, counted apart from the engine. A failure $finishes the run, so a passing run never reaches it; a tripwire, not a path (its must-fire M_BX_K4 in run_pit_gcd).')
CLASSIFIED[('src/project.v', 3911, 'v_branch', 'if')] = (
    UNREACHABLE, 'check s12-6 (12-02, the byte engine) as a simulation assertion: its writes are spare-half writes to offsets 32..63 and no other stage-3 write uses the spare half. A failure $finishes the run, so a passing run never reaches it; a tripwire, not a path (its must-fire M_BX_LOW in run_pit_gcd).')
CLASSIFIED[('src/pe_store.v', 507, 'v_branch', 'if')] = (
    UNREACHABLE, 'the store spare half check (12-02) as a simulation assertion: a spare-half access is at offsets 32..63 and never with a wide read. A failure $finishes the run, so a passing run never reaches it; a tripwire, not a path.')
CLASSIFIED[('src/project.v', 3886, 'v_branch', 'if')] = (
    UNREACHABLE, 'b2-i check s12-5 as a simulation assertion: no divide is running on the edge into stage 3, so the entry copy of the divider registers into s3_q / s3_r / s3_d misses no step. A failure $finishes the run, so a passing run never reaches it; a tripwire, not a path.')
CLASSIFIED[('src/project.v', 4434, 'v_branch', 'else')] = (
    UNREACHABLE, 'the saturation arm of `ck_nmsg` (messages kept, sat 255). ck_nmsg is cleared at each clocked-capture start (line 4008), and a message is counted only when kept (`s_keep`: s_mlen != 0), so each takes >= 2 bytes ([len][>= 1 byte]) of the capture region CAP_BASE 128 .. S_END 384 (s_full stops the capture at 384): at most 128 messages per capture, never 255. THE BOUND DEPENDS ON THREE CONSTANTS in pe_pit\'s clocked capture: (1) the MINIMUM MESSAGE SIZE, 2 bytes = the one length byte at s_la (`s_end = s_la + 1 + s_mlen`) plus the >= 1 data byte `s_keep` demands (`s_mlen != 8\'d0`); (2) `CAP_BASE = 128` (localparam integer, next to CAP_BITS); (3) `S_END = 10\'d384` (localparam, enforced by `s_full`). Max messages = (S_END - CAP_BASE) / min size = 256 / 2 = 128. The arm needs a 256th kept message, i.e. (S_END - CAP_BASE) / min size reaching the 256 the 8-bit count saturates below: the region growing to ~512 bytes, or s_keep admitting a 0-data-byte message (min size 1, 256 / 1 -- then this entry is wrong and must be re-measured). Re-check this entry whenever s_keep, CAP_BASE or S_END changes.')

# 11-20: the second sweep batch's written reasons (assertion fire arms, a
# structurally empty else; the never-called `len_of` was deleted 11-20, Wilson)
CLASSIFIED[('src/pe_engine.v', 1893, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 1863 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the FLAG1 assertion's fire arm (Wilson 11-19: at most ONE flag's posted count moves per cycle). The engine has one writeback per cycle and OP_FLAG_SET is the only writer of `fl_post`, adding 1 to the one flag its word names, so `fl_n` (the summed posted-count deltas this cycle) is 0 or 1 and `fl_n > 1` is false in every shipped build. It fires only under `M_FLAG_POST2` (a POST that also counts its neighbour), its planted case, run by run_flags and monitor_mustfire, which the coverage sweep does not build. A tripwire, not a path; re-check if a second POST writer or a second writeback port is ever added.")
CLASSIFIED[('src/pe_engine.v', 2227, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 2197 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the K8 assertion's fire arm (Wilson 11-19: a lane is never flushed again within 2 cycles of its last flush; Lean takes K8 as a premise). In the shipped build every flush path ORs into `flush_ev` and none re-fires inside the two quiet cycles, so `flush_ev[k] && (k8_f1[k] || k8_f2[k])` is false. It fires only under `M_FT_REFLUSH` (the FT edge's flush applied twice), K8's must-fire, run by run_arm2 A4-K8 and monitor_mustfire, which the coverage sweep does not build. A tripwire, not a path; a new flush path must OR into `flush_ev` or K8 is blind.")
CLASSIFIED[('src/pe_engine.v', 5164, 'v_branch', 'else')] = (
    UNREACHABLE, "DRIVE_SAMPLE's dispatch: `if (ds_refuse) ... else if (pin_real) ...` with no final else. `ds_refuse` (line 2831) is `~pin_real | ~pinb_real | (a_pin == a_pinb) | (clk_real & ...)`, so the `else if` is reached only with ds_refuse = 0, which forces pin_real = 1: the condition is true on every entry and its else arm is structurally empty. Under `M_NOOP_DRIVES` pin_real is the constant 1, so no build reaches it either. Re-check if `~pin_real` ever leaves `ds_refuse`.")

# ---- the slot buffer's points (Wilson 11-24: every assertion gets a must-fire; a point a
# lemma proves is UNREACHABLE citing it; the rest OWED). Lines measured 11-24 against ab4d2fc's
# uncovered list (probe_cov_1124b) and mapped to this tree; each fire arm's mutant was RUN and seen
# to print THIS line's message (assertmap.out -- scratch evidence, not in the repo; the
# gated kill is the runner named).
CLASSIFIED[('src/pe_engine.v', 3872, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3706 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the SLOTRAISE assertion's fire arm (issue at capture: an ARM captured last cycle has its slot request raised). After the first reset a passing run never reaches it. It fires under `M_SLOT_RAISE_LATE`, measured 11-24 on slotbuf_fcfs, killed by test/run_slotbuf.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3882, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3716 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the SLOTNPF assertion's fire arm (no slot issue past a no-prefetch word, a full buffer or an empty head). After the first reset a passing run never reaches it. It fires under `M_SLOT_PAST_NPF`, measured 11-24 on slotbuf_npf, killed by test/run_slotbuf.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3885, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3719 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the SLOTPRIME assertion's fire arm (no slot issue before `primed` (K12)). After the first reset a passing run never reaches it. It fires under `M_SLOT_BEFORE_PRIME`, measured 11-24 on slotbuf_fcfs, killed by test/run_slotbuf.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3888, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3722 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the SLOTUSB assertion's fire arm (the slot issue never ahead of USB receive's branch-1 refill (its first clause)). After the first reset a passing run never reaches it. It fires under `M_SLOT_OVER_USB`, measured 11-24 on slotbuf_usb, killed by test/run_slotbuf.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3892, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3726 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the SLOTFCFS assertion's fire arm (slot requests served first-come-first-served). After the first reset a passing run never reaches it. It fires under `M_SLOT_LIFO`, measured 11-24 on slotbuf_usb, killed by test/run_slotbuf.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3895, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3729 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the SLOTUSB assertion's fire arm (a slot request issuable at the scan is issued (its second clause, `else if`)). After the first reset a passing run never reaches it. It fires under `M_SLOT_YIELD_UNGATED and M_SLOT_BELOW_BR1`, measured 11-24 on slotbuf_fcfs, killed by test/run_slotbuf.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3899, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3733 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the SLOTMASK assertion's fire arm (no round-robin refill for a lane whose buffer holds a word). After the first reset a passing run never reaches it. It fires under `M_SLOT_NOMASK`, measured 11-24 on slotbuf_mask, killed by test/run_slotbuf.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3930, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3764 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the SLOTORD assertion's fire arm (the head holds the word of the lane's PC (shadow addresses)). After the first reset a passing run never reaches it. It fires under `M_FT_NO_PKILL (and nine others)`, measured 11-24 on ftflush quick, flip 123, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3935, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3769 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the FTKEEP assertion's fire arm (K1: the edge word, held or arriving, is the head after the FT flush). After the first reset a passing run never reaches it. It fires under `M_FT_DROP_EDGE`, measured 11-24 on ftflush fall, flip 120, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3938, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3772 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the FTDROP assertion's fire arm (K2: nothing but the edge word survives the FT flush). After the first reset a passing run never reaches it. It fires under `M_FT_KEEP_TMO`, measured 11-24 on ftflush fall, flip 121, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3943, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3778 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the FTREL assertion's fire arm (K4: the lane is released the cycle after its FT edge). After the first reset a passing run never reaches it. It fires under `M_FT_REL_LATE`, measured 11-24 on ftflush fall, flip 120, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3963, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3799 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the FTTMO assertion's fire arm (K6: no PC+2 held the cycle after a FALLTHROUGH timeout). After the first reset a passing run never reaches it. It fires under `M_FT_TMO_KEEP`, measured 11-24 on ftflush loop, no edge, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3969, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3803 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the TMOPICK assertion's fire arm (the FT timeout pick is one ST_IDLE cycle with no dispatch). After the first reset a passing run never reaches it. It fires under `M_TMOPICK_DISPATCH`, measured 11-24 on ftflush fall, no edge, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3981, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3811 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the K9 assertion's fire arm (ScanOk: no fetch for a lane in the cycle its FT edge flushes it). After the first reset a passing run never reaches it. It fires under `M_FT_SCAN_RACE`, measured 11-24 on ftflush quick_b7, flip 268, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3984, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset, as for every monitor here, and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3831 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The K9TMO assertion's fire arm (12-06, K9 widened to the FT TIMEOUT flush: no fetch for a lane in the cycle its FT timeout flushes it). Clean, never fired: 0 over 1,056 images, 54,891 FT timeouts (12-06). Those were images, not every program: V2E7 (12-28) fired it on a scratch image, and the timeout now has its own scan guard. It fires under `M_FT_TMO_SCAN`, that guard removed (12-29, ftflush tmoscan; `M_FT_USB_NORAISE` on fall_t3 until then), killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3992, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3818 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the K10 assertion's fire arm (an edge acts only from the arming writeback + 1). After the first reset a passing run never reaches it. It fires under `M_K10_EARLY`, measured 11-24 on ftflush fall, flip 119, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3997, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3823 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the K11 assertion's fire arm (never an armed lane chosen before its deadline). After the first reset a passing run never reaches it. It fires under `M_K11_EARLY`, measured 11-24 on ftflush fall, no edge, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4001, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3827 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the BPRIME assertion's fire arm (sched_bprime: the dispatcher's winner has a valid head). After the first reset a passing run never reaches it. It fires under `M_GLOBAL_STALL`, measured 11-24 on slotbuf_fcfs, killed ON THIS LINE by test/run_slotbuf.py (slotbuf_fcfs, BPRIME 2240) and by test/run_mutants.py (corpus_all5, progress.vh), and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4006, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3832 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the NAMES assertion's fire arm (sched_names_ready: a decision cycle with a ready lane names one). After the first reset a passing run never reaches it. It fires under `M_SCHED_SKIP`, measured 11-24 on ftflush fall, no edge, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4012, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3838 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the PARKFLAGS assertion's fire arm (park item 1: a lane armed by its park carries no FT / QUAL flag). After the first reset a passing run never reaches it. It fires under `M_PARK_KEEPS_FT and M_PARK_KEEPS_QUAL`, measured 11-24 on ftflush parkft / parkqual, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4016, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3842 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the PARKEND assertion's fire arm (park item 2: the lane is unparked the cycle after its park's rise). After the first reset a passing run never reaches it. It fires under `M_PARK_STUCK`, measured 11-24 on ftflush parkft and the park witness, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4020, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3846 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the STRETCHFALSE assertion's fire arm (the stretch watchdog never halts a lane whose rise came). After the first reset a passing run never reaches it. It fires under `M_PARK_STUCK`, measured 11-24 on the park witness (CK_PRE 4), killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4025, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3851 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the PARKARM assertion's fire arm (a plain ARM never writes back on a lane still marked parked). After the first reset a passing run never reaches it. It fires under `M_PARKARM_MARK`, measured 11-24 on ftflush parkpp, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4030, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3856 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the TAGSTALE assertion's fire arm (the edge tag only on a valid slot (its slot clause)). After the first reset a passing run never reaches it. It fires under `M_TMO_TAG_KEEP`, measured 11-24 on ftflush loop, no edge (41 hits); M_TAG_STALE never reaches this clause (780 edge runs, 0), killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4034, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3860 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the TAGSTALE assertion's fire arm (the edge tag only on a full buffer (its buffer clause)). After the first reset a passing run never reaches it. It fires under `M_TAG_STALE`, measured 11-24 on ftflush spare / quick / dw1, no edge, killed by test/run_ftflush.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4704, 'v_branch', 'if')] = (
    UNREACHABLE, "`tg_s[hix[winner]]` at an FT timeout: the edge word in the HEAD while the lane is FT-armed. model/gate_engine_proof.py (formal/engine_props.sv, 12-29) proves the parts by induction on this RTL, for every program inside its scope S1..S3: DLIVE (the lane that times out is live), CARMD (a live lane on an FT ARM has its chain open, waiting), CWP (a waiting live lane has NO edge word in its head) and TAGV (a tag stands only on a valid slot). Together: at the drop the head's tag is 0. The exact condition of this line is the gated property TMOHEAD there, proved for all five lanes; its planted fault F_EDGE_TO_HEAD (the edge word filed in the head) refutes it. It was OWED to agent 2's lemma (a), Wilson 11-24.")
CLASSIFIED[('src/pe_engine.v', 6133, 'v_line', 'elsif')] = (
    OWED, "the FT edge's keep from the HEAD (`ft_kv[i][0]`): the edge word in the head at the edge. Same claim as the timeout's head clause -- agent 2's lemma (a) (Wilson 11-24). 0 hits over the 11-24 probes and the 8,448 offset-1 runs. PROVED ONLY FOR A LIVE LANE: in model/gate_engine_proof.py CARMD (a live lane on an FT ARM has its chain open, waiting) and CWP (a waiting live lane has NO edge word in its head) rule it out there. `ft_edge_flush` does not itself ask for `l_live`, and no gated property covers an FT edge on a lane that is not live. OWED until one does.")
# (12-29: `keepnone`, the FT edge with the edge word nowhere -- the refetch branch, l.6138's else -- was OWED
# here, "never absent" by an 11-22 expectation. It is reached: the run_ftflush coverage arms ftf_refetch_f161..165
# put an edge there, and refetch_section judges every word executed after it. RETIRED.)
# (12-29: l.4708, the K6 drop killing the winner's own edge-word fetch in flight, was OWED here. The run_ftflush
# coverage arm ftf_tmofly reaches it: an FT timeout with that fetch in P_REQ. RETIRED.)
CLASSIFIED[('src/pe_engine.v', 4710, 'v_branch', 'if')] = (
    UNREACHABLE, "the K6 drop of the winner's own capture landing in the BUFFER (`cap_tobuf`) in the timeout's cycle. `cap_tobuf` needs the spare slot valid (`cap_sv`). model/gate_engine_proof.py (formal/engine_props.sv, 12-29) proves the parts by induction on this RTL, for every program inside its scope S1..S3: DLIVE (the lane that times out is live), CARMD (a live lane on an FT ARM has its chain open, waiting), CWP (a waiting live lane's spare, if valid, IS the edge word), CFLY (an edge word in flight is still owed, `ft_ne`) and CONE (the edge word is in exactly one of head, spare, buffer, owed). With the edge word in flight the spare cannot hold it, so the spare is empty and the capture goes to a slot: the else arm, reached by ftf_fall_b2_t1. TMOPC1 alone does not give this. The exact condition of this line is the gated property TMOBUF there, proved for all five lanes; its planted fault F_BUF_NOSPARE (a capture filed in the buffer with the spare empty) refutes it, and the gate shows the drop does meet such a capture (vacuity claim tmosecond).")

#: ⭐ 11-18 (Wilson): EACH CEILING HAS ITS POINT LIST in test/coverage_points/ (see
#: point_list_problems). pe_engine.v's list is the 11-04 sweep's (cc6166d), the
#: one 960 was set from; project.v has NO list yet -- 1725 has no surviving
#: sweep behind it, so it is re-based after the 11-18 arms (RED-AT-ORIGIN).
#: ⚠ TOGGLE CEILINGS -- uncovered toggle points per file, which may only FALL.
#: ⛔ Measured, not chosen: these are the values of the sweep that shipped with
#: this gate. A ratchet seeded from a guess is a ratchet that permits a
#: regression up to the guess.
TOGGLE_CEILING = {
    # ⚠⚠ RAISED 651 -> 728 BY THE SELF-CLOCKED REGISTERS, and a RISE in a
    # ratchet needs a reason rather than a new number. The clocked phase
    # machine adds five per-lane registers -- `l_ckph` (2 bits), `l_ckbit`
    # (4), `l_ckwait`, `l_cksamp`, `l_ckgot` -- across 5 lanes, plus the
    # decode wires. Total toggle points went 2844 -> 3026 (+182) and
    # uncovered 651 -> 728 (+77): the new state is mostly top bits of the
    # bit counter and the per-lane copies for lanes no clocked program uses.
    # ⛔ THIS IS DESIGN GROWTH, NOT A REGRESSION, and the distinction is
    # checkable: no point that was COVERED became uncovered -- the
    # line/branch adjudication above is exhaustive and reports 0 unclassified
    # and 0 newly-dark points. A rise that could not point at new registers
    # would be a regression and would have to be refused.
    # ⚠ 728 -> 737 (+9) FOR THE CLOCK-STRETCH PARK: `l_ckpark` is one more
    # per-lane bit (5 flops) plus the park's decode wires. Same test as the
    # rise before it -- design growth, and checkable because the line/branch
    # adjudication is exhaustive and reports nothing newly dark. ⭐ AND THE
    # SAME RUN CAUGHT A REAL REGRESSION the other way: parking every clocked
    # lane, not just open-drain ones, hung the push-pull SPI master on a clock
    # it drives itself, and four `fram_spi` points the clocked corpus had just
    # PAID went dark again. Recording paid debt is what made that visible.
    # ⚠ 737 -> 819 (+82) FOR THE STRETCH FAULT BOUND: `l_ckwdog` is a 10-bit
    # counter per lane (50 flops) plus its compare and decode. ⛔ THAT IS THE
    # PRICE OF NOT HANGING ON A DEAD BUS, and it is a real cost stated
    # plainly rather than absorbed: the park makes the engine depend on an
    # OBSERVABLE rise, so a bus whose clock never transitions -- a dead board,
    # or a bench that does not model the bus -- would otherwise stall a lane
    # for ever.
    # ⚠ 819 -> 1153 (+334) FOR v2 STEP 2 (the 32-bit word, the 512-byte store),
    # and the sweep now runs --coverage-max-width 512 (the default 256 dropped
    # half of the 320-bit `l_act` from toggle coverage). ⛔ DESIGN GROWTH, NOT
    # A REGRESSION, and checked FIELD BY FIELD against v1-lock's own sweep
    # (10-26): every toggle point v1 covered is covered at its MAPPED v2 bit
    # (v1 bit b -> v2 bit b + 6) on cur_act, w_act, l_act (362 = 362), hw,
    # s_wrdata, wrdata -- 0 lost. The new dark points are: the reserved word
    # bits (0-5 pinb/mod, 30-31 the opcode's top) no v1 image sets; byte
    # addresses' bits 0-1 (the PC steps by 4); bit 8 of the 512-byte store
    # (v1 images fit the bottom half); a_op bits 3-4 (opcodes 8-21 not built);
    # l_base's low bits (bases moved from 30 + 3k to 32 + 4k).
    # ⚠ +12 for v2 slack recovery step 2 (Wilson 10-27): the refill-read
    # address is ONE COPY PER BANK, and each copy carries the 2 word-offset
    # bits a word-aligned refill never sets -- 4 copies x 2 bits x 2
    # directions = 16 dark points where the single register had 4. MEASURED
    # name by name (local cov on fb88833 == CI run 40600811925 exactly).
    # ⭐ RATCHETED DOWN by v2 primitive 1's sweep arms (branch, branch_wbad,
    # branch_spl1): the branch images drive words, targets and the wait W
    # through bits no v1 image sets (measured locally; local == CI on step 2).
    # ⚠ 941 -> 953 (+12) FOR THE PRE-DECODE (Wilson 10-29): 136 new toggle
    # points (l_cls / hc / w_cls / cur_cls), 12 dark, 0 covered points went
    # dark (name by name vs LOOP's own sweep). The 12 are the SHIFT and
    # SHIFTIN class bits of slots 6-9 (lanes 3-4) and lane 4's head copy: no
    # swept program shifts on lanes 3-4 -- structural, as their l_act op bits.
    # ⚠ 953 -> 960 (+7) FOR THE 60 MHz MOVE (Wilson 11-04: raise it), MEASURED
    # name by name (cov shard on a47096e vs the 11-01 latch-store sweep):
    # total 5516 -> 5526. The stretch watchdog `l_ckwdog` is now CKW bits
    # wide (the timeout in ticks at the target clock), and its new top bit
    # is dark on lanes 1-4 (8 points: no clocked program stretches there).
    # Net -1 from lane 0's `l_t[0]`: the real-time programs load different
    # delays, so 6 of its bit edges went dark and 7 other points were paid.
    # ⚠ 960 -> 1637 (+677) RE-RECORDED 11-24 (Wilson 11-24, the slot-buffer coverage ruling: re-record
    # the toggle limits), MEASURED name by name: the step-6 sweep (probe_cov_1125, f04d66b, 1359
    # arms) against the 11-04 sweep the 960 was set from (wt_all7_a, cc6166d). 858 new dark points,
    # 181 paid. 847 of the 858 are points that did not exist on 11-04 -- design growth since, mostly
    # wide words no swept program fills: the slot buffer (l_buf 178, sq_old 40, sq_addr 23, g_sreq
    # 46, ft_ea 23, ft_kv 10, sq_yield 9, tmo_ldblk 8; pieces 2-4 and V2E1), its SIM-ONLY shadow
    # checks (sh_a 48, sh_b 35, st_fk* 26, ck_*), the symbol generator (pe_symgen 128: lens, code_a /
    # code_b, lat, cfg_data, wcnt), the pre-decode's wider class (l_cls 48, hc 24) and USB / flag /
    # ARM-modifier state (usb_* ~45, obs_* 20, l_armqual 8, l_hwait 18). 11 were COVERED on 11-04
    # and are dark now: l_ckwdog bits 1-3 on lanes 1-2 (10 -- consistent with the 11-23 park change,
    # 8dbad16, which ends a park at its own rise so the watchdog counts less; not traced) and
    # l_act[9][11] 0->1 (1 -- slot 9's bit 11 as loaded; stimulus, not traced). The list is
    # test/coverage_points/src__pe_engine.v.txt, rewritten from the same sweep.
    # ⚠ 1637 -> 2402 (+765) RE-RECORDED 12-03 on the first complete sweep since the v2 RTL rows
    # (CI never finished the cov shard on pushes 1-3: it ran past the job's 330 min; the sweep's
    # reset modes now run concurrently). Local, pinned 5.053, 508 arms x 3 modes at ebfa21e, measured
    # name by name: 775 NEW, 10 PAID (l_cls 6, hc 4). Every NEW point is on a net added or widened by
    # v2 since the 11-24 list -- the window / record features (RTL-10 .. 21: g_rec 208, w_lo 95, w_hi
    # 93, w_cnt 82, rr_ts 32, w_ps 18, w_snap / w_pe / w_on / win_* / rr_hit / l_armwin 8 each, wblk 6,
    # rec_lane 6), the fetch (l_ftpc 69, l_ftv 5), V2E4's wait cap (wcap 10), DEF-7's widths (fl_n 14)
    # and the BLKSEQ fix's `pl_i` (58: a 32-bit signed index of a 3-bit lane; its high bits are
    # constant by construction). High bits of counters and timestamps no swept program fills.
    # ⚠ 2402 -> 2472 (+70) RE-RECORDED 12-03 from CI 47247649844's cov shard (87b1f3d, the first CI
    # sweep with the modes concurrent, 1,539 / 1,539 arms): 74 NEW, every one l_lpw (V2E6's per-lane LOOP
    # word address -- its high bits hold an address no swept program reaches), 4 PAID (l_loop[0] bits the
    # V2E6 arms now drive). The list is test/coverage_points/src__pe_engine.v.txt, updated row by row from the log.
    # ⚠ 2472 -> 2424 (-48) 12-06: CAN SJW = d/4 (f62fbe9) -- r_sjw is no longer a constant 15, so its
    # bits in lanes 1-4 now toggle (48 PAID, 0 NEW; local sweep, Verilator 5.053, 1,539 / 1,539 arms).
    # ⚠ 2424 -> 2280 (-144) 12-07: the CRC unit (opcode 15) and its coverage arms (run_crc SEQ arms
    # t_pause / q_reconf / q_bad on owner lanes 0 / 3 / 4 / 2, run_can's VPIN 13/14 verdict images;
    # local sweep, Verilator 5.053, 1,614 / 1,614 arms): 162 PAID, 18 NEW. PAID: the owner lanes'
    # l_act / l_base / l_buf / ld_n / hc / hw / g_rec[4] head bits, rx_lane[2], pin_isck[5..6] and the
    # symbol generator's byte bits, all driven by the multi-lane CRC images. NEW, every one a constant
    # or a capped count, none a test owed: crc_initm[0..7]:1->0 (8) and crc_mask[0..7]:1->0 (8) --
    # the low byte is 1 in every width (8 / 16 / 32), so those bits never fall; crc_n[3] both edges
    # (2) -- pe_isa refuses an EMIT / CHECK count above width/8 (at most 4), so the count register's
    # bit 3 is never set.
    # ⚠ 2280 -> 2252 (-28) 12-29: the re-sweep on the V2E7 / V2E8 RTL (local, Verilator 5.053, 562 arms x 3
    # modes): 28 PAID, 0 NEW. All 28 come from the two images added to run_ftflush's coverage arms: refetch pays 20,
    # tmofly 8 more (without both, the count is 2280 exactly). They are sq_old 12, l_buf 6, l_ftpc 4,
    # l_hwait 2, st_fkn 2, sh_b 1, l_act 1. The new nets of the fix (tmo_flush, ck_ffl, ck_tmo) are all driven.
    "src/pe_engine.v": 2252,      # primitive 2's CMP arms: -97; pre-decode +12; 60 MHz l_ckwdog +8, stimulus -1; 11-24 re-record +677; 12-03 v2 re-record +765; 12-03 V2E6 l_lpw +70; 12-06 SJW d/4 -48; 12-07 CRC arms -144; 12-29 refetch / tmofly arms -28
    # ⚠ 6 -> 28 (+22) for v2: the wide read's reserved bits (16), the row
    # index's top bits (4: v1 images fit rows 0..31) and wraddr bits 0-1 (4:
    # the engine writes whole words) -- same field-by-field check, 0 lost.
    # ⚠ +12 for v2 slack recovery step 2 (Wilson 10-27): the refill-read
    # address is ONE COPY PER BANK, and each copy carries the 2 word-offset
    # bits a word-aligned refill never sets -- 4 copies x 2 bits x 2
    # directions = 16 dark points where the single register had 4. MEASURED
    # name by name (local cov on fb88833 == CI run 40600811925 exactly).
    # ⭐ RATCHETED DOWN by v2 primitive 1's sweep arms (branch, branch_wbad,
    # branch_spl1): the branch images drive words, targets and the wait W
    # through bits no v1 image sets (measured locally; local == CI on step 2).
    # ⭐ 26 -> 18 (RATCHETED DOWN, Wilson 10-29): stage 0 reads the capture
    # through the narrow port, so raddr / rrow's high bits toggle (8 paid).
    # ⚠ 18 -> 50 (+32) FOR THE LATCH STORE (Wilson 10-31), MEASURED (cov sweep
    # 11-01, name by name vs stage 0's own sweep, toggle_diff.py): 1332 new
    # points, 0 covered points went dark. ALL 32 dark ones are `seed_r` -- the
    # SIMULATION-ONLY 32-bit draw that gives each latch row its random power-up
    # byte (`ifndef SYNTHESIS`): written once at time 0, never again, and no
    # hardware. Every point of the latch array itself is covered.
    # ⚠ 50 -> 111 (+61) FOR THE SHARED READ TREE (Wilson 11-01), MEASURED (cov
    # shard on 01ae936, 11-02, the merged data read name by name): total 4382,
    # uncovered 111. The 50 already here are unchanged (seed_r 32, wraddr_bk
    # 16, wrdata 2). ALL 61 new dark points are falling edges (->0) of
    # pe_rowmux's per-node child aliases c0 / c1 / c2 / c3 (15 / 14 / 17 / 15),
    # the four named slices of `t` each tree node reads. No covered point
    # went dark: the line/branch adjudication reports nothing newly dark.
    # ⚠ 111 -> 112 (+1), MEASURED (cov shard on b2725e1, 11-02, read name by
    # name): total 4384, uncovered 112. The one new point is `chk_armed`'s
    # falling edge -- the SIMULATION-ONLY flag (`ifndef SYNTHESIS`, e93e8b5)
    # that arms the contract checks once reset has been seen: it rises once and
    # by design never falls. The 111 above are unchanged, point for point.
    # ⚠ 112 -> 21 (-91), MEASURED (local probe, 11-17: the 336 mode-0 sweep
    # files + the 12 run_pit_clk arms, read name by name; Wilson accepted
    # 11-17): total 1144, uncovered 21. The latch-store and shared-tree points
    # above are gone from the build. The 21 left: wraddr_bk bits 0,1,9,10,18,
    # 19,27,28, both edges (16); g_mem.fw_q both edges (2, the write-buffer
    # forwarding OWED at L455); g_mem.pa[7] both edges (2, the peek of a
    # buffered row OWED at L498); g_mem.rst_seen 1->0 (1, sim-only, rises once).
    "src/pe_store.v": 21,         # 11-17 measured: wraddr_bk 16; fw_q 2 (OWED L455); pa[7] 2 (OWED L498); rst_seen 1 (sim-only)
    # ⚠ 186 -> 187: e_wraddr_bk's same 16 dark points (bits 0,1 of each
    # bank's copy, +12 over e_wraddr's 4); the old ceiling sat ~11 above
    # its measured count, so the rise reads as +1.
    # ⚠ 173 -> 888 (+715) FOR v2 PIT CHUNK 1 (Wilson 10-28: named design
    # growth, as LOOP's). `pe_pit` adds 1,772 toggle points and 714 are dark;
    # ⛔ ZERO points that were covered went dark, in any file (name by name
    # against the CMP baseline's own sweep, by a scratch toggle-diff script not in the repo).
    # The dark ones are STRUCTURAL to a packer: the high bits of fixed-width
    # record wires a small k and short intervals never set (kmask 124,
    # v_raw 81, unary 66, v_esc 65, v_gr / v_all / v_rec 136, acc / acc_d
    # 100), the k-choice's sum / mean / v11 high bits (74), and ONE direction
    # of each SNIFF control bit (active, sniff, stopped, ...: no arm leaves
    # SNIFF or resets mid-run). The three tb_pit arms (FULL, mask 0x03,
    # OVERRUN) are what reach the rest.
    # ⭐ 888 -> 843 (RATCHETED DOWN): the long-gap arm (an idle bus, the
    # interval saturates -- Nate / Wilson 10-28) pays line 1217 and 45 toggles.
    # ⚠ 843 -> 923 (+80) FOR PIT CHUNK 2 PART A (Wilson 10-29: the budget stop,
    # the starting levels, whole counts): 154 new points, 82 dark, 0 covered
    # points lost (2 paid), name by name vs chunk 1's own sweep. STRUCTURAL:
    # the one budget arm is b = 12, so bud_cnt's 24 high bits (48), the budget
    # byte's other bits (bsel / bud_cfg / pit_bud 16), n_whole's high bits (17)
    # and one direction of why_bud never toggle.
    # ⚠ 923 -> 1738 (+815) FOR PIT CHUNK 2, STAGE 0 (Wilson 10-29: named design
    # growth): 906 new dark points, 0 covered points lost, 24 paid (acc /
    # acc_d / prev), name by name vs chunk 1's sweep (toggle_diff.py). The
    # dark ones are STRUCTURAL to fixed-width state small cases never fill:
    # the 25-bit times / medians' high bits (t, last_t, pend_x, med0 / med1 /
    # med_l / half / m_ans, two_h / four_h: ~300), the per-wire tables for
    # wires no arm uses (cnt 64, role / part / rank / clvl ~130, tword 58),
    # the budget counter's high bits (bud_cnt 44), and one direction of each
    # done / refused bit (no arm runs stage 0 twice). The arms frame2, k0,
    # empty and midstream (Nate 10-29) are what reach the rest, and the start
    # levels now toggle on wires 0, 1 and 3 (cap_lv0 16 -> 12).
    # ⚠ 1738 -> 1740 (+2): bud_init (the budget's reload value in its own
    # register, 10-30) adds 72 points; the 2 dark ones are bud_init[35] both
    # ways -- STRUCTURAL: bsel is clamped to BMAX = 35, so the largest reload
    # value is 2^35 - 1 and bit 35 is never set.
    # ⚠ 1725 -> 1833 (+108) RE-RECORDED 11-24 with its FIRST point list (Wilson 11-18: each limit has
    # its list; project.v had none -- the 1725 had no surviving sweep behind it). Measured name by
    # name against the 11-04 sweep (1701 uncovered there): 387 new dark points, every one a point
    # that did not exist on 11-04 (largest: kmask 113, v_raw 80, unary 66, v_esc 64, v_rec 48, v_all 48, acc_d 48), 0 covered
    # points went dark, 255 paid. The list is test/coverage_points/src__project.v.txt, from
    # probe_cov_1125 (f04d66b).
    # ⚠ 1833 -> 1749 (-84) RE-RECORDED 11-29 on the re-sweep of the PIT acc split (b1), measured
    # name by name: 92 PAID, every one now COVERED (none gone by the split's renames) -- stage 0's
    # t / last_t 36, m_ans / med_l / med0 / med1 / half / two_h / four_h 27, pe_pit's sum / sum_n
    # / mean / kmask / v11 / bud_cnt 29 -- and 8 NEW, all from the split: acc_bk[16], [17], [26]
    # and acc_s2[8], both edges. ⛔ THOSE 8 ARE NOT DEBT: they are UNREACHABLE by the capacity
    # bound (F1 + F2, Wilson 11-29), pinned by check_capacity_bound, which turns them red if a
    # constant they rest on changes. 0 covered points went dark.
    # ⚠ 1749 -> 1827 (+78) RE-RECORDED 11-30 on the re-sweep of b2-i (stage 3's scratch moved off
    # the divider into s3_q / s3_r / s3_d), measured name by name: 0 PAID, 78 NEW, every one on the
    # divider side of pe_pit_s12 -- dv_d[22:14] 18, dv_r[23:14] 20, err[22:13] 20, err_c[22:13] 20.
    # All 76 new s3_* bits toggle. ⛔ WHY THEY WENT DARK: stage 3 used to keep its scratch fields in
    # dv_d / dv_r, and err latches err_c (a function of dv_d / dv_r) every cycle, so stage 3's
    # values toggled those high bits. No stage-1/2 divide in the suite has a divisor or remainder
    # of 2^14 or more, so the old count was carried by scratch data, not by the divider. Whether a
    # real divide can reach those bits was settled 12-08 (VER-3): 24 are UNREACHABLE (check_divider_bound:
    # the SM bound, and the remainder bound for dv_r[20]); the other 54 are paid by s12_phat_top /
    # s12_sm_top / s12_p16_mid (see the two 12-08 entries below).
    # ⚠ 1827 -> 1926 (+99) RE-RECORDED 12-03 with pe_engine's (same sweep, ebfa21e), measured name by
    # name: 160 NEW, 61 PAID. PAID: pe_pit_s12's old divider-side scratch (p_dm 43, w_p16 14, p_sx 2,
    # p_sh 2), gone with the stage-3 store build (pieces 3 + 1, Wilson 12-02). NEW in pe_pit_s12 (119):
    # the byte engine's working words (al_a 32, acc_s3 24, p16 18, s3_r 12, w2_ra 11, s3_d 10, bx_* /
    # fb_k / p_tb / s12_bxn / u_k1 12) -- high bytes no swept capture fills (the stage-3 saturation
    # arms are OWED, 2688 / 2714 / 3195 / 3210 / 3266). NEW in the top (41): the window plumbing
    # (wn_early 9, wn_pend 8, e_win_fire 8, wn_sel / wn_sel3 12, e_win_early 4) on lanes no swept
    # program windows.
    # ⚠ 1926 -> 1904 (-22) 12-07, same sweep as pe_engine's CRC re-record: 22 PAID, 0 NEW -- pe_pit
    # bud_cfg[1..5] / mask_cfg[0..2,6] and the top's pit_bud / pit_mask copies (the CRC images' PIT
    # settings), e_pin_isck[5..6], e_rx_lane[2], rx_pend_lane[2] (an RX push on lane 4).
    # ⚠ 1904 -> 1813 (-91) 12-08, the VER-3 sweep (541 arms x 3 modes, 1,623 / 1,623 ok) with
    # run_pit_s12's s12_phat_top / s12_sm_top / s12_long_gap: 91 PAID, 0 NEW. pe_pit_s12 51: the
    # divider side dv_d[17..20] 8, dv_r[14..19] 12, err / err_c[13..19] 28, p16[18] 2, s3_d[18] 1.
    # pe_pit_s0 36 (high bits of four_h / half / two_h / med0 / med1 / med_l / m_ans),
    # pe_pit acc[17] / acc_d[25] 4.
    # ⚠ 1813 -> 1796 (-17) 12-08, second VER-3 sweep (542 arms x 3 modes, 1,626 / 1,626 ok) with
    # s12_p16_mid (p16 120,272): 17 PAID, 0 NEW -- pe_pit_s12 dv_d[14..16] 6, p16[10,12,14..16] 10,
    # pe_pit sum[13] 1. The divider side is now closed: its 24 dark points are check_divider_bound's
    # (dv_r[20] by D4, the remainder bound, red-teamed 12-08).
    # 1796 -> 1841 (+45) 12-11, CI 48752365673 on a1/v21 374b018: v2.1 (EN_PITW) +81 NEW -- the capture
    # prescaler (pe_pit tinc / pmask / pre_cfg, pit_pre: the sweep runs prescale 0 only) and the width
    # class's rarer paths (pw_min, pw_o78, pw_co, pw_18a/b, pw_v1/v2/on one edge each), OWED to V21-8's
    # s > 0 and width cases; -36 PAID -- acc_bk / acc_s2 / acc_s3 / p16 bits the width passes now drive
    # (6 of them were capacity-bound UNREACHABLE entries, removed below), pe_pit_s0 four_h/two_h/half/med0
    # 1841 -> 1832 (-9) 12-12, V21-8: the four new run_pit_s12 cases (s12_pw_short, s12_pw_ovf,
    # s12_pre4_servo, s12_pre15_fast) pay pe_pit pmask[8..14] 0->1, pre_cfg[2] 0->1 and pit_pre[2] 0->1
    # (measured: those cases' own rand-reset +0 coverage files from a local sweep on CI's Verilator; the
    # rest of the list cannot move, the change only adds arms); 72 v2.1 rows were left, then:
    # 1832 -> 1742 (-90) 12-12, V21-8 part 2: s12_pw_multi (three width attempts in one capture) and
    # s12_pre15_fast_reload (a second SNIFF image, s 15 -> 0, no reset) pay the 24 reachable v2.1 rows --
    # pmask[1..14] / pre_cfg[1..3] / pit_pre[1..3] 1->0 and pw_2nd / pw_bok / pw_v1 / pw_v2 1->0 -- and 66
    # more (stage 0's counters, medians and pending interval falling, `refused` and why_bud falling: the
    # reload's second run). The v2.1 rows still listed (48):
    #   STRUCTURAL (43): STRUCTURAL_POINTS, pinned and checked (check_structural): tinc[1..15], pw_18a/b[0],
    #     pw_min[5..8] both edges, pw_on 1->0.
    #   STAGE 3'S n / n1 (5): pw_co[8] and pw_o78[8] both edges, pw_o78[7] 1->0. pw_co / pw_o78 are wires of
    #     n / n1, which stage 3 reuses as its own fields (S3_MLEN, G_CNT, P_YF, S3_LA, P_A1); their high
    #     bits move only there, with no width-class meaning (a width attempt's n is one wire's interval count).
    #     Reachable through stage 3's paths (tb_gcd's runs raise pw_o78[7]), left listed rather than chased.
    "src/project.v": 1742,     # primitive 1's arms -10, primitive 2's -4, PIT c1 +670, c2a +80, c2 +815, bud_init +2, lever 1 + item 1 -15; 11-24 first list +108; 11-29 b1 re-sweep -84; 11-30 b2-i re-sweep +78; 12-03 store re-record +99; 12-07 CRC arms -22; 12-08 VER-3 arms -91, s12_p16_mid -17; 12-11 v2.1 +81 NEW -36 PAID; 12-12 V21-8 cases -9, part 2 -90
    # ⭐ RATCHETED DOWN BY THE SELF-CLOCKED CORPUS, and the cause is worth
    # recording: the rewritten corpus drives WHOLE BYTES through the peer
    # models instead of two bits per clock, so `fram_spi` went 54 -> 30
    # uncovered toggle points and `fram_i2c` 94 -> 93. The old idiom was
    # not merely verbose -- it was reaching less of the peer.
    # ⛔⛔ RAISED BY RULING TX (measured, Verilator 5.053), each for a stated
    # reason and not to make the gate pass:
    #   fram_i2c 93 -> 98: ruling ACK's LATE-mode registers. `late_n` is 32
    #     bits and the swept arm stretches 300 cycles, so its high bits never
    #     toggle; the request/seen counters likewise only reach a few values.
    #   fram_spi 30 -> 54: the SAME retraction as `_SPI_DRIFT` above. The
    #     toggles the self-clocked corpus "paid" (54 -> 30) were paid by the
    #     pre-fix silicon's MISALIGNED bytes forming READ/WRITE opcodes; with
    #     silicon fix #2 the corpus sends 5B 01 7A C7 and the decoder's
    #     address and data registers go quiet again. Owed to the FRAM programs.
    #   fram_i2c 98 -> 94 (RATCHETED DOWN, measured 10-28 on the CMP and PIT sweeps).
    #   fram_i2c 94 -> 98 (+4, Wilson 11-04: raise it, the BENCH's peer, not
    #     the chip), MEASURED name by name on a47096e: `late_req` and
    #     `late_seen` bits 5-6 went dark; total 288 unchanged. At 60 MHz the
    #     programs run in real time and the request counters stop short of 32.
    "test/fram_i2c.v": 98,
    #   fram_spi 54 -> 18 (RATCHETED DOWN, ruling SP1): the real WREN / WRITE /
    #     READ transaction drives the decoder's address, data and output
    #     registers with the bytes the program means.
    "test/fram_spi.v": 18,
}

#: ⛔⛔ EVERY ANCHOR CARRIES ITS SOURCE TEXT (Wilson's ruling). A coverage
#: point is identified by FILE AND LINE, so an edit above it silently
#: re-points the anchor at a different construct -- and that is not
#: hypothetical: the `rx_bit` guard shifted `pe_engine.v` by +24, and when I
#: re-anchored one entry I GREPPED FOR A STATEMENT I REMEMBERED instead of
#: applying the measured shift. It landed on 965 (`l_live[pi] && want_fetch`,
#: inside the lane loop) when the construct was at 966 (`hdr_done &&
#: !prime_unp`, after it). Both lines exist, both are branch points, and the
#: reason text then described the wrong statement. CI caught it; nothing
#: local did.
#: ⇒ The gate reads the anchored line back and requires it to MATCH, so
#: "copy, do not recall" is mechanised instead of remembered.
ANCHOR_TEXT = {
    # ⭐ v2 STEP 2 (10-26): 13 pe_engine.v anchors RE-ANCHORED by their recorded
    # TEXT (not by arithmetic): 12 moved +29 and land exactly on CI run
    # 40326671675's 12 UNCLASSIFIED points; the TOOL_DIVERGENT prime-scan entry
    # moved +30 (2200 -> 2230, a line step 2 removed sits between).
    # ⛔ RULING TF: every pe_engine.v anchor below was RE-ANCHORED by matching
    # its recorded text in the pre-TF file (c8a4126) to the TF file -- each
    # text found once in the shift band (+145 .. +172), the two
    # `if (clk_real) begin` in their original order. The serial-select entry
    # (old 1021) is RETIRED: TF2 replaced that loop with a tree for
    # N_LANES = 5, so the branch is no longer elaborated (see CLASSIFIED).
    ("src/pe_engine.v", 4192):
        "if (hdr_done && !prime_unp) primed_q <= 1'b1;",
    # the self-clocked arms' redundant-by-construction guards. ⭐ TWO PAIRS
    # SHARE THEIR TEXT (`if (pin_real) begin` at 1621/1694, `if (clk_real)
    # begin` at 1630/1641), which is exactly why the anchor is keyed on the
    # LINE and the text is the drift check rather than the identifier.
    ("src/pe_engine.v", 4868):
        "if (pin_real) begin",
    # ⛔ THE TWO RULING-H ENTRIES NEED ANCHORS LIKE EVERY OTHER, and the
    # first version of them did not have any -- so `reanchor.py` could not move
    # them when the hold's own edits shifted the file, and the gate failed on a
    # classification that had slid off its line. The gate already demands this
    # ("Add it to ANCHOR_TEXT"); I had simply not met it.
    ("src/pe_engine.v", 4997):
        "if (l_mode[cur]) begin",
    ("src/pe_engine.v", 5993):
        "if (l_pin[i] < N_PINS[PINW-1:0]) begin",
    ("src/pe_engine.v", 4901):
        "if (clk_real) begin",
    ("src/pe_engine.v", 4921):
        "if (clk_real) begin",
    ("src/pe_engine.v", 4991):
        "if (pin_real) begin",
    ("src/pe_engine.v", 5131):
        "if (ck_shiftin & ack_drv[1]) pin_out[a_pin] <= ack_drv[0];",
    ("src/pe_engine.v", 4343):
        "H_IDLE: if (!hdr_done) begin",
    ("src/pe_engine.v", 4754):
        "if (w_hv) begin",
    ("src/pe_engine.v", 5516):
        "if (ck_consume & ~l_ckgot[cur]) begin",
    ("src/pe_engine.v", 4636):
        "default: pst <= P_SCAN;",
    ("src/pe_engine.v", 5187):
        "default: ;",
    ("src/pe_engine.v", 5892):
        "default: st <= ST_IDLE;",
    # `src/project.v` 557 -- `if (RX_SERIAL != 0) begin` -- is gone with the
    # parameter. ⭐ THE ANCHOR IS WHAT MADE THAT SAFE TO DO: the source text
    # was recorded beside the line number, so the deletion had to account for
    # the anchor instead of leaving a live number pointing at whatever moved
    # into line 557.
    ("src/project.v", 2009):
        "P_CLVL: if (nlv0 < 9'd4 || nlv1 < 9'd4) begin regular <= 1'b0; ph <= P_CHALF; end",
    ("src/project.v", 2192):
        "default: ph <= P_IDLE;",
    ("test/fram_i2c.v", 281):
        "P_WDATA: begin",
    # ruling SP1: what the real WREN/WRITE/READ transaction does not send
    ("test/fram_spi.v", 177):
        "OP_WRDI: begin wel <= 1'b0; drive <= 1'b0; end",
    ("test/fram_spi.v", 178):
        "OP_RDSR: begin",
    ("test/fram_spi.v", 183):
        "OP_RDID: begin shout <= 8'h04; drive <= 1'b1; phase <= P_DATA; end",
    ("test/fram_spi.v", 210):
        "if (wel) mem[addr] <= shin;",
    ("test/fram_spi.v", 212):
        "end else if (opcode == OP_READ) begin",
    ("test/fram_spi.v", 217):
        "default: ;",
    # 186 -> 199 and 196 -> 214: the measured shift of the shared tree rewrite
    # (78f647e). Then +8 (199 -> 207, 209 -> 217, 214 -> 222) and the text
    # gained `chk_armed && rst_n === 1'b1 &&`: the checks are armed only after
    # the store has seen its reset (the Verilator seed sweep, 11-02).
}
ANCHOR_TEXT.update({
    ('src/pe_store.v', 477): 'wire [WIDE_B*8-1:0] rword = fw_q ? ((dout & ~fbm_q) | (fd_q & fbm_q)) : dout;',
    ('src/pe_store.v', 499): "always @(posedge clk) if (rst_seen && rst_n === 1'b1 && wre === 1'b1 && (wr === 1'b1 || re === 1'b1 || (pw === 1'b1 && pa[AWW-1] !== 1'b1))) begin",
    ('src/pe_store.v', 515): "always @(posedge clk) if (rst_seen && rst_n === 1'b1 && (wr === 1'b1 || bwe === 1'b1) && pw === 1'b1 && rd_now === 1'b1) begin",
    ('src/pe_store.v', 529): "if (pw && pa == {{(AWW-(AW-WB_W)){1'b0}}, a[AW-1:WB_W]}) wd = (wd & ~pbm) | (pd & pbm);",
    ('src/project.v', 3227): "if (acc_bk[74:52] != 23'd0) begin",
    ('src/project.v', 3235): "if (acc_bk[74:52] != 23'd0) p16 <= dv_q[18:0];",
    ('src/project.v', 3267): "if (acc_s2[21:9] != 13'd0) begin",
    ('src/project.v', 3269): 'if (acc_s2[21:9] > acc_s2[34:22]) acc_s2[34:22] <= acc_s2[21:9];',
    ('src/project.v', 3422): 'if (!bx_nz && rdata < S3_MIN_FB[7:0]) begin',
    ('src/project.v', 3822): "if (bx_xv[5] | bx_mul[6]) `S3_HLE <= 1'b1;               // the product passed 2^30 (sticky)",
    ('src/project.v', 3432): 'T_MULE: if (`S3_HLE | bx_nz) `BX_CALL(U_ONFL, T_MULF)         // then tot = 0, clen = 0',
    ('src/project.v', 3451): 'if (x_v) `T3((T_ADV)); else if (exh) `T3((T_END));',
    ('src/project.v', 3465): "if (s3_nmsg != 8'hFF) s3_nmsg <= s3_nmsg + 8'd1;",
    ('src/project.v', 3488): 'T_XE2:  if (bx_bl) `BX_CALLH(U_ONX, T_XE3)                     // saturated: all ones',
    ('src/project.v', 2815): "U_ONFL: begin u_w1 = 1'b1; u_ws = X_FL; u_fn = FN_ONES; u_k1 = 3'd3; u_nx = U_ZTOT; end",
    ('src/project.v', 2841): "U_ONX:  begin u_w1 = 1'b1; u_ws = X_X; u_fn = FN_ONES; u_k1 = 3'd3; end",
    ('src/project.v', 2899): "FN_ONES: bx_r = 8'hFF;",
    ('src/project.v', 3417): "if (rdata[7]) bx_nz <= 1'b1; wb <= 4'd9;",
    ('src/project.v', 3836): "else begin bx_k <= u_dn ? bx_k - 3'd1 : bx_k + 3'd1; `T3((B_LX)); end",
    ('src/project.v', 3846): "else if (u_lp == LP_BIT || `P_J == 8'd1) `BX_RET",
    ('src/project.v', 3495): 'if (`S3_OPEN) begin',
    ('src/project.v', 3497): "if (s3_nmsg != 8'hFF) s3_nmsg <= s3_nmsg + 8'd1;",
    ('src/project.v', 3662): "if (s3_found && !s3_fbs) s3_why <= (g_skip && !g_try) ? 4'd2 : 4'd3;",
    ('src/project.v', 3682): 'if (`P_LC <= p_nb) `T3((P_E0));                       // no data bits: not a length',
    ('src/project.v', 3746): "P_V2D:  if (bx_nz) begin `T3((P_F)); s3_why <= 4'd5; end",
    ('src/project.v', 3865): 'default: st <= S_IDLE;',
    ('src/project.v', 3902): "if (s12_rst_seen && rst_n === 1'b1 && s12_bxn != {1'b0, u_k1} + 4'd1) begin",
    ('src/project.v', 3911): "if (s12_rst_seen && rst_n === 1'b1 && we === 1'b1 &&",
    ('src/pe_store.v', 507): "always @(posedge clk) if (rst_seen && rst_n === 1'b1 && ((re === 1'b1 && rhi === 1'b1) || (wr === 1'b1 && whi === 1'b1))",
    ('src/project.v', 3886): "if (s12_rst_seen && rst_n === 1'b1 && run && st == S_NEXT && w == 3'd7 && dv_busy) begin",
    ('src/project.v', 4434): "if (ck_nmsg != 8'hFF) ck_nmsg <= ck_nmsg + 8'd1;",
    ('src/pe_engine.v', 1893): 'if (fl_n > 1)',
    ('src/pe_engine.v', 2227): 'if (flush_ev[k8_i] && (k8_f1[k8_i] || k8_f2[k8_i]))',
    ('src/pe_engine.v', 5164): 'end else if (pin_real) begin',
})

# the slot buffer's points (Wilson 11-24), keyed to this tree
ANCHOR_TEXT.update({
    ('src/pe_engine.v', 3872): "if (ck_arm_q && sq_n[ck_arm_l] != 2'd2)",
    ('src/pe_engine.v', 3882): 'if (!ck_ok[pl])',
    ('src/pe_engine.v', 3885): 'if (!ck_pr)',
    ('src/pe_engine.v', 3888): 'if (ck_usbp)',
    ('src/pe_engine.v', 3892): 'if (ck_sq[ck_k] && ck_k[LW-1:0] != pl && ck_t[ck_k] < ck_t[pl])',
    ('src/pe_engine.v', 3895): 'end else if (ck_scan && |ck_sq && !(ck_usbp && pst == P_REQ && pl == USB_LANE[LW-1:0])) begin',
    ('src/pe_engine.v', 3899): 'if (ck_scan && pst == P_REQ && !pbr1 && ck_bv[pl])',
    ('src/pe_engine.v', 3930): 'if (l_live[ck_k] && l_actv[hix[ck_k]] && sh_a[hix[ck_k]] !== l_pc[ck_k])',
    ('src/pe_engine.v', 3935): 'if (ck_fh[ck_k] && !l_actv[hix[ck_k]])',
    ('src/pe_engine.v', 3938): 'if (l_actv[six[ck_k]] || l_bufv[ck_k])',
    ('src/pe_engine.v', 3943): 'if (!ck_fpk[ck_k] && l_timestamp[ck_k] !== ck_fnow +',
    ('src/pe_engine.v', 3963): 'if (ck_tv && ((l_actv[hix[ck_tl]] && sh_a[hix[ck_tl]] == ck_ta) ||',
    ('src/pe_engine.v', 3969): 'if (ck_tv && st != ST_IDLE)',
    ('src/pe_engine.v', 3981): 'if (ck_k9v && pst != P_SCAN && ck_k9f[pl])',
    ('src/pe_engine.v', 3984): 'if (ck_k9v && pst != P_SCAN && ck_k9t[pl])',
    ('src/pe_engine.v', 3992): 'if (arm_hit[ck_k] && st == ST_WB && cur == ck_k[LW-1:0] && cur_act[ACT_W-1 -: OP_W] == OP_ARM)',
    ('src/pe_engine.v', 3997): 'if (l_armed[winner] && (l_notmo[winner] || tf_diff(now, l_timestamp[winner])))',
    ('src/pe_engine.v', 4001): 'if (!l_actv[hix[winner]])',
    ('src/pe_engine.v', 4006): 'if (ck_dec && |ck_rdy && !dec_v)',
    ('src/pe_engine.v', 4012): 'if (l_ckpark[ck_k] && l_armed[ck_k] && (l_armft[ck_k] || l_armqual[ck_k]))',
    ('src/pe_engine.v', 4016): 'if (ck_pe[ck_k] && l_ckpark[ck_k])',
    ('src/pe_engine.v', 4020): 'if (l_ckpark[ck_k] && !l_armed[ck_k] && (l_ckwdog[ck_k] >= CK_STRETCH_TO[CKW-1:0]))',
    ('src/pe_engine.v', 4025): 'if (st == ST_WB && cur_act[ACT_W-1 -: OP_W] == OP_ARM && l_ckpark[cur])',
    ('src/pe_engine.v', 4030): 'if (tg_s[ck_k] && !l_actv[ck_k])',
    ('src/pe_engine.v', 4034): 'if (tg_b[ck_k] && !l_bufv[ck_k])',
    ('src/pe_engine.v', 4704): "if (tg_s[hix[winner]]) l_actv[hix[winner]] <= 1'b0;",
    ('src/pe_engine.v', 4710): "if (cap_tobuf) l_bufv[winner] <= 1'b0;",
    ('src/pe_engine.v', 6133): 'end else if (ft_kv[i][0]) begin',
})

# ---- 12-01: CI push 46741389478 (77faf8a), the 78 new uncovered points, keyed to a1/push2
# (lines via the 77faf8a -> tree line map; every anchor read back). The groups:
#   * the `if (ck_live)` print gate (3a8f49d) inside each assertion's fire arm: IF arm UNREACHABLE
#     (post-reset only); ELSE arm (pre-reset suppression) OWED, reachable (Nathan 12-02 Q1), and the outer fire arms OWED on the same basis;
#   * the window counter, clock recovery, CAN receive and the V2E2 backstop: FUNCTIONAL arms reached
#     only by gates whose benches (tb_within, tb_recv) benchset.py EXCLUDED -- OWED to a swept arm (SWEPT since 12-02, Nathan Q2: each entry now expects DEBT PAID);
#   * EN_WIN = 0's two arms: DEAD_CONFIG via FALLBACK_POINTS below.
# ⚠ FTUSB and the two window `pin_real ?` lines are a1/push2 RTL after 77faf8a: keyed from the
# source, unmeasured -- their reasons say so.
CLASSIFIED[('src/pe_engine.v', 1894, 'v_branch', 'if')] = (
    UNREACHABLE, "the FLAG1 monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 1867 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 1862's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 1894, 'v_branch', 'else')] = (
    OWED, "the FLAG1 monitor's print gate, ELSE arm: line 1862's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 1862's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 2228, 'v_branch', 'if')] = (
    UNREACHABLE, "the K8 monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 2201 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 2196's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 2228, 'v_branch', 'else')] = (
    OWED, "the K8 monitor's print gate, ELSE arm: line 2196's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 2196's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3873, 'v_branch', 'if')] = (
    UNREACHABLE, "the SLOTRAISE monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3710 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3705's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3873, 'v_branch', 'else')] = (
    OWED, "the SLOTRAISE monitor's print gate, ELSE arm: line 3705's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3705's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3883, 'v_branch', 'if')] = (
    UNREACHABLE, "the SLOTNPF monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3720 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3715's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3883, 'v_branch', 'else')] = (
    OWED, "the SLOTNPF monitor's print gate, ELSE arm: line 3715's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3715's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3886, 'v_branch', 'if')] = (
    UNREACHABLE, "the SLOTPRIME monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3723 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3718's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3886, 'v_branch', 'else')] = (
    OWED, "the SLOTPRIME monitor's print gate, ELSE arm: line 3718's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3718's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3889, 'v_branch', 'if')] = (
    UNREACHABLE, "the SLOTUSB monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3726 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3721's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3889, 'v_branch', 'else')] = (
    OWED, "the SLOTUSB monitor's print gate, ELSE arm: line 3721's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3721's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3893, 'v_branch', 'if')] = (
    UNREACHABLE, "the SLOTFCFS monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3730 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3725's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3893, 'v_branch', 'else')] = (
    OWED, "the SLOTFCFS monitor's print gate, ELSE arm: line 3725's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3725's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3896, 'v_branch', 'if')] = (
    UNREACHABLE, "the SLOTUSB monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3733 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3728's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3896, 'v_branch', 'else')] = (
    OWED, "the SLOTUSB monitor's print gate, ELSE arm: line 3728's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3728's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3900, 'v_branch', 'if')] = (
    UNREACHABLE, "the SLOTMASK monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3737 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3732's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3900, 'v_branch', 'else')] = (
    OWED, "the SLOTMASK monitor's print gate, ELSE arm: line 3732's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3732's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3931, 'v_branch', 'if')] = (
    UNREACHABLE, "the SLOTORD monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3768 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3763's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3931, 'v_branch', 'else')] = (
    OWED, "the SLOTORD monitor's print gate, ELSE arm: line 3763's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3763's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3936, 'v_branch', 'if')] = (
    UNREACHABLE, "the FTKEEP monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3773 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3768's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3936, 'v_branch', 'else')] = (
    OWED, "the FTKEEP monitor's print gate, ELSE arm: line 3768's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3768's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3939, 'v_branch', 'if')] = (
    UNREACHABLE, "the FTDROP monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3776 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3771's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3939, 'v_branch', 'else')] = (
    OWED, "the FTDROP monitor's print gate, ELSE arm: line 3771's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3771's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3945, 'v_branch', 'if')] = (
    UNREACHABLE, "the FTREL monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3781 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3776's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3945, 'v_branch', 'else')] = (
    OWED, "the FTREL monitor's print gate, ELSE arm: line 3776's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3776's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3955, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset -- a corpus run (3a8f49d's corpus_trace) saw six monitors fire pre-reset (FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE) -- and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3789 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The sweep's benches start in reset and leave it dark. the FTUSB assertion's fire arm (POS-4, Wilson 12-01 OD-12: the USB lane's HALF FALLTHROUGH edge finds its edge word -- a USB receive -- READY, so the head is valid the cycle after the flush). After the first reset a passing run never reaches it. It fires under `M_FT_USB_NORAISE` (the USB lane's FT ARM raises no slot request), killed by test/run_usbaddr.py and listed in monitor_mustfire; the coverage sweep does not build mutants. A tripwire, not a path. ⚠ KEYED FROM THE SOURCE 12-01, BEFORE ANY SWEEP MEASURED IT (a1/push2 RTL, after CI run 46741389478's 77faf8a); the next sweep confirms the point exists.")
CLASSIFIED[('src/pe_engine.v', 3956, 'v_branch', 'if')] = (
    UNREACHABLE, "the FTUSB monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3793 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3788's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3956, 'v_branch', 'else')] = (
    OWED, "the FTUSB monitor's print gate, ELSE arm: line 3788's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3788's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3966, 'v_branch', 'if')] = (
    UNREACHABLE, "the FTTMO monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3801 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3796's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3966, 'v_branch', 'else')] = (
    OWED, "the FTTMO monitor's print gate, ELSE arm: line 3796's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3796's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3970, 'v_branch', 'if')] = (
    UNREACHABLE, "the TMOPICK monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3807 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3802's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3970, 'v_branch', 'else')] = (
    OWED, "the TMOPICK monitor's print gate, ELSE arm: line 3802's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3802's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3982, 'v_branch', 'if')] = (
    UNREACHABLE, "the K9 monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3815 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3810's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3982, 'v_branch', 'else')] = (
    OWED, "the K9 monitor's print gate, ELSE arm: line 3810's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3810's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3985, 'v_branch', 'if')] = (
    UNREACHABLE, "the K9TMO monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3830 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3830's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire (M_FT_TMO_SCAN; M_FT_USB_NORAISE until 12-29). A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3985, 'v_branch', 'else')] = (
    OWED, "the K9TMO monitor's print gate, ELSE arm: line 3830's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1), on the same basis as every monitor's ELSE arm here: under an arbitrary power-up state the monitored state can satisfy the condition before reset, and suppressing that is this arm's job. The swept benches start in reset and leave it dark. Owed to a swept arm that clocks the chip before its first reset; reaching it also takes line 3830's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3993, 'v_branch', 'if')] = (
    UNREACHABLE, "the K10 monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3822 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3817's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3993, 'v_branch', 'else')] = (
    OWED, "the K10 monitor's print gate, ELSE arm: line 3817's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3817's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 3998, 'v_branch', 'if')] = (
    UNREACHABLE, "the K11 monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3827 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3822's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3998, 'v_branch', 'else')] = (
    OWED, "the K11 monitor's print gate, ELSE arm: line 3822's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3822's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 4002, 'v_branch', 'if')] = (
    UNREACHABLE, "the BPRIME monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3831 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3826's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4002, 'v_branch', 'else')] = (
    OWED, "the BPRIME monitor's print gate, ELSE arm: line 3826's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3826's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 4007, 'v_branch', 'if')] = (
    UNREACHABLE, "the NAMES monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3836 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3831's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4007, 'v_branch', 'else')] = (
    OWED, "the NAMES monitor's print gate, ELSE arm: line 3831's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3831's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 4013, 'v_branch', 'if')] = (
    UNREACHABLE, "the PARKFLAGS monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3842 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3837's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4013, 'v_branch', 'else')] = (
    OWED, "the PARKFLAGS monitor's print gate, ELSE arm: line 3837's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3837's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 4017, 'v_branch', 'if')] = (
    UNREACHABLE, "the PARKEND monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3846 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3841's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4017, 'v_branch', 'else')] = (
    OWED, "the PARKEND monitor's print gate, ELSE arm: line 3841's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3841's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 4021, 'v_branch', 'if')] = (
    UNREACHABLE, "the STRETCHFALSE monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3850 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3845's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4021, 'v_branch', 'else')] = (
    OWED, "the STRETCHFALSE monitor's print gate, ELSE arm: line 3845's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3845's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 4026, 'v_branch', 'if')] = (
    UNREACHABLE, "the PARKARM monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3855 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3850's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4026, 'v_branch', 'else')] = (
    OWED, "the PARKARM monitor's print gate, ELSE arm: line 3850's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3850's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 4031, 'v_branch', 'if')] = (
    UNREACHABLE, "the TAGSTALE monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3860 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3855's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4031, 'v_branch', 'else')] = (
    OWED, "the TAGSTALE monitor's print gate, ELSE arm: line 3855's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3855's fire arm, OWED with it on the same basis.")
CLASSIFIED[('src/pe_engine.v', 4035, 'v_branch', 'if')] = (
    UNREACHABLE, "the TAGSTALE monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3864 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3859's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the mutant that makes it fire. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 4035, 'v_branch', 'else')] = (
    OWED, "the TAGSTALE monitor's print gate, ELSE arm: line 3859's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1): under an arbitrary power-up state the monitored state can satisfy the condition before reset -- 3a8f49d's corpus_trace run saw FLAG1, SLOTRAISE, TAGSTALE, SLOTORD, PARKFLAGS and STRETCHFALSE do so at the first edge (8000) -- and suppressing that is this arm's job. The swept benches start in reset and leave it dark (CI 46741389478 and 46855738363, Verilator 5.053). Owed to a swept arm that clocks the chip before its first reset (the start-up corpus_trace saw); reaching it also takes line 3859's fire arm, OWED with it on the same basis.")
# PAID 12-03 (removed, 26 entries): the window / record arms tabled OWED as "reached by test/run_window.py, which benchset EXCLUDES" -- tb_within is swept since push 3 (35 arms), and the
# pinned 5.053 three-mode sweep at ebfa21e + the parallel-mode sweep (12-03) covers every one (counts 1 .. 44,298). Lines: pe_engine.v 1111 1202 1299 3126 3128 4949 5000 5014 5015 5027 5137
# 5138 5140 5144 5393 5953 5957 5960 5968 5974 5989.
CLASSIFIED[('src/pe_engine.v', 5265, 'v_branch', 'cond_else')] = (
    OWED, "Reached by test/run_window.py (`GATE window`) on test/tb_within.v, which test/benchset.py EXCLUDES from the sweep (its arms are compiled specs plus a peer delay); no swept corpus image uses WIN or a windowed ARM, so the whole window counter is dark in the sweep. => OWED: a swept arm (a tb_within entry in benchset with run_window's images) retires it. the windowed ARM's blind-interval check `w_pe <= pin_real ? (B moved since WIN's snapshot and sits at the target) : 0`, pin NOT real (PIN_NONE as B): no test is known to reach it, in or out of the sweep -- owed to a run_window arm naming PIN_NONE, if pe_isa admits one. ⚠ KEYED FROM THE SOURCE 12-01, BEFORE ANY SWEEP MEASURED IT (a1/push2 RTL, after CI run 46741389478's 77faf8a); the next sweep confirms the point exists. ⭐ SWEPT SINCE 12-02 (Nathan, Q2): benchset now runs tb_within win_* (run_window.coverage_arms: its 20 pass cases) in the coverage sweep, so the next CI sweep is expected to report this entry `DEBT PAID, ENTRY STALE` (check_stale, red) -- the retirement path: delete the entry and its ANCHOR_TEXT then. If it is still dark, the arm does not reach it: say why here.")
CLASSIFIED[('src/pe_engine.v', 6233, 'v_branch', 'cond_else')] = (
    OWED, "Reached by test/run_window.py (`GATE window`) on test/tb_within.v, which test/benchset.py EXCLUDES from the sweep (its arms are compiled specs plus a peer delay); no swept corpus image uses WIN or a windowed ARM, so the whole window counter is dark in the sweep. => OWED: a swept arm (a tb_within entry in benchset with run_window's images) retires it. WIN's snapshot of B, `w_snap <= pin_real ? pin_in[a_pin] : 0`, pin NOT real (PIN_NONE as B): no test is known to reach it, in or out of the sweep -- owed to a run_window arm naming PIN_NONE, if pe_isa admits one. ⚠ KEYED FROM THE SOURCE 12-01, BEFORE ANY SWEEP MEASURED IT (a1/push2 RTL, after CI run 46741389478's 77faf8a); the next sweep confirms the point exists. ⭐ SWEPT SINCE 12-02 (Nathan, Q2): benchset now runs tb_within win_* (run_window.coverage_arms: its 20 pass cases) in the coverage sweep, so the next CI sweep is expected to report this entry `DEBT PAID, ENTRY STALE` (check_stale, red) -- the retirement path: delete the entry and its ANCHOR_TEXT then. If it is still dark, the arm does not reach it: say why here.")
ANCHOR_TEXT.update({
    ('src/pe_engine.v', 1894): 'if (ck_live) $display("*** ASSERT pe_engine FLAG1: %0d POST counts in one cycle (at most 1), at %0t",',
    ('src/pe_engine.v', 2228): 'if (ck_live) $display("*** ASSERT pe_engine K8: lane %0d flushed again %0d cycle(s) after its last flush, at %0t",',
    ('src/pe_engine.v', 3873): 'if (ck_live) $display("*** ASSERT pe_engine SLOTRAISE: lane %0d\'s ARM captured last cycle, its slot request not raised (owed %0d), at %0t",',
    ('src/pe_engine.v', 3883): 'if (ck_live) $display("*** ASSERT pe_engine SLOTNPF: slot issue for lane %0d past a no-prefetch word / full buffer / invalid head, at %0t",',
    ('src/pe_engine.v', 3886): 'if (ck_live) $display("*** ASSERT pe_engine SLOTPRIME: slot issue for lane %0d before the engine is primed, at %0t",',
    ('src/pe_engine.v', 3889): 'if (ck_live) $display("*** ASSERT pe_engine SLOTUSB: slot issue for lane %0d ahead of USB receive\'s branch-1 refill, at %0t",',
    ('src/pe_engine.v', 3893): 'if (ck_live) $display("*** ASSERT pe_engine SLOTFCFS: slot served lane %0d (raised %0d) ahead of lane %0d (raised %0d), at %0t",',
    ('src/pe_engine.v', 3896): 'if (ck_live) $display("*** ASSERT pe_engine SLOTUSB: a slot request issuable at the scan, the port gave it to %0s, at %0t",',
    ('src/pe_engine.v', 3900): 'if (ck_live) $display("*** ASSERT pe_engine SLOTMASK: round-robin refill for lane %0d while its buffer holds a word, at %0t",',
    ('src/pe_engine.v', 3931): 'if (ck_live) $display("*** ASSERT pe_engine SLOTORD: lane %0d\'s head holds the word of %0d, its PC is %0d, at %0t",',
    ('src/pe_engine.v', 3936): 'if (ck_live) $display("*** ASSERT pe_engine FTKEEP: lane %0d\'s edge word was held or arriving at its FT edge and is not its head after the flush, at %0t",',
    ('src/pe_engine.v', 3939): 'if (ck_live) $display("*** ASSERT pe_engine FTDROP: lane %0d holds a word besides its edge word after its FT flush, at %0t",',
    ('src/pe_engine.v', 3945): 'if (ck_live) $display("*** ASSERT pe_engine FTREL: lane %0d not released the cycle after its FT edge (timestamp %0d, edge at %0d), at %0t",',
    ('src/pe_engine.v', 3955): 'if (ck_fu && !l_actv[hix[USB_LANE]])',
    ('src/pe_engine.v', 3956): 'if (ck_live) $display("*** ASSERT pe_engine FTUSB: the USB lane\'s HALF FALLTHROUGH edge left its head empty -- its edge word (a USB receive) was not ready at the edge (POS-4), at %0t",',
    ('src/pe_engine.v', 3966): 'if (ck_live) $display("*** ASSERT pe_engine FTTMO: lane %0d still holds its PC+2 (%0d) after its FALLTHROUGH timeout, at %0t",',
    ('src/pe_engine.v', 3970): 'if (ck_live) $display("*** ASSERT pe_engine TMOPICK: lane %0d\'s FT timeout pick dispatched (st %0d), at %0t",',
    ('src/pe_engine.v', 3982): 'if (ck_live) $display("*** ASSERT pe_engine K9: the scan issued a fetch for lane %0d in the cycle its FT edge flushed it, at %0t",',
    ('src/pe_engine.v', 3985): 'if (ck_live) $display("*** ASSERT pe_engine K9TMO: the scan issued a fetch for lane %0d in the cycle its FT timeout flushed it, at %0t",',
    ('src/pe_engine.v', 3993): 'if (ck_live) $display("*** ASSERT pe_engine K10: lane %0d\'s edge acted in its arming writeback cycle, at %0t",',
    ('src/pe_engine.v', 3998): 'if (ck_live) $display("*** ASSERT pe_engine K11: armed lane %0d chosen before its deadline (ts %0d, now %0d), at %0t",',
    ('src/pe_engine.v', 4002): 'if (ck_live) $display("*** ASSERT pe_engine BPRIME: the dispatcher chose lane %0d with an empty head, at %0t",',
    ('src/pe_engine.v', 4007): 'if (ck_live) $display("*** ASSERT pe_engine NAMES: a decision cycle with lane(s) %b ready named none, at %0t",',
    ('src/pe_engine.v', 4013): 'if (ck_live) $display("*** ASSERT pe_engine PARKFLAGS: lane %0d parked with ARM flags ft=%0d qual=%0d left set, at %0t",',
    ('src/pe_engine.v', 4017): 'if (ck_live) $display("*** ASSERT pe_engine PARKEND: lane %0d still parked the cycle after its park\'s rise, at %0t",',
    ('src/pe_engine.v', 4021): 'if (ck_live) $display("*** ASSERT pe_engine STRETCHFALSE: the stretch watchdog halts lane %0d after its park\'s rise came, at %0t",',
    ('src/pe_engine.v', 4026): 'if (ck_live) $display("*** ASSERT pe_engine PARKARM: lane %0d\'s ARM writes back while the lane is still marked parked, at %0t",',
    ('src/pe_engine.v', 4031): 'if (ck_live) $display("*** ASSERT pe_engine TAGSTALE: slot %0d carries the edge tag and holds no word, at %0t",',
    ('src/pe_engine.v', 4035): 'if (ck_live) $display("*** ASSERT pe_engine TAGSTALE: lane %0d\'s buffer carries the edge tag and holds no word, at %0t",',
    ('src/pe_engine.v', 5265): "w_pe[cur]    <= pin_real ? ((pin_in[a_pin] != w_snap[cur]) && (pin_in[a_pin] == a_lvl)) : 1'b0;",
    ('src/pe_engine.v', 5638): 'OP_WIN: if (EN_WIN == 0) begin',
    ('src/pe_engine.v', 6233): "w_snap[i] <= pin_real ? pin_in[a_pin] : 1'b0;   // B's level at the window's start",
})

# 12-02: V2E4's lateness cap -- reached by run_flags' late arms, which the sweep's tb_pair arms omit
CLASSIFIED[('src/pe_engine.v', 3248, 'v_branch', 'cond_then')] = (
    OWED, "V2E4's LATENESS CAP (Wilson 12-01, option 1): a lane held by its head WAIT 2^14 or more cycles late has its stamp held at `now_n - 2^14`. Reached by test/run_flags.py's V2E4 late arms (LATE_ARMS a-e, gaps 32,700 .. 105,000 cycles, `M_WAIT_NO_CAP` their must-fire) on test/tb_pair.v -- tb_pair IS swept, but run_flags' coverage_arms() feeds it only pw / obs / obs_msb (NCYC 2000, under 2^14 in total) and wrap (30,000 cycles, but every WAIT there trails its POSTs by at most the lag bound of 7 words at D = 40, so no hold nears 2^14). => OWED: adding one late arm (e.g. LATE_ARMS b) to run_flags.coverage_arms retires it. ⚠ KEYED FROM THE SOURCE 12-02, BEFORE ANY SWEEP MEASURED IT (a1/push2 RTL after 77faf8a). This point: `ts_n`'s `wcap[gi] ? now_n - WCAP_LATE` (the next stamp capped).")
CLASSIFIED[('src/pe_engine.v', 4644, 'v_branch', 'if')] = (
    OWED, "V2E4's LATENESS CAP (Wilson 12-01, option 1): a lane held by its head WAIT 2^14 or more cycles late has its stamp held at `now_n - 2^14`. Reached by test/run_flags.py's V2E4 late arms (LATE_ARMS a-e, gaps 32,700 .. 105,000 cycles, `M_WAIT_NO_CAP` their must-fire) on test/tb_pair.v -- tb_pair IS swept, but run_flags' coverage_arms() feeds it only pw / obs / obs_msb (NCYC 2000, under 2^14 in total) and wrap (30,000 cycles, but every WAIT there trails its POSTs by at most the lag bound of 7 words at D = 40, so no hold nears 2^14). => OWED: adding one late arm (e.g. LATE_ARMS b) to run_flags.coverage_arms retires it. ⚠ KEYED FROM THE SOURCE 12-02, BEFORE ANY SWEEP MEASURED IT (a1/push2 RTL after 77faf8a). This point: the lane block's `if (wcap[i]) l_timestamp[i] <= now_n - WCAP_LATE;`.")
ANCHOR_TEXT.update({
    ('src/pe_engine.v', 3248): ': wcap[gi] ? now_n - WCAP_LATE          // V2E4: the lateness cap (see `wcap`)',
    ('src/pe_engine.v', 4644): 'if (wcap[i]) l_timestamp[i] <= now_n - WCAP_LATE;',
})

# 12-07: the CRC unit's byte-spacing monitor (CRCOVR, sim-only), the same three entries as every
# monitor above: fire arm OWED (Q1), print gate IF UNREACHABLE, print gate ELSE OWED
CLASSIFIED[('src/pe_engine.v', 3503, 'v_branch', 'if')] = (
    OWED, "OWED, REACHABLE (Nathan 12-02, Q1): the assertion's condition can hold before the first reset, as for every monitor here (with rst_n high at power-up and the unit's timer and fold strobes in an arbitrary state), and then this arm IS taken, its report suppressed by the `ck_live` print gate at line 3500 (whose ELSE arm is OWED with it); after the first reset a passing run never reaches it. The CRCOVR assertion's fire arm (12-06, the byte-spacing contract: a byte reached the CRC unit inside its busy window; pe_isa refuses such a program, CRC_MIN_SPACING). It fires on the CLEAN build under run_crc's planted overrun image (four SERs 4 cycles apart, loaded past pe_isa), a declared clean-build must-fire in test/monitor_mustfire.py; the coverage sweep does not load refused images. A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3504, 'v_branch', 'if')] = (
    UNREACHABLE, "the CRCOVR monitor's print gate, IF arm: `if (ck_live) $display(...)` nested in that assertion's fire arm at line 3499 (3a8f49d: every `*** ASSERT pe_engine` monitor speaks only once a reset has been seen, `ck_live`). It is taken only when line 3499's condition holds AFTER reset -- a real assertion failure, which a passing run never has; the fire arm's own entry names the planted image that makes it fire (run_crc's overrun). A tripwire, not a path.")
CLASSIFIED[('src/pe_engine.v', 3504, 'v_branch', 'else')] = (
    OWED, "the CRCOVR monitor's print gate, ELSE arm: line 3499's condition true BEFORE the first reset, the report suppressed (3a8f49d). OWED, REACHABLE (Nathan 12-02, Q1), on the same basis as every monitor's ELSE arm here: under an arbitrary power-up state the monitored state can satisfy the condition before reset, and suppressing that is this arm's job. The swept benches start in reset and leave it dark. Owed to a swept arm that clocks the chip before its first reset; reaching it also takes line 3499's fire arm, OWED with it on the same basis.")
ANCHOR_TEXT.update({
    ('src/pe_engine.v', 3503): 'if (rst_n && (crc_fold | crc_take) && (crc_tmr != 4\'d0))',
    ('src/pe_engine.v', 3504): 'if (ck_live) $display("*** ASSERT pe_engine CRCOVR: a byte reached the CRC unit on lane %0d with %0d busy cycle(s) left, at %0t",',
})

#: ---- v2.1 (EN_PITW, the PIT's width class), new uncovered points, 12-10 (CI run 48632088609) ----
CLASSIFIED[('src/project.v', 467, 'v_branch', 'cond_else')] = (
    DEAD_CONFIG, "DEAD_CONFIG, not UNREACHABLE: EN_PITW defaults to 1 in src/project.v (a top-only switch, "
    "like EN_PIT; FALLBACK_TOP_ONLY holds the default) and no swept bench overrides it, so the sweep builds "
    "only EN_PITW = 1 and this arm (the prescaler forced to 0) is constant-false in it. In the EN_PITW = 0 "
    "build it is the arm that runs; that build is proven equal to v2 by the split equivalence (V21-7, "
    "package B, eq_v21b_pitw0) rather than by the sweep.")
CLASSIFIED[('src/project.v', 3309, 'v_branch', 'else')] = (
    UNREACHABLE, "S_PW2 entered with an empty second band (`PW_C == 0`; V21-8, 12-12, replacing the 12-10 OWED entry as it allowed). S_PW2 is entered only with `PW_B < PW_BMAX` (S_PW1D), and `PW_B` starts each S_PW1 at 0xFFFF, so it holds b, a carrier-level non-OVF interval of this capture that missed band(a). S_PW2's walk revisits that interval: not OVF (b < 25 890), not S_PW0, not `pw_oth`, so it takes the divided path with dv_q = 16 b, dv_d = p16 = `pw_18b` = 18 b. Quotient 0, remainder 16 b; `rnd_c` (32 b >= 18 b) rounds up, so `m_r` = 1: b is a member of its own band and `PW_C` >= 1 at `pass_end` (V21-9, e3728bc: membership is m = 1 alone, the `hit` term dropped; and b is not below `PW_B2` = b, so the walk takes the member arm, not the Lmax arm). Re-anchored 12-16 from 3291 by V21-9's measured +18 shift. (b < 25 890 keeps 16 b and 18 b inside dv_q / p16.) model/pit_pw_golden.py's _band(b, b) is the same arithmetic: m = round(16 b / 18 b) = 1, and b > Lmax (every x < b).")
ANCHOR_TEXT.update({
    ('src/project.v', 467): "if (ptr == {{(AW-2){1'b0}}, 2'b10}) pit_pre <= (EN_PITW != 0) ? uio_q1[3:0] : 4'h0;",
    ('src/project.v', 3309): "if (`PW_C != 9'd0) begin",
})

# V21-9 (12-16): unchanged text, dark since e3728bc. Covered in v2.1's sweep as line 3286.
CLASSIFIED[('src/project.v', 3304, 'v_line', 'if')] = (
    OWED, "OWED: S_PW1D's fall-through to the VAL test (`end else if (pw_var && (... V1 || V2 ...)) PW_VAL`) after the first test fails. The line is byte-identical to v2.1's 3286, which the v2.1 sweep covered; V21-9 (e3728bc) changed the test before it (pw_sep dropped from S_PW1D's first test; band membership m = 1 without the `hit` term), and the sweep's captures that fell through to it now take the first branch (S_PW2) instead. First measured dark by CI suite 49844232317 (cov shard, Verilator 5.053, reset +0). Owed to a run_pit_s12 case with `pw_var` set whose S_PW1D first test fails (`pw_bok` false, `PW_B` at PW_BMAX, or `PW_C` < pw_min) while V1 or V2 holds.")
ANCHOR_TEXT.update({
    ('src/project.v', 3304): "end else if (pw_var && ((`PW_NT >= pw_78) || ((pw_co >= 9'd16) && (`PW_NO >= pw_o78)))) `PW_VAL",
})

#: ⛔⛔ EVERY COVERAGE FIGURE IS LABELLED WITH THE TOOL THAT MEASURED IT
#: (Wilson's provenance ruling). A release bump is not neutral here: 5.053
#: emits ~2x the toggle points of 5.032 AND a conditional-expression point
#: class 5.032 lacked, which added an OWED point with the design unchanged. So
#: "29 uncovered" is not a fact about the design on its own -- it is a fact
#: about the design AND the release.
TOOL_LABEL = "Verilator (unrecorded)"

#: ⛔⛔ THE PINNED RELEASE, ASSERTED AND NOT MERELY LABELLED. Labelling was not
#: enough, and the way that showed up is the reason this exists: a sweep run
#: against the distro's 5.032 instead of the pinned binary reported
#:
#:     src/pe_engine.v  1337 total  234 uncov  651 ceiling
#:                                  improved by 417 -- lower the ceiling
#:
#: on EVERY file at once. The ceilings are EXACT POINT COUNTS, so a release
#: that emits half as many points reads as a sweeping improvement -- and the
#: gate's own advice was to ratchet down to it. Accepting that invitation would
#: have frozen wrong-tool numbers into the ratchet permanently, where they
#: would then mis-measure every later run. ⭐ A RATCHET IS ONLY AS GOOD AS THE
#: CONSTANCY OF WHAT IT COUNTS, so the counter is now part of the contract.
#: ⚠ The check is on the MAJOR.MINOR prefix, because the pinned build is a
#: devel revision ("5.053 devel rev v5.052-258-ga419e9157 (mod)") whose full
#: string carries a git hash that moves without the point counts moving.
#: ⛔ RULING V: STATED ONCE, in the resolver (`test/toolchain.py`), and read
#: here -- the pin and the check that enforces it can no longer disagree.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from toolchain import PINNED_VERILATOR as PINNED_TOOL            # noqa: E402

_LINE = re.compile(r"^C '(.*)' (\d+)\s*$")


def parse(path):
    """(aggregated points, record count). Aggregated ACROSS HIERARCHY.

    ⛔⛔ THE AGGREGATION IS THE WHOLE CORRECTNESS OF THIS PARSER.
    `verilator_coverage --write` does NOT sum a point across benches: the
    merged file carries one record per (point, hierarchy), and the hierarchy
    is `tb_csat.dut.u_eng`, `tb_edge.dut.u_eng`, ... one per bench. So a point
    reached only by `tb_edge` appears with count 0 under nine other benches.
    Reading those as uncovered would report nearly every point as dark and
    make the gate's output pure noise -- a check that is wrong in the ALARMING
    direction still has to be fixed before it can be trusted.
    """
    if not os.path.isfile(path):
        return None, 0
    agg = collections.Counter()
    n = 0
    with open(path, encoding="utf-8", errors="replace") as fh:
        for ln in fh:
            m = _LINE.match(ln)
            if not m:
                continue
            n += 1
            f = {}
            for part in m.group(1).split("\x01"):
                kv = part.split("\x02", 1)
                if len(kv) == 2:
                    f[kv[0]] = kv[1]
            agg[(f.get("f", "?"), int(f.get("l", 0)),
                 f.get("page", "?").split("/")[0], f.get("o", ""))] \
                += int(m.group(2))
    return agg, n


def subject(key):
    return key[0].startswith(SUBJECT)


#: the cocotb suite's own coverage, produced by `test/coverage_cocotb.sh`
COCOTB_DAT = os.environ.get(
    # ⛔ R4 #5 (10-23): NO DEFAULT PATH. run_gates exports this only when the
    # cocotb arm produced data THIS run; a default read an earlier run's file
    # whenever the arm failed.
    "PE_COCOTB_DAT", "")


def norm_path(fn):
    """Reduce a coverage record's filename to a repo-relative path.

    ⛔⛔ THE COCOTB RUN RECORDS ABSOLUTE PATHS, because its `make` runs from
    `test/`: `.../test/../src/pe_engine.v`. Two bugs came out of that, and the
    second is the instructive one:
      1. a filter on a `src/` prefix matched NOTHING and reported "cocotb
         covers 0 points" -- implausible for a run that simulated 279,580 ns;
      2. the fix keyed on the literal substring `ProtocolEmulator/`, WHICH IS
         THIS MACHINE'S CHECKOUT DIRECTORY NAME. In CI the repo is
         `protocol-emulator-asic`, so it matched nothing there and the gate
         failed with "the data has NO subject points at all" -- a hardcoded
         local path masquerading as a normaliser.
    ⇒ So it depends on NO directory name: collapse `..`, then keep the tail
    from the LAST segment that is `src` or `test`. That holds for any checkout
    path on any machine.
    """
    fn = fn.replace(chr(92), "/")
    parts = []
    for seg in fn.split("/"):
        if seg == "..":
            if parts:
                parts.pop()
        elif seg not in ("", "."):
            parts.append(seg)
    for i in range(len(parts) - 1, -1, -1):
        if parts[i] in ("src", "test"):
            return "/".join(parts[i:])
    return "/".join(parts)


def check_cocotb(agg) -> int:
    """⛔⛔ NO POINT MAY BE CALLED UNCOVERED IF COCOTB REACHES IT.

    RULING 2. `tb.v` is the one bench the sweep excludes, and that exclusion
    produced TWO FALSE "never fired" gaps that I relayed as silicon findings.
    With the cocotb suite's own coverage in hand the claim is CHECKED instead
    of inferred: any point this gate reports uncovered, which the cocotb suite
    actually executes, is a measurement artefact and fails here.

    ⚠ ABSENT DATA IS REPORTED, NOT PASSED OVER. The arm needs a pinned
    toolchain (cocotb 2.0.1 wants Verilator >= 5.036; the distro has 5.032 and
    CI 5.020), so it cannot run everywhere yet. When the data is missing this
    says so and says what it therefore did NOT check -- it does not quietly
    read as "no false gaps".
    """
    print()
    print("  --- ruling 2: does cocotb reach anything we call uncovered? ---")
    if not os.path.isfile(COCOTB_DAT):
        print("    ⚠ NO COCOTB COVERAGE DATA at %s" % COCOTB_DAT)
        print("      So this run did NOT check for the false-gap class. Produce")
        print("      it with `bash test/coverage_cocotb.sh` (needs the pinned")
        print("      OSS CAD Suite verilator and the Python 3.12 venv).")
        return 0
    coco = collections.Counter()
    with open(COCOTB_DAT, encoding="utf-8", errors="replace") as fh:
        for ln in fh:
            m = _LINE.match(ln)
            if not m:
                continue
            f = {}
            for part in m.group(1).split(chr(1)):
                kv = part.split(chr(2), 1)
                if len(kv) == 2:
                    f[kv[0]] = kv[1]
            fn = norm_path(f.get("f", ""))
            if not fn.startswith(SUBJECT):
                continue
            kind = f.get("page", "?").split("/")[0]
            if kind not in ("v_line", "v_branch"):
                continue
            coco[(fn, int(f.get("l", 0)), kind, f.get("o", ""))] += int(m.group(2))
    if not coco:
        print("    *** the data has NO subject points at all, which is a")
        print("        finding rather than a pass: the cocotb suite drives the")
        print("        same RTL. Either the paths no longer normalise or the")
        print("        run emitted nothing.")
        return 1
    uncovered = [k for k, c in agg.items()
                 if c == 0 and subject(k) and k[2] in ("v_line", "v_branch")]
    # ⚠ A point TABLED as COCOTB_ONLY is acknowledged, not rescued -- it is
    # still printed below so it cannot hide, but it does not fail the gate.
    # ⛔ ONLY A TABLED ONE: an untabled rescued point still fails, so this
    # cannot become a way to make the cross-check quiet.
    rescued, tabled = false_gaps(agg, coco, CLASSIFIED)
    for k in tabled:
        print("    ⚠ COCOTB-ONLY  %s line %d %s/%s -- cocotb executes it "
              "%d time(s), the sweep does not"
              % (k[0], k[1], k[2].replace("v_", ""), k[3], coco[k]))
        print("        tabled, so it is not owed debt -- but it rests on the")
        print("        UNSWEPT bench: no rand-reset sweep, no ratchet.")
    print("    cocotb subject points: %d   our uncovered: %d"
          % (len(coco), len(uncovered)))
    for k in rescued:
        print("    *** FALSE GAP  %s line %d %s/%s -- cocotb executes it %d time(s)"
              % (k[0], k[1], k[2].replace("v_", ""), k[3], coco[k]))
        print("        ⛔ This point is TESTED and the sweep cannot see it.")
        print("           Bring the stimulus into a swept bench rather than")
        print("           reporting the point as owed.")
    if not rescued:
        print("    none -- every point we call uncovered is uncovered by")
        print("    cocotb too, so the uncovered set stands on its own.")
    return 1 if rescued else 0


def false_gaps(agg, coco, classified):
    """(rescued, tabled): points WE call uncovered that cocotb executes --
    untabled ones are FALSE GAPS (a failure), ones tabled COCOTB_ONLY are
    acknowledged. check_cocotb and its must-fire both call this (F8,
    meta-test 10-24: the branch had no must-fire, and no data reaches it on
    the dev box at all)."""
    uncovered = [k for k, c in agg.items()
                 if c == 0 and subject(k) and k[2] in ("v_line", "v_branch")]
    hit = sorted(k for k in uncovered if coco.get(k, 0) > 0)
    tabled = [k for k in hit if classified.get(k, (None,))[0] == COCOTB_ONLY]
    return [k for k in hit if k not in tabled], tabled


def point_problems(agg, classified):
    """Uncovered line/branch subject points with no classification. The gate
    and its must-fire both call this (10-22 must-fire audit: the must-fire
    ran a quiet copy)."""
    return sorted(key for key, c in agg.items()
                  if subject(key) and key[2] in ("v_line", "v_branch")
                  and c == 0 and classified.get(key) is None)


def stale_problems(agg, classified):
    """[(kind, key, count)] for every classified entry that must leave or move:
    GONE (a tool-divergent anchor absent from the data), ABSENT (any other
    entry absent), FALSE (UNREACHABLE but covered), PAID (any other covered
    entry). TOOL_DIVERGENT is exempt from "covered" and only from it."""
    out = []
    for key, (st, _why) in sorted(classified.items()):
        c = agg.get(key)
        if st == TOOL_DIVERGENT:
            if c is None:
                out.append(("GONE", key, c))
        elif c is None:
            out.append(("ABSENT", key, c))
        elif c > 0:
            out.append(("FALSE" if st == UNREACHABLE else "PAID", key, c))
    return out


def anchor_problems(classified, anchor_text, root=None):
    """[(kind, f, l, expect, found)]: NOTEXT (a classified anchor with no
    recorded text), ORPHAN (text for a point nobody classifies), MISSING (the
    file is gone), MOVED (the line no longer reads as recorded)."""
    root = ROOT if root is None else root
    out = []
    want = {(f, l) for (f, l, _k, _a) in classified}
    for f, l in sorted(want - set(anchor_text)):
        out.append(("NOTEXT", f, l, None, None))
    for f, l in sorted(set(anchor_text) - want):
        out.append(("ORPHAN", f, l, None, None))
    src = {}
    for (f, l), expect in sorted(anchor_text.items()):
        if f not in src:
            path = os.path.join(root, f)
            if not os.path.isfile(path):
                out.append(("MISSING", f, l, expect, None))
                src[f] = None
            else:
                with open(path, encoding="utf-8", errors="replace") as fh:
                    src[f] = fh.read().splitlines()
        lines = src[f]
        if lines is None:
            continue
        found = (lines[l - 1].strip() if 0 < l <= len(lines)
                 else "<past end of file>")
        if found != expect:
            out.append(("MOVED", f, l, expect, found))
    return out


def check_points(agg) -> int:
    """Every uncovered line/branch point in the subject must be classified."""
    rc = 0
    print()
    print("  --- line and branch points, per file ---")
    tot = collections.Counter()
    unc = collections.Counter()
    uncovered = []
    for key, c in agg.items():
        if not subject(key) or key[2] not in ("v_line", "v_branch"):
            continue
        tot[(key[0], key[2])] += 1
        if c == 0:
            unc[(key[0], key[2])] += 1
            uncovered.append(key)
    print("    %-20s %-9s %7s %7s %8s" % ("file", "kind", "total", "uncov",
                                          "covered"))
    for fk in sorted(tot):
        t, u = tot[fk], unc[fk]
        print("    %-20s %-9s %7d %7d %7.1f%%"
              % (fk[0], fk[1].replace("v_", ""), t, u, 100.0 * (t - u) / t))

    print()
    print("  --- adjudication: %d uncovered point(s), measured with %s ---"
          % (len(uncovered), TOOL_LABEL))
    by_status = collections.Counter()
    for key in sorted(uncovered):
        hit = CLASSIFIED.get(key)
        if hit is not None:
            by_status[hit[0]] += 1
    unclassified = point_problems(agg, CLASSIFIED)
    for st, n in sorted(by_status.items()):
        print("    %-14s %d" % (st, n))
    for key in unclassified:
        print("    *** UNCLASSIFIED  %s line %d %s/%s"
              % (key[0], key[1], key[2].replace("v_", ""), key[3]))
        print("        ⛔ An uncovered point with no entry in `CLASSIFIED`.")
        print("           Wilson's ruling: a test that reaches it, or a")
        print("           WRITTEN reason it is unreachable. Add one.")
        rc = 1
    return rc


def check_stale(agg) -> int:
    """A classified point that is now COVERED must leave the table.

    ⛔ BOTH DIRECTIONS ARE FAILURES, for different reasons. An UNREACHABLE
    point that got covered means the written reason was FALSE -- the most
    important thing this gate can tell anyone, because the reason is the whole
    justification. An OWED point that got covered means the debt was PAID and
    the entry is now a stale claim that something is untested. ⚠ Without this
    the table would only ever grow, and a list that cannot shrink is a list
    nobody prunes.
    """
    rc = 0
    print()
    print("  --- stale entries: classified but now covered ---")
    # ⛔ TOOL_DIVERGENT IS EXEMPT FROM "COVERED", AND ONLY IT -- those points
    # are covered on one Verilator release and not another. ⛔⛔ BUT NOT FROM
    # "ABSENT": the first version skipped both, and a DRIFTED ANCHOR survived
    # in silence (the `rx_bit` guard moved an entry by +24, the point came
    # back absent, and CI -- where that arm reads uncovered -- went red on the
    # new line). The rules live in `stale_problems`, which the must-fire calls.
    for key, (st, _why) in sorted(CLASSIFIED.items()):
        c = agg.get(key)
        if st == TOOL_DIVERGENT and c is not None:
            print("    %-20s line %-5d %s/%-5s tool-divergent (count %s)"
                  % (key[0], key[1], key[2].replace("v_", ""), key[3], c))
    probs = stale_problems(agg, CLASSIFIED)
    stale = sum(1 for kind, _k, _c in probs if kind != "GONE")
    for kind, key, c in probs:
        rc = 1
        where = "%s line %d %s/%s" % (key[0], key[1],
                                       key[2].replace("v_", ""), key[3])
        if kind == "GONE":
            print("    *** ANCHOR IS GONE  %s" % where)
            print("        A tool-divergent entry may be COVERED, but it")
            print("        must still EXIST. Re-anchor it to the line the")
            print("        construct moved to.")
        elif kind == "ABSENT":
            print("    *** NOT IN THE DATA  %s" % where)
            print("        The point does not exist in the merged coverage.")
            print("        Either the line moved, or the sweep no longer")
            print("        builds the file -- a waiver for a point nothing")
            print("        measures is a waiver that can never be retired.")
        elif kind == "FALSE":
            print("    *** THE REASON WAS FALSE  %s (count %d)" % (where, c))
            print("        It was classified UNREACHABLE and a test")
            print("        reached it. The written reason is wrong and")
            print("        the mechanism behind it needs re-reading.")
        else:
            print("    *** DEBT PAID, ENTRY STALE  %s (count %d)" % (where, c))
            print("        Remove it: a stale OWED entry claims")
            print("        something is untested when it is tested.")
    if not stale:
        print("    none -- every classified point is still uncovered")
    return rc


def check_anchors() -> int:
    """Every classified anchor's line must still READ as the recorded text.

    ⛔⛔ THIS IS THE MECHANISED FORM OF "COPY, DO NOT RECALL". A coverage point
    is file-and-line, so an RTL edit above an anchor re-points it at a
    different construct and the gate's own reason text then describes the wrong
    statement -- which happened: the `rx_bit` guard shifted `pe_engine.v` by
    +24 and one entry was re-anchored to 965 (`l_live[pi] && want_fetch`,
    inside the lane loop) when the construct had moved to 966 (`hdr_done &&
    !prime_unp`, after it). Both lines existed and both were branch points, so
    nothing local objected; CI caught it as an UNCLASSIFIED point.

⭐ PRICED WITH A REAL SHIFT, not only a synthetic text swap: inserting ONE
    blank line into `pe_engine.v` makes this name every anchor, and the entry
    for 966 then reports `found: if (l_live[pi] && want_fetch(...))` -- which
    is EXACTLY the statement the mis-anchor had pointed at. The check
    reproduces the slip it was built for.

        ⚠ IT CANNOT CATCH EVERYTHING. If an edit moves an anchor onto a line whose
    text happens to be identical -- two `default: ;` arms, say -- the text
    matches and the anchor is still wrong. The `v_line`/`v_branch` kind and the
    arm name narrow it, and the coverage data itself is the backstop (a drifted
    anchor usually stops resolving at all). What this closes is the case where
    a human re-anchors from memory.
    """
    rc = 0
    print()
    print("  --- anchors still read as recorded ---")
    probs = anchor_problems(CLASSIFIED, ANCHOR_TEXT)
    for kind, f, l, expect, found in probs:
        rc = 1
        if kind == "NOTEXT":
            print("    *** NO RECORDED TEXT  %s line %d" % (f, l))
            print("        A classified anchor with no source text cannot be")
            print("        checked for drift. Add it to ANCHOR_TEXT.")
        elif kind == "ORPHAN":
            print("    *** TEXT FOR A POINT NOBODY CLASSIFIES  %s line %d"
                  % (f, l))
        elif kind == "MISSING":
            print("    *** %s is missing entirely (anchor line %d)" % (f, l))
        else:
            print("    *** ANCHOR MOVED  %s line %d" % (f, l))
            print("        expected: %s" % expect)
            print("        found   : %s" % found)
            print("        ⛔ Re-anchor by applying the MEASURED line shift, not by")
            print("           grepping for a statement you remember. Then update")
            print("           ANCHOR_TEXT and the entry's reason together.")
    ok = len(ANCHOR_TEXT) - sum(1 for p in probs if p[0] in ("MOVED", "MISSING"))
    if rc == 0:
        print("    %d anchors, every one reads as recorded" % ok)
    return rc


def reason_problems(classified):
    """-> dict of problem lists for a CLASSIFIED-shaped dict: cocotb (a
    COCOTB_ONLY entry naming no swept bench), short (< 60 chars), vague
    (boilerplate), unknown (status). THE ONE rule set: check_reasons() and
    its must-fire both call it (10-22 must-fire audit: the must-fire had
    re-typed the length test inline)."""
    BOILER = ("n/a", "todo", "tbd", "unreachable", "not reachable", "see above",
              "obvious", "by design", "")
    out = {"cocotb": [], "short": [], "vague": [], "unknown": []}
    for key, (st, why) in sorted(classified.items()):
        # ⛔ A COCOTB_ONLY entry must NAME the swept bench that will retire
        # it. Without that the status is a parking space, and the whole
        # reason it was ratified is that it is INTERIM.
        if st == COCOTB_ONLY and COCOTB_ONLY_NEEDS not in (why or ""):
            out["cocotb"].append(key)
        w = (why or "").strip()
        if len(w) < 60:
            out["short"].append((key, len(w)))
        if w.lower().rstrip(". ") in BOILER:
            out["vague"].append(key)
        if st not in (UNREACHABLE, OWED, DEAD_CONFIG, TOOL_DIVERGENT,
                      COCOTB_ONLY):
            out["unknown"].append((key, st))
    return out


def check_reasons() -> int:
    """The reasons themselves are checked, as the reset allowlist's are."""
    rc = 0
    print()
    print("  --- the reasons ---")
    p = reason_problems(CLASSIFIED)
    short, vague = p["short"], p["vague"]
    for key in p["cocotb"]:
        print("    *** %s line %d is COCOTB_ONLY but names no swept"
              % (key[0], key[1]))
        print("        stimulus (a `%s...` bench) that will retire it"
              % COCOTB_ONLY_NEEDS)
        rc = 1
    for key, st in p["unknown"]:
        print("    *** %s line %d has unknown status %r" % (key[0], key[1], st))
        rc = 1
    for key, n in short:
        print("    *** REASON TOO SHORT (%d chars)  %s line %d %s/%s"
              % (n, key[0], key[1], key[2].replace("v_", ""), key[3]))
        print("        A one-line reason is an assertion. What is wanted is")
        print("        the MECHANISM: why no stimulus can reach it, or which")
        print("        test would.")
        rc = 1
    for key in vague:
        print("    *** REASON IS BOILERPLATE  %s line %d" % (key[0], key[1]))
        rc = 1
    if not short and not vague:
        print("    %d entries, every reason substantive" % len(CLASSIFIED))
    return rc


def check_pinned_tool_quiet(label) -> int:
    """1 if `label` is not the pinned release. Shared by the gate and its
    must-fire so the two cannot drift apart.

    ⛔ TOKEN EQUALITY, NOT A PREFIX, and the must-fire is what forced it: the
    first version of this said `label.startswith(PINNED_TOOL)`, which accepts
    "Verilator 5.0531" -- a release that would emit its own point counts while
    reading as the pin.
    """
    want = PINNED_TOOL.split()
    got = label.split()
    if len(got) < 2 or len(want) < 2:
        return 1
    return 0 if (got[0] == want[0] and got[1] == want[1]) else 1


def check_pinned_tool(label) -> int:
    """The sweep must have been taken with the PINNED release.

    ⛔ RED, NOT A WARNING, and the difference matters: the toggle ceilings are
    exact point counts, so data from another release does not merely carry a
    caveat -- it makes every ceiling verdict in this run meaningless, in the
    direction that reads as good news. See PINNED_TOOL.
    """
    print()
    print("  --- the sweep's tool, against the pin ---")
    if label.startswith("Verilator (unrecorded"):
        print("    *** the tool is UNRECORDED, so it cannot be checked against")
        print("        the pin. Re-run test/coverage_sweep.sh, which writes")
        print("        sweep_env.txt beside the data.")
        return 1
    if check_pinned_tool_quiet(label):
        print("    *** %s produced this data; the pin is %s"
              % (label, PINNED_TOOL))
        print("        ⛔ The toggle ceilings are EXACT POINT COUNTS measured")
        print("           at the pin. On 5.032 every file reads 'improved --")
        print("           lower the ceiling', because that release emits about")
        print("           half the toggle points. Ratcheting to those numbers")
        print("           would freeze a wrong-tool count into the ratchet.")
        print("        ⇒ export PE_VERILATOR=<pinned verilator> and re-sweep.")
        return 1
    print("    %-44s ok (pin %s)" % (label, PINNED_TOOL))
    return 0


# ---------------------------------------------------------------------------
# ⭐⭐ THE POINT LIST BEHIND EACH LIMIT (Wilson 11-18). A limit is a COUNT, and a
# count cannot say WHICH points it allows: re-basing pe_engine.v's 960 on 11-18
# meant finding the 11-04 sweep on disk and diffing it name by name. So every
# limit is now stored WITH its point list, test/coverage_points/<file>.txt, and
# the gate diffs the measured uncovered points against it:
#   NEW    uncovered now, not in the list   -> red, named (a regression or
#          untested new logic -- the list says which)
#   PAID   in the list, covered (or gone)   -> red, named: remove it, the list
#          and the limit are set to the MEASURED value (Wilson 11-18), never
#          left with slack
#   COUNT  the list's size != the limit     -> red: the two are one record
# A point is `module signal[bit]:edge`, keyed by NAME, not line: a comment
# added above a register must not read as a regression. A name occurring more
# than once (generate copies) is matched by multiplicity.
# ⇒ Re-base: `python test/gate_coverage.py --write-points <file>` writes the
#   list from the current data; `--src-root DIR` maps lines to modules with
#   another checkout's source (the data's own tree).
# ---------------------------------------------------------------------------
POINTS_DIR = os.path.join(ROOT, "test", "coverage_points")


def points_path(fn):
    return os.path.join(POINTS_DIR, fn.replace("/", "__") + ".txt")


def _module_of_line(src_path):
    """[module name per line] (index 0 = line 1), from the `module X` lines."""
    mods, cur = [], "?"
    with open(src_path, encoding="utf-8", errors="replace") as fh:
        for ln in fh:
            m = re.match(r"\s*module\s+(\w+)", ln)
            if m:
                cur = m.group(1)
            mods.append(cur)
    return mods


def uncovered_points(agg, fn, src_root=None):
    """Counter of 'module point' for the uncovered toggle points of `fn`."""
    mods = _module_of_line(os.path.join(src_root or ROOT, fn))
    out = collections.Counter()
    for key, c in agg.items():
        if key[0] != fn or key[2] != "v_toggle" or c != 0:
            continue
        md = mods[key[1] - 1] if 0 < key[1] <= len(mods) else "?"
        out["%s %s" % (md, key[3])] += 1
    return out


def read_points(path):
    """Counter, or None when the file is absent. Lines: `<n> <module> <point>`."""
    if not os.path.isfile(path):
        return None
    out = collections.Counter()
    with open(path, encoding="utf-8") as fh:
        for ln in fh:
            ln = ln.strip()
            if not ln or ln.startswith("#"):
                continue
            n, rest = ln.split(" ", 1)
            out[rest] += int(n)
    return out


def write_points(path, cnt, header):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        for h in header:
            fh.write("# %s\n" % h)
        for k in sorted(cnt):
            fh.write("%d %s\n" % (cnt[k], k))


def point_list_problems(measured, stored, limit):
    """[(kind, point, n)]: NEW / PAID point by point, COUNT if list != limit."""
    probs = [("NEW", k, n) for k, n in sorted((measured - stored).items())]
    probs += [("PAID", k, n) for k, n in sorted((stored - measured).items())]
    if sum(stored.values()) != limit:
        probs.append(("COUNT", "list %d vs limit %d" % (sum(stored.values()), limit), 0))
    return probs


def check_toggle(agg) -> int:
    """Toggle coverage per file: the count against its limit, and the uncovered
    points against the limit's stored point list (Wilson 11-18)."""
    rc = 0
    print()
    print("  --- toggle, against the declared ceiling ---")
    unc = collections.Counter()
    tot = collections.Counter()
    for key, c in agg.items():
        if not subject(key) or key[2] != "v_toggle":
            continue
        tot[key[0]] += 1
        if c == 0:
            unc[key[0]] += 1
    print("    %-20s %7s %7s %8s %s" % ("file", "total", "uncov", "ceiling",
                                        "verdict"))
    for fn in sorted(tot):
        ceil = TOGGLE_CEILING.get(fn)
        u = unc[fn]
        if ceil is None:
            print("    %-20s %7d %7d %8s *** NO CEILING DECLARED"
                  % (fn, tot[fn], u, "-"))
            rc = 1
            continue
        if u > ceil:
            v = "*** ROSE by %d" % (u - ceil)
            rc = 1
        elif u < ceil:
            v = "improved by %d -- lower the ceiling" % (ceil - u)
        else:
            v = "ok"
        print("    %-20s %7d %7d %8d %s" % (fn, tot[fn], u, ceil, v))
    for fn in sorted(set(TOGGLE_CEILING) - set(tot)):
        print("    %-20s %7s %7s %8d *** NOT MEASURED"
              % (fn, "-", "-", TOGGLE_CEILING[fn]))
        print("        A ceiling for a file the sweep does not cover is a")
        print("        number that can never be checked.")
        rc = 1
    print()
    print("  --- toggle, against each limit's stored point list (Wilson 11-18) ---")
    for fn in sorted(TOGGLE_CEILING):
        if fn not in tot:
            continue
        stored = read_points(points_path(fn))
        if stored is None:
            print("    %-20s *** NO POINT LIST STORED (%s)"
                  % (fn, os.path.relpath(points_path(fn), ROOT)))
            print("        A limit without its list cannot say which points it allows.")
            rc = 1
            continue
        probs = point_list_problems(uncovered_points(agg, fn), stored, TOGGLE_CEILING[fn])
        if not probs:
            print("    %-20s ok (%d points, list == measured)" % (fn, sum(stored.values())))
            continue
        rc = 1
        kinds = collections.Counter(k for k, _p, _n in probs)
        print("    %-20s *** %s" % (fn, ", ".join("%s %d" % kv for kv in sorted(kinds.items()))))
        # ⛔ EVERY ROW IS PRINTED (12-02): the cov shard uploads no merged.dat, so this log is the
        # only place CI's measured list exists. CI 46855738363 printed 25 of pe_engine's 817 NEW
        # ("... and 792 more") and the list could not be re-recorded from it. stored + NEW - PAID
        # = the measured list, so a re-record needs every NEW and PAID row, not a sample.
        for kind in ("NEW", "PAID", "COUNT"):
            for p, n in [(p, n) for k, p, n in probs if k == kind]:
                print("        %-5s %s%s" % (kind, p, " x%d" % n if n > 1 else ""))
    return rc


# ---------------------------------------------------------------------------
# THE STRUCTURAL CHECKS BEHIND TWO `UNREACHABLE` REASONS.
# ⛔ A reason that says "all eight opcodes are handled" is a COUNT, and this
# project has a rule about counts: name the thing and check it, because the
# count still looks about right after a ninth is added.
# ---------------------------------------------------------------------------
def _encodings(src):
    """name -> (value, width) for every sized localparam constant.

    ⛔ v2 (Wilson 10-26): the opcodes are now `localparam [OP_W-1:0] OP_X =
    n;` -- a SYMBOLIC width and a plain value -- and this parser, which read
    only `[2:0] ... 3'dN`, found NONE of them and said "encodings=0": a check
    reading nothing, the hollow pattern. The width may be `N` or `NAME-1`
    (NAME a `localparam integer`), the value `W'dN` or `N`."""
    ints = {m.group(1): int(m.group(2)) for m in re.finditer(
        r"localparam\s+integer\s+([A-Za-z_]\w*)\s*=\s*(\d+)\s*[;,]", src)}
    out = {}
    for m in re.finditer(r"localparam\s*\[([^\]:]+):0\]\s*(.+?);", src, re.S):
        w = m.group(1).strip()
        if re.fullmatch(r"\d+", w):
            width = int(w) + 1
        else:
            mm = re.fullmatch(r"([A-Za-z_]\w*)\s*-\s*1", w)
            if not mm or mm.group(1) not in ints:
                continue
            width = ints[mm.group(1)]
        for a in re.finditer(r"([A-Za-z_][A-Za-z_0-9]*)\s*=\s*(?:\d+'d)?(\d+)\b",
                             m.group(2)):
            out[a.group(1)] = (int(a.group(2)), width)
    return out


def _load_guard():
    """(the BUILT_OPS set from project.v's mask, the loader's refusal present?)
    -- the third mechanism's evidence, read from the RTL (Wilson 10-26; a set,
    not a limit, since the v2 final batch, 11-19)."""
    with open(os.path.join(ROOT, "src", "project.v"), encoding="utf-8",
              errors="replace") as fh:
        pv = fh.read()
    present = ("~BUILT_OPS[uio_q1[7 -: OP_W_T]]" in pv
               and re.search(r"\bcfg_err_any\s*=.*\bbad_op\b", pv) is not None
               and re.search(r"\beng_run\s*=.*~bad_op\b", pv) is not None)
    mask = _built_ops_mask(pv)
    if mask is None:
        return None, present
    return {k for k in range(mask.bit_length()) if mask >> k & 1}, present


def _built_ops_mask(pv):
    """project.v's BUILT_OPS mask AT THE TOP'S EN_* DEFAULTS, or None.

    ⛔ WHY IT IS EVALUATED, NOT MATCHED AS ONE LITERAL. 81e1088 (the fallback
    ladder, 11-25) made the mask `32'h... & ~((EN_X != 0) ? 32'h0 : 32'h...)`
    per switch, so an EN_X = 0 build refuses that feature's opcodes at load. The
    old single-literal regex then read NO mask, and the opcode `default` waiver
    went false although nothing about it had changed. ⇒ The base literal and
    each switch term are parsed and the switch is read from project.v's own
    parameter default -- the build the sweep measures. ⚠ ANY term of another
    shape returns None (the waiver goes red), never a guessed mask."""
    bare = re.sub(r"//[^\n]*", "", pv)
    m = re.search(r"localparam\s+\[[^\]]+\]\s+BUILT_OPS\s*=\s*([^;]+);", bare)
    if not m:
        return None
    expr = " ".join(m.group(1).split())
    b = re.match(r"\d+'h([0-9a-fA-F_]+)", expr)
    if not b:
        return None
    mask = int(b.group(1).replace("_", ""), 16)
    rest = expr[b.end():]
    term = re.compile(r"\s*&\s*~\(\(\s*(EN_\w+)\s*!=\s*0\s*\)\s*\?\s*\d+'h0+\s*:"
                      r"\s*\d+'h([0-9a-fA-F_]+)\s*\)")
    while rest.strip():
        t = term.match(rest)
        if not t:
            return None
        d = re.search(r"\bparameter\s+integer\s+%s\s*=\s*(\d+)" % t.group(1), pv)
        if not d:
            return None
        if int(d.group(1)) == 0:
            mask &= ~int(t.group(2).replace("_", ""), 16)
        rest = rest[t.end():]
    return mask


def _case_arms(lines, default_line):
    """(selector, [arm labels]) for the `case` enclosing a `default:` line.

    ⛔ WHY THE LABELS ARE PARSED PER LINE AND SPLIT ON COMMAS. The first
    version of this check used one regex over the whole file and captured only
    the FIRST name of a multi-label arm, so `OP_LEVEL, OP_START, OP_STOP:` and
    `OP_ARM, OP_REARM:` read as two opcodes instead of five. It then declared
    this file's own `UNREACHABLE` reason false. ⚠ A structural check that is
    wrong in the alarming direction is still wrong, and it nearly bought a
    rewrite of a waiver that was correct.
    """
    di = default_line - 1
    indent = len(lines[di]) - len(lines[di].lstrip())
    sel, start = None, None
    for i in range(di - 1, -1, -1):
        m = re.match(r"^(\s*)case\s*\(\s*([A-Za-z_][\w]*)\s*\)", lines[i])
        if m and len(m.group(1)) < indent:
            sel, start = m.group(2), i
            break
    if sel is None:
        return None, []
    arms = []
    depth = 0
    for i in range(start + 1, len(lines)):
        ln = lines[i]
        if re.match(r"^\s*case\s*\(", ln):
            depth += 1
            continue
        if re.match(r"^\s*endcase", ln):
            if depth == 0:
                break
            depth -= 1
            continue
        if depth:
            continue
        m = re.match(r"^\s*([A-Za-z_][\w]*(?:\s*,\s*[A-Za-z_][\w]*)*)\s*:", ln)
        if m:
            for name in m.group(1).split(","):
                arms.append(name.strip())
    return sel, arms


def check_full_case() -> int:
    """The `default is unreachable` reasons, checked against the encodings.

    ⛔ THE CLAIM IS NOT "ALL THE NAMED STATES ARE HANDLED" -- that is a count,
    and a count still looks about right after a ninth encoding is added. The
    claim is that the arms cover the SELECTOR'S WHOLE SPACE: a 3-bit opcode
    with eight named arms leaves no value for the default. So the check
    resolves each arm label to its numeric encoding and compares the set
    against `{0 .. 2**width-1}`.
    """
    rc = 0
    print()
    print("  --- the `default is unreachable` reasons, checked structurally ---")
    path = os.path.join(ROOT, "src", "pe_engine.v")
    with open(path, encoding="utf-8", errors="replace") as fh:
        src = fh.read()
    lines = src.splitlines()
    enc = _encodings(src)
    bare = re.sub(r"//[^\n]*", "", re.sub(r"/\*.*?\*/", "", src, flags=re.S))
    # ⛔ THE SAME MEASURED SHIFT AS THE ANCHORS ABOVE. These are the three
    # `default` arms whose UNREACHABILITY rests on the case being FULL, and
    # they moved with the self-clocked arms: 1296 -> 1476, 1502 -> 1787,
    # 1701 -> 2079. ⚠ A stale number here degrades silently to "no enclosing
    # case found", which is why the gate says that out loud rather than
    # skipping the check. Ruling TF moved them again: 1810 -> 1971,
    # 2249 -> 2410, 2632 -> 2793 (the same text match as ANCHOR_TEXT), and
    # TF2-R again: 1971 -> 2033, 2410 -> 2475, 2793 -> 2858.
    # v2 step 2 (10-26): 2452 -> 2481, 2896 -> 2925, 3311 -> 3340 -- the same
    # +29 text match as ANCHOR_TEXT (each line read back: the `default:` arm)
    # 11-20: 3322 -> 3521, 3785 -> 4010, 4284 -> 4592 -- the git diff 747598d -> HEAD's
    # line map (the same re-key as every key above; each read back: `default`)
    # 11-24: 3521 -> 4082, 4010 -> 4598, 4592 -> 5195 -- the ce706a6 -> HEAD line map
    # (slot buffer pieces 2-4 + the park fix), the same re-key as every key above
    # 11-24 (the stale-tag clears): 4082 -> 4097, 4598 -> 4613, 5195 -> 5219, HEAD -> tree map
    # 11-24 (V2E1, 07a1150): 4097 -> 4122, 4613 -> 4638, 5219 -> 5244; then 87e5d08 + the
    # 11-24 CAPKEEP / TMO_TAG_KEEP arms (9df5157 -> tree map)
    # 12-03 (BLKSEQ, ebfa21e: `pl_i` a module wire): 4405 -> 4406, 4954 -> 4955, 5637 -> 5638 --
    # lines 3869-4391 +2, after 4392 +1, the same re-key as every key above
    # 12-03 (V2E6, the l_lpw clear): 4406 -> 4411, 4955 -> 4960, 5638 -> 5646 -- the git diff -U0
    # line map (after 205 +1, after 1135 +5, after 5506 +8, after 5858 +15); every key, ANCHOR_TEXT
    # key and the monitors' "fire arm at line" reasons by the same map (each read back by the gate)
    # 12-03 (N2, the `!l_ckpark` SOF guard): no case-waiver line moves (all three sit above it) --
    # the git diff -U0 line map is after 5943 +8, after 5944 +3, after 5952 +1, after 5953 +3; the
    # two guarded `if`s go to the default build's active line (5944 -> 5954, 5953 -> 5967). Keys
    # moved: 5972 -> 5987 (CLASSIFIED + ANCHOR_TEXT); no reason string cites a moved line
    # 12-06 (the CRC unit, opcode 15, a1/crc): 4427 -> 4619, 4976 -> 5170, 5662 -> 5869, and all 121
    # keyed anchors (pe_engine.v and project.v) by the exact difflib line map from c77d2f2 (every
    # recorded text re-read on its new line); model/reanchor.py stopped on its global-shift
    # heuristic (several shifts in one edit, and project.v's +2 under pe_engine's median), so the
    # map replaced it. Reason prose that cites line numbers was not rewritten (already older).
    # The CRC block's own branch points were read by the 12-07 sweep (a5bddb1): covered, or classified.
    # 12-29 (V2E7, the FT timeout's scan guard): 4619 -> 4629, 5170 -> 5180, 5869 -> 5879 --
    # the git diff -U0 line map of f0e2284d -> tree is after 1549 +3, after 1550 +4, after 3712 +10
    # (2179 and 3961-3963 edited in place). Every pe_engine.v key and ANCHOR_TEXT key moved by that
    # map and each recorded text read back on its new line; no entry added, dropped or reclassified.
    # Reason prose that cites line numbers was not rewritten. NOT re-swept: the sweep is a later run.
    # 12-29 (V2E8, the backstop's PC+2 width): 5879 -> 5885 (4629, 5180 above the edit) -- the same
    # map, V2E7's tree -> V2E8's: after 5222 +2, after 5225 +3, after 5226 +6. Same rules as above.
    # 12-29 (simulation-only monitors, the planted M_FT_TMO_WIDE): 4629, 5180, 5885 -> 4636, 5187, 5892 -- the same map,
    # V2E8's tree -> this one. Same rules as above.
    for line in (4636, 5187, 5892):
        sel, arms = _case_arms(lines, line)
        if sel is None:
            print("    line %-5d *** no enclosing `case` found -- the waiver's"
                  % line)
            print("              mechanism no longer describes the code")
            rc = 1
            continue
        vals, widths, unknown = set(), set(), []
        for a in arms:
            if a == "default":
                continue
            if a in enc:
                vals.add(enc[a][0])
                widths.add(enc[a][1])
            else:
                unknown.append(a)
        width = max(widths) if widths else None
        space = (1 << width) if width else None
        full = space is not None and vals == set(range(space))
        # ⛔⛔ TWO DIFFERENT MECHANISMS MAKE A `default` UNREACHABLE, and
        # testing only the first declared this file's own correct reasons
        # false. `a_op` is a 3-bit field with all EIGHT values named, so no
        # input reaches the default. `st` is 2 bits with THREE states and
        # `pst` 3 bits with FOUR: their unnamed encodings exist, and what
        # makes the default unreachable is that NOTHING EVER ASSIGNS ONE.
        # ⇒ So the second mechanism is checked on its own terms: every
        # assignment to the selector must write a named encoding. ⚠ This is
        # reachability FROM RESET and nothing more -- a corrupted flop still
        # lands in the default, which is why the arm stays in the RTL and why
        # `gate_reset_audit` underwriting the selector's reset matters.
        # ⚠ COMMENTS STRIPPED FIRST. `[^;]+` ran past `st <= ST_IDLE;`'s
        # trailing `//` comment and on to the next semicolon, so the RHS came
        # back as the comment prose and read as an unnamed encoding.
        assigns = re.findall(r"\b%s\s*<=\s*([^;]+);" % re.escape(sel), bare)
        bad_assign = []
        for rhs in assigns:
            r = rhs.strip()
            if r in enc and enc[r][0] in vals:
                continue
            bad_assign.append(r)
        closed = not bad_assign and bool(assigns)
        # ⭐ THE THIRD MECHANISM (Wilson 10-26): the opcode is 5 bits on v2 and
        # only the BUILT opcodes have arms -- the rest cannot reach the
        # default because the LOADER refuses any image holding one (project.v
        # `bad_op`: CONFIG_ERR, the engine never starts). It holds only if the
        # named arms are EXACTLY the BUILT_OPS set, project.v's BUILT_OPS is
        # pe_isa's, and the refusal is really in the RTL; its must-fires
        # (opcode 8 in the first and the last word) live in gate_v2_equiv.
        guarded = False
        if not (full or closed) and sel == "a_op":
            import pe_isa
            nb, present = _load_guard()
            guarded = (present and nb == set(pe_isa.BUILT_OPS)
                       and vals == nb)
        ok = full or closed or guarded
        how = ("every encoding named" if full
               else "every assignment writes a named arm" if closed
               else "every BUILT opcode named; the rest refused at load"
               if guarded else "NEITHER")
        print("    line %-5d sel=%-6s arms=%-2d encodings=%-2d space=%-4s "
              "assigns=%-2d %s"
              % (line, sel, len(arms), len(vals), space if space else "?",
                 len(assigns), ("%s  ok" % how) if ok else "*** %s" % how))
        if unknown:
            print("              arms with no sized localparam: %s"
                  % ", ".join(sorted(set(unknown))))
        if not ok:
            for r in sorted(set(bad_assign))[:6]:
                print("              assigns `%s`, which is not a named arm"
                      % r[:60])
            print("        ⛔ The `default` waiver for this case claims it")
            print("           cannot be reached. Neither mechanism holds: the")
            print("           arms do not cover the selector's space AND an")
            print("           assignment can write a value no arm names. The")
            print("           written reason is false.")
            rc = 1
    return rc


def check_h_idle_clears() -> int:
    """The 1110 waiver's mechanism: every entry to H_IDLE clears `hdr_done`."""
    print()
    print("  --- the H_IDLE waiver's mechanism ---")
    path = os.path.join(ROOT, "src", "pe_engine.v")
    with open(path, encoding="utf-8", errors="replace") as fh:
        lines = fh.read().splitlines()
    sites = [i + 1 for i, l in enumerate(lines)
             if re.search(r"hst\s*<=\s*H_IDLE", l)]
    rc = 0
    for ln in sites:
        near = "\n".join(lines[max(0, ln - 6):ln + 6])
        ok = re.search(r"hdr_done\s*<=\s*1'b0", near) is not None
        print("    hst <= H_IDLE at line %-5d %s"
              % (ln, "clears hdr_done nearby  ok" if ok
                 else "*** NO hdr_done clear within 6 lines"))
        if not ok:
            rc = 1
    if not sites:
        print("    *** no `hst <= H_IDLE` found at all -- the waiver's")
        print("        mechanism has been restructured and its reason no")
        print("        longer describes the code.")
        rc = 1
    return rc


def check_whv_ready(text=None) -> int:
    """The `if (w_hv)` waiver's mechanism (11-15; CLASSIFIED's ST_IDLE else entry): a dispatch winner always has a valid head.
    Three facts, read from the source: `ready` carries the head-valid term, `hv` is the same
    term, and `w_hv` is the winner's one-hot AND `hv`. `text`: a planted source (must-fire)."""
    print()
    print("  --- the `if (w_hv)` waiver's mechanism (a winner's head is valid) ---")
    if text is None:
        with open(os.path.join(ROOT, "src", "pe_engine.v"), encoding="utf-8",
                  errors="replace") as fh:
            text = fh.read()
    # the shipped (non-mutant) branch of the `ready` assign: after the M_GLOBAL_STALL `else
    # (11-19: the head-valid readiness is `ready_hd`; `ready` = ready_hd & the event-flag
    # ENABLE, which can only NARROW it, so a winner's head is still valid)
    m = re.search(r"`ifdef\s+M_GLOBAL_STALL\s+assign ready_hd\[gi\]\s*=\s*rdy_rel\[gi\];\s*"
                  r"`else\s+assign ready_hd\[gi\]\s*=\s*(.+?);\s*`endif", text, re.S)
    facts = [
        ("ready_hd = rdy_rel & l_actv[hix] (shipped build)",
         m is not None and re.fullmatch(r"rdy_rel\[gi\]\s*&\s*l_actv\[hix\[gi\]\]",
                                         m.group(1).strip()) is not None),
        ("ready = ready_hd & fl_ok (shipped build)",
         re.search(r"`else\s+assign ready\[gi\]\s*=\s*ready_hd\[gi\]\s*&\s*fl_ok\[gi\];", text)
         is not None),
        ("hv = l_actv[hix]",
         re.search(r"assign hv\[gi\]\s*=\s*l_actv\[hix\[gi\]\];", text) is not None),
        ("w_hv = OR(winner_oh & hv)",
         re.search(r"w_hv\s*=\s*w_hv\s*\|\s*\(winner_oh\[wk\]\s*&\s*hv\[wk\]\);", text)
         is not None),
    ]
    rc = 0
    for label, ok in facts:
        print("    %-48s %s" % (label, "ok" if ok else "*** NOT FOUND -- the waiver no "
                                 "longer describes the code"))
        rc |= 0 if ok else 1
    return rc


#: ⭐ 11-29 (Wilson): TOGGLE POINTS UNREACHABLE BY A PROVEN CAPACITY BOUND. The acc split (b1)
#: left these 8 dark: before it they toggled only because the shared `acc` register's other users
#: wrote them. Each is the top bit of a per-pass counter in pe_pit_s12 whose peak a capture cannot
#: reach. THE BOUND (design note: v2_pit_s12_acc_split, "The 8 UNREACHABLE toggle points"):
#:   F1 (SBY): a coded capture record costs at least 10 + floor(log2 interval) bits, for every k.
#:   F2 (SBY k-induction, pe_pit_s0 + pe_pit_s12): per pass every counter <= N, the wire's intervals
#:     walked, at most one +1 each; levels alternate, so the idle-level loads are <= (N + 1) / 2.
#:   Count (exhaustive): 16 raw 24-bit records, the k field, coded records per F1, and stage 0's
#:     rate floor (at most (N - 1) / 2 intervals under the floor, or the bus is refused before
#:     s12 runs) fit N <= 250 in CAP_BITS. So H and BODY / FR <= 250 (bit 8 needs 256) and
#:     HI <= 125 (bit 7 needs 128). Must-fire: HI counting every hit reaches 228 in sim and toggles
#:     acc_bk[16]; F2 fails on it.
#: ⛔ THE BOUND HOLDS ONLY FOR THE PINNED SOURCE BELOW. check_capacity_bound turns all 8 entries
#: red if any pin no longer matches. BREAK POINTS (the same count): CAP_BITS 3200 -> N 261,
#: HI 131 (bit 7 reachable); a floor of 4 -> N 260, HI 130. Margins today: 6 on H / BODY, 3 on HI.
# ---- the fallback ladder's switch-off arms (81e1088, 11-25): DEAD_CONFIG ----
# ⛔⛔ NOT UNREACHABLE. EN_SLOTBUF / EN_SYMGEN / EN_FLAGS / EN_DS default to 1 in
# src/project.v AND src/pe_engine.v, the top passes all four through, and no bench
# overrides them -- so the sweep builds only the design as committed and these
# arms are constant-false IN IT. ⚠ But a chip harden CAN select a 0
# (.github/actions/harden-setup's `en:` input, e.g. EN_FLAGS=0), and in that
# build the arm is the one that runs. "No swept build selects it" is exactly
# DEAD_CONFIG's definition. ⭐ RULED (c), Wilson 11-29: the switches stay (the
# fallback ladder, EN_PIT with them) and no EN_X = 0 sweep is run before the
# finished-RTL gate decides. If that gate ships a switch-off configuration, it
# becomes the swept build: its coverage is paid then, and the branches it leaves
# unused become ITS DEAD_CONFIG. ⚠ EN_PIT has NO branch points today (it only
# ANDs into sniff and the PIT store writes), so it has no entry here -- only its
# default pin. A future `if` / `?:` on it surfaces as UNCLASSIFIED and lands here.
# ⭐ Held by check_fallback_defaults(): a default that is no longer 1, or a lost
# pass-through, turns all five red.
_FB_WHY = ("DEAD_CONFIG, not UNREACHABLE: %s defaults to 1 in src/project.v and src/pe_engine.v, the top "
           "passes it through and no swept bench overrides it, so the coverage sweep builds only the "
           "design as committed, where this arm is constant-false. A chip harden built with %s = 0 "
           "(harden-setup's en input) runs it: %s. Ruled (c), Wilson 11-29: the switches stay; if the "
           "finished-RTL gate ships an %s = 0 configuration, that becomes the swept build, its "
           "coverage is paid then and its unused branches become its DEAD_CONFIG. Pinned by "
           "check_fallback_defaults.")
FALLBACK_POINTS = {
    ('src/pe_engine.v', 3474, 'v_branch', 'cond_else'): ("EN_SYMGEN",
        "the symbol generator's outputs tied to 0 (SER / SYMDEF are also refused at load)"),
    ('src/pe_engine.v', 5638, 'v_branch', 'if'): ("EN_WIN",
        'a WIN raises config_err and the lane stops (the loader also refuses WIN -- opcode 24 leaves BUILT_OPS -- so it is the second guard)'),
    ('src/pe_engine.v', 6037, 'v_branch', 'else'): ("EN_WIN",
        "the window counter's shared prescaler `win_pre` holds still (nothing reads it: every WIN is refused)"),
    ('src/pe_engine.v', 5192, 'v_branch', 'if'): ("EN_SLOTBUF",
        "an ARM with FALLTHROUGH (mod bit 1) raises config_err and the lane stops"),
    ('src/pe_engine.v', 5611, 'v_branch', 'if'): ("EN_FLAGS",
        "a POST raises config_err and the lane stops (the loader also refuses POST, so it is the second guard)"),
    ('src/pe_engine.v', 5620, 'v_branch', 'if'): ("EN_FLAGS",
        "a WAIT raises config_err and the lane stops (the loader also refuses WAIT, so it is the second guard)"),
    ('src/pe_engine.v', 4264, 'v_branch', 'else'): ("EN_CRC",
        "the CRC unit's registers hold their reset values (nothing reaches it: every CRC word is refused, and the loader refuses opcode 15 -- it leaves BUILT_OPS)"),
    ('src/pe_engine.v', 5628, 'v_branch', 'if'): ("EN_FLAGS",
        "an OBSERVE raises config_err and the lane stops (the loader also refuses OBSERVE, so it is the second guard)"),
}
for _k, (_sw, _what) in FALLBACK_POINTS.items():
    CLASSIFIED[_k] = (DEAD_CONFIG, _FB_WHY % (_sw, _sw, _what, _sw))
ANCHOR_TEXT.update({
    ('src/pe_engine.v', 5638): 'OP_WIN: if (EN_WIN == 0) begin',
    ('src/pe_engine.v', 6037): "if (EN_WIN != 0) win_pre <= win_pre + 12'd1;",
    ('src/pe_engine.v', 3474): "assign {sg_pa, sg_pb, sg_busy, sg_ovr} = (EN_SYMGEN != 0) ? {sg_pa_g, sg_pb_g, sg_busy_g, sg_ovr_g}",
    ('src/pe_engine.v', 5192): "if ((EN_SLOTBUF == 0) && (a_op == OP_ARM) && a_mod[1]) begin",
    ('src/pe_engine.v', 5611): "OP_FLAG_SET: if (EN_FLAGS == 0) begin",
    ('src/pe_engine.v', 5620): "OP_FLAG_WAIT: if (EN_FLAGS == 0) begin   // consumed at its pick (ST_IDLE)",
    ('src/pe_engine.v', 5628): "OP_OBSERVE: if (EN_FLAGS == 0) begin",
    ('src/pe_engine.v', 4264): "if (EN_CRC != 0) begin",
})
FALLBACK_SWITCHES = ("EN_SLOTBUF", "EN_SYMGEN", "EN_FLAGS", "EN_DS", "EN_WIN", "EN_CRC")
#: the top-only rung (Wilson 11-27, joined to the classification 11-29): declared in
#: src/project.v alone and not passed to pe_engine
FALLBACK_TOP_ONLY = ("EN_PIT", "EN_PITW")   # 12-10: EN_PITW (v2.1, the width class)
FALLBACK_PASS = ".EN_SLOTBUF(EN_SLOTBUF), .EN_SYMGEN(EN_SYMGEN), .EN_FLAGS(EN_FLAGS), .EN_DS(EN_DS),"
#: 12-01: EN_WIN (the window counter) joins the ladder; it is passed on its own line
#: 12-06: EN_CRC (the CRC unit, opcode 15) joins it, on the same line
FALLBACK_PASS_MORE = (".EN_WIN(EN_WIN),", ".EN_CRC(EN_CRC),")


def _fallback_problems(texts=None):
    """[problem] for the fallback premise; `texts` = {path: source} replaces the
    files (the must-fires). Quiet: check_fallback_defaults prints."""
    src = {}
    for f in ("src/project.v", "src/pe_engine.v"):
        if texts and f in texts:
            src[f] = texts[f]
        else:
            with open(os.path.join(ROOT, f), encoding="utf-8", errors="replace") as fh:
                src[f] = fh.read()
    bad = []
    for f, s in sorted(src.items()):
        code = re.sub(r"//[^\n]*", "", s)
        for sw in FALLBACK_SWITCHES:
            got = re.findall(r"\bparameter\s+integer\s+%s\s*=\s*(\d+)" % sw, code)
            if got != ["1"]:
                bad.append("%s: %s declared %s" % (f, sw, got or "nowhere"))
        if f == "src/project.v":
            for sw in FALLBACK_TOP_ONLY:
                got = re.findall(r"\bparameter\s+integer\s+%s\s*=\s*(\d+)" % sw, code)
                if got != ["1"]:
                    bad.append("%s: %s declared %s" % (f, sw, got or "nowhere"))
    if FALLBACK_PASS not in src["src/project.v"]:
        bad.append("src/project.v: the pass-through to pe_engine is not as recorded")
    for _p in FALLBACK_PASS_MORE:
        if _p not in src["src/project.v"]:
            bad.append("src/project.v: the pass-through %s to pe_engine is missing" % _p)
    return bad


def check_fallback_defaults(texts=None) -> int:
    """The DEAD_CONFIG fallback entries' premise: every switch defaults to 1 in
    both files (exactly one declaration each) and the top passes all four on."""
    print()
    print("  --- the fallback ladder's switch-off arms (DEAD_CONFIG, 81e1088) ---")
    bad = _fallback_problems(texts)
    if bad:
        for b in bad:
            print("    *** %s" % b)
        print("    *** ALL %d FALLBACK ENTRIES ARE STALE: the swept build is no longer"
              % len(FALLBACK_POINTS))
        print("        the one their reasons describe. Re-read each arm.")
        return 1
    print("    %d points, %d switches: every default is 1 in both files, passed through"
          % (len(FALLBACK_POINTS), len(FALLBACK_SWITCHES) + len(FALLBACK_TOP_ONLY)))
    return 0


_CAP_WHY = ("the counter is per pass and its peak, bounded by the capture's interval count under "
            "CAP_BITS and stage 0's rate floor (F1, F2 and the exhaustive count), stays below this bit")
#: 12-11: 8 -> 2 entries. v2.1's width class drives acc_bk[16], acc_bk[17] and acc_s2[8] (the passes'
#: band sums and counts reuse those registers), so CI 48752365673 measured them covered: those six
#: entries are removed as paid. acc_bk[26] (H, bank-pass hits bit 8) stays unreached, its bound unchanged.
CAPACITY_BOUND_POINTS = {
    "pe_pit_s12 acc_bk[26]:0->1": "H (bank-pass hits) bit 8: H <= 250; " + _CAP_WHY,
    "pe_pit_s12 acc_bk[26]:1->0": "H (bank-pass hits) bit 8: H <= 250; " + _CAP_WHY,
}
#: (file, what it pins, the exact source text, which must occur exactly once). P_FIRST is NOT
#: pinned: once F2 bounds every counter by N, the bound no longer uses the hit rule.
CAPACITY_PINS = [
    ("src/project.v", "CAP_BITS = 3072 (the capture's bit budget)",
     "localparam integer CAP_BASE = 128, CAP_BITS = 384 * 8;"),
    ("src/project.v", "the capture limit is CAP_BITS",
     "localparam [16:0] CAP_LIM = CAP_BITS;"),
    ("src/project.v", "stage 0's rate floor = 8 (the RTL refuses the bus below it)",
     "localparam [TW-1:0] RATE_FLOOR      = 25'd8;   // S0_RATE_FLOOR"),
    ("model/pit_golden.py", "the golden's rate floor = 8",
     "S0_RATE_FLOOR = 8"),
    ("src/project.v", "records 0..15 are raw", "wire        rawr  = (n < 16'd16);"),
    ("src/project.v", "the k field precedes record 16", "wire        kpre  = (n == 16'd16);"),
    ("src/project.v", "the k field is 4 bits", "wire [6:0]  l_all = kpre ? l_rec + 7'd4 : l_rec;"),
    # the record-length expression, verbatim as F1 proves it (raw = 24 bits, escape = 40)
    ("src/project.v", "F1: ke", "wire [4:0]  ke    = {1'b0, k};"),
    # v2.1 (12-10): the coder codes tiv, the stored interval in ticks (= tcnt at prescale 0). F1 is a bound
    # on the STORED value x, so it holds unchanged; tiv is tcnt shifted only under M_PIT_PRE_AFTER_SAT.
    ("src/project.v", "F1: q", "wire [CW-1:0] q   = tiv >> ke;"),
    ("src/project.v", "F1: the stored interval is tcnt (ticks)", "wire [CW-1:0] tiv  = tcnt;"),
    ("src/project.v", "F1: esc", "wire        esc   = (q >= 16'd16);"),
    ("src/project.v", "F1: l_gr", "wire [6:0]  l_gr  = {2'b0, q[4:0]} + 7'd1 + {2'b0, ke} + 7'd8;"),
    ("src/project.v", "F1: l_rec (raw 24, escape 40)", "wire [6:0]  l_rec = rawr ? 7'd24 : esc ? 7'd40 : l_gr;"),
]


def check_capacity_bound(agg, texts=None) -> int:
    """The 8 capacity-bound UNREACHABLE toggle points: every pin still matches, every point is
    still uncovered, every reason substantive. `texts`: {file: planted source} (must-fire)."""
    print()
    print("  --- toggle points UNREACHABLE by the capacity bound (Wilson 11-29) ---")
    rc = 0
    bad = []
    for fn, what, line in CAPACITY_PINS:
        if texts is not None and fn in texts:
            src = texts[fn]
        else:
            with open(os.path.join(ROOT, fn), encoding="utf-8", errors="replace") as fh:
                src = fh.read()
        # code text only: a trailing `//` comment may change without changing the bound
        n = sum(1 for ln in src.splitlines() if ln.split("//")[0].strip() == line.split("//")[0].strip())
        ok = n == 1
        print("    pin %-58s %s" % (what, "ok" if ok else "*** CHANGED (%d exact copies)" % n))
        if not ok:
            bad.append(what)
    if bad:
        print("    *** THE BOUND NO LONGER DESCRIBES THE SOURCE -- ALL %d ENTRIES ARE STALE:"
              % len(CAPACITY_BOUND_POINTS))
        for p in sorted(CAPACITY_BOUND_POINTS):
            print("        RED  %s" % p)
        print("        Re-derive (F1, F2, the count) before keeping them. Break points: CAP_BITS")
        print("        3200 -> HI 131, a floor of 4 -> HI 130.")
        rc = 1
    if agg is not None:
        unc = uncovered_points(agg, "src/project.v")
        for p in sorted(CAPACITY_BOUND_POINTS):
            if unc.get(p, 0) == 0:
                print("    *** THE REASON WAS FALSE: %s is covered (or gone) in this data" % p)
                rc = 1
    for p, why in sorted(CAPACITY_BOUND_POINTS.items()):
        if len(why) < 60:
            print("    *** REASON TOO SHORT  %s" % p)
            rc = 1
    if rc == 0:
        print("    %d points, %d pins, every pin matches and every point is still dark"
              % (len(CAPACITY_BOUND_POINTS), len(CAPACITY_PINS)))
    return rc


#: ⭐ V21-8 (12-12): TOGGLE POINTS THAT ARE CONSTANT IN THE SHIPPED TEXT (43). Each reason is a fact of one
#: pinned source line: a bit the expression can never set (or a constant that never falls). A pin that no
#: longer reads as recorded turns every entry red -- re-derive before keeping them.
_TINC_WHY = ("tinc = {0, tick}: bits 1..15 are the constant 0 in the shipped build (the counted-cycles form, "
             "1 every cycle, is M_PIT_PRE_AFTER_SAT's plant only, never a swept build)")
_EVEN_WHY = ("p16 = 18 x = {x, 4'd0} + {x, 1'b0}: both terms have bit 0 = 0, so bit 0 of the band divisor is "
             "always 0 (the must-fire M_S12_PW_C16's 16 x form is even too)")
_PWMIN_WHY = ("pw_min = max(2, pw_c[8:4]): pw_c is 9 bits, so pw_c[8:4] <= 31 and pw_min < 32 -- bits 5..8 "
              "are always 0")
STRUCTURAL_POINTS = {}
for _i in range(1, 16):
    for _e in ("0->1", "1->0"):
        STRUCTURAL_POINTS["pe_pit tinc[%d]:%s" % (_i, _e)] = _TINC_WHY
for _s in ("pw_18a", "pw_18b"):
    for _e in ("0->1", "1->0"):
        STRUCTURAL_POINTS["pe_pit_s12 %s[0]:%s" % (_s, _e)] = _EVEN_WHY
for _i in range(5, 9):
    for _e in ("0->1", "1->0"):
        STRUCTURAL_POINTS["pe_pit_s12 pw_min[%d]:%s" % (_i, _e)] = _PWMIN_WHY
STRUCTURAL_POINTS["pe_pit_s12 pw_on:1->0"] = (
    "pw_on = (PW != 0): a constant of the parameter; every swept build has PW = 1 (EN_PITW = 1), so it is 1 "
    "from the first cycle and never falls")
#: (file, what it pins, the exact code text, which must occur exactly once)
STRUCTURAL_PINS = [
    ("src/project.v", "tinc = {0, tick} (shipped)", "wire [CW-1:0] tinc = {{(CW-1){1'b0}}, tick};"),
    ("src/project.v", "pw_18a = 16a + 2a", "wire [20:0] pw_18a  = {1'b0, `PW_A, 4'd0} + {4'd0, `PW_A, 1'b0};"),
    ("src/project.v", "pw_18b = 16b + 2b", "wire [20:0] pw_18b  = {1'b0, `PW_B, 4'd0} + {4'd0, `PW_B, 1'b0};"),
    ("src/project.v", "pw_on = (PW != 0)", "wire        pw_on   = (PW != 0);"),
    ("src/project.v", "pw_min = max(2, pw_c[8:4])", "wire [8:0]  pw_min  = (pw_c[8:4] < 5'd2) ? 9'd2 : {4'd0, pw_c[8:4]};"),
]


def check_structural(agg, texts=None) -> int:
    """V21-8's structural toggle points: every pin still matches, every point is still uncovered,
    every reason substantive. `texts`: {file: planted source} (must-fire)."""
    print()
    print("  --- toggle points CONSTANT in the shipped text (V21-8, 12-12) ---")
    rc, bad = 0, []
    for fn, what, line in STRUCTURAL_PINS:
        if texts is not None and fn in texts:
            src = texts[fn]
        else:
            with open(os.path.join(ROOT, fn), encoding="utf-8", errors="replace") as fh:
                src = fh.read()
        n = sum(1 for ln in src.splitlines() if ln.split("//")[0].strip() == line.split("//")[0].strip())
        ok = n == 1
        print("    pin %-58s %s" % (what, "ok" if ok else "*** CHANGED (%d exact copies)" % n))
        if not ok:
            bad.append(what)
    if bad:
        print("    *** A PINNED LINE NO LONGER READS AS RECORDED -- ALL %d ENTRIES ARE STALE"
              % len(STRUCTURAL_POINTS))
        rc = 1
    if agg is not None:
        unc = uncovered_points(agg, "src/project.v")
        for p in sorted(STRUCTURAL_POINTS):
            if unc.get(p, 0) == 0:
                print("    *** THE REASON WAS FALSE: %s is covered (or gone) in this data" % p)
                rc = 1
    for p, why in sorted(STRUCTURAL_POINTS.items()):
        if len(why) < 60:
            print("    *** REASON TOO SHORT  %s" % p)
            rc = 1
    if rc == 0:
        print("    %d points, %d pins, every pin matches and every point is still dark"
              % (len(STRUCTURAL_POINTS), len(STRUCTURAL_PINS)))
    return rc


#: ⭐ VER-3 (12-08): THE DIVIDER'S TOP BITS, UNREACHABLE BY A PROVEN BOUND. pe_pit_s12's shared divider
#: (stages 1-2 only, b2-i) is 29 / 23 bits; its top bits went dark at b2-i (11-30), when stage 3's
#: scratch left it. 78 points were dark; 54 are reachable and are swept by run_pit_s12's s12_phat_top
#: (the divisor p16 past 2^18), s12_p16_mid (p16 bits 14..16) and s12_sm_top (the divisor SM past
#: 2^20). These 24 cannot be reached (22 by D1-D3, dv_r[20] by D4):
#:   D1 (the writers): dv_d is loaded at exactly 4 sites, plus reset: {8'd0, p} / {4'd0, p16} (the walk),
#:      {8'd0, min(p, bp)} (S_RIVAL), acc_bk[74:52] = SM (S_RB, S_REF2). p <= 16207 (the bank's last P:
#:      P_FIRST 4, P_LAST 16384, step max(1, p >> 5)); p16 is 19 bits. So only SM can pass 2^19.
#:      v2.1 (12-10), the width class: two more loads, S_PW1 / S_PW2's band means, divide by a band
#:      count {14'd0, c} < 2^9 (c <= n < 2^9); the walk's band divides use p16 = 18a / 18b, 19 bits by
#:      the register (and < 466,002 when used: a, b < PW_BMAX 25,890). D1 holds as stated; D4's "every
#:      other divisor is < 2^19" holds (the PW divides' remainders are < 2^9).
#:   D2 (the bound on SM): every hit has m <= x / 4 + 1 / 8 (|x - m p| <= p >> 3 with p >= 4 -- p 4..7
#:      hit exactly, so P_hat >= 4 and p16 >= 64 at refine 2 too) and x <= 0xFFFE (OVF intervals are
#:      dropped before the bank and refine 2). With F1 (a coded record costs >= 10 + floor(log2 x)
#:      bits for every k) and CAP_BITS 3072 (15 raw intervals of 24 bits, the k field), the exhaustive
#:      knapsack gives SM <= 1,998,726 < 2^21 (margin 98,426). Break point: CAP_BITS ~3328 (3200 holds).
#:   D3 (the divider): dv_r is cleared at every load and stays < dv_d (restoring; dv_try's borrow is
#:      exact because dv_d < 2^23), so dv_r < 2^21. err_c = rnd ? dv_d - dv_r : dv_r <= dv_d / 2 < 2^20,
#:      and err is err_c registered.
#:   D4 (dv_r[20], the remainder bound, 12-08): dv_r >= 2^19 only in the two SM divides (every other
#:      divisor is < 2^19). There D = 16 SI + floor(SM / 2) and each partial remainder is
#:      floor(D / 2^s) mod SM <= SM * frac(Q / 2^s), Q = D / SM. The hits are judged against
#:      A = 16 bp (RB, dv_d = bp) or A = p16 (REF2): |16 x - m A| * 8 <= A, so 16 SI = A SM + E with
#:      |E| <= hits * A / 8 and Q = A + 1/2 + eta, |eta| <= (|E| + 1) / SM. REF1's p16 is 16 bp exactly
#:      for bp <= 7 (8 err <= bp forces err 0) and >= 112 for bp 8 (E >= -SM), >= 128 for bp >= 9; at
#:      A >= 122 SM's own knapsack (m <= 16 x / A + 1/8) stays <= 2^20. Over A in {64, 80, 96} and
#:      112..121 the worst is A 119: remainder < 1,008,298, margin 40,278 under 2^20. Break point:
#:      CAP_BITS 3200 (tighter than D2's 3328). Covered by s12_sm_top: dv_r[19]; s12_p16_mid:
#:      dv_d[14..16] (p16 120,272).
#: ⛔ THE BOUND HOLDS ONLY FOR THE PINNED SOURCE. check_divider_bound turns all 24 red on any change.
_DIV_WHY = ("the divisor passes 2^19 only as SM, the bank's hit sum, and SM <= 1,998,726 < 2^21 by the "
            "capacity bound (F1, CAP_BITS 3072, the hit rule m <= x/4 + 1/8, OVF dropped)")
DIVIDER_BOUND_POINTS = {}
for _b in (21, 22):
    for _e in ("0->1", "1->0"):
        DIVIDER_BOUND_POINTS["pe_pit_s12 dv_d[%d]:%s" % (_b, _e)] = (
            "dv_d bit %d needs a divisor >= 2^%d; %s" % (_b, _b, _DIV_WHY))
for _b in (21, 22, 23):
    for _e in ("0->1", "1->0"):
        DIVIDER_BOUND_POINTS["pe_pit_s12 dv_r[%d]:%s" % (_b, _e)] = (
            "dv_r bit %d: the remainder stays below the divisor (restoring, cleared at every load)%s; %s"
            % (_b, " and the divisor is 23 bits" if _b == 23 else "", _DIV_WHY))
for _e in ("0->1", "1->0"):
    DIVIDER_BOUND_POINTS["pe_pit_s12 dv_r[20]:%s" % _e] = (
        "dv_r bit 20: only the two SM divides have a divisor past 2^20, and there every partial "
        "remainder is <= SM * frac(Q / 2^s) with Q = 16 SI / SM + 1/2 near A + 1/2, A = 16 bp or "
        "REF1's p16 (16 bp exactly for bp <= 7, >= 112 for bp 8); the worst case, A 119, stays below "
        "1,008,298 < 2^20 at CAP_BITS 3072 (D4; breaks at 3200)")
for _sig in ("err", "err_c"):
    for _b in (20, 21, 22):
        for _e in ("0->1", "1->0"):
            DIVIDER_BOUND_POINTS["pe_pit_s12 %s[%d]:%s" % (_sig, _b, _e)] = (
                "%s bit %d: the rounding distance is at most half the divisor, < 2^20; %s"
                % (_sig, _b, _DIV_WHY))
#: (file, what, exact code text, how many copies). The record-length and CAP pins are CAPACITY_PINS'.
DIVIDER_PINS = [
    ("src/project.v", "the divider's widths: remainder 24", "reg  [23:0] dv_r;", 1),
    ("src/project.v", "the divider's widths: divisor 23", "reg  [22:0] dv_d;", 1),
    ("src/project.v", "dv_try (the borrow)", "wire [23:0] dv_try = {dv_r[22:0], dv_q[28]} - {1'b0, dv_d};", 1),
    ("src/project.v", "err_c (the rounding distance)", "wire [22:0] err_c  = rnd_c ? (dv_d - dv_r[22:0]) : dv_r[22:0];", 1),
    ("src/project.v", "rnd_c", "wire        rnd_c  = ({dv_r[22:0], 1'b0} >= {1'b0, dv_d});", 1),
    ("src/project.v", "the hit rule (err * 8 <= divisor)",
     "hit <= (m_r_c != 29'd0) && ({err_c, 3'b000} <= {3'b000, dv_d});", 1),
    ("src/project.v", "the bank: P_FIRST 4, P_LAST 16384", "localparam [14:0] P_FIRST = 15'd4, P_LAST = 15'd16384;", 1),
    ("src/project.v", "the bank's step", "wire [14:0] p_step = (p[14:5] == 10'd0) ? 15'd1 : {5'd0, p[14:5]};", 1),
    ("src/project.v", "p16 is 19 bits", "reg  [18:0] p16;", 1),
    ("src/project.v", "the interval saturates at OVF", "wire [15:0] x_iv = (p1_civ > {9'd0, OVF}) ? OVF : p1_civ[15:0];", 1),
    ("src/project.v", "OVF dropped in the bank", "if (x_iv == OVF && div_ip) begin x_v <= 1'b0; hold <= 1'b0; end", 1),
    ("src/project.v", "OVF dropped at refine 2", "else if (x_iv == OVF && st == S_REF2) begin x_v <= 1'b0; hold <= 1'b0; end", 1),
    ("src/project.v", "SM adds m once per hit", "acc_bk[74:52] <= acc_bk[74:52] + m_r[22:0];", 1),
    ("src/project.v", "load: the walk", "dv_d <= div_ip ? {8'd0, p} : {4'd0, p16};", 1),
    ("src/project.v", "load: S_RIVAL", "dv_q <= {14'd0, (p > bp) ? p : bp}; dv_d <= {8'd0, (p > bp) ? bp : p};", 1),
    ("src/project.v", "load: S_RB and S_REF2 (SM)",
     "dv_q <= {acc_bk[51:27], 4'd0} + {7'd0, acc_bk[74:53]}; dv_d <= acc_bk[74:52];", 2),
    ("src/project.v", "load: S_PW1 and S_PW2 (the width class: a band count < 2^9)",
     "dv_q <= {`PW_SI, 4'd0} + {21'd0, acc_bk[8:1]}; dv_d <= {14'd0, `PW_C};", 2),
    ("src/project.v", "the width class's band count is 9 bits", "`define PW_C   acc_bk[8:0]", 1),
    # D4 (dv_r[20]): the rounded quotient, SI, the RB walk at bp, and where p16 comes from
    ("src/project.v", "m rounds to nearest", "wire [28:0] m_r_c  = dv_q + {28'd0, rnd_c};", 1),
    ("src/project.v", "SI adds x once per hit", "acc_bk[51:27] <= acc_bk[51:27] + {9'd0, x_iv};", 1),
    ("src/project.v", "the RB walk runs at bp (each of the 3 entries to S_RB)",
     "p <= bp; s1ok <= 1'b1; walk_go <= 1'b1; st <= S_RB; end", 3),
    ("src/project.v", "REF2's p16 is REF1's quotient",
     "p16 <= dv_q[18:0]; acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0; walk_go <= 1'b1; st <= S_REF2;", 1),
]
#: every write of dv_d / dv_r / p16 in pe_pit_s12's code text: reset 1 + the 4 loads + PW1 / PW2 (dv_d);
#: reset 1 + 2 steps + 4 loads + PW1 / PW2 (dv_r); 2 clears + REF1 + REF2D, and the width class's
#: 18a / 18b / mu_hi16 / the restore of the saved p16 (its define has two texts, M_S12_PW_ONE_LEVEL's
#: and the default) (p16). A new writer is a new divisor (or remainder, or period) the bound has not seen.
DIVIDER_WRITERS = {"dv_d": 7, "dv_r": 9, "p16": 9}
#: and every entry to S_RB (a 4th entry could start the RB walk at a p other than bp)
DIVIDER_ENTRIES = {"st <= S_RB;": 3}


def _divider_problems(texts=None):
    src = {}
    for fn in sorted({p[0] for p in DIVIDER_PINS} | {p[0] for p in CAPACITY_PINS}):
        if texts is not None and fn in texts:
            src[fn] = texts[fn]
        else:
            with open(os.path.join(ROOT, fn), encoding="utf-8", errors="replace") as fh:
                src[fn] = fh.read()
    code = {fn: [ln.split("//")[0].strip() for ln in s.splitlines()] for fn, s in src.items()}
    bad = []
    for fn, what, line in CAPACITY_PINS:
        if sum(1 for c in code[fn] if c == line.split("//")[0].strip()) != 1:
            bad.append("capacity pin: " + what)
    for fn, what, line, n in DIVIDER_PINS:
        got = sum(1 for c in code[fn] if c.endswith(line) or c == line)
        if got != n:
            bad.append("%s (%d copies, want %d)" % (what, got, n))
    joined = "\n".join(code["src/project.v"])
    for reg, n in DIVIDER_WRITERS.items():
        got = len(re.findall(r"\b%s\s*<=" % reg, joined))
        if got != n:
            bad.append("%s has %d writers, want %d" % (reg, got, n))
    for txt, n in DIVIDER_ENTRIES.items():
        got = joined.count(txt)
        if got != n:
            bad.append("'%s' appears %d times, want %d" % (txt, got, n))
    return bad


def check_divider_bound(agg, texts=None) -> int:
    """VER-3's 24 divider UNREACHABLE toggle points: every pin matches, the writers are the known
    ones, every point is still dark, every reason substantive. `texts`: planted sources (must-fire)."""
    print()
    print("  --- the divider's top bits, UNREACHABLE by the SM bound (VER-3, 12-08) ---")
    rc = 0
    bad = _divider_problems(texts)
    for b in bad:
        print("    *** CHANGED: %s" % b)
    if bad:
        print("    *** THE BOUND NO LONGER DESCRIBES THE SOURCE -- ALL %d ENTRIES ARE STALE."
              % len(DIVIDER_BOUND_POINTS))
        print("        Re-derive D1-D4 (the SM knapsack, the remainder bound) before keeping them.")
        rc = 1
    if agg is not None:
        unc = uncovered_points(agg, "src/project.v")
        for p in sorted(DIVIDER_BOUND_POINTS):
            if unc.get(p, 0) == 0:
                print("    *** THE REASON WAS FALSE: %s is covered (or gone) in this data" % p)
                rc = 1
    for p, why in sorted(DIVIDER_BOUND_POINTS.items()):
        if len(why) < 60:
            print("    *** REASON TOO SHORT  %s" % p)
            rc = 1
    if rc == 0:
        print("    %d points, %d pins + %d capacity pins, writers %s: every pin matches, every point dark"
              % (len(DIVIDER_BOUND_POINTS), len(DIVIDER_PINS), len(CAPACITY_PINS),
                 ", ".join("%s %d" % kv for kv in sorted(DIVIDER_WRITERS.items()))))
    return rc


def selftest(agg) -> int:
    """⛔ PRICE THE GATE. Each arm is the failure it is meant to catch."""
    rc = 0
    print()
    print("  --- must-fire: the gate rejects what it claims to ---")
    # (1) an uncovered point with no classification
    fake = dict(agg)
    fake[("src/pe_engine.v", 999999, "v_branch", "if")] = 0
    saved = dict(CLASSIFIED)
    try:
        bad = bool(point_problems(fake, CLASSIFIED))
    finally:
        CLASSIFIED.clear()
        CLASSIFIED.update(saved)
    print("    %-52s %s" % ("an unclassified uncovered point is rejected",
                            "ok" if bad else "*** ACCEPTED"))
    if not bad:
        rc = 1
    # (2) a classified point that is covered
    # ⛔ A NON-DIVERGENT key: the gate exempts TOOL_DIVERGENT from "covered",
    # so a divergent key here would test a rule the gate does not have
    fake2 = dict(agg)
    key = next(k for k, (st, _w) in CLASSIFIED.items() if st != TOOL_DIVERGENT)
    fake2[key] = 7
    bad2 = any(kind in ("FALSE", "PAID") and k == key
               for kind, k, _c in stale_problems(fake2, CLASSIFIED))
    print("    %-52s %s" % ("a covered point still in the table is rejected",
                            "ok" if bad2 else "*** ACCEPTED"))
    if not bad2:
        rc = 1
    # (2b) ⛔ A TOOL_DIVERGENT ENTRY WHOSE ANCHOR NO LONGER EXISTS. This is
    # the arm the `rx_bit` line shift earned: the exemption for "covered" had
    # also exempted "absent", so a drifted anchor passed in silence here while
    # CI, on a toolchain where that arm reads uncovered, would have gone red on
    # its new line number.
    probe_key = ("src/pe_engine.v", 999998, "v_branch", "if")
    saved2 = dict(CLASSIFIED)
    CLASSIFIED[probe_key] = (TOOL_DIVERGENT, "x" * 80)
    try:
        gone = ("GONE", probe_key, None) in stale_problems(agg, CLASSIFIED)
    finally:
        CLASSIFIED.clear()
        CLASSIFIED.update(saved2)
    print("    %-52s %s" % ("a tool-divergent entry with a dead anchor is rejected",
                            "ok" if gone else "*** ACCEPTED"))
    if not gone:
        rc = 1
    # (2c) ⛔ AN ANCHOR WHOSE LINE NO LONGER READS AS RECORDED. Simulated by
    # pointing a recorded text at a line that certainly does not match, which
    # is what a shift above the anchor produces.
    saved3 = dict(ANCHOR_TEXT)
    ANCHOR_TEXT[("src/pe_engine.v", 1)] = "this is not what line 1 says"
    try:
        moved = any(p[0] == "MOVED" and p[1:3] == ("src/pe_engine.v", 1)
                    for p in anchor_problems(CLASSIFIED, ANCHOR_TEXT))
    finally:
        ANCHOR_TEXT.clear()
        ANCHOR_TEXT.update(saved3)
    print("    %-52s %s" % ("an anchor whose line text changed is rejected",
                            "ok" if moved else "*** ACCEPTED"))
    if not moved:
        rc = 1
    # (2e) ⛔ F8 (meta-test, 10-24): THE FALSE-GAP BRANCH. No cocotb data
    # reaches it on the dev box (WSL has no cocotb), so it had never run --
    # priced here on planted data so the branch is known to work when it does.
    pt = ("src/pe_engine.v", 999997, "v_line", "")
    fake_agg = dict(agg)
    fake_agg[pt] = 0
    resc, _t = false_gaps(fake_agg, {pt: 4}, CLASSIFIED)
    saved4 = dict(CLASSIFIED)
    CLASSIFIED[pt] = (COCOTB_ONLY, "x" * 80)
    try:
        resc2, tab2 = false_gaps(fake_agg, {pt: 4}, CLASSIFIED)
    finally:
        CLASSIFIED.clear()
        CLASSIFIED.update(saved4)
    for what, ok in (("an uncovered point cocotb executes is a FALSE GAP",
                      resc == [pt]),
                     ("... tabled COCOTB_ONLY it is acknowledged, not failed",
                      resc2 == [] and tab2 == [pt])):
        print("    %-52s %s" % (what, "ok" if ok else "*** MISSED"))
        if not ok:
            rc = 1
    # (2d) ⛔ THE PATH NORMALISER, ON EVERY SPELLING IT MUST HANDLE. It was
    # keyed on this machine's checkout directory name once, matched nothing in
    # CI, and the gate failed with "no subject points at all". A normaliser
    # that depends on where the repo happens to live is not one.
    cases = (
        ("/mnt/d/ProtocolEmulator/test/../src/pe_engine.v", "src/pe_engine.v"),
        ("/home/runner/work/protocol-emulator-asic/"
         "protocol-emulator-asic/test/../src/project.v", "src/project.v"),
        ("/home/runner/work/protocol-emulator-asic/"
         "protocol-emulator-asic/test/tb.v", "test/tb.v"),
        ("src/pe_store.v", "src/pe_store.v"),
        ("/some/src/checkout/test/fram_i2c.v", "test/fram_i2c.v"),
    )
    bad = [(i, norm_path(i), w) for i, w in cases if norm_path(i) != w]
    print("    %-52s %s (%d spellings)"
          % ("the path normaliser handles every checkout spelling",
             "ok" if not bad else "*** WRONG", len(cases)))
    for i, got, want in bad:
        print("        %s -> %s, wanted %s" % (i, got, want))
        rc = 1
    # (2f) ⛔ THE POINT LIST (Wilson 11-18): each of its three failures, planted
    base = collections.Counter({"m a[0]:0->1": 1, "m a[0]:1->0": 1, "m g[1].b:1->0": 2})
    for what, meas, lim, want in (
            ("a newly uncovered point is named NEW",
             base + collections.Counter({"m c[3]:0->1": 1}), 4, {"NEW"}),
            ("a list point now covered is named PAID",
             base - collections.Counter({"m a[0]:0->1": 1}), 4, {"PAID"}),
            ("one generate copy lost of two is PAID",
             base - collections.Counter({"m g[1].b:1->0": 1}), 4, {"PAID"}),
            ("a list whose size is not the limit is COUNT", base, 5, {"COUNT"}),
            ("control: list == measured == limit", base, 4, set())):
        got = {k for k, _p, _n in point_list_problems(meas, base, lim)}
        ok = got == want
        print("    %-52s %s" % (what, "ok" if ok else "*** got %s" % sorted(got)))
        if not ok:
            rc = 1
    # (3) a short reason
    # ⛔ HOLLOW UNTIL 10-22 (must-fire audit): this checked len("because.") < 60
    # inline. It now runs the gate's own rule set on the probe.
    probe = {("x.v", 1, "v_line", "case"): (UNREACHABLE, "because.")}
    short = bool(reason_problems(probe)["short"])
    print("    %-52s %s" % ("a one-line reason is rejected",
                            "ok" if short else "*** ACCEPTED"))
    if not short:
        rc = 1
    # (3b) ⛔⛔ THE PIN ITSELF, priced on the release that actually fooled it.
    # A guard added after a near miss and never mutated is the shape this
    # project keeps finding, so each arm must fail FOR ITS OWN REASON.
    for label, want_fail in (
            ("Verilator 5.053", False),
            ("Verilator 5.032", True),       # what the distro gives, the near miss
            ("Verilator 5.036", True),       # cocotb's floor, still not the pin
            ("Verilator 5.0531", True),      # ⛔ a prefix that must NOT pass
            ("Verilator (unrecorded)", True),
            ("Icarus 12.0", True)):
        got = bool(check_pinned_tool_quiet(label))
        ok = (got == want_fail)
        print("    %-52s %s"
              % ("tool pin: %-24s -> %s" % (label,
                                            "REJECT" if want_fail else "accept"),
                 "ok" if ok else "*** wanted the other verdict"))
        if not ok:
            rc = 1
    # (4) ⛔ THE PARSER ITSELF, priced on the aggregation it exists for. A
    # point that IS covered must read as covered -- if the hier aggregation
    # broke, everything would read uncovered and the gate would be loud and
    # useless.
    covered = sum(1 for k, c in agg.items()
                  if subject(k) and k[2] in ("v_line", "v_branch") and c > 0)
    total = sum(1 for k in agg if subject(k)
                and k[2] in ("v_line", "v_branch"))
    ok = total > 0 and covered > total // 2
    print("    %-52s %s (%d of %d covered)"
          % ("the parser reads most subject points as COVERED",
             "ok" if ok else "*** SUSPECT", covered, total))
    if not ok:
        print("        ⛔ Fewer than half the points read as covered, which")
        print("           is what a broken hierarchy aggregation looks like.")
        rc = 1
    return rc


def write_points_main(argv) -> int:
    """--write-points <file> [--src-root DIR]: the list for <file> from DAT."""
    fn = argv[argv.index("--write-points") + 1]
    src_root = argv[argv.index("--src-root") + 1] if "--src-root" in argv else None
    agg, _n = parse(DAT)
    if agg is None:
        print("*** no coverage data at %s" % DAT)
        return 1
    if not any(k[0] == fn and k[2] == "v_toggle" for k in agg):
        print("*** %s has no toggle points in %s" % (fn, DAT))
        return 1
    cnt = uncovered_points(agg, fn, src_root)
    env = os.path.join(os.path.dirname(DAT), "sweep_env.txt")
    tool = "unrecorded"
    if os.path.isfile(env):
        with open(env, encoding="utf-8", errors="replace") as fh:
            tool = next((t.strip() for t in fh if t.strip().startswith("Verilator ")), tool)
    write_points(points_path(fn), cnt, [
        "uncovered toggle points of %s: %d -- the list behind its TOGGLE_CEILING" % (fn, sum(cnt.values())),
        "data: %s" % DAT.replace("\\", "/"),
        "tool: %s" % tool,
        "lines -> modules from: %s" % (src_root or "this checkout").replace("\\", "/"),
        "format: <count> <module> <signal[bit]:edge>; written by gate_coverage.py --write-points"])
    print("wrote %s: %d points (%d distinct)" % (os.path.relpath(points_path(fn), ROOT),
                                                sum(cnt.values()), len(cnt)))
    return 0


def main() -> int:
    if "--write-points" in sys.argv:
        return write_points_main(sys.argv)
    print()
    print("=" * 78)
    print("COVERAGE GATE -- no uncovered RTL point outside a written reason")
    print("=" * 78)
    print("  data : %s" % DAT)
    agg, n = parse(DAT)
    if agg is None:
        print()
        print("  *** NO COVERAGE DATA at %s" % DAT)
        print("      Run `bash test/coverage_sweep.sh` first (it needs")
        print("      verilator; on this box that means WSL). ⛔ This is a")
        print("      FAILURE and not a skip: a coverage gate that passes")
        print("      when the measurement is absent is the exact shape of")
        print("      a guard that passes because of what it guards.")
        return 1
    print("  records: %d   distinct points: %d" % (n, len(agg)))
    # ⛔ THE TOOL THAT PRODUCED THE DATA, PRINTED WHERE THE VERDICT IS READ.
    # The toggle ceilings are exact point counts and a Verilator release can
    # emit a different number of them, so a ceiling breach caused by a version
    # change must not be indistinguishable from a regression.
    global TOOL_LABEL
    env = os.path.join(os.path.dirname(DAT), "sweep_env.txt")
    if os.path.isfile(env):
        with open(env, encoding="utf-8", errors="replace") as fh:
            for ln in fh.read().strip().splitlines():
                t = ln.strip()
                print("  %s" % t)
                if t.startswith("Verilator "):
                    TOOL_LABEL = " ".join(t.split()[:2])
    else:
        print("  ⚠ no sweep_env.txt beside the data -- the tool version that")
        print("    produced it is unrecorded, so a toggle-ceiling breach")
        print("    cannot be told from a version difference.")
    rc = 0
    rc |= check_pinned_tool(TOOL_LABEL)
    rc |= check_points(agg)
    rc |= check_cocotb(agg)
    rc |= check_stale(agg)
    rc |= check_anchors()
    rc |= check_reasons()
    rc |= check_full_case()
    rc |= check_h_idle_clears()
    rc |= check_whv_ready()
    # must-fire: a planted `ready` without the head-valid term is caught
    with open(os.path.join(ROOT, "src", "pe_engine.v"), encoding="utf-8", errors="replace") as fh:
        _src = fh.read()
    _bad = _src.replace("assign ready_hd[gi] = rdy_rel[gi] & l_actv[hix[gi]];",
                        "assign ready_hd[gi] = rdy_rel[gi];")
    _red = _bad != _src and check_whv_ready(_bad) != 0
    print("    must-fire: `ready` without the head-valid term is caught   %s"
          % ("red  ok" if _red else "*** MISSED"))
    rc |= 0 if _red else 1
    rc |= check_capacity_bound(agg)
    rc |= check_structural(agg)
    # must-fire (V21-8): a pinned line edited -> every structural entry red; a too-short reason -> red
    with open(os.path.join(ROOT, "src/project.v"), encoding="utf-8", errors="replace") as fh:
        _pv0 = fh.read()
    _plant = _pv0.replace("wire [8:0]  pw_min  = (pw_c[8:4] < 5'd2) ? 9'd2 : {4'd0, pw_c[8:4]};",
                          "wire [8:0]  pw_min  = (pw_c[8:4] < 5'd2) ? 9'd2 : {3'd0, pw_c[8:3]};", 1)
    _red = _plant != _pv0 and check_structural(None, {"src/project.v": _plant}) != 0
    print("    must-fire: pw_min's line edited turns the structural entries red   %s"
          % ("red  ok" if _red else "*** MISSED"))
    rc |= 0 if _red else 1
    _saved = dict(STRUCTURAL_POINTS)
    STRUCTURAL_POINTS["pe_pit_s12 pw_on:1->0"] = "constant"
    try:
        _red = check_structural(None) != 0
    finally:
        STRUCTURAL_POINTS.clear(); STRUCTURAL_POINTS.update(_saved)
    print("    must-fire: a structural reason cut to one word turns it red         %s"
          % ("red  ok" if _red else "*** MISSED"))
    rc |= 0 if _red else 1
    _pv = open(os.path.join(ROOT, "src", "project.v"), encoding="utf-8").read()
    rc |= check_fallback_defaults()
    # ⛔ each must-fire needs ITS OWN planted problem: present when planted, absent
    # unplanted. "The planted run is red" alone passed vacuously whenever the base
    # check was already red (seen 11-29, a broken EN_PIT pattern).
    _base = _fallback_problems()
    for _sw, _decl in (("EN_FLAGS", "parameter integer EN_FLAGS   = "),
                       ("EN_PIT", "parameter integer EN_PIT     = ")):
        _pl = _pv.replace(_decl + "1", _decl + "0", 1)
        _want = "src/project.v: %s declared ['0']" % _sw
        _red = (_pl != _pv and _want in _fallback_problems({"src/project.v": _pl})
                and _want not in _base)
        print("    must-fire: %-8s default 0 turns the fallback entries red   %s"
              % (_sw, "red  ok" if _red else "*** MISSED"))
        rc |= 0 if _red else 1
    # must-fire: a bigger capture, and a lower floor, each turn the 8 entries red
    with open(os.path.join(ROOT, "src", "project.v"), encoding="utf-8", errors="replace") as fh:
        _pv = fh.read()
    with open(os.path.join(ROOT, "model", "pit_golden.py"), encoding="utf-8", errors="replace") as fh:
        _pg = fh.read()
    for _lbl, _txt in (
            ("CAP_BITS 3200", {"src/project.v": _pv.replace("CAP_BITS = 384 * 8;", "CAP_BITS = 400 * 8;")}),
            ("RTL floor 4", {"src/project.v": _pv.replace("RATE_FLOOR      = 25'd8;", "RATE_FLOOR      = 25'd4;")}),
            ("golden floor 4", {"model/pit_golden.py": _pg.replace("\nS0_RATE_FLOOR = 8\n", "\nS0_RATE_FLOOR = 4\n")})):
        _planted = next(iter(_txt.values())) != (_pv if "src/project.v" in _txt else _pg)
        _red = _planted and check_capacity_bound(None, _txt) != 0
        print("    must-fire: %-14s turns the capacity-bound entries red   %s"
              % (_lbl, "red  ok" if _red else "*** MISSED"))
        rc |= 0 if _red else 1
    rc |= check_divider_bound(agg)
    # must-fire (VER-3): each plant must produce ITS OWN problem, absent from the base
    _dbase = _divider_problems()
    for _lbl, _txt, _want in (
            ("CAP_BITS 3328", {"src/project.v": _pv.replace("CAP_BITS = 384 * 8;", "CAP_BITS = 416 * 8;")},
             "capacity pin: CAP_BITS = 3072 (the capture's bit budget)"),
            ("CAP_BITS 3200", {"src/project.v": _pv.replace("CAP_BITS = 384 * 8;", "CAP_BITS = 400 * 8;")},
             "capacity pin: CAP_BITS = 3072 (the capture's bit budget)"),
            ("p16 not REF1's", {"src/project.v": _pv.replace(
                "p16 <= dv_q[18:0]; acc_bk <= 75'd0;", "p16 <= dv_q[18:0] - 19'd5; acc_bk <= 75'd0;", 1)},
             "REF2's p16 is REF1's quotient (0 copies, want 1)"),
            ("RB not at bp", {"src/project.v": _pv.replace(
                "begin p <= bp; s1ok <= 1'b1; walk_go <= 1'b1; st <= S_RB;",
                "begin p <= p; s1ok <= 1'b1; walk_go <= 1'b1; st <= S_RB;", 1)},
             "the RB walk runs at bp (each of the 3 entries to S_RB) (2 copies, want 3)"),
            ("p16 20 bits", {"src/project.v": _pv.replace("reg  [18:0] p16;", "reg  [19:0] p16;")},
             "p16 is 19 bits (0 copies, want 1)"),
            ("a 5th divisor", {"src/project.v": _pv.replace(
                "S_REF1: if (!dv_busy) begin", "S_REF1: if (!dv_busy) begin dv_d <= acc_bk[74:52] + 23'd1;", 1)},
             "dv_d has %d writers, want %d" % (DIVIDER_WRITERS["dv_d"] + 1, DIVIDER_WRITERS["dv_d"]))):
        _planted = _txt["src/project.v"] != _pv
        _red = _planted and _want in _divider_problems(_txt) and _want not in _dbase
        print("    must-fire: %-14s turns the divider-bound entries red    %s"
              % (_lbl, "red  ok" if _red else "*** MISSED"))
        rc |= 0 if _red else 1
    rc |= check_toggle(agg)
    rc |= selftest(agg)
    print()
    print("=" * 78)
    print("  GATE coverage: %s" % ("PASSED" if rc == 0 else "FAILED"))
    owed = sum(1 for s, _ in CLASSIFIED.values() if s == OWED)
    dead = sum(1 for s, _ in CLASSIFIED.values() if s == DEAD_CONFIG)
    print("    ⚠ PASSED means NOTHING NEW went uncovered. It does not mean")
    print("      the design is covered: %d points are OWED (debt, each named "
          "with" % owed)
    print("    ⚠ ALL FIGURES ABOVE -- uncovered, OWED, and every toggle")
    print("      ceiling -- are relative to %s. A release bump can add or" % TOOL_LABEL)
    print("      reshape points without the design changing, and has.")
    print("      the test that would reach it) and %d is dead configuration"
          % dead)
    print("      awaiting a ruling. The debt is the point of the list -- it")
    print("      is visible instead of inside a percentage.")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
