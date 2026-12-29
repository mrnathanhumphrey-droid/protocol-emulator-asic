"""THE STORED-NUMBER AUDIT -- every gate that compares a number it was TOLD
rather than a number it MEASURED.

⛔⛔ WHY, FROM THE WORST DEFECT THIS PROJECT HAS HAD. `gate_j_program.py`
compared its derivation against `SWEEP`, a dict of stall measurements recorded
once. `sim <= derived` held against those values and FAILS against live
measurement at ten admissible points -- so the universal `J = 8` survived in a
PASSING gate for as long as nobody re-measured. The script that would have
re-measured it did not exist.

And the same shape, worse, next to it: `SWEEP_SINGLE` describes a
single-buffer configuration with **no build option at all**, so its arm cannot
be re-run even in principle -- while the gate computed the double buffer's
advertised benefit from it.

⇒ A stored number is not forbidden. Foreign-tool results (TChecker, pyRTA) and
  pre-registrations SHOULD be stored, and a typed expected value that a gate
  recomputes live is a regression pin, not a liability. What is forbidden is a
  stored number with **no way back to its source**.

So every site is classified, and each one must be exactly one of:

  LIVE    the gate recomputes the quantity in the same run and compares. The
          stored value is a regression pin; drift goes red by itself.
  RECORD  stored from a run that is not repeated in-gate. Must carry a RECIPE
          THAT CAN RUN -- a file that exists -- so the number can be remade.
  LEDGER  a historical entry whose whole purpose is to be immutable (a
          pre-registration, a digest ledger). Not re-measurable BY DESIGN, and
          it must say so.

⭐ THE TEETH: a RECORD whose recipe file does not exist is a FINDING, which is
exactly the `SWEEP_SINGLE` class. And coverage is measured, not asserted --
every module-level constant collection carrying three or more numbers is
scraped out of `model/` and `test/` and compared against the table, so a new
stored sweep cannot be added without appearing here as UNREVIEWED.
"""

from __future__ import annotations

import ast
import os
import re
import sys

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

LIVE, RECORD, LEDGER = "LIVE", "RECORD", "LEDGER"


class Site:
    def __init__(self, path, symbol, kind, what, recipe, dated, note=""):
        self.path = path            # repo-relative
        self.symbol = symbol        # module-level name that must exist
        self.kind = kind
        self.what = what
        self.recipe = recipe        # a FILE that can be run, or "" for LEDGER
        self.dated = dated          # commit / date / tool the number came from
        self.note = note


# ===========================================================================
# THE TABLE. Known members from Wilson's T4 plus whatever the scraper finds.
# ===========================================================================
SITES = [
    # ---- the headline pair ------------------------------------------------
    Site("model/a2/gate_j_program.py", "SWEEP", RECORD,
         "steady-state stall per action delay d, double buffer",
         "model/a2/price_j_sweep.sh",
         "live counterpart added after the J retraction",
         "the gate's `sim <= derived` check runs against THESE values; the "
         "live sweep is the authority and must be run to make the claim"),
    Site("model/a2/gate_j_program.py", "SWEEP_SINGLE", RECORD,
         "the same sweep on a SINGLE-BUFFER engine",
         "test/run_spl_compare.py",
         "WITHDRAWN -- contradicted by live measurement at 5 of 6 shared "
         "points once the configuration became buildable",
         "⛔ IT HAD NO RECIPE AT ALL: `NSLOT = 2*N_LANES` was fixed in "
         "pe_engine.v, so this arm described a configuration no command could "
         "produce -- while the double buffer's advertised benefit was computed "
         "from it. `SPL` is now a parameter, the arm is buildable, and the "
         "live numbers disagree with these (d=16: stored 0, measured 9). The "
         "stored values are retained as a labelled record and the benefit "
         "claim is withdrawn, not re-fitted"),

    Site("model/a2/program_a2.py", "NO_RTA_BUDGET", RECORD,
         "HC1-B: the EMPIRICAL A2 budget of a stress image pyRTA cannot bound "
         "(ckdense: measured widest post-HIGH gap past d per lane, + margin 4)",
         "test/measure_a2_widest.py",
         "tb_trace, benchset ckdense arm, PEER=none, 200k cycles, seeds 1-3 "
         "identical (6, 7, 10, 5), at 62390e9",
         "⛔ A MEASUREMENT, NOT A BOUND, and labelled so wherever it is used "
         "(`budget: EMPIRICAL`). The coverage sweep's ckdense arm enforces it; "
         "re-run the recipe after any change that moves ckdense's timing"),
    Site("model/a2/gate_j_program.py", "SWEEP_W", RECORD,
         "ruling W: Theorem 3's conclusion per lane over the D* sweep "
         "(d = 19..60 families, must-fires, 12 shipped images)",
         "test/run_w_sweep.py",
         "written by `run_w_sweep.py --full`; carries the sha256 of the RTL "
         "it ran on",
         "LOADED from model/a2/sweep_w.json, never transcribed, and checked "
         "STALE against src/ every run -- an RTL change turns the gate red "
         "until the recipe is re-run. Its live subset runs in CI"),

    # ---- foreign-tool records: stored ON PURPOSE -------------------------
    Site("model/a2/jitter_instances.py", "TCHECKER_RECORDED", RECORD,
         "TChecker reachability answers on the 11 jitter lane-instances",
         "model/a2/jitter_instances.py",
         "TChecker, tck-reach -a reach, /opt/ta/tchecker/bin (WSL Ubuntu)",
         "⚠ the recipe is the tool invocation described in the module header, "
         "not a committed script -- a foreign authority is re-run by hand. "
         "That is acceptable for a FOREIGN witness and would not be for ours"),
    Site("model/a2/jitter_instances.py", "PYRTA_SHIPPED", RECORD,
         "pyRTA response times on the shipped five lanes, per J_pipe",
         "model/a2/gate_pyrta_jitter.py",
         "PYRTA_SRC=<clone>/src, arm 3",
         "stored so `gate_j_sound.py` carries the margin verdict WITHOUT "
         "needing a third-party clone -- price_gates.sh removes pyRTA to "
         "prove the pyRTA gates are real, and the verdict must survive that"),
    Site("model/a2/jitter_instances.py", "PYRTA_SHIPPED_60", RECORD,
         "the same pyRTA / ours record on the 60 MHz shipped table (recert-60)",
         "model/a2/gate_j_sound.py",
         "PYRTA_SRC=<clone>/src, pinned 1f3a649, 12-22",
         "APPENDED beside the 50 MHz PYRTA_SHIPPED (kept as history); "
         "gate_j_sound face (c) reads this one"),

    # ---- immutable by design --------------------------------------------
    Site("model/a2/bursty.py", "DOUBLE_BUFFER_PREREG", LEDGER,
         "the pre-registered double-buffer prediction",
         "", "written before the measurement",
         "a pre-registration is worthless if it can be re-run; being frozen "
         "is the point"),
    Site("model/a2/lane_digest.py", "DIGEST_LEDGER", LEDGER,
         "historical lane-table digests",
         "", "appended at each table change",
         "the ledger is the record OF changes, so entries are immutable"),

    # ---- regression pins: recomputed live in the same run ----------------
    Site("model/a2/gate_pyrta.py", "EXPECTED_R", LIVE,
         "per-lane response times, typed",
         "model/a2/gate_pyrta.py", "n/a -- recomputed every run",
         "the answers are TYPED while the parameters are IMPORTED, so a "
         "recurrence change disagrees instead of re-blessing itself"),
    Site("model/a2/gate_j_sound.py", "EXPECTED", LIVE,
         "min margin per J_pipe over the shipped lane set",
         "model/a2/gate_j_sound.py", "n/a -- recomputed every run",
         "written down so a change in the recurrence, the lane table or the "
         "deadlines shows up as a disagreement instead of as a new table"),
    Site("model/gate_reset_audit.py", "ALLOWED", LIVE,
         "per-group expected widths of the unreset flop groups",
         "model/gate_reset_audit.py", "n/a -- read off the netlist every run",
         "⭐ this pin has fired for real: `s_wrdata` went 22 -> 24 when ACT_W "
         "absorbed the TX queue field, and the gate refused the new total"),
    Site("model/gate_mutant_arms.py", "EXPECT", LIVE,
         "declared line budget for each mutant `ifdef` arm",
         "model/gate_mutant_arms.py",
         "n/a -- the arms are preprocessed every run",
         "a budget with a declared reason per arm; drift in an arm goes red"),
    Site("test/run_hold_rule.py", "ARMS", LIVE,
         "the host-hold arms (hold cycles, late capture, expected PASS/FAIL): "
         "HOST_FIRMWARE.md FW-1, 4 fails / 5 holds",
         "test/run_hold_rule.py",
         "n/a -- every arm is simulated every run",
         "each arm's outcome is judged against its expectation in the same run "
         "(a FAIL arm must fail ON THE BUS); a hold change that breaks the "
         "rule goes red instead of re-recording"),
    # ---- s12 (Wilson 11-11 / 11-12) ---------------------------------------
    Site("test/run_pit_gcd.py", "BXLOW_KILLS", RECORD,
         "the CI subset's must-kill sample: 40 of the 580 solver-set indices whose "
         "record M_BX_LOW breaks (random.Random(20261202).sample)",
         "test/run_pit_gcd.py",
         "the record arm (PE_S12_NOASSERT) on the 656 solver sets, Verilator, 12-02 (store go)",
         "the subset proves itself every run: M_BX_LOW must die ON it in "
         "both arms, so a set-generator drift that moves the kills out goes red; "
         "re-measure after any change to the set generator"),
    Site("test/run_pit_gcd.py", "BXK4_KILLS", RECORD,
         "the CI subset's must-kill sample: 40 of the 78 solver-set indices whose "
         "record M_BX_K4 breaks (random.Random(20261202).sample)",
         "test/run_pit_gcd.py",
         "the record arm (PE_S12_NOASSERT) on the 656 solver sets, Verilator, 12-02 (store go)",
         "same self-proof as BXLOW_KILLS: M_BX_K4 must die on the subset "
         "in both arms every run"),

    # ---- the C = 3 re-quote ---------------------------------------------
    # ⭐ THREE TABLES AND NOT ONE, which is itself the finding. The first
    # version of that gate kept a single C = 3 table filled from OUR
    # recurrence and then printed conclusions about the PUBLISHED bound. Each
    # table is now named for the bound that produced it.
    Site("model/a2/gate_c3_requote.py", "EXPECTED_C3_PYRTA", LIVE,
         "min margin per J_pipe at the measured C, pyRTA -- the PUBLISHED one",
         "model/a2/gate_c3_requote.py",
         "n/a -- recomputed every run, PYRTA_SRC required",
         "the corrected companion to gate_j_sound.EXPECTED; the gate is RED "
         "on drift rather than re-recording"),
    Site("model/a2/gate_c3_requote.py", "EXPECTED_C2_PYRTA", LIVE,
         "the same under the OLD C, so the correction's size is checkable",
         "model/a2/gate_c3_requote.py",
         "n/a -- recomputed every run, PYRTA_SRC required",
         "⛔ without it the must-fire could not show every row was strictly "
         "optimistic -- a correction with no before-value is an assertion"),
    Site("model/a2/gate_c3_requote.py", "EXPECTED_C2_OURS", LEDGER,
         "the J sweep under our bound at the PRE-CORRECTION configuration",
         "", "gate_j_sound.EXPECTED before ledger entry 65bc3c8114e5",
         "⛔ LEDGER, NOT LIVE, AND THAT IS THE POINT: it is what the sweep "
         "said at (C = 2, SPI-target D_tol = 18), the configuration the "
         "project shipped before the saturation measurement. It CANNOT be "
         "recomputed from the current table, and re-fitting it would destroy "
         "the only before-value the correction can be measured against. "
         "⭐ It was REPRODUCED from that configuration by gate_j_sound before "
         "being frozen here, so it is not merely remembered"),
    Site("model/a2/gate_c3_requote.py", "EXPECTED_C3_OURS", LIVE,
         "min margin per J_pipe at the measured C, OUR recurrence",
         "model/a2/gate_c3_requote.py", "n/a -- recomputed every run",
         "the safe-direction cross-check. ⛔ NEVER THE QUOTED NUMBER: it "
         "reads -2 at J = 8 where pyRTA reads +4, and an earlier draft "
         "published the -2 as an infeasibility"),
    Site("model/a2/gate_j_program.py", "SWEEP_LIVE", RECORD,
         "the live J sweep -- the ten points that retracted the universal J",
         "model/a2/price_j_sweep.sh",
         "200k cycles per point, >=100k-cycle asserted steady window",
         "⛔⛔ THESE NUMBERS EXISTED ONLY IN A SOURCE COMMENT. The gate's "
         "`sim <= derived` check ran against the STALE `SWEEP` and found zero "
         "violations while the prose above it said ten. Found by writing a "
         "check that needed them and getting `0 violations total`"),

    # ---- ruling A: pyRTA primary, ours the asserted cross-check ----------
    Site("model/a2/lane_digest.py", "ANALYSIS_LEDGER", LIVE,
         "the analysis ledger: what moved in our ANALYSIS of an unchanged lane "
         "table (ruling Z), with ours' r and min margin after it",
         "model/a2/lane_digest.py",
         "ruling A9",
         "entries are never edited; `selftest` recomputes the newest entry's "
         "ours r / margin on the live table and reds on drift"),
    Site("model/a2/gate_pyrta.py", "EXPECTED_OURS", LIVE,
         "our recurrence on the shipped table (cross-check)",
         "model/a2/gate_pyrta.py", "ruling A2",
         "arm 0 recomputes it with no tool"),
    Site("model/a2/gate_pyrta.py", "GAP_CITED", LIVE,
         "ours - pyRTA on the two lanes where ours is pessimistic",
         "model/a2/gate_pyrta.py", "ruling A2, cited to TIE_RECORDED",
         "recomputed against pinned pyRTA; the gap set must equal this"),
    Site("model/a2/gate_j_sound.py", "PYRTA_SWEEP", LIVE,
         "pyRTA's min margin per J_pipe -- the published sweep verdict",
         "model/a2/gate_j_sound.py", "pyRTA @ 1f3a649, ruling A4",
         "recomputed and compared whenever the pinned pyRTA is present "
         "(run_a2); the gate states when it is not"),
    Site("model/a2/gate_c3_requote.py", "EXPECTED_C2_OURS_60", LIVE,
         "ours (pre-Z search) at C = 2 on the 60 MHz table (recert-60)",
         "model/a2/gate_c3_requote.py", "n/a -- recomputed every run",
         "the 50 MHz EXPECTED_C2_OURS is the LEDGER, reproduced on lane_digest.history_5cf5"),
    Site("model/a2/gate_c3_requote.py", "EXPECTED_C3_OURS_60", LIVE,
         "ours (pre-Z search) at C = 3 on the 60 MHz table (recert-60)",
         "model/a2/gate_c3_requote.py", "n/a -- recomputed every run",
         "the 50 MHz EXPECTED_C3_OURS is history, reproduced on lane_digest.history_5cf5"),
    Site("model/a2/gate_c3_requote.py", "EXPECTED_C3_OURS_Z", LIVE,
         "our recurrence after ruling Z at C = 3 per J_pipe, beside the "
         "history it does not replace",
         "model/a2/gate_c3_requote.py", "ruling A5",
         "recomputed every run; asserted never above pyRTA's margin"),
    Site("model/a2/gate_admissibility_1_6.py", "PYRTA_2MHZ", LIVE,
         "pyRTA's 2 MHz SPI-target margin at measured C = 2/3/4 (1.6m)",
         "model/a2/gate_admissibility_1_6.py", "pyRTA @ 1f3a649, ruling A6",
         "recomputed and compared when the pinned pyRTA is present"),
    # ---- rulings Y-R and Z: the exact witness on our recurrence ----------
    Site("model/a2/jitter_instances.py", "Z_RECORDED", RECORD,
         "TChecker's exact worst case on the 8 queue-depth-one instances where "
         "the subject-releases-only search fell below it, and that search's "
         "answers",
         "model/a2/zone/run_z.py",
         "TChecker tck-reach -a reach (WSL), ovr unreachable on all 8",
         "a foreign verdict, re-run by hand (WSL); gate_spuri_candidates "
         "re-derives the `old` column LIVE and red-flags drift"),
    Site("model/a2/jitter_instances.py", "LJ_RECORDED", RECORD,
         "TChecker's exact worst case on the 8 large-jitter lanes that "
         "retracted ruling Y's premise",
         "model/a2/zone/run_z.py",
         "TChecker tck-reach -a reach (WSL), ovr unreachable on all 8"),
    Site("model/a2/jitter_instances.py", "TIE_RECORDED", RECORD,
         "TChecker's exact worst case on the scaled I2C / UART-rx shapes "
         "under nondeterministic AND lowest-index ties (ruling Z4)",
         "model/a2/zone/run_z.py",
         "TChecker tck-reach -a reach (WSL), tie_mode nondet and index"),
    Site("model/a2/jitter_instances.py", "LJ_CHARGE_ONCE", LIVE,
         "the retracted 'charge once' pyRTA framing's answers on the LJ lanes",
         "model/a2/gate_pyrta_jitter.py",
         "pyRTA @ 1f3a649 (bound_charge_once)",
         "recomputed and compared by gate_pyrta_jitter arm 4 under run_a2"),
    Site("model/gate_spuri_candidates.py", "SWEEP", LIVE,
         "the deterministic no-jitter sweep: lane-instances, and how many the "
         "old candidate search fell short on",
         "model/gate_spuri_candidates.py",
         "seed 3, 3000 trials",
         "recomputed every run; drift is red"),
    Site("model/gate_sda_hold.py", "W5_FOUND", LIVE,
         "ruling W's recorded setup findings (data moves with SCL released "
         "on ckhold_over at 60 MHz; the i2cframe pins retired as phase luck, "
         "Wilson 11-04), which M_NO_HOLD_GATE must reproduce",
         "model/gate_sda_hold.py",
         "SPEC §24 (measured at cd57eee, before W1), iverilog, 60k cycles, "
         "SEED=1",
         "re-measured in the same run under the mutant and compared; drift is "
         "red, because W5's claim is that the mutant REPRODUCES these"),
    Site("test/gate_coverage.py", "TOGGLE_CEILING", RECORD,
         "uncovered TOGGLE points per file -- the ratchet the coverage gate "
         "holds, which may only fall",
         "test/coverage_sweep.sh",
         "the sweep as pinned: 25 arms over 12 benches at "
         "+verilator+rand+reset+0, PINNED Verilator 5.053 from OSS CAD "
         "Suite 2026-09-30 -- the ceilings are EXACT POINT COUNTS and 5.053 "
         "emits ~2x the toggle points of 5.032, so the release is part of "
         "the number",
         "⛔ MEASURED, NOT CHOSEN, and that distinction is the whole value of "
         "the number: a ratchet seeded from a guess permits a regression up "
         "to the guess. ⚠ Toggle is ratcheted rather than adjudicated point "
         "by point because there are ~390 uncovered toggle points against 37 "
         "line/branch ones, most of them top bits of wide buses that the "
         "parameter set cannot reach -- and 390 written reasons would bury "
         "the 37 that name real behaviour. The ruling's named subjects "
         "(branches, FSM states, opcode arms, peer branches) are all "
         "line/branch points, and those ARE adjudicated individually"),

    Site("model/gate_flow_netlist.py", "EXPECT_TIED", RECORD,
         "tied-reset (unreset) flop bits per declared register group in the "
         "HARDENING FLOW's PDK-mapped netlist -- 2048 + 64 + 24 + 8 + 8 + 1 "
         "= 2153, which must equal the local audit's unreset count",
         "model/gate_flow_netlist.py",
         "set PE_FLOW_NETLIST to a harden's "
         "logs/runs/wokwi/06-yosys-synthesis/"
         "tt_um_protocol_emulator.nl.v.json and PE_NETLIST_JSON to the local "
         "netlist, then run the gate: it PRINTS the per-group tied counts it "
         "measured beside the expected ones, so the number is remade on "
         "every run rather than merely compared",
         "⛔ MEASURED FROM THE ARTEFACT, and it is a PARTITION rather than a "
         "list of interesting groups: the gate requires these counts AND "
         "requires them to account for every tied bit with no residue. "
         "Checking only the four groups the ruling named would let one extra "
         "tied flop land anywhere else and still pass, which is exactly the "
         "must-fire. ⚠ THE TOTAL IS NOT STORED HERE -- it is read from the "
         "local netlist at run time, because an expectation recorded on both "
         "sides passes while both sides drift together. ⭐ The `u_eng.fix: 1` "
         "entry is the `pslot` alias by the concatenation identity "
         "fix = {pl, pslot}; `pslot` does NOT survive into the mapped "
         "netlist as a name, so a check spelling it would pass vacuously"),
    Site("model/gate_lane_cert.py", "PRICE_DEBT", LIVE,
         "check 23's tracked pricing debt: (path, image, lane, opcode) -> owner",
         "model/gate_lane_cert.py", "n/a -- check 23 reprices every word every run",
         "⛔ DEBT, NOT AN EXEMPTION: owed to agent 1's lanes_of fix (route through "
         "dispatch_delay, 11-22). Exact both ways -- an unlisted disagreement is red, and "
         "an entry no longer seen is red (must-fire M_LC_PRICE_DEBT_STALE), so the table "
         "empties in the commit that fixes lanes_of"),
    Site("model/gate_lane_cert.py", "EDF_HFREE_OWED", LIVE,
         "check 22e's owed set: EDF writebacks short of gap >= Rr + 2, (image, lane base word, word)",
         "model/gate_lane_cert.py", "n/a -- check 22e recomputes every EDF writeback gap every run",
         "⛔ OWED, NOT AN EXEMPTION (Nate 12-20, ruling 2a): uart_tx_real's UART-rx lane, its two "
         "ARM-successor words; the window route holds on every word; revisit. EMPTY since 12-24 "
         "(Nate, option 2): uart_tx_real_image.hex is uncertified under the slot charge, so its "
         "words are no longer evaluated -- the claim is withdrawn, not the debt paid. Exact both "
         "ways -- an unlisted short is red, and an owed word no longer short is red"),
    Site("model/premises.py", "SPI_WITNESSES", LIVE,
         "the SPI master premises' hardware witnesses, one per mode (PICO_SPI_SCK / "
         "PICO_SPI_TCSS, mode 0, 12-20; PICO_SPI_SCK_M1 / PICO_SPI_TCSS_M1, mode 1, 12-23; "
         "_M2 / _M3, modes 2 / 3, 12-24): SCK period / high / low and t_CSS minima, the "
         "analyser quantum, frames, mode, first edge, rate, probe map -- read off the B12 "
         "HW-SB5 run-5, the mode-1 rerun and the 12-24 mode-2 / mode-3 captures (SHA-256 pinned)",
         "model/gate_spi_premise.py", "n/a -- P1 re-derives every number from the pinned "
         "capture every run (spi_premise.witness)",
         "⛔ EACH IS A MEASUREMENT OF ONE SETTING: 500 kHz, one mode each (0-3). The certificate's "
         "bounds are each number less one quantum (spi_premise.bounds, keyed on the lane's "
         "mode); a stored number the capture does not give is red (must-fires M_SP_TCSS_WRONG / "
         "M_SP_SCK_WRONG), and a premise of one mode on another mode's wire, or a witness whose "
         "first edge is the wrong polarity, is refused (M_SP_MODE_UNCHECKED)"),
    Site("model/gate_lane_cert.py", "RESTART_EXEMPT", LIVE,
         "check 20's declared route (b) exemption: (image, word) -> (owner, ruling, clears by)",
         "model/gate_lane_cert.py", "n/a -- check 20 recomputes the restart margins and "
         "lane_cert.route_b_margin every run",
         "⛔ A DECLARED EXEMPTION (Wilson 12-01, option 1), scoped to the USB-lane words "
         "pe_isa.pos4_lifted names; a row is exempt only while its route (b) bound holds "
         "(must-fire M_LC_RB_BOUND_FAIL). Exact both ways. Cleared after lock by option 3 "
         "(the Lean restart theorem extended to lifted words), then removed"),
    Site("model/lane_cert.py", "ROUTE_B_MEASURED_MIN", RECORD,
         "POS-4 route (b): the least cycles the handshake FT ARM's edge word landed before "
         "the host's SOP edge, over all 25 run_usbaddr scenarios and run_usbrst",
         "test/run_usbaddr.py", "0d2e886 (W3 MEASURED lines; run_usbrst likewise)",
         "reported beside the route (b) bound in check 20's exemption lines; it never "
         "exempts anything (the bound does). Re-run run_usbaddr / run_usbrst after any change "
         "to the handshake wait or the slot buffer"),
]

# ⛔ Collections that carry numbers but are SPECIFICATIONS, not measurements:
# a pin map, a lane table, a condition list. They are excluded BY NAME rather
# than by a pattern, because a silent filter is how a coverage measure starts
# over-reporting itself as complete. Each name here is a claim that the thing
# is an input to the design, not an observation of it.
# ⚠ BUILT FROM THE SCRAPER'S OUTPUT, NOT FROM A GREP. The first version of
# this list was assembled from a text search and 10 of its 32 names were never
# scraped at all -- the exclusion list had drifted out of contact with the tree
# before it was ever committed, which is why the stale-exclusion check below
# exists and why it fired immediately.
SPEC_SYMBOLS = {
    # ⭐ 12-20: the premise REGISTRY -- citations, not measurements: its digits are in labels and
    # prose (dates, "500 kHz", "mode 0", "USB 2.0", part names) and in SHA-256 pins of the
    # sources. The measured numbers a premise rests on live in `SPI_WITNESSES` (a LIVE site
    # above, re-derived from the pinned capture by gate_spi_premise).
    ("model/premises.py", "REGISTRY"),
    # ... and spi_premise's FIRST_EDGE_BY_MODE (12-23): the SPI mode definition (CPOL/CPHA: the
    # first SCK edge out of idle rises in modes 0-1, falls in 2-3) -- the standard's, not a
    # measurement; the witness's own first edge is read off its capture and checked against it.
    ("model/spi_premise.py", "FIRST_EDGE_BY_MODE"),
    # ... and its PIDS_BY_MODE (12-24): SPI mode -> the premise IDs for that mode -- a citation
    # table; its numbers are the mode numbers 0-3. The witnesses' numbers are SPI_WITNESSES (LIVE).
    ("model/spi_premise.py", "PIDS_BY_MODE"),
    # ⭐ v2 step 2 (10-25): three tables that are INPUTS, not observations --
    # the declared-STALE reasons (their numbers are words like "200k" and
    # "v2" in prose), the reserved opcodes' NUMBERS (the ISA's own spec, 8-21,
    # refused until built), and the mutant descriptions (which name banks and
    # rows, "bank 3", "w + 1", in their text).
    ("model/stale_records.py", "DECLARED"),
    # ... and its DEBT table: each declared gate's owner and green-by point
    # (dates and durations in prose -- "due 11-13", "~5 h"), declarations too
    ("model/stale_records.py", "DEBT"),
    # ... and its REVIEWED_EDITS (Wilson 11-21): path -> (git blob sha of the reviewed content,
    # the reason and the ruling) -- declarations too; the numbers are hex digits of the blob,
    # commit ids and dates in prose. Staleness is stale_records' self-test (each entry's blob
    # must equal the file on disk) and _inside (a further edit moves the blob: FAIL).
    ("model/stale_records.py", "REVIEWED_EDITS"),
    # ... and its AFTER_LOCK (DEF-15, 12-05): gate -> the docs/V2_PLAN.md row that owns it after the
    # lock; the numbers are plan-row ids ("PHY-5", "LATER-7"). Checked by after_lock_problems.
    ("model/stale_records.py", "AFTER_LOCK"),
    ("test/pe_isa.py", "RESERVED_OPCODES"),
    # A4 piece 5 (12-01): the replay's decode of the RTL trace's state columns -- the
    # dispatcher / port state ENCODINGS, pe_engine.v's own localparams (ST_IDLE / ST_DRIVE /
    # ST_WB = 0 / 1 / 2, P_SCAN..P_CAP = 0..3): an input to the decode, not an observation
    ("model/replay_k6.py", "PST"),
    ("test/run_mutants.py", "MUTANTS"),
    # the bench set's EXCLUSIONS: written reasons a bench is not swept (their
    # numbers are prose -- "v1", "v2", "item 5"), declarations, not observations
    ("test/benchset.py", "EXCLUDED"),
    # ⭐ The clocked phase model's PROGRAMS: the ACTION SHAPES it runs its
    # invariants over -- the corpus lanes, a full 4-byte FRAM write, a random
    # read with repeated START. The numbers are BIT COUNTS the protocols
    # require (8 for a byte, 1 for an I2C ACK slot), so they are inputs to the
    # model, not observations of it. ⛔ WHAT THE MODEL *MEASURES* -- the
    # dispatch count per action -- is NOT stored anywhere: it is computed by
    # running the machine and emitted to `test/clocked_bounds.vh`, which is why
    # there is no RECORD entry to pair with this exclusion.
    ("model/clocked_phase.py", "PROGRAMS"),
    # ⭐ RULING RC: the re-certification's CLASSES -- which lanes of which image
    # are certified as I2C, as SPI, or declared not certifiable. The numbers
    # are LANE INDICES naming a program's lanes, not measurements; what the
    # gate measures (sigrok's bytes, the wire's) is computed every run.
    ("test/run_recert.py", "I2C"),
    ("test/run_recert.py", "SPI"),
    ("test/run_recert.py", "RX_ONLY"),
    # ⭐ RULING SP1: the BYTES a real SPI FRAM transaction sends (opcodes,
    # address, data) and the ones it must read back -- inputs to the program
    # and its verdict, not observations; what is measured is sigrok's decode.
    ("test/corpus.py", "FEEDS"),
    # ⭐ RULING CE2: the SPI MODE TABLE -- which (CPOL, CPHA) a clean SPI lane
    # is in with CLK_INV clear or set. The numbers are the mode bits the SPI
    # convention defines, inputs that tell sigrok how to decode; what is
    # measured (the mode the wire's idle level and edges actually show) is
    # computed every run by `cs_modes`.
    ("test/run_spifram.py", "CPOL_CPHA"),
    # ⭐ RULING CDC5: the CDC gate's PIN TABLES -- which input bits enter
    # through which synchronizer (`SYNC`) and which are qualifier-sampled data
    # (`QUALIFIED`). The numbers are pin INDICES of the TT pinout, inputs to
    # the rule; what the gate measures (every input's cone in the netlist) is
    # computed every run.
    ("model/gate_cdc.py", "SYNC"),
    ("model/gate_cdc.py", "QUALIFIED"),
    # ⭐ WILSON'S UART RULING: the BAUD ERRORS the UART-rx program is held to
    # (-3, -2, 0, +2, +3 %, per-mille). A specification -- the real-world
    # tolerance the ruling names -- and an input to the peer; what is measured
    # is whether every byte arrives, computed every run.
    ("test/run_uartrx.py", "ERRS"),
    # ⭐ CE5 (1-Wire): the DS18B20 TRANSACTION -- command bytes (33h, CCh,
    # 44h, BEh, from the datasheet's command set) and byte counts (8-byte
    # ROM, 9-byte scratchpad). A protocol specification, an input to the
    # program; what is measured is what the part answers.
    ("model/pe_proto.py", "DS18B20_TXN"),
    # ⭐ CE5: the ROM the peer model is BUILT with (family 28h + a serial):
    # an input to the peer, the expected value of the transfer; its CRC byte
    # is computed every run, never stored.
    ("test/run_onewire.py", "INTENDED_ROM56"),
    # ⭐⭐ UM10204's TIMING MINIMA, TRANSCRIBED. These are REQUIREMENTS the
    # design is measured against, so they are inputs in the strongest sense --
    # the whole point of the gate that holds them is that nothing in this repo
    # may derive or adjust them. ⛔ AND THEY CANNOT BE PAIRED WITH A RECORD
    # ENTRY, which is a real weakness rather than an oversight: UM10204 is
    # third-party copyright and `refs/` is gitignored with the guard committed,
    # because the submission is open source. So there is no artefact here from
    # which the numbers could be remade on every run, the way `EXPECT_TIED` is
    # remade from a netlist. They are hand-carried, and `gate_um10204.py` says
    # so in its header and in its output. ⭐ ONE INDEPENDENT CROSS-CHECK
    # EXISTS: the t_LOW minima give d >= 25 / 65 / 235 at 50 MHz, which were
    # derived separately in the ruling that ordered the gate -- two routes to
    # the same three numbers, which a transcription slip would have had to
    # survive twice.
    ("model/a2/gate_um10204.py", "UM10204"),
    # ⭐ THE SAME TABLE'S MAXIMA -- `t_VD;DAT` and `t_r` per mode. They bound
    # the data hold from ABOVE, and they are requirements for exactly the same
    # reason the minima are: transcribed from UM10204, not derivable here, and
    # nothing in this repo may adjust them. ⛔ THEY EXIST BECAUSE A FLOOR
    # WITHOUT A CEILING IS HALF A REQUIREMENT: with only the minima the gate
    # would accept any hold above 15 cycles, including one long enough to push
    # the data change past the next clock rise -- a worse defect than the one
    # the hold fixes.
    ("model/a2/gate_um10204.py", "UM10204_MAX"),
    # ⭐ R2's expected-lane rule (10-23): which sections cover which arms, and
    # what "measured" means in each. A SPECIFICATION -- its digits are section
    # labels (§1, §4b) and the I2C mode code 0 -- with nothing observed in it;
    # the lanes it expects come from each arm's image headers at run time.
    ("model/a2/gate_um10204.py", "SECTION_LANES"),
    # ⭐ gate_except's ALLOW: (file, function, handler statement) -> the reason a
    # broad handler is not a swallow. A SPECIFICATION of reviewed code; its
    # digits are in the quoted statements and the prose (dates, `rc = 1`).
    # It crossed the 3-number line when a reason gained a date (10-24).
    ("model/gate_except.py", "ALLOW"),
    # ⭐ PHASE COVERAGE (10-25): the registry's per-bench classes and floors
    # (a SPECIFICATION each runner's PHASE_FLOOR is held to), and the two
    # sweeps' DESIGNS -- the I2C delays swept and the 1-Wire union claim --
    # stated before their runs (phasecov_prediction.txt), not readings.
    ("model/phase_coverage.py", "ROWS"),
    ("test/sweep_i2c_delay.py", "DELAYS"),
    # ⭐ THE DELAY SPAN THE HIGH-PHASE INSTRUMENT SWEEPS. An experiment design,
    # not an observation: four periods spanning 13x, chosen because the defect
    # being caught was a high phase that did not move with `d` AT ALL, and a
    # single delay cannot distinguish "t_HIGH = d" from "t_HIGH happens to
    # equal d here". ⛔ What the instrument MEASURES -- t_HIGH and t_LOW per
    # lane -- is not stored anywhere: it is written to the phase JSON by
    # `test/measure_phases.py` on every run and adjudicated from there, which
    # is why there is no RECORD entry to pair with an exclusion either.
    # ⭐ (Wilson 11-03) `CKOD_DELAYS` is no longer a stored table at all: it is
    # derived from UM10204 in real time at the target's clock, so it needs no
    # exclusion.
    # ⭐ Ruling DT-C's must-fire subject: a program DESIGN (searched, the
    # search recorded beside it), not an observation -- what it measures is
    # written to probe_a2/a2.json by test/a2_run.sh on every run.
    ("test/make_smoke_image.py", "CKHEAVY_CLOCKED"),
    # ⭐ The exact-witness INSTANCES of rulings Y-R and Z: lane sets chosen
    # for what they stress, inputs to TChecker / pyRTA / our recurrence. The
    # verdicts on them are the RECORD sites above.
    ("model/a2/jitter_instances.py", "Z_INSTANCES"),
    # ⭐ ruling A3: which interferer produces our recurrence's pessimism on
    # which subject -- lane NAMES (the digits are in "400 kHz"), a mapping to
    # the TChecker records, not a measurement.
    ("model/a2/gate_pin_subsets.py", "Z4_SHAPES"),
    ("model/a2/jitter_instances.py", "LJ_INSTANCES"),
    ("model/a2/jitter_instances.py", "TIE_INSTANCES"),
    # ⭐ THE I2C MODE RATE CEILINGS -- 100 kHz, 400 kHz, 1 MHz. These are what
    # the mode NAMES mean, not observations of anything, and they are the
    # loosest kind of input: an I2C mode is a MAXIMUM rate, so a slower clock
    # is a legal clock of that mode and only the upper edge constrains. ⛔ They
    # sit beside `UM10204`'s minima for the same reason that table does -- a
    # requirement the design is measured against, which nothing here may
    # derive or adjust.
    ("model/a2/gate_clocked_lane_a2.py", "MODE_MAX_HZ"),
    # ⭐ THE NO-LITERALS GATE'S SEARCH SHAPES (Wilson 11-03): regexes for the
    # ways a typed 50 MHz has been written (the Hz literal, the float form,
    # the bench delay, the us divide) -- the digits are the PATTERNS being
    # banned, not values used.
    ("model/gate_clock_literals.py", "SHAPES"),
    # ⭐ THE 1-WIRE BENCH WITNESS'S INPUTS. `WINDOWS` is the DS18B20
    # datasheet's timing windows (19-7487 Rev 6, the same numbers
    # test/ds18b20_model.v quotes) -- requirements the record is measured
    # against, like UM10204 above. `PROBE_ROM` is the probe's serial number
    # (Wilson 10-17), a fact about the part, re-checked against the wire and
    # the PC every run. `WRITES_PER_RESET` is the transaction's shape
    # (33 | CC 44 | CC BE), an input. Nothing in the three is observed.
    # ⭐ THE SPI-TARGET WITNESS'S INPUTS (build plan B2-B4). `T_EXT_HZ` is the
    # master's CLAIMED maximum SCK RATE per image (1 MHz, 500 kHz; cycles at
    # the target's clock are derived, Wilson 11-03),
    # keyed by the image's own sha -- a declaration the lane's period is taken
    # FROM, never a measurement. The runner's `IMG`, `WITNESS` and `MUSTFIRE`
    # are stimulus: image names, modes, SCK half-periods, transaction counts
    # and host timings. Every verdict is re-measured from the bench each run.
    ("model/a2/program_a2.py", "T_EXT_HZ"),
    ("test/run_spitgt.py", "IMG"),
    ("test/run_spitgt.py", "WITNESS"),
    ("test/run_spitgt.py", "MUSTFIRE"),
    ("model/gate_onewire_hw_witness.py", "WINDOWS"),
    ("model/gate_onewire_hw_witness.py", "PROBE_ROM"),
    ("model/gate_onewire_hw_witness.py", "WRITES_PER_RESET"),
    # ⭐ The degenerate-field audit's two tables. `TABLE` is the enumerated
    # verdict per (opcode, field, degenerate value) and `DELIBERATE` names the
    # must-fire images that trip a refusal ON PURPOSE. Both are
    # SPECIFICATIONS -- a statement of what is legal and which programs are
    # intentionally illegal -- not measurements of the design. ⚠ The numbers a
    # reader sees in them are field VALUES (0, 15, PIN_NONE) quoted from the
    # ISA, which is an input to the design; nothing in either table is
    # observed, so there is no run to check them against.
    ("model/gate_degenerate_fields.py", "TABLE"),
    ("model/gate_degenerate_fields.py", "DELIBERATE"),
    # instance / lane / pin definitions -- inputs to the design
    ("model/a2/a2_close.py", "REQUIRED"),
    ("model/a2/frontier.py", "LANE_SPEC"),
    ("model/a2/task_model.py", "LANES"),
    ("model/a2/gate_differential.py", "LANES"),
    ("model/a2/gate_twin_pair.py", "TWINS"),
    ("model/a2/jitter_instances.py", "JINSTANCES"),
    ("model/a2/gate_pin_subsets.py", "PINS"),
    ("model/a2/gate_pin_subsets.py", "PINS_DIR"),
    ("model/a2/gate_load_pin_safety.py", "PINMAP"),
    ("model/a2/gate_load_pin_safety.py", "SERIAL_BITS"),
    ("model/a2/gate_encoding_f1.py", "PIN_MAP"),
    ("model/a2/gate_encoding_f1.py", "TRANSACTIONS"),
    ("model/a2/gate_admissibility_1_6.py", "CONDITIONS"),
    ("model/a2/gate_spec_freeze_s2.py", "CUT_FIELDS"),
    ("model/a2/grid_quantization.py", "EDGES"),
    ("model/a2/gate_microarch_1_3.py", "UNPIPELINED"),
    ("model/a2/gate_microarch_1_3.py", "PIPELINED"),
    ("model/a2/gate_microarch_1_3.py", "CANDIDATES"),
    ("model/part1_param_contract.py", "FORBIDDEN_LITERALS"),
    ("model/part1_param_contract.py", "REQUIRED_PARAMS"),
    ("model/sram_spike.py", "MACROS"),
    ("model/ta01b/uart_stream.py", "STREAM_DEFAULT"),
    ("model/gate_reverse_trace.py", "LANE_CFG"),
    ("test/make_smoke_image.py", "FIVE_STRESS"),
    # ⭐ `CKHOLD_POINTS` IS AN EXPERIMENT'S DESIGN AND THE NUMBERS ARE OFFSETS,
    # not values: -1, 0, +1 AROUND a boundary this file does not store. The
    # boundary itself is `SDA_HOLD`, which lives in `src/pe_engine.v` and is
    # read through `model/hold_bound.py` -- so there is nothing here to drift
    # from the design. ⛔ THE OFFSETS ARE THE POINT: a refusal tested only
    # below its boundary passes against a guard written `<` when the design
    # says `<=`, which is why `at` (offset 0) must refuse and `over` (+1) must
    # run.
    ("test/make_smoke_image.py", "CKHOLD_POINTS"),
    # ⭐ `CKDENSE_DELAYS` IS AN EXPERIMENT'S DESIGN, NOT A RESULT: the delays
    # of ruling S's must-fire subject, chosen to make a FEASIBLE program
    # heavier than `corpus_i2c`. The RESULTS -- its per-lane budgets and its
    # measured lateness -- are derived (`test/clocked_a2_bounds.json`, held
    # current by `gate_a2_program`) and measured (`test/a2_run.sh`), never
    # stored here.
    ("test/make_smoke_image.py", "CKDENSE_DELAYS"),
    # ⭐ `CKHALF_DELAYS` IS CE1's PHASE-INSTRUMENT DESIGN (S1g, 10-22): the four
    # HALF_HIGH delays `--ckhalf` builds (82 = run_ckack's derived Fm point,
    # 470 an Sm point), moved to one constant so model/v3_table.py registers
    # the image through the same call. What it MEASURES -- t_HIGH / t_LOW per
    # lane -- goes to the phase JSON every run and is adjudicated by
    # `gate_um10204`, never stored here (as `CKOD_DELAYS` above).
    ("test/make_smoke_image.py", "CKHALF_DELAYS"),
    ("test/gate_corpus_trace.py", "COLS"),
    # ⭐ `PAD_COLLISION` IS A NAMED-EXEMPTION LIST (ruling P5), like
    # `gate_degenerate_fields.DELIBERATE`: an image, the LANES of it that
    # collide with the pad override, and why that is intended. Its numbers are
    # lane indices and the pin numbers quoted in the prose -- not a
    # measurement. ⛔ STALENESS IS CAUGHT WHERE IT MEANS SOMETHING, not here:
    # `audit_pad_collisions` reds on an undeclared collision, on a declared
    # lane set that no longer matches, AND on a declaration whose image no
    # longer collides at all. The pin numbers themselves come from
    # `src/project.v` through `_assert_rtl_agrees`, so they cannot drift from
    # the RTL either.
    ("test/corpus.py", "PAD_COLLISION"),
    # ⭐ N1's NAMED-EXEMPTION LIST, the same kind as `PAD_COLLISION`: image,
    # the conditions it breaks, why. Its numbers are delays and utilisations
    # quoted in the prose. Staleness is caught where it means something --
    # `audit()` reds on an undeclared condition AND on a declared one that no
    # longer holds, both derived from the image itself.
    # ⭐ SP2/P4: MOVED, unchanged, to the one registry `model/nonadmissible.py`.
    ("model/nonadmissible.py", "NON_ADMISSIBLE"),
    # the slot-buffer coverage images' N1 declarations (Wilson 11-24), merged into
    # NON_ADMISSIBLE: the same kind -- its numbers are the runner shapes quoted in
    # the prose (dw_image arguments, timeouts), and N1's audit holds each declared
    # condition against the image itself.
    ("model/nonadmissible.py", "COV_SLOTBUF"),
    # ⭐ SP2/P4's TIMING-EXEMPTION REGISTRY, the same kind: image, the switch
    # it may take, why. Its numbers are the delays quoted in the prose (d = 7,
    # 25) and "HS + 2". Staleness is caught where it means something:
    # `registry_problems` reds an exemption without an N1 QUEUE declaration,
    # N1's audit reds a QUEUE that no longer holds, and `no_rta_problems` reds
    # a NO_RTA_BUDGET membership that differs.
    ("model/nonadmissible.py", "TIMING_EXEMPT"),
    # ⭐ WF1's wire-feed REGISTRY: the same kind -- per-image reasons whose
    # numbers (T = 434, a 50-cycle slot, "4 bytes") are quoted in prose.
    # Staleness is caught where it means something: `gate_wire_feed.audit`
    # reds an entry on an exempt, absent or no-feed image, derived from the
    # image itself.
    ("model/gate_wire_feed.py", "REGISTRY"),
    # ⭐ ... and its PUBLISHED-lanes table: lane NAMES (115200, 1 MHz, 400 kHz
    # are the published ratings, restated as labels) and gap prose; staleness
    # is `published_problems` (a WITNESS claim must point at a witnessed image).
    ("model/gate_wire_feed.py", "PUBLISHED"),
    # ⭐ the readiness registry (Wilson 11-17): rule ids, statuses and Lean
    # theorem NAMES -- its "numbers" are digits inside names (p1b2_..., ft_merge)
    # -- not results. Staleness is gate_lane_cert check 13 (a proved rule's
    # theorems at the Lean gate, every emitted rule registered and exercised).
    ("model/branch_budget.py", "READY_RULES"),
    # ⭐ the run-level contract list (Wilson 11-19): RTL contract ids (K1-K7),
    # what each does in prose (depth-2, PC+1) and Lean theorem NAMES -- its
    # "numbers" are digits inside names and prose, not results. Staleness is
    # gate_lane_cert check 21 (every contract premise mapped, every contract
    # with a registered or owed must-fire).
    ("model/rtl_contracts.py", "RTL_CONTRACTS"),
    # The same file's premise map and milestone registry (Wilson 11-19, K8 and
    # slot_on_composition): digits in step labels and prose ("f+1", "L1",
    # "2 cycles"), not results. Staleness is check 21 (composition_problems:
    # proved steps' theorems at the Lean gate, the milestone not proved early).
    ("model/rtl_contracts.py", "CONTRACT_PREMISES"),
    ("model/rtl_contracts.py", "COMPOSITION"),
    # ⭐ WF2 round 2: V3's table generator. GENERATED names each runner's
    # on-the-fly image and calls the runner's OWN builder (its "numbers" are
    # builder arguments such as T_MIN 232, d = 60, d = 4 -- inputs, not
    # results); ALLOW is the loosening-override allowlist (field codes and
    # the declared underrun mode), each with its reason; FIELD names the codes.
    # Staleness is caught where it means something: gate_wire_feed regenerates
    # test/v3_table.vh and requires it identical, and the bench reds any
    # unknown image or non-allowlisted loosening.
    ("model/v3_table.py", "GENERATED"),
    # ⭐ 10-22 (audit item 1): run_rxbw's sweep delays -- builder ARGUMENTS of
    # the same kind as GENERATED's (make_smoke_image --rxfast d), inputs, not
    # results; staleness is caught the same way (V3 reds an unknown image).
    ("model/v3_table.py", "RXBW_SWEEP_D"),
    # the same kind for run_dstar_check (Wilson 11-12b): its sweep points and
    # sub-D* control arm -- inputs, not results; an unregistered one is V3-red
    ("model/v3_table.py", "DSTAR_D"),
    ("model/v3_table.py", "DSTAR_ARM_C"),
    # a2/dstar (12-24): the fixed sweep's tight-point deadlines and sub-D* controls -- builder
    # arguments, inputs, not results
    ("model/v3_table.py", "DSTAR_TIGHT_DL"),
    # (DSTAR_CTRL_D left this list 12-26: 98ff9b07 cut it to two numbers, (19, 18), below the
    # scraper's floor of three, so its exclusion was stale)
    ("model/v3_table.py", "ALLOW"),
    ("model/v3_table.py", "FIELD"),
    # ⭐ SP2/P1's TEXT ANCHORS into src/pe_engine.v: Verilog substrings whose
    # "numbers" are widths and bit literals ({BPW-1}, 1'b1) -- identifiers of
    # RTL text, re-found in the RTL on every run by `count_ranges.anchors`.
    ("model/count_ranges.py", "ANCHORS"),
    # ⭐ P3's TEXT ANCHORS (Wilson, the uniform park rule): the same kind --
    # Verilog statements whose "numbers" are widths and literals (4'd8,
    # HDR_BYTES*8-1), re-found in the RTL on every run by `park_class.anchors`.
    ("model/park_class.py", "ANCHORS"),
    # ⭐ SP2/P1's RULED TABLE (Wilson): the count ranges as ruled, checked
    # EQUAL to the derivation from the RTL every run -- an input to compare,
    # never the source pe_asm reads.
    ("model/gate_count_ranges.py", "RULED"),
    # ⭐ P6's RECORD OF THE pyRTA WITNESS: a commit, a date and the five r_i it
    # reproduces at that commit. Not a measurement this file holds: the hash
    # is checked equal to the ENFORCED pin (`pyrta_src.PINNED_COMMIT`) by
    # `lane_digest.selftest`, and the r_i are what `gate_pyrta` prints at the
    # pin -- re-run under `run_a2.py`.
    ("model/a2/lane_digest.py", "PYRTA_PIN"),
    # ⭐ RD1's WITHDRAWN-CLAIM LIST: patterns, each with the ledger entry that
    # withdrew it. Its "numbers" are the 8 in `J = 8` and the digits of the
    # ledger hashes -- identifiers of a retraction, not measurements. Priced in
    # `readme_check()` by re-inserting the J = 8 row.
    ("model/gate_stored_numbers.py", "WITHDRAWN"),
    # ⭐ RULING CJ's RETIREMENT REGISTRY: file -> successors + a pointer whose
    # "numbers" are ledger hashes and the claims it names (C = 2/3, J = 8/1,
    # D* = 20, 8/8 opcodes). Every figure is owned by the successor gate the
    # pointer names, each of which is checked to RUN.
    # ⭐ RULING MU's CLOCKED MUTANT FAMILY: stimulus (image, peer) and the
    # assertion each must die of. Its numbers are layer labels ([A1], [A2],
    # [R4a]) inside the expected messages -- inputs, re-judged every run.
    ("test/run_mutants.py", "CLOCKED_MUTANTS"),
    # ⭐ RULINGS K/U's GATE TABLES: `CLASS` and `DATA` are opcode codes (the
    # ISA's own numbering, plus 8 = the 1-bit SHIFT and 9 = unattributed),
    # and `IMAGES` lists which classes each image must exercise. Inputs, not
    # measurements -- the measured holds are re-read from Layer H every run.
    ("model/gate_sda_hold.py", "CLASS"),
    ("model/gate_sda_hold.py", "DATA"),
    ("model/gate_sda_hold.py", "IMAGES"),
    # ⭐ A MUST-FIRE'S STIMULUS (WF2 #8): four payload bytes chosen so bit 0
    # and bit 7 are 0, which drives SDA low before every ACK release -- the
    # condition `M_SHIFTIN_UC_UNHELD` needs. Inputs; nothing is concluded
    # from their values.
    ("model/gate_sda_hold.py", "UC_FEED"),
    # ⭐ THE COVERAGE SWEEP'S TWO DECLARATIONS, and neither holds a
    # measurement. `benchset.CONFIG` is STIMULUS -- plusargs, cycle budgets
    # and the per-lane delay vectors handed to `make_smoke_image.py` -- i.e.
    # inputs to the design in exactly the sense this list is for. And
    # `gate_coverage.CLASSIFIED`'s numbers are SOURCE LINE ANCHORS: every one
    # is a line in `pe_engine.v`, `project.v` or a peer model that a waiver
    # points at. ⛔ Staleness in both is caught where it means something
    # rather than here: `benchset.plan()` fails if an image or source is
    # absent, and `gate_coverage.check_stale` fails on an anchor the merged
    # coverage does not contain -- which is what a moved line looks like.
    ("test/benchset.py", "CONFIG"),
    # ⭐ `SHARED_INCLUDE_DEFAULTS` IS A RUN CONDITION, NOT A MEASUREMENT: the
    # default value a shared include's plusarg takes on the benches that do not
    # override it. ⛔ IT EXISTS BECAUSE THE SCANNER COULD NOT SEE `A2BOUND` --
    # a digit in the name defeated its pattern -- so the number here (0) is the
    # declaration of a stimulus, in exactly the sense `CONFIG` above is, and
    # staleness is caught where it means something: a bench that stops
    # including the file loses the excuse, which `includes_file` enforces, and
    # the gate's own must-fire checks that the scanner still sees both names.
    ("test/benchset.py", "SHARED_INCLUDE_DEFAULTS"),
    ("test/gate_coverage.py", "CLASSIFIED"),
    # ⭐ ANCHOR_TEXT is the same thing one step further: a line number and the
    # SOURCE TEXT that line must still read as. Its numbers are anchors, not
    # measurements, and drift in them is caught by `check_anchors` -- which
    # names expected vs found -- rather than by an audit here.
    ("test/gate_coverage.py", "ANCHOR_TEXT"),
    # ⭐ THE CAPACITY BOUND'S CITATION (Wilson 11-29): `CAPACITY_BOUND_POINTS`
    # names 8 toggle points (signal[bit]:edge -- the digits are bit indices)
    # with their UNREACHABLE reasons, and `CAPACITY_PINS` is VERBATIM RTL /
    # golden text (CAP_BITS = 384 * 8, RATE_FLOOR = 25'd8, the record-length
    # lines) that `check_capacity_bound` re-finds, exactly once each, in the
    # source on every run -- the same kind as count_ranges.ANCHORS. Not
    # measurements: a constant that changes turns all 8 entries red there,
    # with three must-fires (CAP_BITS 3200, RTL floor 4, golden floor 4).
    ("test/gate_coverage.py", "CAPACITY_BOUND_POINTS"),
    ("test/gate_coverage.py", "CAPACITY_PINS"),
    # ⭐ THE DIVIDER BOUND'S CITATION (VER-3, 12-08): `DIVIDER_PINS` is VERBATIM RTL
    # text with its copy count (the widths, the hit rule, the four divisor loads,
    # where refine 2's p16 comes from) and `DIVIDER_WRITERS` counts the writers of
    # dv_d / dv_r / p16; `check_divider_bound` re-finds both in the source on every
    # run. Not measurements: a change turns all 24 DIVIDER_BOUND_POINTS red there,
    # with six must-fires (CAP_BITS 3328 / 3200, p16 20 bits, a 5th divisor,
    # p16 not REF1's, the RB walk not at bp).
    ("test/gate_coverage.py", "DIVIDER_PINS"),
    # ⭐ THE STRUCTURAL TOGGLE POINTS' CITATION (V21-8, 12-12): `STRUCTURAL_PINS` is VERBATIM RTL (tinc,
    # pw_18a / pw_18b, pw_on, pw_min) that check_structural requires exactly once; the digits are widths and
    # literals of those lines, not measurements. A change turns all 43 STRUCTURAL_POINTS red there, with two
    # must-fires (pw_min's line edited, a reason cut to one word).
    ("test/gate_coverage.py", "STRUCTURAL_PINS"),
    ("test/gate_coverage.py", "DIVIDER_WRITERS"),
    # ⭐ THE FALLBACK LADDER'S DEAD_CONFIG KEYS (81e1088; ruled (c), Wilson
    # 11-29): five (file, line, kind, arm) coverage keys, each with the switch
    # it belongs to. Line ANCHORS like CLASSIFIED's, drift caught by
    # `check_anchors`; the premise (every EN_* defaults to 1) is checked by
    # `check_fallback_defaults` every run, with two must-fires.
    ("test/gate_coverage.py", "FALLBACK_POINTS"),
    # ⭐ a MUTANT INVENTORY, like the others above: a define, the bench it is
    # judged by, the failure text that certifies the kill, and why. Its
    # numbers are line counts in prose, not measurements.
    ("test/run_mutants.py", "PINRANGE_MUTANTS"),
    # ⚠ PINRANGE_ARMS is NOT listed: it holds two string values, so the
    # scraper (>= 3 numbers) never sees it, and a named exclusion the
    # scraper cannot find is itself a finding -- this gate says so, and said
    # so about this very line.
    # ⭐ the program-index family: (file, array, index) -> (guard, reason).
    # Its only numbers are the pin-count bound in the prose.
    ("model/gate_program_index.py", "CLASSIFIED"),
    ("model/gate_program_index.py", "PROGRAM_INDEX"),
    # ⭐ MUTANT INVENTORIES ARE DECLARATIONS, not measurements: a define, what
    # it breaks, the failure text that certifies the kill, and why. The numbers
    # the scraper counts are inside the PROSE (queue indices, byte values named
    # in the reason). `MUTANTS` and `EDGE_MUTANTS` are already excluded on the
    # same grounds.
    ("test/run_mutants.py", "TX_MUTANTS"),
    ("test/run_mutants.py", "HALF_MUTANTS"),
    # the queue-head SCRATCH mutants (Wilson): the same inventory shape --
    # a name, what it breaks, the failure text that certifies the kill. Its
    # numbers are the byte values named in that text.
    ("test/run_mutants.py", "TX_SCRATCH"),
    # ...and their one-line PATCHES: Verilog source text (landmark -> mutant
    # line, one per TX variant). Its numbers are literals like `2'd1` and
    # `8*gq` inside RTL lines, matched against src/ at run time -- a patch
    # that no longer applies is red there, not here.
    ("test/scratch_heads.py", "PATCHES"),
    # ⭐ A SWEEP'S POINTS ARE AN EXPERIMENT'S DESIGN, not its result. The
    # points straddle the derived payload slot and are CONSECUTIVE INTEGERS
    # around it, for the reason ruling 3 gives: this project has three cases
    # of a must-fire's witness sliding between hand-picked points. The RESULT
    # is the measured boundary and the measured frame gap, both checked
    # against the derivation inside the gate.
    ("test/run_rxbw.py", "D_POINTS"),
    # ⭐ THE C-SATURATION ARMS ARE AN EXPERIMENT'S DESIGN, not its result. The
    # delays are chosen (40 = 2 x D*, so refill cannot bind; 60 as a slack
    # control; 2 as the oversubscribed contrast) and the pre-registration
    # explains each choice. The RESULT is `btbmin`, which lives in
    # `gate_c3_requote.C_SPACING` and is tabled above.
    ("test/run_csat.py", "ARMS"),
    # ⭐ v2 primitive 1: THE BRANCH CORPUS IS AN EXPERIMENT'S DESIGN, not a
    # result. SPACING / BR_WAIT are the chosen delays (every spacing >= D* + B
    # = 32, W = 32 and 40 per Wilson 10-27); CORPUS / REFUSED_CHAINS / BASE name
    # which images to build and run. The RESULTS are branch_check.vh's
    # counters, judged live by test/run_branch_check.py.
    ("test/branch_corpus.py", "SPACING"),
    ("test/branch_corpus.py", "CORPUS"),
    ("test/branch_corpus.py", "REFUSED_CHAINS"),
    ("test/run_branch_check.py", "IMAGES"),
    # ⭐ v2 primitive 2 (LOOP): LOOP_KINDS are the CHOSEN iteration counts (1, 2,
    # 3, 7, 255: the floor, small, a non-power-of-two and the 8-bit ceiling) --
    # design; the result is branch_check.vh's COUNT check, judged live. MUTANTS
    # names each mutant, the counter it must trip and the image it breaks; its
    # numbers are words in the labels ("n + 1"), not readings.
    ("test/branch_corpus.py", "LOOP_KINDS"),
    ("test/run_branch_check.py", "MUTANTS"),
    # ⭐ v2 primitive 3 bundle 1 (the two-pin ARM): IMAGES are the chosen
    # timeouts (200 and none) and polarities; SCEN the chosen drive phases
    # (cycles after arming: each pin order, a gap, one pin held 300 cycles, a
    # condition already present) -- design. The RESULTS are tb_arm2's recorded
    # cycles, judged live against run_arm2's golden.
    ("test/run_arm2.py", "IMAGES"),
    ("test/run_arm2.py", "SCEN"),
    # BAD: the encodings pe_isa must refuse -- chosen field values, not readings
    ("test/run_arm2.py", "BAD"),
    # LANE_CASES (Wilson 11-14, the ARM batch): the lane-dependent refusals and
    # their controls -- chosen programs (lane, words, refused?), not readings
    ("test/run_arm2.py", "LANE_CASES"),
    # A5 (Wilson 11-18 / 11-19, the ARM features on every lane): LANE_PINS is the
    # chosen peer pin pair per lane, LANE_SCEN the chosen drive phases, timeouts and
    # record lengths per scenario -- design. The RESULTS are tb_arm2's recorded
    # cycles, judged live by A5 (symmetry with lane 0) and A5-FT (the K..K+1 bound).
    ("test/run_arm2.py", "LANE_PINS"),
    ("test/run_arm2.py", "LANE_SCEN"),
    # RTL-19 / RTL-20 (timers T1 / T2): TMO_ARMS is the chosen program and edge offset (deadline
    # -1 / 0 / +1) of each ARM-timeout arm, TMO_MUTANTS each must-fire and its target -- design.
    # The RESULTS are tb_arm2's recorded cycles, judged live and exactly by tmo_problems.
    ("test/run_arm2.py", "TMO_ARMS"),
    ("test/run_arm2.py", "TMO_MUTANTS"),
    # V2E6 (ruling 12-03, the FT edge exit that skips the LOOP word): V6_ARMS is the chosen edge
    # cycle (+PHA_ABS) of each must-fire arm and the iteration it is placed in (0 = the control,
    # no edge) -- design. The RESULTS are tb_arm2's +LOOPTRACE passes / l_loop at each exit,
    # judged live by v2e6_section (entry 1 runs exactly i passes: the trace confirms the placement).
    ("test/run_arm2.py", "V6_ARMS"),
    # the FT flush gate (V2E1, 11-24): RACE is the chosen start-up-order shape of each
    # race witness (lanes, deadline step, word length, timeout) and WINDOW each image's
    # chosen flip span around its first arming -- design. The RESULTS are tb_arm2's
    # assertions, judged live (clean: none; M_FT_TMO_LOADRACE: FTTMO).
    ("test/run_ftflush.py", "RACE"),
    ("test/run_ftflush.py", "WINDOW"),
    # COV_FLIPS (Wilson 11-24, the unreached slot-buffer points): the chosen FT-edge flip
    # cycle of each coverage arm, the centre of a +-2 span -- design (where the 11-24
    # probes reached the point). Reach only: the RESULT is the coverage record, and
    # run_ftflush judges the images.
    ("test/run_ftflush.py", "COV_FLIPS"),
    # REFETCH_CASES (12-29): how each fetch-port state is recognised in the monitor's line (state
    # encodings, flags) -- design. The counts are measured live and each must be above 0.
    ("test/run_ftflush.py", "REFETCH_CASES"),
    # gate_engine_proof's FAULTS (12-29): the text edits of its planted engines -- Verilog literals,
    # design. Each must be refuted live at the property it breaks.
    ("model/gate_engine_proof.py", "FAULTS"),
    # TMOS (11-24 / 11-25): the chosen timeout of each image run at its own timeout (fall_b2_t1:
    # 4142's must-fire; plain1_t2 / plain2_t2: V2E2's narrowing at the short timeout) -- design.
    # The RESULTS are tb_arm2's assertions, judged live (the clean build: none).
    ("test/run_ftflush.py", "TMOS"),
    # V2E8 (12-29): END_ARMS says where each store-end test image puts its two FT ARMs (a word, a byte
    # address) and whether the lane must halt -- chosen inputs of the test, no measured value.
    ("test/run_v2e2_backstop.py", "END_ARMS"),
    # the symbol generator (Wilson 11-17): CFGS are the chosen table instances
    # (WS2812, Manchester, NRZI, biphase, the SPI data phase) from
    # test/symgen_model.py, FEED the four bytes tb_pair feeds queue 0 -- design and
    # stimulus. The RESULT is the waveform, judged live against the model.
    ("test/run_symgen.py", "CFGS"),
    ("test/run_symgen.py", "FEED"),
    # its refusal / fault arms: each arm's expected (config_err, overrun) flags --
    # the specification of the refusal, judged live in the same run
    ("test/run_symgen.py", "FAULTS"),
    # ⭐ v2 primitive 3 bundle 2 (pair / SHIFTI / self-timed byte): FEED is the
    # TX payload STIMULUS (the four bytes tb_pair feeds queue 0, host_feed.vh);
    # BAD the encodings pe_isa must refuse -- chosen field values. The results
    # are tb_pair's recorded waveform, judged live against run_pair's golden.
    ("test/run_pair.py", "FEED"),
    ("test/run_pair.py", "BAD"),
    # ⭐ v2 primitive 3 bundle 3 (the USB receive): PAYLOADS is the packet
    # STIMULUS (8 x 0xFF for the most stuffing, runs crossing byte
    # boundaries, zeros, one seeded random); the results are tb_usbrx's
    # pushes, judged live against run_usbrx's golden decode of the line.
    ("test/run_usbrx.py", "PAYLOADS"),
    # ⭐ U7 (Wilson 11-13, D): STARTUP_ARMS is STIMULUS -- the D_sched pairs
    # (USB, other lanes) of the images the start-up stall is measured on (the
    # margin's 47, and 20 as a below-margin contrast); the stall cycles are
    # measured live by the probe and judged against TDRST in the same run.
    ("test/run_usbrx.py", "STARTUP_ARMS"),
    # ⭐ v2 primitive 3 bundle 5 (the response buffer / READY): PAYLOAD and
    # Q_BYTES are STIMULUS (the DATA payload the RP2040 loads, the bytes fed
    # to queue 3); SCEN is the DESIGN of each scenario (host packet times and
    # modes, the expected packet sequence). The results are tb_usbbuf's
    # device packets, judged bit for bit against run_usbbuf's golden.
    ("test/run_usbbuf.py", "PAYLOAD"),
    ("test/run_usbbuf.py", "Q_BYTES"),
    ("test/run_usbbuf.py", "SCEN"),
    # ⭐ v2 primitive 3 bundle 6 (address / token / reset; Wilson 11-12 ruling D:
    # SPEC, "stimulus and designed expectations, judged again on every run").
    # SETADDR5 / GETDESC are USB 2.0 §9.4 setup bytes; SA_HOST the host packet
    # sequence; COMMIT5 the designed (pending, committed) address sequence;
    # SCEN host packet times + expected device packets (run_usbrst's ms values
    # come from clock.py at run time); MUTANTS the inventory and the scenario
    # each must turn red. Results: tb_usbdev's packets vs usbdev's golden, live.
    ("test/run_usbaddr.py", "SETADDR5"),
    ("test/run_usbaddr.py", "GETDESC"),
    ("test/run_usbaddr.py", "SA_HOST"),
    ("test/run_usbaddr.py", "COMMIT5"),
    ("test/run_usbaddr.py", "SCEN"),
    ("test/run_usbaddr.py", "MUTANTS"),
    # SIG_EXTRA (Wilson 11-14, row 3's sigrok cross-check): the S1 scenario's
    # host packet times and run length -- stimulus, like SCEN; the expected
    # packets are judged live by sigrok's usb_packet decode on every run.
    ("test/run_usbaddr.py", "SIG_EXTRA"),
    # D12 (agent 2's cert_stamp gate): a planted d = 12 program, below D*, that
    # the stamp must call UNCERTIFIED -- a must-fire fixture, not a result.
    ("model/gate_cert_stamp.py", "D12"),
    # PLANT_DISPATCH (11-26, gate_ci_budget B4): a planted full-suite chunk whose minutes sum past the
    # job budget, which dispatch_problems must call -- a must-fire fixture, not a result.
    ("model/gate_ci_budget.py", "PLANT_DISPATCH"),
    ("test/run_usbrst.py", "GETDESC"),
    ("test/run_usbrst.py", "SCEN"),
    # ⭐ GATE CONFIGURATION (Wilson 11-12 ruling D: RULES is configuration, not a
    # measured number). gate_action_pins RULES: regexes + value rules ("40-hex",
    # version shapes). The same shape, merged from work/fpga-f1 (F1.5) and
    # covered by that ruling: gate_store_size_literals ALLOWED (the sites that
    # may name a store size) and ROLES (what each size means).
    ("model/gate_action_pins.py", "RULES"),
    ("model/gate_store_size_literals.py", "ALLOWED"),
    ("model/gate_store_size_literals.py", "ROLES"),
    # ⭐ v2 PIT chunk 1: CASES is the capture gate's DESIGN -- which buses to
    # play (SPI modes 0 / 3, a wire mask, I2C, two UARTs, a line fast enough
    # to overrun) and their chosen masks; the result is the bit-exact compare.
    ("test/run_pit_capture.py", "CASES"),
    # BUDGET_FOR is each case's CHOSEN budget exponent (12 and 13 to stop on
    # the budget, 33 to set bit 5 and never expire -- Wilson 11-04): design;
    # the result is the bit-exact compare and the stop reason, judged live.
    ("test/run_pit_capture.py", "BUDGET_FOR"),
    # stages 1-2 (11-04): S12_WAVES is the cases' STIMULUS (waveform shapes,
    # seeds) and WHY the record's reason-code ENCODING -- design; the result is
    # the bit-exact compare against frozen classify_bus, judged live.
    ("test/run_pit_s12.py", "S12_WAVES"),
    ("test/run_pit_s12.py", "WHY"),
    # v2.1 (12-10), the prescaler and the width class: PRE_FOR / NCYC_FOR are each new capture case's
    # CHOSEN prescale and run length, MUTANTS (both benches) the must-fire inventory with the cases each
    # must turn red, PW_PATHS the path each s12_pw_* case exists for (width kind, carrier level) --
    # design; the results are the bit-exact compares against the goldens, judged live.
    ("test/run_pit_capture.py", "PRE_FOR"),
    ("test/run_pit_capture.py", "NCYC_FOR"),
    ("test/run_pit_capture.py", "MUTANTS"),
    ("test/run_pit_s12.py", "MUTANTS"),
    ("test/run_pit_s12.py", "PW_PATHS"),
    # V21-8 (12-12): PATHS is the stage 1-2 path each case exists for (class, reason code: s12_pw_short's
    # why 2 = eligible for the width class, s12_pre15_fast's why 6 = stage 0 refused) -- design; the
    # results are the bit-exact compares against the goldens, judged live.
    ("test/run_pit_s12.py", "PATHS"),
    # ELIG_WHY: the stage 1-2 reason codes the width class may override (2..4) -- a rule of the design
    # (src/project.v pw_elig), judged live by pit-s12 bit for bit.
    ("model/pit_pw_golden.py", "ELIG_WHY"),
    # SURVIVORS: the declared-survivor inventory's reasons (prose; its numbers are design values such as
    # EN_PITW = 0), not readings.
    ("model/gate_mutant_kills.py", "SURVIVORS"),
    # stage 3 piece 1 (11-05): MODBUS and CRC32 are published Rocksoft CRC
    # parameters (specifications) and S3_WAVES the cases' STIMULUS (frame
    # lengths, seeds) -- design; the result is the bit-exact compare against
    # frozen stage3's decoded messages, judged live.
    ("test/run_pit_s3.py", "MODBUS"),
    ("test/run_pit_s3.py", "CRC32"),
    ("test/run_pit_s3.py", "S3_WAVES"),
    # stage 3 piece 2 (11-05): CRCS are published Rocksoft CRC parameters
    # (specifications) the bench frames its STIMULUS with; the result is the
    # bit-exact compare against frozen crc_poly_gcd_s3_fit, judged live.
    ("test/run_pit_gcd.py", "CRCS"),
    # piece 3 (11-05): the solver sets' published Rocksoft polynomials
    # (specifications); judged live against the frozen solver.
    ("test/run_pit_gcd.py", "POLYS"),
    # stage 3 piece 3 (11-05): POLYS are published Rocksoft polynomials
    # (specifications) the method check frames its cases with; the result is
    # the compare against frozen crc_init_xorout + canonical_member, live.
    ("model/pit_solver_evidence.py", "POLYS"),
    # clocked bus (11-06): CATS are published CRC parameter sets (SMBus PEC,
    # Rocksoft XMODEM / CCITT-FALSE) the synthetic buses' frames are built with;
    # the result is the frozen stage3_clocked's record, checked live per case.
    ("model/pit_clocked_evidence.py", "CATS"),
    # gate pit-clk (11-06): XMODEM / CCITT / SMBUS are published CRC parameter
    # sets the bench frames its stimulus with; judged live against the frozen
    # stage3_clocked, bit for bit.
    ("test/run_pit_clk.py", "XMODEM"),
    ("test/run_pit_clk.py", "CCITT"),
    ("test/run_pit_clk.py", "SMBUS"),
    # the RPL emitter (11-06, item 2): CATALOGUE is the frozen golden's
    # published CRC catalogue (a copy of pit_golden.CATALOGUE, specifications);
    # WCODE / WHY / WHY_TIMING are the results region's field codes (the
    # layout in src/project.v) -- design. BAD is the parser's refusal cases'
    # spec TEXT (stimulus). Judged live by gate pit-emit.
    # the stage 3 reason code (11-06): WHY3 maps the frozen golden's own
    # reason texts to the record's 4-bit field codes -- design, judged live
    # bit for bit by pit-s3 / pit-clk / pit-gcd.
    ("model/pit_golden.py", "WHY3"),
    ("model/pit_emit.py", "CATALOGUE"),
    ("model/pit_emit.py", "WCODE"),
    ("model/pit_emit.py", "WHY"),
    ("model/pit_emit.py", "WHY_TIMING"),
    # SPI_MODE (11-06): the SPI standard's (CPOL, sample edge) -> mode table --
    # a specification, judged live by pit-emit and pit-rt.
    ("model/pit_emit.py", "SPI_MODE"),
    ("test/run_pit_emit.py", "BAD"),
    # v2 PIT chunk 2: the FROZEN stage-0 model (e55d0b63, never edited here):
    # CATALOGUE is the published CRC parameter catalogue (Rocksoft model) and
    # WIDTHS the CRC widths it searches (8 / 16 / 32) -- specifications, not
    # readings; stage 3 is judged against them, they are not results.
    ("model/pit_golden.py", "CATALOGUE"),
    ("model/pit_golden.py", "WIDTHS"),
    # the CMP mask modes: the ISA's own definition (the RTL's mux), not a reading
    ("test/pe_isa.py", "CMP_MASKS"),
    # gen_op_reads (Wilson 11-14): FULL is each field's width mask (the ISA's
    # encoding), SITES / IGNORE the engine decode's read-site anchors with their
    # opcode attributions -- SPECIFICATIONS of what is read, judged live against
    # src/pe_engine.v on every run (red on an uncovered or ambiguous site).
    ("model/gen_op_reads.py", "FULL"),
    ("model/gen_op_reads.py", "SITES"),
    ("model/gen_op_reads.py", "IGNORE"),
    # ... and PIN_NONE_DEFINED (Wilson 11-14, ruling (a)): the three DEFINED
    # meanings of PIN_NONE -- the LEVEL idiom's form (level / mod / pinb 0) and
    # each meaning's RTL anchor text -- a SPECIFICATION, judged live: every
    # anchor must match exactly one src/pe_engine.v line or the table is red.
    ("model/gen_op_reads.py", "PIN_NONE_DEFINED"),
    # ⭐ A TEST PAYLOAD IS STIMULUS, NOT A MEASUREMENT. The four bytes the
    # cocotb host feeder pushes are chosen to be distinguishable on a wire;
    # nothing is concluded from their values. `host_feed.vh` carries the same
    # kind of pattern on the Verilog side and is not a Python collection.
    ("test/test.py", "HOST_PAT"),
    # ⭐ FORCED ANSWERS, NOT OBSERVATIONS. The `zone/` validation tables are
    # schedules whose answers are DERIVED BY HAND, used to validate the model
    # generator before TChecker is trusted on anything else. They are a
    # specification of what the tool must reproduce, and the tool computes
    # live against them -- so a drift shows up as a disagreement.
    ("model/a2/zone/run_edf.py", "VALIDATION"),
    ("model/a2/zone/run_edf.py", "INSTANCES"),
    ("model/a2/zone/run_bursty.py", "INSTANCES"),
    ("model/a2/zone/run_jitter.py", "JVALIDATION"),
    # gate / mutant inventories and fixtures
    ("model/a2/run_a2.py", "GATES"),
    ("model/ta02/run_ta02.py", "GATES"),
    ("model/ta02/audit_branches.py", "MUTANTS"),
    ("model/gate_ruling_audit.py", "RULINGS"),
    ("test/run_mutants.py", "EDGE_MUTANTS"),
    ("test/run_jlane.py", "ARMS"),
    # ⭐ CAUGHT BY THIS GATE'S OWN COVERAGE CHECK, on the commit that added it:
    # the T3 sweep's d points. They are which programs to BUILD, not readings.
    ("test/run_spl_compare.py", "D_LIST"),
    # ⭐ CAUGHT THE SAME WAY ON THE NEXT COMMIT: the parameter-point sweep's
    # bench inventory. Its numbers are run lengths and plusargs -- how to
    # invoke a bench, not an observation of one.
    # ⚠ Twice in two commits, both times on my own new file. That is the
    # coverage check doing the job it exists for, and it is worth recording
    # that it catches the AUTHOR rather than only a future editor.
    ("test/run_param_points.py", "BENCHES"),
    # ⭐ AND A THIRD TIME, ON A THIRD NEW FILE: the J=9 proof's premise list.
    # Its numbers are Verilog literals inside the RTL anchors (`3'd0`, `1'b0`),
    # so it is a specification of what the proof rests on, not an observation.
    # ⚠ Three commits, three catches, all of them on my own new work. Worth
    # recording: the coverage check's value is that it does not care whose file
    # it is, and it has now never once been triggered by someone else.
    ("model/gate_j_proof_anchors.py", "PREMISES"),
    # The Lean premise lists (Wilson 11-19, item 5 12-07): their numbers are each theorem's
    # count of unnamed Pi-conclusion arrows (`anon`), a specification of the signature, not a
    # reading -- gate_lean_build check 6 compares every count EXACTLY with the build's
    # binder walk (a count off by one is its must-fire), so a stale one is red there.
    ("model/gate_lean_build.py", "PREMISES"),
    # Check 13r's premise-class tables (Lean audit step 2c, 12-15): each entry's text restates a
    # Lean premise (`lat + 2 <= Rr`, `T >= Rr + 26 + B`) -- the inequality the check evaluates on
    # lane_cert's live numbers every run, a specification, not a reading. Their keys are matched
    # both ways with gate_lean_build.PREMISES' applies classes (check 13r), so a stale one is red.
    ("model/gate_lane_cert.py", "CLOSE_EVAL"),
    ("model/gate_lane_cert.py", "CLOSE_NOT_EVAL"),
    ("model/gate_lane_cert.py", "USB_EVAL"),
    # 12-27 (13r, every shipped-certified program): the EDF closure's, the grid route's and the
    # gap-up-to-lateness route's class texts (K6Edf hGe / hK, K6Grid hK0 / hpack0, K6GapL hgap) --
    # Lean premises restated, evaluated by check 13r on every run, a specification, not a reading
    ("model/gate_lane_cert.py", "EDFC_EVAL"),
    ("model/gate_lane_cert.py", "GRIDC_EVAL"),
    ("model/gate_lane_cert.py", "GLC_EVAL"),
    # step 2d (12-15): the USB lane's pick-lag class text (hKu: 4 <= K u) -- a Lean premise
    # restated, evaluated by check 13r on every run; keys matched both ways with PREMISES
    ("model/gate_lane_cert.py", "USBJ_EVAL"),
    # step 2f (12-15): disarm_s's class text for the _t closures (K6Timed: hspanD over timed
    # arming ends, hGD, hSD) -- a Lean premise restated, evaluated by check 13r on every run
    ("model/gate_lane_cert.py", "T_EVAL"),
    # The K6 replay's edge phases (item 7b, 12-07): cycles after arming at which the bench flips
    # uio[0] -- inputs the gate simulates with, a specification of the run set, not a reading.
    ("model/gate_replay_k6.py", "PHA_RUNS"),
    # The windowed runs' B phases (POS-1 item 2, 12-10): cycles after arming at which the bench
    # flips B -- at the arming, early, inside, never; inputs of the run set, not readings.
    ("model/gate_replay_k6.py", "WIN_RUNS"),
    # ⭐ THE BENCH-RACE ALLOWLIST'S NUMBERS ARE SOURCE TEXT: each entry is
    # matched by a bench line (`ui_in[4:1] = n; ui_in[5] = 1'b0; ...`), so its
    # digits are Verilog literals, a specification like PREMISES. ⚠ Caught by
    # this gate on the commit that added it, while the evidence text still
    # carried measured slot cycles -- those were stored readings, so they were
    # removed and the evidence now points at `gate_xsim`, which re-measures.
    ("model/gate_bench_race.py", "ALLOW"),
    # the D* theorem's check: which programs to BUILD, not readings from them
    ("test/run_dstar_check.py", "D_POINTS"),
    ("test/run_dstar_check.py", "TIGHT"),
    # (CONTROLS left this list 12-26: two numbers since 98ff9b07, below the scraper's floor)
    ("test/run_dstar_check.py", "INFO"),
    # ⚠ A DELIBERATELY WRONG FIXTURE: a stale lane table kept to price a gate.
    ("model/a2/_price_stale_lane_table.py", "STALE"),
    # this audit's own table
    ("model/gate_stored_numbers.py", "SITES"),
    # ⭐ THE CERT-STAMP GATE'S TWO TEST PROGRAMS ARE STIMULUS, NOT READINGS (Wilson 11-15,
    # "UNCERTIFIED is a stamp"): `(op, pin, level, delay, q)` actions and a header that the
    # gate assembles through pe_asm's real command line and stamps LIVE every run (d = 12
    # must stamp uncertified, the clocked d = 25 program certified). Which programs to
    # build, like D_POINTS above -- nothing is concluded from a stored value.
    ("model/gate_cert_stamp.py", "D12"),
    ("model/gate_cert_stamp.py", "OK25"),
    # the UART-spacing gate's busy neighbours: which program to BUILD (b3b's lane spacings),
    # assembled and certified live every run -- stimulus, like D12 / OK25
    ("model/gate_uart_spacing.py", "BUSY"),
    # (cert_stamp.IMAGES_OF_RECORD_PENDING's exclusion retired 11-15: its dated
    # uart_rx_board entry moved to IMAGES_OF_RECORD, the rest carries no digits)
    # the split-equivalence launcher's ssh options (11-21): ConnectTimeout 15 s,
    # ServerAliveInterval 15 s, ServerAliveCountMax 6 -- connection settings the
    # launcher passes to ssh/scp, inputs to a tool, not an observation of the design
    ("model/eqsplit/launch_eq.py", "OPTS"),
    # ⭐ 12-01 (the window counter, clock recovery, the V2 plan, the K6 replay):
    # WIN_PRESCALE is the WIN word's prescale encoding (mod 0..3 -> x1 / x16 / x256 / x4096,
    # the RTL's win_pre slices) and REC_LANES the lanes whose USB-class receive is the
    # recovered receive (the RTL's REC_MASK default, 30 = lanes 1-4) -- the ISA's own
    # definition, like CMP_MASKS; judged live by run_window / run_recv against the RTL.
    ("test/pe_isa.py", "WIN_PRESCALE"),
    ("test/pe_isa.py", "REC_LANES"),
    # run_window's WIN (prescale -> (lo, hi) ticks) and DLY (prescale -> B's delay for
    # early / inside / late) are STIMULUS -- which windows to open and where to put the edge;
    # the verdicts are measured live by tb_within every run.
    ("test/run_window.py", "WIN"),
    ("test/run_window.py", "DLY"),
    # its MF_ARM (must-fire -> the (case, prescale) arm it must turn red) and TOP_CASES (the
    # RTL-15 top-of-range arms run_window_top runs) are STIMULUS too: which arm each run takes;
    # the verdicts are judged live by run_window.judge every run (12-01, split for run_window_top).
    ("test/run_window.py", "MF_ARM"),
    ("test/run_window.py", "TOP_CASES"),
    # run_symgen's LAT_CASES (RTL-10, timer T9): the single-SER latency arms' configs (LAT, slot
    # lengths, codes) are STIMULUS -- the generator's input extremes; the first edge (SG + LAT + 2)
    # and the waveform are judged live against symgen_model every run (12-02).
    ("test/run_symgen.py", "LAT_CASES"),
    # run_manch's FEED is the host's frame (preamble, SFD, payload) -- STIMULUS; the decode is measured live every run.
    ("test/run_manch.py", "FEED"),
    # run_i2s's FEED / WORDS are the host's samples (STIMULUS) and SLOTS the generator's chosen slot lengths (design); the words and WS placement are judged live every run.
    ("test/run_i2s.py", "FEED"),
    ("test/run_i2s.py", "SLOTS"),
    ("test/run_i2s.py", "WORDS"),
    # run_irig's TIME is the time of day the host encodes into the frame (STIMULUS); the decode, the pulse widths and the unit spacing are measured live every run.
    ("test/run_irig.py", "TIME"),
    # run_i2cread's FEED (A0 10 A1 00 FF: the host's address, pointer and ACK / NACK bytes) and WANT (the target's mem[10h..11h]) are STIMULUS; SM_NS is UM10204 Table 10's Standard-mode minima -- a specification. The verdicts are measured live every run.
    ("test/run_i2cread.py", "FEED"),
    ("test/run_i2cread.py", "WANT_EV"),
    ("test/run_i2cread.py", "SM_NS"),
    # run_spiflash's JEDEC: the ID the flash peer answers (EF 40 18, a W25Q128-class part) -- STIMULUS; the chip's reads are judged live against the peer and sigrok every run.
    ("test/run_spiflash.py", "JEDEC"),
    # Track 0 (12-06): run_swd's FEED is the host STIMULUS (the switch sequence E79Eh and the
    # request A5h, LSB first, from the ADIv5 spec); the DPIDR read is judged live by the peer,
    # the host check and sigrok every run.
    ("test/run_swd.py", "FEED"),
    # run_jtag's FEED: the TMS walk (5Fh, 00h, 01h, LSB first) -- STIMULUS from 1149.1's
    # state diagram; the IDCODE read is judged live by the TAP, the host check and sigrok.
    ("test/run_jtag.py", "FEED"),
    # run_ps2's FRAMES: the bytes the device peer sends (keyboard scan codes) -- STIMULUS; the
    # chip's frames are judged live against the peer and sigrok every run.
    ("test/run_ps2.py", "FRAMES"),
    # run_flags' T11_ARMS (RTL-10, timer T11): the POST's offset against the WAIT's release per
    # arm is STIMULUS; the WAIT's consume (FC = max(release, FP + 1)) is judged live from the
    # bench's FP / FC lines every run (12-02).
    ("test/run_flags.py", "T11_ARMS"),
    # run_pair's T12_ARMS (RTL-10, timer T12): the start bit's cycle per hold (past 2^15 / 2^16 /
    # 3 x 2^15) is STIMULUS; the samples are judged live against P2's own control run (12-02).
    ("test/run_pair.py", "T12_ARMS"),
    # 12-06 (the CRC unit, opcode 15): crc_model's CHECKS are the PUBLISHED check values of
    # three catalogue CRCs (CRC-32, CRC-8/SMBUS, CRC-16/CCITT-FALSE over "123456789") with
    # their Rocksoft parameters -- external specifications the self-test recomputes against an
    # independent reference every run, not readings of the design; WIDTHS / CRC_WIDTHS are
    # START's width encoding (0 / 1 / 2 -> 8 / 16 / 32 bits, the RTL's crc_wsel), the ISA's own
    # definition. run_crc's ARMS (which configuration, which data bytes, which bit to corrupt)
    # and MUTANTS (each mutant's predicate) are STIMULUS; every verdict is measured live
    # against crc_model on tb_crc each run.
    ("test/crc_model.py", "CHECKS"),
    ("test/crc_model.py", "WIDTHS"),
    ("test/pe_isa.py", "CRC_WIDTHS"),
    ("test/run_crc.py", "ARMS"),
    ("test/run_crc.py", "MUTANTS"),
    # run_crc's SEQ (12-07, the unit's state after use): STIMULUS like ARMS -- each phase's owner
    # lane, bit order and script (configurations, data bytes, PAUSE / RESUME, EMIT counts);
    # judged live against crc_model on tb_crc each run, phase by phase.
    ("test/run_crc.py", "SEQ"),
    # gate_v2_plan's PLANTED: bad to-do tables (a duplicate ID, a done row with no hash, ...)
    # each check must call -- a must-fire fixture, not a result, like PLANT_DISPATCH.
    ("model/gate_v2_plan.py", "PLANTED"),
    # replay_k6's PST: the prefetch state's encoding -> name (the RTL's P_SCAN / P_REQ /
    # P_WAIT / P_CAP = 0..3), the table the replay decodes a trace's `pst` column with
    # against agent 2's model -- a specification of the encoding, not a reading.
    ("model/replay_k6.py", "PST"),
    # run_can's GLITCH (RTL-17): STIMULUS -- which wire bit gets the dominant spike, how far
    # into it, how long, and the peer's per-mille rate; the SJW clamp's verdict (bytes, CRC15_OK)
    # is measured live by tb_recv every run, clean and under M_CAN_NO_SJW.
    ("test/run_can.py", "GLITCH"),
    # run_flags' LATE_ARMS (V2E4, Wilson 12-01): STIMULUS -- the poster's no-op gap per late
    # arm (the POST G cycles after the WAIT's release); the waiter's lat is measured live every
    # run, on the fixed RTL and under M_WAIT_NO_CAP, and judged against LATE_PICK / late_stall.
    ("test/run_flags.py", "LATE_ARMS"),
    # 12-26: lane_cert's premise-class tables for the Lean closures (EDF_EVAL, PSH_EVAL,
    # PSH_NOT_EVAL): premise name -> where it is evaluated, in words. Citations, like
    # premises.REGISTRY: their digits are in theorem names and prose (d = 23 + B, check 20p,
    # 12-25); the numbers the premises rest on are recomputed by the gate's checks every run.
    ("model/gate_lane_cert.py", "EDF_EVAL"),
    ("model/gate_lane_cert.py", "PSH_EVAL"),
    ("model/gate_lane_cert.py", "PSH_NOT_EVAL"),
    # run_contracts' PHA_RUNS: the edge timings relative to the arming each arm2 run plants
    # (gate_replay_k6's) -- STIMULUS; every contract monitor's verdict is measured live per run.
    ("test/run_contracts.py", "PHA_RUNS"),
    # run_contracts' SCRATCH_MUTANTS (name -> the plant, in words) and SUBS (name -> the RTL
    # landmark and its replacement, Verilog text whose "numbers" are widths and bit literals,
    # re-found once and live in src/ by toolchain.scratch_sub every run) -- must-fire fixtures,
    # like PLANTED and the ANCHORS tables, not readings.
    ("test/run_contracts.py", "SCRATCH_MUTANTS"),
    ("test/run_contracts.py", "SUBS"),
}


def scrape():
    """Every module-level ALL-CAPS collection literal with >= 3 numbers.

    ⭐ DELIBERATELY LOOSE. Over-reporting is the safe direction for a coverage
    measure: a specification caught here is removed by NAME, in `SPEC_SYMBOLS`,
    where the exclusion is reviewable. A tightened pattern that quietly dropped
    a real stored sweep is the failure this is guarding.
    """
    found = []
    for base in ("model", "test"):
        for d, _subs, files in os.walk(os.path.join(ROOT, base)):
            if any(x in d for x in (".git", "__pycache__", "node_modules")):
                continue
            for f in sorted(files):
                if not f.endswith(".py"):
                    continue
                p = os.path.join(d, f)
                rel = os.path.relpath(p, ROOT).replace(os.sep, "/")
                # ⛔ RULING E: a file that does not parse used to be SKIPPED,
                # so its stored numbers left this audit without a word. It
                # now fails here, loudly, with the file named.
                with open(p, encoding="utf-8") as fh:
                    found += scrape_text(rel, fh.read())
    return sorted(set(found))


def scrape_text(rel, text):
    """[(rel, NAME, n numbers)] for one file's module-level ALL-CAPS literal
    collections carrying >= 3 numbers. scrape() and the must-fire both call
    this (F8, meta-test 10-24: the scraper had no planted input)."""
    found = []
    tree = ast.parse(text, filename=rel)
    for node in tree.body:
        if not isinstance(node, ast.Assign):
            continue
        if not isinstance(node.value, (ast.Dict, ast.List, ast.Tuple, ast.Set)):
            continue
        for t in node.targets:
            if not isinstance(t, ast.Name):
                continue
            if not re.fullmatch(r"[A-Z][A-Z0-9_]{2,}", t.id):
                continue
            # ⛔ RULING E: no fallback to "" -- an unparse failure would have
            # hidden the node's numbers from the audit.
            src = ast.unparse(node.value)
            nums = re.findall(r"(?<![\w.])\d+(?![\w.])", src)
            if len(nums) >= 3:
                found.append((rel, t.id, len(nums)))
    return found


def coverage_problems(scraped, tabled, spec):
    """(unreviewed [(path, sym, n)], stale [(path, sym)]): scraped collections
    neither tabled nor excluded, and exclusions the scraper no longer sees.
    The gate and its must-fires both call this (F8, meta-test 10-24)."""
    unreviewed = [(p, sym, n) for p, sym, n in scraped
                  if (p, sym) not in tabled and (p, sym) not in spec]
    seen = {(p, sym) for p, sym, _n in scraped}
    stale = sorted(x for x in spec if x not in seen)
    return unreviewed, stale


def check_sites():
    """Each tabled site's symbol must exist, and each RECORD needs a recipe
    file that is really there."""
    bad = []
    for s in SITES:
        p = os.path.join(ROOT, s.path.replace("/", os.sep))
        if not os.path.isfile(p):
            bad.append((s, "the file does not exist"))
            continue
        with open(p, encoding="utf-8") as fh:
            txt = fh.read()
        # ⛔ ANCHORED AT COLUMN 0: a module-level assignment, not a mention in
        # a comment. `gate_ruling_audit`'s lesson -- an anchor that resolves
        # against prose proves the prose, not the code.
        if not re.search(r"(?m)^%s\s*=" % re.escape(s.symbol), txt):
            bad.append((s, "no module-level `%s =` in %s"
                        % (s.symbol, s.path)))
            continue
        if s.kind == RECORD:
            if not s.recipe:
                bad.append((s, "RECORD with NO RECIPE -- the number cannot "
                               "be remade"))
            elif not os.path.isfile(os.path.join(
                    ROOT, s.recipe.replace("/", os.sep))):
                bad.append((s, "RECORD whose recipe file is missing: %s"
                            % s.recipe))
        if s.kind == LEDGER and s.recipe:
            bad.append((s, "LEDGER with a recipe -- if it can be re-run it is "
                           "not a ledger"))
    return bad


def selftest():
    """⛔ PRICE IT (standing rule 3): the gate must reject a bogus anchor, a
    missing file and a recipe-less RECORD."""
    global SITES
    keep = SITES
    rc = 0
    cases = (
        ("a bogus symbol",
         Site("model/a2/gate_j_program.py", "NO_SUCH_SYMBOL_XYZ", LIVE,
              "", "model/a2/gate_j_program.py", "")),
        ("a missing file",
         Site("model/no_such_file_xyz.py", "SWEEP", LIVE, "",
              "model/a2/gate_j_program.py", "")),
        ("a RECORD with no recipe",
         Site("model/a2/gate_j_program.py", "SWEEP", RECORD, "", "", "")),
        ("a RECORD with a missing recipe file",
         Site("model/a2/gate_j_program.py", "SWEEP", RECORD, "",
              "model/no_such_recipe_xyz.sh", "")),
        ("a LEDGER that can be re-run",
         Site("model/a2/bursty.py", "DOUBLE_BUFFER_PREREG", LEDGER, "",
              "test/yosys_check.sh", "")),
    )
    print("  --- must-fire: the checks reject what they claim to ---")
    try:
        for name, site in cases:
            SITES = [site]
            fired = bool(check_sites())
            print("    %-34s %s" % (name, "rejected" if fired
                                    else "*** NOT REJECTED"))
            if not fired:
                rc = 1
        # and a good one must be ACCEPTED, or the checks reject everything
        SITES = [Site("model/a2/gate_j_program.py", "SWEEP", RECORD, "",
                      "model/a2/price_j_sweep.sh", "")]
        ok = not check_sites()
        print("    %-34s %s" % ("a sound RECORD", "accepted" if ok
                                else "*** REJECTED, so the gate rejects all"))
        if not ok:
            rc = 1
    finally:
        SITES = keep
    # ⛔ F8 (meta-test, 10-24): THE COVERAGE MEASURE, priced. The scraper and
    # the unreviewed / stale split ran only on the real tree.
    print("  --- must-fire: the coverage measure ---")
    planted = scrape_text("model/x.py", "SWEEP_Z = (11, 22, 33)\nlow = (1, 2, 3)\n")
    un, st = coverage_problems([("model/x.py", "SWEEP_Z", 3)], set(),
                               {("model/y.py", "GONE"): "x"})
    for label, ok in (
            ("a planted ALL-CAPS tuple of 3 numbers is scraped",
             planted == [("model/x.py", "SWEEP_Z", 3)]),
            ("an untabled, unexcluded collection is UNREVIEWED",
             un == [("model/x.py", "SWEEP_Z", 3)]),
            ("an exclusion the scraper no longer sees is STALE",
             st == [("model/y.py", "GONE")])):
        print("    %-52s %s" % (label, "ok" if ok else "*** MISSED"))
        if not ok:
            rc = 1
    return rc


# ============================================================================
# RD1 -- THE README IS A STORED-NUMBER SITE TOO
# ============================================================================
# ⛔⛔ WHY. The README carried the pre-C = 3 shipped table (`r = {11, 8, 5, 10,
# 6}`, margin 12, `C = 2`, SPI-target `D_tol = 18`) and the universal `J = 8`
# row for an entire arc after the ledger had re-quoted the first and WITHDRAWN
# the second. Every gate here audited `model/` and `test/`; the one document a
# reader opens first was in no list. Found by hand answering ruling Q3.
# ⇒ Every number the README publishes about the shipped timing is traced, in
#   this run, to its source:
#     lane table  -> `lane_digest.shipped()`, the live table the ledger hashes
#     r and margin -> the newest `DIGEST_LEDGER` entry, cross-checked against
#                    `PYRTA_PIN["reproduces"]` (the pinned foreign witness)
#     D*           -> `gate_j_program.D_STAR`, computed
#   and every WITHDRAWN claim is RED wherever it reappears.
# (12-24, Nathan go) THE TIMING CLAIMS MOVED with the submission README: the root README.md is a
# short landing page, and the lane table, the r line, the ours / pyRTA row, the scoped D* claim and
# the UART-rx paragraph live in docs/VERIFICATION.md "Timing". The same audit, the same must-fires.
README = os.path.join(ROOT, "docs", "VERIFICATION.md")

#: ⛔ (pattern, ledger entry that withdrew it, what it was). A match anywhere in
#: the README is RED: a withdrawn claim does not come back as prose either.
WITHDRAWN = [
    (r"`?J\s*=\s*8`?", "b4e51034e283",
     "the universal worst case J = 8 over admissible programs -- unsound"),
    (r"universal (?:worst case|row)", "b4e51034e283",
     "the universal J row, withdrawn with J = 8"),
    (r"over every admissible program", "b4e51034e283",
     "a claim over EVERY admissible program; only d_min >= D* is claimed"),
]

_LANE_ROW = re.compile(
    r"^\|\s*(?P<name>[^|]+?)\s*\|\s*(?P<T>\d+)\s*\|\s*(?P<C>\d+)\s*\|"
    r"\s*(?P<n>\d+)\s*\|\s*(?P<t>\d+)\s*\|\s*(?P<J>\d+)\s*\|"
    r"\s*(?P<D_tol>\d+)\s*\|\s*$", re.M)
_R_ROW = re.compile(r"r = \{([\d, ]+)\}\s+min margin (\d+)\s+bar ≥ (\d+)")
_J1_ROW = re.compile(r"^\| shipped `J = 1` \| (\d+) \| \*\*(\d+)\*\*", re.M)
_SCOPED = re.compile(r"d_min ≥ D\* = (\d+) → J = 1")
# ⭐ THE UART-rx SPEED LIMIT (Wilson, delay-0 ruling condition 2): every number
# in the paragraph is recomputed from `test/uart_rx.py` (T_MIN, T_NOMINAL) and
# the design clock, never stored here.
_UART_PARA = re.compile(
    r"down to (?P<tmin>\d+)\s+cycles per bit, which is up to about\s+"
    r"(?P<kbaud>[\d.]+) kbaud at the (?P<mhz>\d+) MHz design clock\..*?"
    r"115,200 baud: (?P<tnom>\d+) cycles per\s+bit, with a (?P<err>[\d.]+)% "
    r"rate error\..*?230,400 baud (?:would need|needs) (?P<t230>\d+) cycles per bit",
    re.S)


def _a2_imports():
    p = os.path.join(HERE, "a2")
    if p not in sys.path:
        sys.path.insert(0, p)
    import lane_digest
    import gate_j_program
    return lane_digest, gate_j_program


def readme_sources():
    """What the README must say, from the ledger and the live table."""
    ld, jp = _a2_imports()
    newest = ld.DIGEST_LEDGER[-1][1]
    m = re.search(r"r = \{([\d, ]+)\}, min margin (?:\d+ -> )?(\d+)", newest)
    bar = re.search(r"the bar is (\d+)", newest)
    r = [int(x) for x in m.group(1).split(",")]
    order = ["UART-tx", "SPI-tx", "I2C", "UART-rx", "SPI-target"]
    witness = [ld.PYRTA_PIN["reproduces"][k] for k in order]
    lanes = {}
    for l in ld.shipped():
        lanes[l.name.replace("²", "2")] = {
            "T": int(l.T), "C": int(l.C), "n": int(getattr(l, "n", 1)),
            "t": int(getattr(l, "t", l.T)), "J": int(getattr(l, "J", 0)),
            "D_tol": int(l.D_tol)}
    # ⛔ RULING A1/A9: the "ours" column reads the ANALYSIS ledger (our
    # recurrence after ruling Z), the published column the digest ledger
    # (pyRTA). `lane_digest.selftest` checks the analysis entry is live.
    an = ld.ANALYSIS_LEDGER[-1]
    tp = os.path.join(ROOT, "test")
    if tp not in sys.path:
        sys.path.insert(0, tp)
    import uart_rx
    # ⭐ THE LANE LABELS ARE THE WITNESS REGISTRY'S (Wilson): the README shows
    # each lane's DISPLAY label (`gate_wire_feed.PUBLISHED`), mapped to the
    # ledger's stable internal ID through `ledger_id` -- IDs are not claims.
    import gate_wire_feed as wf
    labels = {lab: d["ledger_id"] for lab, (_k, d) in wf.PUBLISHED.items()}
    return {"labels": labels,
            "uart": {"tmin": uart_rx.T_MIN, "tnom": uart_rx.T_NOMINAL},
            "r": r, "margin": int(m.group(2)), "bar": int(bar.group(1)),
            "witness": witness, "lanes": lanes, "dstar": jp.D_STAR,
            "entry": ld.DIGEST_LEDGER[-1][0],
            "ours_margin": int(an[3]["ours_margin"]), "analysis": an[1]}


def readme_audit(text, src):
    """Problems in README `text` against `src`. Pure, so it can be priced."""
    probs = []
    if src["r"] != src["witness"]:
        probs.append("the ledger's r %s disagrees with the pinned pyRTA "
                     "witness %s" % (src["r"], src["witness"]))
    rows = {m.group("name").replace("²", "2"): m
            for m in _LANE_ROW.finditer(text)}
    # label (display, from the witness registry) -> ledger ID; a source with
    # no `labels` (an older caller) keeps the identity mapping
    labels = {k.replace("²", "2"): v.replace("²", "2")
              for k, v in src.get("labels", {n: n for n in src["lanes"]})
              .items()}
    for lab in sorted(set(rows) - set(labels)):
        probs.append("lane table: README row %r is not a published lane "
                     "label (gate_wire_feed.PUBLISHED) -- a stale or "
                     "unregistered rating" % lab)
    for lab, lid in sorted(labels.items()):
        want = src["lanes"].get(lid)
        if want is None:
            probs.append("lane table: published label %s maps to ledger ID "
                         "%s, which the live table does not have" % (lab, lid))
            continue
        m = rows.get(lab)
        if m is None:
            probs.append("lane table: no row for %s" % lab)
            continue
        for f, v in want.items():
            if int(m.group(f)) != v:
                probs.append("lane table: %s %s = %s, the live table has %d"
                             % (lab, f, m.group(f), v))
    rr = _R_ROW.findall(text)
    if len(rr) != 1:
        probs.append("expected ONE shipped `r = {...} min margin ... bar` "
                     "line, found %d" % len(rr))
    else:
        r = [int(x) for x in rr[0][0].split(",")]
        if r != src["r"] or int(rr[0][1]) != src["margin"] \
                or int(rr[0][2]) != src["bar"]:
            probs.append("shipped row says r = %s, margin %s, bar %s; ledger "
                         "%s says r = %s, margin %d, bar %d"
                         % (r, rr[0][1], rr[0][2], src["entry"], src["r"],
                            src["margin"], src["bar"]))
    j1 = _J1_ROW.findall(text)
    want_j1 = (src.get("ours_margin", src["margin"]), src["margin"])
    if len(j1) != 1 or (int(j1[0][0]), int(j1[0][1])) != want_j1:
        probs.append("the shipped `J = 1` row must read %d | %d (ours | "
                     "pyRTA -- ours from analysis %s, pyRTA published); "
                     "found %s" % (want_j1[0], want_j1[1],
                                   src.get("analysis", "-"), j1))
    sc = _SCOPED.findall(text)
    if not sc:
        probs.append("the scoped claim `d_min ≥ D* = %d → J = 1` is absent"
                     % src["dstar"])
    elif any(int(x) != src["dstar"] for x in sc):
        probs.append("the scoped claim names D* = %s; computed D* = %d"
                     % (sc, src["dstar"]))
    if "uart" in src:
        u = _UART_PARA.search(text)
        if u is None:
            probs.append("the UART-rx speed-limit paragraph is absent or no "
                         "longer parses")
        else:
            f = int(u.group("mhz")) * 1e6
            tmin, tnom = src["uart"]["tmin"], src["uart"]["tnom"]
            want = {"tmin": str(tmin), "tnom": str(tnom),
                    "kbaud": "%.1f" % (f / tmin / 1000.0),
                    "err": "%.3f" % abs((f / tnom / 115200.0 - 1) * 100),
                    "t230": "%d" % round(f / 230400.0)}
            for k, v in sorted(want.items()):
                if u.group(k) != v:
                    probs.append("UART-rx speed paragraph: %s = %s, computed "
                                 "%s (test/uart_rx.py T_MIN %d, T_NOMINAL %d)"
                                 % (k, u.group(k), v, tmin, tnom))
            # THE VERDICT FOLLOWS THE CLOCK (Wilson 11-03): 230,400 baud was
            # outside the range at 50 MHz (217 < 232) and is inside it at 60
            # (260); the paragraph must say whichever is true
            inside = round(f / 230400.0) >= tmin
            said = re.search(r"230,400 baud (?:would need|needs) \d+ cycles per bit,\s+"
                             r"which is (inside|outside) the certified range",
                             text[u.start():u.end() + 200])
            if said is None or (said.group(1) == "inside") != inside:
                probs.append("UART-rx speed paragraph calls 230,400 baud %s "
                             "the certified range, but %d %s T_MIN %d"
                             % (said.group(1) if said else "neither inside nor "
                                "outside", round(f / 230400.0),
                                ">=" if inside else "<", tmin))
    for pat, entry, what in WITHDRAWN:
        for m in re.finditer(pat, text):
            line = text.count("\n", 0, m.start()) + 1
            probs.append("docs/VERIFICATION.md:%d restates a WITHDRAWN claim (%s, ledger "
                         "%s): %r" % (line, what, entry, m.group(0)))
    return probs


def readme_check():
    print("  --- RD1: docs/VERIFICATION.md (the published timing), traced to the ledger and the live table ---")
    src = readme_sources()
    print("    ledger %s: r = %s, min margin %d, bar %d; pyRTA witness %s"
          % (src["entry"], src["r"], src["margin"], src["bar"],
             src["witness"]))
    print("    live lane table: %d lanes; D* = %d (computed)"
          % (len(src["lanes"]), src["dstar"]))
    with open(README, encoding="utf-8") as fh:
        text = fh.read()
    rc = 0
    probs = readme_audit(text, src)
    for p in probs:
        print("    *** %s" % p)
        rc = 1
    if not probs:
        print("    docs/VERIFICATION.md: every timing number traces; no withdrawn claim")
    # ⛔ PRICED: the exact rows this audit exists for, re-inserted.
    print("    --- must-fire ---")
    j8 = ("| universal worst case `J = 8` | 1, FAIL | **5** | PASS under the "
          "primary bound |\n")
    cases = (
        ("the universal J = 8 row re-inserted",
         text.replace("| shipped `J = 1`", j8 + "| shipped `J = 1`", 1),
         "WITHDRAWN"),
        ("the pre-C = 3 shipped row restored",
         _R_ROW.sub("r = {11, 8, 5, 10, 6}      min margin 12      bar ≥ 4",
                    text, 1), "shipped row says"),
        ("a lane-table C reverted to 2",
         _LANE_ROW.sub(lambda m: m.group(0).replace(
             "| %s |" % m.group("C"), "| 2 |", 1), text, 1), "C = 2"),
        ("a planted 'I²C 400 kHz' lane label",
         text.replace("| I²C Fast-mode 397 kHz formula, 393.7 kHz sim, 370.4 kHz board |",
                      "| I²C 400 kHz |", 1),
         "is not a published lane label"),
        # 10-22 audit item 4: the formula's 397 passed off as the measured sim rate
        ("I²C label: the formula's 397 as the sim rate",
         text.replace("393.7 kHz sim, 370.4 kHz board |",
                      "397 kHz sim, 370.4 kHz board |", 1),
         "is not a published lane label"),
        ("a stale UART-rx T_MIN (224) in the prose",
         text.replace("down to %d" % src["uart"]["tmin"], "down to 224", 1),
         "UART-rx speed paragraph: tmin"),
    )
    for label, mutated, needle in cases:
        hit = any(needle in p for p in readme_audit(mutated, src))
        print("      %-40s %s" % (label, "ok" if hit else "*** MISSED"))
        if not hit:
            rc = 1
    return rc


def main() -> int:
    rc = 0
    print()
    print("=" * 78)
    print("STORED-NUMBER AUDIT -- which gates compare a number they were told?")
    print("=" * 78)

    by_kind = {LIVE: [], RECORD: [], LEDGER: []}
    for s in SITES:
        by_kind[s.kind].append(s)
    print("  tabled: %d sites -- %d LIVE, %d RECORD, %d LEDGER"
          % (len(SITES), len(by_kind[LIVE]), len(by_kind[RECORD]),
             len(by_kind[LEDGER])))
    print()
    for kind in (RECORD, LIVE, LEDGER):
        print("  === %s ===" % kind)
        for s in by_kind[kind]:
            print("    %s :: %s" % (s.path, s.symbol))
            print("      what   : %s" % s.what)
            print("      recipe : %s" % (s.recipe or "(none -- by design)"))
            print("      source : %s" % s.dated)
            if s.note:
                print("      note   : %s" % s.note)
        print()

    # ---- the anchors and the recipes ------------------------------------
    print("  --- anchors resolve, and every RECORD can be remade ---")
    bad = check_sites()
    if not bad:
        print("    all %d sites: symbol present, recipe runnable" % len(SITES))
    for s, why in bad:
        print("    *** %s :: %s -- %s" % (s.path, s.symbol, why))
        rc = 1

    # ---- coverage, measured ---------------------------------------------
    print()
    print("  --- coverage: scraped vs tabled ---")
    scraped = scrape()
    tabled = {(s.path, s.symbol) for s in SITES}
    unreviewed, stale = coverage_problems(scraped, tabled, SPEC_SYMBOLS)
    print("    constant collections carrying >= 3 numbers : %d" % len(scraped))
    print("    tabled as stored numbers                   : %d" % len(tabled))
    print("    excluded by name as specifications         : %d"
          % len(SPEC_SYMBOLS))
    print("    UNREVIEWED                                 : %d"
          % len(unreviewed))
    for p, sym, n in unreviewed:
        print("      *** %s :: %s (%d numbers) -- classify it" % (p, sym, n))
        rc = 1
    # ⛔ A STALE EXCLUSION IS ALSO A FINDING. A name in SPEC_SYMBOLS that the
    # scraper no longer sees means the list is drifting out of contact with
    # the tree, and the next real sweep could be excluded by a name that
    # happens to match.
    if stale:
        print("    *** STALE EXCLUSIONS (named but not found): %d" % len(stale))
        for p, sym in stale:
            print("      *** %s :: %s" % (p, sym))
        rc = 1

    print()
    print("  --- the mechanism, priced ---")
    if selftest():
        rc = 1

    print()
    if readme_check():
        rc = 1

    print()
    print("=" * 78)
    print("  STORED-NUMBER AUDIT: %s" % ("PASSED" if rc == 0 else "FAILED"))
    if rc:
        print("    ⛔ A RECORD with no runnable recipe is the SWEEP_SINGLE")
        print("       class: a number that cannot be remade, sitting inside a")
        print("       gate that passes because of it.")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
