# The Lean proofs in plain words

This page is for readers who don't read Lean. The proofs are in
[`lean/JLane/`](../lean/JLane/), and their full reading is in
[`lean/JLane/README.md`](../lean/JLane/README.md).

**What is modelled.** The proofs cover the timing of the protocol engine: five
lanes share one dispatcher and one instruction-fetch port, and each lane has a
head slot (its next word) and a spare. Lean does not read the Verilog. The model
is written by hand from `src/pe_engine.v`, and it comes in two versions. The
*proof model* (`runBT6`) carries most results. The *RTL-step model* (`runBPR6`)
follows the RTL's own step where the two differ: at a plain `ARM` edge the RTL
rebases the lane's time and does not flush, and at a plain `ARM` timeout it halts
the lane.

## What is proved

Every result below holds only under its stated assumptions.

1. **Every action lands on time.** For a program whose certificate numbers meet
   the proofs' conditions, each live lane's action is written back no later than
   its release time plus its certified response bound plus 2 cycles. This is
   proved on the proof model, and on the RTL-step model for programs with plain
   `ARM` edges and `FLAG_WAIT`. It is also proved with the USB lane at its own
   priority.
   ([`wb_closeA_D_rel_t`](../lean/JLane/JLane/K6Timed.lean),
   [`closeA_joint_rel_t_PSH`](../lean/JLane/JLane/K6HaltHeadP.lean),
   [`closeA_joint_rel_t_PSHFO`](../lean/JLane/JLane/K6FlagProgP.lean),
   [`wb_closeA_D_usb_t`](../lean/JLane/JLane/K6Timed.lean))
2. **The next word is there in time.** A lane waiting to run has its next
   instruction word in its head once its release time plus the word's certified
   lateness has passed. This comes from the same induction as result 1.
   ([`head_rel_K6_t`](../lean/JLane/JLane/K6Timed.lean))
3. **The refill-spacing rule, D\* = 20, in one case.** With the shipped
   dispatcher rule (never pick a lane whose next word is missing), take a
   program with no `ARM` in which every lane's actions are at least 20 cycles
   apart. If its certificate is on time, a released lane never waits for its
   next word (J = 1). This is proved on the proof model only.
   ([`dstar20_k6`](../lean/JLane/JLane/DStarK6.lean); with the port budget
   proved to be 0 for plain programs,
   [`dstar_k6_b0`](../lean/JLane/JLane/DStarB0.lean))
4. **The scheduler assumptions can all hold at once.** For the proof-model
   results, one concrete scheduler is built that meets all their scheduler
   assumptions together. There is one such scheduler for each variant: plain,
   with the USB lane's priority, and with earliest-deadline order. Two pairs of
   assumptions that cannot hold together are proved contradictory, and no
   result rests on either pair. This check found ten earlier theorems that were
   vacuously true; they were rewired. The RTL-step results add two scheduler
   assumptions: a halted lane is never picked, and a lane held by its
   `FLAG_WAIT` is picked once its gate opens. Those two are RTL contracts with
   planted faults, and no Lean scheduler is built for them.
   ([`sched_contract_sat`](../lean/JLane/JLane/SchedSat.lean),
   [`edf_sched_sat`](../lean/JLane/JLane/DStarK6.lean),
   [`global_names_ready_unsat`](../lean/JLane/JLane/SchedSat.lean),
   [`k11_prio_unsat`](../lean/JLane/JLane/K6Usb.lean))

## What they assume, and how each assumption is checked

| assumption | checked by |
|---|---|
| The scheduler assumptions are consistent with each other | **proved** (result 4); this covers the scheduler assumptions only, not every assumption of a result at once |
| The program's numbers: lateness, response bound, dispatcher budgets, release spacing | **per-program certificate check**: `model/gate_lane_cert.py` check 13r evaluates each numeric condition on all 90 programs the assembler certifies (each under its own certificate), and planted errors (a short chain value, a missing timeout cycle, and others) must turn it red. The step from the certificate's numbers to the condition as stated over a run is the certificate tool's (`model/lane_cert.py`); it is not proved in Lean |
| What the hardware does: the dispatcher picks only released lanes whose next word is loaded, in earliest-deadline order; the slot fetches are placed and ordered as stated; an untimed `ARM` is never released; and so on | **RTL contract with a planted fault**: 42 named contracts in `model/rtl_contracts.py`. For each one, a fault is planted in a simulation copy of the engine, and an assertion or a test-side monitor must catch it. Twenty of them, the scheduler's and the fetch path's, are also proved whole on the Verilog, and seven in part (`model/gate_engine_proof.py`, by induction, under three stated premises). `model/gate_lean_anchors.py` checks that every RTL line a proof quotes is still in `src/pe_engine.v` |
| The model's step matches the RTL's | **replayed**: a Python twin of the Lean step is run against RTL simulation traces on every push (`model/gate_replay_k6.py`). The replay of the Lean step itself runs on request; its record predates v2 and is marked stale |
| Scope: no lane parks on a clock stretch (RTL-step results); no `ARM` (result 3); prefetch slot 2 off (all) | **stated, not checked as a property**: the certificate tool reports which images are in scope (check 20p counts the images where a park is possible; check 13e those in result 3's scope) |
| `FLAG_WAIT`: which writebacks acknowledge a `WAIT` | **not checked**: a program-order fact the compiler must establish |
| D\* = 20 for programs that do arm | **measured, not proved**: the stall sweep reads zero from d = 20 to 60, but its below-D\* control also reads zero, so it is not yet counted as a measurement |

## What is not covered

- Programs that use prefetch slot 2.
- On the RTL-step model, programs where a lane can park on a clock stretch
  (9 certified images, all I²C or open-drain clocked lanes). Those programs are
  covered only by the proof model, whose step differs from the RTL's at plain
  `ARM` edges.
- D\* = 20 for programs with an `ARM`. On the RTL-step model, D\* = 20 is
  covered only while nothing is armed or halted, no lane parks and no watchdog
  fires (`head_rtl_of_k6`).
- There is no proof of the whole Verilog against a specification. The Lean model
  is a hand reading of the RTL, held to it by the contracts and the replay above.
- Theorems about earlier engine models are kept in the build because published
  records cite them. They are not results about the shipped chip; the README
  names them.

## Rebuild and the axiom check

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
`lean/JLane/lean-toolchain`, and there are no other dependencies (no Mathlib).

```
cd lean/JLane
lake build
```

A clean build compiles every proof. For the full check, run
`python model/gate_lean_build.py` from the repository root. It rebuilds, then
checks four things:

- no `sorry` and no `axiom` declaration in the sources;
- `#print axioms` for every published theorem lists only `propext` and
  `Quot.sound`, and in particular not `Classical.choice` or `sorryAx`;
- each theorem's assumption list matches its Lean signature;
- a planted `sorry` and a planted axiom each turn the check red.

To check one theorem by hand, write a file that imports `JLane` and contains
`#print axioms JLane.<name>`, then run `lake env lean <file>`.
