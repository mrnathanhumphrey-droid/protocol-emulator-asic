# JLane: machine-checked timing proofs for the protocol engine

This Lean 4 project models the timing of the chip's protocol engine
(`src/pe_engine.v`): five lanes sharing one dispatcher and one instruction-fetch
port, with each lane's head and spare slots, arming, edges and timeouts, placed
the way the RTL places them. The headline result: on this model, for a program
whose certificate numbers meet the theorems' premises (with prefetch slot 2
off), every live lane's writeback lands within the bound the certificate gives
it, and a waiting lane's next word is fetched in time, on ordinary programs and
on programs with the USB lane. The same conclusions are also proved on a model
of the RTL's own step (`runBPR6`) for programs in which no lane parks.
The RTL is the specification: the model follows it, every premise the proofs
take about the hardware is a named RTL contract, listed below with its check
status, and the certificate tool's own numbers are checked against the
theorems' numeric premises in CI. Every theorem below is conditional on its
premises. The premise list of each published theorem is in
`model/gate_lean_build.py` (`PREMISES`), checked against its Lean signature.

For a one-page reading without Lean, see
[`docs/LEAN_IN_PLAIN_WORDS.md`](../../docs/LEAN_IN_PLAIN_WORDS.md).

Everything builds with Lean's standard axioms only (`propext`, `Quot.sound`):
no `sorry`, no `axiom`, no `native_decide`, no Mathlib.

## Results of record

Two models carry these results. K6's armed run (`runBT6`) is the model of
record for the closures; its step flushes at every arming end, where the RTL
flushes only at a FALLTHROUGH end. `runBPR6` is the RTL's own step (a plain
edge rebases, a plain timeout halts the lane); the `_PSH` closures are stated on
it. "What it says" gives the conclusion and the premises that set its scope; the
other premises (scheduler, run invariants, certificate) are in `PREMISES`.

| Theorem | What it says | File |
|---|---|---|
| `wb_closeA_D_rel_t` | Every writeback of a live lane lands by its release + `Rr` + 2, where `Rr` is the certificate's response bound for that word (lateness included). | `K6Timed.lean` |
| `head_rel_K6_t` | A waiting live lane's next word is in its head once it is armed, or once its release plus the word's certified lateness has passed. | `K6Timed.lean` |
| `closeA_joint_rel_t` | The two results above (and the bound on every timeout pick) in one induction over time; the others are its projections. | `K6Timed.lean` |
| `closeA_joint_rel_t_PSH` | The same three conclusions on the RTL's own step (`runBPR6`), lanes halting at a plain timeout, for programs with plain `ARM` edges (head held at the edge, or empty until its refill). Scope: no lane ever parks (`hpk`). | `K6HaltHeadP.lean` |
| `closeA_joint_rel_t_PSHFO` | `closeA_joint_rel_t_PSH` for programs with `FLAG_WAIT`. Each acknowledgement a `WAIT` needs is a premise (`hoblig`): either a `POST` already written back, or a setting lane whose next writeback in the window is the `POST`. That the obligation's writeback happens is proved; which writebacks are acknowledgements is the compiler's obligation, not checked by the gates. | `K6FlagProgP.lean` |
| `wb_closeA_D_usb_t`, `head_usb_K6_t`, `closeA_joint_usb_t` | The same three on a program with the USB lane, which is priced by its own tighter bound. | `K6Timed.lean` |
| `sched_contract_sat` | One concrete scheduler meets the three scheduler premises of the closures (`hwin`, `hb`, `hws`) at once, so those premises do not contradict each other. It does not show a closure's whole premise set is met by one run. | `SchedSat.lean` |
| `usb_sched_sat` | The same, with the USB lane's priority added. | `K6Usb.lean` |
| `global_names_ready_unsat`, `k11_prio_unsat` | Two premise pairs that cannot hold together, proved so, so no theorem can rest on them unnoticed (see below). | `SchedSat.lean`, `K6Usb.lean` |
| `stall_free_bprime` | Under the shipped dispatcher rule (b′) (the winner's head is valid), no cycle is a stall. This restates the rule on the earlier engine model; what makes it hold on the chip is RTL contract `sched_bprime` and its planted fault. | `BPrime.lean` |
| `lemmaA_b` | A lane that waits `t` cycles ready and not chosen, with its word loaded throughout, sees at least `(t − 2) / 3` decisions for other lanes: the counting step behind every response bound. | `BPrime.lean` |
| `dstar_k6` | D* with the shipped dispatcher rule, on K6's armed run (the model, not the RTL step): every live lane whose certificate is on time (lateness 0, chain value `Rr`) has its head valid whenever it waits released (J = 1). The response bound is proved in the same induction; the on-time certificate (`hC0`, `hCf`) is a premise. | `DStarK6.lean` |
| `dstar20_k6` | `dstar_k6` at D* = 20, for programs with no arming at all (no edge, no timeout), equal relative deadlines and every delay at least 20: `K = 15`, `Rr = 14`, one decision per other lane per window. Premises not discharged: the span fact (one writeback moves a lane's release by 20), the on-time certificate, the run invariants. | `DStarK6.lean` |
| `certCR_two_part` | The on-time certificate from the closed-form rule `d ≥ D* + B` and `2d ≥ Rr + 26 + B` (constant `Rr`, no rebase, retirements and gaps at least `d`, no branch word, both slots full at the start); `B` is the per-victim port charge, other lanes' slot fetches and branch-1 refills included, and the budget `hB` is a premise. | `DStarK6.lean` |
| `closeA_joint_rel_edf`, `wb_closeA_D_rel_edf`, `head_rel_K6_edf` | `closeA_joint_rel_t` with the decision count by EDF: lane `z` is charged to `y`'s window only for jobs whose deadline beats `y`'s, under `ds y + Rr z + 2 ≤ ds z + G y z`, which does not grow with the window. | `K6Edf.lean` |
| `hB_of_counts` | The slot term of any lane's port budget, the USB lane's included: a certificate's `hB` holds when every window of at most `23 + B` cycles has at most `NS` slot fetches and `NB` branch-1 refills for other lanes and `L_REFILL · (NS + NB) ≤ B`. | `K6SlotCharge.lean` |
| `nocharge_plain`, `dstar_k6_b0` | On a plain program the budget is 0, proved by a joint induction over time rather than assumed; `dstar_k6` follows with `B = 0`. The plain scope is a premise: no arming, no edge, no rebase, no slot request (`hsq0`), and branch 1 targets only a lane released with an empty head the cycle before (`hbr1`). `DStarB0Prem` derives `hsq0` from contract `slot_owe` on an image with no `ARM`, and `hbr1` under the pick rule (`P.pick ≠ none`) the v2 RTL uses. `DStarB0Rtl.head_rtl_of_k6` carries the conclusion to the RTL step when nothing is armed or halted, no lane parks and no watchdog fires. | `DStarB0.lean` |
| `edf_sched_sat` | One concrete EDF scheduler meets (b′), names-ready, `hwin` and the EDF contract at once, for any program and any deadlines. | `DStarK6.lean` |

The closures of record are built on `K6Nk.lean` (the K11-free closures, suffix
`_nk`), `K6Usb.lean` (the USB lane), `K6Rel.lean` (the certificate's own
terms), `K6Prio.lean` (the USB lane's bound), `K6Late.lean` (late words) and
`K6HeadClose.lean` (the head at release). Earlier versions of each closure
(`wb_closeA_D`, `wb_closeA_D_head`, `wb_closeA_D_rel`, `wb_closeBK_span_K11`
and others) stay in the build because published records cite them. They are
superseded by the `_t` closures.

**D* on v2 (a2/dstar).** The span rule of the closures of record charges lane
`z` to `y`'s window whenever `K y + Rr z ≤ G y z`; at a spacing of 20 that
needs `d ≥ 29` with one decision per window, or `d ≥ 26` with two, so the
closure of record cannot certify a program at D* = 20. `K6Edf.lean` counts by
the RTL's EDF instead (contract `edf_order`, its must-fire present): a decision made while `y`
is ready with a valid head has a deadline no later than `y`'s, so `z` is
charged only for jobs inside a window-independent interval. `DStarK6.lean`
then states D* on the run of record (`runBT6`, the model, not the RTL step).
What it does not discharge: the certificate's run-side fields (`hB`, the
spacing facts of `certCR_two_part`), the span fact `hspan`, and the run
invariants the closures of record also take. `dstar20_k6` covers only programs
with no arming. Check 13e of `gate_lane_cert` evaluates these theorems' premise
classes on the certified images and reports how many meet them; it does not
gate per image, because they are not the closures of record. So for the shipped
engine, D* = 20 is a proved result only on the model, only for programs that do
not arm, and only given those premises; for programs that arm it is measured,
not proved.

With different relative deadlines the EDF rule needs `ds y + Rr z + 2 ≤ ds z + G y z` for
each pair: a lane whose deadline is much longer than another's can be charged
twice per window, its `Rr` grows past 14, and at `d = 20` the latency half
`2d ≥ Rr + 26 + B` then fails (`two_part_tight`).

`dstar` and `dstar39` (`DStar.lean`, `DStar39.lean`) are refill-spacing
results on the earlier dispatcher model: `dstar` gives D* = 20 with the
response bound `R ≤ 14` taken as a hypothesis, and `dstar39` needs no outside
hypothesis at a spacing of 39 cycles. Neither is a theorem about the shipped
dispatcher.

**Why there is no K11 premise.** The earlier closures assumed a scheduler rule
called K11: on every cycle, an armed lane is never chosen while an unarmed lane
is ready. The RTL promises less. An armed lane is never chosen before its
deadline (RTL contract `K11`), and at its deadline a timed armed lane competes
normally: that pick is its timeout. The strong form also contradicts the USB
lane's priority at the USB lane's own timeout pick (`k11_prio_unsat`). The
proofs used K11 only to place a waiting lane's undecided cycles inside its own
armed stretch, and the disarm count already bounds every other lane's picks.
So the closures of record take the same premises as before, less K11, and are
strictly stronger.

**What was fixed on the way.** An audit found ten response-bound theorems
vacuous: they took both "the winner's next word is loaded" and an unrestricted
"an idle cycle with any released lane names a winner", which cannot both hold
once a lane is live (`global_names_ready_unsat`). They were rewired to the
satisfiable form `SchedSat.NamesReadyValid` (ready *and* word loaded → a
winner). Every result since then is checked the same way: its scheduler
premises are shown satisfiable together. Two premises were also stated more
strongly than the RTL promises and were weakened to match: the head premise
had covered unused lanes, and the fetch-order premise `hpet` covered a wider
window than RTL contract `pc1_first`.

## What it rests on

**Program conditions** (the certificate's numbers): the lateness `lat`, the
response bound `Rr`, the chain values `Z`, and the dispatcher budgets `K`, `m`,
`G` and `S`. These are checked by `gate_lane_cert` check 13r (next section).

**Hardware contracts.** Each premise about the engine maps to a named RTL
contract in `model/rtl_contracts.py`. A contract's must-fire is *present* when
a planted fault in simulation is caught by an RTL-side check of that contract.
It is *owed* when the contract is stated and cited to RTL lines, but no planted
fault for it exists yet. `gate_lean_anchors` checks that every RTL line a proof
cites still exists in `src/pe_engine.v`, and `gate_lane_cert` check 21 checks
the premise-to-contract map and the must-fire statuses.

The closures of record rest on these 16 contracts:

| Contract | What the RTL guarantees | Must-fire |
|---|---|---|
| `untimed_unreleased` | An armed lane with no timeout (delay-0 ARM, windowed ARM, park) is never released, so never chosen. | present: `M_NOTMO_WRAP`, caught by the engine's K11 assertion |
| `usb_priority_k6` (USB closures) | An idle cycle with the USB lane released and its word loaded chooses the USB lane. | present: `M_USB_PRI_PASSOVER`, caught by a test-side monitor |
| `K6` | A FALLTHROUGH ARM's writeback puts PC+1 in the head and holds the edge word as the spare. | present: `M_FT_TMO_KEEP` |
| `K1` | At a FALLTHROUGH edge the edge word is kept. | present: `M_FT_DROP_EDGE` |
| `disp_released_only` | The dispatcher chooses only a live lane whose release has passed. | present: `M_CMON_DISP_UNREL`, caught by a test-side monitor |
| `sched_bprime` | The chosen lane's next word is always loaded. | present: `M_GLOBAL_STALL`, caught by the engine's BPRIME assertion |
| `sched_names_ready` | An idle cycle with a ready lane whose word is loaded chooses a lane. | present: `M_SCHED_SKIP`, caught by the engine's NAMES assertion |
| `K11` | An armed lane is never chosen before its deadline. | present: `M_K11_EARLY`, caught by the engine's K11 assertion |
| `K7` | One fetch pointer per lane, shared by slot fetches and refills. | present: `S_K7_OWN_PTR` (a scratch copy of the engine), caught by the engine's SLOTORD assertion |
| `K9` | The fetch scan never selects a lane whose slots are being flushed. | present: `M_FT_SCAN_RACE`, caught by the engine's K9 assertion |
| `pedge` | Every fetch of an edge word is tagged as one. | present: `S_PEDGE_UNTAGGED`, caught by a test-side monitor |
| `pc1_first` | After a FALLTHROUGH ARM's writeback, PC+1 is fetched before the edge word. | present: `S_PC1_TAGGED`, caught by a test-side monitor |
| `issue_at_capture` | An ARM's slot request is raised in its own fetch's capture cycle. | present: `M_SLOT_RAISE_LATE`, caught by the engine's SLOTRAISE assertion |
| `slot_fcfs_capture` | The slot serves requesters first come, first served. | present: `M_SLOT_LIFO`, caught by the engine's SLOTFCFS assertion |
| `slot_below_usb_rx` | Only USB receive outranks the slot. | present: `M_SLOT_OVER_USB` (and `M_SLOT_BELOW_BR1`), caught by the engine's SLOTUSB assertion |
| `no_fetch_past_branch` | No slot fetch while a lane holds a branch word. | present: `M_SLOT_PAST_NPF`, caught by the engine's SLOTNPF assertion |

Across all 42 contracts in the file, every must-fire is present. The sixteen
contracts that had no RTL-side check of their own (`K7`, `disp_released_only`,
`pedge`, `pc1_first`, `bufeng_cycle`, `head_at_release`, the D* work's
`edf_order` and `slot_owe`, `slot_traffic_iff_arm`, and the premises of the
halt-aware closure `closeA_joint_rel_t_PSH`: `refill_buf_untagged`,
`refill_issue_untagged`, `refill_charge_le_b`, `slot_req_live`,
`no_watchdog_fire`, `start_all_live` and `refill_spare_untagged`) are checked by
`test/run_contracts.py`: a monitor beside the bench (`test/contract_mon.v`) or
the K6 model replay, each with a planted fault built into a scratch copy of the
engine (or, for `disp_released_only`, forced from the monitor), with no change
to `src/`. `observe_no_post`'s planted fault is in `test/run_flags.py`.

`slot_traffic_iff_arm` is stated in its true form, not as a plain iff: on a
slot-buffer build, every ARM captured while no FALLTHROUGH word (edge or
timeout) is still owed for that lane raises a slot request on that capture.
The excluded cases are part of the contract: a build without the slot buffer
raises nothing, and an ARM captured while an FT ARM's edge or timeout word is
still owed gets no slot request. That second exclusion is where a plain ARM's
head can be empty at its edge (the hK1 work). The "only if" half (only an ARM
capture raises) is `slot_owe` and `issue_at_capture`.

The premises of `closeA_joint_rel_t_PSH` (K6HaltHeadP) map to the RTL as follows.
`hwinH` (the scheduler never names a halted lane) is the live half of
`disp_released_only`, with its own planted fault. `hsqH`, `hwd0` and `h0h` are
`slot_req_live`, `no_watchdog_fire` and `start_all_live`. Three of the four
fields of `RefillWinP` (the refill window after a plain edge whose head is
empty) are `refill_buf_untagged`, `refill_issue_untagged` and
`refill_charge_le_b`. The charge bound needs the image's certified budget B,
so it is judged only where the image has one. No window on the test sweep
opens on a certified image, so on the sweep that field is reported, not judged.
The fourth field (a tagged capture of the lane meets an empty spare) is no
longer a premise. As first written it covered the whole window, and the RTL
breaks it on one test image once the window is 36 cycles or longer (B of 13 or
more), after the head has already refilled. Asked only while the head is empty,
and only of captures that are not killed (the only ones the refill argument
reads), it is a theorem: after a plain edge, a tagged capture of the lane that
is not killed finds the lane's head valid (`plain_capP`). The closures now ask
only the other three fields (`RefillWin3P`), and `hwinE_of3P` supplies the
fourth. The test-side monitor still checks the restated form on the sweep.

`usb_priority_k6` is checked by `test/run_usbpri.py`: a monitor beside each USB
bench reads the engine directly, with no change to `src/`. Over 71 runs it saw
14,378 cycles where the premise applied and 0 violations; its planted fault
(the engine's ready signal dropped for the USB lane on contested cycles) is
caught on all three benches.

**Untimed arms.** Taken literally, the earlier closures charged every other
lane at least one lost decision cycle per waiting window, including lanes that
never arm and lanes whose ARM has no timeout. An RTL measurement on the clean
benches settled what the chip does: a waiting lane loses a decision cycle to
another lane's arming only when that arming is timed. The RTL's release logic
(`rel_q`) never releases an armed lane with no timeout. `K6Timed.lean` adds
this as premise `hut` (contract `untimed_unreleased`) and counts timed arming
ends only.

## How the numbers are checked

`model/lane_cert.py` and `model/branch_budget.py` compute each certified
program's numbers. `model/gate_lane_cert.py` check 13r evaluates every numeric
premise class of the closures of record on those numbers. It covers 80
window-certified images, 398 generic lanes and 1592 lane pairs, plus the USB lane of
the two USB images. Each class is listed both ways against `gate_lean_build`'s
premise lists, and must-fires (a short `Z`, a missing timeout cycle, an
un-rebased gap, `m = 1`, `S` one short, every ARM counted as timed) must each
turn it red.

The disarm count is evaluated too. On every lane, the certificate's `S` equals
the Lean count of the other lanes' timed arming ends, with zero slack, as the
certificate's fixpoint (`K = 3M + S + 3`) implies. Eight pairs carry a timed
ARM (the USB lane's two FALLTHROUGH ARMs). No certified image has a plain timed
ARM; one would be counted by Lean and fail this check until the certificate
charges it.

Building check 13r found a one-cycle optimism in `lane_cert`. After a pin edge,
a branch or self-timed word kept its full price on its first writeback, where
the release chain is one cycle shorter. It was fixed in 7f624c1: over the whole
corpus only three internal chain values on the two USB programs moved, and no
published number changed.

## What's open

- The earlier closures' disarm count is still literal (every lane charged).
  They are superseded by the `_t` closures, which are the ones checked.
- `CloseBKNk`'s disarm budget `hD`, on the earlier bridged-run engine, is
  placed in check 13r, not evaluated.
- Programs that use prefetch slot 2 are not covered by this closure: check 13r
  runs with the slot off.
- The RTL-step closures (`_PSH`, `_PSHFO`) assume no lane parks (`hpk`). On
  images where a clock-stretch park is possible, only the model closures
  (`runBT6`) apply, and the model's step differs from the RTL's at plain `ARM`
  edges. Check 20p checks each park's timing on those images; no Lean closure
  covers them.
- `FLAG_WAIT`: which writebacks acknowledge a `WAIT` (`hoblig`) is a
  program-order fact the compiler must establish; the gates do not check it.
- D* = 20 has a proof only on the model and only for programs with no arming
  (`dstar20_k6`, see "D* on v2" above); for the shipped engine in general it is
  measured.
- The LN1 replay of the Lean step against RTL traces is to be re-run on the v2
  RTL. Its record (`model/ln1_of_record.json`) predates v2, and
  `gate_ln1_record` marks it stale. It runs on request, not on every push. The
  Python twin of the step is replayed against the RTL on every push. After the
  re-run, `Spacing.lean` is retired.
- The step comparisons between the Python model and the Lean step are not yet
  in a gate. The Python model itself is replayed against the RTL on every push
  (`model/gate_replay_k6.py`).

## Build and check

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in
`lean-toolchain` (Lean v4.30.0); there are no other dependencies.

```
cd lean/JLane
lake build            # the library: every theorem
lake build replay     # the trace-replay executable
```

A full build from scratch takes about 2.5 minutes on one CPU core and under
1 GB of memory.

From the repository root, `python model/gate_lean_build.py` does the full check
(about 6 minutes on one core):
- rebuilds the project;
- checks there is no `sorry` or `axiom`;
- prints and checks the axioms of every published theorem (the list `KEY` in
  `model/gate_lean_build.py`: <!--claim:lean.theorems.head-->1,234<!--/claim--> on the branch head, <!--claim:lean.theorems.tag-->966<!--/claim--> at the `v2.2-lock` tag);
- checks the proof constants against `model/proof_constants.json`;
- checks each theorem's premise list against its Lean signature;
- runs its own deliberate breaks (a planted `sorry`, a planted axiom, and
  others), which must each turn it red.

`python model/gate_lane_cert.py` runs check 13r and the contract checks.

To check one theorem's axioms by hand, put `#print axioms JLane.<name>` in a
file that imports `JLane` and run `lake env lean <file>`. Every theorem of
record should print `[propext, Quot.sound]` or a subset. `sorryAx` in the list
means a proof is unfinished, and any other name means an added axiom.

## How the files are organised

The root `JLane.lean` imports everything. The families:

| Family | Files (examples) | Purpose |
|---|---|---|
| Core engine, D* | `Params`, `State`, `Step`, `Inv`, `DStar`, `DStar39`, `LemmaA` | the first engine model, port wait, refill spacing |
| Action words | `Act`, `Hold*`, `SelfTimed` | actions, I²C SDA hold, self-timed bytes |
| USB lane | `UsbLane`, `EdfUsb`, `UsbNoStall`, `UsbOn` | the USB lane and its re-anchor |
| Branches and scheduler | `OptA`, `BrRefine`, `GapRun`, `BPrime`, `SchedSat`, `EdfB` | no-prefetch-past-branch words; the shipped dispatcher rule |
| Response bounds | `LemmaAS`, `RespWin`, `RespClose`, `RespSpan`, `RespEdf*`, `MixedClose` | per-lane response-time closures, EDF |
| ARM words | `Armed`, `ArmHalf`, `ArmSplit`, `ArmRetire` | wait-for-edge lanes |
| FALLTHROUGH | `Flush*`, `ArmFT*`, `CloseFSpan` | the flush on a timed ARM |
| Slot buffer | `Slot`, `Buf`, `BufEng`, `ContendB`, `SpareB` | the head/spare buffered engine |
| Composition | `ComposeB`, `TrajB`, `RestartB`, `SlotReadyB` | joining the buffered engine's pieces |
| Earlier armed-run model | `SwapRen*`, `RtlRun`, `ArmA`/`ArmP`/`ArmW`…, `CloseBK*` | superseded by the K6 stack; kept because published results and gate checks still name them |
| K6 stack (model of record) | `K6Spec`, `K6Close`, `K6Disarm`, `K6Rdy`, `K6HeadClose`, `K6Late`, `K6Rel`, `K6Prio`, `K6Usb`, `K6Nk`, `K6Timed`, … | the RTL's own slot placement; the closures of record |

**Names.** Most file and theorem names are short labels from the design log,
not descriptions:
- `K6` is design ruling item 6, the RTL's slot placement.
- `BK` means the buffered engine.
- `T` and `6` suffixes mark the model layer.
- Theorem suffixes: `_rel` in the certificate's release terms, `_nk` without
  K11, `_usb` with the USB lane, `_t` with untimed arms never chosen.
- "Brick X" in a module header is the order the pieces were built in.

The module headers and docstrings give the meaning. The comments keep the
design history: who ruled what, and when. That is deliberate: it is the record
of how these proofs were developed with AI assistance and reviewed.

## Glossary

- **Lane**: one of five independent protocol threads sharing the engine.
- **Release**: the cycle a lane's next action may start (`ts ≤ now`).
- **Head / spare**: the lane's next word and its prefetched successor.
- **(b′)**: the shipped dispatcher rule: choose only a lane whose head is valid.
- **Certificate**: `model/lane_cert.py`'s per-word numbers for an accepted
  program: lateness `lat` (how long after its release a word may still be
  arriving) and response bound `Rr`.
- **K, m, G, S**: per-lane dispatcher budgets from `model/branch_budget.py`;
  `S` bounds the decision cycles other lanes' timeouts can take.
- **Timed / untimed arming**: an ARM with a timeout (a FALLTHROUGH ARM, or a
  plain ARM with a delay), or without one (delay 0, windowed, park).
- **D\***: the action spacing above which the fetch port never delays a lane.
- **ARM, FALLTHROUGH**: wait for a pin edge; the timeout path of a timed ARM.
