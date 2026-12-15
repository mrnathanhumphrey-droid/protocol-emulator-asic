# JLane: machine-checked timing proofs for the protocol engine

This Lean 4 project proves timing properties of the chip's protocol engine
(`src/pe_engine.v`): when each lane's actions can run, how long a lane can be
kept waiting by the others, and when the shared instruction-fetch port can or
cannot delay a lane. These bounds are what the assembler's "accepted / refused"
verdict rests on, so they need to be proved rather than only measured.

Everything here builds with Lean's standard axioms only (`propext`,
`Quot.sound`): no `sorry`, no `axiom`, no `native_decide`, no Mathlib.

## What is modelled

- **The engine**: five lanes sharing one dispatcher and one fetch port. Each
  lane holds a head word (its next action) and a spare (a prefetched word).
  The dispatcher picks, by earliest deadline, a released lane whose head is
  valid; the fetch port refills heads and spares. The model of record is the
  K6 step (`K6Spec.stepBT6`; `step_b.step_bpr6` is its Python twin), which
  follows the RTL's own placement of words in the two slots.
- **A program**: per lane, whether it is live, its minimum action spacing
  `dly`, and the extras, retirements, ARM (wait-for-edge) and FALLTHROUGH
  words the assembler emits.
- **Out of scope** (listed in `State.lean`'s header): data and addresses (they
  decide *what* happens, never *when*), header loading, and the USB lane's
  re-anchor, which has its own model in `UsbLane.lean`.

## What is proved (headline results)

| Result | Where | In plain words |
|---|---|---|
| `sched_contract_sat`, `global_names_ready_unsat` | `SchedSat.lean` | The scheduler assumptions the bounds use can all hold at once: a concrete scheduler meets them. The tempting stronger assumption, "an idle cycle with any released lane picks a winner", **cannot** hold for a scheduler that only picks lanes with a loaded word. This file proves that, so no theorem can rest on it unnoticed. |
| `stall_free_bprime` | `BPrime.lean` | The shipped dispatcher never wastes a cycle on a lane whose next word is missing. |
| `lemmaA_b` | `BPrime.lean` | A lane that waits `t` cycles, ready and with its word loaded, sees at least `(t − 2) / 3` other lanes' actions in that time: the counting step every response bound uses. |
| `wb_closeA_D_head`, `head_at_release_K6` | `K6HeadClose.lean` | The per-lane response bound on the engine's run (the K6 model of record): every action of a live lane completes within `K + 2` cycles of its release, given the program's spacing conditions, the certificate, and the scheduler contract. `head_at_release_K6` proves, in the same induction, that a waiting live lane's next word has been fetched by its release. It holds for lanes the certificate never makes late (lateness 0). |
| `wb_closeA_D`, `wb_closeBK_span_K11` | `K6Disarm.lean`, `CloseBKSpan.lean` | The same bound with "the waiting lane's word is fetched" (`hhead`) taken as a premise: the K6 form is what `wb_closeA_D_head` discharges; the second is on the earlier armed-run model. |
| `ready_pc1_plain_K6` and siblings | `K6Rdy.lean`, `K6TrajW.lean` | Case by case (plain word, word after a branch, ARM word, spare): the lane's next word is loaded by its release, given the fetch port's service conditions. |
| `dstar`, `dstar39` | `DStar.lean`, `DStar39.lean` | Refill spacing, on the earlier dispatcher model. With actions at least 20 cycles apart and the response bound `R ≤ 14` as a hypothesis, no lane waits on the fetch port (`dstar`). With no outside hypothesis, 39 cycles suffice (`dstar39`). |

`model/gate_lean_build.py` holds the full published list (about 880 theorems).
On every CI run it builds the project, prints `#print axioms` for each theorem,
and checks that each theorem's hypotheses are exactly the ones its premise list
names.

## Status

- **Fixed:** ten response-bound theorems took both "pick only a loaded lane"
  and the unrestricted "always pick someone". Those two cannot both hold, so
  the ten were vacuous. They now rest on the satisfiable contract
  (`SchedSat.NamesReadyValid`) plus the explicit premise `hhead`.
- **Proved:** `hhead` itself, on the K6 model of record
  (`head_at_release_K6`), so `wb_closeA_D_head` stands without it.
  - **Two more over-strong premises found and corrected along the way.** The
    head premise had covered unused lanes, which never refill. The fetch-order
    premise `hpet` was stated over a wider window than the RTL contract
    guarantees.
- **Open:** lanes with deliberately late words. The certificate may release a
  word before its refill lands; the USB program has 10 such words. The bound
  without `hhead` is proved for lanes with no late word. The late-word case
  needs the certificate's lateness carried through the same induction, and
  that is the next proof.
- **Open:** the earlier armed-run model's two closures (`CloseBK*`) still take
  `hhead`. That model is superseded by K6.
- **Tie to the RTL:**
  - `Replay.lean` replays RTL traces through the Lean step (CI job LN1, run on
    request).
  - The step's Python twin is replayed against the RTL on every push
    (`model/gate_replay_k6.py`).
  - `model/gate_lean_anchors.py` checks that every RTL text a proof comment
    cites still exists in `src/pe_engine.v`.

## Build and check

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in
`lean-toolchain` (Lean v4.30.0); there are no other dependencies.

```
cd lean/JLane
lake build            # the library: every theorem
lake build replay     # the trace-replay executable
```

A full build from scratch takes about 2 minutes on one CPU core and under
1 GB of memory.

From the repository root, `python model/gate_lean_build.py` does the full check:
- rebuilds the project;
- checks there is no `sorry` or `axiom`;
- prints and checks every published theorem's axioms;
- checks the proof constants against `model/proof_constants.json`;
- checks each theorem's premise list;
- runs its own deliberate breaks (a planted `sorry`, a planted axiom, and
  others), which must each turn it red.

To check one theorem's axioms by hand, put `#print axioms JLane.<name>` in a
file that imports `JLane` and run `lake env lean <file>`.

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
| K6 stack (model of record) | `K6Spec`, `K6Close`, `K6Disarm`, `K6Rdy`, `K6Ready`, … | the RTL's own slot placement; the bounds that ship |

**Names.** Most file and theorem names are short labels from the design log,
not descriptions:
- `K6` is design ruling item 6, the RTL's slot placement.
- `BK` means the buffered engine.
- `T` and `6` suffixes mark the model layer.
- "Brick X" in a module header is the order the pieces were built in.

The module headers and docstrings give the meaning. The comments keep the
design history: who ruled what, and when. That is deliberate: it is the record
of how these proofs were developed with AI assistance and reviewed.

## Glossary

- **Lane**: one of five independent protocol threads sharing the engine.
- **Release**: the cycle a lane's next action may start (`ts ≤ now`).
- **Head / spare**: the lane's next word and its prefetched successor.
- **(b′)**: the shipped dispatcher rule: pick only a lane whose head is valid.
- **D\***: the action spacing above which the fetch port never delays a lane.
- **K, R**: per-lane response-window and response-bound constants from the
  certificate (`model/proof_constants.json`).
- **ARM, FALLTHROUGH**: wait for a pin edge; the timeout path of a timed ARM.
