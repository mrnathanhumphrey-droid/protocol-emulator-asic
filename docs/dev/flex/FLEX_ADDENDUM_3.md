# Flexibility trial, addendum 3: the chip is now v2.3

Written 2026-12-30, after the ten programs were sealed and before any of them ran on hardware. It adds to `FLEX_FREEZE.md` (sha256
`dc51aa8f68b6ce6af9c864378f77c76fe957cc674bba0300aa610286119e2021`), `FLEX_ADDENDUM_1.md` (sha256
`db2790bdb7685985b10e785a026e0488aabf6e001fafe35686a175b63dad9a2e`) and `FLEX_ADDENDUM_2.md` (sha256
`6501e1bffab4bf381536325a5f586804772f77d6c0013e4bfebc11c145d58463`), which stay as they were locked.

`FLEX_FREEZE.md` says that the chip is tag `v2.2-lock` and that neither the chip nor its FPGA build changes during the trial. **This
addendum changes both.** Two bugs were found in v2.2 and fixed. The fixed chip, v2.3, is the one we submit, so it is the one the trial tests.

| | Before | Now |
|---|---|---|
| Chip | `v2.2-lock`, commit 3206826a | `v2.3-lock`, commit 45a1b535 |
| FPGA bitstream, sha256 | `09872a6945bba64229bf2054fe67b5855a8d0715671f7283c357a9867ee0d95a` | `01c4436b4fd0f335f4f96ae7994d00ccbf2d4bf2105812f3c1680ed264d9a005` |

## What was fixed

Both bugs concern one instruction: an `ARM` with FALLTHROUGH, which waits for an edge and goes on without it after a timeout.

1. **V2E7:** when it timed out while other lanes were busy, the chip could still fetch the word meant for the edge, and run it.
2. **V2E8:** a check that stops the chip on two such `ARM`s placed too close together missed one case, at the very end of the program store.
   The assembler refuses such a program.

- **The fixes were made for the chip, not for the trial.** Our own tests and proofs of the chip found the bugs. No run of the trial
  pointed to either one.
- **When:** the programs were sealed on 2026-12-28 (`HANDINS_SEALED.md`, sha256
  `3d169ace008dd29081908ed2c6c2cfcc27bae2ea772e520960276fc191d16842`, commit 61fc6dc0, 15:33 Eastern). The fixes are commit 25c4e035,
  2026-12-29, 04:42 Eastern. No program of the trial had run on hardware by then, and none has at the time of writing.
- One Verilog file differs between v2.2 and v2.3: `src/pe_engine.v`. The settings of the silicon layout also gained one step, which fills a
  gap in the metal that is too narrow for the factory's rules. It changes no logic and is not part of the FPGA build.
- The bench's own logic around the chip is the same in both FPGA builds.

## What it means for the ten programs

**None of them uses the changed instruction,** neither the ten hand-ins nor the ten first drafts. We read every image they load in the
simulator. The programs that use `ARM` use it without FALLTHROUGH.

One experiment on the way did use it: a test program of Claude's in the STM8 session (simulation 7, third run). It is in neither the first
draft nor the hand-in. We ran that simulation again on both versions, and every output pin was the same in every clock cycle.

We also ran all twenty in the simulator on both versions, with the part model of their author's own simulation where there was one, and
again with no part. Both versions accepted the same images, and in every run that finished, every output pin was the same in every clock
cycle. Three simulations of Claude's SD programs, none with its card model as the author ran it, stopped at our simulator's limit of 400
million cycles; their last run was not compared. This was a simulation: the bench decides.

## What does not change

- **The programs.** The files run on the bench have the sha256 values in `HANDINS_SEALED.md`. No author is asked to change anything.
- **The judges and the task sheets,** as in `JUDGES_SEALED.md` (sha256 `ecf79f2c3c65ffb90534981eb7017058c6907a6c34326b3b0c235b0e8536bd97`).
- **The scores, the limits, the controls and every other rule** of the freeze and addenda 1 and 2.

Every counted run is made on v2.3. All FPGA builds have the same file name and size, so `bench_run.py` now refuses a run unless the build
loaded into the board has the sha256 above. In a repair round, the author's simulator holds v2.3 as well.
