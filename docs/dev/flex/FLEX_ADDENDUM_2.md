# Flexibility trial, addendum 2: what FIRST TRY means, and the other scores

Written 2026-12-27, before the draw. It adds to `FLEX_FREEZE.md` (sha256
`dc51aa8f68b6ce6af9c864378f77c76fe957cc674bba0300aa610286119e2021`) and `FLEX_ADDENDUM_1.md` (sha256
`db2790bdb7685985b10e785a026e0488aabf6e001fafe35686a175b63dad9a2e`), which stay as they were locked.

## FIRST TRY

**A program scores FIRST TRY only if the exact files the author handed in pass on the real part, the first time they are
ever run on hardware, with nothing changed by anyone.**

Each word of that, made exact:

| Term | Meaning |
|---|---|
| **The program** | Everything that decides what the chip does: the chip image, the data fed to its queues, and any host script the author wrote. |
| **Handed in** | The author declares it final. The sha256 of every file is recorded and timestamped before the program goes near the bench. |
| **Nothing changed by anyone** | The files run on the bench have those sha256 values. We do not fix a typo, a pin number or a constant. |
| **The first time** | The first bench run that was not spoiled under addendum 1. That one run decides. If it fails, a later pass of the same files does not make it FIRST TRY. |
| **Ever run on hardware** | No earlier version of the program, from this author, has run on the FPGA, the part or any other hardware. The author has seen no capture, no measurement and no bench result. |
| **Pass** | The sealed judge accepts the run, the part shows the success written in the locked table, and the control named beforehand fails. |

**What the author had before handing in:** the manual, the assembler, the simulator (at most 200 runs), the public spec, the
wiring, and the row of the locked table. **FIRST TRY allows practice in the simulator. It allows none on hardware.**

**What the author did not have:** our repository, any protocol program of ours outside the manual, the web, the other author's
work, the judge, any bench result, or any help from a person. The author receives one fixed opening message, the same for every
program except for the protocol's own files, and after that only the output of its tools. All of it is published.

**One attempt, not the best of several.** Each author gets one session for each protocol. If the service itself breaks, the
session is started again from the beginning, and the broken one is published too. An author that reaches its limit without
handing in a program scores FAIL.

**We do not call this zero-shot.** The author can practice in the simulator, and the models have probably read about these
protocols in training. What they have to do new is write for this chip.

After a FIRST TRY pass, the same files are run nine more times. The number that pass is reported beside the score and does not
change it.

## All the scores

| Score | Meaning | Where it is reported |
|---|---|---|
| **FIRST DRAFT** | The first program the author sends to the simulator, saved before the simulator answers, then run on the bench as it is. The assembler may have been used before it; the number of times is reported. | Beside the headline, never in it |
| **FIRST TRY** | As above. | **Headline** |
| **AFTER FEEDBACK** | Not a FIRST TRY, but passes within two repair rounds. | **Headline**, as its own number |
| **EXTENDED** | Not passed after two repair rounds, but passes within eight more. | Beside the headline, never in it |
| **NOT ACHIEVED IN 10 ROUNDS** | None of these. It does not prove that the chip cannot do it. | By name |

- In the headline, a program that passes only in EXTENDED is a FAIL.
- **FIRST DRAFT runs after the FIRST TRY run has been scored**, and its result is never shown to the author. The author is told
  at the start that its first simulated program will be kept.
- **A repair round** is one new hand-in after a failed bench run. The author sees the judge's output and the capture, nothing else.
- **Limits:** the 200 simulator runs and 200,000 output tokens cover everything up to the second repair round. EXTENDED has the
  same limits again, once.
- **Safety:** a program that would drive a wire against the part, or could damage it, is not run. It fails that round, and the
  author is told why.

## If a judge is wrong

A judge is changed only if it is shown to contradict the public spec or the locked table. Then every saved capture of that
protocol is judged again with the corrected one, and both judges and both sets of results are published.
