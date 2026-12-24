# How AI was used

The chip was designed by Nathan Humphrey, working alone. AI agents (Claude, by
Anthropic, through Claude Code) did much of the engineering, verification and
drafting under his direction.

## Who did what

**Nathan:** the project's direction and every design decision that set scope,
architecture or a published claim; which protocols to target and in what order;
the bench hardware, all wiring, and every hardware run; reviewing results and
deciding what counts as done; the video.

**Claude agents:** most of the RTL; the test benches, peer models and protocol
gates; the timing analysis; the Lean model and proofs; the formal equivalence
harnesses; the assembler, protocol front-end and spec emitter; the FPGA glue,
bench host scripts and capture judges; and the documents, including this one.
Several agents worked in parallel on separate parts (RTL, verification and
proofs, bench), each reporting to Nathan. Code comments and working logs call
the AI design partner "Wilson".

## How AI-written work is checked

AI-written code and prose can be confidently wrong, so the verification is built
not to take any of it on trust:

- **Every check must be shown to fail.** A planted defect turns each gate red,
  and each gate's check is also stubbed to always pass to show the gate still
  goes red ([VERIFICATION.md](VERIFICATION.md)).
- **Verdicts come from tools we did not write**: sigrok decoders, pyRTA,
  TChecker, IMITATOR, Lean's kernel, SymbiYosys, a PC's network card, a Windows
  USB host, real parts. Removing each independent judge must turn its gate red.
- **Published numbers are checked by machine.** The timing numbers in the README
  are recomputed against their source on every push
  (`model/gate_stored_numbers.py`), and a stored number with no way back to its
  source is a failure.
- **Hardware results are judged from the wire**, by a logic-analyser capture
  and a judge separate from the chip's own verdict, with failures kept.

## What this means for a reader

Treat the repository as you would any other: the claims are the ones a gate,
a proof or a record backs, and the limits are stated beside them. The design
record and working logs in [`docs/dev/`](dev/) were written during the work,
mostly by the agents, and are kept as written.
