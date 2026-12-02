#!/usr/bin/env python3
"""run_window_top -- the WINDOW COUNTER at the TOP of its range (RTL-15, timer T8), CI-only.

hi = 1023 ticks at x4096 (lo 2): each arm is the real ~4.2 M cycles (~10 min of vvp; no bench
prescale override exists), so these arms left test/run_window.py (a pre-push gate) for this
CI-only runner. Everything here is run_window's own code, imported: the images (`img_for`), the
B delays (`dly_of`), the derivation of the LATE verdict cycle (`top_late`) and the judging
(`judge`) -- this file only chooses WHICH arms run.

  PASS ARMS (run_window.TOP_CASES):
    top_inside   B reaches the ARM one cycle before count 1023: a hit, the edge path's timing
                 (equal to the unwindowed control's gap, measured here first)
    top_at_hi    B reaches the ARM on the 1023 cycle: LATE exactly there, one notice, halted
    top_never    no B: LATE at the same derived cycle, one notice, halted
  MUST-FIRE (run_window.TOP_MUTANTS; its arm must go RED):
    M_WIN_HI_GT  the hi compare as > : at hi = 1023 the saturated count never passes it, so
                 top_never never closes (the lane hangs armed)

iverilog on Windows. Every run under a psutil watchdog. POSITIVE TOKEN: `GATE window-top: PASSED`.
"""
from __future__ import annotations

import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import run_window as RW       # noqa: E402  (its images, derivation, judge and runners)
from toolchain import banner  # noqa: E402


def main() -> int:
    banner("iverilog", "vvp")
    RW.GENERATOR = "run_window_top"        # its images are registered under this runner
    probs = RW.own_image_problems(RW.TOP_CASES)
    print("  static: pe_isa accepts the %d top images: %s"
          % (len(RW.TOP_CASES), "ok" if not probs else "*** NO"))
    with tempfile.TemporaryDirectory(prefix="pe_window_top_") as tmp:
        vvp, out = RW.build(tmp, "tb_win.vvp")
        if vvp is None:
            print("*** build failed: %s" % out[-600:])
            return 1
        probs += RW.measure_refs(vvp, tmp, fts=(False,))   # top_inside judges against REF[False]
        for c, ps in RW.TOP_CASES:
            probs += RW.pass_arm(vvp, tmp, c, ps)
        for m in RW.TOP_MUTANTS:
            probs += RW.must_fire(tmp, m)
    return RW.finish(probs, "window-top")


if __name__ == "__main__":
    sys.exit(main())
