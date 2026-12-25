"""THE D* THEOREM'S CHECK -- a lane spaced at d >= D* is never released with an empty head.

⛔⛔ WHY THIS IS THE LOAD-BEARING GATE. The one published timing claim is
`d_min >= D* = k*L_REFILL = 20  ->  J = 1`. On v2 (the (b') dispatcher, `pe_engine.v`
`ready_hd = rdy_rel & l_actv[hix]`) a lane whose next word is missing is simply not
ready: it delays only itself. So J = 1 on v2 means exactly "the head is valid when the
lane is released", and the quantity that falsifies it is the number of cycles a lane
spends RELEASED WITH AN EMPTY HEAD (`pf_rdy[lane]`, tb_jlane's `blocked`).

THE THEOREM: docs/J_LANE_PROOF.md, Theorem 3; on v2 in Lean `DStarK6.dstar_k6` (two-part
rule `d >= D* + B`, `2d >= Rr + 26 + B`) and `DStarK6.dstar20_k6` (equal deadlines).

⛔⛔ a2/dstar (12-24): WHY THE OLD VERSION OF THIS GATE COULD NOT MEASURE ANYTHING ON v2.
Its control read 0 and so did everything else; three causes, all fixed here.
  1. THE QUANTITY. It judged `rq`: blocked AND the engine idle AND not the winner. Under
     (b') a blocked lane is never the winner, and every blocked cycle in which another
     lane executes is filed under `exec`. The J quantity is `sum` (blocked cycles per
     release interval, max over intervals) and `blk` (blocked cycles in the window,
     interval-free). Both were already on the JLANE line. `rq` is still printed.
  2. THE CONTROL STIMULUS. Arm C (8, 100 x4) loads the port to 4/8 + 16/100 = 0.66 < 1,
     and (b')'s prefetch serves the one fast lane's empty head first (`pf_q`), so 0 is
     the right v2 answer there. "d_min < 20" is not "the port is overloaded". The
     controls are now UNIFORM 19 and 18: port load 20/19, 20/18 > 1, so a refill backlog
     -- and with it blocked cycles -- is forced by counting. Arm C stays, informational.
  3. THE CONTROL MUTANT. M_PF_LIVE_WINNER under (b') serves `pf_w`, the same target
     unregistered: late heads one cycle SOONER. It is not the pre-TF3 port any more,
     and it no longer degrades anything. Not used.
  And the sweep never ran its own tight point: `--five 20 21 22 23 24` loads the port to
  0.876. Uniform d = 20 on all five lanes (load exactly 1) is now a cell, with two
  EDF-order variants (every timestamp starts at 0, so the EDF order is the ISA's only
  reordering knob short of a branch).

THE FALSIFIER, pre-stated: any cell at d >= D* with a lane whose max `sum` is non-zero.
THE CONTROL, pre-stated: each uniform sub-D* cell has some lane with `blk` > 0.

⚠ CONTROLS ARE JUDGED ON THE WINDOW ONLY. An overloaded lane is backlogged: ready almost
always, few release edges, not stationary. tb_jlane then prints its interval-count and
stationarity preconditions as FAIL; for a control those two are expected and ignored --
`blk` needs neither. Every other precondition still voids the cell. 200k cycles, not 1M:
the backlog grows ~0.013 (19) / ~0.028 (18) refills per cycle, i.e. a lateness of about
10k / 20k cycles by 200k, well inside the 16-bit timestamp's +-2^15; at 1M it would wrap.

⚠ STEADY STATE ONLY, declared (warm-up printed). The cold start is a separate regime.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
from toolchain import banner, tool          # noqa: E402  ruling V
import sim_run                              # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SCRATCH = os.environ.get("PE_SCRATCH",
                         os.path.join(os.environ.get("TEMP", "/tmp"), "pe_ds"))

L_REFILL, N_LANES = 4, 5
D_STAR = N_LANES * L_REFILL          # 20
NCYC, WARMUP, MIN_WINDOW, MIN_IV = 200000, 20000, 100000, 100

# ⭐ THE SAME SEVEN POINTS `price_j_sweep.sh` MEASURES, each `--five d d+1 .. d+4`, so d is
# the MINIMUM delay. Registered in model/v3_table.py (DSTAR_D, plus d = 20's tracked image).
D_POINTS = [20, 21, 22, 25, 30, 40, 60]
# ⭐ THE TIGHT POINT: uniform 20 x5, port load exactly 1. `None` = build_five's deadlines
# (2d each, equal); a tuple = `--five-dl` with those EDF deadlines. Registered in
# model/v3_table.py (DSTAR_TIGHT_DL).
TIGHT = [("u20", None), ("u20 dl 40..44", (40, 41, 42, 43, 44)),
         ("u20 dl 44..40", (44, 43, 42, 41, 40))]
# ⛔ THE CONTROLS: uniform sub-D*, port load > 1. They MUST read blk > 0 on some lane.
# Registered in model/v3_table.py (DSTAR_CTRL_D).
CONTROLS = [19, 18]
# informational: sub-D* (d = 8 < D*) and under-loaded; printed, no verdict -- no theorem applies
# below D*, so its reading is reported, not predicted
INFO = ("arm C", [8, 100, 100, 100, 100])

SRCS = ["src/pe_engine.v", "src/pe_store.v", "src/project.v"]

#: tb_jlane precondition lines a BACKLOGGED control lane fails by construction
CTRL_EXPECTED_FAILS = ("complete intervals", "intervals 1st/2nd half",
                       "last new max at cycle")


def run(cmd, cwd=ROOT):
    return subprocess.run(cmd, capture_output=True, text=True,
                          encoding="utf-8", errors="replace", cwd=cwd)


def build(defines=()):
    os.makedirs(SCRATCH, exist_ok=True)
    out = os.path.join(SCRATCH, "jlane%s.vvp" % "".join("_" + d for d in defines))
    r = run([tool("iverilog"), "-g2012", "-o", out, "-s", "tb_jlane",
             "-Ptb_jlane.SPL_CFG=2"] + ["-D%s" % d for d in defines] + ["test/tb_jlane.v"] + SRCS)
    if r.returncode != 0:
        print("*** build failed")
        print((r.stdout + r.stderr)[-700:])
        return None
    return out


KEYS = ("lane", "sum", "run", "wall", "iv", "drop", "fire", "win", "agg",
        "rdy", "blk", "free", "gap", "full", "rq", "dd")
JLANE_RE = re.compile(r"JLANE " + " ".join(r"%s=(\d+)" % k for k in KEYS))


def one(vvp, base, nbytes, lane, ncyc=NCYC, warmup=WARMUP):
    r = run(sim_run.vvp([vvp, "+IMG=%s" % img_path(base).replace(os.sep, "/"),
                         "+NBYTES=%d" % nbytes,
                         "+LANE=%d" % lane, "+NCYC=%d" % ncyc, "+WARMUP=%d" % warmup],
                        images=[img_path(base)]))
    txt = r.stdout + r.stderr
    m = JLANE_RE.search(txt)
    if not m:
        return None, ["no JLANE line"]
    d = {n: int(m.group(i + 1)) for i, n in enumerate(KEYS)}
    fails = [l.strip() for l in txt.splitlines()
             if "*** FAIL" in l or "*** VOID" in l]
    return d, fails


def make_image(base, delays, dsched=None):
    """Write the cell's image UNDER SCRATCH and record its provenance (sim_run.scratch_image,
    generator run_dstar_check): a generated image in the committed tree is refused by sim_run
    (a2/dstar 12-24: the sweep stopped at d = 21 on exactly that). Returns the byte count."""
    import make_smoke_image as m
    from pe_isa import write_image
    os.makedirs(SCRATCH, exist_ok=True)
    path = img_path(base)
    img = (m.build_five(list(delays)) if dsched is None
           else m.build_five_dl(list(delays), list(dsched)))
    write_image(path, img)
    sim_run.scratch_image("run_dstar_check", path)
    with open(path, encoding="ascii") as fh:
        return len([w for w in fh.read().split() if w])


def img_path(base):
    return os.path.join(SCRATCH, base + ".hex")


def cell(vvp, label, base, delays, dsched, mode):
    """mode: 'zero' (every lane max sum = 0), 'ctrl' (some lane blk > 0), 'info'.
    Returns (row, rc)."""
    nbytes = make_image(base, delays, dsched)
    if nbytes is None:
        print("    %-16s *** could not build the image" % label)
        return None, 1
    rows, void = [], []
    for lane in range(N_LANES):
        p, fails = one(vvp, base, nbytes, lane)
        if p is None:
            void.append("lane %d: %s" % (lane, fails))
            continue
        if mode == "ctrl":
            fails = [f for f in fails if not any(k in f for k in CTRL_EXPECTED_FAILS)]
            if p["win"] < MIN_WINDOW:
                void.append("lane %d window %d" % (lane, p["win"]))
                continue
        else:
            if p["win"] < MIN_WINDOW:
                void.append("lane %d window %d" % (lane, p["win"]))
                continue
            if mode == "zero" and p["iv"] < MIN_IV:
                void.append("lane %d only %d intervals" % (lane, p["iv"]))
                continue
        if fails and mode != "info":
            void.append("lane %d: %s" % (lane, fails[0][:48]))
            continue
        rows.append(p)
    if void:
        print("    %-16s *** NO READING: %s" % (label, "; ".join(void)[:60]))
        return None, (0 if mode == "info" else 1)
    sums = [p["sum"] for p in rows]
    blks = [p["blk"] for p in rows]
    rqs = [p["rq"] for p in rows]
    if mode == "zero":
        ok = max(sums) == 0
        verdict = "sum = 0  ok" if ok else "*** FALSIFIER FIRED: max sum = %d" % max(sums)
    elif mode == "ctrl":
        ok = max(blks) > 0
        verdict = "blk > 0  ok" if ok else "*** blk = 0 -- the instrument sees nothing here"
    else:
        ok = True
        verdict = "(informational; no theorem below D*)"
    print("    %-16s sum %-18s blk %-30s rq %-14s %s"
          % (label, " ".join(map(str, sums)), " ".join(map(str, blks)),
             " ".join(map(str, rqs)), verdict))
    return (label, sums, blks, rqs), (0 if ok else 1)


def main() -> int:
    banner("iverilog", "vvp")   # ruling V2: the log names the binary that ran
    print()
    print("=" * 78)
    print("THE D* THEOREM -- a lane at d >= D* = %d is never released with an empty head"
          % D_STAR)
    print("=" * 78)
    print("  theorem  : docs/J_LANE_PROOF.md Theorem 3; Lean DStarK6.dstar_k6 / dstar20_k6")
    print("  falsifier: ANY cell at d >= D* with a lane whose max per-interval `sum`")
    print("             (released-with-empty-head cycles) is non-zero")
    print("  control  : uniform 19 / 18 (port load > 1): some lane has `blk` > 0")
    print("  run      : %d cycles, %d warm-up, every cell -> STEADY STATE only" % (NCYC, WARMUP))
    print()
    vvp = build()
    if vvp is None:
        return 1
    rc = 0
    n_zero = n_ctrl = 0
    print("  --- PORT-FEASIBLE (--five d..d+4): the theorem predicts sum = 0 ---")
    for d in D_POINTS:
        row, r = cell(vvp, "d=%d..%d" % (d, d + 4), "probe_ds%d" % d,
                      [d + i for i in range(5)], None, "zero")
        rc |= r
        n_zero += 1 if row else 0
    print()
    print("  --- TIGHT (uniform 20 x5, port load 1): the theorem predicts sum = 0 ---")
    for i, (label, dl) in enumerate(TIGHT):
        row, r = cell(vvp, label, "probe_dsu20_%d" % i, [20] * 5, dl, "zero")
        rc |= r
        n_zero += 1 if row else 0
    print()
    print("  --- CONTROLS (uniform sub-D*, port load > 1): blk MUST be > 0 ---")
    for d in CONTROLS:
        row, r = cell(vvp, "u%d" % d, "probe_dsu%d" % d, [d] * 5, None, "ctrl")
        rc |= r
        n_ctrl += 1 if row else 0
    print()
    print("  --- INFORMATIONAL (sub-D*, under-loaded) ---")
    cell(vvp, INFO[0], "probe_dsC", INFO[1], None, "info")
    print()
    print("-" * 78)
    if rc == 0:
        print("  THEOREM 3 HOLDS on every cell measured: %d cells at d >= D*, max sum = 0 on"
              % n_zero)
        print("    every lane; %d sub-D* controls read blk > 0, so the instrument is shown"
              % n_ctrl)
        print("    to see the quantity it reports as zero above D*.")
        print("  ⚠ A MEASUREMENT, NOT THE PROOF: it can falsify the theorem, not establish it.")
    else:
        print("  *** THE CHECK DID NOT PASS. If the falsifier fired at d >= D*, that is the")
        print("      finding -- record it, do not re-scope the threshold.")
    print()
    print("=" * 78)
    print("  GATE d-star: %s" % ("PASSED" if rc == 0 else "FAILED"))
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
