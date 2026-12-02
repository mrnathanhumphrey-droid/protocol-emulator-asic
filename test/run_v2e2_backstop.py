#!/usr/bin/env python3
"""run_v2e2_backstop -- the V2E2 RTL BACKSTOP (Wilson 12-01).

V2E2 (docs/V2_DEFECTS.md): a FALLTHROUGH ARM at another FT ARM's PC+1 or PC+2 breaks the slot
buffer's word order. pe_isa refuses the placement at load (03b8c4e). An image that BYPASSES
the loader (a test-only raw image, never pe_isa) still reaches dispatch, and there the RTL
must halt the lane with config_err -- the switched-off-opcode path -- never misorder silently.

  ARMS (test/tb_within.v, lane 0, no peer answer so every FT ARM times out to PC+1):
    pc1   FT ARM, FT ARM at PC+1   -> lane halted, no timeout sticky, pe_isa refuses it too
    pc2   FT ARM, LEVEL, FT ARM at PC+2 -> lane halted, no timeout sticky
    ctrl  FT ARM, LEVEL, LEVEL, FT ARM at PC+3 (legal) -> lane live
  MUST-FIRE: M_V2E2_NO_BACKSTOP -- the pc1 arm's lane stays live (red).

POSITIVE TOKEN: `GATE v2e2_backstop: PASSED`.
"""
from __future__ import annotations

import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import pe_isa as I            # noqa: E402
import run_within_mf as W     # noqa: E402  (watchdog runner + bench)
from toolchain import banner, tool   # noqa: E402

B = 3
GAP = 20
NCYC = 6000


def image(kind):
    ft = I.act_arm(B, 0, 200, ft=True)
    lvl = I.act(I.OP_LEVEL, I.UO0 + 2, 1, GAP)
    mid = {"pc1": [ft], "pc2": [lvl, ft], "ctrl": [lvl, lvl, ft]}[kind]
    prog = [I.act(I.OP_LEVEL, I.UO0, 0, GAP), ft] + mid + [I.act(I.OP_LEVEL, I.UO0, 1, 400),
                                                           I.act(I.OP_REARM, 0, 1, 12)]
    l0 = I.ACT_BASE
    lp = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    headers = [I.hdr(I.UO0, I.UO0, 1, 12, 0, 24, 36, l0)]
    for n in range(1, I.N_LANES):
        headers.append(I.hdr(n + 3, n + 3, 0, 500, 0, 200, 240, lp))
    return I.join_image(headers, prog)


def run_case(vvp, tmp, tag, img):
    import sim_run
    ip = os.path.join(tmp, "v2e2_%s.hex" % tag)
    I.write_image(ip, img)
    sim_run.scratch_image("run_v2e2_backstop", ip)
    op = os.path.join(tmp, "v2e2_%s.log" % tag)
    rc, out = W.run(sim_run.vvp(["-n", vvp, "+IMG=%s" % ip, "+NBYTES=%d" % I.STORE_BYTES,
                                 "+OUT=%s" % op, "+CS=0", "+SCK=1", "+B=%d" % B, "+DLY=0",
                                 "+NCYC=%d" % NCYC], images=[ip]))
    st = {}
    if os.path.isfile(op):
        for ln in open(op, encoding="ascii"):
            t = ln.split()
            if t and t[0] == "S":
                st = {k: int(v) for k, v in (kv.split("=") for kv in t[1:])}
    return st, out


#: the coverage sweep's arms (Nathan 12-02, Q2): pc2 / ctrl on tb_within, written under COV_DIR --
#: the sweep measures REACH (the backstop's halt), this gate judges. pc1 is left out: the backstop
#: is ONE branch (PC+1 or PC+2), pc2 takes it, and pc1's FT ARM at PC+1 is the shape gate_lane_cert's
#: check 25 refuses in the image universe every sweep image joins.
COV_DIR = "probe_cov_v2e2"


def coverage_arms():
    """[(label, plusargs)] for test/benchset.py's tb_within; images "cv2e2_"-prefixed."""
    import sim_run
    os.makedirs(os.path.join(ROOT, COV_DIR), exist_ok=True)
    out = []
    for kind in ("pc2", "ctrl"):
        f = "%s/cv2e2_%s.hex" % (COV_DIR, kind)
        I.write_image(os.path.join(ROOT, f), image(kind))
        sim_run.cov_image("run_v2e2_backstop", os.path.join(ROOT, f))
        out.append(("v2e2_" + kind, ["+IMG=" + f, "+NBYTES=%d" % I.STORE_BYTES,
                                     "+OUT=%s/cv2e2_%s.log" % (COV_DIR, kind), "+CS=0", "+SCK=1",
                                     "+B=%d" % B, "+DLY=0", "+NCYC=%d" % NCYC]))
    return out


def main() -> int:
    banner("iverilog", "vvp")
    import run_pit_capture as RP
    probs = []
    for kind, refused in (("pc1", True), ("pc2", True), ("ctrl", False)):
        p = I.arm_lane_problems(image(kind))
        if bool([x for x in p if "V2E2" in x]) != refused:
            probs.append("pe_isa %s the %s image" % ("accepts" if refused else "refuses", kind))
    with tempfile.TemporaryDirectory(prefix="pe_v2e2_") as tmp:
        for defs, arms in (((), ("pc1", "pc2", "ctrl")), (("M_V2E2_NO_BACKSTOP",), ("pc1",))):
            vvp = os.path.join(tmp, "tb_%s.vvp" % ("mf" if defs else "clean"))
            rc, out = W.run([tool("iverilog"), "-g2012", "-I", ROOT] + ["-D%s" % d for d in defs]
                            + ["-o", vvp, "-s", W.TOP, W.BENCH] + RP.RTL)
            if rc != 0:
                print("*** build failed: %s" % out[-400:])
                return 1
            for kind in arms:
                if defs:
                    # without the backstop the misordered lane can wedge the simulation (V2E2's
                    # broken word order); a 120 s cap turns that hang into a verdict
                    W.CAP_S, hung = 120, False
                    try:
                        st, out = run_case(vvp, tmp, kind + "_mf", image(kind))
                    except RuntimeError as e:
                        st, hung = {}, str(e)
                    W.CAP_S = 900
                    live = st.get("live0")
                    red = bool(hung) or live != 0
                    print("  must-fire M_V2E2_NO_BACKSTOP on pc1: %s"
                          % (("red  ok -- the simulation wedged (%s)" % hung) if hung else
                             ("red  ok -- the lane ran on (live %s)" % live) if red
                             else "*** MUST-FIRE FAILED (the lane halted anyway)"))
                    if not red:
                        probs.append("M_V2E2_NO_BACKSTOP: pc1 still halted")
                    continue
                st, out = run_case(vvp, tmp, kind, image(kind))
                live, to = st.get("live0"), st.get("timeout0")
                want_live = 1 if kind == "ctrl" else 0
                good = st and live == want_live and to == 0
                print("  %-5s live %s timeout %s  %s" % (kind, live, to, "ok" if good else
                      "*** want live %d, no timeout" % want_live))
                if not good:
                    probs.append("%s: live %s timeout %s" % (kind, live, to))
    for p in probs:
        print("  ***", p)
    print()
    print("GATE v2e2_backstop: %s" % ("PASSED" if not probs else "FAILED (%d)" % len(probs)))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
