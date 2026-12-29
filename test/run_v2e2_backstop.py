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

  THE STORE'S END (V2E8, 12-29; test/tb_arm2.v + test/v2e2_mon.v, no edge and one edge at each of
  END_FLIPS). The PC is 9 bits, so PC+2 of an FT ARM at byte 504 is byte 0, lane 0's header; the
  backstop's old sum was 32 bits wide and looked for 512.
    end_wrap   FT ARM at 504, the header at 0 reads as an FT ARM -> halted, config_err, every run
    end_pc2    FT ARM at 232, FT ARM at its PC+2 (240), no wrap  -> halted, config_err, every run
    end_legal  FT ARM at 232, FT ARM at its PC+3 (244)           -> live, no config_err, every run
  Each run must dispatch both FT ARMs (arms=2, the second at its address), or it is vacuous.
  MUST-FIRE: M_V2E2_WIDE (the old sum) -- end_wrap runs on in every run; end_pc2 still halts.
  NOT COVERED: an FT ARM at byte 508 (PC+1 = byte 0, PC+2 = byte 4): not
  this defect (docs/dev/V2_DEFECTS.md V2E8).

POSITIVE TOKEN: `GATE v2e2_backstop: PASSED`.
"""
from __future__ import annotations

import os
import re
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


#: V2E8's arms on tb_arm2: no edge, then one edge at each cycle (the inner FT ARM's dispatch falls
#: inside this span)
END_FLIPS = (-1,) + tuple(range(150, 216, 3))
END_NCYC = 500
#: arm -> (the outer FT ARM's word, the words after it, the inner FT ARM's byte address, must halt)
END_ARMS = {"end_wrap": (118, ("w",), 0, True),
            "end_pc2": (50, ("w", "ft", "w", "w"), 240, True),
            "end_legal": (50, ("w", "w", "ft", "w"), 244, False)}


def end_image(kind):
    """lane 0 = two waits, an FT ARM (timeout 60) at word k, then the arm's words; the other lanes
    chain on a REARM at word 0. In end_wrap lane 0's own header (bytes 0-3) reads as an FT ARM on
    uio[0], timeout 22: the word at PC+2 of byte 504."""
    k, tail, _inner, _halt = END_ARMS[kind]
    wait = lambda d: I.act(I.OP_LEVEL, I.PIN_NONE, 0, d)
    ft = I.act_arm(0, 0, 60, ft=True)
    n = (I.STORE_BYTES - I.ACT_BASE) // I.ACT_BYTES
    prog = [wait(20)] * n
    prog[0] = I.act(I.OP_REARM, 0, 0, 500)     # the chaining re-arm: progress.vh exempts it
    prog[k - 2:k + 1] = [wait(4), wait(4), ft]
    for i, w in enumerate(tail):
        prog[k + 1 + i] = ft if w == "ft" else wait(5)
    base = I.ACT_BASE + (k - 2) * I.ACT_BYTES
    h0 = (I.hdr(3, 0, 0, 11, 0, 5, 10, base) if kind == "end_wrap"
          else I.hdr(I.PIN_NONE, I.PIN_NONE, 1, 9, 0, 9, 18, base))
    rest = I.hdr(I.PIN_NONE, I.PIN_NONE, 1, 9, 0, 9, 18, I.ACT_BASE)
    return I.join_image([h0] + [rest] * (I.N_LANES - 1), prog)


def end_section(tmp):
    """the store's-end arms on the shipped engine, then on M_V2E2_WIDE; -> [problem]"""
    import run_arm2 as A
    import sim_run
    probs, imgs = [], {}
    print("  the store's end (V2E8): %d runs per arm, no edge and one edge at %d..%d"
          % (len(END_FLIPS), END_FLIPS[1], END_FLIPS[-1]))
    x = I._unpack(I.ACT_FIELDS, end_image("end_wrap")[:I.ACT_BYTES], I.ACT_BYTES)
    if x["op"] != I.OP_ARM or not x["mod"] & 2:
        probs.append("end_wrap: bytes 0-3 do not read as an FT ARM (%s)" % x)
    for kind, (_k, _t, _inner, halt) in END_ARMS.items():
        if bool(I.arm_lane_problems(end_image(kind))) != halt:
            probs.append("pe_isa %s the %s image" % ("accepts" if halt else "refuses", kind))
        imgs[kind] = os.path.join(tmp, "v2e2_%s.hex" % kind)
        I.write_image(imgs[kind], end_image(kind))
        sim_run.scratch_image("run_v2e2_backstop", imgs[kind])
    for d in (None, "M_V2E2_WIDE"):
        vvp = os.path.join(tmp, "v2e2_end_%s.vvp" % (d or "clean"))
        r = A.run([tool("iverilog"), "-g2012", "-I", ROOT, "-o", vvp, "-s", "tb_arm2", "-s", "v2e2_mon"]
                  + (["-D%s" % d] if d else []) + [A.BENCH, "test/v2e2_mon.v"] + A.RTL)
        if r.returncode != 0:
            return probs + ["build %s failed: %s" % (vvp, (r.stdout + r.stderr)[-400:])]
        for kind in (tuple(END_ARMS) if d is None else ("end_wrap", "end_pc2")):
            inner, halt = END_ARMS[kind][2:]
            halted = ran_on = other = 0
            for f in END_FLIPS:
                r = A.run(sim_run.vvp([vvp, "+IMG=%s" % imgs[kind], "+IDLE=1", "+PHA=-1", "+PHB=-1",
                                       "+NCYC=%d" % END_NCYC, "+PHA_ABS=%d" % f, "+QUIESCENT"],
                                      images=[imgs[kind]]))
                out = r.stdout + r.stderr
                m = re.search(r"^V2E2MON arms=(\d+) last=(-?\d+) cfgerr=(\w) live0=(\w)", out, re.M)
                got = m.groups() if m else None
                asserts = d is None and "*** ASSERT" in out
                if got == ("2", str(inner), "1", "0") and not asserts:
                    halted += 1
                elif got == ("2", str(inner), "0", "1") and not asserts:
                    ran_on += 1
                else:
                    other += 1
            n = len(END_FLIPS)
            want_halt = halt if d is None else kind == "end_pc2"
            good = (halted if want_halt else ran_on) == n
            print("    %-12s %-9s halted with config_err %d  ran on %d  other %d  of %d  %s"
                  % (d or "clean", kind, halted, ran_on, other, n,
                     ("ok" if d is None or kind == "end_pc2" else "red  ok") if good else "***"))
            if not good:
                probs.append("V2E8 %s %s: wanted all %d runs %s, halted %d, ran on %d, other %d"
                             % (d or "clean", kind, n, "halted" if want_halt else "running on",
                                halted, ran_on, other))
    return probs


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
        probs += end_section(tmp)     # V2E8 (12-29): PC+2 past the store's end
    for p in probs:
        print("  ***", p)
    print()
    print("GATE v2e2_backstop: %s" % ("PASSED" if not probs else "FAILED (%d)" % len(probs)))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
