#!/usr/bin/env python3
"""run_recv -- CLOCK RECOVERY gate: the recovered receive (Wilson 11-26 rulings 1 + 2).

Lane 1 arms on a frame's start edge (HALF: the first sample mid-start-bit), then takes K
RECOVERED-RECEIVE bytes (pe_isa.act_shiftin_rec: the USB-class SHIFTIN off the USB lane, NRZ,
every edge re-anchoring the next sample to edge + d/2). test/tb_recv.v's PEER sends one long
NRZ frame -- an edge at least every 5 bits (CAN-style stuffing) -- at a bit time of
BITP x (1 + ERR/1000), in real time. The engine's pushed bytes must equal the frame, bit-exact.

  PASS ARMS   ERR 0, +-30, +-50 per mille, K = 12 bytes (96 bits): every byte exact, lane live.
              (Without re-anchoring, +-50 drifts 4.8 bits over the frame.)
  LANE MASK   the CAN-lane-only configuration (REC_MASK = lane 2): the same program on lane 1
              is REFUSED -- config_err (no dispatch runs), no byte pushed.
  MUST-FIRE   M_RECV_NO_REANCHOR at ERR +50: the bytes go wrong (red).
  STATIC      pe_isa accepts the recovered receive on lanes 1..4, refuses it on a lane outside
              REC_LANES only via the RTL mask, and refuses mod[0] on it.

POSITIVE TOKEN: `GATE recv: PASSED`.
"""
from __future__ import annotations

import os
import random
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import pe_isa as I            # noqa: E402
import run_within_mf as W     # noqa: E402  (its psutil watchdog runner)
from toolchain import banner, tool   # noqa: E402

BENCH, TOP = "test/tb_recv.v", "tb_recv"
P_RX, BITP, K, LANE = 3, 120, 12, 1
START = 400
NCYC = START + int(BITP * 1.1 * (K * 8 + 4)) + 2000


def frame(seed=7):
    """the bit list: start bit 0, then data with a stuff bit after 5 equal bits, K*8 long"""
    rnd = random.Random(seed)
    out, run, last = [0], 1, 0
    while len(out) < K * 8:
        b = rnd.getrandbits(1)
        if run == 5:
            b = 1 - last
        run = run + 1 if b == last else 1
        last = b
        out.append(b)
    return out


def expect(bits):
    return [sum(bits[8 * k + j] << j for j in range(8)) for k in range(len(bits) // 8)]


def image(lane=LANE, mod0=False):
    l0 = I.ACT_BASE
    prog = [I.act_arm(P_RX, 0, 0, half=True)]
    rec = I.act_shiftin_rec(P_RX, BITP, 8)
    if mod0:
        rec = I.act(I.OP_SHIFTIN, P_RX, 1, BITP, count=8, mod=I.MOD_SELF_TIMED | I.MOD_PAIR)
    prog += [rec] * K
    lp = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    headers = []
    park_pin = 4
    for n in range(I.N_LANES):
        if n == lane:
            # push-pull: a clockless lane names PIN_NONE as its clock, which an open-drain lane
            # may not (1.6s); the receive drives nothing
            headers.append(I.hdr(P_RX, I.PIN_NONE, 1, BITP, 0, 24, 36, l0))
        else:
            headers.append(I.hdr(park_pin, park_pin, 0, 500, 0, 200, 240, lp))
            park_pin += 1
    return I.join_image(headers, prog)


def sim(vvp, tmp, tag, img, err, bits):
    import sim_run
    ip = os.path.join(tmp, "recv_%s.hex" % tag)
    I.write_image(ip, img)
    sim_run.scratch_image("run_recv", ip)
    bp = os.path.join(tmp, "recv_%s.bits" % tag)
    with open(bp, "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%d\n" % b for b in bits))
    op = os.path.join(tmp, "recv_%s.log" % tag)
    rc, out = W.run(sim_run.vvp(["-n", vvp, "+IMG=%s" % ip, "+NBYTES=%d" % I.STORE_BYTES,
                                 "+OUT=%s" % op, "+BITS=%s" % bp, "+NBITS=%d" % len(bits),
                                 "+BITP=%d" % BITP, "+ERR=%d" % err, "+START=%d" % START,
                                 "+NCYC=%d" % NCYC], images=[ip]))
    got, st = [], {}
    if os.path.isfile(op):
        for ln in open(op, encoding="ascii"):
            t = ln.split()
            if t and t[0] == "R" and int(t[2]) == LANE:
                got.append(int(t[3]))
            elif t and t[0] == "S":
                st = {k: int(v) for k, v in (kv.split("=") for kv in t[1:])}
    return got, st, out


def build(tmp, name, defines=()):
    import run_pit_capture as RP
    vvp = os.path.join(tmp, name + ".vvp")
    rc, out = W.run([tool("iverilog"), "-g2012", "-I", ROOT] + ["-D%s" % d for d in defines]
                    + ["-o", vvp, "-s", TOP, BENCH] + RP.RTL)
    if rc != 0:
        raise RuntimeError("build %s: %s" % (name, out[-500:]))
    return vvp


#: the coverage sweep's arms (Nathan 12-02, Q2): this gate's five pass arms (ERR 0, +-30, +-50) on
#: tb_recv, written under COV_DIR -- the sweep measures REACH, this gate judges. The REC_MASK arm
#: is a build define, which a sweep arm does not carry.
COV_DIR = "probe_cov_recv"


def cov_bits(path, bits):
    with open(path, "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%d\n" % b for b in bits))


def coverage_arms():
    """[(label, plusargs)] for test/benchset.py's tb_recv; images "crecv_"-prefixed."""
    import sim_run
    os.makedirs(os.path.join(ROOT, COV_DIR), exist_ok=True)
    bits = frame()
    bp = "%s/crecv.bits" % COV_DIR
    cov_bits(os.path.join(ROOT, bp), bits)
    f = "%s/crecv_lane1.hex" % COV_DIR      # LANE (1); the name wire-feed's entry reads
    I.write_image(os.path.join(ROOT, f), image())
    sim_run.cov_image("run_recv", os.path.join(ROOT, f))
    out = []
    for err in (0, 30, -30, 50, -50):
        tag = "e%d" % err if err >= 0 else "em%d" % -err
        out.append(("recv_" + tag, ["+IMG=" + f, "+NBYTES=%d" % I.STORE_BYTES,
                                    "+OUT=%s/crecv_%s.log" % (COV_DIR, tag), "+BITS=" + bp,
                                    "+NBITS=%d" % len(bits), "+BITP=%d" % BITP, "+ERR=%d" % err,
                                    "+START=%d" % START, "+NCYC=%d" % NCYC]))
    return out


def main() -> int:
    banner("iverilog", "vvp")
    probs = []
    # static
    for ln in I.REC_LANES:
        p = I.usb_problems(image(lane=ln))
        if p:
            probs.append("pe_isa refuses the recovered receive on lane %d: %s" % (ln, p[:1]))
    if not [p for p in I.usb_problems(image(lane=2, mod0=True)) if "CAN mode" in p]:
        probs.append("pe_isa accepts CAN mode off the CAN lane")
    print("  static: pe_isa accepts lanes %s, refuses mod[0]: %s"
          % (list(I.REC_LANES), "ok" if not probs else "*** NO"))
    bits = frame()
    want = expect(bits)
    with tempfile.TemporaryDirectory(prefix="pe_recv_") as tmp:
        vvp = build(tmp, "clean")
        for err in (0, 30, -30, 50, -50):
            got, st, _ = sim(vvp, tmp, "e%d" % err, image(), err, bits)
            good = got == want and st.get("live1") == 1
            print("  pass  ERR %+4d  %d of %d bytes exact, live %s  %s"
                  % (err, sum(a == b for a, b in zip(got, want)), len(want), st.get("live1"),
                     "ok" if good else "*** got %s" % ["%02x" % g for g in got[:12]]))
            if not good:
                probs.append("ERR %+d: bytes %s, want %s" % (err, got[:12], want))
        vm = build(tmp, "mask_lane2", ("TB_REC_MASK=4",))
        got, st, _ = sim(vm, tmp, "mask", image(), 0, bits)
        good = not got and st.get("cfg") == 1      # config_err stops every dispatch; live stays
        print("  mask  REC_MASK = lane 2 only, program on lane 1: %d bytes, live %s, config_err %s  %s"
              % (len(got), st.get("live1"), st.get("cfg"), "ok -- refused" if good else "*** NOT REFUSED"))
        if not good:
            probs.append("lane mask: lane 1 not refused under REC_MASK = lane 2")
        vmf = build(tmp, "mf", ("M_RECV_NO_REANCHOR",))
        got, st, _ = sim(vmf, tmp, "mf", image(), 50, bits)
        red = got != want
        print("  must-fire M_RECV_NO_REANCHOR at ERR +50: %s"
              % ("red  ok -- %d of %d bytes wrong" % (sum(a != b for a, b in zip(got, want)) +
                                                     abs(len(want) - len(got)), len(want))
                 if red else "*** MUST-FIRE FAILED (bytes exact without re-anchoring)"))
        if not red:
            probs.append("M_RECV_NO_REANCHOR: bytes exact")
    mx = max((mb for _n, mb, _s, _w in W.PEAK), default=0)
    print("  runs %d, peak RSS %.0f MB, wall %.1f s" % (len(W.PEAK), mx, sum(s for _n, _m, s, _w in W.PEAK)))
    for p in probs:
        print("  ***", p)
    print()
    print("GATE recv: %s" % ("PASSED" if not probs else "FAILED (%d)" % len(probs)))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
