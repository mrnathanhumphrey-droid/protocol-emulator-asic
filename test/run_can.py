#!/usr/bin/env python3
"""run_can -- CAN-COMPATIBLE RECEIVE gate (Wilson 11-26): CAN mode on CAN_LANE.

test/tb_recv.v's PEER sends a CAN-shaped frame on uio3: SOF (dominant 0), P payload bits and
the CRC15 (0x4599, init 0) of SOF + payload, the whole span bit-STUFFED (after 5 equal bits the
opposite bit), then recessive. Lane CAN_LANE arms on the SOF (HALF: the first sample is the SOF
itself) and takes CAN-MODE bytes (pe_isa.act_shiftin_can): stuff bits are dropped, every data bit
feeds CRC15, the re-anchor follows recessive->dominant edges only (SJW-clamped). The engine's
pushed bytes must equal the DESTUFFED frame bit-exact, and the verdicts (VPIN 13 CRC15_OK,
VPIN 14 STUFF_ERR, read here from the engine) must be right.

  PASS ARMS   good frame, ERR 0 / +15 / -15 per mille: bytes exact, CRC15_OK 1, STUFF_ERR 0
              one payload bit flipped (stuffing kept legal): CRC15_OK 0
              six equal bits on the wire (a stuffing violation): STUFF_ERR 1
              GLITCH (the SJW clamp holds): the good frame at ERR -15 with a 4-cycle dominant spike
              55 cycles into wire bit 28 (11111 from bit 28): bytes exact, CRC15_OK 1
  MUST-FIRES  M_CAN_STUFF6 (destuff after 6, USB's count): the good frame misreads (red)
              M_CAN_STUFF_NOFLAG: the stuffing violation leaves STUFF_ERR 0 (red)
              M_CAN_CRC_STALE (CRC15 not restarted at SOF): a corrupt frame then a good one in
              one run -- the second frame's CRC15_OK reads 0 (red)
              M_CAN_NO_SJW (the resync jumps the full phase error): on the GLITCH frame the
              sample re-anchors to spike + d/2 = 115 cycles into bit 28; the peer's bit is 118.2
              at -15 per mille, so the samples run 115 / 235 / 355 against bit edges 118.2 /
              236.4 / 354.6 -- bit 30 is skipped before the next falling edge (end of bit 32)
              can re-anchor: bytes wrong, CRC15_OK 0 (red). The clamp moves the sample at most
              SJW = d/4 = 30 cycles (12-06; was a fixed 15), and 4 bits of drift (~7) leave it
              well inside the bit.
  VERDICT     (12-07) the PROGRAM reads the verdicts: after the frame CAN_LANE BRANCHes on VPIN 13
              (CRC15_OK) or VPIN 14 (STUFF_ERR) and drives the result on uio[0] -- good frame:
              CRC_OK pin 1, STUFF_ERR pin 0; flipped bit: CRC_OK pin 0; six equal bits:
              STUFF_ERR pin 1 (each equal to the engine's own flag)
  STATIC      pe_isa refuses CAN mode off CAN_LANE (run_recv checks it too).

POSITIVE TOKEN: `GATE can: PASSED`.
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
import run_recv as RR         # noqa: E402  (bench, build, sim helpers)
import run_within_mf as W     # noqa: E402

LANE, P_RX, BITP = I.CAN_LANE, 3, 120
GLITCH = (28, 55, 4, -15)     # wire bit, cycles into it, length, ERR per mille (see the docstring)
DRIFT = -22                   # ERR per mille: inside SJW = d/4 (2.5 % at d = 120), outside a fixed
                              # 15-cycle clamp (1.25 %) -- M_CAN_SJW_FIXED loses the frame here (12-06)
PAYLOAD = 48                  # SOF 1 + 48 + CRC 15 = 64 destuffed bits = 8 bytes


def crc15(bits):
    c = 0
    for b in bits:
        top = (c >> 14) & 1
        c = ((c << 1) & 0x7FFF) ^ (0x4599 if (b ^ top) else 0)
    return c


def stuff(bits):
    out, run, last = [], 0, None
    for b in bits:
        out.append(b)
        run = run + 1 if b == last else 1
        last = b
        if run == 5:
            out.append(1 - b)
            last, run = 1 - b, 1
    return out


def frame(seed=11, flip=None, sixrun=False, worst=False):
    rnd = random.Random(seed)
    data = [0] + [rnd.getrandbits(1) for _ in range(PAYLOAD)]
    if worst:   # 12-06: SOF + 0000 1111 0000 ... -> after stuffing a r->d edge every 10 wire bits,
        pay = [0] * 4      # the longest gap CAN allows: the SJW-size case (PRICING section 1)
        while len(pay) < PAYLOAD:
            pay += [1] * 4 if ((len(pay) - 4) // 4) % 2 == 0 else [0] * 4
        data = [0] + pay[:PAYLOAD]
    c = crc15(data)
    data += [(c >> (14 - k)) & 1 for k in range(15)]          # MSB first, as CAN sends it
    wire = stuff(data)
    if flip is not None:                                       # corrupt one payload bit, legally
        for k in range(flip, len(wire)):
            w2 = wire[:k] + [1 - wire[k]] + wire[k + 1:]
            if not any(len(set(w2[j:j + 6])) == 1 for j in range(len(w2) - 5)):
                wire = w2
                break
    if sixrun:                                                 # a 6th equal bit: a stuff error
        k = 20
        wire = wire[:k] + [0] * 6 + wire[k:]
    return data, wire + [1] * 11                               # then recessive (delimiter, ACK, EOF)


def expect(data):
    return [sum(data[8 * k + j] << j for j in range(8)) for k in range(len(data) // 8)]


P_V, BR_W = 0, 40             # the verdict images' pin (uio[0]) and BRANCH_BIT wait (>= BR_W_MIN)


def image(nframes=1, verdict=None):
    """`verdict` (12-07): VPIN_CRC_OK or VPIN_STUFF_ERR -- after the frame the CAN lane
    BRANCHes on that virtual pin and drives the result on uio[0] (taken: HIGH), so the program
    reads the verdict, not only the bench (the coverage sweep had no branch on VPIN 13 from
    CAN_LANE). None: the plain image, unchanged."""
    l0 = I.ACT_BASE
    nb = (1 + PAYLOAD + 15) // 8
    prog = []
    for _ in range(nframes):
        prog += [I.act_arm(P_RX, 0, 0, half=True)] + [I.act_shiftin_can(P_RX, BITP, 8)] * nb
    if verdict is not None:
        k = len(prog)
        prog += [I.act_branch_bit(verdict, 1, k + 3, BR_W), I.act(I.OP_LEVEL, P_V, 0, BITP),
                 I.act(I.OP_REARM, 0, 0, 500), I.act(I.OP_LEVEL, P_V, 1, BITP)]
    lp = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    headers, park = [], 4
    for n in range(I.N_LANES):
        if n == LANE:
            headers.append(I.hdr(P_RX, I.PIN_NONE, 1, BITP, 0, 24, 36, l0))
        else:
            headers.append(I.hdr(park, park, 0, 500, 0, 200, 240, lp))
            park += 1
    return I.join_image(headers, prog)


def run(vvp, tmp, tag, img, wire, err=0, glitch=None):
    import sim_run
    ip = os.path.join(tmp, "can_%s.hex" % tag)
    I.write_image(ip, img)
    sim_run.scratch_image("run_can", ip)
    bp = os.path.join(tmp, "can_%s.bits" % tag)
    with open(bp, "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%d\n" % b for b in wire))
    op = os.path.join(tmp, "can_%s.log" % tag)
    ncyc = RR.START + int(BITP * 1.05 * (len(wire) + 4)) + 2000
    W.run(sim_run.vvp(["-n", vvp, "+IMG=%s" % ip, "+NBYTES=%d" % I.STORE_BYTES, "+OUT=%s" % op,
                       "+BITS=%s" % bp, "+NBITS=%d" % len(wire), "+BITP=%d" % BITP,
                       "+ERR=%d" % err, "+START=%d" % RR.START, "+NCYC=%d" % ncyc]
                      + (["+GBIT=%d" % glitch[0], "+GOFF=%d" % glitch[1], "+GLEN=%d" % glitch[2]]
                         if glitch else []), images=[ip]))
    got, st = [], {}
    if os.path.isfile(op):
        for ln in open(op, encoding="ascii"):
            t = ln.split()
            if t and t[0] == "R" and int(t[2]) == LANE:
                got.append(int(t[3]))
            elif t and t[0] == "S":
                st = {k: int(v) for k, v in (kv.split("=") for kv in t[1:])}
    return got, st


#: the coverage sweep's arms (Nathan 12-02, Q2): this gate's clean-build arms on tb_recv (the good
#: frame at ERR 0 / +-15, the flipped bit, six equal bits, the glitch), written under COV_DIR -- the
#: sweep measures REACH, this gate judges. The two-frame run is left out: its image (two delay-0
#: ARMs) is EDGE-PACED and would need a T_ext row in program_a2 to be judged admissible.
COV_DIR = "probe_cov_can"
#: the images model/gate_wire_feed.py registers as WITNESS (sim) for this runner, by the names
#: coverage_arms writes (its rule: the runner names each image it witnesses)
WITNESSED = ("ccan_f1.hex", "ccan_vcrc.hex", "ccan_vserr.hex")


def coverage_arms():
    """[(label, plusargs)] for test/benchset.py's tb_recv; images "ccan_"-prefixed."""
    import sim_run
    os.makedirs(os.path.join(ROOT, COV_DIR), exist_ok=True)
    _gd, good = frame()
    _bd, bad = frame(flip=12)
    _sd, six = frame(sixrun=True)
    f = "%s/ccan_f1.hex" % COV_DIR                 # one frame; the name wire-feed's entry reads
    I.write_image(os.path.join(ROOT, f), image(1))
    sim_run.cov_image("run_can", os.path.join(ROOT, f))
    imgs = {1: f}
    for v, tag in ((I.VPIN_CRC_OK, "vcrc"), (I.VPIN_STUFF_ERR, "vserr")):
        f = "%s/ccan_%s.hex" % (COV_DIR, tag)
        I.write_image(os.path.join(ROOT, f), image(1, v))
        sim_run.cov_image("run_can", os.path.join(ROOT, f))
        imgs[tag] = f
    out = []
    for tag, wire, n, err, glitch in (("good_e0", good, 1, 0, None), ("good_e15", good, 1, 15, None),
                                      ("good_em15", good, 1, -15, None), ("flip", bad, 1, 0, None),
                                      ("six", six, 1, 0, None), ("glitch", good, 1, GLITCH[3], GLITCH),
                                      ("vcrc_good", good, "vcrc", 0, None), ("vcrc_flip", bad, "vcrc", 0, None),
                                      ("vserr_six", six, "vserr", 0, None), ("vserr_good", good, "vserr", 0, None)):
        bp = "%s/ccan_%s.bits" % (COV_DIR, tag)
        RR.cov_bits(os.path.join(ROOT, bp), wire)
        ncyc = RR.START + int(BITP * 1.05 * (len(wire) + 4)) + 2000
        out.append(("can_" + tag, ["+IMG=" + imgs[n], "+NBYTES=%d" % I.STORE_BYTES,
                                   "+OUT=%s/ccan_%s.log" % (COV_DIR, tag), "+BITS=" + bp,
                                   "+NBITS=%d" % len(wire), "+BITP=%d" % BITP, "+ERR=%d" % err,
                                   "+START=%d" % RR.START, "+NCYC=%d" % ncyc]
                    + (["+GBIT=%d" % glitch[0], "+GOFF=%d" % glitch[1], "+GLEN=%d" % glitch[2]]
                       if glitch else [])))
    return out


def main() -> int:
    RR.banner("iverilog", "vvp")
    probs = []
    good_data, good_wire = frame()
    want = expect(good_data)
    _bd, bad_wire = frame(flip=12)
    _sd, six_wire = frame(sixrun=True)
    with tempfile.TemporaryDirectory(prefix="pe_can_") as tmp:
        vvp = RR.build(tmp, "clean")
        for err in (0, 15, -15):
            got, st = run(vvp, tmp, "good_e%d" % err, image(), good_wire, err)
            ok = got == want and st.get("crc") == 1 and st.get("serr") == 0
            print("  pass  good frame ERR %+3d: %d of %d bytes exact, CRC15_OK %s, STUFF_ERR %s  %s"
                  % (err, sum(a == b for a, b in zip(got, want)), len(want), st.get("crc"),
                     st.get("serr"), "ok" if ok else "*** got %s" % ["%02x" % g for g in got]))
            if not ok:
                probs.append("good frame ERR %+d" % err)
        got, st = run(vvp, tmp, "flip", image(), bad_wire)
        ok = st.get("crc") == 0
        print("  pass  one payload bit flipped: CRC15_OK %s  %s" % (st.get("crc"), "ok" if ok else "***"))
        if not ok:
            probs.append("flipped bit: CRC15_OK %s" % st.get("crc"))
        got, st = run(vvp, tmp, "six", image(), six_wire)
        ok = st.get("serr") == 1
        print("  pass  six equal bits: STUFF_ERR %s  %s" % (st.get("serr"), "ok" if ok else "***"))
        if not ok:
            probs.append("six equal bits: STUFF_ERR %s" % st.get("serr"))
        got, st = run(vvp, tmp, "glitch", image(), good_wire, GLITCH[3], GLITCH)
        ok = got == want and st.get("crc") == 1 and st.get("serr") == 0
        print("  pass  glitch (SJW clamp holds): %d of %d bytes exact, CRC15_OK %s, STUFF_ERR %s  %s"
              % (sum(a == b for a, b in zip(got, want)), len(want), st.get("crc"), st.get("serr"),
                 "ok" if ok else "*** got %s" % ["%02x" % g for g in got]))
        if not ok:
            probs.append("glitch frame: clamp did not hold")
        w_data, w_wire = frame(worst=True)
        w_want = expect(w_data)
        gaps = [j for j in range(1, len(w_wire)) if w_wire[j - 1] == 1 and w_wire[j] == 0]
        assert max(b - a for a, b in zip(gaps, gaps[1:])) == 10, "worst frame: r->d gap is not 10"
        got, st = run(vvp, tmp, "drift", image(), w_wire, DRIFT)
        want_d = w_want
        ok = got == want_d and st.get("crc") == 1 and st.get("serr") == 0
        print("  pass  drift ERR %d (SJW = d/4 holds): %d of %d bytes exact, CRC15_OK %s  %s"
              % (DRIFT, sum(a == b for a, b in zip(got, want_d)), len(want_d), st.get("crc"),
                 "ok" if ok else "*** got %s" % ["%02x" % g for g in got]))
        if not ok:
            probs.append("drift frame at ERR %d: SJW = d/4 did not hold" % DRIFT)
        # the verdicts, read by the program (12-07)
        for tag, v, wire, want_pin, key in (("vcrc_good", I.VPIN_CRC_OK, good_wire, 1, "crc"),
                                            ("vcrc_flip", I.VPIN_CRC_OK, bad_wire, 0, "crc"),
                                            ("vserr_six", I.VPIN_STUFF_ERR, six_wire, 1, "serr"),
                                            ("vserr_good", I.VPIN_STUFF_ERR, good_wire, 0, "serr")):
            got, st = run(vvp, tmp, tag, image(1, v), wire)
            ok = st.get("voe") == 1 and st.get("vo") == want_pin and st.get(key) == want_pin
            if wire is good_wire:
                ok = ok and got == want
            print("  pass  verdict %-10s VPIN %d read by the program: uio[0] %s (oe %s), engine %s %s  %s"
                  % (tag, v, st.get("vo"), st.get("voe"), key, st.get(key), "ok" if ok else "***"))
            if not ok:
                probs.append("verdict %s: pin %s oe %s %s %s, want %d" % (tag, st.get("vo"), st.get("voe"),
                                                                    key, st.get(key), want_pin))
        # must-fires
        two = bad_wire + [1] * 8 + good_wire                   # a corrupt frame, then a good one
        for m, wire, img, red_if in (
                ("M_CAN_STUFF6", good_wire, image(), lambda g, s: g != want),
                ("M_CAN_STUFF_NOFLAG", six_wire, image(), lambda g, s: s.get("serr") != 1),
                ("M_CAN_CRC_STALE", two, image(2), lambda g, s: s.get("crc") != 1)):
            v = RR.build(tmp, m, (m,))
            g, s = run(v, tmp, m, img, wire)
            red = red_if(g, s)
            print("  must-fire %-20s %s" % (m, "red  ok" if red else "*** MUST-FIRE FAILED"))
            if not red:
                probs.append("%s: passed" % m)
        v = RR.build(tmp, "M_CAN_NO_SJW", ("M_CAN_NO_SJW",))
        g, s = run(v, tmp, "M_CAN_NO_SJW", image(), good_wire, GLITCH[3], GLITCH)
        red = g != want or s.get("crc") != 1
        print("  must-fire %-20s %s  (%d of %d bytes exact, CRC15_OK %s)"
              % ("M_CAN_NO_SJW", "red  ok" if red else "*** MUST-FIRE FAILED",
                 sum(a == b for a, b in zip(g, want)), len(want), s.get("crc")))
        if not red:
            probs.append("M_CAN_NO_SJW: passed")
        # the clamp's SIZE (12-06): the old fixed 15-cycle SJW loses the 2.2 % drift frame d/4 holds
        v = RR.build(tmp, "M_CAN_SJW_FIXED", ("M_CAN_SJW_FIXED",))
        g, s = run(v, tmp, "M_CAN_SJW_FIXED", image(), w_wire, DRIFT)
        red = g != w_want or s.get("crc") != 1
        print("  must-fire %-20s %s  (%d of %d bytes exact, CRC15_OK %s)"
              % ("M_CAN_SJW_FIXED", "red  ok" if red else "*** MUST-FIRE FAILED",
                 sum(a == b for a, b in zip(g, w_want)), len(w_want), s.get("crc")))
        if not red:
            probs.append("M_CAN_SJW_FIXED: passed")
        # the two-frame control on the CLEAN build: the second frame's CRC is good
        g, s = run(vvp, tmp, "two", image(2), two)
        ok = s.get("crc") == 1
        print("  pass  corrupt frame then good frame (clean): CRC15_OK %s  %s"
              % (s.get("crc"), "ok" if ok else "***"))
        if not ok:
            probs.append("two-frame control: CRC15_OK %s" % s.get("crc"))
    mx = max((mb for _n, mb, _s, _w in W.PEAK), default=0)
    print("  runs %d, peak RSS %.0f MB, wall %.1f s" % (len(W.PEAK), mx, sum(s for _n, _m, s, _w in W.PEAK)))
    for p in probs:
        print("  ***", p)
    print()
    print("GATE can: %s" % ("PASSED" if not probs else "FAILED (%d)" % len(probs)))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
