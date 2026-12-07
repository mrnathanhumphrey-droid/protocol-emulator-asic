"""run_nec -- Track 0, tier 3: NEC infrared remote protocol, transmitted by the chip as
built, in both of its physical forms, judged by sigrok's `ir_nec` decoder and this gate's
envelope / carrier reader.

NEC: every element is a whole number of 562.5 us units (33,750 cycles at 60 MHz, exactly):
leader 16 units of mark + 8 of space, then 32 bits LSB first (address, ~address, command,
~command), a bit = 1 unit of mark + 1 unit of space (0) or + 3 (1), then a 1-unit stop mark.

THE TWO ARMS (one push-pull pin, uo_out[1]; host-fed, so the program knows no NEC):
  baseband   a UNIT ENGINE (as run_irig / OneWire): one iteration = one 562.5 us unit =
             SHIFT the host's unit bit (1 = mark) + a LOOP of no-ops + BRANCH_BIT on an
             output-only pin (reads 0: an always-taken jump); the pin is what an IR
             receiver module outputs (active high here). Judged by sigrok `ir_nec`: address
             00h, command 45h, both complements right; and by the unit grid.
  carrier    the 38 kHz carrier itself: one SHIFT every 790 cycles (a LOOP, see
             carrier_program), the host
             feeding carrier half-periods (10101... in a mark, 000... in a space): 37.97 kHz,
             50 % duty; a mark of one unit is 43 half-periods (566.4 us, +0.7 %). Judged off
             the dump: the carrier period 1,580 cycles, and the envelope (any edge within
             one carrier period) reproduces the leader and the address byte's units. Only
             the first 40 units are simulated (1.35 M cycles).
MUST-FIRES
  badcmd       the host sends the command's complement wrong: sigrok's ir_nec flags it
  fastcarrier  the carrier program at a 700-cycle half period (42.9 kHz): the period judge
POSITIVE TOKEN: `GATE nec: PASSED`.
"""
from __future__ import annotations

import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import pe_isa as I                      # noqa: E402
import t0_common as T                   # noqa: E402
from toolchain import banner            # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

GEN = "run_nec"
OUT, JUMP = I.UO1, I.UO3
UNIT = 33750                            # 562.5 us at 60 MHz
HALF = 790                              # the carrier's half period: 37.97 kHz
ADDR, CMD = 0x00, 0x45
NCARRIER_UNITS = 40


def unit_program(u):
    """SHIFT (20) ; LOOP of no-ops ; extra no-ops ; BRANCH -> word 0, summing to `u`"""
    rem = u - 20 - I.BR_W_MIN
    p = [I.act(I.OP_SHIFT, OUT, 0, 20, count=7)]
    per = 1250                                        # 1000 + W 250
    n = min(255, (rem - 1023) // per) if rem > 2 * 1023 else 0
    if n:
        p += [I.act(I.OP_LEVEL, I.PIN_NONE, 0, 1000), I.act_loop(n, 1, 250)]
        rem -= n * per
    while rem > 0:
        x = min(rem, 1023)
        if 0 < rem - x < 20:
            x = rem - 20
        p.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
        rem -= x
    p.append(I.act_branch_bit(JUMP, 0, 0, I.BR_W_MIN))
    return p


def carrier_program():
    """one carrier half-period per SHIFT dispatch, every 790 cycles with no seam: a LOOP of
    (SHIFT 757 ; LOOP W 33) x 255, one more SHIFT 757, BRANCH W 33 back -- 256 bits a pass.
    (A self-timed 8-bit SHIFT + REARM would add the REARM's delay once a byte.)"""
    d = HALF - I.BR_W_MIN
    return [I.act(I.OP_SHIFT, OUT, 0, d, count=7), I.act_loop(255, 0, I.BR_W_MIN),
            I.act(I.OP_SHIFT, OUT, 0, d, count=7), I.act_branch_bit(JUMP, 0, 0, I.BR_W_MIN)]


def image(prog, d=40):
    lane0 = (OUT, I.PIN_NONE, 1, d, 0, 20, 30, I.ORDER_LSB)
    return T.image(prog, lane0, used=set())


def frame_units(addr=ADDR, cmd=CMD, badcmd=False):
    ncmd = (~cmd & 0xFF) ^ (0x01 if badcmd else 0)
    u = [1] * 16 + [0] * 8
    for byte in (addr, ~addr & 0xFF, cmd, ncmd):
        for i in range(8):
            u += [1] + [0] * (3 if (byte >> i) & 1 else 1)
    return u + [1]


def to_bytes(bits):
    bits = bits + [0] * (-len(bits) % 8)
    return [sum(bits[i + j] << j for j in range(8)) for i in range(0, len(bits), 8)]


def baseband_feed(badcmd=False):
    """8 idle units (the pin idles HIGH after the load: this brings it down first), one
    frame, then idle (0) units to fill the pattern; 8 units a byte"""
    u = [0] * 8 + frame_units(badcmd=badcmd)
    return to_bytes(u + [0] * (200 * 8 - len(u)))


def carrier_feed():
    """the first NCARRIER_UNITS units as carrier half-periods, 43 a unit: in a mark the
    carrier's own phase (HIGH on even half-periods of the whole stream, so a burst is phase-
    continuous across units), in a space LOW"""
    bits = []
    for k, x in enumerate(frame_units()[:NCARRIER_UNITS]):
        bits += [(1 if (43 * k + j) % 2 == 0 else 0) if x else 0 for j in range(43)]
    return to_bytes(bits)


def write_feed(tmp, name, data):
    p = os.path.join(tmp, name)
    with open(p, "w", encoding="ascii") as fh:
        fh.write("\n".join("%02x" % b for b in data) + "\n")
    return p


def sigrok_nec(dump):
    rc, lines = T.sigrok(dump, 4, "ir_nec:ir=1:polarity=active-high", "ir_nec")
    txt = [l.split(":", 1)[1].strip() for l in lines if l.startswith("ir_nec-1:")]
    return rc, txt, lines


def nec_judge(dump, badcmd=False):
    rc, txt, lines = sigrok_nec(dump)
    if rc != 0:
        return ["sigrok-cli exited %d -- the foreign judge did not run: %s"
                % (rc, " | ".join(lines[:3]))], txt
    p = []
    low = [t.lower() for t in txt]
    if not any(t.startswith("leader") for t in low):
        p.append("sigrok decoded no leader code")
    if not any(re.search(r"address: 0x00\b", t) for t in low):
        p.append("sigrok decoded no address 0x00")
    if not any(re.search(r"command: 0x45\b", t) for t in low):
        p.append("sigrok decoded no command 0x45")
    errs = [t for t in txt if "error" in t.lower() or "invalid" in t.lower()]
    if errs:
        p.append("sigrok errors: %s" % errs[:3])
    return p, txt


def carrier_judge(dump):
    with open(dump, "rb") as fh:
        v = [(x >> 1) & 1 for x in fh.read()]
    rises = [i for i in range(1, len(v)) if v[i] and not v[i - 1]]
    p = []
    per = [b - a for a, b in zip(rises, rises[1:]) if b - a < 4 * HALF]
    if not per or any(abs(x - 2 * HALF) > 6 for x in per):
        p.append("carrier periods %s, want %d +- 6" % (sorted(set(per))[:6], 2 * HALF))
    # the envelope: a unit is MARK when a rising edge falls inside it. The stream's first
    # half-period is HIGH and the pin already idles high, so the first EDGE is the fall that
    # ends half-period 0: the grid starts one half-period before it
    falls = [i for i in range(1, len(v)) if not v[i] and v[i - 1]]
    start = (falls[0] - HALF) if falls else 0
    env = []
    for k in range(NCARRIER_UNITS - 1):
        a, b = start + k * 43 * HALF, start + (k + 1) * 43 * HALF
        env.append(1 if any(a <= r < b for r in rises) else 0)
    want = frame_units()[:NCARRIER_UNITS - 1]
    if env != want:
        k = next(i for i in range(len(want)) if env[i] != want[i])
        p.append("envelope unit %d is %d, want %d" % (k, env[k], want[k]))
    return p, (sum(per) / len(per) if per else None), env


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("NEC IR -- baseband (sigrok ir_nec) and the 38 kHz carrier (Track 0, tier 3)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0nec_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)
    for name, prog in (("baseband", unit_program(UNIT)), ("carrier", carrier_program())):
        q = T.static_problems(image(prog))
        print("\n  static %s: %s (%d words)" % (name, "clean" if not q else "*** " + "; ".join(q[:3]),
                                              len(prog)))
        probs += ["static %s: %s" % (name, x) for x in q]

    nu = len(frame_units()) + 8
    ncyc = (nu + 4) * UNIT + 3000
    print("\n  baseband: one frame (%d units, %.1f ms)" % (nu, nu * UNIT / T.clock.hz() * 1e3))
    fh = write_feed(tmp, "nec_feed.hex", baseband_feed())
    img = T.write(GEN, tmp, "nec_base.hex", image(unit_program(UNIT)))
    dump = os.path.join(tmp, "nec_base.bin")
    res = T.sim(vvp, img, ncyc, ["+PEER=8", "+FN=%d" % len(baseband_feed()), "+FEEDHEX=%s" % fh],
                dump=dump)
    pr = T.common_problems(res)
    np_, txt = nec_judge(dump)
    print("    sigrok ir_nec: %s" % " | ".join(txt[:8]))
    pr += np_
    for x in pr:
        print("    *** " + x)
    probs += ["baseband: " + x for x in pr]

    print("\n  carrier: the first %d units at 37.97 kHz" % NCARRIER_UNITS)
    cf = carrier_feed()
    fh = write_feed(tmp, "feed_carrier.hex", cf)
    img = T.write(GEN, tmp, "nec_carrier.hex", image(carrier_program(), d=HALF))
    dump = os.path.join(tmp, "nec_carrier.bin")
    res = T.sim(vvp, img, NCARRIER_UNITS * 43 * HALF + 3000,
                ["+PEER=8", "+FN=%d" % len(cf), "+FEEDHEX=%s" % fh], dump=dump)
    pr = T.common_problems(res)
    cp, per, env = carrier_judge(dump)
    print("    carrier period %s cycles = %.2f kHz; envelope %s"
          % (per, T.clock.hz() / per / 1e3 if per else 0, "".join(map(str, env))))
    pr += cp
    for x in pr:
        print("    *** " + x)
    probs += ["carrier: " + x for x in pr]

    print("\n  must-fires")
    fb = baseband_feed(badcmd=True)
    fh = write_feed(tmp, "nec_feed_bad.hex", fb)
    mi = T.write(GEN, tmp, "nec_badcmd.hex", image(unit_program(UNIT)))
    md = os.path.join(tmp, "nec_badcmd.bin")
    T.sim(vvp, mi, ncyc, ["+PEER=8", "+FN=%d" % len(fb), "+FEEDHEX=%s" % fh], dump=md)
    red, _t2 = nec_judge(md)
    print("    badcmd    %s" % (("RED: " + red[0]) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire badcmd survived")
    # the carrier's period judge: the same program at a 700-cycle half period (42.9 kHz),
    # 4 units are enough for the period (the envelope is not judged on this arm)
    prog = carrier_program()
    fast = [I.act(I.OP_SHIFT, OUT, 0, 700 - I.BR_W_MIN, count=7), prog[1],
            I.act(I.OP_SHIFT, OUT, 0, 700 - I.BR_W_MIN, count=7), prog[3]]
    mi = T.write(GEN, tmp, "nec_fastcarrier.hex", image(fast, d=700))
    md = os.path.join(tmp, "nec_fastcarrier.bin")
    cf = carrier_feed()
    fc = write_feed(tmp, "nec_carrier2.hex", cf)
    T.sim(vvp, mi, 4 * 43 * 700 + 3000, ["+PEER=8", "+FN=%d" % len(cf), "+FEEDHEX=%s" % fc],
          dump=md)
    red, per, _e = carrier_judge(md)
    red = [x for x in red if x.startswith("carrier periods")]
    print("    fastcarrier %s" % (("RED: " + red[0]) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire fastcarrier survived")
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE nec: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
