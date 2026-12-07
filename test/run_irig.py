"""run_irig -- Track 0, tier 2: IRIG-B (B00x, DC level shift) time code + 1PPS, generated
by the chip as built, locked ONCE to a reference PPS edge, timed by the chip's own clock.

THE ENGINE (lane 0; IRIG-B = uo_out[1], 1PPS = uo_out[2], reference PPS in = uio[3]):
    ARM reference PPS rising, no timeout        -- the one-time lock (the ARM rebases the
                                                    lane's timestamp to the edge)
  u: SHIFT IRIG <- host bit ; SHIFT PPS <- host bit ; no-ops / a LOOP of no-ops
     BRANCH_BIT on uo_out[3] (an output-only pin: it reads 0) == 0 -> u   (always taken)
One iteration is one UNIT = 1 ms (60,000 cycles) exactly: every IRIG-B edge is on a 1 ms
grid (a bit is 10 ms, high 2 ms = 0, 5 ms = 1, 8 ms = position marker) and 1PPS is 100
units high, 900 low. The host feeds two bits a unit (IRIG, PPS): 250 bytes a second. The
BRANCH, not REARM, closes the loop, so the lock ARM at the base runs once.

LIMITS (stated, from docs/TRACK0_PLAN.md Phase A): the timebase is the chip's clock --
periods are exact in cycles, accuracy is the clock source's; the lock is one-time (a lane
has one LOOP counter, so it cannot count 1,000 units to re-arm every second); the 1PPS edge
follows the IRIG edge by exactly 20 cycles (333 ns: the first SHIFT's delay), a constant.

THE ARMS (a full second of 60 M cycles is past a sane simulation, so the frame is checked
at a SHORT UNIT and the 1 ms unit at real rate, from the same builder):
  realtime   U = 60,000: the reference edge, then 5 units of alternating bits: the IRIG
             rising edges are exactly 2U = 120,000 cycles apart (+- the engine's jitter)
             and the first one is a fixed latency after the reference edge.
  frame      U = 300: one whole IRIG-B frame (+ the next frame's reference marker),
             encoding day 340, 12:34:56, year 26, SBS 45,296: decoded by this gate's
             IRIG-B reader (IRIG Standard 200, B00x), and the pulse widths by sigrok's
             `pwm` decoder (20 / 50 / 80 % duty of a 10-unit period) -- the foreign judge;
             1PPS: one rising edge per 1,000 units, 100 units high.
MUST-FIRES
  shortunit  the realtime arm with every unit 10 cycles short (a builder error of 167 ns
             a ms): the 120,000-cycle spacing (+- JITTER) is red
  badframe   the frame arm with the minutes' BCD wrong in the feed: the decoder is red
POSITIVE TOKEN: `GATE irig: PASSED`.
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

GEN = "run_irig"
IRIG, PPS, JUMP, REF = I.UO1, I.UO2, I.UO3, 3
U_REAL, U_SHORT = 60000, 300
D_FIRST = 20                                 # the IRIG SHIFT's delay: the PPS offset
TIME = {"sec": 56, "min": 34, "hour": 12, "day": 340, "year": 26}
XPPS = 2000
LAT_MAX = 24                                 # reference edge -> first IRIG edge, cycles
JITTER = 6                                   # per-edge tolerance on the realtime spacing


BASE = 3                                     # LEVEL IRIG 0, LEVEL PPS 0, the lock ARM


def unit_words(u):
    """the unit's words after the lock ARM: [SHIFT IRIG, SHIFT PPS, ..., BRANCH -> word 1],
    their delays summing to exactly `u` (the BRANCH's W is its delay)"""
    rem = u - D_FIRST
    c = I.BR_W_MIN                                   # the BRANCH's W
    rem -= c
    words = [I.act(I.OP_SHIFT, IRIG, 0, D_FIRST, count=7)]
    body = []
    n, per = 0, 0
    if rem > 2 * 1023:                               # a LOOP of no-ops for the bulk
        per = 1250                                   # 1000 + W 250
        n = min(255, (rem - 1023) // per)
        rem -= n * per
    a = min(rem, 1023) if rem - min(rem, 1023) == 0 or rem - min(rem, 1023) >= 20 else rem - 20
    words.append(I.act(I.OP_SHIFT, PPS, 0, a, count=7))
    rem -= a
    if n:
        head = BASE + len(words)                     # the unit starts at word BASE
        body = [I.act(I.OP_LEVEL, I.PIN_NONE, 0, 1000), I.act_loop(n, head, 250)]
    extra = []
    while rem > 0:
        x = min(rem, 1023)
        if rem - x and rem - x < 20:
            x = rem - 20
        extra.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
        rem -= x
    return words + body + extra + [I.act_branch_bit(JUMP, 0, BASE, c)]


def unit_cycles(u):
    """the sum of the unit's delays, read back from the words (the builder's arithmetic)"""
    tot = 0
    for wd in unit_words(u):
        x = I._unpack(I.ACT_FIELDS, wd, I.ACT_BYTES)
        if x["op"] == I.OP_LOOP:
            n = I.loop_count(x)
            tot += (n - 1) * (prev_d + I.branch_wait(x)) + I.branch_wait(x)
        else:
            tot += I.dispatch_delay(x, {"t": 0})
            prev_d = I.dispatch_delay(x, {"t": 0})
    return tot


def program(u, short=False):
    w = unit_words(u)
    if short:                                       # the must-fire: 10 cycles short
        x = I._unpack(I.ACT_FIELDS, w[1], I.ACT_BYTES)
        w[1] = I.act(I.OP_SHIFT, PPS, 0, x["delay"] - 10, count=7)
    # both outputs low first (uo_out idles HIGH after the load), then the lock
    return [I.act(I.OP_LEVEL, IRIG, 0, 40), I.act(I.OP_LEVEL, PPS, 0, 40),
            I.act_arm(REF, 1, 0)] + w


def image(u, short=False):
    lane0 = (IRIG, I.PIN_NONE, 1, 40, 0, 80, 120, I.ORDER_LSB)
    return T.image(program(u, short), lane0, used={REF})


# ---- IRIG-B B00x: the frame (IRIG Standard 200), symbols '0' / '1' / 'P' ---------------
def _bcd(v, weights):
    out = []
    digits = {1: v % 10, 10: (v // 10) % 10, 100: (v // 100) % 10}
    for w in weights:
        if w == 0:
            out.append(0)
            continue
        dec = 1 if w < 10 else 10 if w < 100 else 100
        out.append(1 if digits[dec] & (w // dec) else 0)
    return out


def frame(t):
    s = ["0"] * 100
    for p in (0, 9, 19, 29, 39, 49, 59, 69, 79, 89, 99):
        s[p] = "P"
    put = lambda at, bits: [s.__setitem__(at + i, str(b)) for i, b in enumerate(bits)]
    put(1, _bcd(t["sec"], [1, 2, 4, 8, 0, 10, 20, 40]))
    put(10, _bcd(t["min"], [1, 2, 4, 8, 0, 10, 20, 40]))
    put(20, _bcd(t["hour"], [1, 2, 4, 8, 0, 10, 20]))
    put(30, _bcd(t["day"], [1, 2, 4, 8, 0, 10, 20, 40, 80]))
    put(40, _bcd(t["day"], [100, 200]))
    put(50, _bcd(t["year"], [1, 2, 4, 8, 0, 10, 20, 40, 80]))
    sbs = t["hour"] * 3600 + t["min"] * 60 + t["sec"]
    put(80, [(sbs >> i) & 1 for i in range(9)])
    put(90, [(sbs >> (9 + i)) & 1 for i in range(8)])
    return s


def units(sym):
    """10 units per symbol: high 2 / 5 / 8"""
    hi = {"0": 2, "1": 5, "P": 8}[sym]
    return [1] * hi + [0] * (10 - hi)


def feed_bytes(t, bad=False):
    fr = frame(t)
    if bad:
        fr[10] = "1" if fr[10] == "0" else "0"          # the minutes' units bit
    irig = sum((units(x) for x in fr), [])
    pps = [1] * 100 + [0] * 900
    # the stream starts two symbols early (98 = 0, 99 = P0), so the first second is
    # preceded by its P0 like any later one: the reader syncs on P0 + Pr; 20 units = 5 bytes
    irig, pps = irig[-20:] + irig[:-20], pps[-20:] + pps[:-20]
    bits = []
    for a, b in zip(irig, pps):
        bits += [a, b]
    return [sum(bits[i + j] << j for j in range(8)) for i in range(0, len(bits), 8)]


def decode(sym):
    """IRIG-B B00x frame reader: find Pr (two consecutive markers), then the fields"""
    for k in range(1, len(sym)):
        if sym[k] == "P" and sym[k - 1] == "P":
            fr = sym[k:k + 100]
            break
    else:
        return None, "no reference marker (two consecutive P)"
    if len(fr) < 100:
        return None, "the frame is cut short (%d symbols)" % len(fr)
    bad = [p for p in (0, 9, 19, 29, 39, 49, 59, 69, 79, 89, 99) if fr[p] != "P"]
    if bad:
        return None, "position markers missing at %s" % bad
    if any(fr[i] == "P" for i in range(100) if i % 10 != 9 and i != 0):
        return None, "a marker where a data bit belongs"
    b = lambda i: 1 if fr[i] == "1" else 0
    bcd = lambda at, ws: sum(w * b(at + i) for i, w in enumerate(ws))
    out = {"sec": bcd(1, [1, 2, 4, 8, 0, 10, 20, 40]), "min": bcd(10, [1, 2, 4, 8, 0, 10, 20, 40]),
           "hour": bcd(20, [1, 2, 4, 8, 0, 10, 20]),
           "day": bcd(30, [1, 2, 4, 8, 0, 10, 20, 40, 80]) + bcd(40, [100, 200]),
           "year": bcd(50, [1, 2, 4, 8, 0, 10, 20, 40, 80]),
           "sbs": sum(b(80 + i) << i for i in range(9)) + sum(b(90 + i) << (9 + i) for i in range(8))}
    return out, None


def pulses(dump, bit):
    """[(rise, high width)] of one channel"""
    with open(dump, "rb") as fh:
        v = [(x >> bit) & 1 for x in fh.read()]
    out, r = [], None
    for i in range(1, len(v)):
        if v[i] and not v[i - 1]:
            r = i
        elif not v[i] and v[i - 1] and r is not None:
            out.append((r, i - r))
            r = None
    return out


def frame_judge(dump, u):
    p = []
    ps = pulses(dump, 0)
    sym = []
    for _r, w in ps:
        k = round(w / u)
        sym.append({2: "0", 5: "1", 8: "P"}.get(k, "?"))
        if abs(w - k * u) > JITTER:
            p.append("an IRIG pulse %d cycles, not a whole number of units (%d)" % (w, u))
            break
    gaps = [b[0] - a[0] for a, b in zip(ps, ps[1:])]
    if any(abs(g - 10 * u) > JITTER for g in gaps):
        p.append("IRIG bit period %s, want %d" % (sorted(set(gaps))[:4], 10 * u))
    got, err = decode(sym)
    sbs = TIME["hour"] * 3600 + TIME["min"] * 60 + TIME["sec"]
    if err:
        p.append("IRIG-B: " + err)
    elif got != dict(TIME, sbs=sbs):
        p.append("IRIG-B decodes %s, want %s" % (got, dict(TIME, sbs=sbs)))
    pp = pulses(dump, 1)
    if not pp or any(abs(w - 100 * u) > JITTER for _r, w in pp[:1]):
        p.append("1PPS pulses %s, want 100 units high" % pp[:2])
    return p, got, sym


def pwm_judge(dump):
    """sigrok's `pwm` over the IRIG channel: each 10-unit period's duty 20 / 50 / 80 %"""
    rc, lines = T.sigrok(dump, 3, "pwm:data=0:polarity=active-high", "pwm")
    if rc != 0:
        return ["sigrok-cli exited %d -- the foreign judge did not run: %s"
                % (rc, " | ".join(lines[:3]))], {}
    duty = {}
    for l in lines:
        m = re.match(r"pwm-1:\s*([0-9.]+)%$", l)
        if m:
            k = round(float(m.group(1)))
            duty[k] = duty.get(k, 0) + 1
    p = []
    if not duty or any(k not in (20, 50, 80) for k in duty):
        p.append("sigrok pwm duties %s, want only 20 / 50 / 80 %%" % duty)
    if duty.get(80, 0) < 10:
        p.append("sigrok saw %d marker-duty periods, want >= 10" % duty.get(80, 0))
    return p, duty


def write_feed(tmp, name, data):
    p = os.path.join(tmp, name)
    with open(p, "w", encoding="ascii") as fh:
        fh.write("\n".join("%02x" % b for b in data) + "\n")
    return p


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("IRIG-B (B00x) + 1PPS, locked once to a reference PPS (Track 0, tier 2)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0irig_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)

    print("\n  static")
    for u in (U_REAL, U_SHORT):
        q = T.static_problems(image(u))
        uc = unit_cycles(u)
        print("    U = %6d: %d words, the unit's delays sum to %d %s"
              % (u, len(program(u)), uc, "clean" if not q and uc == u else "***"))
        probs += ["static U=%d: %s" % (u, x) for x in q]
        if uc != u:
            probs.append("U = %d: the unit sums to %d" % (u, uc))

    print("\n  realtime arm: U = %d (1 ms), alternating bits" % U_REAL)
    img = T.write(GEN, tmp, "irig_real.hex", image(U_REAL))
    dump = os.path.join(tmp, "irig_real.bin")
    nc = XPPS + 5 * U_REAL + 4000
    res = T.sim(vvp, img, nc, ["+PEER=7", "+XPPS=%d" % XPPS], feed=(0x33,), dump=dump)
    pr = T.common_problems(res)
    xp = re.search(r"^XPPS (\d+)$", res["out"], re.M)
    rises = [r for r, _w in pulses(dump, 0)]
    prises = [r for r, _w in pulses(dump, 1)]
    gaps = [b - a for a, b in zip(rises, rises[1:])]
    lat = (rises[0] + 1 - int(xp.group(1))) if (rises and xp) else None
    print("    reference edge at %s; IRIG rises %s; spacing %s; 1PPS - IRIG %s"
          % (xp.group(1) if xp else "-", rises[:3], gaps, [b - a for a, b in zip(rises, prises)][:2]))
    if len(gaps) < 2 or any(abs(g - 2 * U_REAL) > JITTER for g in gaps):
        pr.append("IRIG rise spacing %s, want %d +- %d" % (gaps, 2 * U_REAL, JITTER))
    if lat is None or not 0 < lat <= LAT_MAX:
        pr.append("lock latency %s cycles (reference edge -> first IRIG edge), want 1..%d"
                  % (lat, LAT_MAX))
    offs = [b - a for a, b in zip(rises, prises)]
    if not offs or any(abs(o - D_FIRST) > JITTER for o in offs):
        pr.append("1PPS follows IRIG by %s cycles, want %d +- %d" % (offs, D_FIRST, JITTER))
    for x in pr:
        print("    *** " + x)
    if not pr:
        print("    1 ms units exact: 2U = %d cycles, lock latency %d cycles" % (2 * U_REAL, lat))
    probs += ["realtime: " + x for x in pr]

    print("\n  frame arm: U = %d, one IRIG-B frame for day %d %02d:%02d:%02d year %d"
          % (U_SHORT, TIME["day"], TIME["hour"], TIME["min"], TIME["sec"], TIME["year"]))
    fb = feed_bytes(TIME)
    fh = write_feed(tmp, "irig_feed.hex", fb)
    img = T.write(GEN, tmp, "irig_frame.hex", image(U_SHORT))
    dump = os.path.join(tmp, "irig_frame.bin")
    nc = XPPS + 1110 * U_SHORT
    res = T.sim(vvp, img, nc, ["+PEER=7", "+XPPS=%d" % XPPS, "+FN=%d" % len(fb),
                               "+FEEDHEX=%s" % fh], dump=dump)
    pr = T.common_problems(res)
    fp, got, sym = frame_judge(dump, U_SHORT)
    sp, duty = pwm_judge(dump)
    print("    decoded: %s" % got)
    print("    sigrok pwm duty counts: %s" % duty)
    pr += fp + sp
    for x in pr:
        print("    *** " + x)
    probs += ["frame: " + x for x in pr]

    print("\n  must-fires")
    mi = T.write(GEN, tmp, "irig_short.hex", image(U_REAL, short=True))
    md = os.path.join(tmp, "irig_short.bin")
    T.sim(vvp, mi, XPPS + 5 * U_REAL + 4000, ["+PEER=7", "+XPPS=%d" % XPPS], feed=(0x33,), dump=md)
    g = [b[0] - a[0] for a, b in zip(pulses(md, 0), pulses(md, 0)[1:])]
    red = bool(g) and any(abs(x - 2 * U_REAL) > JITTER for x in g)
    print("    shortunit  %s" % (("RED: spacing %s" % g) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire shortunit survived")
    fb2 = feed_bytes(TIME, bad=True)
    fh2 = write_feed(tmp, "irig_feed_bad.hex", fb2)
    mi = T.write(GEN, tmp, "irig_badframe.hex", image(U_SHORT))
    md = os.path.join(tmp, "irig_badframe.bin")
    T.sim(vvp, mi, XPPS + 1110 * U_SHORT, ["+PEER=7", "+XPPS=%d" % XPPS, "+FN=%d" % len(fb2),
                                           "+FEEDHEX=%s" % fh2], dump=md)
    red, got2, _s = frame_judge(md, U_SHORT)
    print("    badframe   %s" % (("RED: " + red[0]) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire badframe survived")
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE irig: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
