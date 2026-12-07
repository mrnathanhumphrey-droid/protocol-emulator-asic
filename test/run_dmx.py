"""run_dmx -- Track 0, tier 3: DMX512 (ANSI E1.11) transmit on the chip as built: BREAK,
MARK-AFTER-BREAK, the start code and 512 slots at 250 kbaud, 8N2, host-fed -- judged by this
gate's own wire reader, by sigrok's `dmx512` decoder, and by E1.11's transmit timing.

THE PROGRAM (lane 0, TX = uo_out[1], push-pull into an RS-485 driver; LSB first):
    BREAK  LEVEL TX 0 + five no-ops: 6,000 cycles = 100 us   (E1.11 transmit >= 92 us)
    MAB    LEVEL TX 1, 720 cycles = 12 us                       (transmit >= 12 us)
    slots  LOOP 255 x, LOOP 255 x, LOOP 3 x the body:
             LEVEL TX 0 (start, 240) ; SHIFT self-timed 8 bits at 240 ; LEVEL TX 1 (447) ;
             LOOP (W 33)  -> 2 stop bits + a 24-cycle mark between slots; a slot =
             2,664 cycles = 44.4 us
    REARM (the next BREAK)
250 kbaud = 240 cycles a bit exactly. The host feeds the start code 00h and 512 levels
(a 171-byte pattern, three times a frame); one byte per 44 us.

THE E1.11 BIT-TIME LIMIT (docs/TRACK0_PLAN.md Phase A): a transmitted bit is 3.92-4.08 us,
240 +- 4.8 cycles. A bit is a dispatch gap, so its error is the lane's lateness spread,
r_i - C, which must stay <= 4 (Phase A: r_i <= 7). MEASURED here, the lever is the lane's
EDF DEADLINE, not whether the neighbours are busy:
  parked   (pass) D_sched 20, the other four lanes parked: every edge on its grid;
  busy     (pass) D_sched 20, the other four toggling pins at D* = 20: every edge on grid;
  loose    (must-fire) D_sched 255, parked: the parked lanes' keep-alive REARMs (D_sched
           200) win the ties and every slot's start bit lands 12 cycles late (r_i - C = 12,
           r_i >= 15) -- outside 4.8, the E1.11 judge red. The limit, shown.
THE JUDGES (parked arm, one whole frame + the next BREAK)
  WIRE     this gate's reader: BREAK, MAB, 513 slots of start / 8 data / 2 stop, the
           levels == the host's bytes in order, every edge on its grid.
  SIGROK   `dmx512`: its BREAK, MAB, start code 0 and the 512 channel values.
MUST-FIRES
  shortmab   MAB 240 cycles (4 us): the E1.11 timing judge is red
  shortbreak BREAK 3,000 cycles (50 us): red
POSITIVE TOKEN: `GATE dmx: PASSED`.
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

GEN = "run_dmx"
TX = I.UO1
BIT = 240
#: the mark time between slots (E1.11 allows 0 .. 1 s). ⛔ MEASURED 12-06: with none, sigrok's
#: dmx512 decoder (0.5.3) consumes the start bit's falling edge as the end of the second stop
#: bit and reads every later slot from the next edge ("Invalid start bit", 42 read as 202);
#: 24 cycles (0.4 us) of mark lets it see the edge
MTBS = 24
SLOT = 11 * BIT + MTBS
BREAK, MAB = 6000, 720
NPAT = 171                                       # 513 = 3 x 171
PATTERN = [0x00] + [(k * 37 + 5) & 0xFF for k in range(1, NPAT)]
TOL = 4.8                                        # E1.11: 3.92 .. 4.08 us at 60 MHz
E111_NS = {"break": 92000, "mab": 12000}
FRAME = BREAK + MAB + 513 * SLOT
#: the lane's EDF deadline (D_sched, D_tol): TIGHT. ⛔ MEASURED 12-06: at the loose 255 / 255
#: the four parked lanes' keep-alive REARMs (D_sched 200) win ties and delay each slot's start
#: bit by 12 cycles -- outside E1.11's 4.8 (the `loose` arm); at 20 / 30 every edge is on grid,
#: parked or beside four D* neighbours
DS, DT = 20, 30


def program(brk=BREAK, mab=MAB):
    p = [I.act(I.OP_LEVEL, TX, 0, 1000)]
    rest = brk - 1000
    while rest > 0:
        x = min(rest, 1000)
        p.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
        rest -= x
    p.append(I.act(I.OP_LEVEL, TX, 1, mab))
    for n in (255, 255, 3):
        head = len(p)
        p += [I.act(I.OP_LEVEL, TX, 0, BIT), I.act_shift_timed(TX, BIT, 8),
              I.act(I.OP_LEVEL, TX, 1, 2 * BIT + MTBS - I.BR_W_MIN),
              I.act_loop(n, head, I.BR_W_MIN)]
    p.append(I.act(I.OP_REARM, 0, 1, I.BR_W_MIN))
    return p


def image(brk=BREAK, mab=MAB, busy=False, ds=DS, dt=DT):
    lane0 = (TX, I.PIN_NONE, 1, BIT, 0, ds, dt, I.ORDER_LSB)
    if not busy:
        return T.image(program(brk, mab), lane0, used=set())
    # the busy neighbours: four push-pull lanes on uio 2..5, LEVEL 1 / LEVEL 0 at D* = 20
    prog = program(brk, mab)
    l0 = I.ACT_BASE
    hdrs = [I.hdr(TX, I.PIN_NONE, 1, BIT, 0, ds, dt, l0, order=I.ORDER_LSB)]
    for k, pin in enumerate((2, 3, 4, 5)):
        base = l0 + len(prog) * I.ACT_BYTES
        prog += [I.act(I.OP_LEVEL, pin, 1, 20), I.act(I.OP_LEVEL, pin, 0, 20),
                 I.act(I.OP_REARM, 0, 1, 20)]
        hdrs.append(I.hdr(pin, I.PIN_NONE, 1, 20, 0, 40, 60, base))
    return I.join_image(hdrs, prog)


def edges(dump):
    with open(dump, "rb") as fh:
        v = [(x >> 1) & 1 for x in fh.read()]
    return v, [i for i in range(1, len(v)) if v[i] != v[i - 1]]


def read_wire(dump, nslots=513):
    """(breaks [(start, len)], mabs, slots [(start, byte, worst edge error)], problems)"""
    v, e = edges(dump)
    p, out = [], []
    lows = [(a, b - a) for a, b in zip(e, e[1:]) if v[a] == 0]
    brk = [(a, n) for a, n in lows if n > 2 * SLOT]
    if not brk:
        return [], [], [], ["no BREAK on the wire"]
    b0, bl = brk[0]
    mab_end = next(x for x in e if x > b0 + bl)            # the first start bit's fall
    mab = mab_end - (b0 + bl)
    t = mab_end
    worst = 0.0
    for s in range(nslots):
        if t + SLOT > len(v):
            p.append("the dump ends inside slot %d" % s)
            break
        if v[t] != 0 or (t > 0 and v[t - 1] != 1):
            p.append("slot %d: no start-bit fall at %d" % (s, t))
            break
        mid = [v[t + k * BIT + BIT // 2] for k in range(11)]
        if mid[0] != 0 or mid[9] != 1 or mid[10] != 1:
            p.append("slot %d: start %d stops %d %d" % (s, mid[0], mid[9], mid[10]))
        byte = sum(mid[1 + k] << k for k in range(8))
        se = [x for x in e if t <= x < t + 10 * BIT + BIT // 2]   # start .. mid stop 1
        for x in se:
            d = (x - t) / BIT
            worst = max(worst, abs((x - t) - round(d) * BIT))
        out.append((t, byte, worst))
        # the next slot's start bit: the first fall after the two stop bits
        nxt = [x for x in e if x >= t + SLOT - BIT // 2 and v[x] == 0]
        if not nxt:
            break
        t = nxt[0]
    return brk, mab, out, p


def wire_judge(dump):
    brk, mab, slots, p = read_wire(dump)
    if not brk:
        return p, None
    ns = 1e9 / T.clock.hz()
    if brk[0][1] * ns < E111_NS["break"]:
        p.append("BREAK %.0f ns < %d ns" % (brk[0][1] * ns, E111_NS["break"]))
    if mab * ns < E111_NS["mab"]:
        p.append("MAB %.0f ns < %d ns" % (mab * ns, E111_NS["mab"]))
    got = [b for _t, b, _w in slots]
    want = [PATTERN[k % NPAT] for k in range(513)]
    if len(got) != 513:
        p.append("%d slots read, want 513" % len(got))
    elif got != want:
        k = next(i for i in range(513) if got[i] != want[i])
        p.append("slot %d is %02X, the host sent %02X" % (k, got[k], want[k]))
    worst = max((w for _t, _b, w in slots), default=None)
    if worst is None or worst > TOL:
        p.append("worst edge %.1f cycles off its 240-cycle grid > %.1f (E1.11 3.92-4.08 us)"
                 % (worst or -1, TOL))
    return p, {"break": brk[0][1], "mab": mab, "slots": len(got), "worst": worst}


def sigrok_judge(dump):
    rc, lines = T.sigrok(dump, 4, "dmx512:dmx=1", "dmx512")
    if rc != 0:
        return ["sigrok-cli exited %d -- the foreign judge did not run: %s"
                % (rc, " | ".join(lines[:3]))], lines
    txt = [l.split(":", 1)[1].strip() for l in lines if l.startswith("dmx512-1:")]
    data = []
    for t in txt:
        m = re.match(r"^(\d+) / 0x[0-9a-fA-F]+$", t)
        if m:
            data.append(int(m.group(1)))
    p = []
    if not any("break" in t.lower() for t in txt):
        p.append("sigrok decoded no BREAK")
    want = [PATTERN[k % NPAT] for k in range(513)]
    if data[:513] != want:
        p.append("sigrok's data %s..., want %s..." % (data[:6], want[:6]))
    errs = [t for t in txt if "error" in t.lower() or "invalid" in t.lower()]
    if errs:
        p.append("sigrok errors: %s" % errs[:3])
    return p, txt


def write_feed(tmp, data):
    p = os.path.join(tmp, "dmx_feed.hex")
    with open(p, "w", encoding="ascii") as fh:
        fh.write("\n".join("%02x" % b for b in data) + "\n")
    return p


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("DMX512 -- BREAK, MAB, 513 slots at 250 kbaud (Track 0, tier 3)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0dmx_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)
    fh = write_feed(tmp, PATTERN)
    feed = ["+FN=%d" % NPAT, "+FEEDHEX=%s" % fh, "+PEER=8"]

    for name, img in (("parked", image()), ("busy", image(busy=True))):
        q = T.static_problems(img)
        print("\n  static %s: %s" % (name, "clean" if not q else "*** " + "; ".join(q[:3])))
        probs += ["static %s: %s" % (name, x) for x in q]
    print("  lane 0: %d words; frame %d cycles = %.2f ms" % (len(program()), FRAME,
                                                          FRAME / T.clock.hz() * 1e3))

    print("\n  parked arm: one whole frame + the next BREAK")
    img = T.write(GEN, tmp, "dmx_parked.hex", image())
    dump = os.path.join(tmp, "dmx_parked.bin")
    res = T.sim(vvp, img, FRAME + 12000, feed, dump=dump)
    pr = T.common_problems(res)
    wp, st = wire_judge(dump)
    sp, txt = sigrok_judge(dump)
    print("    wire: %s" % st)
    print("    sigrok dmx512: %s" % " | ".join(t for t in txt[:6]))
    pr += wp + sp
    for x in pr:
        print("    *** " + x)
    if not pr:
        print("    513 slots == the host's bytes; BREAK %.1f us, MAB %.1f us; worst edge %.1f "
              "cycles (E1.11 allows 4.8)" % (st["break"] / 60, st["mab"] / 60, st["worst"]))
    probs += ["parked: " + x for x in pr]

    def worst_of(name, img_):
        mi = T.write(GEN, tmp, "dmx_%s.hex" % name, img_)
        md = os.path.join(tmp, "dmx_%s.bin" % name)
        T.sim(vvp, mi, BREAK + MAB + 40 * SLOT, feed, dump=md)
        _b, _m, slots, bp = read_wire(md, nslots=30)
        return max((w for _t, _b2, w in slots), default=None), len(slots), bp

    print("\n  busy arm: D_sched %d beside four lanes toggling at D* -- 30 slots" % DS)
    worst, n, bp = worst_of("busy", image(busy=True))
    print("    worst edge %s cycles over %d slots (E1.11: <= %.1f)" % (worst, n, TOL))
    if worst is None or worst > TOL or n < 30:
        probs.append("busy: worst edge %s over %d slots %s" % (worst, n, bp[:1]))

    print("\n  must-fires (the E1.11 timing judge)")
    worst, n, bp = worst_of("loose", image(ds=255, dt=255))
    red = worst is not None and worst > TOL
    print("    loose      %s" % (("RED: D_sched 255 -> the start bits %s cycles late (> %.1f): "
                                  "the deadline limit, shown" % (worst, TOL)) if red
                                 else "*** SURVIVED (worst %s)" % worst))
    if not red:
        probs.append("must-fire loose survived")
    for name, kw in (("shortmab", {"mab": 240}), ("shortbreak", {"brk": 3000})):
        mi = T.write(GEN, tmp, "dmx_%s.hex" % name, image(**kw))
        md = os.path.join(tmp, "dmx_%s.bin" % name)
        T.sim(vvp, mi, BREAK + MAB + 6 * SLOT + 2000, feed, dump=md)
        brk, mab, _s, _p = read_wire(md, nslots=3)
        ns = 1e9 / T.clock.hz()
        red = (not brk) or brk[0][1] * ns < E111_NS["break"] or mab * ns < E111_NS["mab"]
        print("    %-10s %s" % (name, ("RED: BREAK %.0f ns, MAB %.0f ns" % (brk[0][1] * ns, mab * ns))
                                if red and brk else "RED" if red else "*** SURVIVED"))
        if not red:
            probs.append("must-fire %s survived" % name)
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE dmx: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
