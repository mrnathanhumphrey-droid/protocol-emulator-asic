"""run_i2cread -- Track 0, tier 2: I2C at 100 kHz (Standard-mode), a READ, on the chip as
built: write the pointer, repeated START, read two bytes (ACK, NACK), STOP -- against an
independent 24C02-style target (test/tb_t0.v PEER=6, written from UM10204), certified by
sigrok's `i2c` decoder and by UM10204's Standard-mode timing table measured off the wire.

THE PROGRAM (lane 0: SDA = uio[2], SCL = uio[1], open-drain, MSB first, d = 302 cycles --
make_smoke_image.D_SM_SHIPPABLE, t_LOW(min) + jitter at 60 MHz):
    START ; SHIFT A0 ; SHIFTIN ack ; SHIFT 10h (the pointer) ; SHIFTIN ack
    Sr: LEVEL SDA 1, LEVEL SCL 1, ARM (SDA and SCL both high), no-op d, START ;
        SHIFT A1 ; SHIFTIN ack
    SHIFTIN 8 ; SHIFT 1 (ACK) ; SHIFTIN 8 ; SHIFT 1 (NACK)
    P: LEVEL SCL 0, LEVEL SDA 0, LEVEL SCL 1, STOP ; REARM
(the framing of run_ckack's measured random read). Host feed A0 10 A1 00 FF.

THE JUDGES
  PEER      the target ACKs only 50h, sets its pointer from the write, sends mem[10h..]
            = 5B E2, stops at the master's NACK; its I2CEV lines record what it saw.
  HOST      the chip's two received data bytes per transaction == 5B E2.
  SIGROK    `i2c`: S | 50 W | ACK | 10 | ACK | Sr | 50 R | ACK | 5B | ACK | E2 | NACK | P.
  TIMING    UM10204 Table 10, Standard-mode, off the resolved bus (dump, per cycle):
            f_SCL <= 100 kHz, t_LOW >= 4.7 us, t_HIGH >= 4.0 us, t_HD;STA >= 4.0 us,
            t_SU;STA >= 4.7 us, t_SU;STO >= 4.0 us, t_BUF >= 4.7 us, t_SU;DAT >= 250 ns.
ARMS     plain, and stretch (the target holds SCL low 3,000 cycles = 50 us after each of
         its ACKs: the chip's clocked shifts park on the observed rise).
MUST-FIRES
  wrongaddr  the host addresses A2h: the target NACKs; no data (chip reads FF)
  fast       the same program at d = 150 (Fm-like): the TIMING judge is red (t_LOW, t_HIGH)
  noguard    the Sr without its bus-high ARM, on the stretch arm: the target misses the
             repeated START (see `program`)
POSITIVE TOKEN: `GATE i2cread: PASSED`.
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
import make_smoke_image as M            # noqa: E402  (D_SM_SHIPPABLE)
sys.path.insert(0, os.path.join(ROOT, "model"))
import pe_proto as P                    # noqa: E402  (sr_guard: the guarded repeated START)
from toolchain import banner            # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

GEN = "run_i2cread"
SDA, SCL = 2, 1
D = M.D_SM_SHIPPABLE
WANT = (0x5B, 0xE2)
FEED = (0xA0, 0x10, 0xA1, 0x00, 0xFF)
STRETCH = 3000
NCYC = 100000

#: UM10204 Table 10, Standard-mode minima (ns), and f_SCL max
SM_NS = {"t_LOW": 4700, "t_HIGH": 4000, "t_HD;STA": 4000, "t_SU;STA": 4700,
         "t_SU;STO": 4000, "t_BUF": 4700, "t_SU;DAT": 250}


def program(d=D, guard=True):
    """`guard`: the repeated START waits for the bus -- a two-pin LEVEL ARM (SDA and SCL
    both high, a level: it fires at once when they already are) and a no-op of d before
    START. ⛔ MEASURED 12-06: without it, a target that stretches SCL after its ACK (the
    ACK just before the Sr) is not waited for: LEVEL SCL 1 is not a clocked action and
    does not park on the observed rise, so START lands with SCL still held low and the
    target reads the Sr as data (the `noguard` must-fire). run_ckack's and
    model/pe_proto.I2C's Sr idiom (SDA 1, SCL 1, START) has that shape."""
    a = lambda op, pin, lvl: I.act(op, pin, lvl, d)
    sr = [a(I.OP_LEVEL, SDA, 1), a(I.OP_LEVEL, SCL, 1)]
    if guard:
        sr += P.words(P.sr_guard(SDA, SCL, d))        # the ONE definition (model/pe_proto.py)
    return [a(I.OP_START, SDA, 0),
            I.act_shift_clocked(SDA, d, 8), I.act_shiftin_clocked(SDA, d, 1),
            I.act_shift_clocked(SDA, d, 8), I.act_shiftin_clocked(SDA, d, 1)] + sr + [
            a(I.OP_START, SDA, 0),
            I.act_shift_clocked(SDA, d, 8), I.act_shiftin_clocked(SDA, d, 1),
            I.act_shiftin_clocked(SDA, d, 8), I.act_shift_clocked(SDA, d, 1),
            I.act_shiftin_clocked(SDA, d, 8), I.act_shift_clocked(SDA, d, 1),
            a(I.OP_LEVEL, SCL, 0), a(I.OP_LEVEL, SDA, 0), a(I.OP_LEVEL, SCL, 1),
            a(I.OP_STOP, SDA, 1), a(I.OP_REARM, 0, 1)]


def image(d=D, guard=True):
    ds, dt = I.d_fields(d)
    lane0 = (SDA, SCL, 0, d, 0, ds, dt, I.ORDER_MSB)
    return T.image(program(d, guard), lane0, used={SDA, SCL})


def data_reads(res):
    """the chip's pushes come five per transaction (three ACK slots, two data bytes)"""
    rx = T.rx_lane0(res)
    return [tuple(rx[i + 3:i + 5]) for i in range(0, len(rx) - 4, 5)]


def host_judge(res):
    r = data_reads(res)
    if len(r) < 2:
        return ["%d complete transactions read (want >= 2)" % len(r)]
    return ["transaction %d read %s, want %s" % (n, " ".join("%02X" % b for b in x),
                                                 " ".join("%02X" % b for b in WANT))
            for n, x in enumerate(r[:2]) if x != WANT]


def timing(dump):
    """{name: min cycles measured} off the resolved bus, and the f_SCL max (kHz)"""
    with open(dump, "rb") as fh:
        raw = fh.read()
    scl = [b & 1 for b in raw]
    sda = [(b >> 1) & 1 for b in raw]
    m = {k: None for k in SM_NS}

    def upd(k, v):
        m[k] = v if m[k] is None else min(m[k], v)
    last_scl_r = last_scl_f = last_stop = last_sda_ch = None
    rises = []
    for i in range(1, len(raw)):
        sr, sf = scl[i] and not scl[i - 1], scl[i - 1] and not scl[i]
        dch = sda[i] != sda[i - 1]
        if dch and scl[i] and scl[i - 1]:                 # START / STOP
            if not sda[i]:                                # START
                if last_stop is not None:
                    upd("t_BUF", i - last_stop)
                    last_stop = None
                elif last_scl_r is not None:
                    upd("t_SU;STA", i - last_scl_r)       # a repeated START
                start = i
                m.setdefault("_start", None)
                m["_start"] = start
            else:                                         # STOP
                if last_scl_r is not None:
                    upd("t_SU;STO", i - last_scl_r)
                last_stop = i
        elif dch and not scl[i]:
            last_sda_ch = i
        if sf:
            if m.get("_start") is not None:
                upd("t_HD;STA", i - m["_start"])
                m["_start"] = None
            if last_scl_r is not None:
                upd("t_HIGH", i - last_scl_r)
            last_scl_f = i
        if sr:
            if last_scl_f is not None:
                upd("t_LOW", i - last_scl_f)
            if last_sda_ch is not None and last_scl_f is not None and last_sda_ch > last_scl_f:
                upd("t_SU;DAT", i - last_sda_ch)
            rises.append(i)
            last_scl_r = i
    m.pop("_start", None)
    per = min(b - a for a, b in zip(rises, rises[1:])) if len(rises) > 1 else None
    return m, (T.clock.hz() / per / 1e3) if per else None


def timing_judge(dump):
    m, fmax = timing(dump)
    ns = 1e9 / T.clock.hz()
    p = []
    for k, lim in SM_NS.items():
        if m[k] is None:
            p.append("%s never measured" % k)
        elif m[k] * ns < lim:
            p.append("%s %.0f ns < %d ns" % (k, m[k] * ns, lim))
    if fmax is None or fmax > 100.0:
        p.append("f_SCL %.1f kHz > 100 kHz" % (fmax or 0))
    return p, m, fmax


WANT_EV = ["Start", ("Address write", 0x50), "ACK", ("Data write", 0x10), "ACK",
           "Start repeat", ("Address read", 0x50), "ACK", ("Data read", 0x5B), "ACK",
           ("Data read", 0xE2), "NACK", "Stop"]


def sigrok_judge(dump):
    rc, lines = T.sigrok(dump, 2, "i2c:scl=0:sda=1", "i2c")
    if rc != 0:
        return ["sigrok-cli exited %d -- the foreign judge did not run: %s"
                % (rc, " | ".join(lines[:3]))], 0
    ev = []
    for l in lines:
        if not l.startswith("i2c-1:"):
            continue
        t = l.split(":", 1)[1].strip()
        mm = re.match(r"(Address write|Address read|Data write|Data read):\s*([0-9A-Fa-f]{2})$", t)
        if mm:
            ev.append((mm.group(1), int(mm.group(2), 16)))
        elif t in ("Start", "Stop", "ACK", "NACK", "Start repeat"):
            ev.append(t)
    n = sum(1 for i in range(len(ev)) if ev[i:i + len(WANT_EV)] == WANT_EV)
    return ([] if n >= 2 else ["sigrok decoded the whole read %d time(s), want >= 2" % n]), n


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("I2C 100 kHz READ -- pointer write, Sr, two bytes, NACK, STOP (Track 0, tier 2)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0i2c_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)

    q = T.static_problems(image())
    print("\n  static: %s; lane 0: %d words, d = %d" % ("clean" if not q else "*** " + "; ".join(q),
                                                     len(program()), D))
    probs += ["static: %s" % x for x in q]

    for arm, plus in (("plain", []), ("stretch", ["+STRETCH=%d" % STRETCH])):
        img = T.write(GEN, tmp, "i2cread_%s.hex" % arm, image())
        dump = os.path.join(tmp, "i2cread_%s.bin" % arm)
        res = T.sim(vvp, img, NCYC, ["+PEER=6"] + plus, feed=FEED, dump=dump)
        pr = T.common_problems(res) + host_judge(res)
        sp, n = sigrok_judge(dump)
        tp, m, fmax = timing_judge(dump)
        pr += sp + tp
        ev = re.findall(r"^I2CEV \d+ (.+)$", res["out"], re.M)
        print("\n  %s: chip %s; target saw %s ..." % (arm, data_reads(res)[:2], " ".join(ev[:13])))
        print("    sigrok: the whole read %d time(s); f_SCL max %.1f kHz" % (n, fmax or 0))
        print("    UM10204 Sm minima (measured ns): %s" % ", ".join(
            "%s %.0f" % (k, (m[k] or 0) * 1e9 / T.clock.hz()) for k in SM_NS))
        for x in pr:
            print("    *** " + x)
        probs += ["%s: %s" % (arm, x) for x in pr]

    print("\n  must-fires")
    mi = T.write(GEN, tmp, "i2cread_wrongaddr.hex", image())
    mres = T.sim(vvp, mi, NCYC, ["+PEER=6"], feed=(0xA2, 0x10, 0xA3, 0x00, 0xFF))
    red = host_judge(mres)
    print("    wrongaddr %s" % (("RED: " + red[0]) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire wrongaddr survived")
    mi = T.write(GEN, tmp, "i2cread_fast.hex", image(150))
    md = os.path.join(tmp, "i2cread_fast.bin")
    mres = T.sim(vvp, mi, NCYC, ["+PEER=6"], feed=FEED, dump=md)
    red, _m, _f = timing_judge(md)
    ok_else = not host_judge(mres)
    print("    fast      %s (and the bytes %s)" % (("RED: " + red[0]) if red else "*** SURVIVED",
                                                  "still read right" if ok_else else "wrong"))
    if not red:
        probs.append("must-fire fast survived the timing judge")
    mi = T.write(GEN, tmp, "i2cread_noguard.hex", image(guard=False))
    mres = T.sim(vvp, mi, NCYC, ["+PEER=6", "+STRETCH=%d" % STRETCH], feed=FEED)
    red = host_judge(mres)
    print("    noguard   %s" % (("RED: " + red[0]) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire noguard survived")
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE i2cread: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
