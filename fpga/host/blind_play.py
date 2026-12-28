"""blind_play -- the blind test's PLAYBACK (12-26): a chip program from the CLAIM alone (fpga/host/blind.py),
and the judge of what the chip then puts on its pins, against the ANSWER, with its own small decoders
(nothing of the PIT's or of the program builder's).

What is played: ws2812 / dshot = the very frame the chip captured. uart / spi / i2c = FRESH random frames in
the claimed format (rate, mode, frame length, CRC): the sender's own check, the answer's CRC, must accept them.
A claim with no program (an unknown, an unnamed pulse train, a CRC without its start value) -> NoProgram."""
from __future__ import annotations

import bisect
import random

import blind as H                                # sets the paths
import pe_isa as I                               # noqa: E402
import pe_asm                                    # noqa: E402
import run_pit_rt as RT                          # noqa: E402


class NoProgram(Exception):
    pass


def pack(bits):
    return [sum(b << (7 - i) for i, b in enumerate(bits[k:k + 8])) for k in range(0, len(bits), 8)]


def pulse_program(cl):
    """-> (image, feed, uo pin). Slots / delays from the measured widths, the data the captured frame's"""
    if not cl["protocol"] or not cl["frames"]:
        raise NoProgram("no named pulse protocol with a whole frame")
    fr = cl["frames"][0]
    a, hi, bit = (int(round(cl[k])) for k in ("short_cycles", "long_cycles", "bit_cycles"))
    d, c = hi - a, bit - hi
    if len(fr) % 8:
        raise NoProgram("a frame of %d bits" % len(fr))
    if cl["protocol"].startswith("WS2812"):
        import sys
        import os
        sys.path.insert(0, os.path.join(H.ROOT, "fpga", "sim"))
        import bench_progs as BP
        px = pack(fr)
        if len(px) % 3 or max(a, d, c) > 63:
            raise NoProgram("%d bytes, slots %s" % (len(px), (a, d, c)))
        W = BP.Ws2812.variant("Blind", (a, d, c), [(px[i + 1], px[i], px[i + 2]) for i in range(0, len(px), 3)],
                              18000, "bench_blind_ws.hex")
        return bytes(W.image()), W.feed(), 1
    # DShot: three words a bit on one lane -- high, the data bit, low. The slots may be any length >= 20
    if min(a, d, c) < 20:
        raise NoProgram("a slot under 20 cycles: %s" % ((a, d, c),))
    pin, seq = I.UO1, []
    for _ in fr:
        seq += [(I.OP_LEVEL, pin, 1, a, 0), (I.OP_SHIFT, pin, 0, d, 0, 0), (I.OP_LEVEL, pin, 0, c, 0)]
    for i in range(len(fr)):                     # SHIFT's count = the bits left in the byte
        op = seq[3 * i + 1]
        seq[3 * i + 1] = op[:5] + (7,)
    seq = [(I.OP_LEVEL, pin, 0, 1000, 0)] * 6 + seq + [(I.OP_REARM, 0, 1, 1000, 0)]
    img = pe_asm.assemble({0: seq}, {0: (pin, I.PIN_NONE, 1, 40, 80, 120, 0, I.ORDER_MSB)})
    return img, pack(fr) * 40, 1


def spec_of(cl):
    """the claim in run_pit_rt's form"""
    k, w = cl["kind"], cl["wire"]
    c = cl.get("crc")
    if c is not None:
        if c["init"] is None:
            raise NoProgram("the CRC's start value was not found")
        c = dict(c, wire=w, frame=cl["frame"])
    s = dict(clock_hz=H.HZ, unknown=[], roles={}, wires={}, crc=c, bus=None)
    if k == "uart":
        s["wires"][w] = dict(cls="NRZ_ASYNC", fb=10, idle=1, p16=int(round(cl["bit_cycles"] * 16)))
        return s
    if cl["half_cycles"] is None:
        raise NoProgram("no clock rate")
    ck, i2c = cl["clock"], k == "i2c"
    s["roles"][ck] = dict(role="CLOCK", i2c=i2c, of=None, change=None)
    chg = 0 if i2c else RT.SPI_CHG[cl["mode"]] if cl["mode"] is not None else 0
    s["roles"][w] = dict(role="SYNC_DATA", i2c=i2c, of=ck, change=chg)
    if not i2c:
        if cl["mode"] is None:
            raise NoProgram("no SPI mode")
        s["roles"][cl["cs"]] = dict(role="FRAME", i2c=False, of=ck, change=None)
    s["bus"] = dict(wire=w, kind=k, mode=cl["mode"] if not i2c else None, cs=None if i2c else cl["cs_active"],
                    edge="rise" if i2c else RT.SPI_EDGE[cl["mode"]])
    return s


def uart_program(cl, seed):
    """8N1 frames of the claimed length, one message a loop: 24 bits of idle in equal steps (a delay is at most
    1,023 cycles), then the bytes on the chip's LOOP. run_pit_rt's own builder cycles three lengths and does
    not fit the store below about 230 kBd"""
    T, P, W = int(round(cl["bit_cycles"])), RT.P_TX, RT.LOOP_W
    c = cl.get("crc")
    if c and c["init"] is None:
        raise NoProgram("the CRC's start value was not found")
    L = cl["frame"] if c else 4
    gap = 24 * T - RT.D_STAR
    n = -(-gap // I.D_MAX)
    step = [gap // n + (i < gap % n) for i in range(n)]
    seq = [(I.OP_LEVEL, P, 1, d, 0) for d in step]
    k = max(1, -(-(W + RT.STOP_MIN) // T))       # the stop bit(s), LOOP's own wait inside
    seq += [(I.OP_LEVEL, P, 0, T, 0)] + [(I.OP_SHIFT, P, 0, T, 0, 7)] * 8
    seq += [(I.OP_LEVEL, P, 1, k * T - W, 0), (I.OP_LOOP, L, n, W, 0), (I.OP_REARM, 0, 1, RT.D_STAR, 0)]
    img = pe_asm.assemble({0: seq}, {0: (P, I.PIN_NONE, 1, T, min(T, 255), min(2 * T, 255))})
    feed = [b for m in RT.crc_frames(c, random.Random(seed), (L,), 3900) for b in m]
    return img, feed, (0x10 | (P - I.N_UIO)) << (8 * cl["wire"])


def program(cl, seed=1):
    """-> dict(img, feed, route, warm, ack): run_pit_rt.sim's arguments (route: sniffed wire -> chip pin)"""
    if cl["kind"] == "uart" and cl["bit_cycles"] is None:
        raise NoProgram("no bit time")
    if cl["kind"] in ("UNKNOWN", "NO SIGNAL"):
        raise NoProgram(cl["kind"])
    if cl["kind"] == "pulse":
        img, feed, uo = pulse_program(cl)
        return dict(img=img, feed=feed, route=(0x10 | uo) << (8 * cl["wire"]), warm=2000, ack=None,
                    round=len(cl["frames"][0]) // 8)
    if cl["kind"] == "uart":
        try:
            img, feed, route = uart_program(cl, seed)
        except pe_asm.Reject as e:
            raise NoProgram(str(e))
        return dict(img=img, feed=feed, route=route, warm=2000, ack=None, round=cl["frame"] if cl.get("crc") else 4)
    if cl["half_cycles"]:
        RT.SPI_D = RT.I2C_D = int(round(cl["half_cycles"]))
    try:
        img, feed, route, _what, warm, ack = RT.emulation(spec_of(cl), random.Random(seed), 3900)
    except (RT.NotEmulable, RT.Refused, pe_asm.Reject) as e:
        raise NoProgram(str(e))
    # the host repeats the feed: end it on a whole round of the program's own frame lengths (L, L + 1, L with a
    # CRC; 3 bytes without), or the frames are cut in the wrong places after the wrap
    c = cl.get("crc")
    rnd = 3 * cl["frame"] + 1 if c else 3
    feed = feed[:len(feed) // rnd * rnd]
    return dict(img=img, feed=feed, route=route, warm=warm, ack=ack, round=rnd)


# ---- the judge: levels over time -> frames, by hand ----------------------------------------------------
def wave(log, lv0, w):
    """[(cycle, level)] of wire w"""
    lv = lv0 >> w & 1
    out = [(0, lv)]
    for t, m in log:
        if m >> w & 1:
            lv ^= 1
            out.append((t, lv))
    return out


def at(wv, t):
    return wv[max(0, bisect.bisect_right(wv, (t, 2)) - 1)][1]


def med(x):
    x = sorted(x)
    return x[len(x) // 2]


def judge(log, lv0, ans, claim):
    """-> (problems, what was seen). log = the edges on the chip's own pins"""
    cyc, p, kind = H.HZ / 150e6, [], ans["kind"]
    end = log[-1][0] if log else 0
    ws = [wave(log, lv0, w) for w in ans["wires"]]

    def close(got, want, tol, what):
        if abs(got - want) > tol:
            p.append("%s %.2f cycles, the source's %.2f" % (what, got, want))
    if kind in ("ws2812", "dshot"):
        wv, fr, cur, on = ws[0], [], [], {0: [], 1: []}
        seen = False
        for i in range(len(wv) - 1):
            n = wv[i + 1][0] - wv[i][0]
            if wv[i][1]:
                b = 1 if n > (ans["t0h"] + ans["t1h"]) / 2 * cyc else 0
                cur.append(b)
                on[b].append(n)
            elif n > 4 * ans["t1h"] * cyc:
                if seen and cur:
                    fr.append(cur)
                cur, seen = [], True
        if cur and seen and wv[-1][1] == 0 and kind == "ws2812":
            fr.append(cur)                       # the last frame, ended by the line staying low
        nb = 16 if kind == "dshot" else 24
        t = [[d >> (nb - 1 - i) & 1 for i in range(nb)] for d in ans["data"]]
        truth = t if kind == "dshot" else [sum(t, [])]
        if kind == "ws2812":
            fr = [f for f in fr if len(f) > 1]
        if not fr:
            p.append("no whole frame on the pins")
        p += ["a frame that the source never sent: %s" % f for f in fr if f not in truth][:2]
        for b, k in ((0, "t0h"), (1, "t1h")):
            if on[b]:
                w = ans[k] * cyc                 # 1 %: a long pulse was measured in ticks of 2^s cycles
                close(med(on[b]), w, max(1.6, w / 100), k)
        return p, "%d frames" % len(fr)
    frames, note = [], ""
    if kind in ("uart", "uart_crc"):
        wv, T, cur, last, worst = ws[0], ans["bit"] * cyc, [], None, 0.0
        # a capture may open inside a message: read from the first idle of 12 bits on
        t = next((a for (a, l), (b, _l) in zip(wv, wv[1:]) if l == 1 and b - a > 12 * T), end)
        while True:
            s = next((a for a, l in wv if l == 0 and a > t), None)
            if s is None or s + 10 * T > end:
                break
            if last is not None and s - last > 20 * T:
                frames.append(cur)
                cur = []
            v = [at(wv, s + (k + 0.5) * T) for k in range(10)]
            for t, _l in wv[bisect.bisect_right(wv, (s, 2)):]:
                if t > s + 9.5 * T:
                    break
                worst = max(worst, abs((t - s) / T - round((t - s) / T)))
            if v[0] != 0 or v[9] != 1:
                p.append("a bad start / stop bit at cycle %d" % s)
                break
            cur.append(sum(b << k for k, b in enumerate(v[1:9])))
            t = last = s + 9.5 * T
        # the rate = the typical one-bit run, to 1 %. Then what a receiver sees: every edge's distance from its
        # place counted from the start bit, in the source's bits (rate error + the engine's few cycles of
        # lateness: the parked lanes wake every 500 cycles). A receiver samples at 0.5; the limit is 0.25
        one = [g for g in (wv[i + 1][0] - wv[i][0] for i in range(1, len(wv) - 1)) if g < 1.5 * T]
        if one:
            close(med(one), T, max(0.6, T / 100), "the bit")
        if not one or worst > 0.25:
            p.append("an edge %.2f of a bit off its place" % worst)
        note = ", worst edge %.3f of a bit off" % worst
    else:
        ck, da = ws[0], ws[1]
        H_ = ans["half"] * cyc
        ck_ev = [(t, l, "c") for t, l in ck[1:]]
        if kind == "spi":
            cs = ws[2]
            cpol, cpha = ans["mode"] >> 1, ans["mode"] & 1
            edge = 1 if cpol == cpha else 0
            ev, cur, op = sorted(ck_ev + [(t, l, "s") for t, l in cs[1:]]), [], False
            for t, l, k in ev:
                if k == "s":
                    if l == 0:
                        op, cur = True, []
                        if at(ck, t - 1) != cpol:
                            p.append("the clock is not at its idle level at select")
                    elif op:
                        op = False
                        if len(cur) % 8:
                            p.append("%d bits in a frame" % len(cur))
                        frames.append(pack(cur))
                elif op and l == edge:
                    cur.append(at(da, t - 1))
        else:
            ev, cur = sorted(ck_ev + [(t, l, "d") for t, l in da[1:]]), None
            pend = None
            for t, l, k in ev:
                if k == "d" and at(ck, t - 1) and at(ck, t):
                    if cur is not None:
                        if len(cur) % 9:
                            p.append("%d bits between START and STOP" % len(cur))
                        elif cur:
                            frames.append(pack([b for i, b in enumerate(cur) if i % 9 != 8]))
                    cur = [] if l == 0 else None
                    pend = None
                elif k == "c" and cur is not None:
                    if l:
                        pend = at(da, t - 1)
                    elif pend is not None:
                        cur.append(pend)
                        pend = None
        hp = [ck[i + 1][0] - ck[i][0] for i in range(1, len(ck) - 1)]
        close(med(hp), H_, max(1.5, H_ * (0.15 if kind == "i2c" else 0.03)), "the clock's half period")
    c = ans["crc"]
    if len(frames) < 3:
        p.append("%d whole frames on the pins" % len(frames))
    if c:
        import blind_src as B
        nb, bad = c["width"] // 8, 0
        for f in frames:
            if f[-nb:] != B.crc_of(f[:-nb], c["width"], c["poly"], c["init"], c["xorout"], c["refl"]):
                bad += 1
        if bad:
            p.append("%d of %d frames fail the source's own CRC" % (bad, len(frames)))
    return p[:4], "%d frames%s%s" % (len(frames), ", every CRC right" if c and not p else "", note)
