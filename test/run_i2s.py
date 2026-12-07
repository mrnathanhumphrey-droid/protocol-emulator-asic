"""run_i2s -- Track 0, tier 3: I2S (Philips), low rate, transmit on the chip as built:
BCLK and SD from the symbol generator (cycle-exact), WS from the owner lane's LEVEL words,
16-bit stereo at 8.01 kHz (BCLK 256.4 kHz) -- judged by this gate's I2S receiver and by
sigrok's `i2s` decoder.

THE GENERATOR (SYMDEF; owner lane 0, MSB first): one bit = 4 slots of 58 / 59 / 58 / 59
cycles = 234 cycles; pin A = SD = [D, HOLD, HOLD, HOLD], pin B = BCLK = [LOW, LOW, HIGH,
HIGH]: SD changes at BCLK falling, the receiver samples at BCLK rising, mid-bit. SER hands it
one byte (8 bits) from TX queue 0; bytes run back to back (a 1,872-cycle byte).
WS (uo_out[3]): I2S changes WS one BCLK before a word's MSB, i.e. at the falling edge that
starts the previous word's LSB. The lane schedules that LEVEL 58 cycles into the LSB's low
phase (a +-58-cycle window) from the same timestamps that schedule the SERs; the lateness
spread of the two dispatches (r_i - C, a few cycles) is far inside it.
THE PROGRAM: SYMDEF x3 ; LEVEL WS 0 ; SER byte 0 ; then a 7,488-cycle stereo frame body
(4 x SER, WS 1 at the right word's turn, WS 0 at the next left's) closed by BRANCH_BIT on
uo_out[0] (an output-only pin: it reads 0) -- an always-taken jump, so the prologue runs once.
SD = uo_out[2], BCLK = uo_out[1], WS = uo_out[3]. The host feeds 12 34 AB CD 56 78 9A BC:
left 1234h, right ABCDh, left 5678h, right 9ABCh, repeating.

THE JUDGES
  RECEIVER  this gate's reader, from the dump: SD sampled at each BCLK rise; a WS change
            seen at a rise starts a new word one bit later (I2S's one-bit delay); every
            word 16 bits; left = WS 0. The words == the host's samples, in order.
  SIGROK    `i2s` (sck, ws, sd): the same left / right samples.
MUST-FIRES
  wslate    every WS change one bit (234 cycles) late: the words come out shifted
  sdrise    SD changing at BCLK RISING (the slot codes swapped): the receiver reads garbage
POSITIVE TOKEN: `GATE i2s: PASSED`.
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

GEN = "run_i2s"
BCLK, SD, WS, JUMP = I.UO1, I.UO2, I.UO3, I.UO0
SLOTS = (58, 59, 58, 59)
BIT = sum(SLOTS)                        # 234 cycles: BCLK 256.4 kHz, fs 8.01 kHz
BYTE = 8 * BIT
FRAME = 4 * BYTE                        # one stereo frame, 7,488 cycles
LAT = 8
E0 = LAT + 3                            # the first edge after SER's dispatch (run_symgen T9)
WS_IN = 58                              # into the LSB's low phase
T_HDR = 40                              # the header period: each SYMDEF's delay
FEED = (0x12, 0x34, 0xAB, 0xCD, 0x56, 0x78, 0x9A, 0xBC)
WORDS = [(0, 0x1234), (1, 0xABCD), (0, 0x5678), (1, 0x9ABC)]


def gaps(total):
    """`total` cycles as delays, each 20..1023, as few as possible"""
    out = []
    while total > 0:
        x = min(total, 1023)
        if 0 < total - x < 20:
            x = total - 20
        out.append(x)
        total -= x
    return out


def program(ws_shift=0, sdrise=False):
    sd = [I.SG_D, I.SG_HOLD, I.SG_HOLD, I.SG_HOLD]
    ck = [I.SG_LOW, I.SG_LOW, I.SG_HIGH, I.SG_HIGH]
    if sdrise:
        ck = [I.SG_HIGH, I.SG_HIGH, I.SG_LOW, I.SG_LOW]
    p = I.act_symdef(list(SLOTS), sd, ck, 0, 0, LAT)
    p.append(I.act(I.OP_LEVEL, WS, 0, 40))
    ser = lambda d: I.act_ser(SD, BCLK, 8, d)
    nop = lambda d: I.act(I.OP_LEVEL, I.PIN_NONE, 0, d)
    # absolute event times, from the SER of byte 0 at t = 0: the SER of byte b at
    # E0 + BYTE (b - 1) + 900; WS for word w at E0 + (16 w - 1) BIT + WS_IN
    first_ser = 900
    p.append(ser(first_ser))                                        # byte 0
    body = len(p)
    ev = [(E0 + BYTE * (b - 1) + first_ser - E0, "ser") for b in (1, 2, 3, 4)]
    ev = [(first_ser + BYTE * (b - 1), "ser") for b in (1, 2, 3, 4)]
    ev += [(E0 + (16 * w - 1) * BIT + WS_IN + ws_shift, "ws%d" % (w % 2)) for w in (1, 2)]
    ev.sort()
    period_end = first_ser + FRAME
    words = []
    for k, (t, kind) in enumerate(ev):
        nxt = ev[k + 1][0] if k + 1 < len(ev) else period_end
        span = nxt - t
        if k + 1 == len(ev):
            span -= I.BR_W_MIN                                     # the BRANCH's W
        g = gaps(span)
        w = ser(g[0]) if kind == "ser" else I.act(I.OP_LEVEL, WS, int(kind[2]), g[0])
        words.append(w)
        words += [nop(x) for x in g[1:]]
    p += words
    p.append(I.act_branch_bit(JUMP, 0, body, I.BR_W_MIN))
    return p


def image(**kw):
    l0 = I.ACT_BASE
    prog = program(**kw)
    park = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    hdrs = [I.hdr(SD, I.PIN_NONE, 1, T_HDR, I.FLAG_SYMGEN, 2 * T_HDR, 3 * T_HDR, l0,
                  order=I.ORDER_MSB)]
    hdrs += [I.hdr(p, p, 0, 500, 0, 200, 240, park) for p in (1, 2, 3, 4)]
    return I.join_image(hdrs, prog)


def receive(dump):
    """[(ws, word)] the way an I2S receiver reads them"""
    with open(dump, "rb") as fh:
        raw = fh.read()
    out, cur, ws_prev, ws_cur, started = [], [], None, None, False
    for i in range(1, len(raw)):
        if (raw[i] >> 1) & 1 and not (raw[i - 1] >> 1) & 1:        # BCLK rising
            sd, ws = (raw[i] >> 2) & 1, (raw[i] >> 3) & 1
            if started:
                cur.append(sd)
            if ws_prev is not None and ws != ws_prev:
                # the word in progress ends with THIS bit; the next bit is the MSB
                if started and len(cur) == 16:
                    out.append((ws_cur, int("".join(map(str, cur)), 2)))
                cur, ws_cur, started = [], ws, True
            ws_prev = ws
    return out


def aligned(got):
    """the host's word sequence from the phase of the first whole word received (the very
    first word has no WS change before it, so a receiver starts at the second)"""
    off = next((o for o in range(4) if got and WORDS[o] == got[0]), 0)
    return [WORDS[(k + off) % 4] for k in range(len(got))]


def ws_offsets(dump):
    """each WS change's distance after the BCLK fall before it (cycles): it must land in the
    LSB's low phase, 1 .. 116"""
    with open(dump, "rb") as fh:
        raw = fh.read()
    out, last_fall = [], None
    for i in range(1, len(raw)):
        if not (raw[i] >> 1) & 1 and (raw[i - 1] >> 1) & 1:
            last_fall = i
        if ((raw[i] >> 3) & 1) != ((raw[i - 1] >> 3) & 1) and last_fall is not None:
            out.append(i - last_fall)
    return out


def receiver_judge(dump):
    got = receive(dump)
    want = aligned(got)
    p = []
    offs = ws_offsets(dump)
    if not offs or any(not 0 < o < 117 for o in offs):
        p.append("WS changes at %s cycles after a BCLK fall, want inside the low phase (1..116)"
                 % offs[:6])
    if len(got) < 4:
        p.append("%d whole words received, want >= 4" % len(got))
    elif got != want:
        p.append("received %s, want %s" % (["%d:%04X" % x for x in got[:4]],
                                           ["%d:%04X" % x for x in want[:4]]))
    return p, got


def sigrok_judge(dump):
    rc, lines = T.sigrok(dump, 4, "i2s:sck=1:ws=3:sd=2", "i2s")
    if rc != 0:
        return ["sigrok-cli exited %d -- the foreign judge did not run: %s"
                % (rc, " | ".join(lines[:3]))], lines
    vals = []
    for l in lines:
        m = re.match(r"i2s-1:\s*(Left|Right) channel:\s*([0-9a-fA-F]+)$", l)
        if m:
            vals.append((0 if m.group(1) == "Left" else 1, int(m.group(2), 16)))
    want = aligned(vals)
    p = []
    warn = [l for l in lines if "expected" in l]
    if len(warn) > 1:
        p.append("sigrok word-length warnings %d (one is the stream's first word): %s"
                 % (len(warn), warn[:2]))
    if len(vals) < 4 or vals != want:
        p.append("sigrok i2s decoded %s, want %s" % (["%d:%04X" % x for x in vals[:4]],
                                                     ["%d:%04X" % x for x in want[:4]]))
    return p, lines


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("I2S low rate -- BCLK + SD from the symbol generator, WS from LEVEL (Track 0, tier 3)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0i2s_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)
    q = T.static_problems(image()) + I.symgen_problems(image())
    print("\n  static: %s; %d words; BCLK %.1f kHz, fs %.2f kHz"
          % ("clean" if not q else "*** " + "; ".join(q[:3]), len(program()),
             T.clock.hz() / BIT / 1e3, T.clock.hz() / FRAME / 1e3))
    probs += ["static: %s" % x for x in q]
    ncyc = 4 * FRAME + 3000
    img = T.write(GEN, tmp, "i2s_ok.hex", image())
    dump = os.path.join(tmp, "i2s_ok.bin")
    res = T.sim(vvp, img, ncyc, ["+PEER=8"], feed=FEED, dump=dump)
    pr = T.common_problems(res)
    rp, got = receiver_judge(dump)
    sp, lines = sigrok_judge(dump)
    print("\n  pass arm: receiver %s" % ["%s %04X" % ("L" if w == 0 else "R", v) for w, v in got[:6]])
    print("    WS changes %s cycles after the LSB's BCLK fall (window 1..116)" % ws_offsets(dump)[:6])
    print("    sigrok i2s: %s" % " | ".join(l.split(":", 1)[1].strip() for l in lines[:4]))
    pr += rp + sp
    for x in pr:
        print("    *** " + x)
    probs += pr

    print("\n  must-fires")
    for name, kw in (("wslate", {"ws_shift": BIT}), ("sdrise", {"sdrise": True})):
        mi = T.write(GEN, tmp, "i2s_%s.hex" % name, image(**kw))
        md = os.path.join(tmp, "i2s_%s.bin" % name)
        T.sim(vvp, mi, ncyc, ["+PEER=8"], feed=FEED, dump=md)
        red, _g = receiver_judge(md)
        print("    %-7s %s" % (name, ("RED: " + red[0]) if red else "*** SURVIVED"))
        if not red:
            probs.append("must-fire %s survived" % name)
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE i2s: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
