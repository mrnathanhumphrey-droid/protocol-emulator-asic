"""run_manch -- Track 0, tier 3: Manchester (IEEE 802.3 convention) transmit on the chip
as built, through the symbol generator's existing Manchester path (run_symgen's `manch`
table instance), judged INDEPENDENTLY of the generator's golden model: by an edge-interval
Manchester decoder written here from the line code's definition, and by sigrok's `ook`
decoder in Manchester mode.

THE PROGRAM (owner lane 0, LSB first; A = uo_out[1], B = uo_out[2] = A's complement, the
differential pair): SYMDEF x3 (K = 2 slots of h cycles: A = [~D, D], B = [D, ~D] -- a 1 is
low-then-high at mid-bit, 802.3), then one SER per byte, back to back (SER delay = the byte
time 16h), then a gap: the generator runs out (underrun = end of frame, both pins idle low)
and the REARM sends the frame again. The host feeds 55 55 55 55 D5 DE AD BE (preamble,
start-of-frame delimiter, payload).
ARMS   10 Mb/s (h = 3: 10BASE-T's rate) and 1 Mb/s (h = 30).

THE JUDGES (both independent of test/symgen_model.py)
  DECODER  this gate's: edges of A only, each interval classified short (h) or long (2h)
           against the NOMINAL bit time (+-25 %), the classic Manchester recovery
           (synchronise on the first long interval; a long = a bit change, two shorts = a
           repeat); B checked as A's exact complement every cycle. Bytes == the host's.
  SIGROK   `ook` (decodeas Manchester, preamble 1010, invert=yes: `ook` decodes the G. E.
           Thomas convention, measured): the SFD + payload bits, once a frame (1 Mb/s arm).
MUST-FIRES
  thomas     the G. E. Thomas convention (A = [D, ~D]): every byte decodes inverted
  skew       slots [20, 40] at 1 Mb/s (half-bits 2:1, the bit time unchanged): the
             decoder's interval classes break
POSITIVE TOKEN: `GATE manch: PASSED`.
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

GEN = "run_manch"
A, B = I.UO1, I.UO2
FEED = (0x55, 0x55, 0x55, 0x55, 0xD5, 0xDE, 0xAD, 0xBE)
T_HDR = 40
LAT = 8
GAP = 2000                              # the idle between frames, cycles


def program(lens, code_a, code_b):
    h = sum(lens)
    p = I.act_symdef(list(lens), code_a, code_b, 0, 0, LAT)
    p += [I.act_ser(A, B, 8, 8 * h) for _ in FEED]
    rest = GAP
    while rest > 0:
        x = min(rest, 1000)
        p.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
        rest -= x
    p.append(I.act(I.OP_REARM, 0, 1, T_HDR))
    return p


def image(h, variant="ok"):
    lens, ca, cb = [h, h], [I.SG_ND, I.SG_D], [I.SG_D, I.SG_ND]
    if variant == "thomas":
        ca, cb = [I.SG_D, I.SG_ND], [I.SG_ND, I.SG_D]
    if variant == "skew":
        lens = [2 * h // 3, 4 * h // 3]
    prog = program(lens, ca, cb)
    l0 = I.ACT_BASE
    park = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    hdrs = [I.hdr(A, I.PIN_NONE, 1, T_HDR, I.FLAG_SYMGEN, 2 * T_HDR, 3 * T_HDR, l0,
                  order=I.ORDER_LSB)]
    hdrs += [I.hdr(p, p, 0, 500, 0, 200, 240, park) for p in (1, 2, 3, 4)]
    return I.join_image(hdrs, prog)


def decode(dump, h):
    """[[bytes] per frame] from A's edge intervals; and the A/B complement violations"""
    with open(dump, "rb") as fh:
        raw = fh.read()
    a = [(x >> 1) & 1 for x in raw]
    b = [(x >> 2) & 1 for x in raw]
    first = next((i for i in range(len(a)) if a[i] != b[i]), len(a))   # the generator running
    bad_pair = sum(1 for x, y in zip(a[first:], b[first:]) if x == y and (x or y))
    e = [i for i in range(1, len(a)) if a[i] != a[i - 1]]
    frames, cur_bits = [], None
    i = 0
    while i < len(e) - 1:
        gap = e[i + 1] - e[i]
        if gap > 4 * h:                                    # idle: the frame ended
            if cur_bits:
                frames.append(cur_bits)
            cur_bits = None
            i += 1
            continue
        if cur_bits is None:
            # synchronise: the first LONG interval ends at a mid-bit edge; the bit there is
            # the level after the edge (802.3: a rising mid-bit edge = 1)
            if abs(gap - 2 * h) <= h // 2 + 1:
                cur_bits = [a[e[i + 1]]]
                i += 1
            else:
                i += 1
            continue
        if abs(gap - 2 * h) <= max(1, h // 2):              # long: the bit changes
            cur_bits.append(a[e[i + 1]])
            i += 1
        elif abs(gap - h) <= max(1, h // 4) and i + 2 < len(e) and \
                abs(e[i + 2] - e[i + 1] - h) <= max(1, h // 4):   # two shorts: same bit
            cur_bits.append(a[e[i + 2]])
            i += 2
        elif abs(gap - h) <= max(1, h // 4) and (i + 2 >= len(e) or e[i + 2] - e[i + 1] > 4 * h):
            # a short into idle: the last bit ended high and the line returned to idle at the
            # bit boundary (the generator's underrun: end of frame)
            i += 1
        else:
            return None, bad_pair, "an interval of %d cycles fits neither h = %d nor 2h" % (gap, h)
    if cur_bits:
        frames.append(cur_bits)
    out = []
    for bits in frames:
        # the preamble's first bit is lost to synchronisation (as in a real receiver); align on
        # the SFD D5 (LSB first: 1 0 1 0 1 0 1 1)
        sfd = [1, 0, 1, 0, 1, 0, 1, 1]
        k = next((j for j in range(len(bits) - 7) if bits[j:j + 8] == sfd), None)
        if k is None:
            out.append(None)
            continue
        data = bits[k:]
        out.append([sum(data[j + t] << t for t in range(8)) for j in range(0, len(data) - 7, 8)])
    return out, bad_pair, None


def decoder_judge(dump, h):
    frames, bad_pair, err = decode(dump, h)
    if err:
        return [err]
    p = []
    if bad_pair:
        p.append("B is not A's complement on %d cycles" % bad_pair)
    want = list(FEED[4:])
    good = [f for f in frames if f == want]
    if len(good) < 2:
        p.append("frames decoded %s, want >= 2 of %s"
                 % ([None if f is None else " ".join("%02X" % x for x in f) for f in frames[:3]],
                    " ".join("%02X" % x for x in want)))
    return p


def sigrok_judge(dump):
    """sigrok's `ook` Manchester bits (row man1010), in time order. ⚠ MEASURED 12-06: `ook`
    decodes in the G. E. Thomas convention (a 1 is high-then-low), so it reads 802.3 with
    `invert=yes`; the SFD + payload must appear at least twice (once a frame)."""
    rc, lines = T.sigrok(dump, 4, "ook:data=1:decodeas=Manchester:preamble=1010:invert=yes",
                         "ook=man1010")
    if rc != 0:
        return ["sigrok-cli exited %d -- the foreign judge did not run: %s"
                % (rc, " | ".join(lines[:3]))], lines
    bits = "".join(l.split(":", 1)[1].strip() for l in lines if l.startswith("ook-1:"))
    want = "".join("".join(str((b >> i) & 1) for i in range(8)) for b in FEED[4:])
    n = bits.count(want)
    return ([] if n >= 2 else ["sigrok ook decoded the SFD + payload %d time(s), want >= 2" % n]), \
        ["%d bits, the SFD + payload %d time(s)" % (len(bits), n)]


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("MANCHESTER TX (802.3) on the symbol generator, judged independently (Track 0, tier 3)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0man_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)
    for h in (3, 30):
        frame = 16 * h * len(FEED) + GAP + 300
        img_b = image(h)
        q = T.static_problems(img_b) + I.symgen_problems(img_b)
        mi = T.write(GEN, tmp, "manch_h%d.hex" % h, img_b)
        dump = os.path.join(tmp, "manch_h%d.bin" % h)
        res = T.sim(vvp, mi, 3 * frame, ["+PEER=8"], feed=FEED, dump=dump)
        pr = q + T.common_problems(res) + decoder_judge(dump, h)
        frames, _bp, _e = decode(dump, h)
        print("\n  %.0f Mb/s (h = %d): decoded %s" % (30.0 / h, h, [None if f is None else
              " ".join("%02X" % x for x in f) for f in (frames or [])[:3]]))
        if h == 30:
            sp, lines = sigrok_judge(dump)
            print("    sigrok ook (invert=yes): %s" % "; ".join(lines[:1]))
            pr += sp
        for x in pr:
            print("    *** " + x)
        probs += ["h=%d: %s" % (h, x) for x in pr]

    print("\n  must-fires")
    for name, h in (("thomas", 3), ("skew", 30)):
        mi = T.write(GEN, tmp, "manch_%s.hex" % name, image(h, name))
        md = os.path.join(tmp, "manch_%s.bin" % name)
        T.sim(vvp, mi, 3 * (16 * h * len(FEED) + GAP + 300), ["+PEER=8"], feed=FEED, dump=md)
        red = decoder_judge(md, h)
        print("    %-7s %s" % (name, ("RED: " + red[0]) if red else "*** SURVIVED"))
        if not red:
            probs.append("must-fire %s survived" % name)
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE manch: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
