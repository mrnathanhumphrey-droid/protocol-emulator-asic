"""run_10baset -- Track 0, tier 1: 10BASE-T TRANSMIT on the chip: normal link pulses and a
whole Ethernet frame whose FCS (CRC-32) the chip computes itself (the CRC unit, opcode 15,
docs/CRC_DESIGN.md), on the symbol generator's Manchester path at 3 cycles a half-bit
(10 Mb/s at 60 MHz).

THE PROGRAM (owner lane 0 owns the symbol generator AND the CRC unit; TD+ = uo_out[1] =
generator pin A, TD- = uo_out[2] = pin B; LSB first), one loop = 16 ms:
    SYMDEF x3   Manchester: K = 2 slots of 3, A = [~D, D], B = [D, ~D], idle A = 1, B = 0
    CRC POLY_LO, POLY_HI (EDB88320h: CRC-32, reflected)
    SER x7 (55h), SER (D5h, the SFD)        -- the host's bytes, one per 48 cycles
    CRC START (32-bit, reflected, init ones, xorout): accumulation from the next byte
    SER x60 (dest, source, type, 46 bytes of payload)
    CRC CTRL EMIT 4 ; SER x4                -- the FCS: those four loads come from the CRC
    SYMDEF x3   the NLP config (K = 2 slots [6, 1], A = [D, LOW], B = LOW, idle 0 / 0): its
                first word also ENDS TP_IDL, 18 cycles after the last bit cell (measured; the
                Manchester config's idle A = 1 / B = 0 is the end-of-frame high)
    SER (01h)   one normal link pulse: A high 6 cycles = 100 ns, then seven 0 bits
    no-ops / LOOPs to 16 ms ; REARM
The host feeds 69 bytes a loop: 55 x7, D5, the 60 frame bytes, 01 (the NLP's byte); the FCS
is NOT fed. HOST FEED RATE LIMIT: the frame's bytes are popped one per 48 cycles (800 ns) --
the host must keep the 2-deep queue fed at >= 1.25 MB/s through the frame, refilling within
800 ns of each pop (docs/HOST_INTERFACE.md "Minimum host feed rate"); a late byte ends the
frame early (the generator's underrun) and the FCS check fails.

THE JUDGES (both independent of the chip's CRC model and of the generator's model)
  DECODER  an edge-interval Manchester decoder (run_manch.decode) on TD+; TD- checked as its
           complement whenever the pair is driven.
  FCS      zlib.crc32 over the frame's bytes == the transmitted FCS (little-endian), and
           the residue crc32(frame + FCS) == 2144DF1Ch; the payload == the host's bytes.
           NON-VACUITY: the same frame with ONE payload bit flipped must fail the FCS check.
  FRAME    the Ethernet header parsed (dest, source, type), >= 64 bytes with the FCS.
           (tshark is not installed on the dev box or in CI -- checked -- so the parse is this
           gate's own.)
  TP_IDL   the end-of-frame high: 15..22 cycles (250..375 ns) after the last bit cell.
  NLP      each link pulse 5..7 cycles high (100 ns nominal), TD- low; consecutive pulses
           8..24 ms apart (16 ms here).
MUST-FIRES
  M_CRC_EMIT_HOST  (RTL mutant on a1/crc) the EMIT falls through to the host queue: FCS red
  noemit           no CTRL EMIT; the host feeds DE AD BE EF as the "FCS": FCS red
  nlpfast          the loop at 4 ms: the NLP spacing judge is red
CI COST: the pass arm is two 16 ms loops (1.93 M cycles, ~4 min of iverilog); the must-fires
are short (~0.5 M cycles in all).
POSITIVE TOKEN: `GATE 10baset: PASSED`.
"""
from __future__ import annotations

import os
import re
import sys
import tempfile
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import pe_isa as I                      # noqa: E402
import t0_common as T                   # noqa: E402
import run_manch as MAN                 # noqa: E402  (the independent Manchester decoder)
from toolchain import banner            # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

GEN = "run_10baset"
A, B = I.UO1, I.UO2
H = 3                                   # cycles a half-bit
BYTE = 16 * H                           # 48
T_HDR = 40
LAT = 8
DEST = bytes.fromhex("ffffffffffff")
SRC = bytes.fromhex("020000000001")
ETYPE = bytes.fromhex("88b5")           # IEEE 802 local experimental EtherType
PAYLOAD = bytes((0x20 + k) & 0xFF for k in range(46))
FRAME = DEST + SRC + ETYPE + PAYLOAD    # 60 bytes; + FCS = 64
PERIOD = 960000                         # 16 ms
SPLIT = 24                              # the SER before START / EMIT gives up this much
TPIDL_AFTER = 14                        # measured: lands 18 cycles after the last bit cell
CRC32 = dict(poly=0xEDB88320, width=32, reflected=True, init_ones=True, xorout=True)


def wait_words(total, base):
    """`total` cycles of no-ops, LOOP blocks for the bulk; `base` = the first word's index"""
    out = []
    while total > 2 * 1023 + 1250:
        n = min(255, (total - 1023) // 1250)
        head = base + len(out)
        out += [I.act(I.OP_LEVEL, I.PIN_NONE, 0, 1000), I.act_loop(n, head, 250)]
        total -= n * 1250
    while total > 0:
        x = min(total, 1023)
        if 0 < total - x < 20:
            x = total - 20
        out.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
        total -= x
    return out


def program(period=PERIOD, emit=True):
    ser = lambda d: I.act_ser(A, B, 8, d)
    p = I.act_symdef([H, H], [I.SG_ND, I.SG_D], [I.SG_D, I.SG_ND], 1, 0, LAT)
    p += [I.act_crc_poly_lo(CRC32["poly"], 20), I.act_crc_poly_hi(CRC32["poly"], 20)]
    t_frame0 = len(p)
    p += [ser(BYTE)] * 7 + [ser(BYTE - SPLIT)]                          # preamble, SFD
    p.append(I.act_crc_start(CRC32["poly"], 32, True, True, True, SPLIT))
    p += [ser(BYTE)] * (len(FRAME) - 1)
    if emit:
        p += [ser(BYTE - SPLIT), I.act_crc_ctrl(I.CRC_EMIT, SPLIT, 4)]
    else:
        p += [ser(BYTE)]
    # the 72nd byte's SER: the generator runs out 11 + 72 x 48 cycles after the first SER's
    # dispatch, its last SER is at 71 x 48, so the next word lands TPIDL_AFTER past the end
    last = (LAT + 3) + BYTE + TPIDL_AFTER
    p += [ser(BYTE)] * 3 + [ser(last)]
    p += I.act_symdef([6, 1], [I.SG_D, I.SG_LOW], [I.SG_LOW, I.SG_LOW], 0, 0, LAT)
    p.append(ser(60))                                                   # the NLP
    used = sum(I.dispatch_delay(I._unpack(I.ACT_FIELDS, w, I.ACT_BYTES), {"t": T_HDR}) for w in p)
    rest = period - used - 40                                           # the REARM's 40
    p += wait_words(rest, len(p))
    p.append(I.act(I.OP_REARM, 0, 1, 40))
    return p, t_frame0


def image(**kw):
    prog, _f = program(**kw)
    l0 = I.ACT_BASE
    park = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    hdrs = [I.hdr(A, I.PIN_NONE, 1, T_HDR, I.FLAG_SYMGEN, 2 * T_HDR, 3 * T_HDR, l0,
                  order=I.ORDER_LSB)]
    hdrs += [I.hdr(p, p, 0, 500, 0, 200, 240, park) for p in (1, 2, 3, 4)]
    return I.join_image(hdrs, prog)


def loop_cycles(prog):
    """the loop's length from the words (LOOP bodies expanded)"""
    tot, prev = 0, 0
    for w in prog:
        x = I._unpack(I.ACT_FIELDS, w, I.ACT_BYTES)
        if x["op"] == I.OP_LOOP:
            tot += (I.loop_count(x) - 1) * (prev + I.branch_wait(x)) + I.branch_wait(x)
        else:
            d = I.dispatch_delay(x, {"t": T_HDR})
            tot += d
            prev = d
    return tot


def feed(emit=True):
    f = bytes([0x55] * 7 + [0xD5]) + FRAME
    if not emit:
        f += bytes.fromhex("deadbeef")
    return f + bytes([0x01])


def first_frame_cut(dump):
    """a copy of the dump up to the first frame's TP_IDL end (TD+ falling after a high of
    more than 4 half-bits): the frame alone, before the link pulse after it"""
    with open(dump, "rb") as fh:
        raw = fh.read()
    a = [(x >> 1) & 1 for x in raw]
    r = None
    for i in range(1, len(a)):
        if a[i] and not a[i - 1]:
            r = i
        elif not a[i] and a[i - 1] and r is not None and i - r > 4 * H:
            cut = dump + ".frame"
            with open(cut, "wb") as fh:
                fh.write(raw[:i + 20])
            return cut
    return dump


def frames(dump, first=False):
    """[bytes after the SFD] per decoded frame (NLPs and junk dropped); `first`: the first
    frame only (a must-fire's link pulse after it may carry a stray byte)"""
    out, bad_pair, err = MAN.decode(first_frame_cut(dump) if first else dump, H)
    return [bytes(f[1:]) for f in (out or []) if f], bad_pair, err


def fcs_ok(fr):
    if len(fr) < 64:
        return False
    data, fcs = fr[:-4], fr[-4:]
    return zlib.crc32(data) == int.from_bytes(fcs, "little") and \
        zlib.crc32(fr) == 0x2144DF1C


def frame_judge(dump, first=False):
    frs, bad_pair, err = frames(dump, first)
    p = []
    if err:
        return [err], frs
    if bad_pair:
        p.append("TD- is not TD+'s complement on %d cycles" % bad_pair)
    good = [f for f in frs if len(f) == 64 and f[:60] == FRAME]
    if not good:
        p.append("no frame carried the host's 60 bytes (decoded %s)"
                 % [f[:8].hex() for f in frs[:3]])
        return p, frs
    for n, f in enumerate(good[:2]):
        if not fcs_ok(f):
            p.append("frame %d: FCS %s, zlib.crc32 wants %08X" % (n, f[-4:].hex(), zlib.crc32(f[:-4])))
    return p, frs


def nonvacuity(fr):
    """one payload bit flipped must fail the FCS check"""
    bad = bytearray(fr)
    bad[20] ^= 0x04
    return not fcs_ok(bytes(bad))


def parse_eth(fr):
    return {"dest": fr[0:6].hex(":"), "src": fr[6:12].hex(":"), "type": fr[12:14].hex(),
            "len": len(fr)}


def line(dump):
    with open(dump, "rb") as fh:
        raw = fh.read()
    return [(x >> 1) & 1 for x in raw], [(x >> 2) & 1 for x in raw]


def nlp_judge(dump):
    a, b = line(dump)
    pulses, r = [], None
    for i in range(1, len(a)):
        if a[i] and not a[i - 1]:
            r = i
        elif not a[i] and a[i - 1] and r is not None:
            if i + 4 * H < len(a) and not any(a[i:i + 8 * H]) and (r < 4 * H or not any(a[r - 8 * H:r])):
                pulses.append((r, i - r))
            r = None
    p = []
    if len(pulses) < 2:
        return ["%d isolated link pulses, want >= 2" % len(pulses)], pulses
    for r, w in pulses:
        if not 5 <= w <= 7:
            p.append("an NLP %d cycles wide (100 ns = 6)" % w)
        if b[r]:
            p.append("TD- high during the NLP at %d" % r)
    gaps = [y[0] - x[0] for x, y in zip(pulses, pulses[1:])]
    if any(not 8e-3 * T.clock.hz() <= g <= 24e-3 * T.clock.hz() for g in gaps):
        p.append("NLP spacing %s cycles, want 8..24 ms (%d..%d)"
                 % (gaps, 8e-3 * T.clock.hz(), 24e-3 * T.clock.hz()))
    return p, pulses


def tpidl(dump, frame_bytes):
    """cycles from the last bit cell's end to TD+'s fall into idle, for the first frame"""
    a, _b = line(dump)
    e = [i for i in range(1, len(a)) if a[i] != a[i - 1]]
    for k in range(1, len(e)):
        if a[e[k]] == 0 and (k + 1 >= len(e) or e[k + 1] - e[k] > 40) and e[k] - e[k - 1] > 4 * H:
            last_bit = (frame_bytes[-1] >> 7) & 1
            end = e[k - 1] + H if last_bit else e[k - 1]
            return e[k] - end
    return None


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("10BASE-T TX -- NLPs + a frame with its CRC-32 computed ON CHIP (Track 0, tier 1)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0eth_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)
    for name, kw in (("ok", {}), ("noemit", {"emit": False}), ("nlpfast", {"period": 240000})):
        img = image(**kw)
        q = T.static_problems(img) + I.symgen_problems(img) + I.crc_problems(img)
        prog, _f = program(**kw)
        lc = loop_cycles(prog)
        want = kw.get("period", PERIOD)
        print("  static %-7s %s; %d words; loop %d cycles" % (name, "clean" if not q else "*** " + "; ".join(q[:2]),
                                                            len(prog), lc))
        probs += ["static %s: %s" % (name, x) for x in q]
        if lc != want:
            probs.append("static %s: the loop is %d cycles, want %d" % (name, lc, want))

    fd = os.path.join(tmp, "eth_feed.hex")
    with open(fd, "w", encoding="ascii") as fh:
        fh.write("\n".join("%02x" % b for b in feed()) + "\n")
    print("\n  pass arm: two 16 ms loops (%d cycles)" % (2 * PERIOD))
    img = T.write(GEN, tmp, "eth_ok.hex", image())
    dump = os.path.join(tmp, "eth_ok.bin")
    res = T.sim(vvp, img, 2 * PERIOD + 6000, ["+PEER=8", "+FN=%d" % len(feed()), "+FEEDHEX=%s" % fd],
                dump=dump)
    pr = T.common_problems(res)
    fp, frs = frame_judge(dump)
    pr += fp
    good = [f for f in frs if len(f) == 64 and f[:60] == FRAME]
    if good:
        f = good[0]
        print("    frame: %s, FCS %s (zlib.crc32 %08X), residue %08X"
              % (parse_eth(f), f[-4:].hex(), zlib.crc32(f[:-4]), zlib.crc32(f)))
        if not nonvacuity(f):
            pr.append("NON-VACUITY: a flipped payload bit still passes the FCS check")
        else:
            print("    non-vacuity: one payload bit flipped -> FCS check fails")
        tp = tpidl(dump, f)
        print("    TP_IDL: %s cycles after the last bit (250..375 ns = 15..22)" % tp)
        if tp is None or not 15 <= tp <= 22:
            pr.append("TP_IDL %s cycles, want 15..22" % tp)
    np_, pulses = nlp_judge(dump)
    print("    NLPs: %s" % [(r, w) for r, w in pulses[:3]])
    pr += np_
    for x in pr:
        print("    *** " + x)
    probs += pr

    print("\n  must-fires")
    mv = os.path.join(tmp, "t0_emithost.vvp")
    T.build(mv, ["M_CRC_EMIT_HOST"])
    md = os.path.join(tmp, "eth_emithost.bin")
    T.sim(mv, img, 12000, ["+PEER=8", "+FN=%d" % len(feed()), "+FEEDHEX=%s" % fd], dump=md)
    red, _f = frame_judge(md, first=True)
    print("    M_CRC_EMIT_HOST  %s" % (("RED: " + red[0]) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire M_CRC_EMIT_HOST survived")
    fd2 = os.path.join(tmp, "eth_feed_noemit.hex")
    with open(fd2, "w", encoding="ascii") as fh:
        fh.write("\n".join("%02x" % b for b in feed(emit=False)) + "\n")
    mi = T.write(GEN, tmp, "eth_noemit.hex", image(emit=False))
    md = os.path.join(tmp, "eth_noemit.bin")
    T.sim(vvp, mi, 12000, ["+PEER=8", "+FN=%d" % len(feed(emit=False)), "+FEEDHEX=%s" % fd2],
          dump=md)
    red, _f = frame_judge(md, first=True)
    print("    noemit           %s" % (("RED: " + red[0]) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire noemit survived")
    mi = T.write(GEN, tmp, "eth_nlpfast.hex", image(period=240000))
    md = os.path.join(tmp, "eth_nlpfast.bin")
    T.sim(vvp, mi, 2 * 240000 + 6000, ["+PEER=8", "+FN=%d" % len(feed()), "+FEEDHEX=%s" % fd],
          dump=md)
    red, _p = nlp_judge(md)
    print("    nlpfast          %s" % (("RED: " + red[0]) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire nlpfast survived")
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE 10baset: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
