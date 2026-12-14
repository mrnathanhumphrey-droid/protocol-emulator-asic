#!/usr/bin/env python3
"""v2 PIT item 2, step 1 (Wilson 11-06): the RPL EMITTER's unit check on
HAND-MADE results images -- the bytes are written field by field from the
layouts in src/project.v (pe_pit_s0 table, pe_pit_s12 records, the stage 3
record), not from the emitter's own decoder, so a decode slip is a mismatch.

Checks:
  1. three images against hand-written spec text, line for line;
  2. every image: parse(emit(img)) == claims(img) (the spec carries every claim);
  3. the real-time rates recover the record's 16.4 period exactly, every p16
     from 4.0 to 16384 cycles, at 60 MHz and 50 MHz, as Bd and as ns;
  4. the parser refuses bad specs (each named), and accepts a v2 pattern line.
                                                    token: GATE pit-emit: PASSED
"""
from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "model"))
import pit_emit as E                                              # noqa: E402
import clock                                                      # noqa: E402

HZ = int(clock.hz())   # the board clock, through the one reader (gate_clock_literals)


def img():
    return bytearray(136)


def table(b, ent):
    """ent: {wire: 7-bit entry} -- {code[2:0], partner[5:3], level[6]}"""
    word = 0
    for w, e in ent.items():
        word |= e << (7 * w)
    b[32:39] = word.to_bytes(7, "little")


def rec(b, w, cls, why=0, cond=0, wh=0, idle=0, p16=0, phase=0, score=0, n=0, frames=0, fb=0):
    o = 40 + 10 * w
    b[o + 0] = cls << 5 | why << 2 | cond << 1 | wh
    b[o + 1] = idle << 7 | ((p16 >> 16) & 7) << 4 | ((fb >> 9) & 0xF)
    b[o + 2], b[o + 3] = (p16 >> 8) & 0xFF, p16 & 0xFF
    b[o + 4] = ((fb >> 8) & 1) << 7 | ((phase >> 8) & 0x7F)
    b[o + 5] = phase & 0xFF
    b[o + 6], b[o + 7], b[o + 8], b[o + 9] = score, n, frames, fb & 0xFF


def s3(b, w, poly=None, width=16, refl=0, frame=0, init=None, xorout=None, multi=0, diffs=5, nmsg=20):
    b[120] = w | 1 << 3
    b[123] = nmsg
    if poly is None:
        return
    b[120] |= 1 << 4 | refl << 6
    b[121] = {8: 1, 16: 2, 32: 3}[width] | frame << 2
    b[122] = diffs
    b[124:128] = poly.to_bytes(4, "little")
    if init is not None:
        b[120] |= 1 << 5 | multi << 7
        b[128:132] = init.to_bytes(4, "little")
        b[132:136] = xorout.to_bytes(4, "little")


def uart_crc():
    b = img()
    rec(b, 0, E.C_ASYNC, cond=1, idle=1, p16=24 * 16, phase=7, score=250, n=200, frames=40, fb=10)
    s3(b, 0, poly=0x8005, refl=1, frame=3, init=0xFFFF, xorout=0x0000)
    return b


UART_CRC_TEXT = """\
-- PE PIT spec v1: the chip's claims only (results bytes 0..135)
spec sniff is
  captured at 60000000 Hz;
  wire uio0 : NRZ_ASYNC idle 1 rate 2500000.000 Bd frame 10 bits given all-wires-sniffed;
  crc on uio0 : width 16 refin refout poly 0x8005 frame 3 bytes init 0xFFFF xorout 0x0000 source catalogue "CRC-16/MODBUS" class 1;
end sniff;
"""


def uart_poly_only():
    b = img()
    rec(b, 5, E.C_ASYNC, cond=1, idle=1, p16=521 * 16 + 5, n=90, frames=12, fb=11)
    s3(b, 5, poly=0x04C11DB7, width=32, refl=1, frame=9)
    return b


def spi():
    b = img()
    table(b, {1: E.R_CLOCK, 2: E.R_SYNC | 1 << 3 | 0 << 6, 3: E.R_FRAME | 1 << 3})
    for w in (1, 2, 3):
        rec(b, w, E.C_ROLE)
    s3(b, 2, poly=0x1021, frame=4, init=0x0000, xorout=0x0000, multi=1)
    b[39] = 0x08
    return b


SPI_TEXT = """\
-- PE PIT spec v1: the chip's claims only (results bytes 0..135)
spec sniff is
  captured at 60000000 Hz;
  wire uio1 : role CLOCK;
  wire uio2 : role SYNC_DATA of uio1 change 0;
  wire uio3 : role FRAME of uio1;
  crc on uio2 : width 16 poly 0x1021 frame 4 bytes init 0x0000 xorout 0x0000 source catalogue "CRC-16/XMODEM" class multi;
end sniff;
"""


def spi_m3():
    """the descriptor (byte 3, Wilson 11-06): valid, CPOL known 1, sample rise,
    CS active low -> SPI mode 3"""
    b = bytearray(spi())
    b[3] = 0x80 | 0x40 | 0x20 | 0x10
    return b


SPI_M3_TEXT = SPI_TEXT.replace("  crc on uio2", "  bus on uio2 : spi mode 3 sample rise cs low order msb assumed;\n  crc on uio2")


def spi_nocpol():
    """CPOL not agreed: the mode is UNKNOWN, the rest still claimed"""
    b = bytearray(spi())
    b[3] = 0x80 | 0x08                     # sample fall, CS active HIGH, no CPOL
    return b


def i2c():
    b = img()
    table(b, {6: E.R_CLOCK_I2C, 7: E.R_SYNC_I2C | 6 << 3 | 1 << 6})
    rec(b, 6, E.C_ROLE)
    rec(b, 7, E.C_ROLE)
    s3(b, 7, poly=0x07, width=8, frame=5, init=0x00, xorout=0x00)
    b[3] = 0x90                            # the descriptor: valid, sample rise
    return b


def refused():
    b = img()
    table(b, {w: E.R_REFUSED | 3 << 3 for w in range(8)})
    for w in (2, 3):
        rec(b, w, E.C_UNK, why=6)
    return b


def no_cs():
    b = img()
    table(b, {0: E.R_CLOCK, 4: E.R_SYNC | 0 << 3 | 1 << 6})
    rec(b, 0, E.C_ROLE)
    rec(b, 4, E.C_ROLE)
    return b


NO_CS_TEXT = """\
-- PE PIT spec v1: the chip's claims only (results bytes 0..135)
spec sniff is
  captured at 60000000 Hz;
  wire uio0 : role CLOCK;
  wire uio4 : role SYNC_DATA of uio0 change 1;
  ? unknown crc -- no stage 3 record: a clocked bus with no frame wire;
end sniff;
"""


def mixed():
    """partial overrun; an ambiguous pair; a withheld UART (timing known); a
    Manchester wire; a stage-1 failure; a data-source CRC (no catalogue entry)."""
    b = img()
    b[2], b[28], b[29] = 0x80, 0x80 | 0x01, 0x2C
    table(b, {0: E.R_AMBIG | 1 << 3, 1: E.R_AMBIG | 0 << 3})
    rec(b, 0, E.C_ROLE)
    rec(b, 1, E.C_ROLE)
    rec(b, 2, E.C_UNK, why=7, wh=1, p16=33 * 16 + 3, n=120)
    rec(b, 3, E.C_MANCH, cond=1, p16=16 * 16, n=80)
    rec(b, 4, E.C_UNK, why=1, n=9)
    rec(b, 5, E.C_LEVEL, p16=0x7FFFF, n=30)
    rec(b, 6, E.C_ASYNC, cond=1, idle=0, p16=48 * 16 + 15, n=60, fb=9)
    s3(b, 6, poly=0x1D, width=8, frame=63, init=0x5A, xorout=0xC3)
    return b


def uart_refl_xorout():
    """a reflected CRC with an ASYMMETRIC xorout: the record's transmission-
    order 0xF0F0 is Rocksoft's 0x0F0F (CRC-16 poly 0x8005, refin / refout)"""
    b = img()
    rec(b, 1, E.C_ASYNC, cond=1, idle=1, p16=24 * 16, fb=10)
    s3(b, 1, poly=0x8005, refl=1, frame=4, init=0x1234, xorout=0xF0F0, multi=1)
    return b


REFL_TEXT = """-- PE PIT spec v1: the chip's claims only (results bytes 0..135)
spec sniff is
  captured at 60000000 Hz;
  wire uio1 : NRZ_ASYNC idle 1 rate 2500000.000 Bd frame 10 bits given all-wires-sniffed;
  crc on uio1 : width 16 refin refout poly 0x8005 frame 4 bytes init 0x1234 xorout 0x0F0F source data class multi;
end sniff;
"""


def clk_refused():
    """a clocked bus refused for its sample edge: no stage 3 record, reason 9"""
    b = img()
    table(b, {1: E.R_CLOCK, 2: E.R_SYNC | 1 << 3, 3: E.R_FRAME | 1 << 3})
    for w in (1, 2, 3):
        rec(b, w, E.C_ROLE)
    b[128] = 9
    return b


CLK_REFUSED_TEXT = """-- PE PIT spec v1: the chip's claims only (results bytes 0..135)
spec sniff is
  captured at 60000000 Hz;
  wire uio1 : role CLOCK;
  wire uio2 : role SYNC_DATA of uio1 change 0;
  wire uio3 : role FRAME of uio1;
  ? unknown crc -- no clean sample edge (data changes on both clock edges);
end sniff;
"""


def uart_one_len():
    """a polynomial but one frame length only: init / xorout UNKNOWN, reason 4"""
    b = img()
    rec(b, 0, E.C_ASYNC, cond=1, idle=1, p16=24 * 16, fb=10)
    s3(b, 0, poly=0x07, width=8, frame=3)
    b[128] = 4
    return b


def uart_nopoly():
    b = img()
    rec(b, 0, E.C_ASYNC, cond=1, idle=1, p16=10 * 16, fb=10)
    s3(b, 0, nmsg=7)
    b[128] = 3
    return b


# ---- v2.1: the width class (pe_pit_s12's (6, 0) escape) and the prescale (results byte 2, low nibble) ----
def pw(b, w, wh, l, w4, w5, w6, w7, w8, w9, v2=0, t16=0):
    """a width record field by field (src/project.v S_WR): b0 {6, 0, cond 1, wh}; b1 BIN {L, 0} /
    VAL {L, 000, V2, 0, Tmin[16], 0}; b2, b3 = 0 (the p16 slot: an old emitter says less)"""
    o = 40 + 10 * w
    b[o + 0] = 6 << 5 | 0 << 2 | 1 << 1 | wh
    b[o + 1] = l << 7 | (v2 << 3 | t16 << 1 if wh else 0)
    b[o + 2] = b[o + 3] = 0
    b[o + 4], b[o + 5], b[o + 6], b[o + 7], b[o + 8], b[o + 9] = w4, w5, w6, w7, w8, w9


def pw_bin():
    """DShot600-shaped: L 1, mu_lo16 600 (37.5 cycles), mu_hi16 1200 (75), misses 0"""
    b = img()
    pw(b, 0, 0, 1, 600 >> 8, 600 & 0xFF, 1200 >> 8, 1200 & 0xFF, 0, 0)
    return b


def pw_val_v2():
    """L 0, V2: width 126..918 cycles, min period 70000 (Tmin[16] set), the other level fixed"""
    b = img()
    pw(b, 2, 1, 0, 0, 126, 918 >> 8, 918 & 0xFF, (70000 >> 8) & 0xFF, 70000 & 0xFF, v2=1, t16=1)
    return b


def pw_s5():
    """prescale 5 (a tick = 32 cycles): every time is ticks x 32 -- a UART at p16 160 (10 ticks = 320
    cycles: 187500 Bd), and a servo-shaped PW_VAL V1 (319..598 ticks, period 6000 ticks)"""
    b = img()
    b[2] = 5
    rec(b, 0, E.C_ASYNC, cond=1, idle=1, p16=10 * 16, fb=10)
    s3(b, 0, nmsg=7)
    b[128] = 3
    pw(b, 1, 1, 1, 319 >> 8, 319 & 0xFF, 598 >> 8, 598 & 0xFF, 6000 >> 8, 6000 & 0xFF)
    return b


PW_BIN_TEXT = """-- PE PIT spec v1: the chip's claims only (results bytes 0..135)
spec sniff is
  captured at 60000000 Hz;
  wire uio0 : PULSE_WIDTH level 1 short 625.0000 ns long 1250.0000 ns misses 0 given all-wires-sniffed;
  ? unknown crc -- no stage 3 record: no UART wire and no clocked bus it could sample;
end sniff;
"""
PW_VAL_V2_TEXT = """-- PE PIT spec v1: the chip's claims only (results bytes 0..135)
spec sniff is
  captured at 60000000 Hz;
  wire uio2 : PULSE_VALUE level 0 width 2100.0000 ns to 15300.0000 ns min-period 1166666.6667 ns other-level fixed given all-wires-sniffed;
  ? unknown crc -- no stage 3 record: no UART wire and no clocked bus it could sample;
end sniff;
"""


IMAGES = {"uart_crc": uart_crc, "uart_poly_only": uart_poly_only, "spi": spi, "i2c": i2c,
          "refused": refused, "no_cs": no_cs, "mixed": mixed, "uart_nopoly": uart_nopoly,
          "uart_refl_xorout": uart_refl_xorout, "clk_refused": clk_refused,
          "uart_one_len": uart_one_len, "spi_m3": spi_m3, "spi_nocpol": spi_nocpol,
          "empty": img, "pw_bin": pw_bin, "pw_val_v2": pw_val_v2, "pw_s5": pw_s5}
TEXTS = {"uart_crc": UART_CRC_TEXT, "spi": SPI_TEXT, "no_cs": NO_CS_TEXT,
         "uart_refl_xorout": REFL_TEXT, "clk_refused": CLK_REFUSED_TEXT, "spi_m3": SPI_M3_TEXT,
         "pw_bin": PW_BIN_TEXT, "pw_val_v2": PW_VAL_V2_TEXT}

BAD = {
    "no end line": "spec sniff is\n  captured at 60000000 Hz;\n",
    "no clock": "spec sniff is\nend sniff;\n",
    "refin alone": "spec sniff is\n  captured at 60000000 Hz;\n"
                   "  crc on uio0 : width 8 refin poly 0x07 frame 3 bytes;\nend sniff;\n",
    "init without xorout": "spec sniff is\n  captured at 60000000 Hz;\n"
                           "  crc on uio0 : width 8 poly 0x07 frame 3 bytes init 0x00 source data class 1;\nend sniff;\n",
    "unknown with no reason": "spec sniff is\n  captured at 60000000 Hz;\n  ? unknown crc;\nend sniff;\n",
    "wire with no rate": "spec sniff is\n  captured at 60000000 Hz;\n  wire uio0 : NRZ_ASYNC idle 1;\nend sniff;\n",
    "bad wire name": "spec sniff is\n  captured at 60000000 Hz;\n  wire uio9 : role CLOCK;\nend sniff;\n",
    "provenance as a comment": "spec sniff is\n  captured at 60000000 Hz;\n"
                               "  crc on uio0 : width 8 poly 0x07 frame 3 bytes init 0x00 xorout 0x00; -- source data\nend sniff;\n",
    "bus without cs": "spec sniff is\n  captured at 60000000 Hz;\n"
                      "  bus on uio1 : spi mode 0 sample rise order msb assumed;\nend sniff;\n",
    "bus order as a comment": "spec sniff is\n  captured at 60000000 Hz;\n"
                              "  bus on uio1 : i2c sample rise; -- order msb\nend sniff;\n",
    "bad pattern": "spec sniff is\n  captured at 60000000 Hz;\n  pattern Frame(uio0) => Frame(uio0);\nend sniff;\n",
    "tick not a power of two": "spec sniff is\n  captured at 60000000 Hz;\n  tick 24 cycles;\nend sniff;\n",
    "pulse width without misses": "spec sniff is\n  captured at 60000000 Hz;\n"
                                  "  wire uio0 : PULSE_WIDTH level 1 short 625.0000 ns long 1250.0000 ns;\nend sniff;\n",
}
GOOD_PATTERN = ("spec sniff is\n  captured at 60000000 Hz;\n"
                "  pattern Frame(uio0) -> Frame(uio0) during (100 ns, 2000.5 ns);\n"
                "  pattern Start(uio1) || Start(uio2);\nend sniff;\n")


def main() -> int:
    probs = []
    print("PIT RPL EMITTER v1 -- hand-made results images (Wilson 11-06, item 2 step 1)")
    for name, mk in IMAGES.items():
        b = bytes(mk())
        cl = E.claims(b, HZ)
        text = E.render(cl)
        back = E.parse(text)
        ok = back == cl
        if not ok:
            probs.append("%s: parse(emit) != claims" % name)
        if name in TEXTS and text != TEXTS[name]:
            probs.append("%s: text differs from the hand-written spec" % name)
            for a, c in zip(text.splitlines(), TEXTS[name].splitlines()):
                if a != c:
                    print("    got  %s\n    want %s" % (a, c))
        print("  %-15s %2d lines  %s" % (name, text.count("\n"),
                                         "round-trips" if ok else "*** parse(emit) differs"))
    # v2.1: the prescale scales every time (the scaling's killer: unscaled, the UART reads 6 000 000 Bd)
    t5 = E.emit(bytes(pw_s5()), HZ)
    want5 = ["  tick 32 cycles;",
             "  wire uio0 : NRZ_ASYNC idle 1 rate 187500.000 Bd frame 10 bits given all-wires-sniffed;",
             "  wire uio1 : PULSE_VALUE level 1 width 170133.3333 ns to 318933.3333 ns period 3200000.0000 ns given all-wires-sniffed;"]
    miss5 = [ln for ln in want5 if ln not in t5.splitlines()]
    print("  prescale 5: %s" % ("every time x 32" if not miss5 else "*** missing %s" % miss5))
    if miss5:
        probs.append("pw_s5: times not scaled by the prescale: %s" % miss5)
    # an old emitter reads a width record's p16 slot (b1[6:4], b2, b3) and says "no timing" only if it is 0
    for name in ("pw_bin", "pw_val_v2", "pw_s5"):
        b = bytes(IMAGES[name]())
        for w in range(8):
            o = 40 + 10 * w
            if b[o] >> 2 == 6 << 3 and (b[o + 1] & 0x70 or b[o + 2] or b[o + 3]):
                probs.append("%s wire %d: a width record with a non-zero p16 slot" % (name, w))
    print("  width records: p16 slot 0 (an old emitter says unknown, never a rate)")
    print("  --- spec text, image `mixed`:")
    for ln in E.emit(bytes(mixed()), HZ).splitlines():
        print("    " + ln)
    nbad = 0
    for hz in (HZ, 50_000_000):  # clock-ok: the round trip must also hold at the v1 clock
        for p16 in range(4 * 16, 16384 * 16 + 1):
            if round(hz * 16.0 / float(E._bd(p16, hz))) != p16 or \
                    round(float(E._ns(p16, hz)) * 1e-9 * hz * 16.0) != p16:
                nbad += 1
    print("  rates: every p16 in 4..16384 cycles at 60 / 50 MHz recovered exactly, Bd and ns: %s"
          % ("yes" if not nbad else "*** %d miss" % nbad))
    if nbad:
        probs.append("rate precision: %d p16 values not recovered" % nbad)
    # an unknown reason code is refused, not printed as a guess
    try:
        b = bytearray(uart_nopoly())
        b[128] = 15
        E.claims(bytes(b), HZ)
        probs.append("emitter accepted reason code 15")
        print("  refuse %-24s *** accepted" % "reason code 15")
    except E.SpecError as e:
        print("  refuse %-24s ok (%s)" % ("reason code 15", e))
    print("  bus lines: %s" % [ln.strip() for n in ("spi_m3", "spi_nocpol", "i2c")
                               for ln in E.emit(bytes(IMAGES[n]()), HZ).splitlines() if "bus" in ln])
    print("  reason lines: %s" % [ln.strip() for n in ("uart_nopoly", "uart_one_len")
                                  for ln in E.emit(bytes(IMAGES[n]()), HZ).splitlines() if "?" in ln])
    for why, t in BAD.items():
        try:
            E.parse(t)
            probs.append("parser accepted a bad spec: %s" % why)
            print("  refuse %-24s *** accepted" % why)
        except E.SpecError as e:
            print("  refuse %-24s ok (%s)" % (why, e))
    try:
        pats = E.parse(GOOD_PATTERN)["patterns"]
        print("  v2 pattern lines parse with no new syntax: %d" % len(pats))
    except E.SpecError as e:
        probs.append("v2 pattern line refused: %s" % e)
    import pit_s0_golden as S0
    same = S0.frozen_model().CATALOGUE == E.CATALOGUE
    print("  the emitter's catalogue = the frozen golden's: %s" % ("yes" if same else "*** NO"))
    if not same:
        probs.append("CATALOGUE differs from the frozen golden's")
    for p in probs:
        print("  *** " + p)
    print("  GATE pit-emit: %s" % ("FAILED" if probs else "PASSED"))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
