"""run_mdio -- Track 0, tier 2: MDIO (IEEE 802.3 clause 22) -- a register write and two
reads -- on the chip as built, judged by an independent PHY peer (test/tb_t0.v PEER=4) and
by sigrok's `mdio` decoder (libsigrokdecode 0.5.3, the pinned version).

THE PROGRAM (lane 0, MSB first; MDC = uo_out[1], MDIO = uio[2]), one loop:
    LEVEL MDIO 1; 32 clocks of preamble                                       LOOP
    write: 32 host bits  01 01 00011 10000 10 BEEF  (PHY 3, register 16)     LOOP
    LEVEL MDIO 1; 30 clocks; read header: 16 host bits  11 01 10 00011 10000 LOOP x2
    read: 24 x (MDC 0, SHIFTIN MDIO, MDC 1): TA, 16 data bits, released      LOOP
    the same read of register 2 (the PHY ID); REARM
The host feeds 51 C2 BE EF D8 70 D8 62 (the two preamble ones before each read's ST are
in the feed, so every frame is whole bytes).

WHY LEVEL-DRIVEN MDC (docs/TRACK0_PLAN.md, Phase A): 802.3 22.3.4 lets the PHY change MDIO
0 ns after the MDC rise, and the self-clocked capture samples AT the chip's own rise (a
2-cycle hold requirement): a race. Every MDIO sample here is an unclocked SHIFTIN in the
MDC-low phase; it releases MDIO, which is the turnaround.

THE JUDGES
  PEER     the PHY answers only its own address after a full preamble, and keeps the
           written register; its MDIO lines record every frame it saw.
  HOST     per read: TA's second bit 0 (the PHY's), the data == the peer's register: 16 reads
           BEEF (written by this program: the register reads 0000 until the write lands --
           non-vacuity), 2 reads 0141.
  SIGROK   `mdio` over MDC / MDIO: the write and both reads, PHY 3, with those values.
MUST-FIRES
  wrongphy   the reads address PHY 4: nobody answers, MDIO stays pulled up (FFFF, TA 11)
  highsample the sample in the MDC-high phase: the race above
POSITIVE TOKEN: `GATE mdio: PASSED`.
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

GEN = "run_mdio"
MDC, MDIO = I.UO1, 2
D, W = 30, I.BR_W_MIN
PHY, REG_W, VAL, REG_ID, PHYID = 3, 16, 0xBEEF, 2, 0x0141
NSAMP = 24


def frame_bits(st, op, phy, reg, ta, data=None):
    bits = [int(c) for c in "{:02b}{:02b}{:05b}{:05b}".format(st, op, phy, reg)]
    if ta is not None:
        bits += [int(c) for c in "{:02b}".format(ta)]
    if data is not None:
        bits += [int(c) for c in "{:016b}".format(data)]
    return bits


def to_bytes(bits):
    assert len(bits) % 8 == 0
    return tuple(int("".join(map(str, bits[i:i + 8])), 2) for i in range(0, len(bits), 8))


def feed(read_phy=PHY):
    wr = frame_bits(1, 1, PHY, REG_W, 2, VAL)                       # 01 01 ... 10 data
    r16 = [1, 1] + frame_bits(1, 2, read_phy, REG_W, None)          # 2 preamble ones + header
    r2 = [1, 1] + frame_bits(1, 2, read_phy, REG_ID, None)
    return to_bytes(wr + r16 + r2)


FEED = feed()
NCYC = 46000


def program(variant="ok"):
    p = []

    def clocks(n, body):
        head = len(p)
        p.extend(body)
        p.append(I.act_loop(n, head, W))

    clk0 = I.act(I.OP_LEVEL, MDC, 0, D)
    clk1 = I.act(I.OP_LEVEL, MDC, 1, D)
    shift = I.act(I.OP_SHIFT, MDIO, 0, D, count=7)
    samp = I.act(I.OP_SHIFTIN, MDIO, 0, D, count=8)
    rd = [clk0, clk1, samp] if variant == "highsample" else [clk0, samp, clk1]
    p.append(I.act(I.OP_LEVEL, MDIO, 1, D))
    clocks(32, [clk0, clk1])                         # preamble
    clocks(32, [clk0, shift, clk1])                  # the write frame
    for _r in range(2):
        p.append(I.act(I.OP_LEVEL, MDIO, 1, D))
        clocks(30, [clk0, clk1])                     # preamble (+ 2 ones in the feed)
        clocks(16, [clk0, shift, clk1])              # ST OP PHYAD REGAD
        clocks(NSAMP, rd)                            # TA + data, MDIO released
    p.append(I.act(I.OP_REARM, 0, 1, D))
    return p


def image(variant="ok"):
    lane0 = (MDIO, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, I.ORDER_MSB)
    return T.image(program(variant), lane0, used={MDIO})


def reads(res):
    """[(ta, data)] per read: 24 samples, MSB-first lane (the first sample is bit 7)"""
    bits = []
    for b in T.rx_lane0(res):
        bits += [(b >> (7 - i)) & 1 for i in range(8)]
    out = []
    for i in range(0, len(bits) - NSAMP + 1, NSAMP):
        r = bits[i:i + NSAMP]
        out.append((tuple(r[0:2]), int("".join(map(str, r[2:18])), 2)))
    return out


def host_judge(res):
    r = reads(res)
    if len(r) < 4:
        return ["%d reads (want >= 4: two loops of two)" % len(r)]
    p = []
    for n, (ta, v) in enumerate(r[:4]):
        want = VAL if n % 2 == 0 else PHYID
        # TA's first bit is no one's: the SHIFTIN that releases MDIO samples it at the same
        # dispatch, so it reads the station's own last header bit (the engine cannot sample
        # a line it is still holding -- CE5's OW2); 802.3 gives it no value. TA's second bit
        # is the PHY's 0: that one is judged.
        if ta[1] != 0:
            p.append("read %d: TA's second bit %d, want the PHY's 0" % (n, ta[1]))
        if v != want:
            p.append("read %d: 0x%04X, want 0x%04X" % (n, v, want))
    return p


def sigrok_judge(dump):
    rc, lines = T.sigrok(dump, 2, "mdio:mdc=0:mdio=1", "mdio")
    if rc != 0:
        return ["sigrok-cli exited %d -- the foreign judge did not run: %s"
                % (rc, " | ".join(lines[:3]))], lines
    # sigrok's own per-frame summaries: "WRITE: BEEF PHYAD: 03 REGAD: 16", "READ: ..."
    txt = "\n".join(lines)
    p = []
    for op, v, reg in (("WRITE", VAL, REG_W), ("READ", VAL, REG_W), ("READ", PHYID, REG_ID)):
        n = len(re.findall(r"%s:\s+%04X\s+PHYAD:\s+%02d\s+REGAD:\s+%02d" % (op, v, PHY, reg),
                           txt, re.I))
        if n < 2:
            p.append("sigrok decoded %s %04X PHY %d reg %d %d time(s), want >= 2"
                     % (op, v, PHY, reg, n))
    return p, lines


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("MDIO clause 22 -- write, read back, read the PHY ID (Track 0, tier 2)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0mdio_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)

    print("\n  static: pe_isa's refusals + every delay >= D*")
    for v in ("ok", "highsample"):
        q = T.static_problems(image(v))
        print("    %-10s %s" % (v, "clean" if not q else "*** " + "; ".join(q[:3])))
        probs += ["static %s: %s" % (v, x) for x in q]
    print("    lane 0: %d words; MDC period %d cycles = %.0f kHz; feed %s"
          % (len(program()), 3 * D + W, T.clock.hz() / (3 * D + W) / 1e3,
             " ".join("%02X" % b for b in FEED)))

    print("\n  pass arm: the PHY at address %d" % PHY)
    img = T.write(GEN, tmp, "mdio_ok.hex", image())
    dump = os.path.join(tmp, "mdio_ok.bin")
    res = T.sim(vvp, img, NCYC, ["+PEER=4"], feed=FEED, dump=dump)
    pc = T.common_problems(res)
    hp = host_judge(res)
    seen = re.findall(r"^MDIO \d+ ([RW]) (\d+) (\d+) ([0-9a-f]{4})$", res["out"], re.M)
    print("    peer: %s" % ", ".join("%s phy %s reg %s %s" % s for s in seen[:4]))
    for n, (ta, v) in enumerate(reads(res)[:4]):
        print("    chip read %d: TA %s data 0x%04X" % (n, ta, v))
    pp = []
    if not seen or seen[0][0] != "W":
        pp.append("the PHY never saw the write first")
    sp, lines = sigrok_judge(dump)
    print("    sigrok mdio: %s" % " | ".join(
        l.split(":", 1)[1].strip() for l in lines
        if ":" in l and l.split(":", 1)[1].strip() not in ("0", "1"))[:300])
    for x in pc + hp + pp + sp:
        print("    *** " + x)
    if not (pc + hp + pp + sp):
        print("    write landed (16: 0000 -> BEEF), PHY ID 0141: chip == PHY == sigrok")
    probs += pc + hp + pp + sp

    print("\n  must-fires")
    for name, v, fd in (("wrongphy", "ok", feed(PHY + 1)), ("highsample", "highsample", FEED)):
        mi = T.write(GEN, tmp, "mdio_%s.hex" % name, image(v))
        mres = T.sim(vvp, mi, NCYC, ["+PEER=4"], feed=fd)
        red = host_judge(mres)
        print("    %-10s %s" % (name, ("RED: " + red[0]) if red else "*** SURVIVED"))
        if not red:
            probs.append("must-fire %s survived" % name)
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE mdio: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
