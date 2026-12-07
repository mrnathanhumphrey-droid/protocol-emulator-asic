"""run_jtag -- Track 0, tier 1: JTAG (IEEE 1149.1) -- read IDCODE -- on the chip as built,
judged by an independent TAP peer (test/tb_t0.v PEER=2) and by sigrok's `jtag` decoder
(libsigrokdecode 0.5.3, the pinned version).

THE PROGRAM (lane 0, one loop; header pin = TMS, clock pin = TCK, push-pull, LSB first):
    LEVEL TDI 1
    SHIFT TMS, self-clocked, 8 bits  <- host 5Fh   Test-Logic-Reset x5, Run-Test/Idle,
                                                   Select-DR, Capture-DR
    SHIFT TMS, self-clocked, 1 bit   <- host 00h   Shift-DR
    SHIFTIN TDO, self-clocked, 8 + 8 + 8 + 7 bits   (TMS held 0: Shift-DR)
    LEVEL TMS 1                                     (TCK high: the next rise exits)
    SHIFTIN TDO, self-clocked, 1 bit                the 32nd bit, into Exit1-DR
    SHIFT TMS, self-clocked, 2 bits  <- host 01h   Update-DR, Run-Test/Idle
    REARM
TCK = uo_out[1], TMS = uo_out[2], TDI = uo_out[3], TDO = uio[0]. 1149.1 samples TMS / TDI
on TCK rising and changes TDO on TCK falling: exactly the self-clocked order (data with
the clock low, then the rise), and the chip samples TDO at its own rise, D cycles after
the TAP changed it. After Test-Logic-Reset the IDCODE instruction is selected, so no IR
scan is needed.

THE JUDGES
  PEER     the TAP: a 16-state controller from the standard; TDO driven only in Shift-DR.
  HOST     the chip's 32 received bits == the peer's IDCODE, bit 0 == 1 (an IDCODE, not
           BYPASS's 0), the 7-bit and 1-bit pushes reassembled from the RX register.
  SIGROK   `jtag` over TDI / TDO / TCK / TMS: SHIFT-DR with the IDCODE on TDO.
MUST-FIRES (each must turn the judge red)
  short    the TMS walk one clock short (no Capture-DR -> Shift-DR bit): the chip's bits
           are one late, while sigrok still reads the IDCODE on the wire -- chip != sigrok
  bypass   the TAP's reset instruction is BYPASS (peer +BYPASS=1): the register reads 0,
           host and sigrok both red
POSITIVE TOKEN: `GATE jtag: PASSED`.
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

GEN = "run_jtag"
TCK, TMS, TDI, TDO = I.UO1, I.UO2, I.UO3, 0
D = 30
IDCODE = 0x4BA00477
FEED = (0x5F, 0x00, 0x01)
NCYC = 26000


def program(variant="ok"):
    p = [I.act(I.OP_LEVEL, TDI, 1, D),
         I.act_shift_clocked(TMS, D, 8)]
    if variant != "short":
        p.append(I.act_shift_clocked(TMS, D, 1))
    p += [I.act_shiftin_clocked(TDO, D, 8)] * 3
    p += [I.act_shiftin_clocked(TDO, D, 7),
          I.act(I.OP_LEVEL, TMS, 1, D),
          I.act_shiftin_clocked(TDO, D, 1),
          I.act_shift_clocked(TMS, D, 2),
          I.act(I.OP_REARM, 0, 1, D)]
    return p


def image(variant="ok"):
    lane0 = (TMS, TCK, 1, D, 0, 2 * D, 3 * D, I.ORDER_LSB)
    return T.image(program(variant), lane0, used={TDO})


def feed(variant="ok"):
    return (0x5F, 0x01) if variant == "short" else FEED


def ids(res):
    """each loop's 32 bits from its six pushes: three bytes, then a 7-bit push (the RX
    register shifts right, so 7 samples land in bits 7..1) and a 1-bit push (bit 7)"""
    rx = T.rx_lane0(res)
    out = []
    for i in range(0, len(rx) - 4, 5):
        b0, b1, b2, b3, b4 = rx[i:i + 5]
        v = b0 | b1 << 8 | b2 << 16 | (b3 >> 1) << 24 | (b4 >> 7) << 31
        out.append(v)
    return out


def host_judge(res):
    v = ids(res)
    p = []
    if len(v) < 2:
        return ["%d complete IDCODE reads (want >= 2: both loops)" % len(v)]
    for n, x in enumerate(v[:2]):
        if not x & 1:
            p.append("read %d: bit 0 is 0 (BYPASS reads 0; an IDCODE's bit 0 is 1)" % n)
        if x != IDCODE:
            p.append("read %d: 0x%08X, want the TAP's IDCODE 0x%08X" % (n, x, IDCODE))
    return p


def sigrok_judge(dump):
    rc, lines = T.sigrok(dump, 4, "jtag:tck=0:tms=1:tdi=2:tdo=3", "jtag")
    if rc != 0:
        return ["sigrok-cli exited %d -- the foreign judge did not run: %s"
                % (rc, " | ".join(lines[:3]))], lines
    want = "0x%08x" % IDCODE
    hits = [l for l in lines if "TDO" in l.upper() and want in l.lower()]
    if len(hits) < 2:
        return ["sigrok decoded TDO = %s %d time(s), want >= 2" % (want, len(hits))], lines
    return [], lines


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("JTAG IDCODE -- a TAP walk and a 32-bit DR read on the chip as built (Track 0, tier 1)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0jtag_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)

    print("\n  static: pe_isa's refusals + every delay >= D*")
    for v in ("ok", "short"):
        q = T.static_problems(image(v))
        print("    %-6s %s" % (v, "clean" if not q else "*** " + "; ".join(q[:3])))
        probs += ["static %s: %s" % (v, x) for x in q]
    print("    lane 0: %d words, TCK period %d cycles = %.0f kHz"
          % (len(program()), 2 * D, T.clock.hz() / (2 * D) / 1e3))

    print("\n  pass arm: the TAP peer, the host feed 5F 00 01")
    img = T.write(GEN, tmp, "jtag_ok.hex", image())
    dump = os.path.join(tmp, "jtag_ok.bin")
    res = T.sim(vvp, img, NCYC, ["+PEER=2"], feed=FEED, dump=dump)
    pc = T.common_problems(res)
    hp = host_judge(res)
    caps = re.findall(r"^JTAGCAP \d+ (\d)$", res["out"], re.M)
    print("    peer: Capture-DR %d time(s), IDCODE selected in %d" % (len(caps), caps.count("1")))
    print("    chip: %s" % ", ".join("0x%08X" % x for x in ids(res)[:3]))
    pp = [] if caps.count("1") >= 2 else ["the TAP captured IDCODE %d time(s), want >= 2"
                                          % caps.count("1")]
    sp, lines = sigrok_judge(dump)
    shown = [l for l in lines if "0x%08x" % IDCODE in l.lower()][:2]
    print("    sigrok jtag: %s" % (" | ".join(shown) if shown else "-"))
    for x in pc + hp + pp + sp:
        print("    *** " + x)
    if not (pc + hp + pp + sp):
        print("    two IDCODE reads: chip == TAP == sigrok")
    probs += pc + hp + pp + sp

    print("\n  must-fires (each must turn a judge red)")
    for name, v, plus in (("short", "short", ["+PEER=2"]),
                          ("bypass", "ok", ["+PEER=2", "+BYPASS=1"])):
        mi = T.write(GEN, tmp, "jtag_%s.hex" % name, image(v))
        md = os.path.join(tmp, "jtag_%s.bin" % name)
        mres = T.sim(vvp, mi, NCYC, plus, feed=feed(v), dump=md)
        red = host_judge(mres)
        sred, _l = sigrok_judge(md)
        sg = ("RED" if sred else
              "reads the IDCODE on the wire, so chip != sigrok" if name == "short"
              else "*** SURVIVED")
        print("    %-7s host: %s; sigrok: %s" % (name, ("RED: " + red[0]) if red else "*** SURVIVED", sg))
        if not red:
            probs.append("must-fire %s survived the host judge" % name)
        # `short` is the CHIP's error (the wire is a valid scan, sigrok still reads the
        # IDCODE: it is the chip-vs-sigrok disagreement that is red); `bypass` is the WIRE's,
        # so sigrok must go red too
        if name == "bypass" and not sred:
            probs.append("must-fire %s survived sigrok" % name)
        if name == "short" and not sred and ids(mres)[:1] == [IDCODE]:
            probs.append("must-fire short: chip and sigrok agree")
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE jtag: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
