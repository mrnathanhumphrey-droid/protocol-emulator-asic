"""run_spiflash -- Track 0, tier 2: SPI NOR flash, READ JEDEC ID (9Fh) -- the command an
FPGA configuration flash is identified by -- on the chip as built, judged by an
independent flash peer (test/tb_t0.v PEER=5, mode 0) and by sigrok's `spi` + `spiflash`
decoders (libsigrokdecode 0.5.3, the pinned version).

THE PROGRAM (lane 0: header pin = MOSI, clock pin = SCK, push-pull, MSB first):
    LEVEL SCK 0 ; LEVEL CS 0                         mode 0: SCK parked low before select
    SHIFT MOSI, self-clocked, 8 bits  <- host 9Fh
    SHIFTIN MISO, self-clocked, 8 bits  x 3          manufacturer, type, capacity
    LEVEL CS 1 ; REARM
SCK = uo_out[1], MOSI = uo_out[2], CS = uo_out[3], MISO = uio[0]; SCK 1 MHz (d = 30). The
flash changes MISO on SCK falling; the chip samples it at its own rise, d cycles later.

THE JUDGES
  PEER     the flash answers 9Fh only (any other command: MISO stays released).
  HOST     each transaction's three bytes == the peer's ID (EF 40 18, a W25Q128-class part),
           not FF FF FF (an absent part reads the pull-up: non-vacuity).
  SIGROK   `spi` stacked with `spiflash`: the 9Fh command and the same three ID bytes.
MUST-FIRES
  wrongcmd             the host sends 9Dh: the flash never answers (FF FF FF)
  M_CKRX_HEADER_PIN    (RTL mutant, an `ifdef` already in src/: silicon fix #3a's old form,
                       the clocked receive sampling the HEADER pin, MOSI): the chip reads the
                       wrong pin while sigrok still decodes the ID -- chip != sigrok
POSITIVE TOKEN: `GATE spiflash: PASSED`.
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

GEN = "run_spiflash"
SCK, MOSI, CS, MISO = I.UO1, I.UO2, I.UO3, 0
D = 30
JEDEC = (0xEF, 0x40, 0x18)
CMD = 0x9F
NCYC = 9000


def program():
    return [I.act(I.OP_LEVEL, SCK, 0, D), I.act(I.OP_LEVEL, CS, 0, D),
            I.act_shift_clocked(MOSI, D, 8)] + \
           [I.act_shiftin_clocked(MISO, D, 8)] * 3 + \
           [I.act(I.OP_LEVEL, CS, 1, D), I.act(I.OP_REARM, 0, 1, D)]


def image():
    lane0 = (MOSI, SCK, 1, D, 0, 2 * D, 3 * D, I.ORDER_MSB)
    return T.image(program(), lane0, used={MISO})


def ids(res):
    rx = T.rx_lane0(res)
    return [tuple(rx[i:i + 3]) for i in range(0, len(rx) - 2, 3)]


def host_judge(res):
    v = ids(res)
    if len(v) < 3:
        return ["%d complete ID reads (want >= 3)" % len(v)]
    p = []
    for n, x in enumerate(v[:3]):
        if x == (0xFF, 0xFF, 0xFF):
            p.append("read %d: FF FF FF -- the pull-up, no part answered" % n)
        elif x != JEDEC:
            p.append("read %d: %s, want the flash's %s" % (n, " ".join("%02X" % b for b in x),
                                                         " ".join("%02X" % b for b in JEDEC)))
    return p


def sigrok_ids(dump):
    """(rc, [id tuple], lines): sigrok's spiflash decode of each READ JEDEC ID"""
    rc, lines = T.sigrok(dump, 4, "spi:clk=0:mosi=1:miso=2:cs=3:cpol=0:cpha=0,spiflash",
                         "spiflash")
    # its RDID annotations, one per line: "Manufacturer ID: 0xef", "Memory type: 0x40",
    # "Device ID: 0x18"; a triple counts only when all three follow a "Command: Read
    # identification (RDID)"
    found, cur = [], None
    for l in lines:
        t = l.split(":", 1)[1].strip() if ":" in l else ""
        if t.startswith("Command: Read identification"):
            cur = []
            continue
        m = re.match(r"(Manufacturer ID|Memory type|Device ID):\s*0x([0-9a-f]{2})$", t, re.I)
        if m and cur is not None:
            cur.append(int(m.group(2), 16))
            if len(cur) == 3:
                found.append(tuple(cur))
                cur = None
    return rc, found, lines


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("SPI NOR flash READ JEDEC ID (9Fh) on the chip as built (Track 0, tier 2)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0spif_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)

    print("\n  static: pe_isa's refusals + every delay >= D*")
    q = T.static_problems(image())
    print("    %s" % ("clean" if not q else "*** " + "; ".join(q[:3])))
    probs += ["static: %s" % x for x in q]
    print("    lane 0: %d words; SCK %.0f kHz, mode 0" % (len(program()), T.clock.hz() / (2 * D) / 1e3))

    print("\n  pass arm: the flash peer (mode 0), the host feed 9F")
    img = T.write(GEN, tmp, "spiflash_ok.hex", image())
    dump = os.path.join(tmp, "spiflash_ok.bin")
    res = T.sim(vvp, img, NCYC, ["+PEER=5", "+SMODE=0"], feed=(CMD,), dump=dump)
    pc = T.common_problems(res)
    hp = host_judge(res)
    cmds = re.findall(r"^SPICMD \d+ ([0-9a-f]{2})$", res["out"], re.M)
    print("    peer: commands %s" % " ".join(cmds[:4]))
    print("    chip: %s" % ", ".join(" ".join("%02X" % b for b in x) for x in ids(res)[:3]))
    rc, sids, lines = sigrok_ids(dump)
    print("    sigrok spiflash: %s" % " | ".join(l.split(":", 1)[1].strip() for l in lines[:3]))
    sp = []
    if rc != 0:
        sp.append("sigrok-cli exited %d -- the foreign judge did not run: %s" % (rc, " | ".join(lines[:3])))
    elif len(sids) < 3 or any(x != JEDEC for x in sids[:3]):
        sp.append("sigrok's READ JEDEC ID decodes %s, want >= 3 of %s" % (sids[:3], JEDEC))
    pp = [] if cmds[:3] == ["9f"] * 3 else ["the flash saw commands %s" % cmds[:3]]
    for x in pc + hp + sp + pp:
        print("    *** " + x)
    if not (pc + hp + sp + pp):
        print("    every transaction: chip == flash == sigrok (EF 40 18)")
    probs += pc + hp + sp + pp

    print("\n  must-fires")
    mi = T.write(GEN, tmp, "spiflash_wrongcmd.hex", image())
    mres = T.sim(vvp, mi, NCYC, ["+PEER=5", "+SMODE=0"], feed=(0x9D,))
    red = host_judge(mres)
    print("    wrongcmd           %s" % (("RED: " + red[0]) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire wrongcmd survived")
    mv = os.path.join(tmp, "t0_hdrpin.vvp")
    T.build(mv, ["M_CKRX_HEADER_PIN"])
    md = os.path.join(tmp, "spiflash_hdrpin.bin")
    mres = T.sim(mv, img, NCYC, ["+PEER=5", "+SMODE=0"], feed=(CMD,), dump=md)
    red = host_judge(mres)
    _rc, msids, _l = sigrok_ids(md)
    agree = bool(msids) and msids[:1] == [JEDEC]
    print("    M_CKRX_HEADER_PIN  %s; sigrok still reads %s"
          % (("RED: " + red[0]) if red else "*** SURVIVED", msids[:1]))
    if not red:
        probs.append("must-fire M_CKRX_HEADER_PIN survived")
    if not agree:
        probs.append("M_CKRX_HEADER_PIN: sigrok should still read the ID on the wire (the defect "
                     "is the chip's), got %s" % msids[:1])
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE spiflash: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
