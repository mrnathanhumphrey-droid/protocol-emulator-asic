"""run_spimodes -- Track 0, tier 2: SPI master, ALL FOUR MODES certified in one gate, on the
chip as built: the same READ JEDEC ID transaction (CS, 9Fh, three bytes in) against an
independent SPI target in each mode (test/tb_t0.v PEER=5, +SMODE), every mode judged by
sigrok's `spi` + `spiflash` with that mode's CPOL / CPHA.

HOW EACH MODE IS EXPRESSED (docs/HOST_INTERFACE.md, `CLK_INV`): the self-clocked order is
data with the clock low, then the clock high -- modes 0 and 3. Mode 0 parks SCK low before
each select; mode 3 parks it HIGH before each select (the transaction's last word, a
self-clocked SHIFTIN, leaves SCK low, so it must be raised: one LEVEL word). The header's
CLK_INV inverts the `uo_out` clock pin: the mode-3 program becomes mode 1, the mode-0
program mode 2. One program per CPHA, one header bit per CPOL.

THE JUDGES, PER MODE
  MODE     off the dump: SCK's level at every CS fall == the mode's CPOL (the mode is
           measured, not assumed).
  HOST     each transaction's three bytes == the target's ID (EF 40 18).
  SIGROK   `spi` (cpol, cpha of the mode) + `spiflash`: RDID with the same three bytes.
NON-VACUITY  each mode's dump decoded by sigrok under the OPPOSITE CPHA must NOT yield the ID.
MUST-FIRES
  mismatch   the chip's mode-0 program against a mode-1 target: no answer (FF FF FF)
  noinv      the mode-1 target with the header's CLK_INV cleared (the chip runs mode 3)
  nopark     mode 3 without the park-high word: the MODE judge reads CPOL 0 at the later
             CS falls (the target happens to read the bytes anyway -- only the mode check
             sees it, which is why it exists)
POSITIVE TOKEN: `GATE spimodes: PASSED`.
"""
from __future__ import annotations

import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import pe_isa as I                      # noqa: E402
import t0_common as T                   # noqa: E402
import run_spiflash as F                # noqa: E402  (the transaction's judges)
from toolchain import banner            # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

GEN = "run_spimodes"
SCK, MOSI, CS, MISO = F.SCK, F.MOSI, F.CS, F.MISO
D = F.D
NCYC = F.NCYC


def program(cpha_park, park=True):
    """`cpha_park`: True = the mode-0/2 program (SCK parked low before CS falls), False =
    the mode-3/1 program (SCK parked HIGH before CS falls). Both park: the transaction ends
    on a self-clocked SHIFTIN, which leaves SCK LOW (its trailing collect phase -- the same
    fact run_ckack's repeated START is built on), so without the park every mode-3
    transaction after the first would start with SCK low (measured 12-06: CPOL read 0)."""
    p = [I.act(I.OP_LEVEL, SCK, 0 if cpha_park else 1, D)] if park else []
    p += [I.act(I.OP_LEVEL, CS, 0, D), I.act_shift_clocked(MOSI, D, 8)]
    p += [I.act_shiftin_clocked(MISO, D, 8)] * 3
    p += [I.act(I.OP_LEVEL, CS, 1, D), I.act(I.OP_REARM, 0, 1, D)]
    return p


def image(mode, inv=None, park=True):
    """mode 0 / 2: the park-low program; 1 / 3: the park-high one; CLK_INV for 1 and 2"""
    inv = mode in (1, 2) if inv is None else inv
    lane0 = (MOSI, SCK, 1, D, I.FLAG_CLK_INV if inv else 0, 2 * D, 3 * D, I.ORDER_MSB)
    return T.image(program(mode in (0, 2), park), lane0, used={MISO})


def cs_fall_sck(dump):
    """SCK's level at every CS fall in the dump (bit0 SCK, bit3 CS)"""
    with open(dump, "rb") as fh:
        raw = fh.read()
    out, prev = [], None
    for b in raw:
        cs = (b >> 3) & 1
        if prev == 1 and cs == 0:
            out.append(b & 1)
        prev = cs
    return out


def sigrok_ids(dump, mode):
    rc, lines = T.sigrok(dump, 4, "spi:clk=0:mosi=1:miso=2:cs=3:cpol=%d:cpha=%d,spiflash"
                         % (mode >> 1, mode & 1), "spiflash")
    found, cur = [], None
    for l in lines:
        t = l.split(":", 1)[1].strip() if ":" in l else ""
        if t.startswith("Command: Read identification"):
            cur = []
            continue
        if cur is not None and (t.startswith("Manufacturer ID:") or t.startswith("Memory type:")
                                or t.startswith("Device ID:")):
            cur.append(int(t.rsplit("0x", 1)[1], 16))
            if len(cur) == 3:
                found.append(tuple(cur))
                cur = None
    return rc, found, lines


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("SPI MODES 0-3 -- one transaction, four modes, each certified by sigrok (Track 0, tier 2)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0spim_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)

    for mode in range(4):
        q = T.static_problems(image(mode))
        probs += ["static mode %d: %s" % (mode, x) for x in q]
    print("\n  static: four images %s" % ("clean" if not probs else "*** " + "; ".join(probs[:3])))

    for mode in range(4):
        img = T.write(GEN, tmp, "spimodes_m%d.hex" % mode, image(mode))
        dump = os.path.join(tmp, "spimodes_m%d.bin" % mode)
        res = T.sim(vvp, img, NCYC, ["+PEER=5", "+SMODE=%d" % mode], feed=(F.CMD,), dump=dump)
        pr = T.common_problems(res) + F.host_judge(res)
        lv = cs_fall_sck(dump)
        if not lv or any(x != mode >> 1 for x in lv):
            pr.append("SCK at CS fall %s, want CPOL %d every time" % (lv[:4], mode >> 1))
        rc, sids, lines = sigrok_ids(dump, mode)
        if rc != 0:
            pr.append("sigrok-cli exited %d: %s" % (rc, " | ".join(lines[:2])))
        elif len(sids) < 3 or any(x != F.JEDEC for x in sids[:3]):
            pr.append("sigrok (cpol %d cpha %d) decoded %s" % (mode >> 1, mode & 1, sids[:3]))
        rc2, wrong, _l = sigrok_ids(dump, mode ^ 1)
        if rc2 == 0 and any(x == F.JEDEC for x in wrong):
            pr.append("non-vacuity: sigrok at the WRONG CPHA still decoded the ID")
        print("\n  mode %d (CPOL %d CPHA %d%s): chip %s; SCK at CS fall %s; sigrok %d RDID; "
              "wrong-CPHA decode %s"
              % (mode, mode >> 1, mode & 1, ", CLK_INV" if mode in (1, 2) else "",
                 " ".join("%02X" % b for b in (F.ids(res)[:1] or [()])[0]), sorted(set(lv)),
                 len(sids), "none" if not any(x == F.JEDEC for x in wrong) else "*** the ID"))
        for x in pr:
            print("    *** " + x)
        probs += ["mode %d: %s" % (mode, x) for x in pr]

    print("\n  must-fires")
    for name, img_mode, inv, peer_mode in (("mismatch", 0, None, 1), ("noinv", 1, False, 1)):
        mi = T.write(GEN, tmp, "spimodes_%s.hex" % name, image(img_mode, inv))
        mres = T.sim(vvp, mi, NCYC, ["+PEER=5", "+SMODE=%d" % peer_mode], feed=(F.CMD,))
        red = F.host_judge(mres)
        print("    %-9s %s" % (name, ("RED: " + red[0]) if red else "*** SURVIVED"))
        if not red:
            probs.append("must-fire %s survived" % name)
    mi = T.write(GEN, tmp, "spimodes_nopark.hex", image(3, park=False))
    md = os.path.join(tmp, "spimodes_nopark.bin")
    T.sim(vvp, mi, NCYC, ["+PEER=5", "+SMODE=3"], feed=(F.CMD,), dump=md)
    lv = cs_fall_sck(md)
    red = bool(lv) and any(x != 1 for x in lv)
    print("    %-9s %s" % ("nopark", ("RED: SCK at CS fall %s, want 1" % lv[:4]) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire nopark survived")
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE spimodes: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
