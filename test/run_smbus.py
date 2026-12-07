"""run_smbus -- Track 0, tier 2: SMBus / PMBus with PEC, the PEC GENERATED and CHECKED ON CHIP
by the CRC unit (opcode 15, docs/CRC_DESIGN.md): a PMBus WRITE WORD (VOUT_COMMAND 21h) whose
PEC the chip emits, and a READ WORD (READ_VOUT 8Bh, repeated START) whose PEC the chip checks
(CRC CHECK + BRANCH_BIT on virtual pin 13, CRC_OK) -- against an independent SMBus device
(test/tb_t0.v PEER=9, its own CRC-8), judged by sigrok's `i2c` and an independent CRC-8.

THE PROGRAM (lane 0: SDA = uio[2], SCL = uio[1], open-drain, MSB first, d = 302 cycles: SMBus
100 kHz; the lane owns the CRC unit: CRC-8, poly 07h, MSB-first, init 0, no xorout):
  CRC POLY_LO, POLY_HI
  write  CRC START ; START ; SHIFT 80h ; [PAUSE] SHIFTIN ack [RESUME] ; SHIFT 21h ; ack ;
         SHIFT CDh ; ack ; SHIFT 0Ch ; [PAUSE] ack ; CRC EMIT 1 ; SHIFT (the PEC) ; ack ; STOP
  read   CRC START ; START ; SHIFT 80h ; ack ; SHIFT 8Bh ; [PAUSE] ack ;
         Sr, guarded (SDA 1, SCL 1, the two-pin LEVEL ARM SDA + SCL high, a d no-op, START) ;
         [RESUME] SHIFT 81h ; ack ; SHIFTIN low ; [PAUSE] SHIFT ACK [RESUME] ; SHIFTIN high ;
         [PAUSE] SHIFT ACK ; CRC CHECK 1 ; SHIFTIN (the PEC, compared) ; SHIFT NACK ; STOP ;
         BRANCH_BIT VPIN 13 (CRC_OK) == 1 -> on ; else LEVEL uo_out[3] 0 (the verdict pin:
         it idles high after the load, and an open-drain lane's LEVEL can only pull it low,
         so a caught PEC leaves it low for the rest of the run -- a sticky flag)
  REARM
Every I2C ACK slot / master ACK is a 1-bit word, bracketed by CRC PAUSE / RESUME so the unit
folds whole bytes only: the addresses (the repeated START's too), the command, the data.
The guarded Sr is the same two words as model/pe_proto.sr_guard (a1/pitarea 4b6132a), built
here from pe_isa's encoders (act_arm2 + a PIN_NONE no-op) because this image is assembled from
pe_isa words, not pe_asm tuples; the helper was not merged.

⛔ TOOLCHAIN NOTE (measured 12-06): pe_isa.crc_problems refuses every non-byte word on the
CRC owner lane (design decision 7, "byte words must carry 8 bits"), PAUSED or not -- so it
refuses this image's ACK slots. The RTL folds a word's byte only while accumulation is on
(`crc_fold = crc_acc & ...`, src/pe_engine.v), and this gate MEASURES that the bracketed image
computes and checks the right PEC. The refusal is reported here and to agent 1; the gate runs
crc_problems and requires that its ONLY complaints are those 1-bit words.

THE JUDGES
  DEVICE   it ACKs the write's PEC only if it equals its own CRC-8 (NACKs otherwise) and
           sends its PEC after the read word.
  SIGROK   `i2c`: both transactions byte for byte (the write's PEC byte, the read's
           Sr + 81h + CC 0C + PEC + NACK).
  CRC-8    an independent bitwise CRC-8 here (SMBus: every byte from the address, the
           repeated START's address included): the write's PEC on the wire == it, the read's
           PEC on the wire == it.
  CHIP     the read's PEC checked on chip: the verdict pin (uo_out[3]) stays HIGH.
NON-VACUITY  the device sends an inverted PEC (+BADPEC=1): the chip's check must catch it --
           the verdict pin goes LOW.
MUST-FIRES
  M_CRC_CHECK_ALWAYS_OK (RTL mutant, a1/crc) with the bad PEC: the verdict pin stays high (red)
  noemit   the write's PEC from the host (00h) instead of the CRC: the device NACKs it (red)
POSITIVE TOKEN: `GATE smbus: PASSED`.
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
import make_smoke_image as M            # noqa: E402
import run_i2cread as R2                # noqa: E402  (UM10204 timing judge, sigrok i2c parse)
from toolchain import banner            # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

GEN = "run_smbus"
SDA, SCL, VERDICT = 2, 1, I.UO3
D = M.D_SM_SHIPPABLE
ADDR = 0x40
VOUT_CMD, READ_VOUT = 0x21, 0x8B
WORD_W, WORD_R = 0x0CCD, 0x0CCC
NCYC = 170000


def crc8(data):
    """SMBus PEC, bitwise: x^8 + x^2 + x + 1, MSB first, init 0 (written here, not shared)"""
    c = 0
    for b in data:
        c ^= b
        for _ in range(8):
            c = ((c << 1) ^ 0x07) & 0xFF if c & 0x80 else (c << 1) & 0xFF
    return c


PEC_W = crc8([ADDR << 1, VOUT_CMD, WORD_W & 0xFF, WORD_W >> 8])
PEC_R = crc8([ADDR << 1, READ_VOUT, (ADDR << 1) | 1, WORD_R & 0xFF, WORD_R >> 8])


def program(emit=True):
    a = lambda op, pin, lvl, d=D: I.act(op, pin, lvl, d)
    tx = lambda: I.act_shift_clocked(SDA, D, 8)
    ack_in = lambda: I.act_shiftin_clocked(SDA, D, 1)
    rx = lambda: I.act_shiftin_clocked(SDA, D, 8)
    tx1 = lambda: I.act_shift_clocked(SDA, D, 1)
    # ⛔ MEASURED 12-06: a word after a clocked SHIFTIN is what times SCL's HIGH (the receive
    # retires at its collect, just after the observed rise); with PAUSE / RESUME at 20 cycles
    # SCL was high 44 cycles (733 ns < t_HIGH 4.0 us, the UM10204 judge red). Every CRC CTRL
    # word here carries the lane's d, as the clocked words do
    pause = lambda: I.act_crc_ctrl(I.CRC_PAUSE, D)
    resume = lambda: I.act_crc_ctrl(I.CRC_RESUME, D)
    cfg = lambda: I.act_crc_start(0x07, 8, False, False, False, 20)
    p = [I.act_crc_poly_lo(0x07, 20), I.act_crc_poly_hi(0x07, 20)]
    # the write word with PEC
    p += [cfg(), a(I.OP_START, SDA, 0), tx(), pause(), ack_in(), resume(), tx(), pause(),
          ack_in(), resume(), tx(), pause(), ack_in(), resume(), tx(), pause(), ack_in()]
    if emit:
        p.append(I.act_crc_ctrl(I.CRC_EMIT, D, 1))
    p += [tx(), ack_in(),
          a(I.OP_LEVEL, SCL, 0), a(I.OP_LEVEL, SDA, 0), a(I.OP_LEVEL, SCL, 1), a(I.OP_STOP, SDA, 1)]
    # the read word with PEC
    p += [cfg(), a(I.OP_START, SDA, 0), tx(), pause(), ack_in(), resume(), tx(), pause(), ack_in(),
          a(I.OP_LEVEL, SDA, 1), a(I.OP_LEVEL, SCL, 1), I.act_arm2(SDA, SCL, 1, 0),
          a(I.OP_LEVEL, I.PIN_NONE, 0), a(I.OP_START, SDA, 0),
          resume(), tx(), pause(), ack_in(), resume(), rx(), pause(), tx1(), resume(), rx(),
          pause(), tx1(), I.act_crc_ctrl(I.CRC_CHECK, D, 1), rx(), tx1(),
          a(I.OP_LEVEL, SCL, 0), a(I.OP_LEVEL, SDA, 0), a(I.OP_LEVEL, SCL, 1), a(I.OP_STOP, SDA, 1)]
    ok_target = len(p) + 2
    p += [I.act_branch_bit(I.VPIN_CRC_OK, 1, ok_target, I.BR_W_MIN),
          a(I.OP_LEVEL, VERDICT, 0, 40),
          a(I.OP_REARM, 0, 1, 2 * D)]
    return p


def image(emit=True):
    ds, dt = I.d_fields(D)
    lane0 = (SDA, SCL, 0, D, 0, ds, dt, I.ORDER_MSB)
    return T.image(program(emit), lane0, used={SDA, SCL})


def feed(emit=True):
    w = [ADDR << 1, VOUT_CMD, WORD_W & 0xFF, WORD_W >> 8] + ([] if emit else [0x00])
    r = [ADDR << 1, READ_VOUT, (ADDR << 1) | 1, 0x00, 0x00, 0xFF]   # ACK, ACK, NACK
    return w + r


def static(img):
    """(the refusals other than the owner lane's 1-bit words, the 1-bit word refusals)"""
    q = sorted(set(T.static_problems(img)))        # branch_problems carries crc_problems
    onebit = [x for x in q if "must carry 8 bits" in x or "single-bit" in x]
    return [x for x in q if x not in onebit], onebit


def sigrok_events(dump):
    rc, lines = T.sigrok(dump, 4, "i2c:scl=0:sda=1", "i2c")
    ev = []
    for l in lines:
        if not l.startswith("i2c-1:"):
            continue
        t = l.split(":", 1)[1].strip()
        m = re.match(r"(Address write|Address read|Data write|Data read):\s*([0-9A-Fa-f]{2})$", t)
        if m:
            ev.append((m.group(1), int(m.group(2), 16)))
        elif t in ("Start", "Stop", "ACK", "NACK", "Start repeat"):
            ev.append(t)
    return rc, ev, lines


def want_events():
    w = ["Start", ("Address write", ADDR), "ACK", ("Data write", VOUT_CMD), "ACK",
         ("Data write", WORD_W & 0xFF), "ACK", ("Data write", WORD_W >> 8), "ACK",
         ("Data write", PEC_W), "ACK", "Stop"]
    r = ["Start", ("Address write", ADDR), "ACK", ("Data write", READ_VOUT), "ACK",
         "Start repeat", ("Address read", ADDR), "ACK", ("Data read", WORD_R & 0xFF), "ACK",
         ("Data read", WORD_R >> 8), "ACK", ("Data read", PEC_R), "NACK", "Stop"]
    return w, r


def count_seq(ev, seq):
    return sum(1 for i in range(len(ev)) if ev[i:i + len(seq)] == seq)


def verdict_bad(dump):
    """the verdict pin pulled LOW: the lane is open-drain, so its LEVEL can only pull a pin
    low (a uo_out pin then stays low -- a sticky flag); uo_out idles HIGH after the load"""
    with open(dump, "rb") as fh:
        return any(not (x >> 3) & 1 for x in fh.read())


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("SMBus / PMBus with PEC -- generated and checked ON CHIP (Track 0, tier 2)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0smb_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)
    other, onebit = static(image())
    print("\n  static: %s; %d words" % ("clean" if not other else "*** " + "; ".join(other[:3]),
                                       len(program())))
    print("    pe_isa.crc_problems refuses %d owner-lane 1-bit words (the ACK slots, PAUSED): "
          "the toolchain finding, measured below" % len(onebit))
    probs += ["static: %s" % x for x in other]
    print("    expected PEC: write %02X, read %02X (independent CRC-8)" % (PEC_W, PEC_R))

    fd = os.path.join(tmp, "smb_feed.hex")
    with open(fd, "w", encoding="ascii") as fh:
        fh.write("\n".join("%02x" % b for b in feed()) + "\n")
    plus = ["+PEER=9", "+FN=%d" % len(feed()), "+FEEDHEX=%s" % fd]

    img = T.write(GEN, tmp, "smb_ok.hex", image())
    dump = os.path.join(tmp, "smb_ok.bin")
    res = T.sim(vvp, img, NCYC, plus, dump=dump)
    pr = T.common_problems(res)
    smb = re.findall(r"^SMB \d+ (.+)$", res["out"], re.M)
    rc, ev, lines = sigrok_events(dump)
    w, r = want_events()
    nw, nr = count_seq(ev, w), count_seq(ev, r)
    print("\n  pass arm: device %s" % smb[:4])
    print("    sigrok: the PEC'd write %d time(s), the PEC'd read %d time(s); verdict pin %s"
          % (nw, nr, "LOW (bad)" if verdict_bad(dump) else "high (good)"))
    if rc != 0:
        pr.append("sigrok-cli exited %d" % rc)
    if nw < 2 or nr < 2:
        pr.append("sigrok: write %d, read %d complete PEC transactions (want >= 2 each)" % (nw, nr))
    if not any(s.startswith("W 21 0ccd %02x 1" % PEC_W) for s in smb):
        pr.append("the device did not accept the chip's write PEC %02X (saw %s)" % (PEC_W, smb[:2]))
    if verdict_bad(dump):
        pr.append("the chip's PEC check failed on a good read")
    tp, _m, _f = R2.timing_judge(dump)
    pr += ["UM10204 Sm: " + x for x in tp if "never measured" not in x]
    for x in pr:
        print("    *** " + x)
    probs += pr

    print("\n  non-vacuity: the device sends an inverted PEC")
    res = T.sim(vvp, img, NCYC, plus + ["+BADPEC=1"], dump=dump + ".bad")
    caught = verdict_bad(dump + ".bad")
    print("    the chip's check %s" % ("CAUGHT it: the verdict pin went LOW" if caught
                                       else "*** MISSED it"))
    if not caught:
        probs.append("non-vacuity: a corrupted PEC was not caught on chip")

    print("\n  must-fires")
    mv = os.path.join(tmp, "t0_chkok.vvp")
    T.build(mv, ["M_CRC_CHECK_ALWAYS_OK"])
    T.sim(mv, img, NCYC, plus + ["+BADPEC=1"], dump=dump + ".m1")
    red = not verdict_bad(dump + ".m1")
    print("    M_CRC_CHECK_ALWAYS_OK  %s" % ("RED: the bad PEC passed the chip's check"
                                             if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire M_CRC_CHECK_ALWAYS_OK survived")
    fd2 = os.path.join(tmp, "smb_feed_noemit.hex")
    with open(fd2, "w", encoding="ascii") as fh:
        fh.write("\n".join("%02x" % b for b in feed(emit=False)) + "\n")
    mi = T.write(GEN, tmp, "smb_noemit.hex", image(emit=False))
    mres = T.sim(vvp, mi, NCYC, ["+PEER=9", "+FN=%d" % len(feed(False)), "+FEEDHEX=%s" % fd2])
    msmb = re.findall(r"^SMB \d+ (W .+)$", mres["out"], re.M)
    red = bool(msmb) and all(s.endswith(" 0") for s in msmb)
    print("    noemit                 %s" % (("RED: the device refused the host's PEC (%s)" % msmb[0])
                                             if red else "*** SURVIVED (%s)" % msmb[:1]))
    if not red:
        probs.append("must-fire noemit survived")
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE smbus: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
