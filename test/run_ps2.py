"""run_ps2 -- Track 0, tier 1: PS/2, device to host -- the chip as the HOST reading a
keyboard's frames -- judged by an independent device peer (test/tb_t0.v PEER=3) and by
sigrok's `ps2` decoder (libsigrokdecode 0.5.3, the pinned version).

THE FRAME (device-clocked, open-drain): start 0, 8 data bits LSB first, odd parity,
stop 1; the device clocks at 10-16.7 kHz (here 12.5 kHz, a 2,400-cycle half period),
changes DATA in the middle of CLK high, and the host reads DATA on CLK falling.

THE PROGRAM (lane 0; CLK = uio[4], DATA = uio[5], both inputs -- the host side of a
device-to-host frame drives nothing):
    11 x (ARM CLK falling, no timeout ; SHIFTIN DATA, delay 40)   -- 8 at count 8, 3 at 3
    REARM
The ARM releases its successor at the edge, so each sample lands ~10 cycles after CLK
falls (the uart_rx latency), against a DATA that is stable for >= 1,200 cycles either side.

THE JUDGES
  HOST     per frame, from the two pushes (8 bits: start + d0..d6; 3 bits in the RX
           register's top: d7, parity, stop): start 0, stop 1, the data == the byte the
           peer sent, the parity checked -- and exactly the frame the peer corrupted is
           flagged (non-vacuity: the parity check is live).
  SIGROK   `ps2` over CLK / DATA: the same bytes, and its own parity error on that frame.
           Each frame is decoded from its own slice of the dump: the pinned decoder closes
           a stop bit on the NEXT falling edge and so swallows a following frame's start
           bit (measured 12-06; see sigrok_judge).
MUST-FIRE  late   the sample taken ~1,300 cycles after the RISE (after the device has moved
           DATA to the next bit): every byte wrong.
POSITIVE TOKEN: `GATE ps2: PASSED`.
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

GEN = "run_ps2"
CLK, DATA = 4, 5
D = 40
HALF = 2400                               # the device's CLK half period (12.5 kHz)
FRAMES = (0x1C, 0xF0, 0x1C, 0x5A, 0xAA)   # 'A' make, break prefix, 'A' break, Enter make,
                                          # self-test passed (also closes frame 3 for sigrok)
BAD = 3                                   # the frame sent with a wrong parity bit
NCYC = 200 + len(FRAMES) * (22 * HALF + 4 * HALF) + 6000


def program(variant="ok"):
    p = []
    for b in range(11):
        if variant == "late":
            p += [I.act_arm(CLK, 1, 0), I.act(I.OP_LEVEL, I.PIN_NONE, 0, 1000),
                  I.act(I.OP_LEVEL, I.PIN_NONE, 0, 300)]
        else:
            p.append(I.act_arm(CLK, 0, 0))
        p.append(I.act(I.OP_SHIFTIN, DATA, 0, D, count=8 if b < 8 else 3))
    p.append(I.act(I.OP_REARM, 0, 1, D))
    return p


def image(variant="ok"):
    lane0 = (DATA, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, I.ORDER_LSB)
    return T.image(program(variant), lane0, used={CLK, DATA})


def peer_args():
    return (["+PEER=3", "+PN=%d" % len(FRAMES), "+PH=%d" % HALF, "+PBAD=%d" % BAD]
            + ["+P%d=%02x" % (i, b) for i, b in enumerate(FRAMES)])


def frames(res):
    """[(start, data, parity, stop)] from the pushes, two per frame"""
    rx = T.rx_lane0(res)
    out = []
    for i in range(0, len(rx) - 1, 2):
        a, b = rx[i], rx[i + 1]
        data = (a >> 1) | ((b >> 5) & 1) << 7
        out.append((a & 1, data, (b >> 6) & 1, (b >> 7) & 1))
    return out


def host_judge(res):
    f = frames(res)
    p = []
    if len(f) != len(FRAMES):
        p.append("%d frames received, want %d" % (len(f), len(FRAMES)))
    for n, (st, d, par, sp) in enumerate(f[:len(FRAMES)]):
        bad = (bin(d).count("1") + par) % 2 != 1
        if st != 0 or sp != 1:
            p.append("frame %d: start %d stop %d (want 0, 1)" % (n, st, sp))
        if d != FRAMES[n]:
            p.append("frame %d: data 0x%02X, the device sent 0x%02X" % (n, d, FRAMES[n]))
        if bad != (n == BAD):
            p.append("frame %d: parity %s, the device sent it %s"
                     % (n, "wrong" if bad else "right", "wrong" if n == BAD else "right"))
    return p


def sigrok_judge(dump, starts):
    """sigrok's `ps2` over each frame's OWN slice of the dump. ⚠ MEASURED (12-06): the
    pinned decoder (libsigrokdecode 0.5.3) closes a stop bit on the NEXT falling CLK edge,
    which in a continuous dump is the following frame's start bit -- it then decodes every
    later frame one bit late (F0 read as F8). So the dump is cut just before each frame's
    first edge (`starts`: the peer's PS2TX cycles) and every slice is decoded fresh, up to
    the next frame's first falling edge, which closes the stop bit."""
    with open(dump, "rb") as fh:
        raw = fh.read()
    words, perr, lines_all = [], 0, []
    # slice k runs to just past frame k+1's FIRST falling edge (start + HALF/2), the edge
    # that closes frame k's stop bit; the last frame has no closing edge, so sigrok judges
    # the frames before it
    for k in range(len(starts) - 1):
        part = dump + ".f%d" % k
        with open(part, "wb") as fh:
            fh.write(raw[max(0, starts[k] - 100):starts[k + 1] + HALF // 2 + 50])
        rc, lines = T.sigrok(part, 2, "ps2:clk=0:data=1", "ps2")
        os.remove(part)
        if rc != 0:
            return ["sigrok-cli exited %d -- the foreign judge did not run: %s"
                    % (rc, " | ".join(lines[:3]))], lines
        lines_all += lines
        for l in lines:
            m = re.match(r"ps2-1:\s*Data:\s*([0-9A-Fa-f]{2})$", l)
            if m:
                words.append(int(m.group(1), 16))
            if l.lower().endswith("parity error"):
                perr += 1
    p = []
    if words != list(FRAMES[:-1]):
        p.append("sigrok decoded %s, the device sent %s"
                 % (["%02X" % w for w in words], ["%02X" % b for b in FRAMES[:-1]]))
    if perr != 1:
        p.append("sigrok reported %d parity error(s), want 1" % perr)
    return p, lines_all


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("PS/2 device -> host -- the chip reads a keyboard's frames (Track 0, tier 1)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0ps2_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)

    print("\n  static: pe_isa's refusals + every delay >= D*")
    for v in ("ok", "late"):
        q = T.static_problems(image(v))
        print("    %-5s %s" % (v, "clean" if not q else "*** " + "; ".join(q[:3])))
        probs += ["static %s: %s" % (v, x) for x in q]
    print("    lane 0: %d words; device clock %.1f kHz" % (len(program()), T.clock.hz() / (2 * HALF) / 1e3))

    print("\n  pass arm: the device sends %s, frame %d with a wrong parity bit"
          % (" ".join("%02X" % b for b in FRAMES), BAD))
    img = T.write(GEN, tmp, "ps2_ok.hex", image())
    dump = os.path.join(tmp, "ps2_ok.bin")
    res = T.sim(vvp, img, NCYC, peer_args(), dump=dump)
    pc = T.common_problems(res)
    hp = host_judge(res)
    sent = len(re.findall(r"^PS2TX ", res["out"], re.M))
    print("    peer: %d frames sent" % sent)
    for n, (st, d, par, sp) in enumerate(frames(res)):
        print("    chip frame %d: start %d data 0x%02X parity %d stop %d%s"
              % (n, st, d, par, sp, "  (parity error)" if (bin(d).count("1") + par) % 2 != 1 else ""))
    starts = [int(c) for c in re.findall(r"^PS2TX (\d+) ", res["out"], re.M)]
    sp, lines = sigrok_judge(dump, starts)
    print("    sigrok ps2 (each frame's slice): %s" % " | ".join(
        l.split(":", 1)[1].strip() for l in lines
        if l.startswith("ps2-1:") and not l.split(":", 1)[1].strip() in ("0", "1")))
    pp = [] if sent == len(FRAMES) else ["the peer sent %d frames, want %d" % (sent, len(FRAMES))]
    for x in pc + hp + sp + pp:
        print("    *** " + x)
    if not (pc + hp + sp + pp):
        print("    every frame: chip == device == sigrok; the corrupted parity flagged by both")
    probs += pc + hp + sp + pp

    print("\n  must-fire")
    mi = T.write(GEN, tmp, "ps2_late.hex", image("late"))
    mres = T.sim(vvp, mi, NCYC, peer_args())
    red = host_judge(mres)
    print("    late   %s" % (("RED: " + red[0]) if red else "*** SURVIVED"))
    if not red:
        probs.append("must-fire late survived")
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE ps2: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
