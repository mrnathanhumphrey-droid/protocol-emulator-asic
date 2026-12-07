"""run_swd -- Track 0, tier 1: SWD (ARM Serial Wire Debug) -- read DPIDR -- on the chip
as built, judged by an independent SW-DP peer (test/tb_t0.v PEER=1) and by sigrok's
`swd` decoder (libsigrokdecode 0.5.3, the pinned version).

THE PROGRAM (lane 0, one loop; SWCLK = uo_out[1] = pin 9, SWDIO = uio[2]):
    line reset        LEVEL SWDIO 1; 56 x (LEVEL SWCLK 0, LEVEL SWCLK 1)          LOOP
    JTAG-to-SWD       16 x (LEVEL SWCLK 0, SHIFT SWDIO <- host bit, LEVEL SWCLK 1)  LOOP
    line reset        LEVEL SWDIO 1; 56 clocks                                     LOOP
    idle              LEVEL SWDIO 0; 4 clocks                                      LOOP
    request A5h       8 x (SWCLK 0, SHIFT, SWCLK 1)                                LOOP
    read              40 x (SWCLK 0, SHIFTIN SWDIO count 8, SWCLK 1)               LOOP
    idle              LEVEL SWDIO 0; 8 clocks                                      LOOP;  REARM
The host feeds 9E E7 A5 (the switch sequence E79Eh and the request, LSB first).

WHY LEVEL-DRIVEN SWCLK, NOT THE SELF-CLOCKED SHIFTIN (docs/TRACK0_PLAN.md, Phase A): the
target changes SWDIO at the SWCLK RISE, and the self-clocked capture samples AT the chip's
own rise (a 2-cycle hold requirement): a race. Here every SWDIO sample is an unclocked
SHIFTIN in the clock-LOW phase, D cycles after the fall and D before the rise; an unclocked
SHIFTIN releases SWDIO, which is the turnaround.

THE JUDGES
  PEER     the SW-DP answers only a well-formed request after line reset + E79Eh + line
           reset (parity checked), so an ACK at all is a discrimination.
  HOST     the chip's 40 samples (5 pushed bytes): turnaround released (1), ACK = OK
           (001), the 32 data bits == the peer's DPIDR, the parity bit == their parity,
           released after.
  SIGROK   `swd` over SWCLK / SWDIO: a DP read with ACK OK and the DPIDR value.
NON-VACUITY  the second loop's switch sequence reaches a target already in SWD mode and
           must be refused (SWDREQ ... 0): the peer is seen refusing a malformed request.
MUST-FIRES (each must turn the judge red)
  noswitch   no E79Eh: the target stays in JTAG mode and never answers (ACK 111)
  highsample the sample in the clock-HIGH phase (after the rise): the race above
  badpar     the peer sends a wrong parity bit: the host's parity check
POSITIVE TOKEN: `GATE swd: PASSED`.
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

GEN = "run_swd"
SWCLK, SWDIO = I.UO1, 2
D, W = 30, I.BR_W_MIN            # every word's delay; the LOOP word's wait
DPIDR = 0x2BA01477
FEED = (0x9E, 0xE7, 0xA5)
NREAD = 40
NCYC = 52000                      # two loops (~23,600 cycles each)


def program(variant="ok"):
    """lane 0's words. `variant`: ok / noswitch / highsample"""
    p = []

    def clocks(n, body):
        head = len(p)
        p.extend(body)
        p.append(I.act_loop(n, head, W))

    clk0 = I.act(I.OP_LEVEL, SWCLK, 0, D)
    clk1 = I.act(I.OP_LEVEL, SWCLK, 1, D)
    shift = I.act(I.OP_SHIFT, SWDIO, 0, D, count=7)
    samp = I.act(I.OP_SHIFTIN, SWDIO, 0, D, count=8)
    p.append(I.act(I.OP_LEVEL, SWDIO, 1, D))
    clocks(56, [clk0, clk1])                                   # line reset
    if variant != "noswitch":
        clocks(16, [clk0, shift, clk1])                        # E79Eh
    p.append(I.act(I.OP_LEVEL, SWDIO, 1, D))
    clocks(56, [clk0, clk1])                                   # line reset
    p.append(I.act(I.OP_LEVEL, SWDIO, 0, D))
    clocks(4, [clk0, clk1])                                    # idle
    clocks(8, [clk0, shift, clk1])                             # the request
    if variant == "highsample":
        clocks(NREAD, [clk0, clk1, samp])
    else:
        clocks(NREAD, [clk0, samp, clk1])                      # turnaround, ACK, data, parity
    p.append(I.act(I.OP_LEVEL, SWDIO, 0, D))
    clocks(8, [clk0, clk1])                                    # idle
    p.append(I.act(I.OP_REARM, 0, 1, D))
    return p


def image(variant="ok"):
    lane0 = (SWDIO, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, I.ORDER_LSB)
    return T.image(program(variant), lane0, used={SWDIO})


def feed(variant="ok"):
    return (0xA5,) if variant == "noswitch" else FEED


def samples(res):
    """the chip's samples, in order (each pushed byte LSB first)"""
    out = []
    for b in T.rx_lane0(res):
        out += [(b >> i) & 1 for i in range(8)]
    return out


def host_judge(res):
    """[problem] for every complete read: trn 1, ACK 001, DPIDR, parity, released"""
    s = samples(res)
    p = []
    reads = [s[i:i + NREAD] for i in range(0, len(s) - NREAD + 1, NREAD)]
    if len(reads) < 2:
        return ["%d complete reads (want >= 2: both loops)" % len(reads)], reads
    for n, r in enumerate(reads):
        ack = r[1:4]
        data = sum(b << i for i, b in enumerate(r[4:36]))
        par = r[36]
        if r[0] != 1:
            p.append("read %d: turnaround sample %d, want released (1)" % (n, r[0]))
        if ack != [1, 0, 0]:
            p.append("read %d: ACK %s, want OK (1,0,0 on the wire)" % (n, ack))
            continue
        if data != DPIDR:
            p.append("read %d: DPIDR 0x%08X, want 0x%08X" % (n, data, DPIDR))
        if par != bin(data).count("1") % 2:
            p.append("read %d: parity bit %d does not match the data's parity" % (n, par))
        if r[37] != 1:
            p.append("read %d: SWDIO not released after the parity bit" % n)
    return p, reads


def peer_judge(res):
    out = res["out"]
    sw = len(re.findall(r"^SWDSW \d+", out, re.M))
    ok = len(re.findall(r"^SWDREQ \d+ a5 1$", out, re.M))
    bad = len(re.findall(r"^SWDREQ \d+ [0-9a-f]{2} 0$", out, re.M))
    resp = len(re.findall(r"^SWDRESP \d+", out, re.M))
    return sw, ok, bad, resp


def sigrok_judge(dump):
    """[problem] from sigrok's swd decode: at least two DP reads of DPIDR, ACK OK"""
    rc, lines = T.sigrok(dump, 2, "swd:swclk=0:swdio=1", "swd")
    if rc != 0:
        return ["sigrok-cli exited %d -- the foreign judge did not run: %s"
                % (rc, " | ".join(lines[:3]))], lines
    # sigrok's own sequence for a DP read of DPIDR: IDCODE (the request), OK (the ACK),
    # the value -- consecutive, after its JTAG->SWD and LINERESET
    ann = [l.split(":", 1)[1].strip().lower() for l in lines if l.startswith("swd-1:")]
    want = ["idcode", "ok", "0x%08x" % DPIDR]
    hits = sum(1 for i in range(len(ann) - 2) if ann[i:i + 3] == want)
    if hits < 2:
        return ["sigrok decoded IDCODE / OK / 0x%08X %d time(s), want >= 2" % (DPIDR, hits)], lines
    if "jtag->swd" not in ann:
        return ["sigrok never decoded the JTAG->SWD switch"], lines
    return [], lines


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("SWD DPIDR -- a debug-port read on the chip as built (Track 0, tier 1)")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_t0swd_")
    vvp = os.path.join(tmp, "t0.vvp")
    T.build(vvp)

    print("\n  static: pe_isa's refusals + every delay >= D*")
    for v in ("ok", "noswitch", "highsample"):
        q = T.static_problems(image(v))
        print("    %-10s %s" % (v, "clean" if not q else "*** " + "; ".join(q[:3])))
        probs += ["static %s: %s" % (v, x) for x in q]
    words = len(program())
    print("    lane 0: %d words (of %d), SWCLK period %d cycles = %.0f kHz"
          % (words, (I.STORE_BYTES - I.ACT_BASE) // I.ACT_BYTES, 3 * D + W,
             T.clock.hz() / (3 * D + W) / 1e3))

    print("\n  pass arm: the SW-DP peer, the host feed 9E E7 A5")
    img = T.write(GEN, tmp, "swd_ok.hex", image())
    dump = os.path.join(tmp, "swd_ok.bin")
    res = T.sim(vvp, img, NCYC, ["+PEER=1"], feed=FEED, dump=dump)
    pc = T.common_problems(res)
    hp, reads = host_judge(res)
    sw, ok, bad, resp = peer_judge(res)
    print("    peer: switch seen %d, valid A5 requests %d, refused requests %d, answered %d"
          % (sw, ok, bad, resp))
    for n, r in enumerate(reads[:2]):
        print("    read %d: trn %d ACK %s DPIDR 0x%08X parity %d"
              % (n, r[0], r[1:4], sum(b << i for i, b in enumerate(r[4:36])), r[36]))
    pp = []
    if sw < 1 or ok < 2 or resp < 2:
        pp.append("the peer answered %d read(s) (want >= 2)" % resp)
    if bad < 1:
        pp.append("non-vacuity: the peer never refused a request (the second loop's switch "
                  "sequence must be refused)")
    sp, lines = sigrok_judge(dump)
    shown = [l.split(":", 1)[1].strip() for l in lines if l.startswith("swd-1:")][:6]
    print("    sigrok swd: %s" % (" | ".join(shown) if shown else "-"))
    for x in pc + hp + pp + sp:
        print("    *** " + x)
    if not (pc + hp + pp + sp):
        print("    two DPIDR reads: host == peer == sigrok, ACK OK, parity right")
    probs += pc + hp + pp + sp

    print("\n  must-fires (each must turn a judge red)")
    for name, v, plus, fdd in (("noswitch", "noswitch", ["+PEER=1"], feed("noswitch")),
                               ("highsample", "highsample", ["+PEER=1"], FEED),
                               ("badpar", "ok", ["+PEER=1", "+BADPAR=1"], FEED)):
        mi = T.write(GEN, tmp, "swd_%s.hex" % name, image(v))
        md = os.path.join(tmp, "swd_%s.bin" % name)
        mres = T.sim(vvp, mi, NCYC, plus, feed=fdd, dump=md)
        red, _r = host_judge(mres)
        print("    %-11s %s" % (name, ("RED: " + red[0]) if red else "*** SURVIVED"))
        if not red:
            probs.append("must-fire %s survived" % name)
        if name == "noswitch":
            # the foreign judge must discriminate too: no switch, no DPIDR read in its decode
            sred, _l = sigrok_judge(md)
            print("    %-11s sigrok: %s" % ("", ("RED: " + sred[0]) if sred else "*** SURVIVED"))
            if not sred:
                probs.append("must-fire noswitch survived sigrok")
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE swd: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
