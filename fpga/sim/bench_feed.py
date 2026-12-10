"""bench_feed -- THE PUSH SCHEDULE a program's own simulation fed it, for the bench switchboard's
'F' command (docs/BENCH_SWITCHBOARD.md §2c, Nathan's option 1, 12-09).

HOW THE SCHEDULE IS PRODUCED -- RECORDED, NOT RE-DERIVED. The program runs on its own Track 0
bench, test/tb_t0.v, with test/host_feed.vh's feeder (which tops up a queue only while the chip's
internal `tx_cnt` says it has room -- the view a board glue does not have). A second iverilog root
module, fpga/sim/pushlog_mon.v, watches tb_t0's `ui_in` and prints one `PUSH <k> <tag> <byte>` line
per byte pushed after the load, k = the cycle (after the PROG fall that ends the load) at which the
high nibble was set. Nothing in test/ is edited: `iverilog -s tb_t0 -s pushlog_mon`.
  The other route the brief named -- replaying host_feed.vh's decision offline -- was NOT taken: the
decision reads `tx_cnt`, which changes at the chip's pops, so replaying it needs the pop times,
i.e. the same simulation.

THE ENTRIES (the 'F' wire format, 5 bytes each, fpga/rtl/pe_bench_core.v):
    off[23:16] off[15:8] off[7:0] {mark, 00000, tag[1:0]} byte
plus one MARK entry last: its offset ends a once-run (the glue holds the chip ST_SETTLE cycles
later) or is a loop's period. Here it is max(NCYC, last push + 14): the recording's own length.

⚠ UNVERIFIED (nothing here has been run; written 12-09):
  * that the chip's pops come at the same cycles after the PROG fall under the switchboard's load
    sequence (pe_fpga_core's: reset 16 cycles, ...) as under tb_t0's (reset 4 cycles, ...). The
    whole replay rests on it; the run's own status (underrun / TX-full, read back by '?') is the
    check, and run_bench_core's pass arms are red if either is set.
  * the 1:1 offset mapping (pushlog_mon.v's header): tb_t0 changes pins on falling edges, the glue
    on rising edges; the argument is that both are first seen by the chip k edges after PROG-low
    is first seen.
  * that the overfill must-fire's four extra pushes all land before the program's first pop
    (`overfill` refuses to build it if the recorded schedule leaves less room than that).

Usage (a helper; run_bench_core.py imports it):
    python fpga/sim/bench_feed.py spiflash|10baset [--out DIR]
"""
from __future__ import annotations

import argparse
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "test"))
import t0_common as T                    # noqa: E402  the Track 0 bench driver (build, run, sim)
import sim_run                           # noqa: E402
from toolchain import tool               # noqa: E402

#: the glue's push and its checks (fpga/rtl/pe_bench_core.v: PUSH_CYC, FIRST_OFF, FEED_N)
PUSH_CYC, FIRST_OFF, FEED_N = 14, 3, 1024
OFF_MAX = (1 << 24) - 1
ENTRY_BYTES = 5
LOGGER = "fpga/sim/pushlog_mon.v"
#: the board pins' table byte: {2'b00, mode, pin}; modes as the glue
OFF, IN, PP, OD = 0, 1, 2, 3


def tbyte(mode, pin):
    return (mode << 4) | pin


def _programs():
    """name -> how to run it on tb_t0 and how to route it on the switchboard. Imported lazily:
    each runner sets up its own path and stdout on import."""
    import run_spiflash as SF            # noqa: E402
    import run_10baset as E              # noqa: E402
    return {
        # SCK = uo_out[1] (pin 9) -> J11 B20 (0), MOSI = uo_out[2] (10) -> J11 A20 (1),
        # CS = uo_out[3] (11) -> AA20 (2), MISO = uio[0] <- AB18 (4)
        "spiflash": dict(gen=SF.GEN, name="spiflash_bench.hex", image=SF.image, ncyc=SF.NCYC,
                         t0_plus=lambda tmp: ["+PEER=5", "+SMODE=0"] + T.feed_args((SF.CMD,)),
                         table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0,
                                tbyte(IN, 0), 0, 0, 0],
                         bench_plus=["+PEER=5"]),
        # TD+ = uo_out[1] (9) -> J11 A20 (1), TD- = uo_out[2] (10) -> AA20 (2): the dump's bits
        # 1 and 2, the layout run_10baset's judges read. 12000 cycles = run_10baset's own
        # must-fire window: the first frame and its link pulse.
        "10baset": dict(gen=E.GEN, name="eth_bench.hex", image=E.image, ncyc=12000,
                        t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % len(E.feed()),
                                             "+FEEDHEX=%s" % _eth_feed(tmp, E.feed())],
                        table=[0, tbyte(PP, 9), tbyte(PP, 10), 0, 0, 0, 0, 0],
                        bench_plus=[]),
    }


def _eth_feed(tmp, f):
    p = os.path.join(tmp, "eth_feed.hex")
    with open(p, "w", encoding="ascii", newline="\n") as fh:
        fh.write("\n".join("%02x" % b for b in f) + "\n")
    return p


def build_logger(out):
    """tb_t0 + pushlog_mon, two roots; test/ untouched"""
    r = T.run([tool("iverilog"), "-g2012", "-I", T.ROOT, "-o", out, "-s", T.TOP, "-s", "pushlog_mon",
               T.BENCH] + T.RTL + [LOGGER])
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (out, (r.stdout + r.stderr)[-600:]))


def record(vvp, img, ncyc, plus):
    """-> ([(k, tag, byte)], the run's output, its lane-0 RX bytes)"""
    args = [vvp, "+IMG=%s" % img, "+NCYC=%d" % ncyc] + list(plus)
    r = T.run(sim_run.vvp(args, images=[img]), timeout=T.sim_timeout(ncyc))
    out = r.stdout + r.stderr
    pushes = [(int(k), int(t), int(b, 16))
              for k, t, b in re.findall(r"^PUSH (-?\d+) (\d) ([0-9a-f]{2})$", out, re.M)]
    rx = [int(d) for _c, d, ln in re.findall(r"^RX (\d+) (\d+) (\d+)$", out, re.M) if ln == "0"]
    return pushes, out, rx


def with_mark(pushes, ncyc):
    """entries (off, tag, byte, mark): the pushes, then the end / period mark"""
    end = max([ncyc] + [k + PUSH_CYC for k, _t, _b in pushes])
    return [(k, t, b, 0) for k, t, b in pushes] + [(end, 0, 0, 1)]


def problems(entries):
    """the glue's own upload checks, in advance: a schedule it would refuse is red here"""
    p = []
    if len(entries) > FEED_N:
        p.append("%d entries > the buffer's %d" % (len(entries), FEED_N))
    prev_end = FIRST_OFF
    for i, (off, tag, byte, mark) in enumerate(entries):
        if not 0 <= off <= OFF_MAX:
            p.append("entry %d: offset %d outside 24 bits" % (i, off))
        if off < prev_end:
            p.append("entry %d: offset %d < %d (the previous push's end, or the first push's CDC3 wait)"
                     % (i, off, prev_end))
        if mark and i != len(entries) - 1:
            p.append("entry %d: a mark that is not the last entry" % i)
        if not (0 <= tag <= 3 and 0 <= byte <= 255):
            p.append("entry %d: tag %r / byte %r out of range" % (i, tag, byte))
        prev_end = off + PUSH_CYC
    return p


def wire(entries):
    out = bytearray()
    for off, tag, byte, mark in entries:
        out += bytes([(off >> 16) & 0xFF, (off >> 8) & 0xFF, off & 0xFF,
                      (0x80 if mark else 0) | tag, byte])
    return bytes(out)


def write_hex(path, entries):
    with open(path, "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%02x\n" % b for b in wire(entries)))
    return path


def overfill(entries, n=4):
    """THE TX-FULL MUST-FIRE'S SCHEDULE: n extra copies of entry 1, back to back right after it.
    host_feed.vh fills the 2-deep queue first (entries 0 and 1), so the extras land on a full queue
    unless the program pops first -> the chip's sticky TX-full. Refused (ValueError) when the
    recorded entry 2 starts too soon to fit them, rather than shifting anything silently."""
    if len(entries) < 3:
        raise ValueError("overfill: fewer than 3 entries")
    o1, t1, b1, _m = entries[1]
    extra = [(o1 + PUSH_CYC * j, t1, b1, 0) for j in range(1, n + 1)]
    if entries[2][0] < extra[-1][0] + PUSH_CYC:
        raise ValueError("overfill: entry 2 at %d, the extras need until %d"
                         % (entries[2][0], extra[-1][0] + PUSH_CYC))
    return entries[:2] + extra + entries[2:]


def derive(prog, tmp, vvp=None):
    """Write the program's image (under its own runner's scratch-generator id), record its push
    schedule on tb_t0, and return what the switchboard run needs."""
    P = _programs()[prog]
    img = T.write(P["gen"], tmp, P["name"], P["image"]())
    if vvp is None:
        vvp = os.path.join(tmp, "t0_pushlog.vvp")
        build_logger(vvp)
    pushes, out, rx = record(vvp, img, P["ncyc"], P["t0_plus"](tmp))
    entries = with_mark(pushes, P["ncyc"])
    return dict(img=img, entries=entries, problems=problems(entries), ncyc=P["ncyc"],
                table=P["table"], bench_plus=P["bench_plus"], direct_rx=rx, direct_out=out,
                vvp=vvp)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("program", choices=sorted(_programs()))
    ap.add_argument("--out", default=None, help="directory for the feed file (default: a temp dir)")
    a = ap.parse_args()
    tmp = tempfile.mkdtemp(prefix="pe_benchfeed_")
    d = derive(a.program, tmp)
    path = write_hex(os.path.join(a.out or tmp, "%s_feed.hex" % a.program), d["entries"])
    n = len(d["entries"])
    print("%s: %d pushes + 1 mark at %d; first offsets %s; feed %s"
          % (a.program, n - 1, d["entries"][-1][0], [e[0] for e in d["entries"][:4]], path))
    for x in d["problems"]:
        print("  *** " + x)
    return 1 if d["problems"] or n < 2 else 0


if __name__ == "__main__":
    sys.exit(main())
