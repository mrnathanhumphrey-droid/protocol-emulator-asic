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
    python fpga/sim/bench_feed.py spiflash|10baset|nec|nec_carrier|i2s|mdio|i2cread|onewire [--out DIR]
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
    each runner sets up its own path and stdout on import.

    Keys: gen / name / image (the runner's scratch-generator id, file name, image builder),
    ncyc (the recording's and the bench run's length), t0_plus (tb_t0's plusargs: the runner's
    own), table (8 board-pin bytes), bench_plus (tb_bench_core's plusargs: its peer and pulls),
    and optionally lag (cycles every push after the first two is moved LATER: see `lagged`)."""
    import run_spiflash as SF            # noqa: E402
    import run_10baset as E              # noqa: E402
    import run_nec as NEC                # noqa: E402
    import run_i2s as I2S                # noqa: E402
    import run_mdio as MD                # noqa: E402
    import run_i2cread as IC             # noqa: E402
    import bench_progs as BP             # noqa: E402  (the programs adapted to the real parts)
    nec_base = NEC.baseband_feed()
    nec_car = NEC.carrier_feed()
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
                                             "+FEEDHEX=%s" % _hexfeed(tmp, "eth_feed.hex", E.feed())],
                        table=[0, tbyte(PP, 9), tbyte(PP, 10), 0, 0, 0, 0, 0],
                        bench_plus=[]),
        # NEC IR, baseband (run_nec's first arm, the IR receiver module's output form):
        # OUT = uo_out[1] (9) -> J11 A20 (1), PP. One whole frame: run_nec's own ncyc.
        "nec": dict(gen=NEC.GEN, name="nec_bench.hex", image=lambda: NEC.image(NEC.unit_program(NEC.UNIT)),
                    ncyc=(len(NEC.frame_units()) + 8 + 4) * NEC.UNIT + 3000,
                    t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % len(nec_base),
                                         "+FEEDHEX=%s" % _hexfeed(tmp, "nec_feed.hex", nec_base)],
                    table=[0, tbyte(PP, 9), 0, 0, 0, 0, 0, 0],
                    bench_plus=[]),
        # NEC IR, the 38 kHz carrier (run_nec's second arm: what drives an IR LED): the same pin,
        # the first NCARRIER_UNITS units, run_nec's own length
        "nec_carrier": dict(gen=NEC.GEN, name="nec_carrier_bench.hex",
                            image=lambda: NEC.image(NEC.carrier_program(), d=NEC.HALF),
                            ncyc=NEC.NCARRIER_UNITS * 43 * NEC.HALF + 3000,
                            t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % len(nec_car),
                                                 "+FEEDHEX=%s" % _hexfeed(tmp, "nec_carrier_feed.hex",
                                                                          nec_car)],
                            table=[0, tbyte(PP, 9), 0, 0, 0, 0, 0, 0],
                            bench_plus=[]),
        # I2S to a PCM5102A: BCLK = uo_out[1] (9) -> J11 B20 (0), SD = uo_out[2] (10) -> J11 A20
        # (1), WS = uo_out[3] (11) -> AA20 (2), all PP. run_i2s's own length (4 frames + 3000).
        "i2s": dict(gen=I2S.GEN, name="i2s_bench.hex", image=I2S.image, ncyc=4 * I2S.FRAME + 3000,
                    t0_plus=lambda tmp: ["+PEER=8"] + T.feed_args(I2S.FEED),
                    table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0, 0, 0, 0, 0],
                    bench_plus=[]),
        # MDIO clause 22 (a LAN8720 on the bench): MDC = uo_out[1] (9) -> J11 B20 (0), PP;
        # MDIO = uio[2] <-> AB21 (3), OD -- AB21's own 4.7k pull-up is the bus pull-up (the
        # bench models it: PULL bit 3). The PHY model is tb_t0's PEER 4 on those board pins.
        "mdio": dict(gen=MD.GEN, name="mdio_bench.hex", image=MD.image, ncyc=MD.NCYC,
                     t0_plus=lambda tmp: ["+PEER=4"] + T.feed_args(MD.FEED),
                     table=[tbyte(PP, 9), 0, 0, tbyte(OD, MD.MDIO), 0, 0, 0, 0],
                     bench_plus=["+PEER=4"]),
        # I2C read, 100 kHz: SCL = uio[1] <-> J11 B20 (0), SDA = uio[2] <-> J11 A20 (1), both OD
        # with a modelled pull-up on each (+PULLUP=03: on the bench, the breakout's resistors).
        # The target is tb_t0's PEER 6 on those board pins. LAG: see `lagged` -- the chip's
        # clocked shifts park on the OBSERVED SCL rise, which the board's registered pads (and,
        # on the bench, the bus's RC rise) make later than on tb_t0, so the pops drift late.
        "i2cread": dict(gen=IC.GEN, name="i2cread_bench.hex", image=IC.image, ncyc=IC.NCYC,
                        t0_plus=lambda tmp: ["+PEER=6"] + T.feed_args(IC.FEED),
                        table=[tbyte(OD, IC.SCL), tbyte(OD, IC.SDA), 0, 0, 0, 0, 0, 0],
                        bench_plus=["+PEER=6", "+PULLUP=03"], lag=LAG_I2C),
        # I2C FRAM MB85RC256V (fpga/sim/bench_progs.I2CFram: a 2-byte-address write of 4 bytes,
        # then a random read of them; one pass, parked). SCL = uio[1] <-> J11 B20 (0), SDA =
        # uio[2] <-> J11 A20 (1), both OD, the breakout's pull-ups (+PULLUP=03). Recorded on tb_t0
        # with PEER 6 (the 24C02-style target): a master's pops are its own clock's and the ACK
        # slots are all ACKs there too, so the schedule is the MB85RC256V's. The switchboard arm
        # runs PEER 11 (the MB85RC256V model). data: the pattern positions of D0..D3, which
        # bench.py fills with fresh random bytes per run. Lagged as i2cread (same d, same pads).
        "i2cfram": dict(gen=BP.I2CFram.GEN, name="i2cread_fram_bench.hex", image=BP.I2CFram.image,
                        ncyc=BP.I2CFram.NCYC,
                        t0_plus=lambda tmp: ["+PEER=6", "+FN=%d" % len(BP.I2CFram.feed()),
                                             "+FEEDHEX=%s" % _hexfeed(tmp, "i2cfram_feed.hex",
                                                                      BP.I2CFram.feed())],
                        table=[tbyte(OD, BP.I2CFram.SCL), tbyte(OD, BP.I2CFram.SDA), 0, 0, 0, 0, 0, 0],
                        bench_plus=["+PEER=11", "+PULLUP=03"], lag=LAG_I2C,
                        pattern=BP.I2CFram.feed(), data_pos=BP.I2CFram.data_positions()),
        # 1-Wire DS18B20, READ ROM (run_onewire's `fpga` arm: the PA100T image, 2 us init, 13 us
        # sample, ROM_TXN): DQ = uio[2] (Q) <-> AB21 (3), OD -- AB21's 4.7k is the DS18B20's
        # pull-up; the sense pin uio[3] (S) <- AB18 (4), IN, which the BENCH JUMPERS TO AB21 (the
        # program samples on S: tb_onewire wires one DQ net to both). Recorded on tb_onewire
        # (not tb_t0): see `_ow_record`. No lag: the slots are self-timed, the pops are the chip's.
        "onewire": dict(gen="run_onewire", name="ow_bench.hex", record=_ow_record,
                        table=[0, 0, 0, tbyte(OD, 2), tbyte(IN, 3), 0, 0, 0],
                        bench_plus=["+PEER=10"]),
    }


#: tb_onewire's tail after the feed is consumed (its `repeat (6400) @(negedge clk)`)
OW_TAIL = 6400
OW_VARIANT, OW_RISE_NS = "fpga", 2003


def _ow_record(tmp, _vvp=None):
    """THE 1-WIRE RECORDING: test/tb_onewire.v + pushlog_mon (root tb_onewire), built as
    run_onewire builds its `fpga` arm (RISE 2003 ns, the board's clock period, part offset 0),
    run with run_onewire's own image (onewire.build("fpga")) and feed (ROM_TXN; POLLIDX past the
    end: no poll). -> (img, pushes, out, rx, ncyc, extra) -- ncyc = the last push's end + the
    bench's 6,400-cycle tail; extra = the receive map (run_onewire.judge's input)."""
    import onewire                       # noqa: E402
    import run_onewire as RO             # noqa: E402
    import clock                         # noqa: E402
    img = os.path.join(tmp, "ow_bench.hex")
    onewire.write_hex(img, onewire.build(OW_VARIANT))
    sim_run.scratch_image("run_onewire", img)
    lines, rxmap = onewire.engine(OW_VARIANT).feed_file(RO.ROM_TXN)
    fpath = os.path.join(tmp, "onewire_feed12.hex")
    with open(fpath, "w", encoding="ascii", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")
    vvp = os.path.join(tmp, "ow_pushlog.vvp")
    ps = RO.variant_ps(OW_VARIANT)
    r = T.run([tool("iverilog"), "-g2012", "-I", T.ROOT, "-o", vvp, "-s", "tb_onewire",
               "-s", "pushlog_mon", "-DPUSHLOG_TOP=tb_onewire", "-DPE_CLK_PS=%d" % ps,
               "-Ptb_onewire.RISE_NS=%d" % OW_RISE_NS, "-Ptb_onewire.T_PH_NS=0"]
              + RO.CE5_SIM_SOURCES + [LOGGER])
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (vvp, (r.stdout + r.stderr)[-600:]))
    rel = lambda q: os.path.abspath(q).replace(os.sep, "/")   # tmp may sit on another drive
    args = [vvp, "+IMG=" + rel(img), "+NBYTES=%d" % RO._STORE_BYTES, "+FEED=" + rel(fpath),
            "+NFEED=%d" % len(lines), "+POLLIDX=%d" % len(rxmap)]
    r = T.run(sim_run.vvp(args, images=[rel(img)]), timeout=T.SIM_TIMEOUT_S)
    out = r.stdout + r.stderr
    pushes = [(int(k), int(t), int(b, 16))
              for k, t, b in re.findall(r"^PUSH (-?\d+) (\d) ([0-9a-f]{2})$", out, re.M)]
    rx = [int(v, 16) for _i, v in re.findall(r"^OW-RX (\d+) ([0-9a-f]{2})", out, re.M)]
    ncyc = (pushes[-1][0] + PUSH_CYC + OW_TAIL) if pushes else 0
    return img, pushes, out, rx, ncyc, dict(rxmap=rxmap)


#: run_i2cread's lag (cycles): far below one I2C byte (9 clocked bits x 2 d = ~5,400 cycles at
#: d = 302) and far above the simulated drift (~1 cycle a parked rise, ~50 rises a transaction)
LAG_I2C = 1500


def lagged(pushes, lag):
    """PEER-PACED PROGRAMS (spec §2c's "margin"): every push after the first two (the queue's
    prefill, made before the program's first pop) moves `lag` cycles LATER. host_feed.vh tops a
    queue up the moment a pop makes room, so on tb_t0 each later push sits a few cycles behind a
    pop; when the chip's pops come later on the board (a clocked shift parks on an observed edge
    that the registered pads delay), the recorded cycle would find the queue still full
    (TX-full). Late by `lag` instead: the queue's second slot still holds the next byte, so the
    push only has to land before THAT one is consumed -- the run's underrun bit is the check.
    Order and spacing are kept (a uniform shift)."""
    if not lag:
        return list(pushes)
    return list(pushes[:2]) + [(k + lag, t, b) for k, t, b in pushes[2:]]


def _hexfeed(tmp, name, f):
    p = os.path.join(tmp, name)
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


def data_slots(pushes, P):
    """THE DATA SLOTS: the feed entries whose byte is a data byte of the program (P["data_pos"],
    positions in its cycling pattern P["pattern"]), which bench.py run fills with fresh random
    bytes per run. Checked here: the recorded pushes ARE the pattern, cyclically, in order (one
    queue; host_feed.vh pushes the pattern's next byte each time) -- else the positions would
    not name the right entries. -> (entry indices, problems)"""
    pat, pos = P.get("pattern"), P.get("data_pos")
    if not pat or not pos:
        return [], []
    got = [b for _k, _t, b in pushes]
    want = [pat[i % len(pat)] for i in range(len(got))]
    if got != want or any(t != 0 for _k, t, _b in pushes):
        return [], ["the recorded pushes are not the pattern cyclically on queue 0: data slots unknown"]
    return [i for i in range(len(got)) if i % len(pat) in pos], []


def fill_data(entries, slots, data):
    """the entries with data[j % len(data)] in slot j's byte (the run's fresh bytes)"""
    out = list(entries)
    for j, i in enumerate(slots):
        k, t, _b, m = out[i]
        out[i] = (k, t, data[j % len(data)], m)
    return out


def derive(prog, tmp, vvp=None):
    """Write the program's image (under its own runner's scratch-generator id), record its push
    schedule on tb_t0, and return what the switchboard run needs."""
    P = _programs()[prog]
    extra = {}
    if "record" in P:                    # a program recorded on its own bench (1-Wire)
        img, pushes, out, rx, ncyc, extra = P["record"](tmp)
    else:
        img = T.write(P["gen"], tmp, P["name"], P["image"]())
        if vvp is None:
            vvp = os.path.join(tmp, "t0_pushlog.vvp")
            build_logger(vvp)
        ncyc = P["ncyc"]
        pushes, out, rx = record(vvp, img, ncyc, P["t0_plus"](tmp))
    entries = with_mark(lagged(pushes, P.get("lag", 0)), ncyc)
    slots, sp = data_slots(pushes, P)
    d = dict(img=img, entries=entries, problems=problems(entries) + sp, ncyc=ncyc,
             table=P["table"], bench_plus=P["bench_plus"], direct_rx=rx, direct_out=out,
             vvp=vvp, lag=P.get("lag", 0), raw_pushes=pushes, data_slots=slots,
             data_pos=P.get("data_pos"))
    d.update(extra)
    return d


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
