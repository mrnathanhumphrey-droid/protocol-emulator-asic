"""bench.py -- THE PC SIDE OF THE BENCH SWITCHBOARD (docs/BENCH_SWITCHBOARD.md §2d, §2e).

Talks to fpga/rtl/pe_bench_core.v (bitstream fpga/build/pa100t_bench/pa100t_bench.bit) over the
board UART. One test = one program config: load the image, send the routing table, upload the
recorded push schedule, release the chip, collect what comes back, read the glue's status, and
write one record.

SUBCOMMANDS
  export <prog> [--out DIR]     record a Track 0 program's image + push schedule + table on its own
                                simulation (fpga/sim/bench_feed.py: tb_t0 + pushlog_mon, iverilog,
                                1 core, seconds) and write DIR/<prog>/ {image.hex, feed.hex,
                                config.json}. DIR defaults to fpga/bench/switchboard/progs.
                                This is the ONLY subcommand that runs a simulation.
  run <port> <config.json> --record FILE --prog-log FILE
                                load, route, feed, 'G', collect, '?', judge, write the record.
        --record FILE           ⛔ REQUIRED (not with --dry-run): the JSON record, written whatever
                                the verdict (a FAIL is a result too). Convention:
                                fpga/bench/switchboard/records/<test>_<YYYY-MM-DD>[_n].json.
        --prog-log FILE         ⛔ REQUIRED (not with --dry-run): the log of the JTAG programming
                                that put the bitstream on the board, i.e. the Vivado log of
                                `vivado -mode batch -source fpga/pa100t/program.tcl -tclargs bench
                                -log <FILE>`. Its `PE_PROGRAM: bitstream` line must name --bit's file
                                with --bit's byte size, its IDCODE line must be there, and Vivado's
                                'End of startup status: HIGH'. The lines go into the record.
        [--build-log FILE]      the Vivado log of fpga/bench/switchboard/build.tcl: its PE_BENCH
                                lines (WNS / WHS, the pad check, and -- builds after 12-11 -- the
                                src tree the bitstream was built from) go into the record; the src
                                tree is checked against this worktree's HEAD:src.
        [--loop --seconds S]    loop the schedule for S seconds, then BREAK (stops the chip).
        [--fault NAME]          (12-15) a FAULT run: NAME one of the config's "faults" (`FAULTS`:
                                the peer's own mode name -- uartrx / uartrec badstop | break,
                                nec_rx badrepeat, can_frames badcrc | stuff | fast | slow, (12-25)
                                ps2 badstop); sets
                                the part judge's flags, and the record keeps `fault` + the flags.
        [--bit FILE]            the bitstream on the board, for its sha256 in the record
                                (default fpga/build/pa100t_bench/pa100t_bench.bit).
        (a DSLogic capture is NOT hashed here: DSView saves it after the run. It is hashed and
        judged by fpga/host/capture_judge.py, which adds the result to this record.)
  refusals <port> <config.json> the board smoke test of the glue's own refusals (§2a, §2d): each
                                must answer 'E' and change nothing -- a bad 'R' checksum, PP on
                                board pin 3 (AB21), an IN on chip pin 9, two board pins into one
                                chip input, a bad 'F' checksum, 'G' with no table; then the good
                                load + table + feed must still answer 'K' and read back as sent.
  readback <port>               BREAK (the parser's resync, as `run`; holds the chip, never starts a
                                run), then '?' and its decode.
  --dry-run (any of run / refusals / readback): print every frame that would be sent, open no port.

THE WIRE (fpga/rtl/pe_bench_core.v header; every checksum: payload bytes + ck == 0 mod 256):
  BREAK, A5 5A, image, ck   'K' = image kept, table cleared, chip held.   (fpga/host/load.py's frame)
  'R' t0..t7 ck             t_i = {pace, 0, mode[1:0], chip_pin[3:0]} for board pin i
  'F' nH nL entries ck      n 5-byte entries: off[23:16] off[15:8] off[7:0] {mark,00000,tag} byte
  THE FEED'S PACING (12-13): a config with `pace` (board_pin, edge "fall") sets that pin's table
  bit 7: the glue then reads every offset as {N[23:12], d[11:0]} = d cycles after the pin's N-th
  fall since the release (an EDGE-PACED feed: I2C, whose clock the bus's pull-ups stretch). No
  `pace` = time-paced, as every config before. The readback's table shows the bit; the record
  names the mode (`feed_mode`). An edge-paced config cannot loop.
  'G' flags                 bit 0 = loop; (12-25) bit 1 = LIVE (below); (12-21) bit 2 = SEQ (the
                            glue's content engine runs; bit 1 on a2/glue-repeat's glue before the merge)
  'M' AH AL NS sc NH NL e ck  (12-21) THE SONG for the content engine (pe_bench_song): a config
                            with `song` (a hex file of the payload, AH .. the last entry) sends it
                            after 'R' and before 'F' (its feed's SYN entries -- flag bit 3 -- are
                            refused without it) and runs 'G' with bit 2. A new load clears it.
  '?'                       'K' t0..t7 FLH FLL IMGCK STATUS RUNST ck
  'B'                       (12-14) 'K', the chip's 512 store bytes, ck (a SNIFF run's results image)
  once-run end              'S' STATUS after the lane-0 RX bytes
THE PIT WIDTH TESTS (12-14, fpga/host/pitw.py; configs pitw_*): a SNIFF image; a config with `gen`
(board_pin) sets that pin's table bit 6 -- the glue's pulse generator drives the pad from the feed's
LEVEL entries (flag bit 5) and the pad is the routed chip input (the loopback, nothing wired). After
the once-run, `run` sends 'B', judges the results image with pitw.judge (the tolerance from s, the
60 MHz clock and, for the Pico's steps, its ppm budget) and, for the loopback, compares the width
record byte for byte with the config's `sim_record` (the simulation's).

BOARD PINS (index 0..7): J11 B20, J11 A20, AA20 (SD CLK), AB21 (SD CMD, 4.7k pull-up), AB18 (DAT0),
AA18 (DAT1), AB22 (DAT2), AA21 (DAT3).  CHIP PINS: uio[0..7] = 0..7, uo_out[0..3] = 8..11.

A RUN COUNTS only if: every reply is 'K'; a once-run ends with the 'S' trailer; status has no
underrun (bit 1), TX-full (bit 4) or CONFIG_ERR (bit 5); RUNST has no late push (bit 5) and no
glue FIFO overflow (bit 6); the readback's table / feed length / image checksum are what was sent;
and the PC's bytes pass the config's PART judge:
  * `expect_pc` -- ONLY where the real part's answer is known in advance (the W25Q128's JEDEC ID
    EF 40 18, from its datasheet and the 12-11 bench): the PC's first bytes equal it;
  * `part_judge` -- the name of a judge in fpga/host/part_judges.py that checks the part's OWN
    correctness on the PC's bytes (a FRAM read-back equals what was written; a DS18B20 ROM and
    scratchpad pass their CRC-8; a PHY's ID registers carry its datasheet OUI / model).
  The simulation's bytes are kept in the config as `sim_pc` (information only: they are the
  simulated peer's, not the part's) and are never a pass rule on the bench.
Protocol-level judging of the pins (a DSLogic capture) is the program's own judge, run on the
capture afterwards (fpga/host/capture_judge.py).

THE RECORD (docs/HW_VALIDATION_PLAN.md §0 step 5): repo-relative paths only; the worktree's commit,
branch and `HEAD:src` / `HEAD:fpga/rtl` trees and any uncommitted change under src/, fpga/rtl/,
fpga/bench/switchboard/, fpga/host/ or fpga/bench/pico/; the bitstream's sha256 and size; the programming log's
lines; the build log's lines (when given); the image / feed / table hashes; every byte the PC got;
the readback; the part judge's details; the verdict.

Needs pyserial. Written 12-10 (agent 2), desk only: NOT YET RUN ON THE BOARD.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "test"))
sys.path.insert(0, HERE)

BAUD = 115200
BREAK_S = 0.05                 # > the glue's 20 ms BREAK threshold (load.py's value)
REPLY_S = 2.0                  # a 'K' / 'E' reply; the load's 512 bytes take ~45 ms to send
DRAIN_IDLE_S = 0.3             # a once-run's output is over when nothing arrives for this long
RUN_TIMEOUT_S = 10.0
LOOP_DEFAULT_S = 30.0          # a loop config's run when --seconds is not given           # ... or after this long in all (a once-run is microseconds)
PROGS_DIR = os.path.join(ROOT, "fpga", "bench", "switchboard", "progs")
DEFAULT_BIT = os.path.join(ROOT, "fpga", "build", "pa100t_bench", "pa100t_bench.bit")

BOARD_PINS = ["J11 B20", "J11 A20", "AA20 SD-CLK", "AB21 SD-CMD", "AB18 DAT0",
              "AA18 DAT1", "AB22 DAT2", "AA21 DAT3"]
MODES = {"OFF": 0, "IN": 1, "PP": 2, "OD": 3}
MODE_NAMES = {v: k for k, v in MODES.items()}
STATUS_BITS = {1: "UNDERRUN", 4: "TX-FULL", 5: "CONFIG_ERR"}
RUNST_BITS = ["live", "ended", "loop", "table_ok", "img_ok", "late", "fifo_ovf", "feed_mark"]


# ------------------------------------------------------------------ frames (pure, testable)
def ck(payload):
    return (-sum(payload)) & 0xFF


def tbyte(mode, pin):
    return ((mode & 3) << 4) | (pin & 0xF)


#: the table byte's PACING bit (12-13, the edge-paced feed): the glue counts this board pin's falls
PACE_BIT = 0x80
#: the table byte's GEN bit (12-14): the glue's pulse generator drives this (IN) board pin's pad
GEN_BIT = 0x40


def table_str(t):
    return ", ".join("%s=%s%s%s%s" % (BOARD_PINS[i], MODE_NAMES[(b >> 4) & 3],
                                      "" if (b >> 4) & 3 == 0 else ":%d" % (b & 0xF),
                                      " +PACE" if b & PACE_BIT else "", " +GEN" if b & GEN_BIT else "")
                     for i, b in enumerate(t))


def pace_of(table):
    """the pacing board pin of a table (bit 7), or None: None = a TIME-PACED feed"""
    p = [i for i, b in enumerate(table) if b & PACE_BIT]
    return p[0] if p else None


def feed_mode(table):
    """the record's name for how the feed is paced"""
    p = pace_of(table)
    return "time-paced" if p is None else \
        "edge-paced: falls of board pin %d (%s), offsets {N[23:12], d[11:0]}" % (p, BOARD_PINS[p])


def frame_load(img, bad=False):
    return b"\xA5\x5A" + bytes(img) + bytes([(ck(img) + (1 if bad else 0)) & 0xFF])


def frame_r(table, bad=False):
    assert len(table) == 8
    return b"R" + bytes(table) + bytes([(ck(table) + (1 if bad else 0)) & 0xFF])


def frame_f(wire_entries, bad=False):
    """wire_entries: the 5-byte entries already on the wire (fpga/sim/bench_feed.wire)"""
    n = len(wire_entries) // 5
    assert len(wire_entries) == 5 * n
    body = bytes([(n >> 8) & 0xFF, n & 0xFF]) + bytes(wire_entries)
    return b"F" + body + bytes([(ck(body) + (1 if bad else 0)) & 0xFF])


#: (12-21) 'G' bit 2: SEQ, the content engine runs (pe_bench_core.v; LIVE_FLAG below is bit 1)
SEQ_FLAG = 0x04


def frame_g(loop=False, seq=False):
    return b"G" + bytes([(1 if loop else 0) | (SEQ_FLAG if seq else 0)])


def frame_m(payload, bad=False):
    """(12-21) the song: payload = AH AL NS scenes NH NL entries (bench_progs.AvMelody.payload)"""
    return b"M" + bytes(payload) + bytes([(ck(payload) + (1 if bad else 0)) & 0xFF])


def parse_store(got):
    """the 'B' answer ('K' + 512 bytes + ck) -> the 512 store bytes, or raise ValueError"""
    from pe_isa import STORE_BYTES                 # the store size from the one encoder
    if len(got) != STORE_BYTES + 2 or got[0:1] != b"K":
        raise ValueError("'B' answered %d bytes (%r...): want 'K' + %d + ck" % (len(got), got[:4], STORE_BYTES))
    if sum(got[1:]) & 0xFF:
        raise ValueError("'B': the store bytes + ck do not sum to 0")
    return bytes(got[1:1 + STORE_BYTES])


def parse_readback(rb):
    """the 15-byte '?' answer -> dict, or raise ValueError"""
    if len(rb) != 15 or rb[0:1] != b"K":
        raise ValueError("readback %r: want 'K' + 14 bytes" % rb.hex())
    if sum(rb[1:]) & 0xFF:
        raise ValueError("readback %s: checksum does not sum to 0" % rb.hex())
    runst = rb[13]
    return dict(table=list(rb[1:9]), feed_len=(rb[9] << 8) | rb[10], img_ck=rb[11],
                status=rb[12], runst=runst,
                flags={name: bool((runst >> i) & 1) for i, name in enumerate(RUNST_BITS)})


def status_problems(status):
    return ["status bit %d: %s" % (b, n) for b, n in STATUS_BITS.items() if (status >> b) & 1]


# ------------------------------------------------------------------ files
def read_hex_bytes(path):
    with open(path, encoding="ascii") as fh:
        return bytes(int(t, 16) for t in fh.read().split() if not t.startswith("//"))


def sha256(path):
    if not path or not os.path.isfile(path):
        return None
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for blk in iter(lambda: fh.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def sha256_text(path):
    """a text file's sha256 over LF line ends (the repo's git bytes: a CRLF checkout under
    core.autocrlf hashes the same -- the 12-07 frozen-sha lesson)"""
    if not path or not os.path.isfile(path):
        return None
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read().replace(b"\r\n", b"\n")).hexdigest()


def load_config(path):
    with open(path, encoding="utf-8") as fh:
        cfg = json.load(fh)
    base = os.path.dirname(os.path.abspath(path))
    import load as L                                   # fpga/host/load.py: size + MAGIC checks
    img = L.read_image(os.path.join(base, cfg["image"]), sniff_ok=bool(cfg.get("pitw")))
    feed = read_hex_bytes(os.path.join(base, cfg["feed"])) if cfg.get("feed") else b""
    table = [tbyte(MODES[m], p) for m, p in cfg["table"]]
    if cfg.get("song"):
        # (12-21) the content engine's song ('M'), sent after 'R'; the run's 'G' has bit 1 (SEQ)
        cfg["_song"] = read_hex_bytes(os.path.join(base, cfg["song"]))
        if cfg.get("phases") or cfg.get("pace"):
            raise ValueError("%s: a song with phases / an edge-paced feed is not supported" % path)
    if cfg.get("pace"):
        # EDGE-PACED (12-13): the feed's offsets are {edge N, delay d} on this board pin's falls
        if cfg["pace"].get("edge", "fall") != "fall" or not 0 <= cfg["pace"]["board_pin"] < 8:
            raise ValueError("%s: pace %r: a board pin 0..7 and edge 'fall' only" % (path, cfg["pace"]))
        if cfg.get("loop"):
            raise ValueError("%s: an edge-paced feed cannot loop (the glue refuses 'G' loop)" % path)
        table[cfg["pace"]["board_pin"]] |= PACE_BIT
    if cfg.get("gen"):
        # THE GLUE'S PULSE GENERATOR (12-14): an IN pin whose pad the glue drives from LEVEL entries
        gp = cfg["gen"]["board_pin"]
        if not 0 <= gp < 8 or gp == 3 or (table[gp] >> 4) & 3 != MODES["IN"] or table[gp] & 0x8:
            raise ValueError("%s: gen %r: an IN entry on a uio pin, not board pin 3" % (path, cfg["gen"]))
        table[gp] |= GEN_BIT
    if cfg.get("phases"):
        # a phased config: phases[0]'s feed IS cfg["feed"] (the refusal test and readbacks use it)
        # A phase may carry its own `image` (a reload: BREAK, load, 'R' again) and its own
        # `data_slots` (filled with the run's one set of fresh bytes)
        cfg["_phase_feeds"] = [dict(feed=read_hex_bytes(os.path.join(base, ph["feed"])),
                                    wait=float(ph.get("wait_after_s") or 0.0),
                                    img=L.read_image(os.path.join(base, ph["image"]))
                                    if ph.get("image") else img,
                                    slots=ph.get("data_slots") or [])
                               for ph in cfg["phases"]]
        if cfg["_phase_feeds"][0]["feed"] != feed or cfg["_phase_feeds"][0]["img"] != img:
            raise ValueError("%s: phases[0]'s feed / image are not the config's" % path)
    return cfg, img, feed, table


def fill_feed(feed, slots, data):
    """the wire feed (5-byte entries) with data[j % len(data)] as slot j's byte (entry byte 4);
    a slot past the feed, or on the mark entry, is refused"""
    f = bytearray(feed)
    n = len(f) // 5
    for j, i in enumerate(slots):
        if not 0 <= i < n - 1 or f[5 * i + 3] & 0x80:
            raise ValueError("data slot %d is not a push entry of this feed (%d entries)" % (i, n))
        f[5 * i + 4] = data[j % len(data)]
    return bytes(f)


def rel(path):
    """a repo-relative path with forward slashes (a CI gate on another machine can match it);
    a path outside the repo is kept as its base name only"""
    if not path:
        return None
    a = os.path.abspath(path)
    try:
        r = os.path.relpath(a, ROOT)
    except ValueError:                      # another drive
        return os.path.basename(a)
    return os.path.basename(a) if r.startswith("..") else r.replace(os.sep, "/")


# ------------------------------------------------------------------ provenance (the record)
#: the paths whose uncommitted changes would make the record's trees a lie about what ran
DIRTY_PATHS = ("src", "fpga/rtl", "fpga/bench/switchboard/pa100t_bench_top.v",
               "fpga/bench/switchboard/pa100t_bench.xdc", "fpga/bench/switchboard/build.tcl",
               "fpga/bench/switchboard/progs", "fpga/host",
               "fpga/bench/pico")             # the Pico peers' scripts: the far side of a run


def git(*args):
    try:
        r = subprocess.run(["git", "-C", ROOT] + list(args), capture_output=True, text=True,
                           timeout=30)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return r.stdout.strip() if r.returncode == 0 else None


def provenance():
    """the worktree's commit and the trees a bitstream is built from (audit #6)"""
    dirty = git("status", "--porcelain", "--", *DIRTY_PATHS)
    return dict(commit=git("rev-parse", "HEAD"), branch=git("rev-parse", "--abbrev-ref", "HEAD"),
                src_tree=git("rev-parse", "HEAD:src"), glue_tree=git("rev-parse", "HEAD:fpga/rtl"),
                uncommitted=[l for l in (dirty or "").splitlines() if l.strip()])


#: Vivado's own success line for a JTAG configuration (Labtools 27-3164)
STARTUP_HIGH = "End of startup status: HIGH"


def prog_log_check(path, bit):
    """the JTAG programming log (fpga/pa100t/program.tcl's) -> (lines kept, problems). The
    log must name --bit's file at --bit's size, show the device IDCODE, and Vivado's DONE-high
    line: proof the board was configured with THIS bitstream, not just that the file exists."""
    p, keep = [], {}
    if not path or not os.path.isfile(path):
        return keep, ["programming log %r not found" % path]
    with open(path, encoding="utf-8", errors="replace") as fh:
        lines = fh.read().splitlines()
    bl = [l.strip() for l in lines if l.startswith("PE_PROGRAM: bitstream")]
    il = [l.strip() for l in lines if l.startswith("PE_PROGRAM: device")]
    ok = [l.strip() for l in lines if STARTUP_HIGH in l]
    keep = dict(file=rel(path), sha256=sha256_text(path), bitstream_line=bl[-1] if bl else None,
                device_line=il[-1] if il else None, startup_line=ok[-1] if ok else None)
    if not bl:
        p.append("programming log: no 'PE_PROGRAM: bitstream' line")
    else:
        m = re.match(r"PE_PROGRAM: bitstream (.+?) \((\d+) bytes", bl[-1])
        if not m:
            p.append("programming log: cannot parse %r" % bl[-1])
        else:
            if os.path.basename(m.group(1).replace("\\", "/")) != os.path.basename(bit):
                p.append("programming log names %s, not --bit %s"
                         % (os.path.basename(m.group(1)), os.path.basename(bit)))
            if os.path.isfile(bit) and int(m.group(2)) != os.path.getsize(bit):
                p.append("programming log: %s bytes, --bit is %d bytes (a different build)"
                         % (m.group(2), os.path.getsize(bit)))
    if not il:
        p.append("programming log: no 'PE_PROGRAM: device ... IDCODE' line")
    elif "xc7a100t" not in il[-1]:
        p.append("programming log: the device is not an xc7a100t (%s)" % il[-1])
    if not ok:
        p.append("programming log: no '%s' line (Vivado's DONE-high)" % STARTUP_HIGH)
    return keep, p


def build_log_info(path, src_tree):
    """the switchboard build's Vivado log -> (kept lines, problems). Builds from 12-11 on print
    `PE_BENCH: src tree <sha>` (build.tcl); an older log has none, recorded as unverified."""
    if not path:
        return None, []
    if not os.path.isfile(path):
        return None, ["build log %r not found" % path]
    with open(path, encoding="utf-8", errors="replace") as fh:
        pl = [l.strip() for l in fh if l.startswith("PE_BENCH:")]
    keep = dict(file=rel(path), sha256=sha256_text(path), lines=pl, build_src_tree=None)
    p = []
    for l in pl:
        m = re.match(r"PE_BENCH: src tree ([0-9a-f]{40})", l)
        if m:
            keep["build_src_tree"] = m.group(1)
    if keep["build_src_tree"] is None:
        keep["note"] = "UNVERIFIED: this build predates build.tcl's src-tree line (12-11)"
    elif keep["build_src_tree"] != src_tree:
        p.append("the bitstream was built from src tree %s, this worktree's HEAD:src is %s"
                 % (keep["build_src_tree"], src_tree))
    if any("***" in l for l in pl):
        p.append("the build log has a failed check: %s" % [l for l in pl if "***" in l][0])
    return keep, p


# ------------------------------------------------------------------ the part's pass rule
#: per program: what the REAL part is judged by (audit #1). `expect_pc` only where the part's
#: answer is known before the run; `part_judge` otherwise. A program with neither is judged on
#: its pins only (a DSLogic capture, fpga/host/capture_judge.py) -- its PC stream is empty.
PART = {
    "spiflash": dict(expect_pc="EF 40 18 EF 40 18 EF 40 18", part_judge="spiflash_jedec"),
    "i2cfram": dict(part_judge="i2c_fram_readback"),
    "ds18b20": dict(part_judge="ds18b20"),
    "lan8720": dict(part_judge="lan8720_mdio"),
    "spifram": dict(part_judge="spi_fram_rs64v"),
    "w25q": dict(part_judge="w25q_data"),
    "nec_rx": dict(part_judge="nec_rx"),
    "uartrx": dict(part_judge="uart_rx"),
    "can_ack": dict(part_judge="can_rx"),
    "uartrec": dict(part_judge="uart_rec"),
    "rs485": dict(part_judge="rs485"),
    "ina233": dict(part_judge="ina233"),
    "spitgt": dict(part_judge="spi_target"),
    "spitgt_1m": dict(part_judge="spi_target_miso"), "spitgt_m1": dict(part_judge="spi_target"),
    # (12-24) the mode-1 witness at 1 MHz, MISO only: spitgt_1m's part judge (the PC gets nothing)
    "spitgt_m1_1m": dict(part_judge="spi_target_miso"),
    # (12-22) SPI master MODE 3 on the W25Q128JV: the mode-0 programs' part judges, unchanged
    "spiflash_m3": dict(expect_pc="EF 40 18 EF 40 18 EF 40 18", part_judge="spiflash_jedec"),
    "w25q_m3": dict(part_judge="w25q_data"),
    # (12-23) SPI target modes 2 / 3: spitgt's part judge (the PC's MOSI bytes), unchanged
    "spitgt_m2": dict(part_judge="spi_target"), "spitgt_m3": dict(part_judge="spi_target"),
    # (12-23) B3b on the bench: the PC stream's four RX lanes, told apart by value (part_judges.b3b_rx)
    "b3b": dict(part_judge="b3b_rx"),
    "can_frames": dict(part_judge="can_rx"),
    # (12-25) PS/2 device -> host (bench_progs.Ps2Host): the Pico's keyboard frames, the bit stream re-sliced
    "ps2": dict(part_judge="ps2_rx"),
    # (12-25) UART receive at 230,400 (bench_progs.UartRx230): uart_rx's rule at its baud / gap
    "uartrx230": dict(part_judge="uart_rx230"),
    # (12-25) B31 SWD / B32 JTAG, the chip as the debug host: the emulated DP's / TAP's fixed answer, every read
    "swd": dict(part_judge="swd_dpidr"),
    "jtag": dict(part_judge="jtag_idcode"),
}

#: (12-22) THE CAPTURE DECIDES: programs whose chip record cannot show what the run is for. The
#: W25Q128JV answers in mode 0 AND mode 3 (datasheet rev F 6.1.1), so a mode-3 program that lost its
#: park word reads the same bytes: only SCK at every CS fall, off the DSLogic capture, is the mode.
#: `export` writes the reason into config.json; `run` then records verdict PENDING-CAPTURE (chip_verdict
#: PASS) instead of PASS, and only fpga/host/capture_judge.py attaching a JUDGED capture sets PASS / FAIL
#: (capture_judge.top_verdict).
CAPTURE_REQUIRED = {
    "spiflash_m3": "SPI mode 3 is proved only off the pins: SCK = 1 at every CS fall (the W25Q reads mode 0 "
                   "too); fpga/host/capture_judge.py on the DSLogic capture decides PASS",
    "w25q_m3": "SPI mode 3 is proved only off the pins: SCK = 1 at all 8 CS falls of the three phases (the "
               "W25Q reads mode 0 too); fpga/host/capture_judge.py on the DSLogic capture decides PASS",
    # (12-23) a mode-2 / mode-3 target image also reads its bytes under a mode-0 / mode-1 master (its change
    # edge is then the master's sample edge), and the chip's record holds MOSI only: the capture decides
    "spitgt_m2": "SPI mode 2 is proved only off the pins: SCK = 1 at every CS fall and every data change >= 1/4 "
                 "period from the SCK falls (the sample edge); fpga/host/capture_judge.py on the DSLogic capture "
                 "decides PASS",
    "spitgt_m3": "SPI mode 3 is proved only off the pins: SCK = 1 at every CS fall and every data change >= 1/4 "
                 "period from the SCK rises (the sample edge); fpga/host/capture_judge.py on the DSLogic capture "
                 "decides PASS",
    # (12-24) the mode-1 witness at 1 MHz, MISO only: the PC gets nothing, and a MISO-only PASS says nothing about
    # the mode -- only the capture shows it (and the PICO_SPI_SCK_M1 / _TCSS_M1 numbers come from it)
    "spitgt_m1_1m": "SPI mode 1 at 1 MHz is proved only off the pins: MISO-only, the PC gets no bytes; MOSI and MISO "
                    "sampled at every SCK fall (CPHA 1) and SCK within the 1 MHz limit; fpga/host/capture_judge.py on "
                    "the DSLogic capture decides PASS",
    "b3b": "the SPI target's MISO, the SPI master's frames and the UART tx bytes are judged only off the pins (the "
           "PC gets lane 4's bytes and the FF fill); fpga/host/capture_judge.py on the DSLogic capture decides PASS",
    # (12-25) Manchester TX: no part, no PC bytes -- the line code exists only on the pins
    **{p: "the Manchester frames (802.3 convention, B = NOT A, D5 DE AD BE from the SFD) exist only on the pins: no "
          "part on the line and the PC gets nothing; fpga/host/capture_judge.py on the DSLogic capture decides PASS"
       for p in ("manch10", "manch1")},
    # (12-25) IRIG-B + 1PPS: no part, no PC bytes -- the frames, the 1PPS and the lock exist only on the pins
    "irig": "the IRIG-B frames, the 1PPS and the lock to the Pico's PPS exist only on the pins (the PC gets nothing "
            "but the trailer); fpga/host/capture_judge.py on the DSLogic capture decides PASS",
}
PENDING = "PENDING-CAPTURE"

#: (12-15) THE FAULT RUNS: per program, the `run --fault NAME` names and the cfg flags each sets
#: for the part judge (fpga/host/part_judges.py reads them). The names are the PEER's own mode
#: names (fpga/bench/pico/: uart_sender.py mode=, ir_remote.py, can_frames.py), so the sheet's
#: Pico command and the bench command say the same word. `export` writes the program's entry into
#: config.json as "faults"; `run --fault` is validated against the CONFIG's "faults" (the config,
#: hashed into the record, is the rule) and records the name and the flags.
#:   uartrx / uartrec  badstop  every 50th frame's stop = 0      -> part_judges._uart_judge's lattice
#:   (+ uartrx230)
#:                     break    a BREAK before every 50th frame  -> (one record, the frame after it)
#:   nec_rx            badrepeat repeat codes with a 3.4 ms space -> nec_rx: broken repeats only
#:   can_frames        badcrc / stuff (every frame corrupted, the chip must not ACK: the Pico's
#:                     report) and fast / slow (+-1.5 % bit rate, every frame good and ACKed)
#:   ps2 (12-25)       badstop  sequence frame 1 (F0) sent with stop 0 too (ps2_device.py mode='badstop')
#:                     -> part_judges.ps2_rx: exactly those frames' stop 0
#:   swd (12-25)       badpar (the emulated DP's parity bit wrong), wrongid (DPIDR 0BC12477), jtagmode (the
#:                     Pico never takes the JTAG-to-SWD switch: no answer, ACK 111) -> part_judges.swd_dpidr
#:   jtag (12-25)      bypass (the TAP's reset instruction BYPASS: reads FFFFFFFE), wrongid (IDCODE 6BA00477)
FAULTS = {
    "uartrx": {"badstop": {"uart_badstop": True}, "break": {"uart_break": True}},
    "uartrec": {"badstop": {"uart_badstop": True}, "break": {"uart_break": True}},
    "uartrx230": {"badstop": {"uart_badstop": True}, "break": {"uart_break": True}},     # (12-25) uart_sender's
    "nec_rx": {"badrepeat": {"nec_badrepeat": True}},
    "can_frames": {m: {"can_fault": m} for m in ("badcrc", "stuff", "fast", "slow")},
    "ps2": {"badstop": {"ps2_badstop": True}},
    # (12-25) the Pico's swd_target.py / jtag_tap.py modes of the same name (part_judges.swd_dpidr / jtag_idcode)
    "swd": {"badpar": {"swd_badpar": True}, "wrongid": {"swd_wrongid": True}, "jtagmode": {"swd_silent": True}},
    "jtag": {"bypass": {"jtag_bypass": True}, "wrongid": {"jtag_wrongid": True}},
}
#: every flag a fault sets: it may come ONLY from --fault, never sit in a config itself
FAULT_FLAGS = sorted({k for f in FAULTS.values() for fl in f.values() for k in fl})

#: (12-15) the bench setup a config needs beyond its wiring sheet, written into config.json
SETUP = {
    "can_ack": "THE ACK RUN: the USB-CAN dongle in NORMAL mode sends the bench frame (ID 123h, DLC 2, "
               "A5 5A, 500 kbit/s); the chip's ACK is the dongle's TX-OK / no ACK-error report. "
               "No --fault (the dongle sends good frames only).",
    "can_frames": "THE PICO'S FRAMES (fpga/bench/pico/can_frames.py): the dongle in LISTEN-ONLY (or "
                  "off the bus), the Pico's GP2 -> transceiver 2 D, its R -> GP3, both transceivers "
                  "on one bus. The same chip program and table as can_ack. Start "
                  "can_frames.main(mode, n) with n large enough to outlast the 279.6 ms window, then "
                  "run; no --fault for mode 'ok', else --fault <mode>. The ACKs are the Pico's report "
                  "(CAN-FRAMES ... n/n ACKed: all for ok / fast / slow, none for badcrc / stuff).",
    "uartrx230": "THE PICO AT 230,400 BAUD (fpga/bench/pico/uart_sender.py baud=230400, gap=50, 12-25): the chip "
                 "pushes two PC bytes a frame and the PC link is 115,200, so the sender's gap must be >= 32 bits "
                 "(bench_progs.UartRx230.min_gap_bits at +3 %); 50 is the config's. --peer must name baud=230400 "
                 "and gap=50 (the capture judge reads them).",
    "ps2": "THE PICO AS THE KEYBOARD (fpga/bench/pico/ps2_device.py, 12-25): it sends run_ps2's frames 1C F0 1C 5A "
           "AA over and over (5A with a WRONG parity bit, every pass), open-drain on CLK / DATA with the 4.7k "
           "pull-ups to J11 3V3, at 12.5 kHz, for --seconds. Start it FIRST, then run within its time; "
           "--fault badstop with its mode 'badstop' (F0's stop 0 too).",
    "usb": "LOOPED (12-15): HI (chip pin 12, the 1.5k soft-attach pull-up on AB18) is up for the whole "
           "--seconds (default %d s), past a host's >= 100 ms attach debounce. The device program "
           "(test/usbdev.py) answers IN with NAK until the host feed loads its buffer (READY), and "
           "the glue takes no feed during a live run, so a host sees the attach, resets the bus and "
           "sends SETUP GET_DESCRIPTOR, which the program receives and ACKs; the IN data stage gets "
           "NAK and the host reports a descriptor-request failure. Attach + SETUP is what this run "
           "can show, not a full enumeration (that needs a feed during the run: a glue change)."
           % int(LOOP_DEFAULT_S),
    "swd": "(12-25) B31: THE PICO 2 AS A SINGLE-DROP SW-DP (fpga/bench/pico/swd_target.py: two PIO state machines "
           "on SWCLK's rises -- one takes the JTAG-to-SWD switch, one answers the request A5h with ACK OK, DPIDR "
           "2BA01477 and its parity). Start it FIRST (swd_target.main(mode, seconds)), then run within that time; "
           "no --fault for mode 'ok', else --fault <mode>. A real RP2040 / RP2350 does NOT answer this program "
           "(multi-drop SW-DPs: they need a dormant wake-up and a TARGETSEL the program does not send).",
    "jtag": "(12-25) B32: THE PICO 2 AS A TAP (fpga/bench/pico/jtag_tap.py: one PIO state machine on TCK's edges, "
            "Test-Logic-Reset selects IDCODE 4BA00477, TDO driven in Shift-DR only). Start it FIRST "
            "(jtag_tap.main(mode, seconds)), then run within that time; no --fault for mode 'ok', else --fault "
            "<mode>.",
    "usb_desc8": "HW-3 M1 (12-22), LOOPED: usb's wiring, image and table (the B17 sheet, unchanged). Every "
                 "3.33 ms the feed sends tag 2 0x01 (lowers a bus reset's fence) and reloads the response "
                 "buffer with DATA1 12 01 10 01 00 00 00 08 + CRC16 11 77 (the first 8 bytes of the device "
                 "descriptor; VID 1209 / PID 0001 = pid.codes' test PID, bytes 8-11, not sent in M1). So "
                 "after the host's SETUP GET_DESCRIPTOR(device) the IN that follows a load gets that DATA1 "
                 "packet instead of NAK; the host's ACK clears READY and the next pass reloads it. Expect "
                 "status TX-FULL (STATUS_ALLOWED). Judged on the wire: DSView's USB decode and USBPcap.",
}


#: (12-22) STATUS BITS A CONFIG EXPECTS, by program: the bit's name (STATUS_BITS) -> why. Written into
#: config.json by export; `run` refuses a config whose "status_allowed" is not exactly this table's
#: entry (a config cannot excuse a bit by itself), drops ONLY the named bits from the verdict, and
#: keeps the raw status in the record. Every other bit is still a FAIL.
STATUS_ALLOWED = {
    "usb_desc8": {"TX-FULL": "EXPECTED (HW-3 M1): the looped feed re-sends the buffer load every 3.33 ms; "
                             "the chip REFUSES every tag-3 byte while READY (the unACKed packet is kept) "
                             "and before the USB lane is live tag 2 / 3 are plain 2-deep queues -- both "
                             "set the sticky TX-full by design. The run is judged on the wire "
                             "(DSView / USBPcap), not by this bit."},
}


def allowed_status(cfg):
    """the config's "status_allowed" names, checked against STATUS_ALLOWED (ValueError otherwise)"""
    got, want = cfg.get("status_allowed"), STATUS_ALLOWED.get(cfg.get("program"))
    if got != want:
        raise ValueError("%s: status_allowed %r is not bench.STATUS_ALLOWED's %r (re-export the config)"
                         % (cfg.get("program"), got, want))
    bad = sorted(set(want or {}) - set(STATUS_BITS.values()))
    if bad:
        raise ValueError("%s: status_allowed names %s, not a STATUS_BITS name" % (cfg.get("program"), bad))
    return sorted(want or {})


def apply_fault(cfg, name):
    """`run --fault NAME` -> the cfg flags it sets (cfg updated), or ValueError. NAME must be one
    of the config's own "faults"; a fault flag already in the config is refused (it would make
    every run of that config a fault run)."""
    stray = [k for k in FAULT_FLAGS if k in cfg]
    if stray:
        raise ValueError("%s: fault flag(s) %s in the config itself -- faults come from --fault only"
                         % (cfg.get("program"), stray))
    if name is None:
        return None
    allowed = cfg.get("faults") or {}
    if name not in allowed:
        raise ValueError("--fault %r: %s allows %s" % (name, cfg.get("program"),
                                                       sorted(allowed) or "no fault"))
    flags = dict(allowed[name])
    cfg.update(flags)
    return flags


# ------------------------------------------------------------------ export (the one sim)
def cmd_export(a):
    sys.path.insert(0, os.path.join(ROOT, "fpga", "sim"))
    import tempfile
    import bench_feed as BF
    tmp = tempfile.mkdtemp(prefix="pe_benchexport_")
    d = BF.derive(a.prog, tmp)
    if d["problems"] or len(d["entries"]) < (1 if d.get("rx_only") else 2):
        print("*** %s: schedule problems %s" % (a.prog, d["problems"] or ["no push recorded"]))
        return 1
    out = os.path.join(a.out or PROGS_DIR, a.prog)
    os.makedirs(out, exist_ok=True)
    img = read_hex_bytes(d["img"])
    with open(os.path.join(out, "image.hex"), "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%02x\n" % b for b in img))
    if d.get("loop_point") is not None:
        BF.write_hex(os.path.join(out, "feed.hex"), d["entries"], d["loop_point"])
    else:
        BF.write_hex(os.path.join(out, "feed.hex"), d["entries"])
    part = PART.get(a.prog, {})
    cfg = dict(program=a.prog, image="image.hex", feed="feed.hex",
               table=[[MODE_NAMES[(b >> 4) & 3], b & 0xF] for b in d["table"]],   # (PACE / GEN: their keys)
               run_cycles=d["ncyc"], pushes=len(d["entries"]) - 1,
               expect_pc=part.get("expect_pc"), part_judge=part.get("part_judge"),
               data_slots=d.get("data_slots") or None,
               data_len=len(d.get("data_pos") or []) or None, data_mask=d.get("data_mask"),
               sim_pc=" ".join("%02X" % x for x in d["direct_rx"][:32]) or None,
               note="exported by fpga/host/bench.py from the program's simulation "
                    "(fpga/sim/bench_feed.py). sim_pc = that run's first lane-0 RX bytes: the "
                    "SIMULATED peer's, information only. expect_pc (the real part's known answer) "
                    "and part_judge (fpga/host/part_judges.py) are the bench's pass rules.")
    if d.get("pace"):
        # EDGE-PACED (12-13): the glue paces the feed on this board pin's falls (table bit 7)
        cfg["pace"] = dict(board_pin=d["pace"]["board_pin"], chip_pin=d["pace"]["chip_pin"],
                           edge="fall", offsets="N[23:12] = the glue's fall count, d[11:0] = cycles "
                                                "after it (N = 0: the release)")
    if d.get("song"):
        # (12-21) THE CONTENT ENGINE'S SONG: the 'M' payload, one byte a line (run sends it, 'G' bit 2)
        with open(os.path.join(out, "song.hex"), "w", encoding="ascii", newline="\n") as fh:
            fh.write("".join("%02x\n" % b for b in d["song"]))
        cfg.update(song="song.hex", seq=True)
    if d.get("loop_point") is not None or d.get("loop_mark_only") or d.get("loop_analytic"):
        # a LOOP config: `bench.py run` loops it (--seconds S, default LOOP_DEFAULT_S)
        cfg.update(loop=True, loop_point=d.get("loop_point"), loop_period_cycles=d["loop_period"])
    if a.prog == "window":
        import bench_progs as BP
        W = BP.WindowPeer
        # the bounds the switchboard sim measured (board-pin cycles A fall -> B fall): the Pico's
        # window_peer.main(window_lo_cycles, window_hi_cycles, margin > window_band, ...)
        cfg.update(window_lo_cycles=W.SIM_LO, window_hi_cycles=W.SIM_HI, window_band=W.BAND,
                   window_derived=[W.GAP + W.LO, W.GAP + W.HI])
    if d.get("pitw"):
        # THE PIT WIDTH TESTS (12-14): the test's expectation and, for the loopback, the record the
        # simulation predicts (run_bench_core checks the chip's equals it, bit for bit)
        import pitw as PW
        t = PW.TESTS[d["pitw"]]
        if t["src"] == "loop":
            cfg["gen"] = dict(board_pin=PW.BOARD_PIN_LB, note="the glue's pulse generator drives this pad "
                              "(table bit 6); nothing may be wired to it")
        rec, _res = PW.predict(t)
        cfg["pitw"] = dict(test=d["pitw"], src=t["src"], s=t["s"], budget_b=t["b"], wire=PW.WIRE,
                           expect=t["expect"], pico_step=t["step"] if t["src"] == "pico" else None,
                           mark_cycles=PW.mark_cycles(t),
                           sim_record=(rec[PW.REC_AT - 40 + 10 * PW.WIRE:][:10].hex()
                                       if (rec is not None and t["src"] == "loop") else None),
                           tolerance="loop: 1 tick; pico: 1 + (%d + W x %d ppm) / 2^s ticks; a BIN mean "
                                     "+ 1/16" % (PW.EDGE_CYC, PW.PPM))
        if t.get("note"):                # (V21-9) what the test shows, and the real part on the line
            cfg["pitw"]["what"] = t["note"]
        if t.get("part"):
            cfg["pitw"]["part"] = t["part"]
        cfg["note"] = ("a SNIFF run (fpga/host/pitw.py): after the once-run `run` reads the chip's store "
                       "('B') and judges the width record of uio[%d]" % PW.WIRE)
    if a.prog == "lan8720":
        import bench_progs as BP
        cfg["mdio_plan"] = BP.MdioLAN8720.plan()       # the part judge's per-address read plan
    if d.get("phases"):
        # a phased program: phase n's feed in feed.hex / feed<n>.hex, its receive map (the part
        # judge places the PC's bytes with it), the host's wait after it
        cfg["phases"] = []
        waits = d["wait_s"] if isinstance(d["wait_s"], list) else \
            [d["wait_s"]] * (len(d["phases"]) - 1) + [0.0]
        for n, ph in enumerate(d["phases"]):
            fn = "feed.hex" if n == 0 else "feed%d.hex" % (n + 1)
            if n:
                BF.write_hex(os.path.join(out, fn), ph["entries"])
            pc = dict(feed=fn, run_cycles=ph["ncyc"], pushes=len(ph["entries"]) - 1,
                      wait_after_s=waits[n] if n < len(d["phases"]) - 1 else 0.0,
                      sim_pc=" ".join("%02X" % x for x in ph["direct_rx"][:48]))
            if ph.get("rxmap"):
                pc["rxmap"] = [list(r) for r in ph["rxmap"]]
            if ph.get("img") and read_hex_bytes(ph["img"]) != img:
                iname = "image%d.hex" % (n + 1)
                with open(os.path.join(out, iname), "w", encoding="ascii", newline="\n") as fh:
                    fh.write("".join("%02x\n" % b for b in read_hex_bytes(ph["img"])))
                pc["image"] = iname
            elif n:
                pc["image"] = "image.hex"
            if ph.get("data_slots"):
                pc["data_slots"] = ph["data_slots"]
                cfg["data_len"] = len(ph.get("data_pos") or []) or cfg.get("data_len")
            cfg["phases"].append(pc)
    if a.prog in FAULTS:                               # (12-15) the `run --fault` names
        cfg["faults"] = FAULTS[a.prog]
    if a.prog in SETUP:
        cfg["setup"] = SETUP[a.prog]
    if a.prog in CAPTURE_REQUIRED:                     # (12-22) the capture decides PASS
        cfg["capture_required"] = CAPTURE_REQUIRED[a.prog]
    if d.get("run_s_max"):                             # (12-25) a long once-run: run waits this long for 'S'
        cfg["run_s_max"] = d["run_s_max"]
    if a.prog in STATUS_ALLOWED:                       # (12-22) the status bits this config expects
        cfg["status_allowed"] = STATUS_ALLOWED[a.prog]
    with open(os.path.join(out, "config.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(cfg, fh, indent=2)
        fh.write("\n")
    mk = d["entries"][-1][0]
    print("%s -> %s: %d pushes + mark at %s, table [%s], %s, expect_pc %s"
          % (a.prog, out, cfg["pushes"],
             "fall %d + %d" % (mk >> 12, mk & 0xFFF) if d.get("pace") else mk,
             table_str(d["table"]), feed_mode(d["table"]), cfg["expect_pc"]))
    return 0


# ------------------------------------------------------------------ the board link
class Link:
    def __init__(self, port, dry=False):
        self.dry, self.log = dry, []
        if dry:
            self.s = None
        else:
            import serial
            self.s = serial.Serial(port, BAUD, timeout=0.05)
            self.s.reset_input_buffer()

    def close(self):
        if self.s:
            self.s.close()

    def send(self, what, data):
        self.log.append((what, data.hex()))
        if self.dry:
            print("  %-10s %4d bytes: %s%s" % (what, len(data), data[:24].hex(" "),
                                              " ..." if len(data) > 24 else ""))
            return
        self.s.write(data)
        self.s.flush()

    def brk(self):
        self.log.append(("BREAK", ""))
        if self.dry:
            print("  BREAK      %d ms" % (BREAK_S * 1000))
            return
        self.s.send_break(duration=BREAK_S)
        time.sleep(0.01)
        self.s.reset_input_buffer()

    def read(self, n, timeout=REPLY_S):
        if self.dry:
            return b"K" * n if n == 1 else b""
        got, t0 = b"", time.time()
        while len(got) < n and time.time() - t0 < timeout:
            got += self.s.read(n - len(got))
        return got

    def drain(self, idle=DRAIN_IDLE_S, total=RUN_TIMEOUT_S, hold=False, first_s=2.0):
        """hold=True (a LOOP run): read for the whole `total`, never stop early -- a loop program
        that sends the PC nothing (the I2S tone, WS2812, ...) must still run its full --seconds.
        first_s (12-25): how long to wait for the FIRST byte (default 2 s, as before); a once-run that is
        long and silent until its 'S' trailer (IRIG-B: up to 1 s for the reference + ~3 s) passes its
        config's run_s_max + 1 (cmd_run)."""
        if self.dry:
            return b""
        got, t0, last = b"", time.time(), time.time()
        while time.time() - t0 < total:
            b = self.s.read(256)
            if b:
                got += b
                last = time.time()
            elif hold:
                continue
            elif got and time.time() - last > idle:
                break
            elif not got and time.time() - t0 > first_s:
                break
        return got

    def cmd(self, what, data, want=b"K"):
        self.send(what, data)
        r = self.read(1)
        ok = self.dry or r == want
        print("  %-10s -> %r%s" % (what, r, "" if ok else "  *** want %r" % want))
        return r, ok

    def readback(self):
        self.send("?", b"?")
        if self.dry:
            return None
        rb = self.read(15)
        return parse_readback(rb)


def load_route_feed(L, img, table, feed, song=None):
    """the setup every run and the refusal test share: BREAK + load, 'R', ('M' with a song), 'F'"""
    probs = []
    L.brk()
    for what, data in (("LOAD", frame_load(img)), ("R", frame_r(table))) + \
            ((("M", frame_m(song)),) if song else ()) + \
            ((("F", frame_f(feed)),) if feed else ()):
        r, ok = L.cmd(what, data)
        if not ok:
            probs.append("%s answered %r" % (what, r))
    return probs


def check_readback(rb, img, table, feed, after_run, allowed=()):
    """`allowed` (12-22): STATUS_BITS names the config expects (allowed_status); only those drop"""
    p = []
    if rb is None:
        return p
    if rb["table"] != table:
        p.append("readback table [%s] != sent [%s]" % (table_str(rb["table"]), table_str(table)))
    if rb["feed_len"] != len(feed) // 5:
        p.append("readback feed length %d != sent %d" % (rb["feed_len"], len(feed) // 5))
    if rb["img_ck"] != ck(img):
        p.append("readback image checksum %02X != sent %02X" % (rb["img_ck"], ck(img)))
    if not rb["flags"]["img_ok"] or not rb["flags"]["table_ok"]:
        p.append("readback img_ok / table_ok not set (%s)" % rb["flags"])
    if after_run:
        p += [x for x in status_problems(rb["status"]) if x.split(": ", 1)[1] not in allowed]
        if rb["flags"]["late"]:
            p.append("RUNST late: a push went out after its cycle -- the run does not count")
        if rb["flags"]["fifo_ovf"]:
            p.append("RUNST fifo_ovf: the glue's UART FIFO overflowed -- bytes lost")
    return p


# ------------------------------------------------------------------ run
def part_verdict(cfg, pc, loop):
    """the config's part judge on the PC's bytes -> (problems, details). `expect_pc` only where
    the real part's answer is known; `part_judge` for the part's own correctness."""
    p, det = [], {}
    want = cfg.get("expect_pc")
    if want and not loop:
        w = bytes.fromhex(want)
        det["expect_pc"] = want
        if pc[:len(w)] != w:
            p.append("PC bytes %s != the part's known answer %s" % (pc[:len(w)].hex(" ").upper(), want))
    name = cfg.get("part_judge")
    if name:
        import part_judges as PJ
        jp, jd = PJ.judge(name, pc, cfg)
        p += jp
        det[name] = jd
    return p, det


def _peer_kv(text):
    """--peer k=v,k=v -> dict; numbers become float (12-15: the Pico's asked settings in the record)"""
    out = {}
    for part in text.split(","):
        k, _, v = part.partition("=")
        if not k.strip() or not _:
            raise argparse.ArgumentTypeError("--peer wants k=v[,k=v]: %r" % part)
        try:
            out[k.strip()] = float(v)
        except ValueError:
            out[k.strip()] = v.strip()
    return out


def cmd_run(a):
    if not a.dry_run and not (a.record and a.prog_log):
        print("*** run: --record and --prog-log are required (only --dry-run runs without them)")
        return 2
    cfg, img, feed, table = load_config(a.config)
    try:
        fault_flags = apply_fault(cfg, a.fault)          # (12-15) --fault NAME: the config's own names
        st_allowed = allowed_status(cfg)                 # (12-22) the config's expected status bits
    except ValueError as e:
        print("*** run: %s" % e)
        return 2
    feed_template = feed
    phases = cfg.get("_phase_feeds") or [dict(feed=feed, wait=0.0, img=img,
                                             slots=cfg.get("data_slots") or [])]
    if any(ph["slots"] for ph in phases):
        # FRESH DATA FOR THIS RUN (v1's i2c_fram pattern): the program writes these bytes and
        # reads them back; the push schedule is the master's own clock, independent of them
        data = os.urandom(int(cfg.get("data_len") or 4)) if a.data is None else bytes.fromhex(a.data)
        if cfg.get("data_mask"):                       # a reserved bit (INA233 D4h bit 15)
            m = cfg["data_mask"]
            data = bytes(b & m[i % len(m)] for i, b in enumerate(data))
        for ph in phases:
            if ph["slots"]:
                ph["feed"] = fill_feed(ph["feed"], ph["slots"], data)
        feed = phases[0]["feed"]
        cfg["data_written"] = data.hex(" ").upper()
        print("  data written this run: %s (feed slots %s)"
              % (cfg["data_written"], [ph["slots"] for ph in phases]))
    print("RUN %s on %s%s" % (cfg.get("program", a.config), a.port, " (dry run)" if a.dry_run else ""))
    if a.fault:
        print("  FAULT %s: the part judge's flags %s" % (a.fault, fault_flags))
    print("  table: %s" % table_str(table))
    print("  feed: %d entries, %s, image ck %02X" % (len(feed) // 5, feed_mode(table), ck(img)))
    prov = provenance()
    probs = []
    plog, pp = (None, []) if a.dry_run else prog_log_check(a.prog_log, a.bit)
    blog, bp = build_log_info(a.build_log, prov["src_tree"])
    probs += pp + bp
    if any(l[3:].startswith("src") for l in prov["uncommitted"]):
        probs.append("src/ has uncommitted changes: the record's src tree is not what is on disk")
    rec = dict(program=cfg.get("program"), config=rel(a.config), config_sha256=sha256_text(a.config),
               when=time.strftime("%Y-%m-%dT%H:%M:%S"), port=a.port, provenance=prov,
               bitstream=rel(a.bit), bitstream_sha256=sha256(a.bit),
               bitstream_bytes=os.path.getsize(a.bit) if os.path.isfile(a.bit) else None,
               program_log=plog, build_log=blog,
               image_sha256=hashlib.sha256(img).hexdigest(),
               feed_sha256=hashlib.sha256(feed).hexdigest(),
               feed_template_sha256=hashlib.sha256(feed_template).hexdigest(),
               data_written=cfg.get("data_written"),
               fault=a.fault, fault_flags=fault_flags, status_allowed=st_allowed or None,
               peer=a.peer,
               table=[b for b in table], table_str=table_str(table),
               feed_mode=feed_mode(table), pace=cfg.get("pace"), loop=a.loop,
               seconds=a.seconds if a.loop else None,
               capture=None, capture_note="hashed and judged afterwards by fpga/host/capture_judge.py "
                                          "(DSView saves the .dsl after the run)")
    if cfg.get("_song"):                               # (12-21) only a song config's record has it
        rec["song_sha256"] = hashlib.sha256(cfg["_song"]).hexdigest()
    # PHASES (a 1-Wire Convert T; a flash erase / program / read, 12-11): a feed per phase -- and
    # optionally its own image (a reload: BREAK, load, 'R' again) -- each a once-run, with a host
    # wait after it (the chip HELD, every pad OFF: an open-drain bus idles high)
    if cfg.get("loop") and not a.loop:
        a.loop = True
        print("  a LOOP config: looped")
    if a.loop and a.seconds is None:
        a.seconds = LOOP_DEFAULT_S
    rec.update(loop=a.loop, seconds=a.seconds if a.loop else None)
    if a.loop and len(phases) > 1:
        print("*** run: --loop with a phased config")
        return 2
    if a.loop and pace_of(table) is not None:
        print("*** run: --loop with an edge-paced feed (the glue refuses 'G' loop with a pacing pin)")
        return 2
    rec["phases"] = [dict(feed_sha256=hashlib.sha256(ph["feed"]).hexdigest(),
                          image_sha256=hashlib.sha256(ph["img"]).hexdigest(), wait_after_s=ph["wait"])
                     for ph in phases] if len(phases) > 1 else None
    L = Link(a.port, a.dry_run)
    try:
        if probs and not a.dry_run:
            raise RuntimeError("provenance")
        pcs = []
        cur_img = None
        for n, ph in enumerate(phases):
            pfeed, wait_s, pimg = ph["feed"], ph["wait"], ph["img"]
            tag = "phase %d: " % (n + 1) if len(phases) > 1 else ""
            if pimg != cur_img:
                probs += [tag + x for x in load_route_feed(L, pimg, table, pfeed, cfg.get("_song"))]
                cur_img = pimg
            else:
                r, ok = L.cmd("F", frame_f(pfeed))
                if not ok:
                    probs.append(tag + "F answered %r" % r)
            rb0 = L.readback()
            probs += [tag + "before G: " + x for x in check_readback(rb0, pimg, table, pfeed, False)]
            if probs and not a.dry_run:
                raise RuntimeError("setup failed")
            r, ok = L.cmd("G", frame_g(a.loop, seq=bool(cfg.get("_song"))))
            if not ok:
                probs.append(tag + "G answered %r" % r)
                raise RuntimeError("G refused")
            if a.loop:
                t_loop = time.time()
                out = L.drain(idle=a.seconds + 1, total=a.seconds, hold=True) if not a.dry_run else b""
                print("  loop ran %.1f s" % (time.time() - t_loop))
                rec["loop_ran_s"] = round(time.time() - t_loop, 2)
                L.brk()                                     # stops the chip, pads OFF
                pc, st = out, None
            else:
                ws = float(cfg.get("run_s_max") or 0)         # (12-25) a long silent once-run (irig)
                out = L.drain(total=max(RUN_TIMEOUT_S, ws + 2.0), first_s=max(2.0, ws + 1.0)) if ws else L.drain()
                if not a.dry_run and (len(out) < 2 or out[-2:-1] != b"S"):
                    probs.append(tag + "no 'S' + status trailer at the run's end (got %d bytes)"
                                 % len(out))
                    pc, st = out, None
                else:
                    pc, st = out[:-2], (out[-1] if out else None)
            rb = L.readback()
            if rb is not None:
                probs += [tag + x for x in check_readback(rb, pimg, table, pfeed, True, st_allowed)]
                if st is not None and rb["status"] != st:
                    probs.append(tag + "readback status %02X != trailer %02X" % (rb["status"], st))
            if cfg.get("pitw") and not a.dry_run:
                probs += [tag + x for x in pitw_verdict(L, cfg, rec)]
            elif cfg.get("pitw"):
                L.send("B", b"B")
            pcs.append(pc)
            if rec["phases"]:
                rec["phases"][n].update(pc_bytes=pc.hex(), trailer_status=st, readback=rb)
            print("  %sPC bytes (%d): %s%s" % (tag, len(pc), pc[:24].hex(" ").upper(),
                                               " ..." if len(pc) > 24 else ""))
            if rb is not None:
                print("  %sstatus %02X, runst %02X %s" % (tag, rb["status"], rb["runst"],
                      [k for k, v in rb["flags"].items() if v]))
            if wait_s and n < len(phases) - 1:
                print("  %swait %.2f s (the chip held, pads OFF)" % (tag, wait_s))
                if not a.dry_run:
                    time.sleep(wait_s)
        pc = b"".join(pcs)
        cfg["_phase_pc"] = pcs if len(phases) > 1 else None
        rec.update(pc_bytes=pc.hex(), trailer_status=st, readback=rb)
        # (12-23) the run's status for a part judge that needs it (b3b_rx: RX-drop, bit 6)
        cfg["_status"] = rb["status"] if rb is not None else st
        if not a.dry_run:
            jp, jd = part_verdict(cfg, pc, a.loop)
            probs += jp
            rec["part"] = jd
            for k, v in jd.items():
                print("  part judge %s: %s" % (k, v))
    except RuntimeError:
        pass
    finally:
        L.close()
    rec.update(problems=probs, verdict="DRY-RUN" if a.dry_run else ("PASS" if not probs else "FAIL"),
               frames=L.log if a.dry_run else None)
    if cfg.get("capture_required"):
        # (12-22) the chip record cannot show the run's point: PASS waits for the judged capture
        rec["capture_required"] = cfg["capture_required"]
        if rec["verdict"] == "PASS":
            rec.update(chip_verdict="PASS", verdict=PENDING)
            print("  chip PASS; %s: %s" % (PENDING, cfg["capture_required"]))
    for x in probs:
        print("  *** " + x)
    print("BENCH-RUN: %s" % rec["verdict"])
    if a.record and not a.dry_run:
        write_record(a.record, rec)
        print("  record: %s" % rel(a.record))
    return 0 if rec["verdict"] in ("PASS", "DRY-RUN", PENDING) else 1


def pitw_verdict(L, cfg, rec):
    """(12-14) the PIT width tests: 'B' -> the store -> pitw.judge (+ the loopback's sim_record)"""
    import pitw as PW
    L.send("B", b"B")
    got = L.read(PW.STORE_BYTES + 2, timeout=REPLY_S)
    try:
        store = parse_store(got)
    except ValueError as e:
        rec["pitw"] = dict(error=str(e))
        return [str(e)]
    t = PW.TESTS[cfg["pitw"]["test"]]
    p, det = PW.judge(store, t)
    # (V21-9) information only: the golden on the capture as read back (partial: pitw.S3_HEAD)
    sp, sd = PW.selfcheck(store)
    p += sp
    det.update(sd)
    want = cfg["pitw"].get("sim_record")
    got_rec = store[PW.REC_AT + PW.REC_BYTES * PW.WIRE:][:PW.REC_BYTES].hex()
    if want and got_rec != want:
        p.append("width record %s != the simulation's %s (the loopback is cycle-exact)" % (got_rec, want))
    rec["pitw"] = dict(store=store.hex(), results=PW.parse(store), judge=det, sim_record=want)
    print("  PIT width (%s): %s" % (cfg["pitw"]["test"], {k: v for k, v in det.items() if k != "record"}))
    return p


def write_record(path, rec):
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rec, fh, indent=2)
        fh.write("\n")


# ------------------------------------------------------------------ (12-25) the LIVE run
LIVE_FLAG = 0x02                 # 'G' bit 1 (pe_bench_core.v): pushes from the PC, the stream escaped
PQ_N = 16                        # pushes per 'P' (the glue's staging buffer)
ESC = 0xFE


def frame_g_live():
    return b"G" + bytes([LIVE_FLAG])


def frame_p(pushes, bad=False):
    """pushes [(byte, tag)] (at most PQ_N) -> 'P' n (tag byte) x n ck"""
    assert 1 <= len(pushes) <= PQ_N, len(pushes)
    body = bytes([len(pushes)]) + b"".join(bytes([tag & 3, b & 0xFF]) for b, tag in pushes)
    return b"P" + body + bytes([(ck(body) + (1 if bad else 0)) & 0xFF])


class LiveStream:
    """the LIVE run's PC stream (pe_bench_core.v): raw chip bytes, FE FE = a literal FE, FE 01 = a
    bus-reset notice, FE 'K' / FE 'E' = a 'P' reply. feed(bytes) -> [(kind, value)] with kind
    'byte' / 'reset' / 'reply' / 'bad'"""

    def __init__(self):
        self.esc = False

    def feed(self, data):
        out = []
        for b in data:
            if self.esc:
                self.esc = False
                out.append(("byte", ESC) if b == ESC else ("reset", None) if b == 0x01 else
                           ("reply", chr(b)) if b in (0x4B, 0x45) else ("bad", b))
            elif b == ESC:
                self.esc = True
            else:
                out.append(("byte", b))
        return out


def cmd_live(a):
    """B17 end to end: the chip enumerated by the PC it is plugged into, as a HID keyboard, with
    fpga/host/usb_responder.py playing the RP2040 (HOST_FIRMWARE FW-4..FW-7) through the glue's LIVE
    run. The device image and the B17 routing are progs/usb's; its looped feed is NOT sent (a LIVE run
    takes an empty feed). Ends when the text has been typed and every key report taken (+ 1 s), or
    after --seconds."""
    if not a.dry_run and not (a.record and a.prog_log):
        print("*** live: --record and --prog-log are required (only --dry-run runs without them)")
        return 2
    import usb_responder as UR
    if a.text is None:
        a.text = UR.JS_NOTE
    cfg, img, _feed, table = load_config(a.config)
    print("LIVE %s on %s%s: typing %r" % (cfg.get("program", a.config), a.port,
                                          " (dry run)" if a.dry_run else "", a.text))
    print("  table: %s" % table_str(table))
    prov = provenance()
    probs = []
    plog, pp = (None, []) if a.dry_run else prog_log_check(a.prog_log, a.bit)
    probs += pp
    if any(l[3:].startswith("src") for l in prov["uncommitted"]):
        probs.append("src/ has uncommitted changes: the record's src tree is not what is on disk")
    rec = dict(program=cfg.get("program"), mode="live", config=rel(a.config),
               config_sha256=sha256_text(a.config), when=time.strftime("%Y-%m-%dT%H:%M:%S"),
               port=a.port, provenance=prov, bitstream=rel(a.bit), bitstream_sha256=sha256(a.bit),
               bitstream_bytes=os.path.getsize(a.bit) if os.path.isfile(a.bit) else None,
               program_log=plog, image_sha256=hashlib.sha256(img).hexdigest(),
               table=[b for b in table], table_str=table_str(table), text=a.text, report_polls=a.report_polls,
               responder=rel(os.path.join(HERE, "usb_responder.py")),
               responder_sha256=sha256_text(os.path.join(HERE, "usb_responder.py")),
               capture=None, capture_note="hashed and judged afterwards by fpga/host/capture_judge.py "
                                          "(DSView saves the .dsl after the run)")
    resp = UR.Responder(text=a.text, type_after_polls=a.polls, polls_per_report=a.report_polls)
    st = LiveStream()
    raw, events, sent_p, refused_p = bytearray(), [], 0, 0
    L = Link(a.port, a.dry_run)
    t_end = None
    try:
        if probs and not a.dry_run:
            raise RuntimeError("provenance")
        probs += load_route_feed(L, img, table, b"")
        r, ok = L.cmd("F", frame_f(b""))               # an EMPTY feed: 'G' LIVE refuses any other
        if not ok:
            probs.append("F (empty) answered %r" % r)
        rb0 = L.readback()
        probs += ["before G: " + x for x in check_readback(rb0, img, table, b"", False)]
        if probs and not a.dry_run:
            raise RuntimeError("setup failed")
        r, ok = L.cmd("G", frame_g_live())
        if not ok:
            probs.append("G LIVE answered %r" % r)
            raise RuntimeError("G refused")
        if a.dry_run:
            L.send("P", frame_p(UR.V.ctl(UR.I.CTL_RST_ACK)))
            raise RuntimeError("dry run")
        queue, waiting = [], None                       # P frames to send; the one awaiting its reply
        t0 = time.time()
        while time.time() - t0 < a.seconds:
            data = L.s.read(L.s.in_waiting or 1)     # what has arrived, not a full 256 (12-26: 504 ms a report)
            if data:
                raw += data
            pushes = []
            for kind, v in st.feed(data):
                if kind == "byte":
                    pushes += resp.feed(v)
                elif kind == "reset":
                    events.append(("reset", round(time.time() - t0, 4)))
                    pushes += resp.on_reset()
                elif kind == "reply":
                    if waiting is None:
                        events.append(("reply_unexpected", v))
                    elif v == "K":
                        waiting = None
                    else:                               # refused: send the same frame again
                        refused_p += 1
                        queue.insert(0, waiting)
                        waiting = None
                else:
                    events.append(("bad_escape", v))
            for k in range(0, len(pushes), PQ_N):
                queue.append(frame_p(pushes[k:k + PQ_N]))
            if waiting is None and queue:
                waiting = queue.pop(0)
                L.s.write(waiting)
                L.s.flush()
                sent_p += 1
            done = (resp.typed and not resp.ep1 and resp.loaded is None and not queue and waiting is None)
            if done and t_end is None:
                t_end = time.time() + 1.0
            if t_end is not None and time.time() > t_end:
                break
        L.brk()                                         # stops the chip, pads OFF
        rec["ran_s"] = round(time.time() - t0, 2)
        rb = L.readback()
        if rb is not None:
            probs += check_readback(rb, img, table, b"", True)
        rec["readback"] = rb
    except RuntimeError:
        pass
    finally:
        L.close()
    log = resp.log
    addr = [e for e in log if e[0] == "address"]
    acked1 = [e for e in log if e[0] == "acked" and e[1] == 1]
    want_reports = 2 * len(a.text)
    if not a.dry_run:
        if not addr or addr[-1][1] == 0:
            probs.append("the host never moved the device to a new address (no SET_ADDRESS committed)")
        if not resp.configured:
            probs.append("the host never configured the device (no SET_CONFIGURATION)")
        if len(acked1) < want_reports:
            probs.append("the host took %d of %d key reports" % (len(acked1), want_reports))
    rec.update(pc_bytes=bytes(raw).hex(), events=events, p_sent=sent_p, p_refused=refused_p,
               responder_log=[list(x) for x in log], address=resp.addr, configured=resp.configured,
               reports_taken=len(acked1), resets=resp.resets, problems=probs,
               verdict="DRY-RUN" if a.dry_run else ("PASS" if not probs else "FAIL"),
               frames=L.log if a.dry_run else None,
               operator_check="Device Manager shows a new HID Keyboard Device while the run is on, and "
                              "the text %r appears in the focused window (Notepad); state both in the "
                              "commit that adds this record" % a.text)
    if rec["verdict"] == "PASS":
        rec.update(chip_verdict="PASS", verdict=PENDING,
                   capture_required="the enumeration decoded off the pins (fpga/host/capture_judge.py "
                                    "on the DSLogic capture of D+ / D-)")
        print("  chip PASS; %s: %s" % (PENDING, rec["capture_required"]))
    print("  resets %d, address %s, configured %s, key reports taken %d / %d, P sent %d (refused %d)"
          % (resp.resets, resp.addr, resp.configured, len(acked1), want_reports, sent_p, refused_p))
    for x in probs:
        print("  *** " + x)
    print("BENCH-LIVE: %s" % rec["verdict"])
    if a.record and not a.dry_run:
        write_record(a.record, rec)
        print("  record: %s" % rel(a.record))
    return 0 if rec["verdict"] in ("PASS", "DRY-RUN", PENDING) else 1


# ------------------------------------------------------------------ refusals
def cmd_refusals(a):
    cfg, img, feed, table = load_config(a.config)
    print("REFUSALS on %s%s" % (a.port, " (dry run)" if a.dry_run else ""))
    L = Link(a.port, a.dry_run)
    probs = []
    pp_cmd = list(table)
    pp_cmd[3] = tbyte(MODES["PP"], 0)                 # PP on AB21 (the 4.7k pull-up)
    in9 = [0] * 8
    in9[4] = tbyte(MODES["IN"], 9)                    # IN on uo_out[1]: an output-only chip pin
    dup = [0] * 8
    dup[4], dup[5] = tbyte(MODES["IN"], 0), tbyte(MODES["IN"], 0)   # two board pins into uio[0]
    pace2 = [0] * 8
    pace2[4], pace2[5] = PACE_BIT, PACE_BIT                         # two pacing pins (12-13)
    try:
        L.brk()
        r, ok = L.cmd("LOAD", frame_load(img))
        if not ok:
            probs.append("the good load answered %r" % r)
        cases = [("G no table", frame_g(False)),
                 ("R bad ck", frame_r(table, bad=True)),
                 ("R PP@AB21", frame_r(pp_cmd)),
                 ("R IN@9", frame_r(in9)),
                 ("R dup in", frame_r(dup)),
                 ("R 2 pace", frame_r(pace2))]
        for what, data in cases:
            r, ok = L.cmd(what, data, want=b"E")
            if not ok:
                probs.append("%s answered %r, want 'E'" % (what, r))
        if feed:
            r, ok = L.cmd("F bad ck", frame_f(feed, bad=True), want=b"E")
            if not ok:
                probs.append("F bad ck answered %r, want 'E'" % r)
        rb = L.readback()
        if rb is not None:
            if rb["flags"]["table_ok"] or rb["table"] != [0] * 8:
                probs.append("after the refusals the table is %s (table_ok %s), want all OFF"
                             % (table_str(rb["table"]), rb["flags"]["table_ok"]))
            if rb["feed_len"] != 0:
                probs.append("after a refused F the feed length is %d, want 0" % rb["feed_len"])
        # the good frames still work after all that
        for what, data in (("R good", frame_r(table)),) + ((("F good", frame_f(feed)),) if feed else ()):
            r, ok = L.cmd(what, data)
            if not ok:
                probs.append("%s answered %r after the refusals" % (what, r))
        probs += check_readback(L.readback(), img, table, feed, False)
        L.brk()                                         # leave the chip held, pads OFF
    finally:
        L.close()
    for x in probs:
        print("  *** " + x)
    v = "DRY-RUN" if a.dry_run else ("PASS" if not probs else "FAIL")
    print("BENCH-REFUSALS: %s" % v)
    return 0 if v in ("PASS", "DRY-RUN") else 1


def cmd_readback(a):
    """BREAK, then '?'. The BREAK is `run`'s own resync (load_route_feed): it returns the glue's
    command parser to idle wherever an earlier, interrupted frame left it (mid-'R', mid-'F', mid-load:
    a bare '?' would be eaten as that frame's data). It never starts a run -- it HOLDS the chip (a
    live run stops, pads OFF) -- and keeps everything '?' reports but `live` (pe_bench_core.v: a
    BREAK sets cs idle / hold / brk_armed and clears live + the 'B' readback; the table, feed
    length, image checksum, status, late and ended are untouched)."""
    L = Link(a.port, a.dry_run)
    try:
        print("  BREAK first (resyncs the glue's parser; holds the chip -- a live run stops, pads OFF)")
        L.brk()
        try:
            rb = L.readback()
        except ValueError as e:
            print("*** readback: %s" % e)
            return 1
    finally:
        L.close()
    if rb is None:                                  # --dry-run
        print("BENCH-READBACK: DRY-RUN")
        return 0
    print("  table: %s" % table_str(rb["table"]))
    print("  feed: %s" % feed_mode(rb["table"]))
    print("  feed length %d, image ck %02X, status %02X %s, runst %02X %s"
          % (rb["feed_len"], rb["img_ck"], rb["status"], status_problems(rb["status"]) or "",
             rb["runst"], [k for k, v in rb["flags"].items() if v]))
    return 0


# ------------------------------------------------------------------ self-test (desk)
def selftest():
    """the frame encoders and the readback parser against the wire rules (no port, no sim)"""
    from pe_isa import STORE_BYTES                 # the store size from the one encoder
    img = bytes(i & 0xFF for i in range(STORE_BYTES))
    for f, body in ((frame_load(img), img), (frame_r([0x29, 0x2A, 0, 0, 0x10, 0, 0, 0]), None)):
        assert sum(f[2:] if f[:2] == b"\xA5\x5A" else f[1:]) & 0xFF == 0, f[:8].hex()
    fe = bytes([0, 0, 3, 0, 0x9F, 0, 0x23, 0x28, 0x80, 0])
    ff = frame_f(fe)
    assert ff[1:3] == b"\x00\x02" and sum(ff[1:]) & 0xFF == 0
    assert sum(frame_f(fe, bad=True)[1:]) & 0xFF == 1
    t = [0x29, 0x2A, 0x2B, 0, 0x10, 0, 0, 0]
    body = bytes(t) + bytes([0, 8, 0x5C, 0x00, 0x98])
    rb = parse_readback(b"K" + body + bytes([ck(body)]))
    assert rb["table"] == t and rb["feed_len"] == 8 and rb["img_ck"] == 0x5C
    assert rb["flags"]["feed_mark"] and rb["flags"]["img_ok"] and rb["flags"]["table_ok"]
    assert not rb["flags"]["late"]
    try:
        parse_readback(b"K" + body + bytes([(ck(body) + 1) & 0xFF]))
        raise AssertionError("a bad readback checksum was accepted")
    except ValueError:
        pass
    assert status_problems(0x12) == ["status bit 1: UNDERRUN", "status bit 4: TX-FULL"]
    # ---- the edge-paced feed (12-13): the pacing bit rides the table, is read back, is named ----
    tp = [0x31 | PACE_BIT, 0x32, 0, 0, 0, 0, 0, 0]
    assert pace_of(tp) == 0 and pace_of(t) is None
    assert feed_mode(t) == "time-paced" and feed_mode(tp).startswith("edge-paced: falls of board pin 0")
    assert table_str(tp).startswith("J11 B20=OD:1 +PACE, J11 A20=OD:2,"), table_str(tp)
    bodyp = bytes(tp) + bytes([0, 18, 0xDD, 0x00, 0x9A])
    assert parse_readback(b"K" + bodyp + bytes([ck(bodyp)]))["table"] == tp
    assert sum(frame_r(tp)[1:]) & 0xFF == 0
    import tempfile as _tf
    with _tf.TemporaryDirectory() as td:
        with open(os.path.join(td, "image.hex"), "w") as fh:
            fh.write("")
        cfgp = dict(program="x", image="image.hex", feed=None, table=[["OD", 1], ["OD", 2]] + [["OFF", 0]] * 6,
                    pace=dict(board_pin=0, chip_pin=1, edge="fall"))
        import load as Lmod
        real_read = Lmod.read_image
        Lmod.read_image = lambda _p, sniff_ok=False: bytes(512)    # load_config passes sniff_ok=
        try:
            for extra, ok in ((dict(), True), (dict(loop=True), False),
                              (dict(pace=dict(board_pin=0, edge="rise")), False)):
                c = dict(cfgp, **extra)
                pth = os.path.join(td, "config.json")
                with open(pth, "w") as fh:
                    json.dump(c, fh)
                try:
                    _c, _i, _f, tb = load_config(pth)
                    assert ok and tb[0] == 0x31 | PACE_BIT and tb[1] == 0x32, (extra, tb)
                except ValueError:
                    assert not ok, extra
        finally:
            Lmod.read_image = real_read
    # ---- the record's rules (audit #6) ----
    import tempfile
    assert rel(os.path.join(ROOT, "fpga", "host", "bench.py")) == "fpga/host/bench.py"
    prov = provenance()
    assert prov["commit"] and len(prov["commit"]) == 40, prov
    assert prov["src_tree"] and len(prov["src_tree"]) == 40, prov
    with tempfile.TemporaryDirectory() as td:
        bit = os.path.join(td, "pa100t_bench.bit")
        with open(bit, "wb") as fh:
            fh.write(b"\x00" * 1234)
        good = os.path.join(td, "program_bench.log")
        with open(good, "w", encoding="utf-8") as fh:
            fh.write("PE_PROGRAM: bitstream D:/x/fpga/build/pa100t_bench/pa100t_bench.bit (1234 bytes,"
                     " built 2026-12-10 20:00:00)\nPE_PROGRAM: device xc7a100t_0 part xc7a100tfgg484-2"
                     " IDCODE 0x13631093\nINFO: [Labtools 27-3164] End of startup status: HIGH\n")
        keep, p = prog_log_check(good, bit)
        assert not p and keep["startup_line"], p
        for bad, why in (("(999 bytes", "size"), ("pa100t_bench.bit", "name"), ("HIGH", "done")):
            badf = os.path.join(td, "bad.log")
            with open(good, encoding="utf-8") as fh:
                txt = fh.read()
            txt = txt.replace("(1234 bytes", bad) if why == "size" else \
                txt.replace("pa100t_bench.bit", "pa100t_top.bit") if why == "name" else \
                txt.replace("status: HIGH", "status: LOW")
            with open(badf, "w", encoding="utf-8") as fh:
                fh.write(txt)
            assert prog_log_check(badf, bit)[1], "a programming log with a wrong %s passed" % why
        assert prog_log_check(os.path.join(td, "none.log"), bit)[1]
        blog = os.path.join(td, "vivado_bench.log")
        with open(blog, "w", encoding="utf-8") as fh:
            fh.write("PE_BENCH: src tree %s glue tree %s commit %s\n" % ("a" * 40, "b" * 40, "c" * 40))
        assert build_log_info(blog, "a" * 40)[1] == []
        assert build_log_info(blog, "d" * 40)[1], "a build from another src tree passed"
        with open(blog, "w", encoding="utf-8") as fh:
            fh.write("PE_BENCH: setup WNS = 1.6 ns\n")
        k, p = build_log_info(blog, "a" * 40)
        assert not p and "UNVERIFIED" in k["note"]
    # the part rule: expect_pc where the part's answer is known, the part judge otherwise
    assert part_verdict(dict(expect_pc="EF 40 18", part_judge="spiflash_jedec"),
                        bytes.fromhex("ef4018") * 3, False)[0] == []
    assert part_verdict(dict(expect_pc="EF 40 18"), bytes.fromhex("ffffff"), False)[0]
    assert part_verdict(dict(part_judge="nope"), b"", False)[0]
    fe2 = bytes([0, 0, 3, 0, 0x11, 0, 0, 17, 0, 0x22, 0, 0, 40, 0x80, 0])
    assert fill_feed(fe2, [0, 1], b"\xab\xcd") == bytes([0, 0, 3, 0, 0xAB, 0, 0, 17, 0, 0xCD,
                                                         0, 0, 40, 0x80, 0])
    try:
        fill_feed(fe2, [2], b"\x00")
        raise AssertionError("a data slot on the mark entry was accepted")
    except ValueError:
        pass
    # ---- (12-14) the GEN bit and the 'B' answer ----
    tg = [0, 0, 0x13 | GEN_BIT, 0, 0, 0, 0, 0]
    assert table_str(tg).split(", ")[2] == "AA20 SD-CLK=IN:3 +GEN", table_str(tg)
    st = bytes(i & 0xFF for i in range(STORE_BYTES))
    assert parse_store(b"K" + st + bytes([ck(st)])) == st
    for badb in (b"E", b"K" + st + bytes([(ck(st) + 1) & 0xFF]), b"K" + st):
        try:
            parse_store(badb)
            raise AssertionError("a bad 'B' answer was accepted")
        except ValueError:
            pass
    # ---- (12-15) --fault: the config's own names only; the flags reach the part judge ----
    import part_judges as PJ
    c = dict(program="uartrx", faults=FAULTS["uartrx"])
    assert apply_fault(c, "badstop") == {"uart_badstop": True} and c["uart_badstop"] is True
    assert apply_fault(dict(program="x"), None) is None          # a clean run: no flag set
    for bad_cfg, name in ((dict(program="uartrx", faults=FAULTS["uartrx"]), "badrepeat"),
                          (dict(program="spiflash"), "badstop"),
                          (dict(program="uartrx", faults=FAULTS["uartrx"], uart_break=True), None)):
        try:
            apply_fault(bad_cfg, name)
            raise AssertionError("--fault %r on %s accepted" % (name, bad_cfg))
        except ValueError:
            pass
    for prog, fs in FAULTS.items():
        # the committed config carries exactly this table (export writes it; run reads the config's)
        with open(os.path.join(PROGS_DIR, prog, "config.json"), encoding="utf-8") as fh:
            pc = json.load(fh)
        assert pc.get("faults") == fs, (prog, "the config's faults are not bench.FAULTS'", pc.get("faults"))
        assert pc.get("part_judge") == PART[prog]["part_judge"], prog
        for name, flags in fs.items():                 # each fault's flags: a rule of the judge
            jp, _jd = PJ.judge(pc["part_judge"], b"", dict(pc, **flags))
            assert jp and not any("unknown" in x for x in jp), (prog, name, jp)
    # B10's two setups share one program: can_frames' image / feed / table are can_ack's
    for fn in ("image.hex", "feed.hex"):
        with open(os.path.join(PROGS_DIR, "can_ack", fn), "rb") as f1, \
                open(os.path.join(PROGS_DIR, "can_frames", fn), "rb") as f2:
            assert f1.read() == f2.read(), ("can_frames' %s is not can_ack's" % fn)
    with open(os.path.join(PROGS_DIR, "usb", "config.json"), encoding="utf-8") as fh:
        uc = json.load(fh)
    assert uc.get("loop") is True and uc.get("loop_period_cycles"), "B17 usb is not a LOOP config"
    # (12-22) SPI mode 3: the mode-0 programs' part rules, and the exported configs say the capture decides
    for m3, m0 in (("spiflash_m3", "spiflash"), ("w25q_m3", "w25q"), ("spitgt_m2", "spitgt"), ("spitgt_m3", "spitgt"),
                   ("spitgt_m1_1m", "spitgt_1m")):
        assert PART[m3] == PART[m0], (m3, "not the mode-0 program's part rule")
        with open(os.path.join(PROGS_DIR, m3, "config.json"), encoding="utf-8") as fh:
            c3 = json.load(fh)
        assert c3.get("capture_required") == CAPTURE_REQUIRED[m3], (m3, "config without capture_required")
        assert c3.get("part_judge") == PART[m3]["part_judge"] and c3.get("expect_pc") == PART[m3].get("expect_pc"), m3
    with open(os.path.join(PROGS_DIR, "b3b", "config.json"), encoding="utf-8") as fh:
        cb = json.load(fh)
    assert cb.get("capture_required") == CAPTURE_REQUIRED["b3b"] and cb.get("part_judge") == "b3b_rx", "b3b config"
    assert cb["pushes"] < 1024 and [m for m, _p in cb["table"]].count("OFF") == 1, "b3b: the feed / 7 routed lines"
    # ---- (12-22) STATUS_ALLOWED: only the table's bits drop, only for its programs ----
    rbx = dict(table=t, feed_len=0, img_ck=ck(img), status=0x13, runst=0x18,
               flags=dict(img_ok=True, table_ok=True, late=False, fifo_ovf=False))
    assert check_readback(rbx, img, t, b"", True) == ["status bit 1: UNDERRUN", "status bit 4: TX-FULL"]
    assert check_readback(rbx, img, t, b"", True, ("TX-FULL",)) == ["status bit 1: UNDERRUN"]
    for prog, al in STATUS_ALLOWED.items():
        assert allowed_status(dict(program=prog, status_allowed=al)) == sorted(al)
        for bad in (None, dict(al, UNDERRUN="no")):
            try:
                allowed_status(dict(program=prog, status_allowed=bad))
                raise AssertionError("%s: status_allowed %r accepted" % (prog, bad))
            except ValueError:
                pass
        cp = os.path.join(PROGS_DIR, prog, "config.json")
        if os.path.isfile(cp):
            with open(cp, encoding="utf-8") as fh:
                assert allowed_status(json.load(fh)) == sorted(al), (prog, "re-export the config")
    assert allowed_status(dict(program="usb")) == []
    try:
        allowed_status(dict(program="usb", status_allowed={"TX-FULL": "x"}))
        raise AssertionError("a config excused a status bit by itself")
    except ValueError:
        pass
    # (12-25) the LIVE run's framing: 'P' and the escaped stream (pe_bench_core.v)
    fp = frame_p([(0x01, 2), (0x60, 3)])
    assert fp[:2] == b"P\x02" and fp[2:6] == bytes([2, 0x01, 3, 0x60]) and ck(fp[1:]) == 0, fp.hex()
    assert ck(frame_p([(0x01, 2)], bad=True)[1:]) != 0
    ev = LiveStream().feed(bytes([0x80, 0xFE, 0xFE, 0x2D, 0xFE, 0x01, 0xFE, 0x4B, 0xFE, 0x45, 0xFE, 0x07]))
    assert ev == [("byte", 0x80), ("byte", 0xFE), ("byte", 0x2D), ("reset", None), ("reply", "K"),
                  ("reply", "E"), ("bad", 0x07)], ev
    ls = LiveStream()
    assert ls.feed(b"\xFE") == [] and ls.feed(b"\x01") == [("reset", None)]     # split across reads
    assert frame_g_live() == b"G\x02"
    print("BENCH-HOST selftest: ok")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    e = sub.add_parser("export")
    e.add_argument("prog")
    e.add_argument("--out")
    r = sub.add_parser("run")
    r.add_argument("port")
    r.add_argument("config")
    r.add_argument("--loop", action="store_true")
    r.add_argument("--seconds", type=float, default=None)
    r.add_argument("--bit", default=DEFAULT_BIT)
    r.add_argument("--record")
    r.add_argument("--prog-log")
    r.add_argument("--data", help="hex bytes for the config's data slots (default: fresh random)")
    r.add_argument("--build-log")
    r.add_argument("--fault", default=None,
                   help="a fault run: one of the config's \"faults\" (the peer's mode name, e.g. "
                        "badstop / break / badrepeat / badcrc); sets its part-judge flags")
    r.add_argument("--peer", default=None, type=_peer_kv,
                   help="the peer's asked settings, recorded in the run record for the capture judge, e.g. err_pct=3,mode=ok,gap=20 (uart_sender.main's arguments)")
    r.add_argument("--dry-run", action="store_true")
    f = sub.add_parser("refusals")
    f.add_argument("port")
    f.add_argument("config")
    f.add_argument("--dry-run", action="store_true")
    q = sub.add_parser("readback")
    q.add_argument("port")
    q.add_argument("--dry-run", action="store_true")
    lv = sub.add_parser("live", help="(12-25) B17 end to end: USB enumeration with the PC responder")
    lv.add_argument("port")
    lv.add_argument("config", nargs="?",
                    default=os.path.join(PROGS_DIR, "usb", "config.json"))
    lv.add_argument("--text", default=None,
                    help="the text typed (default: usb_responder.JS_NOTE, the note to Jane Street)")
    lv.add_argument("--polls", type=int, default=50,
                    help="EP1 polls (10 ms each) after SET_CONFIGURATION before typing")
    lv.add_argument("--report-polls", type=int, default=4,
                    help="EP1 polls a key report takes: 4 = 32 ms at Windows' 8 ms poll (12-26: 2 = 16 ms "
                         "is right on the wire but Notepad scrambles it)")
    lv.add_argument("--seconds", type=float, default=30.0)
    lv.add_argument("--bit", default=DEFAULT_BIT)
    lv.add_argument("--record")
    lv.add_argument("--prog-log")
    lv.add_argument("--dry-run", action="store_true")
    sub.add_parser("selftest")
    a = ap.parse_args()
    return {"export": cmd_export, "run": cmd_run, "refusals": cmd_refusals,
            "readback": cmd_readback, "live": cmd_live, "selftest": lambda _a: selftest()}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
