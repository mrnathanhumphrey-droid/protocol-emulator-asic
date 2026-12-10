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
  run <port> <config.json>      load, route, feed, 'G', collect, '?', judge, print a verdict.
        [--loop --seconds S]    loop the schedule for S seconds, then BREAK (stops the chip).
        [--bit FILE]            the bitstream on the board, for its sha256 in the record
                                (default fpga/build/pa100t_bench/pa100t_bench.bit).
        [--capture FILE]        a DSLogic capture of this run, for its sha256 in the record.
        [--record FILE]         where to write the JSON record (default: print only).
  refusals <port> <config.json> the board smoke test of the glue's own refusals (§2a, §2d): each
                                must answer 'E' and change nothing -- a bad 'R' checksum, PP on
                                board pin 3 (AB21), an IN on chip pin 9, two board pins into one
                                chip input, a bad 'F' checksum, 'G' with no table; then the good
                                load + table + feed must still answer 'K' and read back as sent.
  readback <port>               '?' and its decode.
  --dry-run (any of run / refusals): print every frame that would be sent, open no port.

THE WIRE (fpga/rtl/pe_bench_core.v header; every checksum: payload bytes + ck == 0 mod 256):
  BREAK, A5 5A, image, ck   'K' = image kept, table cleared, chip held.   (fpga/host/load.py's frame)
  'R' t0..t7 ck             t_i = {00, mode[1:0], chip_pin[3:0]} for board pin i
  'F' nH nL entries ck      n 5-byte entries: off[23:16] off[15:8] off[7:0] {mark,00000,tag} byte
  'G' flags                 bit 0 = loop
  '?'                       'K' t0..t7 FLH FLL IMGCK STATUS RUNST ck
  once-run end              'S' STATUS after the lane-0 RX bytes

BOARD PINS (index 0..7): J11 B20, J11 A20, AA20 (SD CLK), AB21 (SD CMD, 4.7k pull-up), AB18 (DAT0),
AA18 (DAT1), AB22 (DAT2), AA21 (DAT3).  CHIP PINS: uio[0..7] = 0..7, uo_out[0..3] = 8..11.

A RUN COUNTS only if: every reply is 'K'; a once-run ends with the 'S' trailer; status has no
underrun (bit 1), TX-full (bit 4) or CONFIG_ERR (bit 5); RUNST has no late push (bit 5) and no
glue FIFO overflow (bit 6); the readback's table / feed length / image checksum are what was sent;
and, when the config names `expect_pc`, the PC's first bytes equal it (the program's own
simulation's lane-0 RX). Protocol-level judging of the pins (a DSLogic capture) is the program's
own judge, run on the capture afterwards.

Needs pyserial. Written 12-10 (agent 2), desk only: NOT YET RUN ON THE BOARD.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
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
RUN_TIMEOUT_S = 10.0           # ... or after this long in all (a once-run is microseconds)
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


def table_str(t):
    return ", ".join("%s=%s%s" % (BOARD_PINS[i], MODE_NAMES[(b >> 4) & 3],
                                  "" if (b >> 4) & 3 == 0 else ":%d" % (b & 0xF))
                     for i, b in enumerate(t))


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


def frame_g(loop=False):
    return b"G" + bytes([1 if loop else 0])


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


def load_config(path):
    with open(path, encoding="utf-8") as fh:
        cfg = json.load(fh)
    base = os.path.dirname(os.path.abspath(path))
    import load as L                                   # fpga/host/load.py: size + MAGIC checks
    img = L.read_image(os.path.join(base, cfg["image"]))
    feed = read_hex_bytes(os.path.join(base, cfg["feed"])) if cfg.get("feed") else b""
    table = [tbyte(MODES[m], p) for m, p in cfg["table"]]
    return cfg, img, feed, table


# ------------------------------------------------------------------ export (the one sim)
def cmd_export(a):
    sys.path.insert(0, os.path.join(ROOT, "fpga", "sim"))
    import tempfile
    import bench_feed as BF
    tmp = tempfile.mkdtemp(prefix="pe_benchexport_")
    d = BF.derive(a.prog, tmp)
    if d["problems"] or len(d["entries"]) < 2:
        print("*** %s: schedule problems %s" % (a.prog, d["problems"] or ["no push recorded"]))
        return 1
    out = os.path.join(a.out or PROGS_DIR, a.prog)
    os.makedirs(out, exist_ok=True)
    img = read_hex_bytes(d["img"])
    with open(os.path.join(out, "image.hex"), "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%02x\n" % b for b in img))
    BF.write_hex(os.path.join(out, "feed.hex"), d["entries"])
    cfg = dict(program=a.prog, image="image.hex", feed="feed.hex",
               table=[[MODE_NAMES[(b >> 4) & 3], b & 0xF] for b in d["table"]],
               run_cycles=d["ncyc"], pushes=len(d["entries"]) - 1,
               expect_pc=" ".join("%02X" % x for x in d["direct_rx"][:9]) or None,
               note="exported by fpga/host/bench.py from the program's tb_t0 simulation "
                    "(fpga/sim/bench_feed.py); expect_pc = that run's first lane-0 RX bytes")
    with open(os.path.join(out, "config.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(cfg, fh, indent=2)
        fh.write("\n")
    print("%s -> %s: %d pushes + mark at %d, table [%s], expect_pc %s"
          % (a.prog, out, cfg["pushes"], d["entries"][-1][0],
             table_str(d["table"]), cfg["expect_pc"]))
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

    def drain(self, idle=DRAIN_IDLE_S, total=RUN_TIMEOUT_S):
        if self.dry:
            return b""
        got, t0, last = b"", time.time(), time.time()
        while time.time() - t0 < total:
            b = self.s.read(256)
            if b:
                got += b
                last = time.time()
            elif got and time.time() - last > idle:
                break
            elif not got and time.time() - t0 > 2.0:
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


def load_route_feed(L, img, table, feed):
    """the setup every run and the refusal test share: BREAK + load, 'R', 'F'"""
    probs = []
    L.brk()
    for what, data in (("LOAD", frame_load(img)), ("R", frame_r(table))) + \
            ((("F", frame_f(feed)),) if feed else ()):
        r, ok = L.cmd(what, data)
        if not ok:
            probs.append("%s answered %r" % (what, r))
    return probs


def check_readback(rb, img, table, feed, after_run):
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
        p += status_problems(rb["status"])
        if rb["flags"]["late"]:
            p.append("RUNST late: a push went out after its cycle -- the run does not count")
        if rb["flags"]["fifo_ovf"]:
            p.append("RUNST fifo_ovf: the glue's UART FIFO overflowed -- bytes lost")
    return p


# ------------------------------------------------------------------ run
def cmd_run(a):
    cfg, img, feed, table = load_config(a.config)
    print("RUN %s on %s%s" % (cfg.get("program", a.config), a.port, " (dry run)" if a.dry_run else ""))
    print("  table: %s" % table_str(table))
    print("  feed: %d entries, image ck %02X" % (len(feed) // 5, ck(img)))
    L = Link(a.port, a.dry_run)
    rec = dict(program=cfg.get("program"), config=os.path.abspath(a.config),
               when=time.strftime("%Y-%m-%dT%H:%M:%S"), port=a.port,
               bitstream=os.path.abspath(a.bit), bitstream_sha256=sha256(a.bit),
               image_sha256=hashlib.sha256(img).hexdigest(),
               feed_sha256=hashlib.sha256(feed).hexdigest(),
               table=[b for b in table], table_str=table_str(table),
               loop=a.loop, capture=a.capture and os.path.abspath(a.capture),
               capture_sha256=sha256(a.capture))
    probs = []
    try:
        probs += load_route_feed(L, img, table, feed)
        rb0 = L.readback()
        probs += ["before G: " + x for x in check_readback(rb0, img, table, feed, False)]
        if probs and not a.dry_run:
            raise RuntimeError("setup failed")
        r, ok = L.cmd("G", frame_g(a.loop))
        if not ok:
            probs.append("G answered %r" % r)
            raise RuntimeError("G refused")
        if a.loop:
            out = L.drain(idle=a.seconds + 1, total=a.seconds) if not a.dry_run else b""
            L.brk()                                     # stops the chip, pads OFF
            pc, st = out, None
        else:
            out = L.drain()
            if not a.dry_run and (len(out) < 2 or out[-2:-1] != b"S"):
                probs.append("no 'S' + status trailer at the run's end (got %d bytes)" % len(out))
                pc, st = out, None
            else:
                pc, st = out[:-2], (out[-1] if out else None)
        rb = L.readback()
        if rb is not None:
            probs += check_readback(rb, img, table, feed, True)
            if st is not None and rb["status"] != st:
                probs.append("readback status %02X != trailer %02X" % (rb["status"], st))
        rec.update(pc_bytes=pc.hex(), trailer_status=st, readback=rb)
        print("  PC bytes (%d): %s%s" % (len(pc), pc[:24].hex(" ").upper(),
                                         " ..." if len(pc) > 24 else ""))
        if rb is not None:
            print("  status %02X, runst %02X %s" % (rb["status"], rb["runst"],
                  [k for k, v in rb["flags"].items() if v]))
        want = cfg.get("expect_pc")
        if want and not a.loop and not a.dry_run:
            w = bytes.fromhex(want)
            if pc[:len(w)] != w:
                probs.append("PC bytes %s != the simulation's %s" % (pc[:len(w)].hex(" ").upper(), want))
    except RuntimeError:
        pass
    finally:
        L.close()
    rec.update(problems=probs, verdict="DRY-RUN" if a.dry_run else ("PASS" if not probs else "FAIL"),
               frames=L.log if a.dry_run else None)
    for x in probs:
        print("  *** " + x)
    print("BENCH-RUN: %s" % rec["verdict"])
    if a.record and not a.dry_run:
        with open(a.record, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(rec, fh, indent=2)
            fh.write("\n")
        print("  record: %s" % a.record)
    return 0 if rec["verdict"] in ("PASS", "DRY-RUN") else 1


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
    try:
        L.brk()
        r, ok = L.cmd("LOAD", frame_load(img))
        if not ok:
            probs.append("the good load answered %r" % r)
        cases = [("G no table", frame_g(False)),
                 ("R bad ck", frame_r(table, bad=True)),
                 ("R PP@AB21", frame_r(pp_cmd)),
                 ("R IN@9", frame_r(in9)),
                 ("R dup in", frame_r(dup))]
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
    L = Link(a.port)
    try:
        rb = L.readback()
    finally:
        L.close()
    print("  table: %s" % table_str(rb["table"]))
    print("  feed length %d, image ck %02X, status %02X %s, runst %02X %s"
          % (rb["feed_len"], rb["img_ck"], rb["status"], status_problems(rb["status"]) or "",
             rb["runst"], [k for k, v in rb["flags"].items() if v]))
    return 0


# ------------------------------------------------------------------ self-test (desk)
def selftest():
    """the frame encoders and the readback parser against the wire rules (no port, no sim)"""
    img = bytes(range(256)) * 2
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
    r.add_argument("--seconds", type=float, default=5.0)
    r.add_argument("--bit", default=DEFAULT_BIT)
    r.add_argument("--capture")
    r.add_argument("--record")
    r.add_argument("--dry-run", action="store_true")
    f = sub.add_parser("refusals")
    f.add_argument("port")
    f.add_argument("config")
    f.add_argument("--dry-run", action="store_true")
    q = sub.add_parser("readback")
    q.add_argument("port")
    sub.add_parser("selftest")
    a = ap.parse_args()
    return {"export": cmd_export, "run": cmd_run, "refusals": cmd_refusals,
            "readback": cmd_readback, "selftest": lambda _a: selftest()}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
