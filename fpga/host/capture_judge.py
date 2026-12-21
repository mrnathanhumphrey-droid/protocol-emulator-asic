"""capture_judge.py -- ONE CAPTURE JUDGE FOR EVERY BENCH PROGRAM (docs/HW_VALIDATION_PLAN.md A4).

A DSLogic capture (DSView's .dsl) of a bench run -> the probes mapped to the program's BOARD pins
-> that program's own judge. Three kinds:
  DUMP JUDGES (SPECS): each burst re-sampled at the chip clock into the switchboard simulation's
      dump layout (one byte per cycle, bit i = board pin i: fpga/sim/tb_bench_core.v's +DUMP) ->
      the judge its switchboard arm runs (fpga/sim/run_bench_core.py), on the routed pins. It
      generalises fpga/host/eth_capture_judge.py and must re-judge the stored eth1 capture
      identically (`selftest`). For short bursts only: a burst costs ~10 bytes a chip cycle.
  EDGE JUDGES (EDGE_SPECS: uartrx, uartrec, spitgt (+ _1m, _m1), rs485, nec_rx, servo): straight from the raw
      edge times at the analyser's own rate -- no re-sampling, so a long window costs nothing.
  clockout (B16): the .dsl's blocks streamed one at a time, only the clock pin's edges kept
      (bounded: at most CLOCK_EDGE_CAP_X x the edges a 1 kHz clock makes): every whole period's
      statistics, the mean frequency and its ppm against the ANALYSER'S OWN timebase.
  Any other program (can_ack, ina233, usb, w25q, pitw_*, ...): NO-JUDGE -- the chip record is the
      verdict; with --record the capture is still linked (path + sha256) to the run.

THE PROBE MAP. Default: probe k = the k-th ROUTED board pin of the config's table (the non-OFF
entries in board-pin order), which is how every wiring sheet in docs/HW_BENCH.md assigns them
(A5). `--probes 0=1,1=2` (probe=board pin) overrides it.

BURSTS. The edges of all mapped probes, split where nothing moves for the program's `gap_s`
(a once-run repeated by `bench.py run` gives one burst per run). A dump judge's burst is sampled
from its first edge minus `preroll` chip cycles to its last edge plus `postroll`, mid-cycle, at
CHIP_HZ (fpga/board.yaml's 60 MHz).

THE RECORD (`--record FILE`, a `bench.py run` record; one run = one record = one capture). The
capture must sit in the repo (fpga/bench/switchboard/captures/): copy DSView's file there first, the
record links the repo path. The record gains:
  capture          the .dsl's repo path and sha256 (hashed HERE: DSView saves it after the run), the
                   sample rate, the probe map, each burst's result, the verdict, and `judge` (this
                   file's sha256, the helper modules', the commit, any uncommitted judge file)
  chip_verdict     bench.py's own verdict for the run (the PC's bytes, the readback, the part judge)
  capture_verdict  the capture's verdict (PASS / FAIL, or NO-JUDGE: no judge for the program)
  verdict          THE RULE (VERDICT_RULE): PASS iff chip_verdict == PASS and every judged capture
                   is PASS. A NO-JUDGE capture does not vote.
  history          every earlier verdict this file replaced: never a silent rewrite.

Usage:
  python fpga/host/capture_judge.py <capture.dsl> <config.json> [--probes k=pin,...]
        [--record FILE] [--data "5A C3 0F E1"] [--uart-err-pct 3] [--uart-mode ok|badstop|break]
  python fpga/host/capture_judge.py rejudge <record.json> [--capture <repo .dsl>] [--probes ...]
        [--note TEXT] [--old-judge-commit TEXT] [--replace-capture]
        re-judge a record's capture with this judge (its config at the record's own table)
  python fpga/host/capture_judge.py rejudge-pitw <record.json> [--note TEXT] [--old-judge-commit TEXT]
        a PIT-width record's stored chip store re-judged by bench.pitw_verdict's current steps
  python fpga/host/capture_judge.py selftest
PASS (one capture): at least one burst, and every burst passes the program's judge.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _d in ("test", "model", os.path.join("fpga", "sim"), os.path.join("fpga", "host")):
    if os.path.join(ROOT, _d) not in sys.path:
        sys.path.insert(0, os.path.join(ROOT, _d))
CHIP_HZ = 60e6
PROGS = os.path.join(ROOT, "fpga", "bench", "switchboard", "progs")
CAPTURES = os.path.join(ROOT, "fpga", "bench", "switchboard", "captures")
MODE_NAMES = ("OFF", "IN", "PP", "OD")            # bench.py MODES: the table byte's bits 5..4
NO_JUDGE = "NO-JUDGE"
NO_JUDGE_NOTE = "no capture judge for program %r: the chip record is the verdict"
VERDICT_RULE = ("verdict = PASS iff chip_verdict == PASS and every judged capture verdict == PASS "
                "(a NO-JUDGE capture does not vote) -- fpga/host/capture_judge.py")
#: the files whose code makes a capture verdict (their sha256 goes into every capture section)
JUDGE_FILES = ("fpga/host/capture_judge.py", "fpga/host/part_judges.py", "fpga/sim/bench_progs.py")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for blk in iter(lambda: fh.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def rel(path):
    try:
        r = os.path.relpath(os.path.abspath(path), ROOT)
    except ValueError:
        return os.path.basename(path)
    return os.path.basename(path) if r.startswith("..") else r.replace(os.sep, "/")


def in_repo(path):
    try:
        return not os.path.relpath(os.path.abspath(path), ROOT).startswith("..")
    except ValueError:
        return False


def git(*args):
    try:
        r = subprocess.run(["git", "-C", ROOT] + list(args), capture_output=True, text=True, timeout=60)
        return r.returncode, r.stdout.strip()
    except (OSError, subprocess.TimeoutExpired):
        return 1, ""


def judge_identity(files=JUDGE_FILES):
    """the code that judged: each file's sha256, the worktree's commit, the files that differ from it"""
    rc, head = git("rev-parse", "--short", "HEAD")
    out = dict(files={f: sha256(os.path.join(ROOT, f)) for f in files if os.path.exists(os.path.join(ROOT, f))},
               commit=head if rc == 0 else None)
    rc, st = git("status", "--porcelain", "--", *files)
    out["uncommitted"] = [l.split(None, 1)[1] for l in st.splitlines() if l.strip()] if rc == 0 else None
    return out


# ------------------------------------------------------------------ the .dsl
def dsl_header(z):
    """DSView's `header`: sample rate (Hz), blocks, probes, total samples, the channel entries"""
    hdr = z.read("header").decode()
    m = re.search(r"samplerate = ([\d.]+) (k|M|G)?Hz", hdr)
    sr = float(m.group(1)) * {"k": 1e3, "M": 1e6, "G": 1e9, None: 1}[m.group(2)]
    return dict(sr=sr, nblk=int(re.search(r"total blocks = (\d+)", hdr).group(1)),
                nprobe=int(re.search(r"total probes = (\d+)", hdr).group(1)),
                total=int(re.search(r"total samples = (\d+)", hdr).group(1)))


class EdgeLimit(Exception):
    """more edges than the caller allowed: the signal is not what the program makes"""


def read_dsl(path, probes, max_edges=None):
    """-> (sample rate, {probe: (edge sample indices, first level)}, total samples). DSView's .dsl
    is a zip: `header`, and per probe `L-<probe>/<block>` bit blocks (2^24 samples each but the
    last), LSB first. STREAMED: one block's bits at a time; only the edges are kept (an edge's index
    is the first sample at the new level). `max_edges` (per probe) raises EdgeLimit beyond it."""
    z = zipfile.ZipFile(path)
    h = dsl_header(z)
    names = set(z.namelist())
    out, total = {}, 0
    for pr in probes:
        if pr >= h["nprobe"] or "L-%d/0" % pr not in names:
            raise ValueError("probe %d not in the capture (%d probes)" % (pr, h["nprobe"]))
        parts, base, prev, first, ne = [], 0, None, None, 0
        for b in range(h["nblk"]):
            bits = np.unpackbits(np.frombuffer(z.read("L-%d/%d" % (pr, b)), np.uint8), bitorder="little")
            if first is None:
                first = int(bits[0])
            if prev is not None and bits[0] != prev:
                parts.append(np.array([base], np.int64))
            ix = np.nonzero(np.diff(bits))[0].astype(np.int64) + 1 + base
            parts.append(ix)
            ne += len(ix)
            if max_edges is not None and ne > max_edges:
                raise EdgeLimit("probe %d: more than %d edges by sample %d" % (pr, max_edges, base + len(bits)))
            prev = bits[-1]
            base += len(bits)
            del bits
        out[pr] = (np.concatenate(parts) if parts else np.zeros(0, np.int64), first)
        total = base
    return h["sr"], out, total


#: (12-20, NATHAN's RULING) pulses shorter than this are dropped before a program's judge sees the
#: capture. B15 dshot600 on the real ESC (records dshot600_2026-12-20_hwsb5*): a ~20 ns high spike
#: ~60 ns after EVERY falling edge, on both sides of the 100 ohm and with the ESC disconnected (run4_noesc)
#: -- the setup's ringing / the probes, not the chip's frames (each bit 0.63-0.66 us, 16 a frame, every
#: 1 ms) and not the ESC, which armed on the frames. 50 ns is 1/12 of DShot600's shortest real pulse
#: (625 ns). The count dropped goes into the record (glitches_dropped)
GLITCH_NS = {"dshot600": 50}


def deglitch(e, min_samples):
    """drop every pulse (high or low) shorter than min_samples: an edge closer than that to the last
    kept edge cancels it (both go). -> (edges, number of pulses dropped)"""
    keep, dropped = [], 0
    for x in e.tolist():
        if keep and x - keep[-1] < min_samples:
            keep.pop()
            dropped += 1
        else:
            keep.append(x)
    return np.array(keep, np.int64), dropped


def level(e, l0, idx):
    return (l0 + np.searchsorted(e, idx, side="right")) & 1


def _dirs(e, l0):
    """the level AFTER each edge (1 = a rise)"""
    return ((l0 + 1 + np.arange(len(e))) & 1).astype(np.int8)


def bursts(sr, ed, gap_s):
    """[(first edge, last edge)] in samples, over all probes' edges"""
    allv = np.unique(np.concatenate([e for e, _l in ed.values()])) if ed else np.array([], np.int64)
    if len(allv) == 0:
        return []
    gaps = np.nonzero(np.diff(allv) > sr * gap_s)[0]
    starts = [0] + (gaps + 1).tolist()
    ends = gaps.tolist() + [len(allv) - 1]
    return [(int(allv[s]), int(allv[t])) for s, t in zip(starts, ends)]


def burst_dump(sr, ed, pmap, a0, b0, preroll, postroll, path, ncyc_fixed=None):
    """the burst as the sim's dump: bit (board pin) <- probe, sampled mid-cycle at CHIP_HZ"""
    start = a0 - int(round(preroll * sr / CHIP_HZ))
    ncyc = ncyc_fixed or int((b0 - a0) / sr * CHIP_HZ) + preroll + postroll
    idx = start + np.round(np.arange(ncyc) * sr / CHIP_HZ + sr / (2 * CHIP_HZ)).astype(np.int64)
    acc = np.zeros(ncyc, np.uint8)
    for pr, pin in pmap.items():
        e, l0 = ed[pr]
        acc |= (level(e, l0, idx) << pin).astype(np.uint8)
    with open(path, "wb") as fh:
        fh.write(acc.tobytes())
    return ncyc


def remap(src, dst, bits):
    """board-layout dump -> a runner's layout: {runner bit: board pin} (run_bench_core.remap)"""
    tab = bytes(sum(((x >> bp) & 1) << db for db, bp in bits.items()) for x in range(256))
    with open(src, "rb") as fh:
        raw = fh.read()
    with open(dst, "wb") as fh:
        fh.write(raw.translate(tab))
    return dst


# ------------------------------------------------------------------ the programs' judges (dumps)
# Each: fn(dump in BOARD layout, tmp, cfg) -> (problems, details). The same judges the
# switchboard arms run (run_bench_core), on the same routed pins.
def j_10baset(dump, tmp, cfg):
    import run_10baset as E
    p, frs = E.frame_judge(dump, first=True)
    good = [f for f in frs if len(f) == 64 and f[:60] == E.FRAME]
    det = {}
    p = list(p)
    if good:
        f = good[0]
        det.update(frame=E.parse_eth(f), fcs=f[-4:].hex(), nonvacuity=bool(E.nonvacuity(f)),
                   tp_idl_cycles=E.tpidl(dump, f))
        if not det["nonvacuity"]:
            p.append("NON-VACUITY")
        if det["tp_idl_cycles"] is None or not 15 <= det["tp_idl_cycles"] <= 22:
            p.append("TP_IDL %s, want 15..22" % det["tp_idl_cycles"])
    elif not p:
        p.append("no frame carried the host's 60 bytes")
    return p, det


def j_spiflash(dump, tmp, cfg):
    import run_spiflash as SF
    j = remap(dump, os.path.join(tmp, "sf.bin"), {0: 0, 1: 1, 2: 4, 3: 2})
    rc, ids, lines = SF.sigrok_ids(j)
    p = [] if rc == 0 else ["sigrok-cli exited %d" % rc]
    if not ids:
        p.append("sigrok spiflash decoded no READ JEDEC ID")
    p += ["JEDEC %s != EF 40 18" % " ".join("%02X" % b for b in t) for t in ids if t != (0xEF, 0x40, 0x18)]
    return p, dict(ids=len(ids))


def j_i2cfram(dump, tmp, cfg):
    import bench_progs as BP
    import run_i2cread as IC
    data = cfg.get("data_written")
    if data is None:
        return ["no data_written (from the run's record or --data): the bytes cannot be judged"], {}
    data = bytes.fromhex(data) if isinstance(data, str) else bytes(data)
    j = remap(dump, os.path.join(tmp, "i2c.bin"), {0: 0, 1: 1})
    sp, ev = BP.I2CFram.sigrok_judge(j, data)
    tp, m, fmax = IC.timing_judge(j)
    return sp + tp, dict(events=len(ev), f_scl_khz=round(fmax or 0, 1),
                         um10204_ns={k: round((m[k] or 0) * 1e9 / CHIP_HZ) for k in IC.SM_NS})


def j_nec(dump, tmp, cfg):
    import run_nec as NEC
    p, txt = NEC.nec_judge(remap(dump, os.path.join(tmp, "nec.bin"), {1: 1}))
    return p, dict(sigrok=txt[:8])


def j_nec_carrier(dump, tmp, cfg):
    import run_nec as NEC
    p, per, env = NEC.carrier_judge(remap(dump, os.path.join(tmp, "necc.bin"), {1: 1}))
    return p, dict(period=per)


def j_i2s(dump, tmp, cfg):
    import run_i2s as I2S
    j = remap(dump, os.path.join(tmp, "i2s.bin"), {1: 0, 2: 1, 3: 2})
    rp, got = I2S.receiver_judge(j)
    sp, _l = I2S.sigrok_judge(j)
    return rp + sp, dict(samples=len(got))


def j_spifram(dump, tmp, cfg):
    """sigrok spi (MOSI per CS frame): 9F / 06 / 02 aa aa D0..D3 / 03 aa aa, the data the run wrote"""
    import bench_progs as BP
    import t0_common as T
    j = remap(dump, os.path.join(tmp, "sfr.bin"), {0: 0, 1: 1, 2: 4, 3: 2})
    rc, lines = T.sigrok(j, 4, "spi:clk=0:mosi=1:miso=2:cs=3:cpol=0:cpha=0", "spi=mosi-transfer")
    fr = [[w.upper() for w in l.split(":", 1)[1].split()] for l in lines if l.startswith("spi-1:")]
    rc2, lines2 = T.sigrok(j, 4, "spi:clk=0:mosi=1:miso=2:cs=3:cpol=0:cpha=0", "spi=miso-transfer")
    mi = [[w.upper() for w in l.split(":", 1)[1].split()] for l in lines2 if l.startswith("spi-1:")]
    p = [] if rc == 0 and rc2 == 0 else ["sigrok-cli exited %d / %d" % (rc, rc2)]
    if [f[:1] for f in fr] != [["9F"], ["06"], ["02"], ["03"]]:
        p.append("MOSI frames %s, want opcodes 9F 06 02 03" % fr[:5])
    elif mi[0][1:5] != ["04", "7F", "03", "02"]:
        p.append("MISO RDID %s, want 04 7F 03 02" % mi[0][1:5])
    data = cfg.get("data_written")
    if data and len(mi) >= 4 and mi[3][3:7] != data.upper().split():
        p.append("MISO read %s, wrote %s" % (mi[3][3:7], data))
    return p, dict(frames=len(fr))


def j_lan8720(dump, tmp, cfg):
    """sigrok mdio over MDC (board 0) / MDIO (board 3): decodes, and the part judge's reads"""
    import t0_common as T
    j = remap(dump, os.path.join(tmp, "md.bin"), {0: 0, 1: 3})
    rc, lines = T.sigrok(j, 2, "mdio:mdc=0:mdio=1", "mdio")
    p = [] if rc == 0 else ["sigrok-cli exited %d" % rc]
    reads = [l for l in lines if "read" in l.lower()]
    if len(reads) < 8:
        p.append("sigrok mdio decoded %d reads, want 8" % len(reads))
    return p, dict(read_lines=reads[:8])


def j_nec_carrier_full(dump, tmp, cfg):
    """the carrier on the LED pin (probe 0); with a second probe on the TSOP's OUT (sheet B7,
    probe 1) the receiver must decode the same frame: a flat receiver line is a FAIL"""
    import bench_progs as BP
    p, det = BP.NecCarrierFull.judge(dump, tmp)
    if cfg.get("_rx_probe") is not None and "receiver_sigrok" not in det:
        p = p + ["receiver (probe %d): no edges -- the TSOP never answered" % cfg["_rx_probe"]]
    return p, det


#: program -> (probe, board-pin slot in the dump) for a RECEIVER's output that is no routed pin
RX_PROBES = {"nec_carrier_full": (1, 0)}


def j_i2s_tone(dump, tmp, cfg):
    import bench_progs as BP
    j = remap(dump, os.path.join(tmp, "i2st.bin"), {1: 0, 2: 1, 3: 2})
    p, got = BP.I2STone.receiver_judge(j, 64)
    return p, dict(words=len(got))


def j_ws2812(dump, tmp, cfg):
    """at the stick's DIN (probe 0 mapped to board pin 1): both tables' windows, the 192 bits, latch"""
    import bench_progs as BP
    return BP.Ws2812.judge(dump, bit=1)



def j_ws2812_sk(dump, tmp, cfg):
    """(B14, 12-16) at the stick's DIN (probe 0 -> board pin 1): the SK6812 table's windows, the 192 bits"""
    import bench_progs as BP
    return BP.Ws2812Sk6812.judge(dump, bit=1)



def j_ws2812_dark(dump, tmp, cfg):
    """(12-16) GO DARK at the stick's DIN: 192 zero bits in the SK6812 windows"""
    import bench_progs as BP
    return BP.Ws2812Dark.judge(dump, bit=1)


def j_dshot600(dump, tmp, cfg):
    import bench_progs as BP
    return BP.DShot600.judge(dump, bit=1, min_packets=1, start=True)   # one packet a burst; the start-up checked


def j_window(dump, tmp, cfg):
    """HW-7: per A fall (board 0) the verdict on the pins (MARK board 2, SCK board 1, B board 4):
    the Pico's offsets early / just early / just inside lo / mid / just inside hi / just late /
    late each land on their side, monotone up to the synchroniser's band, all three verdicts seen"""
    import bench_progs as BP
    return BP.WindowPeer.judge(dump, classes=True)


#: program -> (gap_s between bursts, preroll, postroll, judge) -- the DUMP judges
SPECS = {
    "ws2812": (1e-3, 120, 600, j_ws2812),
    "ws2812_sk": (1e-3, 120, 600, j_ws2812_sk),
    "ws2812_dark": (1e-3, 120, 600, j_ws2812_dark),
    "dshot600": (0.5e-3, 120, 120, j_dshot600),
    "10baset": (1e-3, 0, 40, j_10baset),
    "10baset_loop": (1e-3, 0, 40, j_10baset),
    "spifram": (1e-3, 120, 120, j_spifram),
    "lan8720": (1e-3, 120, 120, j_lan8720),
    "nec_carrier_full": (20e-3, 600, 600, j_nec_carrier_full),
    "i2s_tone": (1e-3, 120, 120, j_i2s_tone),
    "spiflash": (1e-3, 120, 120, j_spiflash),
    "i2cfram": (1e-3, 600, 600, j_i2cfram),
    "nec": (20e-3, 600, 600, j_nec),
    "nec_carrier": (20e-3, 600, 600, j_nec_carrier),
    "i2s": (1e-3, 120, 120, j_i2s),
    "window": (1e-3, 120, 2000, j_window),        # one burst: passes ~22 us apart, never a 1 ms gap
}


# ------------------------------------------------------------------ edge judges (raw edge times)
# Each: fn(sr, ed {board pin: (edges, first level)}, a0, b0 (the burst, samples), n (the
# capture's samples), cfg) -> (problems, details). cfg["_record"] is the run's record when given.
UART_BAUD = 115200
#: the measured bit time against the asked one (the Pico's PIO divider is within 0.01 %)
UART_RATE_TOL = 0.005
#: a low this many bits long is a BREAK (a frame's longest low: start + 8 zeros + a bad stop = 10)
BREAK_BITS = 11
#: uart_sender.py FAULT_EVERY: 'badstop' / 'break' every 50th sender frame
UART_FAULT_EVERY = 50
UART_MIN = 20


def _pin(cfg, chip_pin, modes=("IN", "PP", "OD")):
    """the board pin the config's table routes chip pin `chip_pin` to (None: not routed)"""
    for i, (m, p) in enumerate(cfg["table"]):
        if m in modes and p == chip_pin:
            return i
    return None


def _need(ed, pins):
    return ["%s (board pin %s) has no probe in the map" % (k, b) for k, b in pins.items()
            if b is None or b not in ed]


def _ns(x, sr):
    return round(float(x) / sr * 1e9, 1)


def uart_frames(e, l0, lo, hi, T, n):
    """8N1 frames (LSB first) of an idle-high line, decoded from its edges between samples lo and
    hi at T samples a bit: a fall at or after the previous frame's stop sample opens a frame; d0..d7
    sampled at 1.5 .. 8.5 T, the stop at 9.5 T. A low under half a bit is a GLITCH; a low of
    BREAK_BITS bits or more a BREAK (no frame). -> dict(frames [(start, data, stop)], breaks
    [(start, low bits)], glitches [sample], T_fit: samples a bit by least squares over every edge
    inside a frame against its start fall, dev_max: the farthest such edge from its bit boundary)"""
    e = np.asarray(e, np.int64)
    d = _dirs(e, l0)
    F = e[(d == 0) & (e >= lo) & (e <= hi)]
    offs = (np.arange(1, 10) + 0.5) * T
    frames, brk, gl, ms, offl = [], [], [], [], []
    i, t_ok = 0, -1.0
    while i < len(F):
        f = int(F[i])
        if f < t_ok:
            i = int(np.searchsorted(F, t_ok, side="left"))
            continue
        k = int(np.searchsorted(e, f, side="right"))          # e[k - 1] == f
        nxt = int(e[k]) if k < len(e) else n
        if nxt - f < 0.5 * T:
            gl.append(f)
            i += 1
            continue
        if nxt - f >= BREAK_BITS * T:
            brk.append((f, round((nxt - f) / T, 1)))
            t_ok = nxt
            i += 1
            continue
        if f + 9.75 * T >= n:                                  # cut by the capture's end
            break
        lv = level(e, l0, np.floor(f + offs).astype(np.int64))
        frames.append((f, int(sum(int(lv[j]) << j for j in range(8))), int(lv[8])))
        k1 = int(np.searchsorted(e, f + 9.75 * T, side="right"))
        off = (e[k:k1] - f).astype(np.float64)
        ms.append(np.round(off / T))
        offl.append(off)
        t_ok = f + 9.5 * T
        i += 1
    m = np.concatenate(ms) if ms else np.zeros(0)
    off = np.concatenate(offl) if offl else np.zeros(0)
    keep = m >= 1
    m, off = m[keep], off[keep]
    t_fit = float((m * off).sum() / (m * m).sum()) if len(m) else None
    dev = float(np.abs(off - m * t_fit).max()) if len(m) else None
    return dict(frames=frames, breaks=brk, glitches=gl, T_fit=t_fit, dev_max=dev)


def _uart_mode(cfg):
    u = cfg.get("_uart") or (cfg.get("_record") or {}).get("peer") or {}
    if u.get("mode"):
        return u["mode"]
    if cfg.get("uart_badstop"):
        return "badstop"
    if cfg.get("uart_break"):
        return "break"
    f = (cfg.get("_record") or {}).get("fault")
    return f if f in ("badstop", "break") else "ok"


def j_uart(sr, ed, a0, b0, n, cfg):
    """HW-15 (B9 uartrx / B9b uartrec): THE LINE the chip receives (J11 B20, the Pico's
    uart_sender.py), decoded off the wire. Judged: the bit time against the ASKED baud (115200 x (1 +
    --uart-err-pct / 100)) within UART_RATE_TOL; every edge on its bit grid; the idle after each
    frame >= the program's GAP_BITS (uartrx 20, uartrec 30: the chip's PC link needs it); no
    glitch; then the bytes by part_judges' OWN rule (uart_rx / uart_rec, clean mode) on the records
    the chip would make of them. --uart-mode badstop / break: the faults must sit exactly
    UART_FAULT_EVERY frames apart (a BREAK is no frame: the sender inserts it, none is lost). The
    bytes go to part_judges with every stop 1: the stops are judged here, by the mode."""
    import bench_progs as BP
    import part_judges as PJ
    prog = cfg["program"]
    u = cfg.get("_uart") or (cfg.get("_record") or {}).get("peer") or {}   # CLI flags first, else the run record's --peer
    err = float(u.get("err_pct") or 0.0)
    mode = _uart_mode(cfg)
    need = int(u.get("gap") or {"uartrx": BP.UartRx.GAP_BITS, "uartrec": BP.UartRec.GAP_BITS}[prog])
    pin = _pin(cfg, 3, ("IN",))
    if pin not in ed:
        return ["the UART line (board pin %s) has no probe in the map" % pin], {}
    e, l0 = ed[pin]
    baud = UART_BAUD * (1 + err / 100.0)
    T = sr / baud
    dec = uart_frames(e, l0, a0, b0, T, n)
    if dec["T_fit"] and abs(dec["T_fit"] / T - 1) > 0.01:     # far from the asked rate: re-read at its own
        dec = dict(uart_frames(e, l0, a0, b0, dec["T_fit"], n), T_fit=dec["T_fit"], dev_max=dec["dev_max"])
    fr, brk = dec["frames"], dec["breaks"]
    # the capture opened mid-frame (its first edge within a frame of sample 0): that "frame" may
    # have started on a data bit's fall -- dropped, never judged
    lead_cut = bool(fr) and a0 < 11 * T and fr[0][0] == a0
    if lead_cut:
        fr = fr[1:]
    p = []
    det = dict(asked=dict(err_pct=err, baud=round(baud, 1), mode=mode, gap_bits=need),
               frames=len(fr), breaks=len(brk), glitches=len(dec["glitches"]), dropped_first=lead_cut)
    if dec["T_fit"]:
        got = sr / dec["T_fit"]
        det.update(baud_measured=round(got, 1), vs_115200_pct=round((got / UART_BAUD - 1) * 100, 3),
                   vs_asked_pct=round((got / baud - 1) * 100, 3), bit_us=round(dec["T_fit"] / sr * 1e6, 4),
                   edge_dev_max_ns=_ns(dec["dev_max"], sr), quantum_ns=_ns(1, sr))
        if abs(got / baud - 1) > UART_RATE_TOL:
            p.append("bit time %.4f us = %.1f baud, asked %.1f (%+g %%): %+.3f %% off, want within %g %%"
                     % (dec["T_fit"] / sr * 1e6, got, baud, err, (got / baud - 1) * 100, UART_RATE_TOL * 100))
        lim = max(1.5, 0.05 * dec["T_fit"])
        if dec["dev_max"] > lim:
            p.append("an edge %s ns off its bit boundary, want <= %s ns" % (_ns(dec["dev_max"], sr), _ns(lim, sr)))
    if len(fr) < UART_MIN:
        p.append("%d frames on the line, want >= %d" % (len(fr), UART_MIN))
    if dec["glitches"]:
        p.append("%d glitch(es) (a low under half a bit) at %s ms"
                 % (len(dec["glitches"]), [round(g / sr * 1e3, 3) for g in dec["glitches"][:4]]))
    bt = [t for t, _l in brk]
    tb = dec["T_fit"] or T
    idle = [(f1 - f0) / tb - 10 for (f0, _a, _b), (f1, _c, _d) in zip(fr, fr[1:])
            if not any(f0 < t < f1 for t in bt)][1:]          # the first may be a mid-frame start
    if idle:
        det["idle_bits_min"] = round(min(idle), 2)
        if min(idle) < need - 0.5:
            p.append("idle %.2f bits after a frame, the %s program needs >= %d (uart_sender gap=%d)"
                     % (min(idle), prog, need, need))
    ferr = [i for i, (_f, _d, s) in enumerate(fr) if not s]
    det["framing_errors"] = len(ferr)
    if mode == "badstop":
        if not ferr:
            p.append("badstop: no framing error on the line")
        elif any(b - a != UART_FAULT_EVERY for a, b in zip(ferr, ferr[1:])):
            p.append("badstop: framing errors at frames %s, want exactly %d apart" % (ferr[:6], UART_FAULT_EVERY))
        if brk:
            p.append("%d BREAK(s) on a badstop line" % len(brk))
    elif mode == "break":
        if not brk:
            p.append("break: no BREAK on the line")
        between = [sum(1 for f, _d, _s in fr if t0 < f < t1) for t0, t1 in zip(bt, bt[1:])]
        if any(c != UART_FAULT_EVERY for c in between):
            p.append("break: %s frames between BREAKs, want exactly %d" % (between[:6], UART_FAULT_EVERY))
        det["break_bits"] = sorted(set(l for _t, l in brk))[:4]
        if ferr:
            p.append("framing errors at frames %s (outside the BREAKs)" % ferr[:4])
    else:
        if ferr:
            p.append("framing errors at frames %s" % ferr[:4])
        if brk:
            p.append("%d BREAK(s) on the line (mode ok)" % len(brk))
    # the data by part_judges' own rule: every stop judged above, so the records go in with stop 1
    # (a BREAK is no frame: the sender inserts it)
    clean = [(f, d, 1) for f, d, _s in fr]
    if prog == "uartrec":
        pc = bytes(b for _f, d, s in clean for b in (0, d, s << 7))
        pp, pdet = PJ.uart_rec(pc, dict(uart_min=UART_MIN))
    else:
        pc = bytes(b for _f, d, s in clean for b in (d, (s << 7) | (d >> 1)))
        pp, pdet = PJ.uart_rx(pc, dict(uart_min=UART_MIN))
    p += ["the bytes (part_judges.%s): %s" % ("uart_rec" if prog == "uartrec" else "uart_rx", x)
          for x in pp if "whole frames" not in x]
    det["first"] = ("%02X" % clean[0][1]) if clean else None
    rec = cfg.get("_record") or {}
    if rec.get("pc_bytes"):
        chip = bytes.fromhex(rec["pc_bytes"])
        cd = chip[1::3] if prog == "uartrec" else chip[0::2]
        wire = bytes(d for _f, d, _s in fr)
        det["chip_frames"] = len(cd)
        det["chip_bytes_on_the_wire"] = (wire.find(cd) >= 0) if cd else None   # information only
    return p, det


def j_spitgt(sr, ed, a0, b0, n, cfg):
    """HW-6 (B12) SPI TARGET, the Pico master (spi_master.py): every CS-low frame's SCK rises (mode
    0: both sides sample on the rise; MSB first) -> MOSI and MISO bytes == bench_progs.SpiTarget's
    (30+k, C0+k) / (A0+k, 50+k), N frames of 16 bits, no SCK edge outside CS-low, READY up before the
    first CS fall. PICO_SPI_SCK (model/premises.py: "two SCK edges of one polarity at least one
    period apart"): every same-polarity SCK edge pair >= 1 / SCK_HZ (2 us), every high and low >=
    half of it, each within one sample (the analyser's quantum: sample at 100 MHz for 0.5 %).
    (12-20) THE CLASS FROM THE CONFIG: bench_progs.PROGRAMS[cfg program] -- SpiTarget1M (1 MHz, MISO
    only: the chip captures no MOSI, so chip_mosi_equal_wire is not reported) or SpiTargetM1 (mode 1:
    the master changes MOSI at the rise and both sides sample at the FALL). The limit is the class's
    SCK_HZ; the Pico sends 30+k, C0+k in every mode, read off the wire here."""
    import bench_progs as BP
    S = BP.PROGRAMS.get(cfg.get("program"), BP.SpiTarget)
    mode, mosi_cap = getattr(S, "MODE", 0), getattr(S, "MOSI_CAP", True)
    pins = dict(SCK=_pin(cfg, S.SCK, ("IN",)), MOSI=_pin(cfg, S.MOSI, ("IN",)), CS=_pin(cfg, S.CS, ("IN",)),
                MISO=_pin(cfg, S.MISO, ("PP",)), READY=_pin(cfg, S.READY, ("PP",)))
    miss = _need(ed, pins)
    if miss:
        return miss, {}
    inb = lambda x: x[(x >= a0) & (x <= b0)]
    es, ls = ed[pins["SCK"]]
    ec, lc = ed[pins["CS"]]
    er, lr = ed[pins["READY"]]
    ds, dc, dr = _dirs(es, ls), _dirs(ec, lc), _dirs(er, lr)
    rises, falls = inb(es[ds == 1]), inb(es[ds == 0])
    cs_f, cs_r = inb(ec[dc == 0]), inb(ec[dc == 1])
    frames = []
    for f in cs_f:
        k = int(np.searchsorted(cs_r, f, side="right"))
        frames.append((int(f), int(cs_r[k]) if k < len(cs_r) else int(b0) + 1))
    p, mosi, miso, nbits, per, hiw, low = [], [], [], [], [], [], []
    for f, r in frames:
        R = rises[(rises > f) & (rises < r)]
        Fl = falls[(falls > f) & (falls < r)]
        Smp = R if mode in (0, 3) else Fl          # CPHA 0 (CPOL 0): the rise; mode 1: the fall
        nbits.append(len(Smp))
        bm = level(*ed[pins["MOSI"]], Smp)
        bi = level(*ed[pins["MISO"]], Smp)
        for out, bits in ((mosi, bm), (miso, bi)):
            out += [int(sum(int(b) << (7 - j) for j, b in enumerate(bits[8 * i:8 * i + 8])))
                    for i in range(len(bits) // 8)]
        per += np.diff(R).tolist() + np.diff(Fl).tolist()
        j = np.searchsorted(Fl, R, side="right")
        hiw += (Fl[j[j < len(Fl)]] - R[j < len(Fl)]).tolist()
        j = np.searchsorted(R, Fl, side="right")
        low += (R[j[j < len(R)]] - Fl[j < len(R)]).tolist()
    allsck = np.concatenate([rises, falls])
    inside = np.zeros(len(allsck), bool)
    for f, r in frames:
        inside |= (allsck > f) & (allsck < r)
    stray = int((~inside).sum())
    t_ext = sr / S.SCK_HZ
    det = dict(frames=len(frames), bits=sorted(set(nbits)), mosi=" ".join("%02X" % b for b in mosi),
               miso=" ".join("%02X" % b for b in miso), quantum_ns=_ns(1, sr))
    if per:
        det.update(sck_hz_mean=round(sr / float(np.mean(per)), 1), sck_period_min_ns=_ns(min(per), sr),
                   sck_high_min_ns=_ns(min(hiw), sr) if hiw else None, sck_low_min_ns=_ns(min(low), sr) if low else None)
        ok = min(per) >= t_ext - 1 and (not hiw or min(hiw) >= t_ext / 2 - 1) and (not low or min(low) >= t_ext / 2 - 1)
        det["PICO_SPI_SCK"] = dict(limit_hz=S.SCK_HZ, max_hz_measured=round(sr / float(min(per)), 1),
                                   margin_ns=round((min(per) - t_ext) / sr * 1e9, 1), within_quantum=bool(ok))
        if min(per) < t_ext - 1:
            p.append("SCK faster than the %d Hz limit: a same-polarity edge pair %s ns apart, want >= %s ns"
                     % (S.SCK_HZ, _ns(min(per), sr), _ns(t_ext, sr)))
        for name, w in (("high", hiw), ("low", low)):
            if w and min(w) < t_ext / 2 - 1:
                p.append("SCK %s %s ns, want >= %s ns (half the limit's period)" % (name, _ns(min(w), sr), _ns(t_ext / 2, sr)))
    if len(frames) != S.N:
        p.append("%d CS frames, want %d" % (len(frames), S.N))
    if any(x != 16 for x in nbits):
        p.append("SCK sample edges per frame %s, want 16" % nbits)
    if mosi != S.mosi():
        p.append("MOSI %s, want %s" % (det["mosi"], " ".join("%02X" % b for b in S.mosi())))
    if miso != S.miso():
        p.append("MISO %s, want the feed's %s" % (det["miso"], " ".join("%02X" % b for b in S.miso())))
    if stray:
        p.append("%d SCK edge(s) while CS is high" % stray)
    rr = inb(er[dr == 1])
    if frames and not len(rr) and int(level(er, lr, frames[0][0] - 1)) == 1 and a0 == int(min(
            x[0] for x in (es, ec, er) if len(x))):
        det["ready"] = "already high when the capture opened (its rise not captured)"
    elif not len(rr) or (frames and rr[0] > frames[0][0]):
        p.append("READY did not rise before the first CS fall")
    elif frames:
        det["ready_to_first_cs_us"] = round((frames[0][0] - rr[0]) / sr * 1e6, 2)
    rec = cfg.get("_record") or {}
    if mosi_cap and rec.get("pc_bytes") is not None and rec.get("pc_bytes") != "":
        det["chip_mosi_equal_wire"] = bytes.fromhex(rec["pc_bytes"]) == bytes(mosi)   # information
    return p, det


#: (12-17) the locked RTL's DE lead on a run's FIRST message: 668 cycles, not one bit (521) -- the first
#: byte reaches the lane after DE is up (start-up); every later message: one bit. Source: the bench sim
#: on the locked src (run_bench_core --arm rs485: 668 / 521 / 521), matched on HW-SB5 12-17 run 5
#: (668.4 / 520.8 / 521.4). The capture must hold the run's start (triggered on the first DE rise).
RS485_FIRST_LEAD_CYC = 668


def j_rs485(sr, ed, a0, b0, n, cfg):
    """HW-11 (B11) RS-485: per message, DE (board 2) and the chip's TX (DI, board 0): the DE lead =
    its rise to the first start bit's fall, the DE lag = its fall minus the last frame's stop end
    (start + 10 T), T = 521 cycles (115200 at 60 MHz). THE RTL (bench_progs.Rs485): DE rises ONE
    BIT before the start, falls AT the stop bit's end -- lead T and lag 0, each within tol = 2
    samples + 2 cycles; the requirement: lead >= DE_LEAD_MIN_NS, lag in [0, T] (the sim's PEER
    18). The message on DI and on B's RO (board 1) == 52 53 34 38, stop bits 1; TX never moves while
    DE is low (from the first start to the last whole message's DE fall). A DE-high interval cut
    by the run's end (fewer than the message's frames, the burst's last) is reported, not judged."""
    import bench_progs as BP
    import clock
    R = BP.Rs485
    pins = dict(DI=_pin(cfg, R.TX, ("PP",)), DE=_pin(cfg, R.DE, ("PP",)), RO=_pin(cfg, R.RX, ("IN",)))
    miss = _need(ed, pins)
    if miss:
        return miss, {}
    tc = clock.per_rate(115200, clock.target_hz("fpga"))
    cyc = sr / CHIP_HZ
    T = tc * cyc
    tol = 2 + 2 * cyc
    edi, ldi = ed[pins["DI"]]
    ede, lde = ed[pins["DE"]]
    ero, lro = ed[pins["RO"]]
    dde = _dirs(ede, lde)
    inb = lambda x: x[(x >= a0) & (x <= b0)]
    der, def_ = inb(ede[dde == 1]), inb(ede[dde == 0])
    msg = list(R.MSG)
    p, msgs, partial = [], [], []
    for r in der:
        k = int(np.searchsorted(def_, r, side="right"))
        f = int(def_[k]) if k < len(def_) else None
        fr = uart_frames(edi, ldi, r, f if f is not None else b0, T, n)["frames"]
        last = r == der[-1]
        if f is None or (last and len(fr) < len(msg)):
            partial.append(dict(t_ms=round(r / sr * 1e3, 3), frames=len(fr)))
            continue
        m = dict(t_ms=round(r / sr * 1e3, 3), data=[d for _t, d, _s in fr], stops=[s for _t, _d, s in fr],
                 lead=(fr[0][0] - r) if fr else None, lag=(f - (fr[-1][0] + 10 * T)) if fr else None, de=(int(r), f))
        ro = uart_frames(ero, lro, r, f + 10 * T, T, n)["frames"]
        m["ro"] = [d for _t, d, _s in ro]
        msgs.append(m)
    det = dict(messages=len(msgs), partial=partial, T_cycles=tc, quantum_ns=_ns(1, sr), tol_samples=round(tol, 2))
    if not msgs:
        return ["no whole message (DE high around %d frames) in the burst" % len(msg)], det
    lead_min = R.DE_LEAD_MIN_NS * 1e-9 * sr
    for i, m in enumerate(msgs):
        if m["lead"] is None:
            p.append("message %d: DE high, no start bit on DI" % i)
            continue
        if m["lead"] < lead_min:
            p.append("message %d: DE lead %s ns < %d ns" % (i, _ns(m["lead"], sr), R.DE_LEAD_MIN_NS))
        want, why = ((RS485_FIRST_LEAD_CYC * cyc, "the run's first message, start-up") if i == 0
                     else (T, "one bit"))
        if abs(m["lead"] - want) > tol:
            p.append("message %d: DE lead %.1f cycles, the RTL's is %d (%s) +- %.1f"
                     % (i, m["lead"] / cyc, round(want / cyc), why, tol / cyc))
        if not -tol <= m["lag"] <= T + tol:
            p.append("message %d: DE released %.1f cycles from the stop end, want 0..%d" % (i, m["lag"] / cyc, tc))
        if m["data"] != msg or not all(m["stops"]):
            p.append("message %d on DI: %s stops %s, want %s" % (i, " ".join("%02X" % b for b in m["data"]),
                     m["stops"], " ".join("%02X" % b for b in msg)))
        if m["ro"] != msg:
            p.append("message %d on RO (the bus through B): %s, want %s"
                     % (i, " ".join("%02X" % b for b in m["ro"]), " ".join("%02X" % b for b in msg)))
    # TX never moves while DE is low: from the first message's DE rise to the last whole one's fall
    lo_t, hi_t = msgs[0]["de"][0], msgs[-1]["de"][1]
    dide = edi[(edi > lo_t) & (edi < hi_t)]
    moved = dide[level(ede, lde, dide) == 0] if len(dide) else dide
    if len(moved):
        p.append("TX (DI) moved %d time(s) while DE was low, first at %.3f ms" % (len(moved), moved[0] / sr * 1e3))
    # B's RO behind DI (the two transceivers), information
    lat = []
    for m in msgs:
        x = edi[(edi > m["de"][0]) & (edi < m["de"][1])]
        j = np.searchsorted(ero, x, side="left")
        ok = j < len(ero)
        lat += (ero[j[ok]] - x[ok]).tolist()
    det.update(lead_cycles=[round(float(m["lead"]) / cyc, 1) for m in msgs if m["lead"] is not None][:8],
               lag_cycles=[round(float(m["lag"]) / cyc, 1) for m in msgs if m["lag"] is not None][:8],
               ro_delay_ns_median=_ns(float(np.median(lat)), sr) if lat else None,
               ro_delay_ns_max=_ns(max(lat), sr) if lat else None)
    rec = cfg.get("_record") or {}
    if rec.get("pc_bytes"):
        chip = bytes.fromhex(rec["pc_bytes"])
        det["chip_frames"] = len(chip) // 2                              # information
    return p, det


def j_nec_rx(sr, ed, a0, b0, n, cfg):
    """HW-12 (B7b) THE TSOP'S OUTPUT as a WITNESS (J11 B20, active low): the line sampled at the
    chip's own step (bench_progs.NecReceive.SAMP = 8,438 cycles, a quarter NEC unit: 1406.3 samples
    at 10 MHz) and decoded by part_judges.nec_decode, the rule the chip's record is judged by: >= 1
    whole frame, both complements right, address / command == nec_expect (00 / 45); no frame decoded
    wrong except one cut by the capture's end. The leader's mark / space and the bit widths in us
    off the raw edges (information: the TSOP38238 stretches marks by up to a few carrier cycles)."""
    import bench_progs as BP
    import part_judges as PJ
    pin = _pin(cfg, BP.NecReceive.S, ("IN",))
    if pin not in ed:
        return ["the TSOP line (board pin %s) has no probe in the map" % pin], {}
    e, l0 = ed[pin]
    step = sr * BP.NecReceive.SAMP / CHIP_HZ
    lo = max(0.0, a0 - 8 * step)
    t = lo + np.arange(int((min(n - 1, b0 + 8 * step) - lo) / step) + 1) * step
    samples = level(e, l0, np.floor(t).astype(np.int64)).tolist()
    fr = PJ.nec_decode(samples, PJ.NEC_SAMPLES_PER_UNIT, active_low=True)
    want = cfg.get("nec_expect") or [0x00, 0x45]
    good = [f for f in fr if not f.get("repeat") and f.get("ok")]
    bad = [f for f in fr if not f.get("ok")]
    p = []
    cut = bool(bad) and bad[-1] is fr[-1] and (n - b0) < 0.005 * sr and len(fr[-1].get("bytes") or []) < 4
    if cut:
        bad = bad[:-1]
    if not good:
        p.append("no whole NEC frame on the line (%s)" % ([f.get("why") for f in fr][:3] or "no leader"))
    if bad:
        p.append("%d NEC frame(s) decoded wrong: %s" % (len(bad), [f.get("why") or f.get("bytes") for f in bad][:3]))
    wrong = [f for f in good if [f["addr"], f["cmd"]] != list(want)]
    if wrong:
        p.append("address / command %s, want %02X / %02X"
                 % (["%02X/%02X" % (f["addr"], f["cmd"]) for f in wrong][:3], want[0], want[1]))
    # the raw widths (us), active low: marks = lows, spaces = highs
    d = _dirs(e, l0)
    ee = e[(e >= a0) & (e <= b0)]
    dd = d[(e >= a0) & (e <= b0)]
    w = np.diff(ee) / sr * 1e6
    mk, sp = w[dd[:-1] == 0], w[dd[:-1] == 1]
    med = lambda x: round(float(np.median(x)), 1) if len(x) else None
    det = dict(frames=len([f for f in fr if not f.get("repeat")]), good=len(good),
               repeats=len([f for f in fr if f.get("repeat") and f.get("ok")]), samples=len(samples),
               step_samples=round(step, 3), cut_at_end=cut,
               decoded=["%02X/%02X/%02X/%02X" % tuple(f["bytes"]) for f in good][:6],
               leader_mark_us=[round(float(x), 1) for x in mk[mk > 6000]][:6],
               leader_space_us=[round(float(x), 1) for x in sp[(sp > 3500) & (sp < 5500)]][:6],
               bit_mark_us_median=med(mk[(mk > 300) & (mk < 900)]),
               space0_us_median=med(sp[(sp > 300) & (sp < 900)]),
               space1_us_median=med(sp[(sp > 1300) & (sp < 2100)]))
    rec = cfg.get("_record") or {}
    part = (rec.get("part") or {}).get("nec_rx")
    if part:
        det["chip_good_frames"] = part.get("good")                       # information
    return p, det


def j_servo(sr, ed, a0, b0, n, cfg):
    """B15b servo PWM (J11 A20): every whole high PULSE_US (1000 us) and every rise-to-rise period 20 ms,
    each within 1 sample + 2 cycles + clock.SOURCE_PPM (the board's provisional accuracy); >= 2
    pulses; a burst's last edge followed by silence (the run's release) is not a pulse's end.
    (12-19) THE RUN'S FIRST PULSE is ServoPwm.START_EXTRA (122) cycles longer, and so the first
    period (the locked RTL's start-up, as ClockOut.START_HIGH): the capture must hold the run's
    start (triggered on the first rise)."""
    import bench_progs as BP
    import clock
    S = BP.ServoPwm
    pin = _pin(cfg, S.PIN, ("PP",))
    if pin not in ed:
        return ["the PWM pin (board pin %s) has no probe in the map" % pin], {}
    e, l0 = ed[pin]
    d = _dirs(e, l0)
    sel = (e >= a0) & (e <= b0)
    ee, dd = e[sel], d[sel]
    if len(ee) and (n - ee[-1]) > 0.1 * sr:
        ee, dd = ee[:-1], dd[:-1]
    R, F = ee[dd == 1], ee[dd == 0]
    j = np.searchsorted(F, R, side="right")
    hi = (F[j[j < len(F)]] - R[j < len(F)]).astype(float)
    per = np.diff(R).astype(float)
    ppm = clock.SOURCE_PPM["fpga"] * 1e-6
    ww, wp = S.PULSE_US * 1e-6 * sr, S.PERIOD / CHIP_HZ * sr
    xs = S.START_EXTRA / CHIP_HZ * sr                    # the start-up's extra, in samples
    tol = lambda x: 1 + 2 * sr / CHIP_HZ + ppm * x
    want_w = np.full(len(hi), ww); want_w[:1] += xs      # the run's first pulse
    want_p = np.full(len(per), wp); want_p[:1] += xs     # and its first period
    p = []
    if len(hi) < 2:
        p.append("%d whole pulses, want >= 2" % len(hi))
    if len(hi) and np.abs(hi - want_w).max() > tol(ww):
        p.append("pulse widths %s us, want the first %.2f and the rest %g, +- %.2f"
                 % ([round(float(x) / sr * 1e6, 2) for x in hi[:4]], (ww + xs) / sr * 1e6, S.PULSE_US, tol(ww) / sr * 1e6))
    if len(per) and np.abs(per - want_p).max() > tol(wp):
        p.append("periods %s us, want the first %.2f and the rest %g, +- %.2f"
                 % ([round(float(x) / sr * 1e6, 1) for x in per[:4]], (wp + xs) / sr * 1e6, wp / sr * 1e6, tol(wp) / sr * 1e6))
    return p, dict(pulses=len(hi), width_us_mean=round(float(hi.mean()) / sr * 1e6, 3) if len(hi) else None,
                   period_us_mean=round(float(per.mean()) / sr * 1e6, 2) if len(per) else None, quantum_ns=_ns(1, sr))


#: program -> (gap_s between bursts, judge) -- the EDGE judges
def j_loop_ws2812(sr, ed, a0, b0, n, cfg):
    """(B26, 12-15) THE FULL LOOP's speak run: BOTH wires -- J11 B20 (the Pico's frames, board pin 0) and
    J11 A20 (the chip's generated frame, board pin 1) -- by fpga/host/loop_ws2812.speak_judge: the chip's
    frame == the Pico's, bit for bit; every chip pulse inside the SNIFF's WS2812B table(s) (12-16); its latch;
    the Pico's frame == the spec's bits (the sniff read it right). One burst: the Pico never pauses 2 s."""
    import loop_ws2812 as LW
    return LW.capture_edges_judge(sr, ed, a0, b0, n, cfg)


EDGE_SPECS = {
    "uartrx": (0.5, j_uart),
    "uartrec": (0.5, j_uart),
    "spitgt": (0.05, j_spitgt), "spitgt_1m": (0.05, j_spitgt), "spitgt_m1": (0.05, j_spitgt),
    "rs485": (0.05, j_rs485),
    "nec_rx": (1.0, j_nec_rx),
    "servo": (0.5, j_servo),
    "loop_ws2812": (2.0, j_loop_ws2812),
}


#: program -> its default probe map when it is not the routed pins' (`default_probes`): B26's speak
#: config routes J11 A20 only, but its capture holds the Pico's wire too (the B26 sheet: probe 0 on J11
#: B20, probe 1 on J11 A20)
PROBE_MAPS = {"loop_ws2812": {0: 0, 1: 1}}


# ------------------------------------------------------------------ clockout (B16), streamed
CLOCK_GAP_S = 0.5                 # a silence this long: the run stopped (the clock never pauses)
CLOCK_EDGE_CAP_X = 20             # keep at most 20 x the edges a 1 kHz clock makes, else: not it
CLOCK_ASYM_NS = 20.0              # pad / threshold rise-fall asymmetry allowed on a high / low
CLOCK_TIMEBASE = ("f_measured is against the DSLogic's OWN timebase: its stated accuracy bounds the "
                  "ppm (record it beside the result); the Pico's clock_check.py ratio board / Pico is "
                  "independent of the analyser")


def judge_clockout(cap, cfg, pmap, quiet=False):
    """HW-5 / B16: the chip divides the board clock to 1 kHz (bench_progs.ClockOut: exactly 60,000
    board cycles a period, high 30,000). From the clock pin's raw edges, the blocks streamed:
      every whole period (rise to rise AND fall to fall) within the mean +- 1 sample -- jitter within
      the analyser's quantum (at 10 MHz an edge quantises to 6 chip cycles, so a +-1 CYCLE rule
      cannot hold); no missing edge (a period > 1.5 nominal) or extra one (a high / low < 1/4);
      every high and low within half the mean period +- (1 sample + CLOCK_ASYM_NS);
      the mean frequency f (rises: periods / span) and its ppm against the analyser's timebase,
      within clock.SOURCE_PPM['fpga'] (the provisional figure); f_board = 60,000 x f.
    A burst's last edge followed by >= CLOCK_GAP_S of silence is the run's release, not the clock."""
    import bench_progs as BP
    import clock
    C = BP.ClockOut
    pin = _pin(cfg, C.PIN, ("PP",))
    prs = [pr for pr, b in pmap.items() if b == pin]
    z = zipfile.ZipFile(cap)
    h = dsl_header(z)
    sr, n = h["sr"], h["total"]
    f_nom = CHIP_HZ / C.PERIOD
    nominal = sr / f_nom
    base = dict(samplerate_hz=sr, samples=n, probes={str(k): v for k, v in pmap.items()})
    if not prs:
        return dict(base, bursts=[dict(problems=["the clock pin (board %s) has no probe" % pin])], verdict="FAIL")
    cap_edges = max(200000, int(CLOCK_EDGE_CAP_X * 2 * f_nom * n / sr))
    try:
        sr, ed, n = read_dsl(cap, prs[:1], max_edges=cap_edges)
    except EdgeLimit as x:
        return dict(base, bursts=[dict(problems=["%s: not a 1 kHz clock" % x])], verdict="FAIL")
    e, l0 = ed[prs[0]]
    d = _dirs(e, l0)
    gap = CLOCK_GAP_S * sr
    w = np.diff(e)
    cut = np.nonzero(w > gap)[0]
    segs = list(zip([0] + (cut + 1).tolist(), cut.tolist() + [len(e) - 1])) if len(e) else []
    per, hi, lo, nper, span, released, starts = [], [], [], 0, 0, 0, []
    for s, t in segs:
        if (e[t + 1] if t + 1 < len(e) else n) - e[t] > gap:
            t -= 1
            released += 1
        if t - s < 2:
            continue
        # THE START-UP HIGH: a run that starts in the capture (a rise after >= CLOCK_GAP_S of silence)
        # opens with C.START_HIGH board cycles high, not HALF (the program's start, measured in
        # simulation): judged against that, then left out of the steady-state periods / highs
        if d[s] == 1 and e[s] - (e[s - 1] if s else 0) > gap:
            starts.append(int(e[s + 1] - e[s]))
            s += 1
        E, D = e[s:t + 1], d[s:t + 1]
        Rr, Ff = E[D == 1], E[D == 0]
        per += [np.diff(Rr), np.diff(Ff)]
        wE = np.diff(E)
        hi.append(wE[D[:-1] == 1])
        lo.append(wE[D[:-1] == 0])
        if len(Rr) > 1:
            nper += len(Rr) - 1
            span += int(Rr[-1] - Rr[0])
    cat = lambda xs: np.concatenate(xs).astype(np.float64) if xs else np.zeros(0)
    per, hi, lo = cat(per), cat(hi), cat(lo)
    p = []
    det = dict(edges=len(e), runs=len(segs), release_edges_dropped=released, quantum_ns=_ns(1, sr),
               timebase_caveat=CLOCK_TIMEBASE)
    if len(per) < 3 or not nper:
        p.append("%d whole periods, want >= 3" % len(per))
        return dict(base, bursts=[dict(problems=p, **det)], verdict="FAIL")
    mean = float(per.mean())
    f = sr * nper / span
    ppm = (f / f_nom - 1) * 1e6
    vals, cnts = np.unique(per.astype(np.int64), return_counts=True)
    top = np.argsort(-cnts)[:6]
    det.update(periods=int(len(per)), span_s=round(span / sr, 6),
               period_samples=dict(mean=round(mean, 4), std=round(float(per.std()), 4), min=int(per.min()),
                                   max=int(per.max()), hist={str(int(vals[i])): int(cnts[i]) for i in top}),
               high_samples=dict(mean=round(float(hi.mean()), 3), min=int(hi.min()), max=int(hi.max())) if len(hi) else None,
               low_samples=dict(mean=round(float(lo.mean()), 3), min=int(lo.min()), max=int(lo.max())) if len(lo) else None,
               f_measured_hz=round(f, 9), ppm_vs_analyser=round(ppm, 4), ppm_resolution=round(1e6 / span, 4),
               f_board_hz=round(C.PERIOD * f, 3), source_ppm_provisional=clock.SOURCE_PPM["fpga"])
    missing = int((per > 1.5 * nominal).sum())
    extra = int((hi < 0.25 * nominal).sum() + (lo < 0.25 * nominal).sum())
    det.update(missing_edges=missing, extra_edges=extra)
    if missing:
        p.append("%d period(s) over 1.5 x nominal: missing edges" % missing)
    if extra:
        p.append("%d high / low(s) under 1/4 period: extra edges" % extra)
    off = np.abs(per - mean) > 1.0
    if off.any() and not (missing or extra):
        p.append("%d of %d periods beyond the mean +- 1 sample (jitter beyond the quantum): %s"
                 % (int(off.sum()), len(per), sorted(set(per[off].astype(int).tolist()))[:6]))
    hl = 1.0 + CLOCK_ASYM_NS * 1e-9 * sr
    want0 = C.START_HIGH * sr / CHIP_HZ * (mean / nominal)
    det.update(start_highs=starts, start_high_want=round(want0, 2))
    for x in starts:
        if abs(x - want0) > hl:
            p.append("start-up high %d samples, want %.2f +- %.2f (bench_progs.ClockOut.START_HIGH = %d cycles)"
                     % (x, want0, hl, C.START_HIGH))
    for name, x in (("high", hi), ("low", lo)):
        if len(x) and not (missing or extra) and np.abs(x - mean / 2).max() > hl:
            p.append("%s times %s samples, want %.2f +- %.2f" % (name, sorted(set(x.astype(int).tolist()))[:6], mean / 2, hl))
    if abs(ppm) > clock.SOURCE_PPM["fpga"]:
        p.append("%+.2f ppm against the analyser: outside the provisional +-%d ppm (clock.SOURCE_PPM['fpga'])"
                 % (ppm, clock.SOURCE_PPM["fpga"]))
    if not quiet:
        print("  clock: %d periods over %.3f s, mean %.4f samples (min %d max %d), f %.6f Hz = %+.3f ppm "
              "vs the analyser (resolution %.3f ppm) -> f_board %.1f Hz; problems %s"
              % (len(per), span / sr, mean, per.min(), per.max(), f, ppm, 1e6 / span, C.PERIOD * f, p or "none"))
        print("  NOTE: " + CLOCK_TIMEBASE)
    return dict(base, bursts=[dict(t_ms=round(e[0] / sr * 1e3, 3), problems=p, **det)],
                verdict="PASS" if not p else "FAIL")


# ------------------------------------------------------------------ one capture
def default_probes(cfg):
    """probe k = the k-th routed (non-OFF) board pin, in board-pin order (PROBE_MAPS: a program's own)"""
    if cfg.get("program") in PROBE_MAPS:
        return dict(PROBE_MAPS[cfg["program"]])
    pins = [i for i, (m, _p) in enumerate(cfg["table"]) if m != "OFF"]
    return {k: pin for k, pin in enumerate(pins)}


def judge_capture(cap, cfg, probes=None, quiet=False):
    prog = cfg["program"]
    pmap = probes or default_probes(cfg)
    if not probes and prog in RX_PROBES:
        rpr, rslot = RX_PROBES[prog]
        if dsl_header(zipfile.ZipFile(cap))["nprobe"] > rpr and rpr not in pmap and rslot not in pmap.values():
            pmap = dict(pmap)
            pmap[rpr] = rslot
            cfg = dict(cfg, _rx_probe=rpr)
    if prog not in SPECS and prog not in EDGE_SPECS and prog != "clockout":
        h = dsl_header(zipfile.ZipFile(cap))
        return dict(samplerate_hz=h["sr"], samples=h["total"], probes={str(k): v for k, v in pmap.items()},
                    bursts=[], verdict=NO_JUDGE, note=NO_JUDGE_NOTE % prog)
    cwd = os.getcwd()
    cap = os.path.abspath(cap)      # (12-17) before the chdir: a cwd-relative capture path broke here
    os.chdir(os.path.join(ROOT, "test"))            # the runners' imports are test/-relative
    try:
        if prog == "clockout":
            return judge_clockout(cap, cfg, pmap, quiet)
        sr, ed, n = read_dsl(cap, list(pmap))
        glitch = {}
        if prog in GLITCH_NS:
            ms = int(round(GLITCH_NS[prog] * 1e-9 * sr))
            for pr in list(ed):
                e2, d = deglitch(ed[pr][0], ms)
                ed[pr] = (e2, ed[pr][1])
                glitch[str(pr)] = d
        out = []
        if prog in EDGE_SPECS:
            gap_s, fn = EDGE_SPECS[prog]
            edb = {pin: ed[pr] for pr, pin in pmap.items()}
            for k, (a0, b0) in enumerate(bursts(sr, ed, gap_s)):
                p, det = fn(sr, edb, a0, b0, n, cfg)
                rec = dict(t_ms=round(a0 / sr * 1e3, 3), ms=round((b0 - a0) / sr * 1e3, 3), problems=list(p))
                rec.update(det)
                out.append(rec)
                if not quiet:
                    print("  burst %d at %.3f ms: %s problems %s" % (k, rec["t_ms"], det, rec["problems"] or "none"))
        else:
            gap_s, pre, post, fn = SPECS[prog]
            tmp = tempfile.mkdtemp(prefix="pe_capjudge_")
            try:
                for k, (a0, b0) in enumerate(bursts(sr, ed, gap_s)):
                    dump = os.path.join(tmp, "burst%d.bin" % k)
                    ncyc = burst_dump(sr, ed, pmap, a0, b0, pre, post, dump)
                    p, det = fn(dump, tmp, cfg)
                    rec = dict(t_ms=round(a0 / sr * 1e3, 3), cycles=ncyc, problems=list(p))
                    rec.update(det)
                    # each probe's pulse widths (ns), for the record (as eth_capture_judge's TD+ widths)
                    for pr, pin in pmap.items():
                        e = ed[pr][0]
                        e = e[(e >= a0) & (e <= b0)]
                        w = np.round(np.diff(e) / sr * 1e9).astype(int)
                        hv, hc = np.unique(w, return_counts=True)
                        rec["widths_ns_pin%d" % pin] = {int(v): int(c) for v, c in zip(hv, hc) if c > 2}
                    out.append(rec)
                    if not quiet:
                        print("  burst %d at %.3f ms: %s problems %s"
                              % (k, rec["t_ms"], {x: v for x, v in det.items()}, rec["problems"] or "none"))
            finally:
                shutil.rmtree(tmp, ignore_errors=True)
    finally:
        os.chdir(cwd)
    ok = bool(out) and all(not b["problems"] for b in out)
    r = dict(samplerate_hz=sr, samples=int(n), probes={str(k): v for k, v in pmap.items()},
             bursts=out, verdict="PASS" if ok else "FAIL")
    if prog in GLITCH_NS:
        r.update(glitch_filter_ns=GLITCH_NS[prog], glitches_dropped=glitch,
                 glitch_ruling="Nathan 12-20: pulses under %d ns ignored (setup ringing, not the chip's frames)"
                               % GLITCH_NS[prog])
    return r


def parse_probes(s):
    if not s:
        return None
    return {int(k): int(v) for k, v in (x.split("=") for x in s.split(","))}


# ------------------------------------------------------------------ the record
def top_verdict(rec):
    """VERDICT_RULE: the chip's verdict and the capture's (NO-JUDGE does not vote)"""
    chip = rec.get("chip_verdict", rec.get("verdict"))
    cap = rec.get("capture") if isinstance(rec.get("capture"), dict) else None
    votes = [cap["verdict"]] if cap and cap.get("verdict") in ("PASS", "FAIL") else []
    if chip not in ("PASS", "FAIL"):
        return chip
    return "PASS" if chip == "PASS" and all(v == "PASS" for v in votes) else "FAIL"


def attach(rec, cap, r, note=None, replace=False, old_judge_commit=None, dsview_file=None):
    """the capture's result into the run record: `capture`, `chip_verdict`, `capture_verdict`, the
    top `verdict` by VERDICT_RULE; whatever it replaces (an earlier capture section, a verdict that
    changes) goes to `history` first. -> the record (changed in place)"""
    now = time.strftime("%Y-%m-%dT%H:%M:%S")
    sec = dict(file=rel(cap), sha256=sha256(cap), judged=now, judge=judge_identity(), **r)
    if note:
        sec["note"] = note
    old = rec.get("capture") if isinstance(rec.get("capture"), dict) else None
    if old and old.get("sha256") != sec["sha256"] and not replace:
        raise SystemExit("the record already holds capture %s (sha256 %s...); this is %s (%s...): a run "
                         "has ONE capture -- pass --replace-capture to replace the link (it goes to history)"
                         % (old.get("file"), old.get("sha256", "")[:8], sec["file"], sec["sha256"][:8]))
    if dsview_file or (old and old.get("file") and not os.path.exists(os.path.join(ROOT, old["file"]))
                       and old.get("sha256") == sec["sha256"]):
        sec["dsview_file"] = dsview_file or old["file"]
    elif old and old.get("dsview_file") and old.get("sha256") == sec["sha256"]:
        sec["dsview_file"] = old["dsview_file"]
    if "chip_verdict" not in rec:
        rec["chip_verdict"] = rec.get("verdict")          # bench.py's own verdict for the run
    new_top = top_verdict(dict(rec, capture=sec))
    if old or new_top != rec.get("verdict") or rec.get("capture_verdict") is not None:
        entry = dict(replaced=now, verdict=rec.get("verdict"), chip_verdict=rec["chip_verdict"],
                     capture_verdict=rec.get("capture_verdict"),
                     judge_commit=(old or {}).get("judge", {}).get("commit") or old_judge_commit
                     or ("bench.py's verdict, before any capture judge" if not old else "unknown"),
                     note=note or ("the capture re-judged" if old else "the capture judged: VERDICT_RULE"))
        if old:
            entry["capture_section"] = old
        rec.setdefault("history", []).append(entry)
    rec["capture"] = sec
    rec["capture_verdict"] = sec["verdict"]
    rec["verdict"] = new_top
    rec["verdict_rule"] = VERDICT_RULE
    return rec


def _jsonable(x):
    """numpy scalars / arrays in a judge's details -> plain JSON"""
    if isinstance(x, np.integer):
        return int(x)
    if isinstance(x, np.floating):
        return float(x)
    if isinstance(x, np.bool_):
        return bool(x)
    if isinstance(x, np.ndarray):
        return x.tolist()
    raise TypeError("not JSON: %r" % (x,))


def write_json(path, obj):
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(obj, fh, indent=2, default=_jsonable)
        fh.write("\n")


def record_cfg(rec, cfg_path=None):
    """the program's config, at THE RECORD'S table (what was routed when it ran) and data"""
    path = cfg_path or os.path.join(ROOT, rec["config"])
    cfg = json.load(open(path, encoding="utf-8"))
    note = None
    if rec.get("config_sha256") and sha256(path) != rec["config_sha256"]:
        note = "the config changed since the run (sha256 %s... -> %s...); the record's table is used" \
               % (rec["config_sha256"][:8], sha256(path)[:8])
    if rec.get("table"):
        cfg["table"] = [[MODE_NAMES[(b >> 4) & 3], b & 0xF] for b in rec["table"]]
    if rec.get("data_written"):
        cfg["data_written"] = rec["data_written"]
    cfg["_record"] = rec
    return cfg, note


def summary(r, prog):
    if r["verdict"] == NO_JUDGE:
        return "CAPTURE-JUDGE %s: %s" % (prog, NO_JUDGE_NOTE % prog)
    return "CAPTURE-JUDGE %s: %d/%d bursts pass -- %s" % (
        prog, sum(not b["problems"] for b in r["bursts"]), len(r["bursts"]), r["verdict"])


def cmd_rejudge(a):
    """the record's capture (or --capture) judged again by THIS judge, at the record's table"""
    rec = json.load(open(a.record, encoding="utf-8"))
    old = rec.get("capture") if isinstance(rec.get("capture"), dict) else None
    cap = a.capture or (old or {}).get("file")
    if not cap or not os.path.exists(os.path.join(ROOT, cap) if not os.path.isabs(cap) else cap):
        raise SystemExit("no capture: the record links %r (a DSView name?) -- give --capture <repo .dsl>" % cap)
    cap = cap if os.path.isabs(cap) else os.path.join(ROOT, cap)
    if not in_repo(cap):
        raise SystemExit("the capture must sit in the repo (fpga/bench/switchboard/captures/)")
    cfg, cnote = record_cfg(rec)
    _uart_args(a, cfg)
    print("re-judge %s: capture %s, program %s%s" % (rel(a.record), rel(cap), cfg["program"],
                                                     "" if not cnote else " (%s)" % cnote))
    r = judge_capture(cap, cfg, parse_probes(a.probes))
    print(summary(r, cfg["program"]))
    before = (rec.get("verdict"), rec.get("capture_verdict"))
    note = a.note or "re-judged by capture_judge.py rejudge"
    if cnote:
        note += "; " + cnote
    attach(rec, cap, r, note=note, replace=a.replace_capture, old_judge_commit=a.old_judge_commit)
    write_json(a.record, rec)
    print("  record %s: verdict %s -> %s, capture_verdict %s -> %s (chip %s)"
          % (rel(a.record), before[0], rec["verdict"], before[1], rec["capture_verdict"], rec["chip_verdict"]))
    return 0


def cmd_rejudge_pitw(a):
    """a PIT-width record (bench.py run of a pitw_* config): the chip's stored store (rec.pitw.store,
    raw, never changed) re-judged by bench.pitw_verdict's CURRENT steps, offline: pitw.judge(store,
    TESTS[test]) + pitw.selfcheck (information only since 81d6f3f) + the width record == the
    config's sim_record. bench.py's other problems of the run (readback flags, ...) are kept."""
    import pitw as PW
    rec = json.load(open(a.record, encoding="utf-8"))
    cfg, cnote = record_cfg(rec)
    store = bytes.fromhex(rec["pitw"]["store"])
    t = PW.TESTS[cfg["pitw"]["test"]]
    p, det = PW.judge(store, t)
    sp, sd = PW.selfcheck(store)
    p += sp
    det.update(sd)
    want = cfg["pitw"].get("sim_record")
    got_rec = store[PW.REC_AT + PW.REC_BYTES * PW.WIRE:][:PW.REC_BYTES].hex()
    if want and got_rec != want:
        p.append("width record %s != the simulation's %s (the loopback is cycle-exact)" % (got_rec, want))
    pitw_old = lambda x: x.startswith("self-check") or x.startswith("width record") or x.startswith("PIT")
    kept = [x for x in rec.get("problems", []) if not pitw_old(x)]
    now = time.strftime("%Y-%m-%dT%H:%M:%S")
    new_p = kept + p
    new_v = "PASS" if not new_p else "FAIL"
    rec.setdefault("history", []).append(dict(
        replaced=now, verdict=rec.get("verdict"), problems=rec.get("problems"),
        pitw_judge=rec["pitw"].get("judge"), judge_commit=a.old_judge_commit or rec.get("provenance", {}).get("commit"),
        note=(a.note or "re-judged offline by capture_judge.py rejudge-pitw") + ("; " + cnote if cnote else "")))
    print("re-judge-pitw %s (%s): problems %s -> %s; verdict %s -> %s; record %s sim_record %s"
          % (rel(a.record), cfg["pitw"]["test"], rec.get("problems"), new_p, rec.get("verdict"), new_v, got_rec, want))
    rec["problems"] = new_p
    rec["pitw"]["judge"] = det
    rec["verdict"] = new_v
    rec["chip_verdict"] = new_v
    rec["verdict_rule"] = VERDICT_RULE
    rec["judge"] = dict(judge_identity(("fpga/host/pitw.py", "fpga/host/capture_judge.py")),
                        bench_py_at_head=git("rev-parse", "HEAD:fpga/host/bench.py")[1],
                        path="bench.pitw_verdict's steps (HEAD) on rec.pitw.store, offline: pitw.judge + "
                             "pitw.selfcheck (information) + sim_record", when=now)
    write_json(a.record, rec)
    return 0


def _uart_args(a, cfg):
    if getattr(a, "uart_err_pct", None) is not None or getattr(a, "uart_mode", None) or getattr(a, "uart_gap", None):
        cfg["_uart"] = dict(err_pct=a.uart_err_pct, mode=a.uart_mode, gap=a.uart_gap)


# ------------------------------------------------------------------ selftest
def write_dsl(path, sr, chans, total):
    """a DSView-shaped .dsl from edge lists: chans = [(edges (sample of the first new level), level
    at sample 0)]; blocks of 2^24 samples (total rounded up to whole bytes), LSB first"""
    total = (total + 7) // 8 * 8
    blk = 1 << 24
    nblk = (total + blk - 1) // blk
    rate = "%g MHz" % (sr / 1e6) if sr >= 1e6 else "%g kHz" % (sr / 1e3)
    hdr = ("[version]\nversion = 3\n[header]\ndriver = DSLogic\ndevice mode = 0\ncapturefile = data\n"
           "total samples = %d\ntotal probes = %d\ntotal blocks = %d\nsamplerate = %s\ntrigger time = 0\n"
           "trigger pos = 0\n" % (total, len(chans), nblk, rate) + "".join("probe%d = %d\n" % (k, k) for k in range(len(chans))))
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("header", hdr)
        for ch, (e, l0) in enumerate(chans):
            e = np.asarray(sorted(e), np.int64)
            for b in range(nblk):
                lo, hi = b * blk, min(total, (b + 1) * blk)
                lev = (l0 + int(np.searchsorted(e, lo, side="right"))) & 1
                inner = e[int(np.searchsorted(e, lo, side="right")):int(np.searchsorted(e, hi, side="left"))]
                cuts = np.concatenate(([lo], inner, [hi]))
                runs = np.diff(cuts)
                vals = ((lev + np.arange(len(runs))) & 1).astype(np.uint8)
                z.writestr("L-%d/%d" % (ch, b), np.packbits(np.repeat(vals, runs), bitorder="little").tobytes())
    return path


def _levels_to_edges(segs, t0=0.0):
    """[(level, duration samples)] from t0 -> (edges, level at 0): an edge at ceil of each change"""
    e, t, cur = [], t0, None
    l0 = segs[0][0] ^ 1 if t0 > 0 else segs[0][0]
    cur = l0
    for lv, dur in segs:
        if lv != cur:
            e.append(int(np.ceil(t)))
            cur = lv
        t += dur
    return e, l0, t


def _uart_line(sr, baud, nframes, gap, k0=0, mode="ok", lead_s=0.002, every=UART_FAULT_EVERY):
    T = sr / baud
    segs = [(1, lead_s * sr)]
    for k in range(k0, k0 + nframes):
        fault = k % every == every - 1
        if mode == "break" and fault:
            segs += [(0, 60 * T), (1, 20 * T)]
        b = (37 * k + 5) & 0xFF
        stop = 0 if (mode == "badstop" and fault) else 1
        segs += [(0, T)] + [((b >> j) & 1, T) for j in range(8)] + [(stop, T), (1, gap * T)]
    segs.append((1, 0.002 * sr))
    e, l0, t = _levels_to_edges(segs)
    return e, 1, int(t)


def _cfg(prog):
    return json.load(open(os.path.join(PROGS, prog, "config.json"), encoding="utf-8"))


def _peak_mb():
    try:
        import psutil
        mi = psutil.Process().memory_info()
        return getattr(mi, "peak_wset", getattr(mi, "rss", 0)) / 2 ** 20
    except Exception:
        return None


def _selftest_clockout(tmp):
    """12 s at 10 MHz of a 1 kHz clock at +12.5 ppm (period 9999.875 samples): streamed, PASS, the ppm
    back to +-0.05, the peak memory reported; then a missing edge and a glitch: both FAIL by name"""
    sr, secs, ppm = 10e6, 12.0, 12.5
    half = sr / 1000.0 / (1 + ppm * 1e-6) / 2
    nedge = int(secs * sr / half) - 2
    e = np.ceil(1234.5 + np.arange(nedge) * half).astype(np.int64)
    path = write_dsl(os.path.join(tmp, "clk12s.dsl"), sr, [(e, 0)], int(secs * sr))
    cfg = _cfg("clockout")
    m0 = _peak_mb()
    t0 = time.time()
    r = judge_capture(path, cfg, quiet=True)
    b = r["bursts"][0]
    assert r["verdict"] == "PASS", b["problems"]
    assert abs(b["ppm_vs_analyser"] - ppm) < 0.05, b["ppm_vs_analyser"]
    assert b["missing_edges"] == 0 and b["extra_edges"] == 0
    assert abs(b["f_board_hz"] - 60000 * 1000 * (1 + ppm * 1e-6)) < 5, b["f_board_hz"]
    m1 = _peak_mb()
    print("  clockout 12 s @ 10 MHz (%d samples, %d blocks, %d edges): PASS, %+.4f ppm (want %+.1f), f_board %.1f Hz, "
          "%d periods, %.1f s; process peak %s MB (before the judge %s MB)"
          % (r["samples"], (r["samples"] + (1 << 24) - 1) >> 24, len(e), b["ppm_vs_analyser"], ppm, b["f_board_hz"],
             b["periods"], time.time() - t0, None if m1 is None else round(m1), None if m0 is None else round(m0)))
    if m1 is not None:
        assert m1 < 512, "peak %.0f MB: not bounded" % m1
    # THE START-UP HIGH (12-15): a run starting after 0.6 s of silence, its first high START_HIGH
    # cycles -> PASS; the same with the first high HALF (no stretch) or 2 x the stretch -> FAIL by name
    import bench_progs as BP
    hs = sr / 1000.0 / 2
    for name, extra_cyc, ok in (("start-up exact", BP.ClockOut.START_HIGH - BP.ClockOut.HALF, True),
                                ("start-up none", 0, False),
                                ("start-up 2x", 2 * (BP.ClockOut.START_HIGH - BP.ClockOut.HALF), False)):
        t0s = int(0.6 * sr)
        x0 = extra_cyc * sr / CHIP_HZ
        es = np.ceil(t0s + np.concatenate([[0.0], x0 + hs * np.arange(1, 400)])).astype(np.int64)
        p3 = write_dsl(os.path.join(tmp, "clk_st%d.dsl" % extra_cyc), sr, [(es, 0)], int(es[-1]) + 20000)
        r3 = judge_capture(p3, cfg, quiet=True)
        pr3 = r3["bursts"][0]["problems"]
        assert (r3["verdict"] == "PASS") == ok and (ok or any("start-up high" in x for x in pr3)), (name, pr3)
        print("  clockout %s: %s (start highs %s, want %s)" % (name, r3["verdict"], r3["bursts"][0].get("start_highs"),
                                                              r3["bursts"][0].get("start_high_want")))
    short = e[:400]
    for name, ee, want in (("missing edge", np.delete(short, [200, 201]), "missing"),
                           ("glitch", np.sort(np.concatenate([short, [short[100] + 50, short[100] + 52]])), "extra")):
        p2 = write_dsl(os.path.join(tmp, "clk_%s.dsl" % name[:4]), sr, [(ee, 0)], int(short[-1]) + 20000)
        r2 = judge_capture(p2, cfg, quiet=True)
        assert r2["verdict"] == "FAIL" and any(want in x for x in r2["bursts"][0]["problems"]), (name, r2["bursts"][0]["problems"])
        print("  clockout %s: FAIL (%s)" % (name, r2["bursts"][0]["problems"][0]))


def _selftest_edges(tmp):
    # ---- UART: uartrx at +3 %, uartrec at -5 % gap 30, the faults, and a wrong asked baud
    for prog, err, gap, mode, ask, ok in (("uartrx", 3, 20, "ok", 3, True), ("uartrx", 3, 20, "ok", 0, False),
                                          ("uartrec", -5, 30, "ok", -5, True), ("uartrec", 0, 20, "ok", 0, False),
                                          ("uartrx", 0, 20, "badstop", 0, True), ("uartrx", 0, 20, "badstop", None, False),
                                          ("uartrec", 3, 30, "break", 3, True)):
        sr = 10e6
        e, l0, n = _uart_line(sr, UART_BAUD * (1 + err / 100.0), 260, gap, k0=17, mode=mode)
        path = write_dsl(os.path.join(tmp, "%s.dsl" % prog), sr, [(e, l0)], n)
        cfg = dict(_cfg(prog), _uart=dict(err_pct=ask or 0, mode=mode if ask is not None else "ok"))
        r = judge_capture(path, cfg, quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok, (prog, err, gap, mode, ask, b["problems"])
        print("  %s line %+d %% gap %d %s (asked %s): %s, %s baud, %d frames%s"
              % (prog, err, gap, mode, ask, r["verdict"], b.get("baud_measured"), b["frames"],
                 "" if ok else " -- " + b["problems"][0]))
    # ---- SPI target: the Pico at 500 kHz (100 MHz capture), then 'fast' (2 MHz); (12-20) the 1 MHz
    # MISO-only witness and mode 1 (the last case: a mode-0 waveform judged as mode 1 must go RED)
    import bench_progs as BP
    for prog, hz, mode, ok in (("spitgt", 500e3, 0, True), ("spitgt", 2e6, 0, False),
                               ("spitgt_1m", 1e6, 0, True), ("spitgt_1m", 2e6, 0, False),
                               ("spitgt_m1", 500e3, 1, True), ("spitgt_m1", 500e3, 0, False)):
        S = BP.PROGRAMS[prog]
        sr = 100e6
        h = sr / hz / 2
        sck, mosi, cs, miso, rdy = [], [], [], [], [500]
        t0 = 1000
        for k in range(S.N):
            f = t0 + 100000 + k * 200000
            mo, mi = (S.mosi()[2 * k] << 8) | S.mosi()[2 * k + 1], (S.miso()[2 * k] << 8) | S.miso()[2 * k + 1]
            cs += [f, f + 32 * h + 1000]
            lvm, lvi = 0, 0
            for j in range(16):
                bm, bi = (mo >> (15 - j)) & 1, (mi >> (15 - j)) & 1
                if mode == 0:       # MOSI set at the previous fall (bit 15 before CS), sampled at the rise
                    tch = f - 200 if j == 0 else f + 500 + (2 * j - 1) * h
                else:               # mode 1: set at the bit's rise, sampled at its fall
                    tch = f + 500 + 2 * j * h
                if bm != lvm:
                    mosi.append(int(tch)); lvm = bm
                if bi != lvi:
                    miso.append(int(f + 30 if (j == 0 and mode == 0) else tch + 20)); lvi = bi
                sck += [int(f + 500 + 2 * j * h), int(f + 500 + (2 * j + 1) * h)]
            if lvm:
                mosi.append(int(f + 500 + 32 * h)); lvm = 0
            if lvi:
                miso.append(int(f + 500 + 32 * h + 20)); lvi = 0
        n = t0 + 100000 + S.N * 200000 + 5000
        path = write_dsl(os.path.join(tmp, "spi.dsl"), sr, [(sck, 0), (mosi, 0), (cs, 1), (miso, 0), (rdy, 0)], n)
        r = judge_capture(path, _cfg(prog), quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok, (prog, hz, mode, b["problems"])
        print("  %s mode-%d wave SCK %.0f kHz: %s, PICO_SPI_SCK %s%s" % (prog, mode, hz / 1e3, r["verdict"], b.get("PICO_SPI_SCK"),
                                                             "" if ok else " -- " + b["problems"][0]))
    # ---- RS-485: DE ahead (the first message by RS485_FIRST_LEAD_CYC, then one bit), released at the stop end;
    # then DE late (lead 1/4 bit), TX moving with DE low, and (12-17) the first message at one bit / at 700 cycles
    for case in ("rtl", "late", "txmoves", "first521", "first700"):
        sr = 10e6
        T = 521 * sr / CHIP_HZ
        di, de, ro = [200], [], []
        t = 1000.0
        for _m in range(3):
            lead = T if case != "late" else T / 4
            if _m == 0 and case not in ("late", "first521"):
                lead = (700 if case == "first700" else RS485_FIRST_LEAD_CYC) * sr / CHIP_HZ
            de.append(int(np.ceil(t)))
            segs, cur = [], 1
            ts = t + lead
            for byte in (0x52, 0x53, 0x34, 0x38):
                for j, lv in enumerate([0] + [(byte >> i) & 1 for i in range(8)] + [1]):
                    if lv != cur:
                        di.append(int(np.ceil(ts + j * T)))
                        ro.append(int(np.ceil(ts + j * T)) + 2)
                        cur = lv
                ts += 10 * T
            de.append(int(np.ceil(ts)))
            if case == "txmoves":
                di += [int(ts + 20 * T), int(ts + 21 * T)]
            t = ts + 60 * T
        n = int(t + 1000)
        path = write_dsl(os.path.join(tmp, "rs485.dsl"), sr, [(di, 0), (ro, 1), (de, 0)], n)
        r = judge_capture(path, _cfg("rs485"), quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == (case == "rtl"), (case, b["problems"])
        print("  rs485 %s: %s, lead %s lag %s cycles%s" % (case, r["verdict"], b.get("lead_cycles", [])[:2],
                                                         b.get("lag_cycles", [])[:2], "" if case == "rtl" else " -- " + b["problems"][0]))
    # ---- NEC receive witness: a TSOP line (active low) carrying 00 / 45 twice; then a bad complement
    for ncmd, ok in ((0xBA, True), (0xBB, False)):
        sr, U = 10e6, 562.5e-6 * 10e6
        segs = [(1, 0.02 * sr)]
        for _f in range(2):
            segs += [(0, 16 * U), (1, 8 * U)]
            for byte in (0x00, 0xFF, 0x45, ncmd):
                for j in range(8):
                    segs += [(0, U), (1, 3 * U if (byte >> j) & 1 else U)]
            segs += [(0, U), (1, 108e-3 * sr - 67.5e-3 * sr)]
        e, l0, n = _levels_to_edges(segs)
        path = write_dsl(os.path.join(tmp, "necrx.dsl"), sr, [(e, l0)], int(n))
        r = judge_capture(path, _cfg("nec_rx"), quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok, b["problems"]
        print("  nec_rx line ncmd %02X: %s, decoded %s%s" % (ncmd, r["verdict"], b["decoded"], "" if ok else " -- " + b["problems"][0]))
    # ---- servo PWM: the RTL's start (the first pulse 122 cycles long), then must-fires: a first
    # pulse at the plain 1000 us, and one 60 us too long (12-19)
    import bench_progs as BP
    sr = 10e6
    x = BP.ServoPwm.START_EXTRA / CHIP_HZ * sr
    for case, first, ok in (("rtl", x, True), ("nostart", 0, False), ("longstart", 600, False)):
        e = [int(round(1000 - first)), int(1000 + 1e-3 * sr)]
        for k in range(1, 6):
            e += [int(1000 + k * 0.02 * sr), int(1000 + k * 0.02 * sr + 1e-3 * sr)]
        path = write_dsl(os.path.join(tmp, "servo.dsl"), sr, [(e, 0)], int(1000 + 6 * 0.02 * sr))
        r = judge_capture(path, _cfg("servo"), quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok, (case, b["problems"])
        print("  servo 1000 us / 20 ms, %s: %s (%d pulses)%s" % (case, r["verdict"], b["pulses"],
                                                               "" if ok else " -- " + b["problems"][0]))
    # ---- a program without a capture judge: NO-JUDGE, cleanly
    for prog in ("can_ack", "ina233", "usb", "w25q", "pitw_lb_bin_s0"):
        r = judge_capture(path, _cfg(prog), quiet=True)
        assert r["verdict"] == NO_JUDGE and "chip record is the verdict" in r["note"], r
    print("  can_ack / ina233 / usb / w25q / pitw_*: NO-JUDGE (%s)" % (NO_JUDGE_NOTE % "can_ack"))


def _selftest_loop(tmp):
    """(B26) loop_ws2812: a synthetic 100 MHz capture, probe 0 = the Pico's frames (J11 B20), probe 1 = the
    chip's generated frame (J11 A20, after its pre-frame high); the same with one chip bit flipped: FAIL"""
    import tier1 as T1
    sr = 100e6
    leds = T1.PS.B26_LEDS
    bits = "".join("1" if (w >> k) & 1 else "0" for w in leds for k in range(23, -1, -1))
    cfg = dict(program="loop_ws2812", table=[["OFF", 0], ["PP", 9]] + [["OFF", 0]] * 6,
               b26=dict(tables=["WS2812B"], spec=dict(bits=bits)))
    pico = [(0, 100000.0)] + T1.PS.ws2812_frame(leds, 406.7, 860.0, 806.7, 460.0, 300470.0) * 3
    for flip, ok in ((None, True), (7, False)):
        chip = T1.PS.ws2812_frame(leds, 400.0, 866.7, 800.0, 466.7, 300466.7)
        if flip is not None:
            h = chip[2 * flip][1]
            chip[2 * flip], chip[2 * flip + 1] = (1, 800.0 if h == 400.0 else 400.0), (0, 466.7 if h == 400.0 else 866.7)
        chip = [(0, 150000.0), (1, 2033.0), (0, 300466.7)] + chip
        ns = lambda segs: [(lv, d * sr / 1e9) for lv, d in segs]
        e0, l0, n0 = _levels_to_edges(ns(pico))
        e1, l1, n1 = _levels_to_edges(ns(chip))
        path = write_dsl(os.path.join(tmp, "loop.dsl"), sr, [(e0, l0), (e1, l1)], int(max(n0, n1)) + 1000)
        r = judge_capture(path, cfg, quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok, (flip, b["problems"])
        print("  loop_ws2812 (B26) chip %s the Pico: %s, Pico %s chip %s%s"
              % ("==" if ok else "!= (bit %d flipped)" % flip, r["verdict"], b.get("pico_grb"), b.get("chip_grb"),
                 "" if ok else " -- " + b["problems"][0][:60]))


def _selftest_witness():
    """the stored B7b witness (nec_rx run 2, 12-14): 4 whole frames 00 / 45 at the chip's 140.6 us step"""
    cap = os.path.join(CAPTURES, "nec_rx_2026-12-14_hwsb4_run2_witness.dsl")
    r = judge_capture(cap, _cfg("nec_rx"), quiet=True)
    b = r["bursts"][0]
    assert r["verdict"] == "PASS" and b["good"] >= 4 and set(b["decoded"]) == {"00/FF/45/BA"}, b
    print("  B7b witness capture (stored): PASS, %d whole frames %s, leader %s / %s us"
          % (b["good"], b["decoded"][0], b["leader_mark_us"][:1], b["leader_space_us"][:1]))


def _selftest_record(tmp):
    """VERDICT_RULE + history: chip PASS + capture FAIL -> FAIL; re-judged PASS -> PASS; a second
    capture refused without --replace; NO-JUDGE does not vote"""
    cap = write_dsl(os.path.join(tmp, "x.dsl"), 10e6, [([100, 200], 0)], 1000)
    rec = dict(program="x", verdict="PASS", problems=[])
    attach(rec, cap, dict(verdict="FAIL", bursts=[dict(problems=["p"])]))
    assert rec["verdict"] == "FAIL" and rec["chip_verdict"] == "PASS" and rec["capture_verdict"] == "FAIL"
    assert len(rec["history"]) == 1 and rec["history"][0]["verdict"] == "PASS"
    attach(rec, cap, dict(verdict="PASS", bursts=[dict(problems=[])]), note="re-judged")
    assert rec["verdict"] == "PASS" and len(rec["history"]) == 2
    assert rec["history"][1]["capture_section"]["verdict"] == "FAIL" and rec["capture"]["judge"]["files"]
    cap2 = write_dsl(os.path.join(tmp, "y.dsl"), 10e6, [([300], 0)], 1000)
    try:
        attach(rec, cap2, dict(verdict="PASS", bursts=[]))
        raise AssertionError("a second capture was taken without --replace-capture")
    except SystemExit:
        pass
    rec2 = dict(program="x", verdict="FAIL")
    attach(rec2, cap, dict(verdict=NO_JUDGE, bursts=[]))
    assert rec2["verdict"] == "FAIL" and rec2["capture_verdict"] == NO_JUDGE
    rec3 = dict(program="x", verdict="PASS")
    attach(rec3, cap, dict(verdict=NO_JUDGE, bursts=[]))
    assert rec3["verdict"] == "PASS" and "history" not in rec3
    print("  record rule: chip PASS + capture FAIL -> FAIL (history kept), re-judged -> PASS, a 2nd capture "
          "refused, NO-JUDGE does not vote: ok")


def selftest():
    """the stored 10BASE-T capture (12-10), judged identically to eth_capture_judge's record; then
    synthetic captures for every edge judge, the streamed clockout (12 s), the record rule"""
    tmp = tempfile.mkdtemp(prefix="pe_capjudge_st_")
    cwd = os.getcwd()
    try:
        _selftest_clockout(tmp)                       # first: the process peak is the judge's
        cap = os.path.join(ROOT, "fpga", "bench", "switchboard", "captures", "eth1_2026-12-10.dsl")
        old = json.load(open(os.path.join(ROOT, "fpga", "bench", "switchboard", "records",
                                          "eth1_2026-12-10.json"), encoding="utf-8"))
        cfg = json.load(open(os.path.join(PROGS, "10baset", "config.json"), encoding="utf-8"))
        assert sha256(cap) == old["capture_sha256"], "the stored capture is not the record's"
        r = judge_capture(cap, cfg)
        keys = ("t_ms", "cycles", "problems", "frame", "fcs", "nonvacuity", "tp_idl_cycles")
        assert len(r["bursts"]) == len(old["bursts"]), (len(r["bursts"]), len(old["bursts"]))
        for new, b in zip(r["bursts"], old["bursts"]):
            for k in keys:
                assert new[k] == b[k], (k, new[k], b[k])
            assert new["widths_ns_pin1"] == b["td_plus_widths_ns"] or \
                {str(k): v for k, v in new["widths_ns_pin1"].items()} == b["td_plus_widths_ns"], \
                (new["widths_ns_pin1"], b["td_plus_widths_ns"])
        assert r["verdict"] == old["verdict"] == "PASS"
        print("  eth1 re-judged identically (%d bursts, FCS %s, TP_IDL %s): ok"
              % (len(r["bursts"]), r["bursts"][0]["fcs"], r["bursts"][0]["tp_idl_cycles"]))
        os.chdir(os.path.join(ROOT, "test"))
        _selftest_edges(tmp)
        _selftest_loop(tmp)
        _selftest_witness()
        _selftest_record(tmp)
    finally:
        os.chdir(cwd)
        shutil.rmtree(tmp, ignore_errors=True)
    print("CAPTURE-JUDGE selftest: ok")
    return 0


def main():
    if sys.argv[1:2] == ["selftest"]:
        return selftest()
    if sys.argv[1:2] in (["rejudge"], ["rejudge-pitw"]):
        ap = argparse.ArgumentParser(description="re-judge a stored record")
        ap.add_argument("cmd")
        ap.add_argument("record")
        ap.add_argument("--capture")
        ap.add_argument("--probes")
        ap.add_argument("--note")
        ap.add_argument("--old-judge-commit")
        ap.add_argument("--replace-capture", action="store_true")
        ap.add_argument("--uart-err-pct", type=float)
        ap.add_argument("--uart-mode", choices=("ok", "badstop", "break"))
        ap.add_argument("--uart-gap", type=int)
        a = ap.parse_args()
        return cmd_rejudge(a) if a.cmd == "rejudge" else cmd_rejudge_pitw(a)
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("capture")
    ap.add_argument("config")
    ap.add_argument("--probes", help="probe=board pin,... (default: the routed pins in order)")
    ap.add_argument("--record", help="a bench.py run record: the capture's result is added to it")
    ap.add_argument("--data", help="the bytes written (data-slot programs), if no --record")
    ap.add_argument("--uart-err-pct", type=float, help="uartrx / uartrec: the Pico's asked baud error, %%")
    ap.add_argument("--uart-mode", choices=("ok", "badstop", "break"), help="uartrx / uartrec: the Pico's mode")
    ap.add_argument("--uart-gap", type=int, help="uartrx / uartrec: the Pico's gap (default: the program's)")
    ap.add_argument("--replace-capture", action="store_true", help="the record already links another capture")
    ap.add_argument("--note", help="a note for the record's history")
    a = ap.parse_args()
    cfg = json.load(open(a.config, encoding="utf-8"))
    rec = json.load(open(a.record, encoding="utf-8")) if a.record else None
    if rec is not None:
        if not in_repo(a.capture):
            raise SystemExit("the capture %s is outside the repo: copy it first, e.g.\n  Copy-Item \"%s\" "
                             "fpga/bench/switchboard/captures/%s_<date>_<tag>.dsl\nthen judge that copy (the record "
                             "links the repo path)" % (a.capture, a.capture, cfg["program"]))
        if rec.get("data_written"):
            cfg["data_written"] = rec["data_written"]
        cfg["_record"] = rec
    if a.data:
        cfg["data_written"] = a.data
    _uart_args(a, cfg)
    print("capture %s, program %s" % (rel(a.capture), cfg["program"]))
    r = judge_capture(a.capture, cfg, parse_probes(a.probes))
    print(summary(r, cfg["program"]))
    if rec is not None:
        attach(rec, a.capture, r, note=a.note, replace=a.replace_capture)
        write_json(a.record, rec)
        print("  record updated: %s (verdict %s = chip %s + capture %s)"
              % (rel(a.record), rec["verdict"], rec["chip_verdict"], rec["capture_verdict"]))
    return 0 if r["verdict"] in ("PASS", NO_JUDGE) else 1


if __name__ == "__main__":
    sys.exit(main())
