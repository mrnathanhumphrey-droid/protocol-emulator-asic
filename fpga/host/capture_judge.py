"""capture_judge.py -- ONE CAPTURE JUDGE FOR EVERY BENCH PROGRAM (docs/HW_VALIDATION_PLAN.md A4).

A DSLogic capture (DSView's .dsl) of a bench run -> the probes mapped to the program's BOARD pins
-> that program's own judge. Three kinds:
  DUMP JUDGES (SPECS): each burst re-sampled at the chip clock into the switchboard simulation's
      dump layout (one byte per cycle, bit i = board pin i: fpga/sim/tb_bench_core.v's +DUMP) ->
      the judge its switchboard arm runs (fpga/sim/run_bench_core.py), on the routed pins. It
      generalises fpga/host/eth_capture_judge.py and must re-judge the stored eth1 capture
      identically (`selftest`). For short bursts only: a burst costs ~10 bytes a chip cycle.
  EDGE JUDGES (EDGE_SPECS: uartrx, uartrec, (12-25) uartrx230, ps2, spitgt (+ _1m, _m1, (12-23) _m2, _m3: + the MODE, (12-24) _m1_1m), rs485, nec_rx, servo; (12-22) uart_hello,
      dmx + B27's colour set; (12-25) manch10 / manch1, irig): straight from the raw edge times at the analyser's own rate -- no
      re-sampling, so a long window costs nothing.
  AV STEPS (12-22: am01..am10, a2/av-demo's A-minor sequence): the I2S tone STREAMED word by word
      (read_dsl_i2s) and the DMX light, against the step's row of the sequence manifest (judge_av).
  clockout (B16): the .dsl's blocks streamed one at a time, only the clock pin's edges kept
      (bounded: at most CLOCK_EDGE_CAP_X x the edges a 1 kHz clock makes): every whole period's
      statistics, the mean frequency and its ppm against the ANALYSER'S OWN timebase.
  (12-22) spiflash_m3 / w25q_m3 (SPI master MODE 3 on the W25Q128JV): dump judges with the MODE check
      (SCK 1 at every CS fall), the sampling MARGIN and sigrok spi cpol 1 cpha 1; w25q_m3 also a WHOLE
      check (its three phases, one burst each). Their configs carry `capture_required`: the run's
      record is PENDING-CAPTURE until this judge attaches a judged capture (the part reads mode 0 too).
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
  python fpga/host/capture_judge.py take <capture.dsl> <record.json> [<record.json> ...] [--note TEXT] [--dry]
        (12-22) ONE STREAM, MANY RUNS (a filmed take): the stream segmented and each segment matched to
        its record by time (TAKE_METHOD), each judged by its record's program and attached
  python fpga/host/capture_judge.py backfill-bitstream <record.json> ... --bit <file.bit> --expect-sha256 <sha>
        [--log-dir DIR] [--dry]   (12-22) a record's null bitstream_sha256 / _bytes from its own load log
        (backfill_bitstream: every check, the evidence into history)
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
PENDING = "PENDING-CAPTURE"            # bench.PENDING: a capture_required run before its judged capture
NO_JUDGE_NOTE = "no capture judge for program %r: the chip record is the verdict"
VERDICT_RULE = ("verdict = PASS iff chip_verdict == PASS and every judged capture verdict == PASS "
                "(a NO-JUDGE capture does not vote; a capture_required run with no judged capture is "
                "PENDING-CAPTURE) -- fpga/host/capture_judge.py")
#: the files whose code makes a capture verdict (their sha256 goes into every capture section)
JUDGE_FILES = ("fpga/host/capture_judge.py", "fpga/host/part_judges.py", "fpga/sim/bench_progs.py")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for blk in iter(lambda: fh.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def rel(path, root=None):
    """the path relative to `root` (default: this judge's worktree), '/'-separated"""
    try:
        r = os.path.relpath(os.path.abspath(path), root or ROOT)
    except ValueError:
        return os.path.basename(path)
    return os.path.basename(path) if r.startswith("..") else r.replace(os.sep, "/")


def in_repo(path, root=None):
    try:
        return not os.path.relpath(os.path.abspath(path), root or ROOT).startswith("..")
    except ValueError:
        return False


def repo_root(path):
    """(12-22) the git worktree that holds `path` (its nearest ancestor with a .git entry), else ROOT.
    A record of ANOTHER worktree (e.g. a2/av-demo's) links its capture and config relative to ITS
    worktree, judged by this file (its judge identity says which code judged)"""
    d = os.path.dirname(os.path.abspath(path))
    while True:
        if os.path.exists(os.path.join(d, ".git")):
            return d
        nd = os.path.dirname(d)
        if nd == d:
            return ROOT
        d = nd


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
    tt = re.search(r"trigger time = (\d+)", hdr)
    return dict(sr=sr, nblk=int(re.search(r"total blocks = (\d+)", hdr).group(1)),
                nprobe=int(re.search(r"total probes = (\d+)", hdr).group(1)),
                total=int(re.search(r"total samples = (\d+)", hdr).group(1)),
                trigger_ms=int(tt.group(1)) if tt else None)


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


#: (12-22) SPI MASTER MODE 3 (bench_progs.SpiMode3). The W25Q128JV answers in mode 0 AND mode 3, so the
#: chip's record cannot show the mode: these judges are what proves it, and the program's config says
#: so (`capture_required`: the record stays PENDING-CAPTURE until a judged capture is attached).
#:   MODE     SCK = 1 at every CS fall of the burst (CPOL 1), off the dump
#:   DECODE   sigrok `spi` cpol 1 cpha 1 (data on the SCK rise)
#:   MARGIN   every MOSI / MISO change inside a CS frame >= M3_MARGIN_NS from the nearest SCK rise: the
#:            bytes were taken where the data is stable (the sampling point, measured, not assumed)
#: The decode at cpha 0 (on the falls) is RECORDED, not voted: on the wire the part's DO changes
#: tCLQV <= 7 ns after a fall (datasheet 9.6), inside one 10 ns sample, so whether a fall-sampled decode
#: sees the old or the new bit is the analyser's quantum, not the chip's mode.
M3_MARGIN_NS = 100.0
SPIFLASH_M3_MIN_IDS = 3


def _m3_common(dump, tmp, n_min):
    import bench_progs as BP
    S = BP.SpiMode3
    p, det = S.mode_judge(dump, n_min=n_min)
    m, nr = S.data_margin(dump)
    det = dict(det, data_margin_ns=None if m is None else round(m * 1e9 / CHIP_HZ, 1), sck_rises=nr)
    if det["cs_falls"] and (m is None or m * 1e9 / CHIP_HZ < M3_MARGIN_NS):
        p = p + ["MARGIN: a data change %s ns from an SCK rise, want >= %g" % (det["data_margin_ns"], M3_MARGIN_NS)]
    return list(p), det


def j_spiflash_m3(dump, tmp, cfg):
    """(12-22) B1 in MODE 3 (bench_progs.SpiFlashM3): MODE (SCK 1 at every CS fall), MARGIN, and sigrok
    `spi` cpol 1 cpha 1 + `spiflash` (run_spimodes.sigrok_ids(..., 3)): every READ JEDEC ID EF 40 18, at
    least SPIFLASH_M3_MIN_IDS of them. The cpha 0 decode is recorded (ids_cpha0)."""
    import bench_progs as BP
    import run_spimodes as SM
    p, det = _m3_common(dump, tmp, SPIFLASH_M3_MIN_IDS)
    j = remap(dump, os.path.join(tmp, "sfm3.bin"), BP.SpiMode3.RUNNER)
    rc, ids, _l = SM.sigrok_ids(j, 3)
    rc2, ids0, _l2 = SM.sigrok_ids(j, 2)
    if rc != 0:
        p.append("sigrok-cli exited %d" % rc)
    elif len(ids) < SPIFLASH_M3_MIN_IDS:
        p.append("sigrok (cpol 1 cpha 1) decoded %d READ JEDEC ID, want >= %d" % (len(ids), SPIFLASH_M3_MIN_IDS))
    p += ["JEDEC %s != EF 40 18" % " ".join("%02X" % b for b in t) for t in ids if t != (0xEF, 0x40, 0x18)]
    det.update(ids=len(ids), ids_cpha0=[" ".join("%02X" % b for b in t) for t in ids0[:4]] if rc2 == 0 else None)
    return p, det


def j_w25q_m3(dump, tmp, cfg):
    """(12-22) B1b in MODE 3 (bench_progs.W25QDataM3): ONE PHASE A BURST (the host's waits split them).
    MODE + MARGIN; sigrok `spi` cpol 1 cpha 1 -> W25QDataM3.wire_judge: the burst is exactly one whole
    phase (every frame's MOSI the program's), status not BUSY, SFDP 53 46 44 50, the read == the run's
    data. A burst with no CS fall (a pad's edge between phases) is recorded, not judged: the
    whole-capture check (w_w25q_m3) counts the phases."""
    import bench_progs as BP
    W = BP.W25QDataM3
    data = cfg.get("data_written")
    if data is None:
        return ["no data_written (from the run's record or --data): the read-back cannot be judged"], {}
    data = list(bytes.fromhex(data) if isinstance(data, str) else bytes(data))
    p, det = _m3_common(dump, tmp, 1)
    if det["cs_falls"] == 0:
        det["stray"] = "no CS fall in this burst: not a phase (w_w25q_m3 counts the phases)"
        return [], det
    j = remap(dump, os.path.join(tmp, "w25qm3.bin"), BP.SpiMode3.RUNNER)
    rc, mosi, miso = BP.SpiMode3.frames(j, 1)
    wp, got = W.wire_judge(mosi, miso, data)
    p += (["sigrok-cli exited %d" % rc] if rc else []) + wp
    if len(got) != 1:
        p.append("the burst holds phases %s, want exactly one" % got)
    else:
        n = len(W.PHASES[got[0]][0])
        if det["cs_falls"] != n:
            p.append("%d CS falls in the %s burst, want %d" % (det["cs_falls"], got[0], n))
    _rc0, mo0, mi0 = BP.SpiMode3.frames(j, 0)
    wp0, got0 = W.wire_judge(mo0, mi0, data)
    det.update(phase=got[0] if len(got) == 1 else None,
               mosi=[" ".join("%02X" % b for b in f) for f in mosi], miso=[" ".join("%02X" % b for b in f) for f in miso],
               cpha0_wire=("passes too" if (not wp0 and got0 == got) else "fails: %s" % (wp0[:1] or got0)))
    return p, det


def w_w25q_m3(out, cfg):
    """THE WHOLE CAPTURE of a w25q_m3 run: its three phases, one burst each, in the program's order, and
    all 8 CS falls (every one at SCK 1: the bursts' MODE) -- a capture that missed a phase cannot pass"""
    import bench_progs as BP
    want = list(BP.W25QDataM3.PHASES)
    ph = [b.get("phase") for b in out if not b.get("stray")]
    n = sum(b.get("cs_falls") or 0 for b in out)
    nw = sum(len(v[0]) for v in BP.W25QDataM3.PHASES.values())
    p = []
    if ph != want:
        p.append("the capture's phase bursts %s, want %s (arm DSView before the run; the whole run is ~1.2 s)"
                 % (ph, want))
    if n != nw:
        p.append("%d CS falls in the capture, want %d" % (n, nw))
    return p, dict(phases=ph, cs_falls=n)


#: (12-22) program -> a check over ALL the bursts' results (a run whose evidence spans bursts)
WHOLE = {"w25q_m3": w_w25q_m3}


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
    "spiflash_m3": (1e-3, 120, 120, j_spiflash_m3),   # (12-22) SPI mode 3: MODE + MARGIN + cpol 1 cpha 1
    "w25q_m3": (1e-3, 120, 120, j_w25q_m3),           # one phase a burst; WHOLE: the three, in order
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
#: (12-25) a program's nominal baud when it is not UART_BAUD (the run record's --peer baud= overrides it)
UART_PROG_BAUD = {"uartrx230": 230400}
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
            # (12-22) INTEGER keys: a float key makes numpy cast the whole int64 array per call (a 2 M
            # edge capture went quadratic); F >= t_ok == F >= ceil(t_ok), e > x == e > floor(x)
            i = int(np.searchsorted(F, int(np.ceil(t_ok)), side="left"))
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
        k1 = int(np.searchsorted(e, int(np.floor(f + 9.75 * T)), side="right"))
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
    """HW-15 (B9 uartrx / B9b uartrec / (12-25) B9c uartrx230): THE LINE the chip receives (J11 B20, the Pico's
    uart_sender.py), decoded off the wire. Judged: the bit time against the ASKED baud (the program's nominal --
    115200, uartrx230 230400: UART_PROG_BAUD, or the record's --peer baud= -- x (1 + --uart-err-pct / 100))
    within UART_RATE_TOL; every edge on its bit grid; the idle after each frame >= the program's GAP_BITS
    (uartrx 20, uartrec 30, uartrx230 50: the chip's PC link needs it); no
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
    need = int(u.get("gap") or {"uartrx": BP.UartRx.GAP_BITS, "uartrec": BP.UartRec.GAP_BITS,
                                "uartrx230": BP.UartRx230.GAP_BITS}[prog])
    nominal = float(u.get("baud") or UART_PROG_BAUD.get(prog, UART_BAUD))
    pin = _pin(cfg, 3, ("IN",))
    if pin not in ed:
        return ["the UART line (board pin %s) has no probe in the map" % pin], {}
    e, l0 = ed[pin]
    baud = nominal * (1 + err / 100.0)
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
    det = dict(asked=dict(err_pct=err, baud=round(baud, 1), mode=mode, gap_bits=need, nominal=nominal),
               frames=len(fr), breaks=len(brk), glitches=len(dec["glitches"]), dropped_first=lead_cut)
    if dec["T_fit"]:
        got = sr / dec["T_fit"]
        det.update(baud_measured=round(got, 1), **{"vs_%d_pct" % nominal: round((got / nominal - 1) * 100, 3)},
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
    the master changes MOSI at the rise and both sides sample at the FALL) or (12-24) SpiTargetM1_1M (both:
    mode 1 at 1 MHz, MISO only). The limit is the class's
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
    # (12-22) THE RULE IS "READY up before the first CS fall": only READY's edges BEFORE that fall decide.
    # Edges after the last frame (a run's release: 10-190 ns pulses on 12-21's captures, 2 ms after the
    # sixth frame) are counted, not judged -- they had defeated the already-high case below
    if frames:
        late = inb(er)[inb(er) > frames[-1][1]]
        if len(late):
            det["ready_edges_after_last_frame"] = int(len(late))
        rr_pre = rr[rr < frames[0][0]]
        fall_pre = inb(er[dr == 0])
        fall_pre = fall_pre[fall_pre < frames[0][0]]
    # no READY edge before the first CS fall and high there == high since the capture opened (MISO moving
    # at the capture's first samples had defeated the old "first edge of the burst" test)
    if frames and not len(rr_pre) and not len(fall_pre) and int(level(er, lr, frames[0][0] - 1)) == 1:
        det["ready"] = "already high when the capture opened (its rise not captured)"
    elif not len(rr) or (frames and (not len(rr_pre) or int(level(er, lr, frames[0][0] - 1)) != 1)):
        p.append("READY did not rise before the first CS fall")
    elif frames:
        det["ready_to_first_cs_us"] = round((frames[0][0] - rr_pre[-1]) / sr * 1e6, 2)
    rec = cfg.get("_record") or {}
    if mosi_cap and rec.get("pc_bytes") is not None and rec.get("pc_bytes") != "":
        det["chip_mosi_equal_wire"] = bytes.fromhex(rec["pc_bytes"]) == bytes(mosi)   # information
    if mode in (2, 3):
        # (12-23) SpiTargetM2 / M3: THE MODE OFF THE PINS (bench_progs.spitgt_mode_judge, the switchboard arm's
        # judge too): SCK = CPOL 1 at every CS fall, every data change >= 1/4 period from the sample edges
        def _win(k):
            e, l0 = ed[pins[k]]
            sel = (e >= a0) & (e <= b0)
            return e[sel].tolist(), int(level(e, l0, np.array([a0 - 1]))[0]) if a0 > 0 else int(l0)
        mp, md = BP.spitgt_mode_judge(S, {k: _win(k) for k in ("SCK", "MOSI", "CS", "MISO")}, 1.0 / sr)
        det["spi_mode"] = md
        p += mp
    return p, det


#: (12-23) B3b ON THE BENCH (bench_progs.B3bBench): the chip-cycle limits off the wire. UART frame starts on
#: the 10-bit grid within the plain UART-tx lane's response bound (UartHello.RR, 14 cycles); the SPI
#: master's SCLK high / low within its d (30 cycles = 500 ns) +- B3B_MASTER_JIT: the simulation's own range
#: under the five lanes' contention (12-23, run_bench_core --arm b3b: 28..32 cycles); the target's MISO change
#: after the SCK fall that caused it: RECORDED (the contention's headline), judged only against half a
#: period (it must be stable at the next rise)
B3B_UART_RR, B3B_MASTER_D, B3B_MASTER_JIT = 14, 30, 2
B3B_MIN_UART_TX = 40


# ------------------------------------------------------------------ (12-25) B31 SWD / B32 JTAG, decoded off the pins
#: the program's clocks (bench_progs.SwdDpidr.swclk / JtagIdcode.tck at 60 MHz): SWCLK's MEDIAN period 1.55 us (124 of
#: a loop's 188 clocks are plain ones, 2D + W), TCK's 1.0 us (2D inside every self-clocked word). A capture whose
#: median period is outside TAP_PERIOD_BAND x that is not the program's clock (another image, a wrong rate): red.
#: The median, not the minimum: a word boundary may be shorter, and is not what the check is about. The band
#: leaves a 10 MHz capture's +-100 ns quantum inside.
SWD_PERIOD_NS, JTAG_PERIOD_NS, TAP_PERIOD_BAND = 1550.0, 1000.0, (0.8, 1.25)
SWD_E79E = [(0xE79E >> i) & 1 for i in range(16)]       # the JTAG-to-SWD sequence, LSB first
SWD_REQ_A5 = [(0xA5 >> i) & 1 for i in range(8)]        # start 1, DP, read, A[2:3] 00, parity 1, stop 0, park 1
SWD_LR_ONES = 50                                        # ADIv5 line reset: >= 50 cycles of SWDIO high


def _tap_flags(cfg):
    """the run's fault flags: the config's own, else the record's (bench.py run --fault: rec fault_flags)"""
    f = dict(cfg)
    f.update((cfg.get("_record") or {}).get("fault_flags") or {})
    return f


def _clock_stats(sr, rises, falls):
    """(median period, min period, min high, min low) in ns over a burst's clock edges (None where there is none)"""
    per = np.diff(rises) if len(rises) > 1 else np.zeros(0, np.int64)
    j = np.searchsorted(falls, rises, side="right")
    hi = falls[j[j < len(falls)]] - rises[j < len(falls)]
    j = np.searchsorted(rises, falls, side="right")
    lo = rises[j[j < len(rises)]] - falls[j < len(rises)]
    ns = lambda a: None if len(a) == 0 else round(float(a.min()) / sr * 1e9, 1)
    med = None if len(per) == 0 else round(float(np.median(per)) / sr * 1e9, 1)
    return med, ns(per), ns(hi), ns(lo)


def _clock_problem(name, med, nominal):
    lo, hi = TAP_PERIOD_BAND
    if med is None or not lo * nominal <= med <= hi * nominal:
        return ["%s's median period %s ns, want the program's %g ns (%g-%g x)" % (name, med, nominal, lo, hi)]
    return []


def j_swd(sr, ed, a0, b0, n, cfg):
    """(12-25) B31 SWD (bench_progs.SwdDpidr; the Pico's swd_target.py), ONE burst = the run. ed keyed by BOARD
    pin (SWCLK = the table's PP chip pin 9, SWDIO = its OD chip pin 2: AB22 / AB21). SWDIO is read at every SWCLK
    FALL: the host (the chip) changes it D after a fall, the target AT a rise, so a fall sees each host bit of the
    cycle before and each target bit the chip samples in that cycle (the chip samples D after the fall) -- one
    stream s, no edge near a sample. In s: a LINE RESET = >= 50 ones; the JTAG-TO-SWD sequence = E79Eh's 16 bits
    right after one; a READ = after a line reset, >= 1 idle 0, the request A5h's 8 bits at s[q..q+7], and the
    chip's 40 samples s[q+7 .. q+46] (trn = the park slot, ACK, 32 data, parity, 3 released). Judged:
      SWITCH  a JTAG-to-SWD sequence before the first read
      READS   the 40-sample reads through part_judges.swd_dpidr -- THE PC SIDE'S RULE on the wire's view (trn 1,
              ACK OK, DPIDR, parity, released; the run's --fault flags as there), cfg swd_reads (8) of them
      CLOCK   SWCLK's median period within TAP_PERIOD_BAND x 1.55 us (recorded: median / min period, min high / low)"""
    import part_judges as PJ
    pins = dict(SWCLK=_pin(cfg, 9, ("PP",)), SWDIO=_pin(cfg, 2, ("OD",)))
    miss = _need(ed, pins)
    if miss:
        return miss, {}
    inb = lambda x: x[(x >= a0) & (x <= b0)]
    ec, lc = ed[pins["SWCLK"]]
    dc = _dirs(ec, lc)
    rises, falls = inb(ec[dc == 1]), inb(ec[dc == 0])
    s = [int(x) for x in level(*ed[pins["SWDIO"]], falls)]
    lr, k = [], 0                                       # lr: the index of the first 0 after each line reset
    while k < len(s):
        if s[k]:
            j = k
            while j < len(s) and s[j]:
                j += 1
            if j - k >= SWD_LR_ONES:
                lr.append(j)
            k = j
        else:
            k += 1
    switches = [j for j in lr if s[j:j + 16] == SWD_E79E]
    reads, at = [], []
    for j in lr:
        q = j
        while q < len(s) and s[q] == 0:
            q += 1
        if q > j and s[q:q + 8] == SWD_REQ_A5 and q + 47 <= len(s):
            reads.append(s[q + 7:q + 47])
            at.append(q)
    f = _tap_flags(cfg)
    bits = sum(reads, [])
    pc = bytes(sum(bits[i + b] << b for b in range(8)) for i in range(0, len(bits), 8))
    p, pdet = PJ.swd_dpidr(pc, f)
    if not switches:
        p.append("no JTAG-to-SWD sequence (E79Eh after a line reset) on the wire")
    elif at and switches[0] > at[0]:
        p.append("the first read (fall %d) comes before the first JTAG-to-SWD sequence (fall %d)" % (at[0], switches[0]))
    med, per, hi, lo = _clock_stats(sr, rises, falls)
    p += _clock_problem("SWCLK", med, SWD_PERIOD_NS)
    det = dict(swclk_falls=len(falls), line_resets=len(lr), switches=len(switches), reads=len(reads),
               swclk_median_period_ns=med, swclk_min_period_ns=per, swclk_min_high_ns=hi, swclk_min_low_ns=lo,
               part=pdet)
    return p, det


#: the IEEE 1149.1 TAP controller: state -> (next on TMS 0, next on TMS 1)
TAP_NEXT = {"TLR": ("RTI", "TLR"), "RTI": ("RTI", "SDR"), "SDR": ("CDR", "SIR"), "CDR": ("SHDR", "E1DR"),
            "SHDR": ("SHDR", "E1DR"), "E1DR": ("PDR", "UDR"), "PDR": ("PDR", "E2DR"), "E2DR": ("SHDR", "UDR"),
            "UDR": ("RTI", "SDR"), "SIR": ("CIR", "TLR"), "CIR": ("SHIR", "E1IR"), "SHIR": ("SHIR", "E1IR"),
            "E1IR": ("PIR", "UIR"), "PIR": ("PIR", "E2IR"), "E2IR": ("SHIR", "UIR"), "UIR": ("RTI", "SDR")}


def j_jtag(sr, ed, a0, b0, n, cfg):
    """(12-25) B32 JTAG (bench_progs.JtagIdcode; the Pico's jtag_tap.py), ONE burst = the run. ed keyed by BOARD pin
    (TCK / TMS / TDI = the table's PP chip pins 9 / 10 / 11, TDO = its IN chip pin 0). TMS, TDI and TDO are read at
    every TCK RISE (TMS / TDI change with TCK low, TDO at the fall: each steady half a period at the rise) and the
    16-state controller walked from the first 5 TMS ones (Test-Logic-Reset from any state). A DR SCAN = the TDO
    bits of every rise IN Shift-DR from Capture-DR to Update-DR (Pause / Exit2 continue it). Judged:
      SCANS   cfg jtag_reads (8) DR scans, each 32 bits == JTAG_IDCODE (the run's --fault flags: BYPASS's
              FFFFFFFE / the wrong IDCODE, part_judges.jtag_idcode's values), no IR scan (Capture-IR) at all, and
              every scan after a Test-Logic-Reset (the IDCODE instruction selected)
      CLOCK   IN THE RUN: from the first rise of the first Test-Logic-Reset walk to the last wanted scan's Update-DR
              (12-26: after its last scan the chip lets go of TCK, and the capture's tail held ~33,000 noise edges on
              it). TCK's median period within TAP_PERIOD_BAND x 1.0 us, and its MIN period not under the band (an
              extra edge inside the run is RED). Recorded: median / min period, min high / low, the edges after"""
    import part_judges as PJ
    pins = dict(TCK=_pin(cfg, 9, ("PP",)), TMS=_pin(cfg, 10, ("PP",)), TDI=_pin(cfg, 11, ("PP",)),
                TDO=_pin(cfg, 0, ("IN",)))
    miss = _need(ed, pins)
    if miss:
        return miss, {}
    inb = lambda x: x[(x >= a0) & (x <= b0)]
    ek, lk = ed[pins["TCK"]]
    dk = _dirs(ek, lk)
    rises, falls = inb(ek[dk == 1]), inb(ek[dk == 0])
    tms = [int(x) for x in level(*ed[pins["TMS"]], rises)]
    tdo = [int(x) for x in level(*ed[pins["TDO"]], rises)]
    f = _tap_flags(cfg)
    want = (PJ.JTAG_BYPASS_READ if f.get("jtag_bypass") else PJ.JTAG_WRONG_IDCODE if f.get("jtag_wrongid")
            else PJ.JTAG_IDCODE)
    nwant = int(f.get("jtag_reads", PJ.JTAG_READS))
    st, ones, scans, cur, ircap, resets, after_reset = None, 0, [], None, 0, 0, False
    i0, i1 = 0, len(rises) - 1                        # the run's first / last rise (no nwant scans: the whole burst)
    for i, (t, d) in enumerate(zip(tms, tdo)):
        if st is None:
            ones = ones + 1 if t else 0
            if ones >= 5:
                st, resets, after_reset, i0 = "TLR", resets + 1, True, i - 4
            continue
        if st == "SHDR":
            cur.append(d)
        nst = TAP_NEXT[st][t]
        if st == "CDR":
            cur = []
        if st == "CIR":
            ircap += 1
            after_reset = False                       # an IR scan: the instruction is no longer IDCODE's
        if nst == "UDR" and cur is not None:
            scans.append((cur, after_reset))
            cur = None
            if len(scans) == nwant:
                i1 = i
        if nst == "TLR" and st != "TLR":
            resets, after_reset = resets + 1, True
        st = nst
    p = []
    if len(scans) != nwant:
        p.append("%d DR scans on the wire, want %d" % (len(scans), nwant))
    vals = []
    for k, (b, ok) in enumerate(scans):
        v = sum(x << i for i, x in enumerate(b))
        vals.append("%d:%08X" % (len(b), v))
        if len(b) != 32 or v != want:
            p.append("scan %d: %d bits 0x%08X, want 32 bits 0x%08X" % (k, len(b), v, want))
        if not ok:
            p.append("scan %d: not after a Test-Logic-Reset (an IR scan came between)" % k)
    if ircap:
        p.append("%d IR scan(s) (Capture-IR) on the wire, want none (the program never scans IR)" % ircap)
    rr = rises[i0:i1 + 1]
    ff = falls[(falls >= rr[0]) & (falls <= rr[-1])] if len(rr) else falls[:0]
    med, per, hi, lo = _clock_stats(sr, rr, ff)
    p += _clock_problem("TCK", med, JTAG_PERIOD_NS)
    if per is not None and per < TAP_PERIOD_BAND[0] * JTAG_PERIOD_NS:
        p.append("TCK's min period in the run %s ns, want >= %g ns (an extra clock edge)"
                 % (per, TAP_PERIOD_BAND[0] * JTAG_PERIOD_NS))
    return p, dict(tck_rises=len(rises), resets=resets, ir_scans=ircap, dr_scans=len(scans), scans=vals[:nwant + 2],
                   want="0x%08X" % want, tck_median_period_ns=med, tck_min_period_ns=per, tck_min_high_ns=hi,
                   tck_min_low_ns=lo, tck_run_rises=len(rr), tck_rises_after_run=len(rises) - 1 - i1)


def j_b3b(sr, ed, a0, b0, n, cfg):
    """(12-23) B3b (bench_progs.B3bBench), ONE burst = the run. ed keyed by BOARD pin (the capture's probes
    through PROBE_MAPS["b3b"], or the switchboard simulation's dump, CHIP_HZ samples a second):
      TARGET   (lane 0) N CS frames, 16 SCK rises each, MISO at the rises == A0+k, 50+k; PICO_SPI_SCK at
               1 MHz (as j_spitgt); no SCK edge while CS is high; edge->MISO (each MISO change after the
               SCK fall before it): recorded, and < half the SCK period
      MASTER   (lane 1) every CS-low frame holds 24 SCLK rises (2 bytes out, 1 in), SCLK high / low >= d - B3B_MASTER_JIT;
               no SCLK edge while CS is high; the frame period recorded (min / max: the contention)
      UART TX  (lane 3) 8N1 at 521 cycles a bit: every stop bit 1, the bytes == B3bBench.MESSAGE cyclically
               from its first byte (or its second: a capture opened late), >= B3B_MIN_UART_TX frames, consecutive starts 10 bits apart within B3B_UART_RR cycles;
               (12-24) the RUN'S RELEASE (the pads OFF at the mark + ST_SETTLE, the pull-down takes the line low) ends
               the judged frames: a frame whose stop sample is after it is "cut by the run's end" (cut_by_run_end)
      UART RX  (lane 4's line: the Pico's frames) the bytes == B3bBench.uart_rx_bytes() from the first,
               U_N of them, every stop bit 1 (what the PC's bytes are judged against)"""
    import bench_progs as BP
    B = BP.B3bBench
    bp = B.BOARD
    miss = [k for k, b in bp.items() if b not in ed]
    if miss:
        return ["%s (board pin %d) has no probe in the map" % (k, bp[k]) for k in miss], {}
    cyc = sr / CHIP_HZ
    inb = lambda x: x[(x >= a0) & (x <= b0)]
    p, det = [], {}

    def edges(b):
        e, l0 = ed[b]
        d = _dirs(e, l0)
        return inb(e[d == 1]), inb(e[d == 0])

    def frames_of(b):
        r, f = edges(b)
        out = []
        for x in f:
            k = int(np.searchsorted(r, x, side="right"))
            out.append((int(x), int(r[k]) if k < len(r) else int(b0) + 1))
        return out
    # ---- lane 0, the target
    fr = frames_of(bp["CS"])
    sr_, sf_ = edges(bp["SCK"])
    em, lm = ed[bp["MISO"]]
    miso, nb, e2m = [], [], []
    for f, r in fr:
        R = sr_[(sr_ > f) & (sr_ < r)]
        nb.append(len(R))
        bits = level(em, lm, R)
        miso += [int(sum(int(x) << (7 - j) for j, x in enumerate(bits[8 * i:8 * i + 8]))) for i in range(len(bits) // 8)]
        mc = inb(em)[(inb(em) > f) & (inb(em) < r)]
        Fl = sf_[(sf_ > f) & (sf_ < r)]
        for c in mc:
            j = int(np.searchsorted(Fl, c, side="right")) - 1
            if j >= 0:
                e2m.append(int(c - Fl[j]))
    per = np.concatenate([np.diff(sr_[(sr_ > f) & (sr_ < r)]) for f, r in fr]) if fr else np.zeros(0)
    t_ext = sr / B.SCK_HZ
    det["target"] = dict(frames=len(fr), bits=sorted(set(nb)), miso=" ".join("%02X" % x for x in miso),
                         edge_to_miso_max_ns=_ns(max(e2m), sr) if e2m else None,
                         edge_to_miso_max_cycles=round(max(e2m) / cyc, 1) if e2m else None,
                         sck_period_min_ns=_ns(per.min(), sr) if len(per) else None)
    if len(fr) != B.N:
        p.append("TARGET: %d CS frames, want %d" % (len(fr), B.N))
    if any(x != 16 for x in nb):
        p.append("TARGET: SCK rises per frame %s, want 16" % nb)
    if miso != B.miso():
        p.append("TARGET: MISO %s, want the feed's %s" % (det["target"]["miso"], " ".join("%02X" % x for x in B.miso())))
    if len(per) and per.min() < t_ext - 1:
        p.append("TARGET: SCK faster than %d Hz: a rise pair %s ns apart" % (B.SCK_HZ, _ns(per.min(), sr)))
    if e2m and max(e2m) >= t_ext / 2:
        p.append("TARGET: MISO changed %s ns after an SCK fall: not stable at the next rise" % _ns(max(e2m), sr))
    allsck = np.concatenate([sr_, sf_])
    inside = np.zeros(len(allsck), bool)
    for f, r in fr:
        inside |= (allsck > f) & (allsck < r)
    if (~inside).sum():
        p.append("TARGET: %d SCK edge(s) while CS is high" % int((~inside).sum()))
    # ---- lane 1, the master (CS + SCLK)
    mf = frames_of(bp["MCS"])
    mr, mfl = edges(bp["MSCLK"])
    nrise = [int(((mr > f) & (mr < r)).sum()) for f, r in mf]
    whole = [(f, r) for (f, r), k in zip(mf, nrise) if r <= b0]
    j = np.searchsorted(mfl, mr, side="right")
    hi = mfl[j[j < len(mfl)]] - mr[j < len(mfl)]
    j = np.searchsorted(mr, mfl, side="right")
    lo = mr[j[j < len(mr)]] - mfl[j < len(mr)]
    fper = np.diff([f for f, _r in mf])
    det["master"] = dict(frames=len(mf), rises_per_frame=sorted(set(nrise)),
                         sclk_high_min_ns=_ns(hi.min(), sr) if len(hi) else None, sclk_low_min_ns=_ns(lo.min(), sr) if len(lo) else None,
                         frame_period_min_us=round(float(fper.min()) / sr * 1e6, 3) if len(fper) else None,
                         frame_period_max_us=round(float(fper.max()) / sr * 1e6, 3) if len(fper) else None)
    if len(mf) < 10:
        p.append("MASTER: %d CS frames" % len(mf))
    bad = [k for (f, r), k in zip(mf, nrise) if r <= b0 and k != 24]
    if bad:
        p.append("MASTER: SCLK rises per frame %s, want 24" % sorted(set(bad)))
    dmin = (B3B_MASTER_D - B3B_MASTER_JIT) * cyc - 1
    if (len(hi) and hi.min() < dmin) or (len(lo) and lo.min() < dmin):
        p.append("MASTER: SCLK high %s / low %s ns, want >= %s (d %d - %d)" % (det["master"]["sclk_high_min_ns"],
                 det["master"]["sclk_low_min_ns"], _ns((B3B_MASTER_D - B3B_MASTER_JIT) * cyc, sr), B3B_MASTER_D,
                 B3B_MASTER_JIT))
    alls = np.concatenate([mr, mfl])
    ins = np.zeros(len(alls), bool)
    for f, r in mf:
        ins |= (alls > f) & (alls < r)
    # the SCLK before the first CS fall: lane 1's first frame starts at the release (CS already low)
    first = mf[0][0] if mf else b0
    stray = int(((~ins) & (alls > first)).sum())
    if stray:
        p.append("MASTER: %d SCLK edge(s) while CS is high" % stray)
    # ---- lane 3, UART tx; lane 4's line
    T = B.U_T * cyc
    for name, b, want, kind in (("UART TX", bp["UTX"], None, "tx"), ("UART RX", bp["URX"], B.uart_rx_bytes(), "rx")):
        e, l0 = ed[b]
        u = uart_frames(e, l0, a0, b0, T, n)
        cut = None
        if kind == "tx":
            # (12-24, Nathan) THE RUN'S RELEASE, as dmx_frames: the glue turns the pads OFF at the mark + ST_SETTLE
            # (pe_bench_core), and the pull-down takes the chip's tx line low mid-frame. The window's last edge a
            # fall with no rise after it by b0 is that release (or the last fall before it, the line already
            # low): only frames whose stop sample lands before it are judged; the frame it interrupts is "cut by
            # the run's end", not a stop error
            ee = np.asarray(e, np.int64)
            i0, i1 = int(np.searchsorted(ee, a0, side="left")), int(np.searchsorted(ee, b0, side="right"))
            if i1 > i0 and ((l0 + i1) & 1) == 0 and (i1 >= len(ee) or ee[i1] > b0):
                rel = int(ee[i1 - 1])
                cf = [fr for fr in u["frames"] if fr[0] + 9.5 * T >= rel]
                u = dict(u, frames=[fr for fr in u["frames"] if fr[0] + 9.5 * T < rel])
                cut = dict(release_us=round((rel - a0) / sr * 1e6, 2), frames=len(cf),
                           at_bits=[round((rel - fr[0]) / T, 2) for fr in cf])
        got = [x for _s, x, _st in u["frames"]]
        stops = sum(1 for _s, _x, st in u["frames"] if not st)
        starts = [s0 for s0, _x, _st in u["frames"]]
        dv = [abs((y - x) - 10 * T) for x, y in zip(starts, starts[1:]) if (y - x) < 10.5 * T]
        dd = dict(frames=len(got), stop_errors=stops, text=bytes(got[:48]).decode("ascii", "replace"),
                  T_fit_cycles=round(u["T_fit"] / cyc, 2) if u["T_fit"] else None,
                  start_dev_max_cycles=round(max(dv) / cyc, 1) if dv else None)
        if cut is not None:
            dd["cut_by_run_end"] = cut          # information: the frame(s) the release interrupted, not judged
        if stops:
            p.append("%s: %d frame(s) with a stop bit 0" % (name, stops))
        if kind == "tx":
            M = B.MESSAGE
            off = next((o for o in (0, 1) if got == [M[(i + o) % len(M)] for i in range(len(got))]), None)
            dd["first_index"] = off
            if off is None:
                p.append("UART TX: the bytes %r are not the message from its first byte" % bytes(got[:16]))
            if len(got) < B3B_MIN_UART_TX:
                p.append("UART TX: %d frames, want >= %d" % (len(got), B3B_MIN_UART_TX))
            if dv and max(dv) > B3B_UART_RR * cyc + 1:
                p.append("UART TX: a frame start %s cycles off the 10-bit grid > %d" % (dd["start_dev_max_cycles"], B3B_UART_RR))
        else:
            if got != want:
                p.append("UART RX line: %d frames %r, want the Pico's %d" % (len(got), bytes(got[:8]), len(want)))
        det[kind] = dd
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


def j_manch(sr, ed, a0, b0, n, cfg):
    """(12-25) MANCHESTER TX, IEEE 802.3 (bench_progs.Manch10 / Manch1, the class by the config's program):
    A (chip pin 9) and B (chip pin 10) off the raw edges -- bench_progs.Manch10.decode_edges: A's intervals
    classed against the nominal half-bit (h cycles, +- h/4 + 1 sample), every whole frame == D5 DE AD BE
    (from the SFD), B the complement of A in every frame interval with its edges within h/4 + 1 sample,
    the half-bit within 5 %, the frames periodic, >= 2 good frames. A frame cut by the capture's opening
    or end is not judged (counted: cut_head / cut_tail). run_bench_core's manch arms run it on the sim dump."""
    import bench_progs as BP
    M = BP.PROGRAMS.get(cfg.get("program"), BP.Manch10)
    pa, pb = _pin(cfg, 9, ("PP",)), _pin(cfg, 10, ("PP",))
    miss = [x for x, pn in (("A", pa), ("B", pb)) if pn not in ed]
    if miss:
        return ["Manchester %s (board pins %s / %s) not in the probe map" % ("/".join(miss), pa, pb)], {}
    (ea, la), (eb, lb) = ed[pa], ed[pb]
    p, det = M.decode_edges(ea, la, eb, lb, a0, b0, n, sr, CHIP_HZ)
    det["quantum_ns"] = _ns(1, sr)
    return p, det


def j_irig(sr, ed, a0, b0, n, cfg):
    """(12-25) IRIG-B (B00x) + 1PPS LOCKED TO THE PICO'S PPS (bench_progs.IrigB, the class by the config's
    program): the reference (chip pin 3, IN), IRIG-B (9), 1PPS (10) and the unit marker (8, optional) off the
    raw edges -- bench_progs.IrigB.decode_edges: the lock latency (the reference's rise -> the first IRIG
    rise, <= LAT_MAX + 2 cycles + 1 sample), every IRIG pulse 2 / 5 / 8 units within 1 sample + 2 cycles +
    the board clock's ppm (model/clock.SOURCE_PPM), the bit period 10 units, the SECONDS frames decoded ==
    day 340 12:34:56, :57, :58 year 26 + SBS, SECONDS 1PPS pulses 100 units high 1,000 apart, each D_FIRST
    (20) cycles after its frame's Pr rise; information: the Pico's period and the chip's 1PPS against it
    (ppm). run_bench_core's irig arms run it on the sim dump."""
    import bench_progs as BP
    import clock
    C = BP.PROGRAMS.get(cfg.get("program"), BP.IrigB)
    pins = dict(ref=_pin(cfg, C.REF, ("IN",)), irig=_pin(cfg, C.IRIG, ("PP",)), pps=_pin(cfg, C.PPS, ("PP",)),
                mark=_pin(cfg, C.MARK, ("PP",)))
    miss = [k for k in ("ref", "irig", "pps") if pins[k] not in ed]
    if miss:
        return ["IRIG-B lines %s (board pins %s) not in the probe map" % (miss, [pins[k] for k in miss])], {}
    p, det = C.decode_edges(ed[pins["ref"]], ed[pins["irig"]], ed[pins["pps"]],
                            ed.get(pins["mark"]) if pins["mark"] is not None else None, a0, b0, n, sr, CHIP_HZ,
                            clock.SOURCE_PPM["fpga"])
    return p, det


# ------------------------------------------------------------------ (12-22) the video programs
# uart_hello, dmx / dmx_<colour> (B27's colour set) and the A-minor AV steps (am01..am10, a2/av-demo):
# each judged off the wire against the program's OWN design (bench_progs' class, or for the AV steps
# the sequence manifest beside their configs -- see judge_av)

def j_uart_hello(sr, ed, a0, b0, n, cfg):
    """(12-22) THE VIDEO'S UART HELLO (bench_progs.UartHello): the lane's TX (chip pin 8 -> J11 A20)
    decoded off the wire at the chip's bit time T = 521 cycles (60 MHz / 521 = 115,163 baud):
    every frame's stop bit 1 (framing errors 0); the text == UartHello.MESSAGE repeated (every whole
    line exact); frames back to back on the 10-bit grid within the lane's certified Rr (14 cycles)
    + the analyser's quantum; the measured bit time within UART_RATE_TOL of 521 cycles; no glitch;
    >= 2 whole messages. THE CAPTURE'S OPENING: a capture opened mid-stream (its first edge within
    one frame of sample 0) may start on a data bit's fall -- 8N1 back to back re-frames itself
    within a few frames: every frame up to the first message boundary after the last framing error
    in the first two messages is DROPPED, counted (dropped_lead_frames), never judged. A run whose
    start is in the capture must open on the message's first byte (silicon fix #8: no leading 00)."""
    import bench_progs as BP
    U = BP.UartHello
    pin = _pin(cfg, U.PIN, ("PP",))
    if pin not in ed:
        return ["the UART TX (board pin %s) has no probe in the map" % pin], {}
    e, l0 = ed[pin]
    Tc = 521                                         # UartHello.T(): uart_tx.T_NOMINAL (asserted == 521)
    T = Tc * sr / CHIP_HZ
    dec = uart_frames(e, l0, a0, b0, T, n)
    fr = dec["frames"]
    M = U.MESSAGE
    p = []
    opened_mid = a0 < 11 * T
    drop = 0
    if opened_mid and fr:
        bad = [i for i, (_f, _d, s) in enumerate(fr[:2 * len(M)]) if not s]
        k = (bad[-1] + 1) if bad else 0
        got = bytes(d for _f, d, _s in fr)
        # the first message boundary at or after k: the byte after a LF that is followed by M's head
        j = got.find(b"\n" + M[:8], max(0, k - 1))
        drop = (j + 1) if j >= 0 else len(fr)
        fr = fr[drop:]
    got = bytes(d for _f, d, _s in fr)
    ferr = [i for i, (_f, _d, s) in enumerate(fr) if not s]
    det = dict(bytes=len(got), dropped_lead_frames=drop, capture_opened_mid_stream=opened_mid,
               framing_errors=len(ferr), glitches=len(dec["glitches"]), breaks=len(dec["breaks"]),
               quantum_ns=_ns(1, sr))
    if ferr:
        p.append("%d framing error(s) (stop bit 0) at frames %s" % (len(ferr), ferr[:4]))
    if dec["glitches"]:
        p.append("%d glitch(es) at %s ms" % (len(dec["glitches"]), [round(g / sr * 1e3, 3) for g in dec["glitches"][:4]]))
    if dec["breaks"]:
        p.append("%d BREAK(s) on the line" % len(dec["breaks"]))
    if dec["T_fit"]:
        det.update(bit_cycles_measured=round(dec["T_fit"] / sr * CHIP_HZ, 4), baud_measured=round(sr / dec["T_fit"], 1),
                   vs_design_ppm=round((dec["T_fit"] / T - 1) * 1e6, 1), edge_dev_max_ns=_ns(dec["dev_max"], sr))
        if abs(dec["T_fit"] / T - 1) > UART_RATE_TOL:
            p.append("bit time %.2f cycles, the lane's is %d: beyond %g %%" % (dec["T_fit"] / sr * CHIP_HZ, Tc, UART_RATE_TOL * 100))
        lim = max(1.5, 0.05 * dec["T_fit"])
        if dec["dev_max"] > lim:
            p.append("an edge %s ns off its bit boundary, want <= %s ns" % (_ns(dec["dev_max"], sr), _ns(lim, sr)))
    # the text: from the message's first byte (a mid-stream opening was cut back to a message boundary)
    if not fr:
        p.append("no frame on the line")
        return p, det
    want = (M * (len(got) // len(M) + 1))[:len(got)]
    if got != want:
        k = next(i for i in range(len(got)) if got[i] != want[i])
        p.append("byte %d is %r, the message has %r (%d bytes differ)"
                 % (k, got[k:k + 1], want[k:k + 1], sum(1 for a, b in zip(got, want) if a != b)))
    lines = got.split(b"\n")
    whole = lines[:-1]
    exact = sum(1 for ln in whole if ln + b"\n" == M)
    det.update(lines_whole=len(whole), lines_exact=exact, first=got[:len(M)].decode("latin-1"))
    if len(whole) < 2:
        p.append("%d whole lines, want >= 2" % len(whole))
    # back to back on the 10-bit grid: the lane's Rr + both starts' quantum
    st = np.array([f for f, _d, _s in fr], np.float64)
    if len(st) > 1:
        dev = np.abs(np.diff(st) - 10 * T)
        lim = U.RR * sr / CHIP_HZ + 2             # + 2 samples: both starts quantise
        det.update(start_dev_max_cycles=round(float(dev.max()) / sr * CHIP_HZ, 2),
                   start_dev_limit_cycles=round(lim / sr * CHIP_HZ, 2))
        if dev.max() > lim:
            i = int(np.argmax(dev))
            p.append("frame %d starts %.1f cycles off the 10-bit grid > Rr %d + the quantum"
                     % (i + 1, float(dev[i]) / sr * CHIP_HZ, U.RR))
    return p, det


DMX_BAUD = 250000
#: E1.11's BREAK / MAB minima (test/run_dmx.E111_NS: 92 us / 12 us) less ONE SAMPLE: the chip's MAB is
#: 720 cycles = 12.000 us exactly, and an edge pair quantises by up to a sample (20 MHz: 50 ns)
DMX_QUANT_NOTE = "BREAK / MAB minima less one sample (the analyser's quantum); edges within 1 sample + E1.11's 80 ns"


def dmx_frames(e, l0, a0, b0, n, sr):
    """the DMX512 frames on an idle-high line between samples a0..b0: uart_frames at 4 us a bit (8N2:
    the 2nd stop at 10.5 T read here), grouped by BREAK (a low >= BREAK_BITS bits). -> dict(frames
    [dict(brk_s, break_us, mab_us, slots [bytes], stop2_bad, cut)], lead (slots before the first
    BREAK), glitches, T_fit, dev_max)"""
    T = sr / DMX_BAUD
    # THE RUN'S RELEASE: the window's last edge a fall with no rise after it by b0 (the chip stopped,
    # the pin left low) is no BREAK. The slot it interrupts is the stop's casualty: decoding ends one
    # slot (11 bits) before it; the frame it ends is cut (judged as far as it got); its time reported
    e = np.asarray(e, np.int64)
    i0, i1 = int(np.searchsorted(e, a0, side="left")), int(np.searchsorted(e, b0, side="right"))
    release = None
    if i1 > i0 and ((l0 + i1) & 1) == 0 and (i1 >= len(e) or e[i1] > b0):
        release = int(e[i1 - 1])
    hi = b0 if release is None else int(release - 11 * T)
    dec = uart_frames(e, l0, a0, hi, T, n)
    fr, brk = dec["frames"], dec["breaks"]
    bt = [int(t) for t, _l in brk]
    out, lead = [], []
    j = 0
    for k, b in enumerate(bt):
        kk = int(np.searchsorted(e, b, side="right"))
        bend = int(e[kk]) if kk < len(e) else n
        nxt = bt[k + 1] if k + 1 < len(bt) else None
        while j < len(fr) and fr[j][0] < b:
            lead.append(fr[j])
            j += 1
        mine = []
        while j < len(fr) and (nxt is None or fr[j][0] < nxt):
            mine.append(fr[j])
            j += 1
        s2 = [i for i, (f, _d, _s) in enumerate(mine) if int(level(e, l0, np.array([int(f + 10.5 * T)]))[0]) != 1]
        out.append(dict(brk=b, break_us=round((bend - b) / sr * 1e6, 3),
                        mab_us=round((mine[0][0] - bend) / sr * 1e6, 3) if mine else None,
                        slots=bytes(d for _f, d, _s in mine), stop_bad=[i for i, (_f, _d, s) in enumerate(mine) if not s],
                        stop2_bad=s2, cut=nxt is None))
    if not bt:
        lead = list(fr)
    return dict(frames=out, lead=len(lead), glitches=dec["glitches"], T_fit=dec["T_fit"], dev_max=dec["dev_max"],
                release=release)


def dmx_check(sr, dec, want, period_cyc=None, min_frames=2, last_whole_ok=True):
    """the frames dmx_frames read against the design: every WHOLE frame (BREAK to the next BREAK)
    == `want` (start code + slots), stop bits 1 and 1, BREAK >= 92 us and MAB >= 12 us (less a
    sample), break-to-break == period_cyc (+- 2 samples + clock.SOURCE_PPM) if given, else >= E1.11's
    1.204 ms; bit time within UART_RATE_TOL of 4 us; every edge within 1 sample + 80 ns of its grid;
    no glitch; >= min_frames whole frames. The frame after the LAST BREAK (the run stopped in it) is
    judged only as far as it got: its slots a prefix of `want`. -> (problems, details)"""
    import clock
    import run_dmx as D
    p = []
    fr = dec["frames"]
    whole = [f for f in fr if not f["cut"]]
    q_us = 1e6 / sr
    for i, f in enumerate(fr):
        tag = "frame %d (%.3f s)" % (i, f["brk"] / sr)
        if f["break_us"] * 1e3 < D.E111_NS["break"] - 1e9 / sr:
            p.append("%s: BREAK %.2f us < 92 us" % (tag, f["break_us"]))
        if f["mab_us"] is not None and f["mab_us"] * 1e3 < D.E111_NS["mab"] - 1e9 / sr:
            p.append("%s: MAB %.3f us < 12 us (less a sample)" % (tag, f["mab_us"]))
        if f["stop_bad"] or f["stop2_bad"]:
            p.append("%s: stop bit 0 at slots %s / 2nd stop at %s" % (tag, f["stop_bad"][:4], f["stop2_bad"][:4]))
        got = f["slots"]
        if want is None:
            pass                                   # (12-22) the caller judges the content (av_melody)
        elif not f["cut"]:
            if got != want:
                k = next((j for j in range(min(len(got), len(want))) if got[j] != want[j]), min(len(got), len(want)))
                p.append("%s: %d slots read (want %d)%s" % (tag, len(got), len(want), "" if k >= min(len(got), len(want))
                         else "; slot %d is %02X, the frame has %02X" % (k, got[k], want[k])))
        elif got != want[:len(got)] or len(got) > len(want):
            p.append("%s (cut by the run's end): its %d slots are not the frame's head" % (tag, len(got)))
        if len(p) > 12:
            p.append("... (more)")
            break
    btb = np.diff([f["brk"] for f in fr]).astype(np.float64) if len(fr) > 1 else np.zeros(0)
    det = dict(frames_whole=len(whole), frames_cut=len(fr) - len(whole), lead_slots_before_first_break=dec["lead"],
               release_low_at_s=None if dec.get("release") is None else round(dec["release"] / sr, 6),
               glitches=len(dec["glitches"]), quantum_ns=_ns(1, sr), quantisation=DMX_QUANT_NOTE)
    if fr:
        det.update(break_us=[min(f["break_us"] for f in fr), max(f["break_us"] for f in fr)],
                   mab_us=[min(f["mab_us"] for f in fr if f["mab_us"] is not None),
                           max(f["mab_us"] for f in fr if f["mab_us"] is not None)] if any(f["mab_us"] for f in fr) else None,
                   slots_per_frame=sorted(set(len(f["slots"]) for f in whole)),
                   channels=list(whole[0]["slots"][1:8]) if whole else None)
    if len(btb):
        det["break_to_break_us"] = [round(float(btb.min()) / sr * 1e6, 3), round(float(btb.mean()) / sr * 1e6, 3),
                                    round(float(btb.max()) / sr * 1e6, 3)]
        if period_cyc is not None:
            want_s = period_cyc / CHIP_HZ * sr
            tol = 2 + clock.SOURCE_PPM["fpga"] * 1e-6 * want_s
            det.update(break_to_break_want_us=round(period_cyc / CHIP_HZ * 1e6, 3), break_to_break_tol_samples=round(tol, 2))
            if np.abs(btb - want_s).max() > tol:
                p.append("break-to-break %s us, the program's period is %.3f us (+- %.2f samples)"
                         % (det["break_to_break_us"], period_cyc / CHIP_HZ * 1e6, tol))
        elif btb.min() / sr * 1e9 < 1204000:
            p.append("break-to-break %.1f us < E1.11's 1204 us" % (btb.min() / sr * 1e6))
    if dec["T_fit"]:
        det.update(bit_us_measured=round(dec["T_fit"] / sr * 1e6, 5), edge_dev_max_ns=_ns(dec["dev_max"], sr))
        if abs(dec["T_fit"] / (sr / DMX_BAUD) - 1) > UART_RATE_TOL:
            p.append("bit time %.4f us, want 4 us within %g %%" % (dec["T_fit"] / sr * 1e6, UART_RATE_TOL * 100))
        lim = 1 + D.TOL / CHIP_HZ * sr
        if dec["dev_max"] > lim:
            p.append("an edge %s ns off its bit grid > %s ns (1 sample + E1.11's 80 ns)" % (_ns(dec["dev_max"], sr), _ns(lim, sr)))
    if dec["glitches"]:
        p.append("%d glitch(es) at %s s" % (len(dec["glitches"]), [round(g / sr, 4) for g in dec["glitches"][:4]]))
    if len(whole) < min_frames:
        p.append("%d whole DMX frames, want >= %d" % (len(whole), min_frames))
    return p, det


def dmx_class(prog):
    """bench_progs' class of a B27 colour program: dmx = DmxLight (red), dmx_<c> = DMX_SET's"""
    import bench_progs as BP
    return BP.DmxLight if prog == "dmx" else BP.DMX_SET.get(prog)


def j_dmx(sr, ed, a0, b0, n, cfg):
    """(12-22) B27's DMX COLOUR SET (dmx = red, dmx_green .. dmx_audio): the TX (chip pin 9 -> J11 A20)
    decoded off the wire (dmx_frames) and judged by dmx_check against the program's own frame
    (bench_progs.DmxLight / DMX_SET[prog].frame(): 513 slots, start code 00, the colour's CHANNELS)"""
    C = dmx_class(cfg["program"])
    pin = _pin(cfg, C.PIN, ("PP",))
    if pin not in ed:
        return ["the DMX TX (board pin %s) has no probe in the map" % pin], {}
    e, l0 = ed[pin]
    dec = dmx_frames(e, l0, a0, b0, n, sr)
    p, det = dmx_check(sr, dec, bytes(C.frame()))
    det["want_channels"] = list(C.CHANNELS)
    return p, det


#: (12-25) PS/2 (IBM PS/2 device-to-host timing): the clock 10.0-16.7 kHz, CLK low and high 30-50 us each,
#: DATA changed only while CLK is high and >= 5 us from either CLK edge
PS2_HZ = (10000.0, 16700.0)
PS2_HALF_US = (30.0, 50.0)
PS2_DATA_MARGIN_US = 5.0
PS2_MIN = 20                        # whole frames a capture must hold (0.5 s of the Pico: ~390)


def _ps2_mode(cfg):
    rec = cfg.get("_record") or {}
    if cfg.get("ps2_badstop") or rec.get("fault") == "badstop" or (rec.get("peer") or {}).get("mode") == "badstop":
        return "badstop"
    return "ok"


def j_ps2(sr, ed, a0, b0, n, cfg):
    """(12-25, B30 ps2) THE PS/2 BUS the chip reads (J11 B20 = CLK, J11 A20 = DATA: the Pico's ps2_device.py),
    off the wire. The CLK falls grouped into frames (a pause over 1.5 bit periods ends one); a frame cut by
    the capture's start or end is dropped, any other frame must have 11 falls. Judged: the clock within
    PS2_HZ and every CLK low / high within PS2_HALF_US; every DATA edge inside a frame while CLK is high and
    >= PS2_DATA_MARGIN_US from both CLK edges (what the host's fall sample needs); then the DATA level at
    each fall, packed as the chip packs it, by part_judges.ps2_rx -- the rule the chip's record is judged by
    (the device's sequence, start / stop, the corrupted frame's parity wrong; --fault badstop: F0's stop 0).
    The chip's own bit stream (the record's pc_bytes) inside the wire's: information only."""
    import bench_progs as BP
    import part_judges as PJ
    P = BP.Ps2Host
    pc_, pd_ = _pin(cfg, P.CLK, ("IN",)), _pin(cfg, P.DATA, ("IN",))
    p = _need(ed, {"CLK": pc_, "DATA": pd_})
    if p:
        return p, {}
    ec, lc = ed[pc_]
    edd, ld = ed[pd_]
    dc = _dirs(ec, lc)
    sel = (ec >= a0) & (ec <= b0)
    falls, rises = ec[sel & (dc == 0)], ec[sel & (dc == 1)]
    if len(falls) < 22:
        return ["%d CLK falls on the line: no PS/2 stream" % len(falls)], dict(falls=len(falls))
    bit = float(np.median(np.diff(falls)))
    cuts = np.nonzero(np.diff(falls) > 1.5 * bit)[0]
    groups = np.split(falls, cuts + 1)
    det = dict(groups=len(groups))
    if len(groups[0]) != 11:
        groups, det["dropped_first"] = groups[1:], True
    if groups and len(groups[-1]) != 11:
        groups, det["dropped_last"] = groups[:-1], True
    short = [i for i, g in enumerate(groups) if len(g) != 11]
    if short:
        p.append("%d frame(s) with %s CLK falls (want 11) at frames %s"
                 % (len(short), sorted(set(len(groups[i]) for i in short)), short[:6]))
    groups = [g for g in groups if len(g) == 11]
    det["frames"] = len(groups)
    if len(groups) < PS2_MIN:
        p.append("%d whole frames on the line, want >= %d" % (len(groups), PS2_MIN))
    if not groups:
        return p, det
    # the clock: fall-to-fall inside a frame, and each low (fall -> rise) / high (rise -> next fall)
    per = np.concatenate([np.diff(g) for g in groups]) / sr
    hz = 1.0 / float(per.mean())
    lows, highs = [], []
    for g in groups:
        ix = np.searchsorted(rises, g, side="right")            # the first rise after each fall
        ok = ix < len(rises)
        r, gg = rises[ix[ok]], g[ok]
        lows.append((r - gg) / sr * 1e6)                        # fall -> its rise
        nh = min(len(r), len(g) - 1)
        highs.append((g[1:1 + nh] - r[:nh]) / sr * 1e6)         # that rise -> the next fall
    lows, highs = np.concatenate(lows), np.concatenate(highs)
    det.update(clk_hz=round(hz, 1), clk_period_us=[round(float(per.min()) * 1e6, 2), round(float(per.max()) * 1e6, 2)],
               low_us=[round(float(lows.min()), 2), round(float(lows.max()), 2)],
               high_us=[round(float(highs.min()), 2), round(float(highs.max()), 2)])
    if not (PS2_HZ[0] <= 1.0 / float(per.max()) and 1.0 / float(per.min()) <= PS2_HZ[1]):
        p.append("the clock %.1f Hz (periods %s us), want %g-%g Hz" % (hz, det["clk_period_us"], *PS2_HZ))
    for nm, w in (("low", lows), ("high", highs)):
        if w.min() < PS2_HALF_US[0] or w.max() > PS2_HALF_US[1]:
            p.append("CLK %s %.2f-%.2f us, want %g-%g us" % (nm, w.min(), w.max(), *PS2_HALF_US))
    # DATA: every edge inside a frame (its first fall - 1 bit .. its last fall + 1 bit) while CLK is high and
    # PS2_DATA_MARGIN_US from both CLK edges
    marg, bad_at = [], []
    for g in groups:
        de = edd[(edd >= g[0] - bit) & (edd <= g[-1] + bit)]
        for t in de.tolist():
            k = int(np.searchsorted(ec, t, side="right"))
            before = t - int(ec[k - 1]) if k > 0 else None
            after = int(ec[k]) - t if k < len(ec) else None
            hi = int(level(ec, lc, np.array([t]))[0]) == 1
            m = min(x for x in (before, after) if x is not None) / sr * 1e6
            marg.append(m)
            if not hi or m < PS2_DATA_MARGIN_US:
                bad_at.append(round(t / sr * 1e3, 4))
    det["data_margin_us_min"] = round(min(marg), 2) if marg else None
    if bad_at:
        p.append("%d DATA edge(s) while CLK is low or < %g us from a CLK edge, at %s ms"
                 % (len(bad_at), PS2_DATA_MARGIN_US, bad_at[:4]))
    # the bits the host reads (DATA at each fall), packed as the chip packs them -> part_judges.ps2_rx
    pc = bytearray()
    for g in groups:
        f = level(edd, ld, g).tolist()
        a = sum(int(f[j]) << j for j in range(8))
        pc += bytes([a, (a >> 3) | (int(f[8]) << 5) | (int(f[9]) << 6) | (int(f[10]) << 7)])
    mode = _ps2_mode(cfg)
    pp, pdet = PJ.ps2_rx(bytes(pc), dict(ps2_min=PS2_MIN, ps2_badstop=(mode == "badstop")))
    p += ["the frames (part_judges.ps2_rx): %s" % x for x in pp if "whole frames" not in x]
    det.update(mode=mode, first=pdet.get("first"), parity_errors_seen=pdet.get("parity_errors_seen"),
               stop0_seen=pdet.get("stop0_seen"))
    rec = cfg.get("_record") or {}
    if rec.get("pc_bytes"):
        chip, _c, _o = PJ.ps2_bits(bytes.fromhex(rec["pc_bytes"]))
        wire, _c2, _o2 = PJ.ps2_bits(bytes(pc))
        cs, ws = "".join(map(str, chip)), "".join(map(str, wire))
        det["chip_bits"] = len(chip)
        det["chip_bits_on_the_wire"] = (ws.find(cs) >= 0) if cs else None     # information only
    return p, det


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
    "uartrx230": (0.5, j_uart),                # (12-25) B9c: UART receive at 230,400
    "ps2": (0.05, j_ps2),                      # (12-25) B30: the Pico idles 400 us between frames, never 50 ms
    "spitgt": (0.05, j_spitgt), "spitgt_1m": (0.05, j_spitgt), "spitgt_m1": (0.05, j_spitgt), "spitgt_m1_1m": (0.05, j_spitgt), "spitgt_m2": (0.05, j_spitgt), "spitgt_m3": (0.05, j_spitgt), "b3b": (0.05, j_b3b),
    "rs485": (0.05, j_rs485),
    "swd": (0.05, j_swd), "jtag": (0.05, j_jtag),       # (12-25) B31 / B32: one burst a run (~3 ms / ~1 ms)
    "nec_rx": (1.0, j_nec_rx),
    "servo": (0.5, j_servo),
    "loop_ws2812": (2.0, j_loop_ws2812),
    "uart_hello": (0.2, j_uart_hello),
    # (12-25) Manchester TX: one burst a run (the frames ~33 us apart never leave a 50 ms gap)
    "manch10": (0.05, j_manch), "manch1": (0.05, j_manch),
    # (12-25) IRIG-B: one burst a capture (the Pico's PPS never leaves 2 s quiet while it runs)
    "irig": (2.0, j_irig),
    # (12-22) B27's colour set: bench_progs.DmxLight + DMX_SET (the selftest holds the names to DMX_SET's keys)
    **{k: (0.2, j_dmx) for k in ("dmx", "dmx_green", "dmx_blue", "dmx_white", "dmx_purple", "dmx_amber",
                                 "dmx_strobe", "dmx_audio")},
}


#: program -> its default probe map when it is not the routed pins' (`default_probes`): B26's speak
#: config routes J11 A20 only, but its capture holds the Pico's wire too (the B26 sheet: probe 0 on J11
#: B20, probe 1 on J11 A20)
PROBE_MAPS = {"loop_ws2812": {0: 0, 1: 1},
              # (12-23) b3b: probes 0-4 on spitgt's five rows (SCK, the UART-rx line on spitgt's MOSI wire, CS,
              # MISO, the master's CS on spitgt's READY wire), 5 the UART tx (AA21), 6 the master's SCLK (J11 B20)
              "b3b": {0: 2, 1: 3, 2: 4, 3: 5, 4: 6, 5: 7, 6: 0}}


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


# ------------------------------------------------------------------ (12-22) the A-minor AV steps, streamed
#: THE AV PROGRAMS' DESIGN (a2/av-demo's fpga/sim/bench_progs.AvDemo / AvTone / AmStep, 12-21; not on
#: this branch yet): lane 0 = I2STone's I2S lane UNCHANGED (BCLK chip 9 -> J11 B20, SD chip 10 -> J11
#: A20, WS chip 11 -> AA20; 16-bit words MSB first, WS one bit before the MSB, left = WS low; a frame
#: = I2STone.FRAME = 1248 cycles), the tone a square wave of N frames a period (the first N // 2 frames
#: +TONE_A, the rest -TONE_A, both channels); lane 1 = DMX512 on chip uio[5] (5) -> AB18, a SHORT
#: frame (start code + 40 channels = 41 slots) once per tone period: break-to-break == N x 1248.
AV_TONE_A = 0x0800
AV_NSLOT = 41
AV_PINS = dict(BCK=9, SD=10, WS=11, DMX=5)
#: the per-step claim: the sequence manifest the configs were exported with (progs/aminor_sequence.json,
#: one row per program: note, freq_hz, frames_per_period, light, dmx_bytes) -- the same file
#: <video>\take_av.ps1 read to label each step on screen; its sha256 goes into the record
AV_MANIFEST = "aminor_sequence.json"
#: the measured pitch against the design's (fS / N): the board oscillator (clock.SOURCE_PPM 100 ppm =
#: 0.17 cents) and the analyser's timebase (DSLogic, same order) bound it; 0.5 cents is that with margin
AV_CENTS_DESIGN = 0.5
#: the design's pitch against equal temperament (A4 = 440 Hz): AmStep.CENTS_MAX
AV_CENTS_TRUE = 10.0
#: a tone-period start to the DMX BREAK that follows it: one program, one loop -> a CONSTANT offset;
#: its spread within this many samples (edge quantum + WS-rise granularity)
AV_LOCK_SAMPLES = 4
_NOTE_SEMI = {"C": -9, "D": -7, "E": -5, "F": -4, "G": -2, "A": 0, "B": 2}


def note_hz(note):
    """equal temperament from the NAME alone (A4 = 440): 'A3' -> 220.0, 'C4' -> 261.626"""
    m = re.match(r"^([A-G])(#?)(-?\d)$", note)
    semi = _NOTE_SEMI[m.group(1)] + (1 if m.group(2) else 0) + 12 * (int(m.group(3)) - 4)
    return 440.0 * 2 ** (semi / 12.0)


def is_av(cfg):
    return bool(re.match(r"^am\d\d_", cfg.get("program") or ""))


def av_step(cfg):
    """the program's row of the sequence manifest beside its config -> (row, manifest path, sha256)"""
    cp = cfg.get("_config_path")
    if not cp:
        return None, None, None
    mp = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(cp))), AV_MANIFEST)
    if not os.path.exists(mp):
        return None, mp, None
    rows = [r for r in json.load(open(mp, encoding="utf-8"))["steps"] if r.get("prog") == cfg["program"]]
    with open(mp, "rb") as fh:
        h = hashlib.sha256(fh.read().replace(b"\r\n", b"\n")).hexdigest()
    return (rows[0] if len(rows) == 1 else None), mp, h


_I2S_CACHE = {}
#: (2026-12-22, NATHAN'S RULING: "ya ignore the blips. in this case we solely care about the output.") pulses
#: of <= 2 SAMPLES (50 / 100 ns at 20 MHz) on the AV probes (BCK / SD / WS via the streamed WS fill; DMX via
#: deglitch) are dropped before the AV judge sees them; the finale (av_melody) fills BCK and SD as well
#: (read_dsl_i2s fill_all). THE EVIDENCE (the A-minor take, 12-22 00:44,
#: stream_capture_004415): 450 one-sample highs on WS (AA20), 444 of them within 2 samples of a DMX (AB18)
#: edge -- probe / breadboard coupling from the DMX line, not the chip: the chip's WS is a LEVEL op and
#: cannot make a 50 ns pulse; and 31 one-sample pulses on DMX itself. APPLIES TO the 20 MHz AV stream
#: captures ONLY (the rule's `sr`): any other sample rate is judged unfiltered. A pulse of 3 samples or more
#: is NOT dropped (the selftest's must-fire: a 3-sample WS glitch on a BCK rise goes RED). The counts go
#: into the record (ws_short_pulses_whole_stream, dmx_glitches_dropped).
#: (2026-12-22) THE SAME RULING, extended to THE FINALE (av_melody, HW-SB6, its 20 MHz stream): the probe
#: leads were re-routed (DMX away from WS) and the raw counts were still 56 WS / 5 SD / 50 DMX pulses of 1-2
#: samples, every bad word on a DMX rising edge (1-sample spikes on SD and WS on the same sample): the same
#: coupling. Nothing wider: same 2 samples, same 20 MHz only; the raw counts go into the record.
AV_GLITCH_SAMPLES = {"am": dict(samples=2, sr=20e6), "av_melody": dict(samples=2, sr=20e6)}


def read_dsl_i2s(path, pbck, psd, pws, ws_glitch=0, fill_all=False):
    """STREAMED I2S: per .dsl block, BCK's rises -> SD and WS sampled there; words assembled across
    blocks: a word starts at the rise where WS changes, its 16 bits are the 16 rises after it (MSB
    first, I2S: WS one bit before the MSB). -> (sr, n, dict(t = the WS-change rise's sample, ch = WS
    (0 left), nb = rises to the next WS change, val = the 16-bit word, -1 if nb != 16)). Only the
    words are kept (~10 bytes each): a 40 s stream at 20 MHz is ~4 M words, never the 120 M BCK edges.
    (12-22, a2/glue-repeat) every probe's short highs / lows (<= 2 samples) are also counted RAW
    (raw_short); fill_all (the finale, av_melody): under the ruling BCK and SD are filled too, not WS alone"""
    st = os.stat(path)
    key = (os.path.abspath(path), st.st_size, st.st_mtime_ns, pbck, psd, pws, ws_glitch, fill_all)
    if key in _I2S_CACHE:
        return _I2S_CACHE[key]
    z = zipfile.ZipFile(path)
    h = dsl_header(z)
    for pr in (pbck, psd, pws):
        if pr >= h["nprobe"]:
            raise ValueError("probe %d not in the capture (%d probes)" % (pr, h["nprobe"]))
    W = 1 << np.arange(15, -1, -1)
    ct, cs, cw = np.zeros(0, np.int64), np.zeros(0, np.uint8), np.zeros(0, np.uint8)
    out_t, out_ch, out_nb, out_v = [], [], [], []
    base, prev, nglitch = 0, None, 0
    raw = dict(BCK=0, SD=0, WS=0)
    for b in range(h["nblk"]):
        def rd(pr, name, fill):
            x = np.unpackbits(np.frombuffer(z.read("L-%d/%d" % (pr, b)), np.uint8), bitorder="little")
            # (12-22) every probe's short highs / lows (<= 2 samples) counted RAW; filled only under the ruling
            dx = np.nonzero(np.diff(x))[0]
            if len(dx) > 1:
                sh = np.nonzero(np.diff(dx) <= max(2, ws_glitch))[0]
                raw[name] += int((np.diff(dx)[sh] <= 2).sum())
                if fill and ws_glitch:
                    for i in sh:
                        x[dx[i] + 1:dx[i + 1] + 1] = x[dx[i]]
            return x
        k = rd(pbck, "BCK", fill_all)
        r = np.nonzero((k[1:] == 1) & (k[:-1] == 0))[0] + 1
        if prev == 0 and k[0] == 1:
            r = np.concatenate(([0], r))
        prev = int(k[-1])
        nb_ = len(k)
        del k
        s = rd(psd, "SD", fill_all)[r]
        wf = rd(pws, "WS", False)
        # WS's short highs / lows counted (and, only under a ruling, filled): runs of <= ws_glitch_n samples
        dw = np.nonzero(np.diff(wf))[0]
        if len(dw) > 1:
            short = np.nonzero(np.diff(dw) <= max(1, ws_glitch))[0]
            nglitch += len(short)
            if ws_glitch:
                for i in short:
                    wf[dw[i] + 1:dw[i + 1] + 1] = wf[dw[i]]
        w = wf[r]
        del wf
        ct = np.concatenate((ct, r.astype(np.int64) + base))
        cs = np.concatenate((cs, s))
        cw = np.concatenate((cw, w))
        base += nb_
        c = np.nonzero(cw[1:] != cw[:-1])[0] + 1          # the first rise at the new WS
        if len(c) < 2:
            continue
        st, en = c[:-1], c[1:]
        nbits = en - st
        ok = nbits == 16
        v = np.full(len(st), -1, np.int64)
        if ok.any():
            idx = st[ok][:, None] + 1 + np.arange(16)[None, :]
            v[ok] = (cs[idx].astype(np.int64) * W).sum(axis=1)
        out_t.append(ct[st])
        out_ch.append(cw[st].astype(np.int8))
        out_nb.append(nbits.astype(np.int32))
        out_v.append(v.astype(np.int32))
        keep = c[-1] - 1             # ONE rise before the last change: the next pass must SEE that change
        ct, cs, cw = ct[keep:], cs[keep:], cw[keep:]
    cat = lambda xs, dt: np.concatenate(xs) if xs else np.zeros(0, dt)
    res = (h["sr"], base, dict(t=cat(out_t, np.int64), ch=cat(out_ch, np.int8), nb=cat(out_nb, np.int32),
                                val=cat(out_v, np.int32), ws_glitches=nglitch, raw_short=raw,
                                ws_glitch_filled=ws_glitch))
    _I2S_CACHE[key] = res
    return res


def av_activity(cap, cfg, pmap):
    """the sample spans where the AV step's WS words run (a take's segmentation): the words' times,
    split where none comes for TAKE_GAP_S"""
    pins = {k: _pin(cfg, v, ("PP",)) for k, v in AV_PINS.items()}
    prb = {pin: pr for pr, pin in pmap.items()}
    sr, n, wd = read_dsl_i2s(cap, prb[pins["BCK"]], prb[pins["SD"]], prb[pins["WS"]])
    t = wd["t"]
    if not len(t):
        return sr, n, []
    g = np.nonzero(np.diff(t) > TAKE_GAP_S * sr)[0]
    return sr, n, [(int(t[a]), int(t[b])) for a, b in zip([0] + (g + 1).tolist(), g.tolist() + [len(t) - 1])]


def judge_av(cap, cfg, pmap, quiet=False, window=None):
    """(12-22) ONE A-MINOR STEP (am01..am10, a2/av-demo): THE TONE (I2S, streamed: read_dsl_i2s) and THE
    LIGHT (DMX on AB18) of one run, against the step's row of the sequence manifest (AV_MANIFEST):
      the claim itself: freq_hz == fS / frames_per_period (fS = 60 MHz / 1248) and within AV_CENTS_TRUE
      of the note NAME's equal-temperament pitch (note_hz, computed here, not read); a light the B27
      colour set also has (bench_progs.DMX_COLOURS / DmxLight) carries the same bytes;
      every word 16 bits, every frame L == R == +-TONE_A; every whole half-period N // 2 frames at +A
      and N - N // 2 at -A, so every whole period exactly N frames; fS within clock.SOURCE_PPM of the
      design (against the analyser's timebase); the pitch fS_measured / N within AV_CENTS_DESIGN of the
      design's and AV_CENTS_TRUE of the note's;
      the DMX: dmx_check (41 slots == start code + the light's bytes + zeros, break-to-break == N x
      1248 cycles); THE LOCK: every BREAK at the same offset (within AV_LOCK_SAMPLES) after a tone
      period's start -- the note and the light are one loop.
    `window` (a0, b0): the run's span in the stream (a take: cmd_take). The words before the first
    whole half-period and after the last are the run's start-up / stop: counted and reported, the
    start-up's values listed, not judged."""
    import bench_progs as BP
    import clock
    import run_dmx as D
    I2 = BP.I2STone
    fs_d = CHIP_HZ / I2.FRAME
    pins = {k: _pin(cfg, v, ("PP",)) for k, v in AV_PINS.items()}
    prb = {pin: pr for pr, pin in pmap.items()}
    h = dsl_header(zipfile.ZipFile(cap))
    base = dict(samplerate_hz=h["sr"], samples=h["total"], probes={str(k): v for k, v in pmap.items()})
    miss = ["%s (chip %d, board pin %s) has no probe" % (k, AV_PINS[k], b) for k, b in pins.items() if b not in prb]
    row, mp, msha = av_step(cfg)
    if row is None:
        miss.append("no row for %s in the sequence manifest %s" % (cfg["program"], mp))
    if miss:
        return dict(base, bursts=[dict(problems=miss)], verdict="FAIL")
    p = []
    N = int(row["frames_per_period"])
    claim = dict(manifest=rel(mp, repo_root(mp)), manifest_sha256=msha, note=row["note"], light=row["light"],
                 frames_per_period=N, freq_hz=row["freq_hz"], dmx_bytes=row["dmx_bytes"])
    f_design = fs_d / N
    f_true = note_hz(row["note"])
    c_design_true = 1200 * np.log2(f_design / f_true)
    claim.update(f_design_hz=round(f_design, 4), f_note_hz=round(f_true, 3), design_vs_note_cents=round(float(c_design_true), 3))
    if abs(row["freq_hz"] - f_design) > 0.0006:
        p.append("the manifest's freq_hz %s is not fS / N = %.4f" % (row["freq_hz"], f_design))
    if abs(c_design_true) > AV_CENTS_TRUE:
        p.append("the design's pitch %.3f Hz is %+.2f cents from %s (%.3f Hz), want within %g"
                 % (f_design, c_design_true, row["note"], f_true, AV_CENTS_TRUE))
    known = dict(BP.DMX_COLOURS, red=tuple(BP.DmxLight.CHANNELS))
    if row["light"] in known:
        claim["light_cross_checked"] = "bench_progs.DMX_COLOURS / DmxLight"
        if tuple(row["dmx_bytes"]) != tuple(known[row["light"]]):
            p.append("the manifest's %s bytes %s are not the B27 colour set's %s" % (row["light"], row["dmx_bytes"], known[row["light"]]))
    else:
        claim["light_cross_checked"] = "none: %r is not in the B27 colour set (a2/av-demo's AM_LIGHTS only)" % row["light"]
    # ---- THE TONE
    rule = next((v for k, v in AV_GLITCH_SAMPLES.items() if cfg["program"].startswith(k)), None)
    gl = rule["samples"] if rule and dsl_header(zipfile.ZipFile(cap))["sr"] == rule["sr"] else 0
    sr, n, wd = read_dsl_i2s(cap, prb[pins["BCK"]], prb[pins["SD"]], prb[pins["WS"]], ws_glitch=gl)
    a0, b0 = window if window else (0, n)
    sel = (wd["t"] >= a0) & (wd["t"] <= b0)
    t, ch, nb, val = wd["t"][sel], wd["ch"][sel], wd["nb"][sel], wd["val"][sel]
    det = dict(claim=claim, words=int(len(t)), ws_short_pulses_whole_stream=int(wd["ws_glitches"]),
               glitch_filter_samples=gl or None,
               glitch_note=("NOT RULED: no filter; WS / DMX pulses of 1 sample are judged as the wire shows" if not gl
                            else "pulses <= %d samples dropped: Nathan's ruling 2026-12-22 (AV_GLITCH_SAMPLES: "
                                 "\"ya ignore the blips. in this case we solely care about the output.\")" % gl))
    if len(t) < 4 * N:
        p.append("%d I2S words in the run, want >= %d (two periods)" % (len(t), 4 * N))
        return dict(base, bursts=[dict(t_ms=round(a0 / sr * 1e3, 3), problems=p, **det)], verdict="FAIL")
    # frames: a left word (WS low) and the right word after it
    li = np.nonzero(ch[:-1] == 0)[0]
    li = li[ch[li + 1] == 1]
    L, R, tf = val[li], val[li + 1], t[li]
    A, mA = AV_TONE_A, (-AV_TONE_A) & 0xFFFF
    sign = np.where(L == A, 1, np.where(L == mA, -1, 0))
    good = (sign != 0) & (L == R) & (nb[li] == 16) & (nb[li + 1] == 16)
    # the steady state: from the first sign change to the last (whole half-periods between them)
    flips = np.nonzero(np.diff(sign) != 0)[0] + 1
    flips = flips[(sign[flips] != 0) & (sign[flips - 1] != 0)]
    if len(flips) < 4:
        p.append("%d tone half-period boundaries, want >= 4" % len(flips))
        return dict(base, bursts=[dict(t_ms=round(a0 / sr * 1e3, 3), problems=p, **det)], verdict="FAIL")
    s0, s1 = int(flips[0]), int(flips[-1])
    bad = np.nonzero(~good[s0:s1])[0]
    startup = L[:s0]
    det.update(frames=int(len(L)), frames_startup=int(s0), frames_after_last_flip=int(len(L) - s1),
               startup_values=sorted(set("%04X" % (int(x) & 0xFFFF) for x in startup.tolist()))[:6],
               bad_frames=int(len(bad)))
    if len(bad):
        k = s0 + int(bad[0])
        p.append("%d frame(s) in the steady state not L == R == +-%04X (16-bit): the first at %.4f s L %s R %s"
                 % (len(bad), A, tf[k] / sr, "%04X" % (L[k] & 0xFFFF) if L[k] >= 0 else L[k], "%04X" % (R[k] & 0xFFFF) if R[k] >= 0 else R[k]))
    runs = np.diff(flips)                               # whole half-periods, frames
    rs = sign[flips[:-1]]
    hp, hm = N // 2, N - N // 2
    want = np.where(rs > 0, hp, hm)
    offh = np.nonzero(runs != want)[0]
    per = runs[:-1] + runs[1:]
    det.update(half_periods=int(len(runs)), half_plus_frames=sorted(set(runs[rs > 0].tolist())),
               half_minus_frames=sorted(set(runs[rs < 0].tolist())), half_want=[hp, hm],
               periods_frames=sorted(set(per[::2].tolist())) if len(per) else [])
    if len(offh):
        vals, cnt = np.unique(runs[offh], return_counts=True)
        p.append("%d of %d half-periods not %d (+A) / %d (-A) frames: %s"
                 % (len(offh), len(runs), hp, hm, {int(v): int(c) for v, c in zip(vals, cnt)}))
    span = float(tf[s1] - tf[s0])
    fs_m = (s1 - s0) / span * sr
    N_m = float(runs.sum()) * 2 / len(runs) if len(runs) else float("nan")
    # the pitch from whole periods only: frames per period counted, timed by the analyser
    npd = len(runs) // 2
    f_m = npd / (float(tf[flips[2 * npd]] - tf[flips[0]]) / sr) if npd else float("nan")
    c_d = 1200 * np.log2(f_m / f_design)
    c_t = 1200 * np.log2(f_m / f_true)
    det.update(fs_measured_hz=round(fs_m, 3), fs_design_hz=round(fs_d, 3), fs_ppm=round((fs_m / fs_d - 1) * 1e6, 1),
               frames_per_period_measured=round(N_m, 4), periods=npd, f_measured_hz=round(f_m, 4),
               cents_vs_design=round(float(c_d), 4), cents_vs_note=round(float(c_t), 3),
               cents_bounds=dict(design=AV_CENTS_DESIGN, note=AV_CENTS_TRUE), timebase_caveat=CLOCK_TIMEBASE)
    if abs(fs_m / fs_d - 1) * 1e6 > clock.SOURCE_PPM["fpga"]:
        p.append("fS %.3f Hz is %+.1f ppm from the design's %.3f (> %d ppm)" % (fs_m, (fs_m / fs_d - 1) * 1e6, fs_d, clock.SOURCE_PPM["fpga"]))
    if not abs(c_d) <= AV_CENTS_DESIGN:
        p.append("pitch %.4f Hz is %+.3f cents from the design's %.4f, want within %g" % (f_m, c_d, f_design, AV_CENTS_DESIGN))
    if not abs(c_t) <= AV_CENTS_TRUE:
        p.append("pitch %.4f Hz is %+.2f cents from %s, want within %g" % (f_m, c_t, row["note"], AV_CENTS_TRUE))
    # ---- THE LIGHT
    sr2, ed, n2 = read_dsl_cached(cap, [prb[pins["DMX"]]])
    e, l0 = ed[prb[pins["DMX"]]]
    if gl:
        e, ndg = deglitch(e, gl + 1)
        det["dmx_glitches_dropped"] = ndg
    da, db = int(tf[0]) - int(0.002 * sr), int(tf[-1]) + int(0.004 * sr)
    dec = dmx_frames(e, l0, max(a0, da), min(b0 + int(0.004 * sr), db), n2, sr)
    want_dmx = bytes([0] + list(row["dmx_bytes"]) + [0] * (AV_NSLOT - 1 - len(row["dmx_bytes"])))
    pd, dd = dmx_check(sr, dec, want_dmx, period_cyc=N * I2.FRAME)
    p += ["DMX: " + x for x in pd]
    det["dmx"] = dd
    # ---- THE LOCK: each BREAK's offset after the latest + half-period start
    starts = tf[flips[sign[flips] > 0]].astype(np.int64)
    brk = np.array([f["brk"] for f in dec["frames"]], np.int64)
    brk = brk[(brk > starts[0]) & (brk < starts[-1])] if len(starts) else brk[:0]
    if len(brk):
        k = np.searchsorted(starts, brk, side="right") - 1
        off = (brk - starts[k]).astype(np.float64)
        det["lock"] = dict(breaks=int(len(off)), offset_us=round(float(np.median(off)) / sr * 1e6, 3),
                           spread_samples=int(off.max() - off.min()), limit_samples=AV_LOCK_SAMPLES)
        if off.max() - off.min() > AV_LOCK_SAMPLES:
            p.append("the BREAK's offset after a tone period's start moves %d samples (> %d): note and light not one loop"
                     % (int(off.max() - off.min()), AV_LOCK_SAMPLES))
    else:
        p.append("no DMX BREAK between two tone periods: the lock cannot be measured")
    out = dict(t_ms=round(a0 / sr * 1e3, 3), ms=round((b0 - a0) / sr * 1e3, 3), problems=p, **det)
    if not quiet:
        print("  %s: %s %d frames, N %s (want %d), fS %.3f Hz (%+.1f ppm), f %.4f Hz (%+.3f c vs design, %+.2f c vs %s); "
              "DMX %d whole frames ch %s; lock %s; problems %s"
              % (cfg["program"], row["note"], len(L), det["periods_frames"], N, fs_m, det["fs_ppm"], f_m, c_d, c_t, row["note"],
                 dd.get("frames_whole", 0), dd.get("channels"), det.get("lock"), p or "none"))
    return dict(base, bursts=[out], verdict="PASS" if not p else "FAIL")


# ------------------------------------------------------------------ (12-22) THE FINALE: av_melody, streamed
#: (a2/glue-repeat, HW-SB6) the 30 s A-minor melody with the note-by-note light show: ONE run, ONE
#: stream. The expectation is THE SONG THE RUN SENT (the config's song.hex, the 'M' payload: its sha256 ==
#: the record's song_sha256), cross-checked against the model that generated it (bench_progs.AvMelody
#: .payload(.song())) and judged by fpga/sim/run_glue_song.judge_song's semantics: a phase-accumulator
#: square at AMP (bit 23 of acc: -AMP, else +AMP; a REST entry 0), acc += inc once per I2S frame,
#: entries frame-exact, the table WRAPS after its last entry; the scene latched at each DMX start code.
MELODY_PROGS = ("av_melody",)
MELODY_CENTS = 0.5                     # run_glue_song.CENTS_TOL["full"]: the edge-fit pitch vs the note
MELODY_LAT_RANGE = 400                 # frames searched for the DMX latch's constant offset


def is_melody(cfg):
    return cfg.get("program") in MELODY_PROGS


def melody_expect(cfg):
    """-> (amp, scenes, entries [dict(rest, scene, inc, dur, note, f, beat0, light, frame0)], claim dict,
    problems). The entries are song.hex's; note / f / beat / light come from AvMelody.song() when its
    payload is byte-identical (else a problem). cfg['_melody_override'] (selftest / a must-fire): a
    function(entries) -> entries applied to the EXPECTATION only"""
    import bench_progs as BP
    M = BP.AvMelody
    sp = os.path.join(os.path.dirname(os.path.abspath(cfg["_config_path"])), cfg.get("song") or "song.hex")
    with open(sp, encoding="ascii") as fh:
        pay = [int(x, 16) for x in fh.read().split()]
    p = []
    amp, ns = (pay[0] << 8) | pay[1], pay[2]
    scenes = [pay[3 + 16 * s: 3 + 16 * s + 16] for s in range(ns)]
    k = 3 + 16 * ns
    ne = (pay[k] << 8) | pay[k + 1]
    ents = []
    for i in range(ne):
        e = pay[k + 2 + 8 * i: k + 10 + 8 * i]
        ents.append(dict(rest=e[0] & 1, scene=e[1] & 15, inc=(e[2] << 16) | (e[3] << 8) | e[4], dur=(e[5] << 16) | (e[6] << 8) | e[7]))
    claim = dict(song=rel(sp, repo_root(sp)), song_payload_sha256=hashlib.sha256(bytes(pay)).hexdigest(),
                 entries=ne, scenes=ns, amp="%04X" % amp, period_frames=sum(e["dur"] for e in ents))
    rec = cfg.get("_record") or {}
    if rec.get("song_sha256") and rec["song_sha256"] != claim["song_payload_sha256"]:
        p.append("song.hex's payload sha256 %s... is not the run's song_sha256 %s..." % (claim["song_payload_sha256"][:12], rec["song_sha256"][:12]))
    model = cfg.get("_melody_model") or M.song()            # (selftest: its own short song)
    if cfg.get("_melody_model"):
        claim["model"] = "the selftest's table"
    if M.payload(model) != pay:
        p.append("song.hex is not AvMelody.payload(AvMelody.song()): the model and the file differ")
        claim["model_matches_song_hex"] = False
    else:
        claim["model_matches_song_hex"] = True
        for e, m in zip(ents, model):
            e.update(note=m["note"], f=m["f"], beat0=m["beat0"], light=m["light"], frame0=m["frame0"], slur=m["slur"])
    if cfg.get("_melody_override"):
        ents = cfg["_melody_override"](ents)
        claim["expectation_overridden"] = True
    return amp, scenes, ents, claim, p


def judge_melody(cap, cfg, pmap, quiet=False, window=None):
    """(12-22) THE FINALE (av_melody): one run's I2S (streamed: read_dsl_i2s) and DMX against the song
    the run sent (melody_expect):
      ALIGNMENT: the capture opens mid-run, so the song's frame 0 is found from the REST entries (runs
        of 0 frames, each exactly its entry's dur): one offset must place every captured rest on a
        rest of the table (mod the period: the wrap); the frames must run without a gap (416 +- 1
        samples apart at 20 MHz);
      BIT-EXACT TONE: acc's start value solved from the square's edges (each edge pins it to an
        interval; they must all intersect), then EVERY frame predicted (0 / +AMP / -AMP, L == R) and
        compared: 0 mismatches -- every pitch, every boundary (slurred ones too) and the wrap at once;
        each tone entry's edge-fit pitch within MELODY_CENTS of its note (run_glue_song.pitch);
        every note's table frame within half a frame of its beat (the table), its wire time vs the
        beat grid reported (the clock's ppm grows it over 30 s);
      THE LIGHT: every whole DMX frame start code 0, slots 8-40 0, channels == a scene; ONE constant
        latch offset (I2S frames, searched over +-MELODY_LAT_RANGE) must make every frame's scene ==
        the entry playing at its latch; each light change seen (end of slot 7) within 0..LIGHT_MS of
        its entry's start on the wire; BREAK / MAB at the design's 100 / 13 us (+- 2 samples) and
        E1.11's minima, break-to-break == one loop (119,808 cycles);
      fS within clock.SOURCE_PPM of 60 MHz / 1248.
    Nathan's 12-22 blip ruling (AV_GLITCH_SAMPLES) applies; the raw short-pulse counts are reported."""
    import bench_progs as BP
    import clock
    M = BP.AvMelody
    FR = M.FRAME
    fs_d = M.fs()
    h = dsl_header(zipfile.ZipFile(cap))
    sr = h["sr"]
    base = dict(samplerate_hz=sr, samples=h["total"], probes={str(k): v for k, v in pmap.items()})
    pins = {k: _pin(cfg, v, ("PP",)) for k, v in AV_PINS.items()}
    prb = {pin: pr for pr, pin in pmap.items()}
    miss = ["%s (chip %d, board pin %s) has no probe" % (k, AV_PINS[k], b) for k, b in pins.items() if b not in prb]
    if miss:
        return dict(base, bursts=[dict(problems=miss)], verdict="FAIL")
    amp, scenes, ents, claim, p = melody_expect(cfg)
    rule = next((v for k, v in AV_GLITCH_SAMPLES.items() if cfg["program"].startswith(k)), None)
    gl = rule["samples"] if rule and sr == rule["sr"] else 0
    sr, n, wd = read_dsl_i2s(cap, prb[pins["BCK"]], prb[pins["SD"]], prb[pins["WS"]], ws_glitch=gl, fill_all=True)
    a0, b0 = window if window else (0, n)
    sel = (wd["t"] >= a0) & (wd["t"] <= b0)
    t, ch, nb, val = wd["t"][sel], wd["ch"][sel], wd["nb"][sel], wd["val"][sel]
    det = dict(claim=claim, glitch_filter_samples=gl or None,
               glitch_note=("pulses <= %d samples dropped on BCK / SD / WS / DMX: Nathan's ruling 2026-12-22 "
                            "(AV_GLITCH_SAMPLES)" % gl) if gl else "no filter",
               raw_short_pulses=dict(wd["raw_short"]), words=int(len(t)))
    li = np.nonzero(ch[:-1] == 0)[0]
    li = li[ch[li + 1] == 1]
    L = val[li].astype(np.int64)
    R = val[li + 1].astype(np.int64)
    tf = t[li]
    sg = lambda x: np.where(x >= 0x8000, x - 0x10000, x)
    L, R = sg(L), sg(R)
    nfr = len(L)
    det["frames"] = int(nfr)
    if nfr < 1000:
        p.append("%d I2S frames, want >= 1000" % nfr)
        return dict(base, bursts=[dict(problems=p, **det)], verdict="FAIL")
    sp = np.diff(tf)
    q = FR * sr / CHIP_HZ
    gaps = np.nonzero(np.abs(sp - q) > 1.5 + clock.SOURCE_PPM["fpga"] * 1e-6 * q)[0]
    det["frame_spacing_samples"] = dict(zip(*[x.tolist() for x in np.unique(sp, return_counts=True)])) if len(np.unique(sp)) < 12 else "varied"
    if len(gaps):
        p.append("%d frame gap(s) (a frame not 416 +- 1 samples after the last), first at %.4f s" % (len(gaps), tf[gaps[0]] / sr))
    span = float(tf[-1] - tf[0])
    fs_m = (nfr - 1) / span * sr
    det.update(fs_measured_hz=round(fs_m, 3), fs_design_hz=round(fs_d, 3), fs_ppm=round((fs_m / fs_d - 1) * 1e6, 2),
               timebase_caveat=CLOCK_TIMEBASE)
    if abs(fs_m / fs_d - 1) * 1e6 > clock.SOURCE_PPM["fpga"]:
        p.append("fS %+.1f ppm from the design" % ((fs_m / fs_d - 1) * 1e6))
    # ---- ALIGNMENT by the rests
    per = sum(e["dur"] for e in ents)
    starts = np.cumsum([0] + [e["dur"] for e in ents])[:-1]
    z = np.concatenate(([0], (L == 0).astype(np.int8), [0]))
    dz = np.diff(z)
    rs, re_ = np.nonzero(dz == 1)[0], np.nonzero(dz == -1)[0]
    inner = [(int(a), int(b - a)) for a, b in zip(rs, re_) if a > 0 and b < nfr]
    mrest = {int(starts[i]): e["dur"] for i, e in enumerate(ents) if e["rest"]}
    off, best = None, -1
    if inner:
        a, ln = inner[0]
        for ms, md in mrest.items():
            if md != ln:
                continue
            o = (ms - a) % per
            sc = sum(1 for x, l in inner if mrest.get((x + o) % per) == l)
            if sc > best:
                off, best = o, sc
    det["rests_seen"] = len(inner)
    if off is None or best != len(inner):
        p.append("no song offset places all %d captured rests on the table's rests (best %d)" % (len(inner), best))
        return dict(base, bursts=[dict(problems=p, **det)], verdict="FAIL")
    sf = (np.arange(nfr) + off) % per                       # each captured frame's song frame
    eix = np.searchsorted(starts, sf, side="right") - 1       # the entry playing
    wraps = np.nonzero(np.diff(sf) < 0)[0] + 1
    det.update(song_offset_frames=int(off), first_song_frame=int(sf[0]),
               wraps_at_s=[round(float(tf[w]) / sr, 4) for w in wraps], wrap_count=int(len(wraps)))
    # ---- BIT-EXACT: inc per frame, S_k = sum of incs before frame k, acc_k = A + S_k (mod 2^24)
    inc = np.array([e["inc"] for e in ents], np.int64)[eix]
    rest = np.array([e["rest"] for e in ents], bool)[eix]
    S = np.concatenate(([0], np.cumsum(inc)[:-1]))
    bit = lambda a: ((a + S) >> 23) & 1                       # 1: -AMP
    want_sign = None
    tone = ~rest
    obs = np.where(L > 0, 0, 1)
    # A from the edges: between frames k-1 and k (both tone) the observed bit changes iff acc crossed a
    # multiple of 2^23; A in [m 2^23 - S_k, m 2^23 - S_{k-1}) for that m -- intersect them all
    lo, hi = -(1 << 24), 1 << 24                # two periods of A: an interval never splits at the wrap
    ed_k = np.nonzero(tone[1:] & tone[:-1] & (obs[1:] != obs[:-1]))[0] + 1
    for k in ed_k.tolist():
        best_iv = None
        for m in range(int((lo + S[k - 1]) >> 23), int((hi + S[k]) >> 23) + 2):
            if ((m & 1) == 1) != (obs[k] == 1):
                continue                                      # crossing m 2^23 sets bit 23 to m's parity
            iv = (max(lo, (m << 23) - int(S[k])), min(hi, (m << 23) - int(S[k - 1])))
            if iv[0] < iv[1]:
                best_iv = iv
                break
        if best_iv is None:
            lo, hi = 1, 0
            break
        lo, hi = best_iv
    det["acc_start_interval"] = [int(lo), int(hi)]
    if lo >= hi:
        p.append("no accumulator start fits the square's edges: the tone is not the table's")
        mism = None
    else:
        A = (lo + hi) // 2
        pred = np.where(rest, 0, np.where(bit(A) == 1, -amp, amp))
        mm = np.nonzero((pred != L) | (pred != R))[0]
        mism = int(len(mm))
        det["bit_exact_mismatches"] = mism
        if mism:
            k = int(mm[0])
            p.append("%d frame(s) differ from the model (bit-exact), the first at %.4f s: song frame %d (entry %d) want %d got L %d R %d"
                     % (mism, tf[k] / sr, sf[k], eix[k], pred[k], L[k], R[k]))
    # ---- per tone entry: pitch by the edge fit (run_glue_song.pitch), every one wholly in the capture
    notes, worst_c, worst_beat_us, worst_wall_us = [], 0.0, 0.0, 0.0
    fpb = fs_d * 60.0 / M.BPM
    bnd = np.nonzero(np.diff(eix) != 0)[0] + 1
    segs = list(zip(np.concatenate(([0], bnd)).tolist(), np.concatenate((bnd, [nfr])).tolist()))
    for s0, s1 in segs[1:-1]:                                 # whole entries only
        e = ents[int(eix[s0])]
        if e["rest"]:
            continue
        lv = L[s0:s1]
        s = np.sign(lv)
        edg = np.flatnonzero(s[1:] != s[:-1]) + 1
        if len(edg) < 3:
            p.append("entry %d (%s at %.3f s): %d edges" % (eix[s0], e.get("note"), tf[s0] / sr, len(edg)))
            continue
        half = np.polyfit(np.arange(len(edg)), edg.astype(float), 1)[0]
        f = fs_d / (2 * half)
        c = 1200 * np.log2(f / e["f"]) if e.get("f") else None
        b_err = ((e["frame0"] if "frame0" in e else int(starts[eix[s0]])) - e["beat0"] * fpb) / fs_d * 1e6 if "beat0" in e else None
        notes.append(dict(entry=int(eix[s0]), note=e.get("note"), t_s=round(float(tf[s0]) / sr, 4), frames=int(s1 - s0),
                          f_hz=round(float(f), 3), cents=None if c is None else round(float(c), 3)))
        if c is None or abs(c) > MELODY_CENTS:
            p.append("entry %d (%s at %.3f s): %s cents from the note (tol %g)" % (eix[s0], e.get("note"), tf[s0] / sr,
                                                                                None if c is None else round(float(c), 2), MELODY_CENTS))
        else:
            worst_c = max(worst_c, abs(float(c)))
        if b_err is not None:
            worst_beat_us = max(worst_beat_us, abs(b_err))
    # wire time of each pass's song frame 0 (extrapolated at the measured fS) vs every onset's wire time
    t0p = tf[0] / sr - sf[0] / fs_m
    for s0, s1 in segs[1:]:
        e = ents[int(eix[s0])]
        if e["rest"] or "beat0" not in e:
            continue
        pas = (int(s0) + off) // per
        beat_t = t0p + pas * per / fs_m + e["beat0"] * 60.0 / M.BPM * fs_d / fs_m
        worst_wall_us = max(worst_wall_us, abs(float(tf[s0]) / sr - beat_t) * 1e6)
    bound_us = 0.5 * FR / CHIP_HZ * 1e6 + 1e-6
    det.update(notes_judged=len(notes), worst_cents=round(worst_c, 4), notes=notes,
               table_vs_beat_worst_us=round(worst_beat_us, 3), table_vs_beat_bound_us=round(bound_us, 3),
               onset_wall_vs_beat_grid_worst_us=round(worst_wall_us, 3))
    if worst_beat_us > bound_us:
        p.append("a note's table frame is %.2f us off its beat (> half a frame)" % worst_beat_us)
    if worst_wall_us > bound_us + 2 * 1e6 / sr:
        p.append("an onset is %.2f us off the beat grid on the wire (> half a frame + 2 samples)" % worst_wall_us)
    # ---- THE LIGHT
    sr2, edd, n2 = read_dsl_cached(cap, [prb[pins["DMX"]]])
    e, l0 = edd[prb[pins["DMX"]]]
    ee = np.asarray(e, np.int64)
    w = np.diff(ee[(ee >= a0) & (ee <= b0)])
    det["raw_short_pulses"]["DMX"] = int((w <= 2).sum())
    if gl:
        e, ndg = deglitch(e, gl + 1)
        det["dmx_glitches_dropped"] = ndg
    dec = dmx_frames(e, l0, a0, b0, n2, sr)
    pd, dd = dmx_check(sr, dec, None, period_cyc=M.PERIOD)
    p += ["DMX: " + x for x in pd]
    fr = [f for f in dec["frames"] if not f["cut"]]
    brk_us = [f["break_us"] for f in fr]
    mab_us = [f["mab_us"] for f in fr if f["mab_us"] is not None]
    q_us = 2e6 / sr
    dd.update(break_us_design=M.BREAK / CHIP_HZ * 1e6, mab_us_design=M.MAB / CHIP_HZ * 1e6)
    if brk_us and max(abs(x - M.BREAK / CHIP_HZ * 1e6) for x in brk_us) > q_us:
        p.append("DMX: BREAK %s us, the design's %.1f (+- 2 samples)" % ([min(brk_us), max(brk_us)], M.BREAK / CHIP_HZ * 1e6))
    if mab_us and max(abs(x - M.MAB / CHIP_HZ * 1e6) for x in mab_us) > q_us:
        p.append("DMX: MAB %s us, the design's %.1f (+- 2 samples)" % ([min(mab_us), max(mab_us)], M.MAB / CHIP_HZ * 1e6))
    names = list(BP.GLUE_LIGHTS)
    scene_of = {tuple(sc[:7]): i for i, sc in enumerate(scenes)}
    got, ftime = [], []
    for j, f in enumerate(fr):
        s = f["slots"]
        if len(s) != AV_NSLOT or s[0] != 0 or any(s[8:]):
            p.append("DMX frame at %.4f s: %d slots, start %s, slots 8-40 %s" % (f["brk"] / sr, len(s), s[:1].hex(), "0" if not any(s[8:]) else "NOT 0"))
            got.append(None)
        else:
            sc = scene_of.get(tuple(s[1:8]))
            if sc is None:
                p.append("DMX frame at %.4f s: channels %s are no scene of the table" % (f["brk"] / sr, list(s[1:8])))
            got.append(sc)
        ftime.append(f["brk"])
    ftime = np.array(ftime, np.int64)
    # the I2S frame on the wire at each DMX frame's start code (slot 0 = BREAK + MAB after the break)
    slot0 = ftime + int(round((M.BREAK + M.MAB) / CHIP_HZ * sr))
    fi = np.clip(np.searchsorted(tf, slot0, side="right") - 1, 0, nfr - 1)
    escene = np.array([e["scene"] for e in ents], np.int64)
    good_c = []
    for c in range(-MELODY_LAT_RANGE, MELODY_LAT_RANGE + 1):
        k = fi + c
        ok = (k >= 0) & (k < nfr)
        wsc = escene[eix[np.clip(k, 0, nfr - 1)]]
        if all((g is None) or (not o) or g == x for g, o, x in zip(got, ok.tolist(), wsc.tolist())):
            good_c.append(c)
    dd["latch_offset_frames_ok"] = [min(good_c), max(good_c)] if good_c else None
    if not good_c:
        # the best offset, for the report
        def nbad(c):
            k = np.clip(fi + c, 0, nfr - 1)
            return sum(1 for g, x in zip(got, escene[eix[k]].tolist()) if g is not None and g != x)
        cb = min(range(-MELODY_LAT_RANGE, MELODY_LAT_RANGE + 1, 4), key=nbad)
        p.append("no constant latch offset makes every DMX frame's scene the playing entry's (best %+d frames: %d wrong)" % (cb, nbad(cb)))
    # light changes: wire time of the first frame with the new scene (end of slot 7) after its entry's start
    slot_s = M.SLOT / CHIP_HZ
    # (2026-12-22, Nathan's ruling: "yes rule it to include the measured glue delay yes the honest fix") the
    # window = one loop + the glue's measured pipeline delay (AvMelody.GLUE_DELAY_FRAMES = 11 I2S frames,
    # constant over all 16,942 frames of take 1) + 8 slots = 2.581 ms (bench_progs.AvMelody.light_window_cycles;
    # run_glue_song.LIGHT_MS is the same). The old one (one loop + BREAK + MAB + 8 slots, 2.465 ms) omitted the
    # delay: 8 of 113 changes, all into black, at 2.483-2.566 ms. And the delay itself must hold: the capture's
    # constant latch offset must admit -GLUE_DELAY_FRAMES
    lightms = M.light_window_cycles() / CHIP_HZ * 1e3
    if good_c and not good_c[0] <= -M.GLUE_DELAY_FRAMES <= good_c[-1]:
        p.append("the latch offset %s frames does not admit the glue's measured delay (-%d frames)" % ([good_c[0], good_c[-1]], M.GLUE_DELAY_FRAMES))
    delays = []
    for j in range(1, len(got)):
        if got[j] is None or got[j - 1] is None or got[j] == got[j - 1]:
            continue
        # the entry start: the latched frame (the latch offset's middle), back to the start of its entry,
        # and further back over entries of the same scene (the light changed at the first)
        cm = (good_c[0] + good_c[-1]) // 2 if good_c else 0
        kk = int(np.clip(fi[j] + cm, 0, nfr - 1))
        ei = int(eix[kk])
        k = kk - int(sf[kk] - starts[ei])
        while escene[(ei - 1) % len(ents)] == got[j] and k > 0:
            ei = (ei - 1) % len(ents)
            k -= ents[ei]["dur"]
        k = max(k, 0)
        seen = ftime[j] / sr + (M.BREAK + M.MAB) / CHIP_HZ + 8 * slot_s
        d_ms = (seen - tf[k] / sr) * 1e3
        delays.append(d_ms)
        if not 0 <= d_ms <= lightms:
            p.append("light %s (DMX frame at %.4f s) seen %.3f ms after its entry's start (window 0..%.3f)"
                     % (names[got[j]] if got[j] < len(names) else got[j], ftime[j] / sr, d_ms, lightms))
    dd.update(glue_delay_frames=M.GLUE_DELAY_FRAMES,
              light_window_basis="one loop + GLUE_DELAY_FRAMES x 1248 + 8 slots (Nathan's ruling 2026-12-22)")
    dd.update(light_changes=len(delays), delay_ms=[round(min(delays), 3), round(float(np.mean(delays)), 3), round(max(delays), 3)] if delays else None,
              delay_window_ms=round(lightms, 3), frames_judged=len(got))
    det["dmx"] = dd
    out = dict(t_ms=round(a0 / sr * 1e3, 3), problems=p, **det)
    if not quiet:
        print("  av_melody: %d frames, fS %.3f Hz (%+.2f ppm), offset %d, wraps %s, bit-exact mismatches %s, %d notes "
              "worst %.4f c; DMX %d frames, %d light changes, delay %s ms, BREAK %s MAB %s, latch ok %s; raw short %s; problems %s"
              % (nfr, fs_m, det["fs_ppm"], off, det["wraps_at_s"], mism, len(notes), worst_c, len(got), len(delays),
                 dd.get("delay_ms"), dd.get("break_us"), dd.get("mab_us"), dd.get("latch_offset_frames_ok"), det["raw_short_pulses"], p[:4] or "none"))
    return dict(base, bursts=[out], verdict="PASS" if not p else "FAIL")


# ------------------------------------------------------------------ (12-22) ONE STREAM, MANY RUNS (a take)
#: a take (<video>\take_*.ps1): ONE DSView stream over several `bench.py run`s, one record each.
#: THE SEGMENTATION: the program's activity (its edge judge's pins, or an AV step's I2S words) split
#: where nothing moves for TAKE_GAP_S (between two runs the host reloads the chip: ~0.7 s of silence);
#: each segment placed on the PC clock by the .dsl's `trigger time` (DSView's capture start, epoch ms,
#: the same PC clock as a record's `when`) and given to the record whose window [when_k, when_k+1)
#: holds its start. Each record must get exactly one segment and each segment one record; a segment
#: must start within TAKE_START_MAX_S after its record's `when` (bench.py stamps `when` before the
#: image upload) unless the capture opened inside it, and last no longer than the record's
#: loop_ran_s + TAKE_DUR_TOL_S (and, unless cut by the capture's start or end, no shorter than
#: loop_ran_s - TAKE_DUR_TOL_S). Anything else: refused, nothing written.
TAKE_GAP_S = 0.2
TAKE_START_MAX_S = 2.5
TAKE_DUR_TOL_S = 0.25
#: DSView's trigger time and bench.py's `when` are the same PC clock; this much skew is allowed
TAKE_SKEW_S = 0.25
TAKE_METHOD = ("one stream, many runs: the program's activity split at %g s of silence; each segment placed on "
               "the PC clock by the .dsl's trigger time and matched to the record whose [when, next when) holds "
               "its start (start <= when + %g s; duration within loop_ran_s + %g s) -- capture_judge.cmd_take"
               % (TAKE_GAP_S, TAKE_START_MAX_S, TAKE_DUR_TOL_S))

_DSL_CACHE = {}


def read_dsl_cached(path, probes):
    st = os.stat(path)
    key = (os.path.abspath(path), st.st_size, st.st_mtime_ns, tuple(sorted(probes)))   # a rewritten file is a new key
    if key not in _DSL_CACHE:
        _DSL_CACHE[key] = read_dsl(path, sorted(probes))
    return _DSL_CACHE[key]


def window_edges(ed, a0, b0):
    """the edges in [a0, b0] with each probe's level at sample 0 re-based (level(): l0 + edges <= idx)"""
    out = {}
    for pr, (e, l0) in ed.items():
        i, j = int(np.searchsorted(e, a0, side="left")), int(np.searchsorted(e, b0, side="right"))
        out[pr] = (e[i:j], (l0 + i) & 1)
    return out


def _when_epoch(when):
    return time.mktime(time.strptime(when, "%Y-%m-%dT%H:%M:%S"))


def take_segments(cap, cfg, pmap):
    """the program's activity spans in the stream: [(a0, b0)] samples"""
    if is_av(cfg):
        sr, n, segs = av_activity(cap, cfg, pmap)
        return sr, n, segs
    gap_s, _fn = EDGE_SPECS[cfg["program"]]
    sr, ed, n = read_dsl_cached(cap, list(pmap))
    return sr, n, bursts(sr, ed, max(gap_s, TAKE_GAP_S))


def match_take(cap, recs, segs, sr, n):
    """segments -> records (TAKE_METHOD). -> ([(record index, (a0, b0), take dict)], problems)"""
    h = dsl_header(zipfile.ZipFile(cap))
    if h.get("trigger_ms") is None:
        return [], ["the capture has no trigger time: a take cannot be placed on the PC clock"]
    t0 = h["trigger_ms"] / 1e3
    whens = [_when_epoch(r["when"]) for r in recs]
    if whens != sorted(whens):
        return [], ["the records are not in time order: %s" % [r["when"] for r in recs]]
    p, out, used = [], [], {}
    for a0, b0 in segs:
        ts, te = t0 + a0 / sr, t0 + b0 / sr
        cands = [i for i, w in enumerate(whens) if w <= ts + TAKE_SKEW_S]   # `when` is floored to the second
        k = cands[-1] if cands else None
        if k is None:
            p.append("activity at %.3f-%.3f s of the stream (%s) precedes every record" % (a0 / sr, b0 / sr, time.strftime("%H:%M:%S", time.localtime(ts))))
            continue
        if k in used:
            p.append("two activity segments for %s (%.3f s and %.3f s)" % (recs[k]["program"], used[k][0] / sr, a0 / sr))
            continue
        cut0, cut1 = a0 < 0.01 * sr, n - b0 < 0.01 * sr
        dur, lr = (b0 - a0) / sr, float(recs[k].get("loop_ran_s") or recs[k].get("seconds") or 0)
        after = ts - whens[k]
        if not cut0 and not -TAKE_SKEW_S <= after <= TAKE_START_MAX_S:
            p.append("%s: its segment starts %.2f s after its `when`, want 0..%g" % (recs[k]["program"], after, TAKE_START_MAX_S))
        if dur > lr + TAKE_DUR_TOL_S or (not (cut0 or cut1) and dur < lr - TAKE_DUR_TOL_S):
            p.append("%s: its segment lasts %.3f s, the run's loop_ran_s %.2f (+- %g)" % (recs[k]["program"], dur, lr, TAKE_DUR_TOL_S))
        used[k] = (a0, b0)
        out.append((k, (a0, b0), dict(method=TAKE_METHOD, index=k, of=len(recs), records=[r["program"] for r in recs],
                                      segment_s=[round(a0 / sr, 4), round(b0 / sr, 4)], duration_s=round(dur, 4),
                                      loop_ran_s=lr, start_after_when_s=round(after, 3),
                                      capture_start=time.strftime("%Y-%m-%dT%H:%M:%S", time.localtime(t0)) + ".%03d" % (h["trigger_ms"] % 1000),
                                      cut_by_capture_start=cut0, cut_by_capture_end=cut1)))
    for k, r in enumerate(recs):
        if k not in used:
            p.append("%s (when %s): no activity segment in the stream" % (r["program"], r["when"]))
    return sorted(out), p


def cmd_take(a):
    """a take: ONE stream, MANY records (TAKE_METHOD). Every record's own config (at the record's
    table), its segment judged, the result attached by `attach` with the take's placement"""
    cap = os.path.abspath(a.capture)
    recs = [json.load(open(f, encoding="utf-8")) for f in a.records]
    roots = {repo_root(f) for f in a.records}
    if len(roots) != 1:
        raise SystemExit("the take's records sit in more than one worktree: %s" % sorted(roots))
    root = roots.pop()
    if not in_repo(cap, root):
        raise SystemExit("the capture must sit in the records' worktree (%s): copy it to fpga/bench/switchboard/captures/" % root)
    cfgs = []
    for f, rec in zip(a.records, recs):
        cfg, cnote = record_cfg(rec, root=root)
        if cnote:
            raise SystemExit("%s: %s" % (f, cnote))
        cfgs.append(cfg)
    pmaps = [parse_probes(a.probes) or default_probes(c) for c in cfgs]
    if any(pm != pmaps[0] for pm in pmaps):
        raise SystemExit("the records route different pins (probe maps %s): not one take" % pmaps)
    sr, n, segs = take_segments(cap, cfgs[0], pmaps[0])
    match, p = match_take(cap, recs, segs, sr, n)
    print("take %s: %d records, %d activity segments" % (rel(cap, root), len(recs), len(segs)))
    for k, (a0, b0), tk in match:
        print("  %-16s segment %.3f-%.3f s (%.3f s; loop_ran_s %.2f), %.2f s after `when`"
              % (recs[k]["program"], a0 / sr, b0 / sr, tk["duration_s"], tk["loop_ran_s"], tk["start_after_when_s"]))
    if p:
        for x in p:
            print("  *** " + x)
        raise SystemExit("the take does not match its records: nothing written")
    rc = 0
    for k, (a0, b0), tk in match:
        r = judge_capture(cap, cfgs[k], pmaps[k], window=(a0, b0))
        r["take"] = tk
        print(summary(r, cfgs[k]["program"]))
        for bb in r["bursts"]:
            for x in bb["problems"][:3]:
                print("    problem: " + x)
        if a.dry:
            continue
        note = (a.note or "judged as one run of a take") + " (segment %d of %d)" % (k + 1, len(recs))
        extra = [t.split("=", 1)[1] for t in (a.note_for or []) if t.split("=", 1)[0] == recs[k]["program"]]
        if extra:
            note += ". " + " ".join(extra)
        attach(recs[k], cap, r, note=note, replace=a.replace_capture, root=root)
        write_json(a.records[k], recs[k])
        print("  record %s: verdict %s (chip %s + capture %s)" % (rel(a.records[k], root), recs[k]["verdict"],
                                                                 recs[k]["chip_verdict"], recs[k]["capture_verdict"]))
        rc |= r["verdict"] != "PASS"
    return rc


# ------------------------------------------------------------------ one capture
def default_probes(cfg):
    """probe k = the k-th routed (non-OFF) board pin, in board-pin order (PROBE_MAPS: a program's own)"""
    if cfg.get("program") in PROBE_MAPS:
        return dict(PROBE_MAPS[cfg["program"]])
    pins = [i for i, (m, _p) in enumerate(cfg["table"]) if m != "OFF"]
    return {k: pin for k, pin in enumerate(pins)}


def judge_capture(cap, cfg, probes=None, quiet=False, window=None):
    """`window` (a0, b0) samples: judge only that span (one run of a take: cmd_take)"""
    prog = cfg["program"]
    pmap = probes or default_probes(cfg)
    if not probes and prog in RX_PROBES:
        rpr, rslot = RX_PROBES[prog]
        if dsl_header(zipfile.ZipFile(cap))["nprobe"] > rpr and rpr not in pmap and rslot not in pmap.values():
            pmap = dict(pmap)
            pmap[rpr] = rslot
            cfg = dict(cfg, _rx_probe=rpr)
    if prog not in SPECS and prog not in EDGE_SPECS and prog != "clockout" and not is_av(cfg) and not is_melody(cfg):
        h = dsl_header(zipfile.ZipFile(cap))
        return dict(samplerate_hz=h["sr"], samples=h["total"], probes={str(k): v for k, v in pmap.items()},
                    bursts=[], verdict=NO_JUDGE, note=NO_JUDGE_NOTE % prog)
    cwd = os.getcwd()
    cap = os.path.abspath(cap)      # (12-17) before the chdir: a cwd-relative capture path broke here
    os.chdir(os.path.join(ROOT, "test"))            # the runners' imports are test/-relative
    try:
        if prog == "clockout":
            return judge_clockout(cap, cfg, pmap, quiet)
        if is_av(cfg):
            return judge_av(cap, cfg, pmap, quiet, window)
        if is_melody(cfg):
            return judge_melody(cap, cfg, pmap, quiet, window)
        if window is not None:
            sr, ed, n = read_dsl_cached(cap, list(pmap))
            ed = window_edges(ed, *window)
        else:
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
    if prog in WHOLE:
        # (12-22) the evidence spans bursts: a check over all of them votes too
        wp, wd = WHOLE[prog](out, cfg)
        r["whole"] = dict(wd, problems=wp)
        if wp:
            r["verdict"] = "FAIL"
        if not quiet:
            print("  whole capture: %s problems %s" % (wd, wp or "none"))
    if window is not None:
        r["window_samples"] = [int(window[0]), int(window[1])]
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
    """VERDICT_RULE: the chip's verdict and the capture's (NO-JUDGE does not vote). (12-22) A record whose
    program needs its capture (`capture_required`, bench.CAPTURE_REQUIRED) stays PENDING-CAPTURE on a chip
    PASS until a JUDGED capture votes"""
    chip = rec.get("chip_verdict", rec.get("verdict"))
    cap = rec.get("capture") if isinstance(rec.get("capture"), dict) else None
    votes = [cap["verdict"]] if cap and cap.get("verdict") in ("PASS", "FAIL") else []
    if chip not in ("PASS", "FAIL"):
        return chip
    if rec.get("capture_required") and chip == "PASS" and not votes:
        return PENDING
    return "PASS" if chip == "PASS" and all(v == "PASS" for v in votes) else "FAIL"


def attach(rec, cap, r, note=None, replace=False, old_judge_commit=None, dsview_file=None, root=None):
    """the capture's result into the run record: `capture`, `chip_verdict`, `capture_verdict`, the
    top `verdict` by VERDICT_RULE; whatever it replaces (an earlier capture section, a verdict that
    changes) goes to `history` first. `root`: the record's worktree (repo_root; default this one) --
    the capture's path is relative to it. -> the record (changed in place)"""
    root = root or ROOT
    now = time.strftime("%Y-%m-%dT%H:%M:%S")
    sec = dict(file=rel(cap, root), sha256=sha256(cap), judged=now, judge=judge_identity(), **r)
    if root != ROOT:
        sec["judged_from"] = "this record's worktree is %s; the judge ran from %s (its commit: judge.commit)" % (
            os.path.basename(root), os.path.basename(ROOT))
    if note:
        sec["note"] = note
    old = rec.get("capture") if isinstance(rec.get("capture"), dict) else None
    if old and old.get("sha256") != sec["sha256"] and not replace:
        raise SystemExit("the record already holds capture %s (sha256 %s...); this is %s (%s...): a run "
                         "has ONE capture -- pass --replace-capture to replace the link (it goes to history)"
                         % (old.get("file"), old.get("sha256", "")[:8], sec["file"], sec["sha256"][:8]))
    if dsview_file or (old and old.get("file") and not os.path.exists(os.path.join(root, old["file"]))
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


def record_cfg(rec, cfg_path=None, root=None):
    """the program's config, at THE RECORD'S table (what was routed when it ran) and data. `root`: the
    record's worktree (its `config` is relative to it)"""
    path = cfg_path or os.path.join(root or ROOT, rec["config"])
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
    cfg["_config_path"] = path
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
    if not cap or not os.path.exists(os.path.join(repo_root(a.record), cap) if not os.path.isabs(cap) else cap):
        raise SystemExit("no capture: the record links %r (a DSView name?) -- give --capture <repo .dsl>" % cap)
    root = repo_root(a.record)
    cap = cap if os.path.isabs(cap) else os.path.join(root, cap)
    if not in_repo(cap, root):
        raise SystemExit("the capture must sit in the record's worktree (fpga/bench/switchboard/captures/)")
    cfg, cnote = record_cfg(rec, root=root)
    _uart_args(a, cfg)
    print("re-judge %s: capture %s, program %s%s" % (rel(a.record), rel(cap), cfg["program"],
                                                     "" if not cnote else " (%s)" % cnote))
    r = judge_capture(cap, cfg, parse_probes(a.probes))
    print(summary(r, cfg["program"]))
    before = (rec.get("verdict"), rec.get("capture_verdict"))
    note = a.note or "re-judged by capture_judge.py rejudge"
    if cnote:
        note += "; " + cnote
    attach(rec, cap, r, note=note, replace=a.replace_capture, old_judge_commit=a.old_judge_commit, root=root)
    write_json(a.record, rec)
    print("  record %s: verdict %s -> %s, capture_verdict %s -> %s (chip %s)"
          % (rel(a.record, root), before[0], rec["verdict"], before[1], rec["capture_verdict"], rec["chip_verdict"]))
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


# ------------------------------------------------------------------ (12-22) a record's missing bitstream hash
STARTUP_HIGH = "End of startup status: HIGH"          # bench.STARTUP_HIGH (Vivado's DONE-high line)


def _sha256_lf(path):
    """bench.sha256_text: a text file's sha256 over LF line ends"""
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read().replace(b"\r\n", b"\n")).hexdigest()


def backfill_bitstream(rec, rec_path, bit, expect_sha, log_dirs=()):
    """(12-22) a run whose --bit was a path that did not exist in ITS worktree (a2/av-demo's runs named
    fpga/build/... relative; the bitstream lives in a2/bench's) has bitstream_sha256 / _bytes null, but
    its program_log names the file the board WAS configured with. Filled only if ALL hold: the load log
    is found and its sha256 (LF, bench.sha256_text) is the record's program_log.sha256; its LAST
    'PE_PROGRAM: bitstream' line names `bit` (same absolute file), at `bit`'s size, built at `bit`'s
    mtime; it shows an xc7a100t and Vivado's DONE-high; sha256(bit) == expect_sha. The old values and
    the evidence go to `history`. -> (record, problems); nothing changes on a problem"""
    p = []
    if rec.get("bitstream_sha256") is not None or rec.get("bitstream_bytes") is not None:
        return rec, ["bitstream_sha256 / _bytes already set (%s / %s): nothing to backfill"
                     % (rec.get("bitstream_sha256"), rec.get("bitstream_bytes"))]
    pl = rec.get("program_log") or {}
    if not pl.get("file") or not pl.get("sha256"):
        return rec, ["the record has no program_log file / sha256"]
    root = repo_root(rec_path)
    cands = [os.path.join(root, pl["file"]), os.path.join(os.path.dirname(os.path.abspath(rec_path)), os.path.basename(pl["file"]))]
    cands += [os.path.join(d, os.path.basename(pl["file"])) for d in log_dirs]
    hit = [c for c in cands if os.path.isfile(c) and _sha256_lf(c) == pl["sha256"]]
    if not hit:
        return rec, ["no load log %s with sha256 %s... among %s" % (pl["file"], pl["sha256"][:12], cands)]
    log = hit[0]
    lines = open(log, encoding="utf-8", errors="replace").read().splitlines()
    bl = [l.strip() for l in lines if l.startswith("PE_PROGRAM: bitstream")]
    m = re.match(r"PE_PROGRAM: bitstream (.+?) \((\d+) bytes, built ([\d-]+ [\d:]+)\)", bl[-1]) if bl else None
    if not m:
        return rec, ["the load log has no parsable 'PE_PROGRAM: bitstream' line"]
    if bl[-1] != pl.get("bitstream_line"):
        p.append("the log's bitstream line is not the record's program_log.bitstream_line")
    named = os.path.normcase(os.path.normpath(m.group(1)))
    if named != os.path.normcase(os.path.normpath(os.path.abspath(bit))):
        p.append("the log names %s, not %s" % (m.group(1), bit))
    if not os.path.isfile(bit):
        return rec, p + ["%s not found" % bit]
    size = os.path.getsize(bit)
    built = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(os.path.getmtime(bit)))
    if int(m.group(2)) != size:
        p.append("the log's %s bytes != the file's %d" % (m.group(2), size))
    if m.group(3) != built:
        p.append("the log's build time %s != the file's mtime %s (a rebuilt file?)" % (m.group(3), built))
    if not any("PE_PROGRAM: device" in l and "xc7a100t" in l for l in lines):
        p.append("the log shows no xc7a100t device line")
    if not any(STARTUP_HIGH in l for l in lines):
        p.append("the log has no '%s' line" % STARTUP_HIGH)
    got = sha256(bit)
    if got != expect_sha:
        p.append("sha256(%s) = %s, expected %s" % (bit, got, expect_sha))
    if p:
        return rec, p
    now = time.strftime("%Y-%m-%dT%H:%M:%S")
    rec.setdefault("history", []).append(dict(
        replaced=now, fields=dict(bitstream_sha256=None, bitstream_bytes=None),
        note="backfilled by capture_judge.py backfill-bitstream: the run's --bit was the relative %s, absent from its "
             "worktree, so bench.py stored nulls; its load log names the file the board was configured with"
             % rec.get("bitstream"),
        evidence=dict(load_log=rel(log, repo_root(log)), load_log_worktree=os.path.basename(repo_root(log)),
                      load_log_sha256_lf=pl["sha256"], bitstream_line=bl[-1], bitstream_file=m.group(1),
                      bytes=size, built=built, sha256=got, device_and_done_high=True)))
    rec["bitstream_sha256"], rec["bitstream_bytes"] = got, size
    return rec, []


def cmd_backfill_bitstream(a):
    rc = 0
    for f in a.records:
        rec = json.load(open(f, encoding="utf-8"))
        rec, p = backfill_bitstream(rec, f, a.bit, a.expect_sha256, a.log_dir or ())
        if p:
            rc = 1
            print("BACKFILL %s: REFUSED -- %s" % (f, "; ".join(p)))
            continue
        if not a.dry:
            write_json(f, rec)
        print("BACKFILL %s: bitstream_sha256 %s..., %d bytes%s" % (f, rec["bitstream_sha256"][:12], rec["bitstream_bytes"],
                                                                 " (dry: not written)" if a.dry else ""))
    return rc


def _selftest_backfill(tmp):
    """the backfill: a record with null bitstream fields + its load log -> filled, history kept; refused:
    a wrong expected sha, a log naming another size, a log whose sha is not the record's, a 2nd fill"""
    bit = os.path.join(tmp, "pa100t_bench.bit")
    with open(bit, "wb") as fh:
        fh.write(b"\x00\x09bitstream" * 100)
    built = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(os.path.getmtime(bit)))

    def mk(size, tag):
        log = os.path.join(tmp, "prog_%s.out" % tag)
        line = "PE_PROGRAM: bitstream %s (%d bytes, built %s)" % (os.path.abspath(bit).replace(os.sep, "/"), size, built)
        with open(log, "w", newline="\r\n") as fh:
            fh.write("x\n%s\nPE_PROGRAM: device xc7a100t_0 part xc7a100t IDCODE 0x13631093\nINFO: [Labtools 27-3164] %s\n"
                     % (line, STARTUP_HIGH))
        rec = dict(program="x", bitstream="fpga/build/pa100t_bench/pa100t_bench.bit", bitstream_sha256=None, bitstream_bytes=None,
                   program_log=dict(file=os.path.basename(log), sha256=_sha256_lf(log), bitstream_line=line))
        return rec
    good = sha256(bit)
    rp = os.path.join(tmp, "rec.json")
    rec, p = backfill_bitstream(mk(os.path.getsize(bit), "ok"), rp, bit, good, (tmp,))
    assert not p and rec["bitstream_sha256"] == good and rec["history"][-1]["fields"]["bitstream_sha256"] is None, p
    again, p2 = backfill_bitstream(rec, rp, bit, good, (tmp,))
    assert p2 and "already set" in p2[0], p2
    for case, r0, sha in (("wrong expected sha", mk(os.path.getsize(bit), "a"), "0" * 64),
                          ("log names another size", mk(os.path.getsize(bit) + 1, "b"), good),
                          ("log sha not the record's", dict(mk(os.path.getsize(bit), "c"),
                                                            program_log=dict(file="prog_c.out", sha256="f" * 64)), good)):
        r1, p3 = backfill_bitstream(r0, rp, bit, sha, (tmp,))
        assert p3 and r1["bitstream_sha256"] is None, (case, p3)
        print("  backfill must-fire %s: REFUSED (%s)" % (case, p3[0][:70]))
    print("  backfill: filled from the load log (history kept), a 2nd fill refused: ok")


# ------------------------------------------------------------------ selftest
def write_dsl(path, sr, chans, total, trigger_ms=0, blk=1 << 24):
    """a DSView-shaped .dsl from edge lists: chans = [(edges (sample of the first new level), level
    at sample 0)]; blocks of 2^24 samples (total rounded up to whole bytes), LSB first"""
    total = (total + 7) // 8 * 8
    blk = (int(blk) + 7) // 8 * 8                # (12-22) a test may cut small blocks: every boundary exercised
    nblk = (total + blk - 1) // blk
    rate = "%g MHz" % (sr / 1e6) if sr >= 1e6 else "%g kHz" % (sr / 1e3)
    hdr = ("[version]\nversion = 3\n[header]\ndriver = DSLogic\ndevice mode = 0\ncapturefile = data\n"
           "total samples = %d\ntotal probes = %d\ntotal blocks = %d\nsamplerate = %s\ntrigger time = %d\n"
           "trigger pos = 0\n" % (total, len(chans), nblk, rate, trigger_ms) + "".join("probe%d = %d\n" % (k, k) for k in range(len(chans))))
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


def _ps2_lines(sr, nframes, k0=0, mode="ok", bit_us=80.0, shift_us=0.0, idle_bits=5, skip=3, lead_s=0.0):
    """(12-25) ps2_device.py's two lines: CLK and DATA edges for frames k0.. of the sequence (part_judges.PS2_SEQ,
    PS2_BAD's parity wrong; mode badstop: PS2_STOPBAD's stop 0). Bit b of a frame starting at t: DATA set at
    t + bT + shift (shift 0: mid-high, a quarter bit after the rise), CLK low from t + (b + 1/4) T to t + (b + 3/4) T.
    The capture opens `skip` bits into frame k0 (its first frame cut). -> (CLK edges, l0), (DATA edges, l0), n"""
    import part_judges as PJ
    T = bit_us * 1e-6 * sr
    sh = shift_us * 1e-6 * sr
    t = lead_s * sr - skip * T
    cev, dev = [], []                         # (time, level after)
    for k in range(k0, k0 + nframes):
        j = k % len(PJ.PS2_SEQ)
        d = PJ.PS2_SEQ[j]
        par = (bin(d).count("1") + 1) % 2 ^ (1 if j == PJ.PS2_BAD else 0)
        stop = 0 if (mode == "badstop" and j == PJ.PS2_STOPBAD) else 1
        for b, v in enumerate([0] + [(d >> i) & 1 for i in range(8)] + [par, stop]):
            dev.append((t + b * T + sh, v))
            cev += [(t + (b + 0.25) * T, 0), (t + (b + 0.75) * T, 1)]
        dev.append((t + 11 * T + sh, 1))      # released: idle
        t += (11 + idle_bits) * T
    n = int(t + 0.002 * sr)

    def edges(ev):
        lv0 = 1
        for tt, v in ev:
            if tt < 0:
                lv0 = v
        e, cur = [], lv0
        for tt, v in ev:
            if tt >= 0 and v != cur:
                e.append(int(np.ceil(tt)))
                cur = v
        return np.array(e, np.int64), lv0
    return edges(cev), edges(dev), n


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
                                          ("uartrec", 3, 30, "break", 3, True),
                                          # (12-25) 230,400: PASS at +3 % gap 50; RED at gap 30 (the PC link's
                                          # margin) and when the line is 115,200 (a wrong asked baud)
                                          ("uartrx230", 3, 50, "ok", 3, True), ("uartrx230", 0, 30, "ok", 0, False),
                                          ("uartrx230", 0, 50, "badstop", 0, True)):
        sr = 10e6
        e, l0, n = _uart_line(sr, UART_PROG_BAUD.get(prog, UART_BAUD) * (1 + err / 100.0), 260, gap, k0=17, mode=mode)
        path = write_dsl(os.path.join(tmp, "%s.dsl" % prog), sr, [(e, l0)], n)
        cfg = dict(_cfg(prog), _uart=dict(err_pct=ask or 0, mode=mode if ask is not None else "ok"))
        r = judge_capture(path, cfg, quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok, (prog, err, gap, mode, ask, b["problems"])
        print("  %s line %+d %% gap %d %s (asked %s): %s, %s baud, %d frames%s"
              % (prog, err, gap, mode, ask, r["verdict"], b.get("baud_measured"), b["frames"],
                 "" if ok else " -- " + b["problems"][0]))
    # ---- (12-25) PS/2: the Pico's stream at 12.5 kHz from sequence frame 2 (a cut first frame), PASS; badstop as
    # the --fault, PASS; a 20 kHz clock, DATA changed 2 us after the rise, badstop with no fault flag: FAIL
    for name, kw, rec, ok, why in (("ok", dict(), {}, True, None),
                                   ("badstop", dict(mode="badstop"), dict(fault="badstop"), True, None),
                                   ("20 kHz", dict(bit_us=50.0), {}, False, "the clock"),
                                   ("DATA 2 us after the rise", dict(shift_us=-18.0), {}, False, "DATA edge"),
                                   ("badstop, no fault", dict(mode="badstop"), {}, False, "stop bits")):
        sr = 10e6
        (ec, lc), (ed_, ld), n = _ps2_lines(sr, 60, k0=2, **kw)
        path = write_dsl(os.path.join(tmp, "ps2.dsl"), sr, [(ec, lc), (ed_, ld)], n)
        r = judge_capture(path, dict(_cfg("ps2"), _record=rec) if rec else _cfg("ps2"), quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok and (ok or any(why in x for x in b["problems"])), (name, b["problems"])
        print("  ps2 %s: %s, %s Hz, %d frames%s" % (name, r["verdict"], b.get("clk_hz"), b.get("frames", 0),
                                                   "" if ok else " -- " + b["problems"][0]))
    # ---- SPI target: the Pico at 500 kHz (100 MHz capture), then 'fast' (2 MHz); (12-20) the 1 MHz
    # MISO-only witness and mode 1 (the last case: a mode-0 waveform judged as mode 1 must go RED)
    import bench_progs as BP
    # (12-22) READY: "high at the capture's opening + the run's release pulses after the last frame" passes
    # (12-21's captures); READY LOW at the first CS fall must go RED
    for prog, hz, mode, ok, rmode in (("spitgt", 500e3, 0, True, "rise"), ("spitgt", 2e6, 0, False, "rise"),
                                      ("spitgt_1m", 1e6, 0, True, "rise"), ("spitgt_1m", 2e6, 0, False, "rise"),
                                      ("spitgt_m1", 500e3, 1, True, "rise"), ("spitgt_m1", 500e3, 0, False, "rise"),
                                      # (12-24) the mode-1 1 MHz MISO-only witness: PASS at 1 MHz, RED at 2 MHz, RED on a mode-0 wave
                                      ("spitgt_m1_1m", 1e6, 1, True, "rise"), ("spitgt_m1_1m", 2e6, 1, False, "rise"),
                                      ("spitgt_m1_1m", 1e6, 0, False, "rise"),
                                      ("spitgt", 500e3, 0, True, "open_high_release"), ("spitgt", 500e3, 0, False, "low"),
                                      # (12-23) modes 2 / 3 PASS; the wrong CPOL (a mode-0 / mode-1 wave) and the
                                      # wrong CPHA (a mode-3 / mode-2 wave) judged as m2 / m3 must go RED
                                      ("spitgt_m2", 500e3, 2, True, "rise"), ("spitgt_m3", 500e3, 3, True, "rise"),
                                      ("spitgt_m2", 500e3, 0, False, "rise"), ("spitgt_m3", 500e3, 1, False, "rise"),
                                      ("spitgt_m2", 500e3, 3, False, "rise"), ("spitgt_m3", 500e3, 2, False, "rise")):
        S = BP.PROGRAMS[prog]
        sr = 100e6
        h = sr / hz / 2
        sck, mosi, cs, miso = [], [], [], []
        rdy, rl0 = {"rise": ([500], 0), "low": ([], 0),
                    "open_high_release": ([1000 + 100000 + S.N * 200000 + 2000 + d for d in (0, 3, 50, 52)], 1)}[rmode]
        t0 = 1000
        for k in range(S.N):
            f = t0 + 100000 + k * 200000
            mo, mi = (S.mosi()[2 * k] << 8) | S.mosi()[2 * k + 1], (S.miso()[2 * k] << 8) | S.miso()[2 * k + 1]
            cs += [f, f + 32 * h + 1000]
            lvm, lvi = 0, 0
            for j in range(16):
                bm, bi = (mo >> (15 - j)) & 1, (mi >> (15 - j)) & 1
                if mode % 2 == 0:   # CPHA 0: MOSI set at the previous change edge (bit 15 before CS)
                    tch = f - 200 if j == 0 else f + 500 + (2 * j - 1) * h
                else:               # mode 1: set at the bit's rise, sampled at its fall
                    tch = f + 500 + 2 * j * h
                if bm != lvm:
                    mosi.append(int(tch)); lvm = bm
                if bi != lvi:
                    miso.append(int(f + 30 if (j == 0 and mode % 2 == 0) else tch + 20)); lvi = bi
                sck += [int(f + 500 + 2 * j * h), int(f + 500 + (2 * j + 1) * h)]
            if lvm:
                mosi.append(int(f + 500 + 32 * h)); lvm = 0
            if lvi:
                miso.append(int(f + 500 + 32 * h + 20)); lvi = 0
        n = t0 + 100000 + S.N * 200000 + 5000
        if rmode == "open_high_release":          # the capture opens on the first CS fall (as 12-21's)
            sck, mosi, cs, miso = ([x - 1000 - 100000 + 10 for x in v] for v in (sck, mosi, cs, miso))
            rdy = [x - 1000 - 100000 + 10 for x in rdy]
            n -= 1000 + 100000 - 10
        path = write_dsl(os.path.join(tmp, "spi.dsl"), sr, [(sck, mode >> 1), (mosi, 0), (cs, 1), (miso, 0), (rdy, rl0)], n)
        r = judge_capture(path, _cfg(prog), quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok, (prog, hz, mode, rmode, b["problems"])
        if prog in ("spitgt_m2", "spitgt_m3") and not ok:
            # the reason: the wrong CPOL is MODE, the wrong CPHA is MARGIN
            why = "MODE" if (mode >> 1) != (S.MODE >> 1) else "MARGIN"
            assert any(x.startswith(why) for x in b["problems"]), (prog, mode, b["problems"])
            b["problems"] = [x for x in b["problems"] if x.startswith(why)] + b["problems"]
        print("  %s mode-%d wave SCK %.0f kHz, READY %s: %s, PICO_SPI_SCK %s%s" % (prog, mode, hz / 1e3, rmode, r["verdict"], b.get("PICO_SPI_SCK"),
                                                             "" if ok else " -- " + b["problems"][0]))
    # (12-23) THE REAL CAPTURES: 12-21's mode-0 and mode-1 runs judged as m2 / m3 go RED on MODE (SCK 0 at the CS
    # falls); the same captures with SCK INVERTED (mode 2 = mode 0's data timing on an inverted SCK, mode 3 =
    # mode 1's) PASS as m2 / m3 -- and still FAIL as the other one (the wrong CPHA: MARGIN)
    for real, ok_as in (("spitgt_2026-12-21_hwsb5_ok.dsl", "spitgt_m2"), ("spitgt_m1_2026-12-21_hwsb5_ok_rerun.dsl", "spitgt_m3")):
        path = os.path.join(CAPTURES, real)
        other = "spitgt_m3" if ok_as == "spitgt_m2" else "spitgt_m2"
        r = judge_capture(path, _cfg(ok_as), quiet=True)
        pr = [x for b in r["bursts"] for x in b["problems"]]
        assert r["verdict"] == "FAIL" and any(x.startswith("MODE") for x in pr), (real, pr)
        sr, ed, n = read_dsl(path, [0, 1, 2, 3, 4])
        e0, l0 = ed[0]
        inv = write_dsl(os.path.join(tmp, "spi_inv.dsl"), sr, [(e0, 1 - l0), ed[1], ed[2], ed[3], ed[4]], n)
        r2 = judge_capture(inv, _cfg(ok_as), quiet=True)
        b2 = r2["bursts"][0]
        assert r2["verdict"] == "PASS", (real, b2["problems"])
        r3 = judge_capture(inv, _cfg(other), quiet=True)
        pr3 = [x for b in r3["bursts"] for x in b["problems"]]
        assert r3["verdict"] == "FAIL" and any(x.startswith("MARGIN") for x in pr3), (real, other, pr3)
        print("  %s (REAL) as %s: FAIL -- %s; SCK inverted: PASS as %s (%s), FAIL as %s -- %s"
              % (real, ok_as, [x for x in pr if x.startswith("MODE")][0], ok_as, b2["spi_mode"], other,
                 [x for x in pr3 if x.startswith("MARGIN")][0]))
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


#: the synthetic flash's output delay after SCK falls, for the mode-3 self-test captures: a peer
#: timing, not a clock period
PEER_OUT_DELAY_S = 20e-9   # clock-ok: a peer output delay (20 ns), not a clock period


def _w25q_m3_capture(path, sr, data, park_high=True, phases=None, bad_read=False, gap_s=5e-3):
    """(12-22) a synthetic W25Q run at the chip's timing (d = 30 cycles = 500 ns; probes SCK, MOSI, CS, DO =
    the default map of the W25Q table): W25QDataM3's frames, SCK parked HIGH (or LOW: the mode-0 program)
    before each CS fall, MOSI changed at the fall, the part's DO 20 ns after the fall, a SHIFTIN frame ending
    SCK low, a pad's SCK fall 20 us after each phase (pads OFF), the phases gap_s apart"""
    import bench_progs as BP
    W = BP.W25QDataM3
    h = sr * 500e-9
    ch, lv = {k: [] for k in "SMCO"}, dict(S=0, M=0, C=1, O=0)

    def setl(c, t, v):
        if lv[c] != v:
            ch[c].append(int(round(t)))
            lv[c] = v

    def resp(op, n):
        r = {0x05: [0x00], 0x5A: list(W.SFDP_SIG), 0x03: list(data)}.get(op, [0] * n)[:n]
        if op == 0x03 and bad_read:
            r = r[:-1] + [r[-1] ^ 0x01]
        return r

    t = 1e-3 * sr
    for name, frames in W.wire_frames(data):
        if phases is not None and name not in phases:
            continue
        for out, n_in in frames:
            setl("S", t, 1 if park_high else 0)
            t += h
            setl("C", t, 0)
            t += h
            bo = [(b >> (7 - j)) & 1 for b in out for j in range(8)]
            bi = [(b >> (7 - j)) & 1 for b in resp(out[0], n_in) for j in range(8)]
            for k in range(len(bo) + len(bi)):
                setl("S", t, 0)
                if k < len(bo):
                    setl("M", t, bo[k])
                else:
                    setl("O", t + sr * PEER_OUT_DELAY_S, bi[k - len(bo)])
                t += h
                setl("S", t, 1)
                t += h
            if n_in:
                setl("S", t, 0)                 # a SHIFTIN's collect phase leaves SCK low
            setl("C", t, 1)
            setl("O", t + sr * PEER_OUT_DELAY_S, 0)
            t += h
        setl("S", t + sr * 20e-6, 0)            # the pads OFF after the phase: SCK pulled down
        t += gap_s * sr
    return write_dsl(path, sr, [(ch["S"], 0), (ch["M"], 0), (ch["C"], 1), (ch["O"], 0)], int(t + sr * 1e-3))


def _b3b_capture(path, fault=None, sr=100e6):
    """(12-23) a synthetic b3b run at the chip's timing (bench_progs.B3bBench; probes as PROBE_MAPS["b3b"]):
    the release at 1 ms; lane 1's CS high 2 cycles after it then frames of 24 SCLK pulses (d 30) every 1,560
    cycles; lane 3's UART from the release (its first start bit hidden under the pull-down); the Pico's 6
    MISO-only transactions at 1 MHz (MISO 100 ns after each SCK fall) and its 64 UART frames. fault: "miso"
    (a MISO bit flipped), "utx" (a UART-tx byte changed), "sclk" (lane 1's d 20), "urx" (a frame missing)"""
    import bench_progs as BP
    B = BP.B3bBench
    c = sr / CHIP_HZ
    t0 = 1e-3 * sr
    ch = {k: [] for k in ("SCK", "URX", "CS", "MISO", "MCS", "UTX", "MSCLK")}
    lv = dict(SCK=0, URX=0, CS=0, MISO=0, MCS=0, UTX=0, MSCLK=0)

    def setl(k, t, v):
        if lv[k] != v:
            ch[k].append(int(round(t)))
            lv[k] = v
    setl("CS", t0 - 0.5e-3 * sr, 1)             # the Pico's CS idles high
    setl("URX", t0 - 0.5e-3 * sr, 1)            # AB21's pull-up / the Pico's UART idle
    end = t0 + B.end(2) * c
    # lane 1: CS high at release + 2, then frames
    d = (20 if fault == "sclk" else B3B_MASTER_D) * c
    setl("MCS", t0 + 2 * c, 1)
    f = t0 + 140 * c
    while f + 1560 * c < end:
        setl("MCS", f, 0)
        for j in range(24):
            setl("MSCLK", f + 30 * c + 2 * j * d, 0)
            setl("MSCLK", f + 30 * c + (2 * j + 1) * d, 1)
        setl("MSCLK", f + 30 * c + 48 * d, 0)
        setl("MCS", f + 30 * c + 48 * d + 30 * c, 1)
        f += 1560 * c
    # lane 3: UART tx: idle HIGH from the release, its first start bit 148 cycles later (as simulated)
    # (12-24) to THE RELEASE: the glue turns the pads OFF at the mark + ST_SETTLE (256 cycles) and the pull-down
    # takes the chip's outputs low -- here inside frame 74 at 8.77 T (d7 = 0: no edge), as HW-SB5's 12-24 run 3.
    # fault "ustop": frame 20's stop bit 0 mid-run (one idle bit after it), which must still go RED
    T = B.U_T * c
    rel = end + B.SETTLE * c                  # bench_progs.B3bBench.SETTLE = pe_bench_core ST_SETTLE
    setl("UTX", t0 + 2 * c, 1)
    t, k = t0 + 148 * c, 0
    while t < rel:
        b = B.MESSAGE[k % len(B.MESSAGE)] ^ (0x04 if (fault == "utx" and k == 7) else 0)
        stop = 0 if (fault == "ustop" and k == 20) else 1
        for j, bit in enumerate([0] + [(b >> i) & 1 for i in range(8)] + [stop]):
            if t + j * T < rel:
                setl("UTX", t + j * T, bit)
        if not stop:
            setl("UTX", t + 10 * T, 1)
            t += T
        t += 10 * T
        k += 1
    # the Pico: UART frames into lane 4, MISO-only transactions
    t = t0 + 2 * c + B.U_START * c
    for k, b in enumerate(B.uart_rx_bytes()):
        if fault == "urx" and k == 30:
            t += 10 * T
            continue
        for j, bit in enumerate([0] + [(b >> i) & 1 for i in range(8)] + [1]):
            setl("URX", t + j * T, bit)
        t += 10 * T
    h = sr / B.SCK_HZ / 2
    for k in range(B.N):
        f = t0 + 2 * c + (B.D0 + k * B.PERIOD) * c
        mi = (B.miso()[2 * k] << 8) | B.miso()[2 * k + 1]
        if fault == "miso" and k == 2:
            mi ^= 0x0100
        setl("CS", f, 0)
        setl("MISO", f + 0.1e-6 * sr, (mi >> 15) & 1)
        for j in range(16):
            setl("SCK", f + 2e-6 * sr + 2 * j * h + h, 1)
            setl("SCK", f + 2e-6 * sr + (2 * j + 1) * h + h, 0)
            if j < 15:
                setl("MISO", f + 2e-6 * sr + (2 * j + 1) * h + h + 0.1e-6 * sr, (mi >> (14 - j)) & 1)
        setl("CS", f + 2e-6 * sr + 34 * h, 1)
        setl("MISO", f + 2e-6 * sr + 34 * h + 0.1e-6 * sr, 0)
    for kk in ("UTX", "MCS", "MSCLK", "MISO"):  # the chip's outputs at the release (the Pico's lines stay)
        setl(kk, rel, 0)
    n = int(end + 0.5e-3 * sr)
    order = ("SCK", "URX", "CS", "MISO", "MCS", "UTX", "MSCLK")
    l0 = dict(SCK=0, URX=0, CS=0, MISO=0, MCS=0, UTX=0, MSCLK=0)
    return write_dsl(path, sr, [(ch[k], l0[k]) for k in order], n)


def _ev_edges(ev):
    """[(sample, level)] (the first = the start level; later events at the same sample in list order) -> (edges, l0)"""
    ev = sorted(ev, key=lambda x: x[0])
    cur, out = ev[0][1], []
    for t, v in ev[1:]:
        if v != cur:
            out.append(t)
            cur = v
    return np.array(out, np.int64), ev[0][1]


def _swd_wave(loops=8, mode="ok", switch=True, half=78):
    """(12-25) a synthetic B28 run, board-pin edges at 100 MHz (half = SWCLK's half period, samples: 78 = the
    program's 1.56 us clock): per loop
    run_swd's host bits (line reset, E79Eh, line reset, 4 idle, A5h) set half / 2 after each fall, 40 read clocks
    with the host released and the target (mode ok / badpar / wrongid; jtagmode or no switch: none) driving ACK,
    DPIDR, parity 3 samples after each rise and releasing at the next, 8 idle clocks"""
    import bench_progs as BP
    S = BP.SwdDpidr
    clk, dio, t = [(0, 0)], [(0, 1)], 1000
    dpidr = S.WRONG_DPIDR if mode == "wrongid" else S.DPIDR
    par = (bin(dpidr).count("1") & 1) ^ (1 if mode == "badpar" else 0)
    resp = [] if (mode == "jtagmode" or not switch) else [1, 0, 0] + [(dpidr >> i) & 1 for i in range(32)] + [par]
    for _l in range(loops):
        for h in [1] * 56 + (SWD_E79E if switch else []) + [1] * 56 + [0] * 4 + SWD_REQ_A5:
            clk += [(t, 0), (t + half, 1)]
            dio.append((t + half // 2, h))
            t += 2 * half
        dio.append((t + half // 2, 1))                  # the read: the host releases (park was 1 already)
        for c in range(40):
            clk += [(t, 0), (t + half, 1)]
            if c < len(resp):
                dio.append((t + half + 3, resp[c]))
            elif resp and c == len(resp):
                dio.append((t + half + 3, 1))           # the target releases (AB21's pull-up)
            t += 2 * half
        for _i in range(8):
            clk += [(t, 0), (t + half, 1)]
            dio.append((t + half // 2, 0))
            t += 2 * half
        t += 4 * half                                   # REARM
    clk.append((t, 0))
    return {S.BOARD_SWCLK: _ev_edges(clk), S.BOARD_SWDIO: _ev_edges(dio)}, t + 100


def _jtag_wave(loops=8, mode="ok", short=False, half=50):
    """(12-25) a synthetic B32 run at 100 MHz: run_jtag's TMS walk per loop (5F, 00's one bit unless `short`, 31
    zeros, the 32nd rise with TMS 1, 1, 0) set at each fall, TDI 1, and an IEEE 1149.1 TAP (TAP_NEXT) answering:
    Capture-DR loads IDCODE (mode ok), the wrong one (wrongid) or BYPASS's 0 (bypass); TDO driven 3 samples after
    each fall in Shift-DR, else released (0: the pad's pull-down)"""
    import bench_progs as BP
    import part_judges as PJ
    J = BP.JtagIdcode
    tck, tms, tdi, tdo, t = [(0, 0)], [(0, 0)], [(0, 1)], [(0, 0)], 1000
    val = PJ.JTAG_WRONG_IDCODE if mode == "wrongid" else PJ.JTAG_IDCODE
    seq = [1, 1, 1, 1, 1, 0, 1, 0] + ([] if short else [0]) + [0] * 31 + [1] + [1, 0]
    st, dr = "TLR", 0
    for _l in range(loops):
        for b in seq:
            tck += [(t, 0), (t + half, 1)]
            tms.append((t, b))
            tdo.append((t + 3, (dr & 1) if st == "SHDR" else 0))
            if st == "CDR":
                dr = 0 if mode == "bypass" else val
            elif st == "SHDR":
                dr = 1 if mode == "bypass" else (dr >> 1) | (1 << 31)
            st = TAP_NEXT[st][b]
            t += 2 * half
        t += 4 * half
    tck.append((t, 0))
    return {J.BOARD_TCK: _ev_edges(tck), J.BOARD_TMS: _ev_edges(tms), J.BOARD_TDI: _ev_edges(tdi),
            J.BOARD_TDO: _ev_edges(tdo)}, t + 100


def _selftest_tap():
    """(12-25) j_swd / j_jtag on synthetic runs: the clean run PASSES with 8 reads; each fault RED on its reason
    and PASSES under its own --fault flag; no switch, a run short of reads, a clock too fast, the walk one clock
    short: RED"""
    import bench_progs as BP
    sr = 100e6
    for S, fn, wave, cases in (
            (BP.SwdDpidr, j_swd, _swd_wave,
             [(dict(), {}, None), (dict(mode="badpar"), {}, "parity"), (dict(mode="badpar"), {"swd_badpar": True}, None),
              (dict(mode="wrongid"), {}, "DPIDR"), (dict(mode="wrongid"), {"swd_wrongid": True}, None),
              (dict(mode="jtagmode"), {}, "ACK"), (dict(mode="jtagmode"), {"swd_silent": True}, None),
              (dict(), {"swd_badpar": True}, "parity"), (dict(switch=False), {}, "JTAG-to-SWD"),
              (dict(loops=7), {}, "reads"), (dict(half=30), {}, "median period")]),
            (BP.JtagIdcode, j_jtag, _jtag_wave,
             [(dict(), {}, None), (dict(mode="bypass"), {}, "0x"), (dict(mode="bypass"), {"jtag_bypass": True}, None),
              (dict(mode="wrongid"), {}, "0x"), (dict(mode="wrongid"), {"jtag_wrongid": True}, None),
              (dict(), {"jtag_wrongid": True}, "0x"), (dict(short=True), {}, "31 bits"),
              (dict(loops=7), {}, "DR scans"), (dict(half=30), {}, "median period")])):
        base = dict(table=[[MODE_NAMES[(b >> 4) & 3], b & 0xF] for b in S.table()])
        for kw, flags, red in cases:
            ed, n = wave(**kw)
            p, d = fn(sr, ed, 0, n, n, dict(base, **flags))
            if red is None:
                assert not p, (fn.__name__, kw, flags, p, d)
            else:
                assert any(red in x for x in p), (fn.__name__, kw, flags, "want red on %r" % red, p, d)
        p, d = fn(sr, wave()[0], 0, wave()[1], wave()[1], dict(base, _record=dict(fault_flags={})))
        assert not p, ("a clean record", p)
    # (12-26) JTAG: noise on the released TCK after the run PASSES; one 10 ns pulse on TCK inside it is RED
    J = BP.JtagIdcode
    base = dict(table=[[MODE_NAMES[(b >> 4) & 3], b & 0xF] for b in J.table()])
    for extra, red in ((lambda n: np.arange(n, n + 40000, 10), None), (lambda n: np.array([1120, 1121]), "min period")):
        ed, n = _jtag_wave()
        ek, lk = ed[J.BOARD_TCK]
        ed[J.BOARD_TCK] = (np.sort(np.concatenate([ek, extra(n)])), lk)
        p, d = j_jtag(sr, ed, 0, n + 40000, n + 40000, base)
        assert (not p) if red is None else any(red in x for x in p), ("jtag TCK noise", red, p, d)
    print("  SWD / JTAG edge judges: clean runs PASS (8 reads each), every fault RED on its reason: ok")


def _selftest_b3b(tmp):
    """(12-23) b3b's capture judge: a synthetic run PASSES (as PROBE_MAPS["b3b"] maps the probes), and each
    fault goes RED on its own lane: a MISO bit (TARGET), a UART-tx byte (UART TX), lane 1's SCLK at d 20
    (MASTER), a missing UART-rx frame (UART RX). (12-24) Every run ends at THE RELEASE (the chip's outputs low at
    the mark + SETTLE, frame 74 cut at 8.77 T): the clean run PASSES with that frame "cut by the run's end", and a
    real stop bit 0 mid-run ("ustop", frame 20) still goes RED on its stop error"""
    cfg = _cfg("b3b")
    assert cfg.get("capture_required"), "the b3b config lacks capture_required"
    import wiring
    assert wiring.SHEETS["b3b"]["setups"][0]["probe_map"] == PROBE_MAPS["b3b"], "wiring's b3b probe map != PROBE_MAPS"
    for fault, tag in ((None, None), ("miso", "TARGET"), ("utx", "UART TX"), ("sclk", "MASTER"), ("urx", "UART RX"),
                       ("ustop", "UART TX: 1 frame(s) with a stop bit 0")):
        r = judge_capture(_b3b_capture(os.path.join(tmp, "b3b.dsl"), fault), cfg, quiet=True)
        pr = [x for b in r["bursts"] for x in b["problems"]]
        assert (r["verdict"] == "PASS") == (fault is None), (fault, pr)
        if fault:
            assert any(x.startswith(tag) for x in pr), (fault, pr)
        b = r["bursts"][0]
        if fault is None:
            assert (b["tx"].get("cut_by_run_end") or {}).get("frames") == 1, ("the release cut no frame", b["tx"])
        print("  b3b synthetic %s: %s%s" % (fault or "clean", r["verdict"],
              (" -- target %s, master %s, uart tx %d frames, cut by the run's end %s"
               % (b["target"]["miso"][:23], b["master"]["frames"], b["tx"]["frames"], b["tx"]["cut_by_run_end"])) if not fault
              else " -- " + [x for x in pr if x.startswith(tag)][0]))


def _selftest_m3(tmp):
    """(12-22) SPI MASTER MODE 3. The REAL mode-0 captures of 12-19 (B1 spiflash, B1b w25q's erase phase)
    judged as mode 3 must go RED on the MODE check -- and the JEDEC one still decodes EF 40 18 at cpol 1
    cpha 1 (why the mode check exists); the real B1 capture with SCK raised 500 ns before each CS fall (the
    park word's waveform) PASSES; a synthetic whole w25q_m3 run PASSES, and goes RED parked low, with a
    wrong read-back, or with a phase missing; a capture_required record is PENDING-CAPTURE until judged"""
    data = "5A C3 0F E1"
    cs_m3, cw_m3 = _cfg("spiflash_m3"), dict(_cfg("w25q_m3"), data_written=data)
    assert cs_m3.get("capture_required") and cw_m3.get("capture_required"), "the m3 configs lack capture_required"
    real = os.path.join(CAPTURES, "spiflash_2026-12-19_hwsb5.dsl")
    r = judge_capture(real, cs_m3, quiet=True)
    b = r["bursts"][0]
    assert r["verdict"] == "FAIL" and any(x.startswith("MODE") for x in b["problems"]) and b["ids"] >= 3, b
    r0 = judge_capture(real, _cfg("spiflash"), quiet=True)
    assert r0["verdict"] == "PASS", r0
    print("  spiflash_m3 on the REAL mode-0 capture (12-19): FAIL -- %s; cpol 1 cpha 1 still decodes %d x EF 40 18 "
          "(the part reads both modes); as spiflash (mode 0): PASS" % (b["problems"][0], b["ids"]))
    # the real waveform, parked high: SCK raised d before each CS fall, lowered d after it (where the mode-3
    # program's first bit starts: the mode-0 program's SCK is already low there, its first rise 2 d after)
    sr, ed, n = read_dsl(real, [0, 1, 2, 3])
    h = int(round(sr * 500e-9))
    e, l0 = ed[0]
    ec, lc = ed[2]
    falls = ec[_dirs(ec, lc) == 0]
    ins = []
    for f in falls.tolist():
        nxt = e[e > f - h]
        assert int(level(e, l0, np.array([f - h, f]))[0]) == 0 and (not len(nxt) or nxt[0] > f + h + 5), f
        ins += [f - h, f + h]
    der = write_dsl(os.path.join(tmp, "spiflash_m3_derived.dsl"), sr,
                    [(np.sort(np.concatenate([e, np.array(ins, np.int64)])), l0), ed[1], ed[2], ed[3]], n)
    r = judge_capture(der, cs_m3, quiet=True)
    b = r["bursts"][0]
    assert r["verdict"] == "PASS", b["problems"]
    print("  spiflash_m3 on that capture parked HIGH (%d CS falls): PASS, %d x EF 40 18, SCK at the CS falls %s, "
          "margin %s ns, cpha 0 decode %s" % (len(falls), b["ids"], b["sck_at_cs_fall"], b["data_margin_ns"],
                                              b["ids_cpha0"]))
    realw = os.path.join(CAPTURES, "w25q_2026-12-19_hwsb5.dsl")
    r = judge_capture(realw, cw_m3, quiet=True)
    assert r["verdict"] == "FAIL" and any(x.startswith("MODE") for b in r["bursts"] for x in b["problems"]), r
    print("  w25q_m3 on the REAL mode-0 capture (12-19, its 10 ms: the erase phase): FAIL -- %s; whole: %s"
          % ([x for b in r["bursts"] for x in b["problems"]][0], r["whole"]["problems"][:1]))
    for case, kw, ok in (("mode 3, the whole run", {}, True), ("parked LOW (the mode-0 program)", dict(park_high=False), False),
                         ("a wrong read-back bit", dict(bad_read=True), False),
                         ("no read phase", dict(phases=("w25erase_m3", "w25prog_m3")), False)):
        p = _w25q_m3_capture(os.path.join(tmp, "w25q_m3.dsl"), 10e6, list(bytes.fromhex(data)), **kw)
        r = judge_capture(p, cw_m3, quiet=True)
        pr = [x for b in r["bursts"] for x in b["problems"]] + r["whole"]["problems"]
        assert (r["verdict"] == "PASS") == ok, (case, pr, r["whole"])
        print("  w25q_m3 synthetic (10 MHz, the sheet's rate) %s: %s%s" % (case, r["verdict"], (" -- phases %s, %d CS falls"
              % (r["whole"]["phases"], r["whole"]["cs_falls"])) if ok else " -- " + pr[0]))
    # the record rule: PENDING-CAPTURE until a JUDGED capture votes
    cap = write_dsl(os.path.join(tmp, "z.dsl"), 10e6, [([100, 200], 0)], 1000)
    rec = dict(program="spiflash_m3", verdict=PENDING, chip_verdict="PASS", capture_required="x")
    assert top_verdict(rec) == PENDING
    attach(rec, cap, dict(verdict=NO_JUDGE, bursts=[]))
    assert rec["verdict"] == PENDING, rec["verdict"]
    attach(rec, cap, dict(verdict="PASS", bursts=[dict(problems=[])]), note="judged")
    assert rec["verdict"] == "PASS"
    attach(rec, cap, dict(verdict="FAIL", bursts=[dict(problems=["MODE"])]), note="re-judged")
    assert rec["verdict"] == "FAIL"
    rec2 = dict(program="spiflash_m3", verdict="FAIL", capture_required="x")
    attach(rec2, cap, dict(verdict="PASS", bursts=[dict(problems=[])]))
    assert rec2["verdict"] == "FAIL"
    print("  capture_required: chip PASS -> PENDING-CAPTURE, NO-JUDGE keeps it pending, a judged PASS / FAIL "
          "decides, a chip FAIL stays FAIL: ok")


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


def _serial(sr, T, data, stops=1, lead=0.0, flip_stop=None, gap_bits=0):
    """[(level, samples)] of 8N<stops> frames LSB first at T samples a bit, back to back + gap_bits"""
    segs = [(1, lead)] if lead else []
    for k, b in enumerate(data):
        st = 0 if k == flip_stop else 1
        segs += [(0, T)] + [((b >> j) & 1, T) for j in range(8)] + [(st, T)] + [(1, T)] * (stops - 1)
        if gap_bits:
            segs.append((1, gap_bits * T))
    return segs


def _dmx_segs(sr, frame, period_samples=None, nframes=3, flip=None):
    """DMX512 frames (BREAK 100 us, MAB 12 us, 8N2 + 24-cycle MTBS at 4 us a bit), break-to-break =
    period_samples if given (else 1 ms of idle after the last slot)"""
    T = sr / DMX_BAUD
    segs = [(1, 0.001 * sr)]
    for f in range(nframes):
        body = [(0, 100e-6 * sr), (1, 12e-6 * sr)]
        data = list(frame)
        if flip is not None and f == 1:
            data[flip[0]] = flip[1]
        for b in data:
            body += [(0, T)] + [((b >> j) & 1, T) for j in range(8)] + [(1, 2 * T + 24 / CHIP_HZ * sr)]
        used = sum(d for _l, d in body)
        body.append((1, (period_samples - used) if period_samples else 0.001 * sr))
        segs += body
    return segs


def _selftest_video(tmp):
    """(12-22) THE VIDEO JUDGES, each with its must-fire: uart_hello (the message x3 at the lane's 521
    cycles: PASS; one byte changed / one stop bit 0: FAIL); dmx (B27's 513-slot frame: PASS; judged as
    dmx_green / one slot flipped: FAIL); an A-minor AV step (a synthetic 20 MHz I2S + DMX stream and a
    manifest: PASS; the manifest's N claimed 109 with the tone at 110 (AmLoose's shape), a wrong light,
    the DMX off the tone's period: FAIL); and a take (two runs in one stream matched by time; a
    record whose `when` holds no segment: refused)"""
    import bench_progs as BP
    assert set(k for k, v in EDGE_SPECS.items() if v[1] is j_dmx) == {"dmx", *BP.DMX_SET}, "the dmx names drift from DMX_SET"
    sr = 20e6
    # ---- uart_hello
    U = BP.UartHello
    T = 521 * sr / CHIP_HZ
    for case, ok in (("exact", True), ("byte", False), ("stop", False)):
        data = bytearray(U.MESSAGE * 3)
        if case == "byte":
            data[70] ^= 0x04
        segs = _serial(sr, T, bytes(data), lead=0.002 * sr, flip_stop=(80 if case == "stop" else None)) + [(1, 0.002 * sr)]
        e, l0, n = _levels_to_edges(segs)
        path = write_dsl(os.path.join(tmp, "uh.dsl"), sr, [(e, l0)], int(n))
        r = judge_capture(path, _cfg("uart_hello"), quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok, (case, b["problems"])
        print("  uart_hello %s: %s, %d bytes, %d/%d lines exact%s" % (case, r["verdict"], b["bytes"], b["lines_exact"],
                                                                    b["lines_whole"], "" if ok else " -- " + b["problems"][0]))
    # ---- dmx (B27 red) and its must-fires
    fr = bytes(BP.DmxLight.frame())
    for case, prog, flip, ok in (("red", "dmx", None, True), ("as green", "dmx_green", None, False),
                                 ("slot 3 flipped", "dmx", (3, 0x10), False)):
        e, l0, n = _levels_to_edges(_dmx_segs(sr, fr, flip=flip))
        path = write_dsl(os.path.join(tmp, "dmx.dsl"), sr, [(e, l0)], int(n))
        r = judge_capture(path, _cfg(prog), quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok, (case, b["problems"])
        print("  %s frame %s: %s, %d whole frames, ch %s%s" % (prog, case, r["verdict"], b["frames_whole"], b.get("channels"),
                                                              "" if ok else " -- " + b["problems"][0][:70]))
    # ---- an AV step: progs/<prog>/config.json + progs/aminor_sequence.json in a temp tree
    fsd = CHIP_HZ / BP.I2STone.FRAME
    pdir = os.path.join(tmp, "progs")
    os.makedirs(os.path.join(pdir, "am04_a4_jump"), exist_ok=True)
    cfgp = os.path.join(pdir, "am04_a4_jump", "config.json")
    write_json(cfgp, dict(program="am04_a4_jump", table=[["PP", 9], ["PP", 10], ["PP", 11], ["OFF", 0], ["PP", 5]] + [["OFF", 0]] * 3))
    jump = [255, 0, 0, 0, 0, 185, 128]

    def manifest(n, light="jump", by=jump):
        write_json(os.path.join(pdir, AV_MANIFEST), dict(steps=[dict(step=4, prog="am04_a4_jump", note="A4", light=light,
                                                                     freq_hz=round(fsd / n, 3), frames_per_period=n, dmx_bytes=by)]))

    def av_stream(n_tone, dmx_period_frames=None, nper=6, glitch=0):
        F, BITC = 416, 13                      # a frame / a bit at 20 MHz (1248 / 39 cycles: exact)
        lead = 5000
        bck, sd, ws = [], [], []
        words = []
        for f in range(nper * n_tone + 2):
            v = AV_TONE_A if (f % n_tone) < n_tone // 2 else (-AV_TONE_A) & 0xFFFF
            words += [(0, v), (1, v)]
        sdl, wsl = 0, 0
        for wi, (c, v) in enumerate(words):
            t0 = lead + wi * 16 * BITC
            if c != wsl:                       # WS one bit before the MSB: changes at the previous bit's fall
                ws.append(t0 - BITC)
                wsl = c
            for j in range(16):
                tb = t0 + j * BITC
                bck += [tb + 7, tb + 13]       # low 7 samples (SD changes at the fall), high 6
                bit = (v >> (15 - j)) & 1
                if bit != sdl:
                    sd.append(tb)
                    sdl = bit
        if glitch:                             # a WS pulse inside word 301 (a right word), over its 6th bit's rise
            tb = lead + 301 * 16 * BITC + 5 * BITC
            g0 = tb + 7 - (glitch // 2)
            ws = sorted(ws + [g0, g0 + glitch])
        nend = lead + len(words) * 16 * BITC + 2000
        per = (dmx_period_frames or n_tone) * F
        dsegs = [(1, lead + 3 * F)]
        want = bytes([0] + jump + [0] * (AV_NSLOT - 8))
        Td = 80
        nf = (nend - lead - 4 * F) // per
        for _f in range(int(nf)):
            body = [(0, 2000), (1, 240)]
            for b in want:
                body += [(0, Td)] + [((b >> j) & 1, Td) for j in range(8)] + [(1, 2 * Td + 8)]
            body.append((1, per - sum(d for _l, d in body)))
            dsegs += body
        de, dl0, _t = _levels_to_edges(dsegs)
        # small blocks (40,000 samples): the streamed reader crosses ~7 block boundaries (12-22: it dropped a
        # word at each one until fixed -- the take's stream showed it every 2^24 samples)
        return write_dsl(os.path.join(tmp, "av.dsl"), sr, [(bck, 0), (sd, 0), (ws, 0), (de, dl0)], nend, blk=40000)

    for case, n_claim, n_tone, dper, light, by, ok in (
            ("A4 exact", 109, 109, None, "jump", jump, True),
            ("A4, a 1-sample WS blip on a BCK rise (the ruling drops it)", 109, 109, None, "jump", jump, True),
            ("A4, a 3-sample WS glitch on a BCK rise (MUST stay RED)", 109, 109, None, "jump", jump, False),
            ("N claimed 109, tone at 110", 109, 110, 110, "jump", jump, False),
            ("light claimed red", 109, 109, None, "red", [255, 255, 0, 0, 0, 0, 0], False),
            ("DMX off the tone's period", 109, 109, 108, "jump", jump, False)):
        manifest(n_claim, light, by)
        path = av_stream(n_tone, dper, glitch=1 if "1-sample" in case else 3 if "3-sample" in case else 0)
        cfg = dict(json.load(open(cfgp, encoding="utf-8")), _config_path=cfgp)
        r = judge_capture(path, cfg, quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok, (case, b["problems"])
        print("  AV step %s: %s, f %s Hz (%s c vs design), N %s, DMX ch %s%s" % (
            case, r["verdict"], b.get("f_measured_hz"), b.get("cents_vs_design"), b.get("periods_frames"),
            (b.get("dmx") or {}).get("channels"), "" if ok else " -- " + b["problems"][0][:80]))
    # ---- a take: two uart_hello runs 3 s apart in one stream (at 2 MHz), placed by the trigger time: each
    # starts ~0.65 s after its record's `when`; then the 2nd record's `when` 3 s late: refused
    srt = 2e6
    Tt = 521 * srt / CHIP_HZ
    segs = []
    for k in range(2):
        segs += [(1, 0.05 * srt)] + _serial(srt, Tt, U.MESSAGE * 3) + [(1, 3.0 * srt)]
    e, l0, n = _levels_to_edges(segs)
    t0 = time.mktime(time.strptime("2026-12-22T10:00:00", "%Y-%m-%dT%H:%M:%S"))
    path = write_dsl(os.path.join(tmp, "take.dsl"), srt, [(e, l0)], int(n), trigger_ms=int(t0 * 1000) + 600)
    seg = bursts(srt, {0: (np.array(e, np.int64), l0)}, TAKE_GAP_S)
    dur = round((seg[0][1] - seg[0][0]) / srt, 3)
    for case, whens, ok in (("matched", ["2026-12-22T10:00:00", "2026-12-22T10:00:03"], True),
                            ("2nd when 3 s late", ["2026-12-22T10:00:00", "2026-12-22T10:00:06"], False)):
        recs = [dict(program="uart_hello", when=w, loop_ran_s=dur) for w in whens]
        m, p = match_take(path, recs, seg, srt, int(n))
        assert (not p and len(m) == 2) == ok, (case, p)
        print("  take %s: %s%s" % (case, "matched 2/2" if ok else "REFUSED", "" if ok else " -- " + p[0]))


def _selftest_melody(tmp):
    """(12-22) THE FINALE's judge on a synthetic 20 MHz stream of a short song (AvMelody's encoding, 5 tones
    + 2 rests, the stream opening mid-entry, 2+ passes so the table WRAPS, DMX one frame per 96 I2S frames,
    the scene latched at slot 0): PASS; must-fires: a DETUNED note in the expectation (one tone's inc
    +1 %) and a WRONG SCENE in the expectation -- both RED"""
    import bench_progs as BP
    M = BP.AvMelody
    sr, F, BITC, lead = 20e6, 416, 13, 3000
    fs = M.fs()
    fpb = fs * 60.0 / M.BPM
    names = list(BP.GLUE_LIGHTS)
    spec = [("A4", 2400, 0, "A_full"), ("rest", 600, 1, "black"), ("C5", 2600, 0, "C_mid"), ("E5", 2500, 0, "E_full"),
            ("rest", 600, 1, "black"), ("A5", 2300, 0, "A_mid"), ("G#4", 2700, 0, "G_full")]
    model, f0 = [], 0
    for nt, dur, rest, light in spec:
        f = 0.0 if rest else M.freq(nt)
        model.append(dict(rest=rest, scene=names.index(light), inc=0 if rest else M.inc(f), dur=dur, note=nt, f=f,
                          beat0=f0 / fpb, beat1=(f0 + dur) / fpb, light=light, frame0=f0, slur=False))
        f0 += dur
    per = f0
    pdir = os.path.join(tmp, "mprogs", "av_melody")
    os.makedirs(pdir, exist_ok=True)
    cfgp = os.path.join(pdir, "config.json")
    write_json(cfgp, dict(program="av_melody", song="song.hex",
                          table=[["PP", 9], ["PP", 10], ["PP", 11], ["OFF", 0], ["PP", 5]] + [["OFF", 0]] * 3))
    with open(os.path.join(pdir, "song.hex"), "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%02x\n" % b for b in M.payload(model)))
    # the waveform: frame k of the stream = song frame (k + off) mod per; acc += inc each frame. The DMX
    # shows the entry `delay` frames before the frame on the wire at slot 0 (the glue's delay); `off` puts
    # entry 1's end (A4 -> rest, into black) one frame after DMX frame 1's latch: the WORST phase, so the
    # change is seen one loop later -- 2,569 us with the ruled 11 frames, 2,590 us with 12 (past 2,581)
    def stream(delay):
        fi1 = 96 * 1 + 8                                      # DMX frame 1's slot-0 frame on the wire
        off = 2400 - (fi1 - delay + 1)
        return off
    return_paths = {}
    for delay in (M.GLUE_DELAY_FRAMES, M.GLUE_DELAY_FRAMES + 1):
        return_paths[delay] = _melody_stream(tmp, M, model, per, stream(delay), delay, sr, F, BITC, lead, names)
    path = return_paths[M.GLUE_DELAY_FRAMES]
    cfgp_ = cfgp

    def detune(ents):
        ents = [dict(e) for e in ents]
        ents[2]["inc"] = int(ents[2]["inc"] * 1.01)
        return ents

    def wrong_scene(ents):
        ents = [dict(e) for e in ents]
        ents[3]["scene"] = names.index("D_full")
        return ents
    for case, pth, ov, ok, want in (("the song as sent (glue delay 11 frames)", path, None, True, None),
                                    ("a detuned note in the expectation", path, detune, False, None),
                                    ("a wrong scene in the expectation", path, wrong_scene, False, None),
                                    ("a light change one frame past the window (glue delay 12)", return_paths[M.GLUE_DELAY_FRAMES + 1],
                                     None, False, "seen")):
        cfg = dict(json.load(open(cfgp_, encoding="utf-8")), _config_path=cfgp_, _melody_model=model)
        if ov:
            cfg["_melody_override"] = ov
        r = judge_capture(pth, cfg, quiet=True)
        b = r["bursts"][0]
        assert (r["verdict"] == "PASS") == ok, (case, b["problems"])
        hit = [x for x in b["problems"] if want and want in x]
        assert want is None or hit, (case, "no light-window problem", b["problems"])
        print("  av_melody %s: %s, %d frames, wraps %s, bit-exact mismatches %s, %d notes worst %s c, %d light changes, "
              "delay max %s ms (window %.3f)%s"
              % (case, r["verdict"], b.get("frames", 0), b.get("wrap_count"), b.get("bit_exact_mismatches"), b.get("notes_judged", 0),
                 b.get("worst_cents"), (b.get("dmx") or {}).get("light_changes", 0), ((b.get("dmx") or {}).get("delay_ms") or [None] * 3)[2],
                 M.light_window_cycles() / CHIP_HZ * 1e3, "" if ok else " -- " + (hit or b["problems"])[0][:90]))


def _melody_stream(tmp, M, model, per, off, delay, sr, F, BITC, lead, names):
    """the synthetic 20 MHz av_melody stream: song frame (k + off) on stream frame k, DMX latched `delay`
    frames before its slot 0's frame"""
    nfr = int(2.3 * per)
    sfr = (np.arange(nfr) + off) % per
    starts = np.cumsum([0] + [e["dur"] for e in model])[:-1]
    ei = np.searchsorted(starts, sfr, side="right") - 1
    inc = np.array([e["inc"] for e in model], np.int64)[ei]
    acc = (12345 + np.concatenate(([0], np.cumsum(inc)[:-1]))) & 0xFFFFFF
    rest = np.array([e["rest"] for e in model], bool)[ei]
    v = np.where(rest, 0, np.where((acc >> 23) & 1, (-M.AMP) & 0xFFFF, M.AMP)).astype(np.int64)
    words = np.repeat(v, 2)                                   # L, R
    bits = ((words[:, None] >> np.arange(15, -1, -1)[None, :]) & 1).reshape(-1)
    tb = lead + np.arange(len(bits)) * BITC
    bck = np.sort(np.concatenate((tb + 7, tb + 13)))
    sdc = np.nonzero(np.diff(np.concatenate(([0], bits))) != 0)[0]
    sd = tb[sdc]
    ws = lead + np.arange(1, len(words)) * 16 * BITC - BITC     # WS flips one bit before each word's MSB
    nend = int(tb[-1] + 2000)
    # DMX: break every 96 frames; the scene of the entry playing on the wire at slot 0
    dsegs, t = [(1, lead + 3 * F)], lead + 3 * F
    while t + 96 * F < nend - 4000:
        slot0 = t + 2000 + 260
        k = max(0, min(nfr - 1, (slot0 - lead) // F - delay))
        ch = list(M.scenes()[model[int(ei[k])]["scene"]][:7])
        body = [(0, 2000), (1, 260)]
        for b in [0] + ch + [0] * (AV_NSLOT - 8):
            body += [(0, 80)] + [((b >> j) & 1, 80) for j in range(8)] + [(1, 168)]
        body.append((1, 96 * F - sum(d for _l, d in body)))
        dsegs += body
        t += 96 * F
    de, dl0, _t = _levels_to_edges(dsegs)
    return write_dsl(os.path.join(tmp, "mel%d.dsl" % delay), sr, [(bck, 0), (sd, 0), (ws, 0), (de, dl0)], nend, blk=1 << 21)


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
        _selftest_m3(tmp)
        _selftest_b3b(tmp)
        _selftest_tap()
        _selftest_loop(tmp)
        _selftest_witness()
        _selftest_record(tmp)
        _selftest_video(tmp)
        _selftest_backfill(tmp)
        _selftest_melody(tmp)
    finally:
        os.chdir(cwd)
        shutil.rmtree(tmp, ignore_errors=True)
    print("CAPTURE-JUDGE selftest: ok")
    return 0


def main():
    if sys.argv[1:2] == ["selftest"]:
        return selftest()
    if sys.argv[1:2] == ["backfill-bitstream"]:
        ap = argparse.ArgumentParser(description=backfill_bitstream.__doc__.split("\n")[0])
        ap.add_argument("cmd")
        ap.add_argument("records", nargs="+")
        ap.add_argument("--bit", required=True, help="the bitstream file the load log must name")
        ap.add_argument("--expect-sha256", required=True)
        ap.add_argument("--log-dir", action="append", help="where else the load log may sit (another worktree's records)")
        ap.add_argument("--dry", action="store_true")
        return cmd_backfill_bitstream(ap.parse_args())
    if sys.argv[1:2] == ["take"]:
        ap = argparse.ArgumentParser(description="a take: one stream, many records (TAKE_METHOD)")
        ap.add_argument("cmd")
        ap.add_argument("capture")
        ap.add_argument("records", nargs="+", help="the take's records, in run order")
        ap.add_argument("--probes")
        ap.add_argument("--note")
        ap.add_argument("--replace-capture", action="store_true")
        ap.add_argument("--dry", action="store_true", help="judge and print, write nothing")
        ap.add_argument("--note-for", action="append", help="PROGRAM=TEXT: a note for that record alone")
        return cmd_take(ap.parse_args())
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
    cfg["_config_path"] = os.path.abspath(a.config)
    rec = json.load(open(a.record, encoding="utf-8")) if a.record else None
    root = repo_root(a.record) if a.record else ROOT
    if rec is not None:
        if not in_repo(a.capture, root):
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
        attach(rec, a.capture, r, note=a.note, replace=a.replace_capture, root=root)
        write_json(a.record, rec)
        print("  record updated: %s (verdict %s = chip %s + capture %s)"
              % (rel(a.record, root), rec["verdict"], rec["chip_verdict"], rec["capture_verdict"]))
    return 0 if r["verdict"] in ("PASS", NO_JUDGE) else 1


if __name__ == "__main__":
    sys.exit(main())
