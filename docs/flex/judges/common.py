"""common -- what the five judges share: opening a DSLogic capture and a bench record, edges, the glitch filter, CRCs, the report.

The way a .dsl file is opened follows fpga/host/capture_judge.py: it is a zip holding a text `header` and, for each probe,
blocks `L-<probe>/<block>` of samples packed eight to a byte, first sample in the lowest bit.
"""
from __future__ import annotations

import json
import re
import sys
import time
import traceback
import zipfile
import zlib

import numpy as np

GLITCH_S = 50e-9            # pulses shorter than this are ignored on every probe (an existing ruling of this project's bench)
MAX_EDGES = 120_000_000     # on one probe: beyond this the capture is not a run of one of these protocols, and memory runs out


class CaptureError(Exception):
    """the capture or the record cannot be used at all"""


# ------------------------------------------------------------------ the capture
class Line:
    """one wire: `e` = the sample numbers at which it changed (the first sample at the new level), `l0` = its level at sample 0"""

    def __init__(self, e, l0):
        self.e, self.l0 = np.asarray(e, np.int64), int(l0)

    def at(self, idx):
        """the level at each sample number"""
        return ((self.l0 + np.searchsorted(self.e, idx, side="right")) & 1).astype(np.uint8)

    def rises(self):
        return self.e[self.l0:: 2]

    def falls(self):
        return self.e[1 - self.l0:: 2]

    def lows(self):
        """every low that begins and ends inside the capture -> (falls, rises), equally long"""
        f, r = self.falls(), self.rises()
        if self.l0 == 0:
            r = r[1:]
        n = min(len(f), len(r))
        return f[:n], r[:n]

    def filtered(self, min_samples):
        """without the pulses shorter than min_samples -> (Line, how many were dropped).
        An edge that comes too soon after the last kept edge cancels it: in a chain of short pulses only the last edge stays,
        and only if the chain changed the level."""
        e = self.e
        if len(e) < 2 or min_samples <= 1:
            return self, 0
        short = np.diff(e) < min_samples
        if not short.any():
            return self, 0
        first = np.concatenate(([True], ~short))            # the first edge of each chain
        start = np.flatnonzero(first)
        size = np.diff(np.concatenate((start, [len(e)])))
        keep = (start + size - 1)[size % 2 == 1]
        return Line(e[keep], self.l0), int((len(e) - len(keep)) // 2)


class Capture:
    def __init__(self, sr, n, lines, trigger_ms=None):
        self.sr, self.n, self.lines, self.trigger_ms = float(sr), int(n), lines, trigger_ms
        self.dropped = {}

    def samples(self, seconds):
        return seconds * self.sr

    def filter(self, probes=None, seconds=GLITCH_S):
        for p in self.lines if probes is None else probes:
            self.lines[p], self.dropped[p] = self.lines[p].filtered(self.samples(seconds) - 1e-6)
        return self

    def last_edge(self):
        return max([int(x.e[-1]) for x in self.lines.values() if len(x.e)] or [0])


def _header(z):
    h = z.read("header").decode("utf-8", "replace")

    def field(name, need=True):
        m = re.search(r"^%s = (\S+)(?: (\S+))?" % name, h, re.M)
        if m is None and need:
            raise CaptureError("the capture's header has no '%s'" % name)
        return m
    m = field("samplerate")
    sr = float(m.group(1)) * {"kHz": 1e3, "MHz": 1e6, "GHz": 1e9, "Hz": 1.0}[m.group(2)]
    t = field("trigger time", need=False)
    return (sr, int(field("total samples").group(1)), int(field("total probes").group(1)), int(field("total blocks").group(1)),
            int(t.group(1)) if t else None)


def read_capture(path, probes):
    """the edges of the wanted probes, read one block at a time"""
    try:
        with zipfile.ZipFile(path) as z:
            sr, total, nprobe, nblk, trig = _header(z)
            names, lines = set(z.namelist()), {}
            for p in probes:
                if p >= nprobe or "L-%d/0" % p not in names:
                    raise CaptureError("probe %d is not in the capture, or the file is cut short (its header names %d probes)" % (p, nprobe))
                parts, base, last, l0, count = [], 0, None, 0, 0
                for k in range(nblk):
                    if "L-%d/%d" % (p, k) not in names:
                        raise CaptureError("the capture is cut short: block %d of %d of probe %d is missing" % (k, nblk, p))
                    b = np.frombuffer(z.read("L-%d/%d" % (p, k)), np.uint8)
                    if not len(b):
                        continue
                    if last is None:
                        l0 = last = int(b[0] & 1)
                    before = np.concatenate(([last], b[:-1] >> 7)).astype(np.uint8)
                    x = b ^ ((b << 1) | before)                       # a 1 where a sample differs from the one before it
                    nz = np.flatnonzero(x)
                    row, bit = np.nonzero(np.unpackbits(x[nz][:, None], axis=1, bitorder="little"))
                    parts.append(nz[row].astype(np.int64) * 8 + bit + base)
                    count += len(row)
                    if count > MAX_EDGES:
                        raise CaptureError("probe %d changes more than %d times: too much to judge" % (p, MAX_EDGES))
                    last = int(b[-1] >> 7)
                    base += 8 * len(b)
                if base < total:
                    raise CaptureError("the capture is cut short: probe %d holds %d of the %d samples its header promises" % (p, base, total))
                e = np.concatenate(parts) if parts else np.zeros(0, np.int64)
                lines[p] = Line(e[e < total], l0)
            return Capture(sr, total, lines, trig)
    except (OSError, zipfile.BadZipFile, zlib.error, EOFError, KeyError, ValueError) as e:
        raise CaptureError("the capture file cannot be read (%s: %s)" % (type(e).__name__, e))


# ------------------------------------------------------------------ the bench record
def read_record(path):
    try:
        with open(path, encoding="utf-8") as f:
            r = json.load(f)
    except (OSError, ValueError) as e:
        raise CaptureError("the bench record cannot be read (%s: %s)" % (type(e).__name__, e))
    if not isinstance(r, dict):
        raise CaptureError("the bench record is not one of bench_run.py's")
    return r


def when(rec):
    """the time main.py was started, seconds since 1970, or None"""
    try:
        return time.mktime(time.strptime(rec["when"], "%Y-%m-%d_%H%M%S"))
    except (KeyError, TypeError, ValueError):
        return None


def reported(rec, name):
    r = rec.get("result")
    return r.get(name) if isinstance(r, dict) else None


def hexbytes(v):
    """hexadecimal text -> bytes, or None. Spaces, commas, colons, dashes and 0x before a byte are accepted"""
    if not isinstance(v, str):
        return None
    s = re.sub(r"[\s,:_-]+", " ", v.strip())
    parts = [re.sub(r"^0[xX]", "", p) for p in s.split(" ") if p]
    s = "".join(p.zfill(2) if len(parts) > 1 else p for p in parts)
    return bytes.fromhex(s) if s and len(s) % 2 == 0 and re.fullmatch(r"[0-9a-fA-F]+", s) else None


# ------------------------------------------------------------------ CRCs, all most significant bit first, starting from 0
def crc_bits(bits, poly, width):
    c, top, mask = 0, width - 1, (1 << width) - 1
    for b in bits:
        c = ((c << 1) & mask) ^ (poly if (c >> top & 1) ^ int(b) else 0)
    return c


def crc7(bits):
    """x^7 + x^3 + 1"""
    return crc_bits(bits, 0x09, 7)


def crc16(data):
    """x^16 + x^12 + x^5 + 1 over bytes"""
    c = 0
    for b in data:
        c = ((c << 8) & 0xFFFF) ^ _T16[c >> 8 ^ b]
    return c


_T16 = [crc_bits([i >> k & 1 for k in range(7, -1, -1)], 0x1021, 16) for i in range(256)]


def msb_int(bits):
    v = 0
    for b in bits:
        v = v << 1 | int(b)
    return v


def bits_of(v, n):
    return [v >> k & 1 for k in range(n - 1, -1, -1)]


# ------------------------------------------------------------------ the report
class Report:
    def __init__(self):
        self.lines, self.good, self.bad, self.seen = [], 0, 0, set()

    def check(self, ok, yes, no=None):
        self.good, self.bad = self.good + bool(ok), self.bad + (not ok)
        self.lines.append("[ok]   " + yes if ok else "[FAIL] " + (no or yes))
        return bool(ok)

    def note(self, text):
        if text not in self.seen:
            self.seen.add(text)
            self.lines.append("[NOTE] " + text)

    @property
    def passed(self):
        return self.bad == 0 and self.good > 0

    def text(self):
        lines = [x if len(x) < 700 else x[:700] + " ..." for x in self.lines] + ["PASS" if self.passed else "FAIL"]
        return "\n".join(lines).encode("ascii", "backslashreplace").decode()


def about(rep, rec, cap, name="", lim=GLITCH_S):
    """what the record and the capture say about themselves: notes only"""
    if rec.get("exit") not in (0, None):
        rep.note("%smain.py ended with exit code %r" % (name, rec.get("exit")))
    if sum(cap.dropped.values()):
        rep.note("%spulses shorter than %.0f ns ignored: %s" % (name, lim * 1e9, ", ".join("probe %d: %d" % kv for kv in sorted(cap.dropped.items()) if kv[1])))
    if cap.last_edge() > cap.n - cap.samples(1e-3) and cap.last_edge():
        rep.note("%sa wire still changes in the last millisecond of the capture: it may have ended before the run did" % name)
    if cap.n / cap.sr < float(rec.get("seconds") or 0) - 5:
        rep.note("%sthe capture lasts %.1f s, the run took %.1f s: it may not hold all of it" % (name, cap.n / cap.sr, float(rec["seconds"])))
    w = when(rec)
    if w is not None and cap.trigger_ms:
        d = cap.trigger_ms / 1e3 - w
        if d < -600 or d > float(rec.get("seconds") or 0) + 120:
            rep.note("%sBENCH: the capture is dated %.0f s after the record: check that the two belong together" % (name, d))


def best(reports):
    """several readings of one capture (the sample points differ): the first that passes, else the one that got furthest"""
    top = None
    for r in reports:
        if r.passed:
            return r
        if top is None or (r.good - r.bad) > (top.good - top.bad):
            top = r
    return top


def refuse(text):
    r = Report()
    r.check(False, "", text)
    return r


def cli(judge, argv, records=1, usage="", opts=()):
    """<record.json> ... <capture.dsl> ... -> prints the report, returns the exit code"""
    kw, files = {}, []
    argv = list(argv)
    while argv:
        a = argv.pop(0)
        name = a[2:].replace("-", "_") if a.startswith("--") else None
        if name in opts and argv:
            kw[name] = argv.pop(0)
        elif name:
            files = []
            break
        else:
            files.append(a)
    js = [f for f in files if f.lower().endswith(".json")]
    caps = [f for f in files if not f.lower().endswith(".json")]
    if len(js) != records or len(caps) != records or set(kw) != set(opts):
        print("usage: " + usage)
        return 2
    try:
        rep = judge([read_record(f) for f in js], caps, **kw)
    except CaptureError as e:
        rep = refuse("BENCH: %s. Nothing can be judged from it" % e)
    except Exception:                                   # a fault of the judge's own must not look like a verdict
        traceback.print_exc()
        print("JUDGE ERROR: no verdict")
        return 3
    sys.stdout.write(rep.text() + "\n")
    return 0 if rep.passed else 1
