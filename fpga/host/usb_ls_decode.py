"""usb_ls_decode -- decode USB low-speed packets from a DSView logic-analyser capture.

Reads a .dsl capture of D+ and D- (any two probes), recovers the line states (J, K, SE0),
NRZI-decodes and bit-unstuffs each packet between SYNC and end-of-packet, and prints one line per
packet: its start time, PID name, the bytes (SYNC first), and for tokens and data packets the CRC5 /
CRC16 check. Independent of the chip's own USB receive logic and of the bench host tools: it only
needs the capture.

    python fpga/host/usb_ls_decode.py <capture.dsl> [--dp N] [--dm N] [--from-us T] [--to-us T]

Without --dp / --dm the two probes are chosen from the idle levels: on a low-speed bus the idle
state J is D- high and D+ low.

Used for the USB GET_DESCRIPTOR run (fpga/bench/switchboard/captures/usb_desc8_2026-12-23_hwsb5.dsl,
its output beside it as usb_desc8_2026-12-23_hwsb5_decode.txt).
"""
from __future__ import annotations

import argparse
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from capture_judge import read_dsl, dsl_header  # noqa: E402

LS_BPS = 1.5e6
PIDS = {0xE1: "OUT", 0x69: "IN", 0xA5: "SOF", 0x2D: "SETUP", 0xC3: "DATA0", 0x4B: "DATA1",
        0xD2: "ACK", 0x5A: "NAK", 0x1E: "STALL", 0x3C: "PRE"}
J, K, SE0, SE1 = "J", "K", "0", "1"


def crc5_ok(bits11, crc5):
    """USB token CRC5 (poly x^5 + x^2 + 1, init 11111, inverted) over the 11 address / endpoint
    bits in wire order; `crc5` as received, LSB first."""
    reg = 0x1F
    for b in bits11:
        reg = (reg >> 1) ^ 0x14 if (reg ^ b) & 1 else reg >> 1
    return (reg ^ 0x1F) == crc5


def crc16(data):
    """USB data CRC16 (poly 0x8005, reflected, init 0xFFFF, xorout 0xFFFF), returned as sent (LSB byte first)."""
    reg = 0xFFFF
    for byte in data:
        for i in range(8):
            fb = (reg ^ (byte >> i)) & 1
            reg >>= 1
            if fb:
                reg ^= 0xA001
    reg ^= 0xFFFF
    return bytes((reg & 0xFF, reg >> 8))


def segments(sr, edges, dp, dm, total):
    """[(start sample, end sample, state)] of the differential line, glitches < 1/3 bit merged away."""
    e_dp, l_dp = edges[dp]
    e_dm, l_dm = edges[dm]
    cuts = np.unique(np.concatenate(([0], e_dp, e_dm)))
    lv_dp = (l_dp + np.searchsorted(e_dp, cuts, side="right")) & 1
    lv_dm = (l_dm + np.searchsorted(e_dm, cuts, side="right")) & 1
    ends = np.append(cuts[1:], total)
    name = {(0, 1): J, (1, 0): K, (0, 0): SE0, (1, 1): SE1}
    thr = sr / LS_BPS / 3.0
    out = []
    for s, e, p, m in zip(cuts.tolist(), ends.tolist(), lv_dp.tolist(), lv_dm.tolist()):
        st = name[(p, m)]
        if out and (e - s < thr or out[-1][2] == st):
            out[-1][1] = e                      # a glitch, or the same state: extend the previous
            continue
        out.append([s, e, st])
    return out


def packets(sr, segs):
    """yield (start sample, [line symbols]) for every run of J/K symbols that ends in SE0."""
    bt = sr / LS_BPS
    syms, start = [], None
    for s, e, st in segs:
        if st in (J, K):
            if start is None:
                if st != K:
                    continue                    # idle J: a packet starts on the first K of SYNC
                start = s
            syms += [st] * max(1, int(round((e - s) / bt)))
        else:
            if start is not None and syms:
                yield start, syms
            syms, start = [], None


def decode(syms):
    """NRZI (a 1 is no change), bit unstuffing after six 1s, bytes LSB first."""
    bits, prev, ones, skip = [], J, 0, False
    for s in syms:
        b = 1 if s == prev else 0
        prev = s
        if skip:
            skip = False
            ones = 0
            continue                            # the stuffed 0
        bits.append(b)
        ones = ones + 1 if b else 0
        if ones == 6:
            skip = True
    n = len(bits) // 8
    return bits, bytes(sum(bits[8 * i + j] << j for j in range(8)) for i in range(n))


def describe(bits, data):
    if len(data) < 2:
        return " ".join("%02X" % x for x in data)
    pid = data[1]
    name = PIDS.get(pid, "PID?%02X" % pid)
    hexs = " ".join("%02X" % x for x in data)
    if name in ("OUT", "IN", "SETUP", "SOF") and len(data) >= 4:
        f = bits[16:27]
        c5 = sum(bits[27 + i] << i for i in range(5))
        return "%-5s %s crc5=%s" % (name, hexs, "ok" if crc5_ok(f, c5) else "BAD")
    if name in ("DATA0", "DATA1") and len(data) >= 4:
        body, crc = data[2:-2], data[-2:]
        ok = crc16(body) == crc
        return "%-5s %s data=%s crc=%s %s" % (name, hexs, " ".join("%02X" % x for x in body),
                                              " ".join("%02X" % x for x in crc), "ok" if ok else "BAD")
    return "%-5s %s" % (name, hexs)


def pick_probes(path):
    """(dp, dm) from the idle levels: of the probes that toggle, D- is high and D+ low for most
    of the capture (idle J on a low-speed bus)."""
    n = dsl_header(__import__("zipfile").ZipFile(path))["nprobe"]
    _sr, edges, total = read_dsl(path, list(range(n)))
    frac = {}
    for p in range(n):
        e, first = edges[p]
        if len(e) < 16:
            continue
        b = np.concatenate(([0], e, [total]))
        runs = np.diff(b)
        frac[p] = runs[(1 - first)::2].sum() / total if first == 0 else runs[0::2].sum() / total
    hi = [p for p, f in frac.items() if f > 0.5]
    lo = [p for p, f in frac.items() if f <= 0.5]
    if len(hi) != 1 or len(lo) != 1:
        raise SystemExit("cannot tell D+ from D-: give --dp and --dm (time high per probe: %s)"
                         % {p: round(f, 3) for p, f in frac.items()})
    return lo[0], hi[0]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("capture")
    ap.add_argument("--dp", type=int)
    ap.add_argument("--dm", type=int)
    ap.add_argument("--from-us", type=float, default=0.0)
    ap.add_argument("--to-us", type=float, default=float("inf"))
    a = ap.parse_args(argv)
    dp, dm = (a.dp, a.dm) if a.dp is not None and a.dm is not None else pick_probes(a.capture)
    sr, edges, total = read_dsl(a.capture, [dp, dm])
    print("sr=%d Hz, samples=%d, %.1f ms, D+ probe %d, D- probe %d" % (sr, total, total / sr * 1e3, dp, dm))
    for start, syms in packets(sr, segments(sr, edges, dp, dm, total)):
        t = start / sr * 1e6
        if not a.from_us <= t <= a.to_us:
            continue
        bits, data = decode(syms)
        print("t=%10.1f us  %s" % (t, describe(bits, data)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
