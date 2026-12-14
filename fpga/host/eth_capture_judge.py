"""eth_capture_judge.py -- judge a DSLogic capture of the 10BASE-T program's TD+ / TD- with
test/run_10baset.py's own judges, and write the bench record.

The capture: DSView's own .dsl (a zip: `header` + per-probe bit blocks `L-<probe>/<block>`, one bit per
sample, LSB first), probe 0 = TD+, probe 1 = TD-, any sample rate DSView records in its header.

Per burst of TD+ edges (bursts are > 1 ms apart): the two lines are re-sampled at the chip clock
(60 MHz, fpga/board.yaml), mid-cycle, from the burst's first TD+ edge (the pads' drive start, as the
switchboard sim's dump starts one cycle after the release); the result is the one-byte-per-cycle dump
run_10baset's judges read (bit 1 = TD+, bit 2 = TD-). Then: frame_judge (the Manchester decoder, the
60 host bytes, the FCS by zlib.crc32 and its residue, TD- the complement of TD+), non-vacuity, TP_IDL.
Also reported: the TD+ pulse widths (half-bit 50 ns, full bit 100 ns at 10 Mb/s).

Usage: python fpga/host/eth_capture_judge.py <capture.dsl> [--bit FILE] [--config FILE] [--record FILE]
PASS: at least one burst, and every burst carries the frame with no problem.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import tempfile
import time
import zipfile

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "test"))
CHIP_HZ = 60e6
BURST_GAP_S = 1e-3


def sha256(path):
    if not path or not os.path.isfile(path):
        return None
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for blk in iter(lambda: fh.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def read_dsl(path):
    z = zipfile.ZipFile(path)
    hdr = z.read("header").decode()
    m = re.search(r"samplerate = ([\d.]+) (k|M|G)?Hz", hdr)
    sr = float(m.group(1)) * {"k": 1e3, "M": 1e6, "G": 1e9, None: 1}[m.group(2)]
    nblk = int(re.search(r"total blocks = (\d+)", hdr).group(1))

    def edges(probe):
        out, base, prev, first = [], 0, None, None
        for b in range(nblk):
            bits = np.unpackbits(np.frombuffer(z.read("L-%d/%d" % (probe, b)), np.uint8),
                                 bitorder="little")
            if first is None:
                first = int(bits[0])
            if prev is not None and bits[0] != prev:
                out.append(base)
            out.extend((np.nonzero(np.diff(bits))[0] + 1 + base).tolist())
            prev = bits[-1]
            base += len(bits)
        return np.array(out, np.int64), first, base

    return sr, edges(0), edges(1), hdr


def level(e, l0, idx):
    return (l0 + np.searchsorted(e, idx, side="right")) & 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("capture")
    ap.add_argument("--bit", default=os.path.join(ROOT, "fpga", "build", "pa100t_bench", "pa100t_bench.bit"))
    ap.add_argument("--config", default=os.path.join(ROOT, "fpga", "bench", "switchboard", "progs",
                                                     "10baset", "config.json"))
    ap.add_argument("--record")
    a = ap.parse_args()
    cwd = os.getcwd()
    os.chdir(os.path.join(ROOT, "test"))            # run_10baset's imports are test/-relative
    import run_10baset as E
    os.chdir(cwd)

    sr, (e0, l0, n), (e1, l1, _n1), _hdr = read_dsl(a.capture)
    print("capture %s: %d samples at %.0f MHz (%.3f s); TD+ edges %d, TD- edges %d"
          % (os.path.basename(a.capture), n, sr / 1e6, n / sr, len(e0), len(e1)))
    if len(e0) == 0:
        print("*** no edge on TD+")
        print("HW-ETH: FAILED")
        return 1
    gaps = np.nonzero(np.diff(e0) > sr * BURST_GAP_S)[0]
    starts = [0] + (gaps + 1).tolist()
    ends = gaps.tolist() + [len(e0) - 1]
    tmp = tempfile.mkdtemp(prefix="pe_ethcap_")
    bursts = []
    for k, (s, t) in enumerate(zip(starts, ends)):
        a0, b0 = e0[s], e0[t]
        ncyc = int((b0 - a0) / sr * CHIP_HZ) + 40
        idx = a0 + np.round(np.arange(ncyc) * sr / CHIP_HZ + sr / (2 * CHIP_HZ)).astype(np.int64)
        dump = os.path.join(tmp, "burst%d.bin" % k)
        with open(dump, "wb") as fh:
            fh.write(((level(e0, l0, idx) << 1) | (level(e1, l1, idx) << 2)).astype(np.uint8).tobytes())
        p, frs = E.frame_judge(dump, first=True)
        good = [f for f in frs if len(f) == 64 and f[:60] == E.FRAME]
        rec = dict(t_ms=round(a0 / sr * 1e3, 3), cycles=ncyc, problems=list(p))
        if good:
            f = good[0]
            rec.update(frame=E.parse_eth(f), fcs=f[-4:].hex(), nonvacuity=bool(E.nonvacuity(f)),
                       tp_idl_cycles=E.tpidl(dump, f))
            if not rec["nonvacuity"]:
                rec["problems"].append("NON-VACUITY")
            if rec["tp_idl_cycles"] is None or not 15 <= rec["tp_idl_cycles"] <= 22:
                rec["problems"].append("TP_IDL %s, want 15..22" % rec["tp_idl_cycles"])
        elif not p:
            rec["problems"].append("no frame carried the host's 60 bytes")
        w = np.round(np.diff(e0[s:t + 1]) / sr * 1e9).astype(int)
        hv, hc = np.unique(w, return_counts=True)
        rec["td_plus_widths_ns"] = {int(v): int(c) for v, c in zip(hv, hc) if c > 2}
        bursts.append(rec)
        print("  burst %d at %.3f ms: %s FCS %s, non-vacuity %s, TP_IDL %s; widths %s; problems %s"
              % (k, rec["t_ms"], rec.get("frame"), rec.get("fcs"), rec.get("nonvacuity"),
                 rec.get("tp_idl_cycles"), rec["td_plus_widths_ns"], rec["problems"] or "none"))
    ok = bool(bursts) and all(not b["problems"] for b in bursts)
    verdict = "PASS" if ok else "FAILED"
    print("HW-ETH: %d/%d bursts carry the frame -- %s" % (sum(not b["problems"] for b in bursts),
                                                           len(bursts), verdict))
    if a.record:
        out = dict(
            what="10BASE-T TX through the bench switchboard, captured on the DSLogic (TD+ = J11 A20 = "
                 "probe 0, TD- = SD CLK AA20 = probe 1), judged by test/run_10baset.py's frame_judge / "
                 "nonvacuity / tpidl on the capture re-sampled at the chip clock",
            judged=time.strftime("%Y-%m-%dT%H:%M:%S"),
            capture=os.path.relpath(os.path.abspath(a.capture), ROOT).replace("\\", "/"),
            capture_sha256=sha256(a.capture), samplerate_hz=sr, samples=int(n),
            bitstream_sha256=sha256(a.bit), config=os.path.relpath(a.config, ROOT).replace("\\", "/"),
            config_sha256=sha256(a.config), bursts=bursts, verdict=verdict)
        with open(a.record, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(out, fh, indent=2)
            fh.write("\n")
        print("  record: %s" % a.record)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
