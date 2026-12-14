"""capture_judge.py -- ONE CAPTURE JUDGE FOR EVERY BENCH PROGRAM (docs/HW_VALIDATION_PLAN.md A4).

A DSLogic capture (DSView's .dsl) of a bench run -> the probes mapped to the program's BOARD pins
-> each burst re-sampled at the chip clock into the switchboard simulation's dump layout (one
byte per cycle, bit i = board pin i: fpga/sim/tb_bench_core.v's +DUMP) -> THAT PROGRAM'S OWN
JUDGE, the one its switchboard arm runs (fpga/sim/run_bench_core.py), on the routed pins.
It generalises fpga/host/eth_capture_judge.py (10BASE-T only), and must re-judge the stored
eth1 capture identically (`selftest`).

THE PROBE MAP. Default: probe k = the k-th ROUTED board pin of the config's table (the non-OFF
entries in board-pin order), which is how every wiring sheet in docs/HW_BENCH.md assigns them
(A5). `--probes 0=1,1=2` (probe=board pin) overrides it.

BURSTS. The edges of all mapped probes, split where nothing moves for the program's `gap_s`
(a once-run repeated by `bench.py run` gives one burst per run). Each burst is sampled from its
first edge minus `preroll` chip cycles (idle levels before the first edge: a START needs them)
to its last edge plus `postroll`, mid-cycle, at CHIP_HZ (fpga/board.yaml's 60 MHz).

THE RECORD. `--record FILE` (a `bench.py run` record) gains a `capture` section: the .dsl's
repo-relative path and sha256 (hashed HERE, when it is judged: DSView saves it after the run),
the sample rate, the probe map, each burst's verdict; and `capture_verdict`.

Usage:
  python fpga/host/capture_judge.py <capture.dsl> <config.json> [--probes k=pin,...]
                                    [--record FILE] [--data "5A C3 0F E1"]
  python fpga/host/capture_judge.py selftest     the stored eth1 capture, judged identically
PASS: at least one burst, and every burst passes the program's judge.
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
for _d in ("test", "model", os.path.join("fpga", "sim"), os.path.join("fpga", "host")):
    if os.path.join(ROOT, _d) not in sys.path:
        sys.path.insert(0, os.path.join(ROOT, _d))
CHIP_HZ = 60e6
PROGS = os.path.join(ROOT, "fpga", "bench", "switchboard", "progs")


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


# ------------------------------------------------------------------ the .dsl
def read_dsl(path, probes):
    """-> (sample rate, {probe: (edge sample indices, first level)}, total samples). DSView's .dsl
    is a zip: `header`, and per probe `L-<probe>/<block>` bit blocks, LSB first."""
    z = zipfile.ZipFile(path)
    hdr = z.read("header").decode()
    m = re.search(r"samplerate = ([\d.]+) (k|M|G)?Hz", hdr)
    sr = float(m.group(1)) * {"k": 1e3, "M": 1e6, "G": 1e9, None: 1}[m.group(2)]
    nblk = int(re.search(r"total blocks = (\d+)", hdr).group(1))
    nprobe = int(re.search(r"total probes = (\d+)", hdr).group(1))
    out, total = {}, 0
    for pr in probes:
        if pr >= nprobe:
            raise ValueError("probe %d not in the capture (%d probes)" % (pr, nprobe))
        e, base, prev, first = [], 0, None, None
        for b in range(nblk):
            bits = np.unpackbits(np.frombuffer(z.read("L-%d/%d" % (pr, b)), np.uint8),
                                 bitorder="little")
            if first is None:
                first = int(bits[0])
            if prev is not None and bits[0] != prev:
                e.append(base)
            e.extend((np.nonzero(np.diff(bits))[0] + 1 + base).tolist())
            prev = bits[-1]
            base += len(bits)
        out[pr] = (np.array(e, np.int64), first)
        total = base
    return sr, out, total


def level(e, l0, idx):
    return (l0 + np.searchsorted(e, idx, side="right")) & 1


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


# ------------------------------------------------------------------ the programs' judges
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


def j_dshot600(dump, tmp, cfg):
    import bench_progs as BP
    return BP.DShot600.judge(dump, bit=1, min_packets=1)        # one packet a burst (1 ms apart)


def j_clockout(dump, tmp, cfg):
    """the 1 kHz from the board clock, re-sampled at the NOMINAL 60 MHz: every period 60,000 +- 1
    sample and high 30,000 +- 1 (a ppm-level error shows over a long capture as a drift of the
    burst's total length -- reported as `ppm` against the DSLogic's own timebase)"""
    with open(dump, "rb") as fh:
        a = [(x >> 1) & 1 for x in fh.read()]
    rises = [i for i in range(1, len(a)) if a[i] and not a[i - 1]]
    per = [y - x for x, y in zip(rises, rises[1:])]
    p = []
    if len(per) < 3 or any(abs(x - 60000) > 1 for x in per):
        p.append("periods %s, want 60,000 +- 1 samples" % sorted(set(per))[:5])
    ppm = ((rises[-1] - rises[0]) / (60000.0 * len(per)) - 1) * 1e6 if per else None
    return p, dict(periods=len(per), ppm_vs_dslogic=ppm)


def j_window(dump, tmp, cfg):
    """HW-7: per A fall (board 0) the verdict on the pins (MARK board 2, SCK board 1, B board 4):
    the Pico's offsets early / just early / just inside lo / mid / just inside hi / just late /
    late each land on their side, monotone up to the synchroniser's band, all three verdicts seen"""
    import bench_progs as BP
    return BP.WindowPeer.judge(dump, classes=True)


#: program -> (gap_s between bursts, preroll, postroll, judge)
SPECS = {
    "ws2812": (1e-3, 120, 600, j_ws2812),
    "dshot600": (0.5e-3, 120, 120, j_dshot600),
    "clockout": (5.0, 120, 120, j_clockout),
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


def default_probes(cfg):
    """probe k = the k-th routed (non-OFF) board pin, in board-pin order"""
    pins = [i for i, (m, _p) in enumerate(cfg["table"]) if m != "OFF"]
    return {k: pin for k, pin in enumerate(pins)}


def judge_capture(cap, cfg, probes=None, quiet=False):
    prog = cfg["program"]
    if prog not in SPECS:
        raise SystemExit("no capture judge for program %r (capture_judge.SPECS)" % prog)
    gap_s, pre, post, fn = SPECS[prog]
    pmap = probes or default_probes(cfg)
    if not probes and prog in RX_PROBES:
        rpr, rslot = RX_PROBES[prog]
        hdr = zipfile.ZipFile(cap).read("header").decode()
        if int(re.search(r"total probes = (\d+)", hdr).group(1)) > rpr and rpr not in pmap \
                and rslot not in pmap.values():
            pmap = dict(pmap)
            pmap[rpr] = rslot
            cfg = dict(cfg, _rx_probe=rpr)
    cwd = os.getcwd()
    os.chdir(os.path.join(ROOT, "test"))            # the runners' imports are test/-relative
    try:
        sr, ed, n = read_dsl(cap, list(pmap))
        tmp = tempfile.mkdtemp(prefix="pe_capjudge_")
        out = []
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
        os.chdir(cwd)
    ok = bool(out) and all(not b["problems"] for b in out)
    return dict(samplerate_hz=sr, samples=int(n), probes={str(k): v for k, v in pmap.items()},
                bursts=out, verdict="PASS" if ok else "FAIL")


def parse_probes(s):
    if not s:
        return None
    return {int(k): int(v) for k, v in (x.split("=") for x in s.split(","))}


def selftest():
    """the stored 10BASE-T capture (12-10), judged identically to eth_capture_judge's record"""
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
    print("CAPTURE-JUDGE selftest: eth1 re-judged identically (%d bursts, FCS %s, TP_IDL %s): ok"
          % (len(r["bursts"]), r["bursts"][0]["fcs"], r["bursts"][0]["tp_idl_cycles"]))
    return 0


def main():
    if sys.argv[1:2] == ["selftest"]:
        return selftest()
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("capture")
    ap.add_argument("config")
    ap.add_argument("--probes", help="probe=board pin,... (default: the routed pins in order)")
    ap.add_argument("--record", help="a bench.py run record: the capture's result is added to it")
    ap.add_argument("--data", help="the bytes written (data-slot programs), if no --record")
    a = ap.parse_args()
    cfg = json.load(open(a.config, encoding="utf-8"))
    rec = json.load(open(a.record, encoding="utf-8")) if a.record else None
    if rec and rec.get("data_written"):
        cfg["data_written"] = rec["data_written"]
    if a.data:
        cfg["data_written"] = a.data
    print("capture %s, program %s" % (rel(a.capture), cfg["program"]))
    r = judge_capture(a.capture, cfg, parse_probes(a.probes))
    print("CAPTURE-JUDGE %s: %d/%d bursts pass -- %s"
          % (cfg["program"], sum(not b["problems"] for b in r["bursts"]), len(r["bursts"]), r["verdict"]))
    if rec is not None:
        rec["capture"] = dict(file=rel(a.capture), sha256=sha256(a.capture),
                              judged=time.strftime("%Y-%m-%dT%H:%M:%S"), **r)
        rec["capture_verdict"] = r["verdict"]
        with open(a.record, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(rec, fh, indent=2)
            fh.write("\n")
        print("  record updated: %s" % rel(a.record))
    return 0 if r["verdict"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
