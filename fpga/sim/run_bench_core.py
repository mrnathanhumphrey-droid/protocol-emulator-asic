"""THE BENCH SWITCHBOARD, SIMULATION GATE (docs/BENCH_SWITCHBOARD.md §3.1-3.2, §4 step 2).

fpga/sim/tb_bench_core.v runs fpga/rtl/pe_bench_core.v -- the chip inside, src/ unchanged -- with
every command driven on its UART by the bench (BREAK + load, 'R', 'F', 'G', '?') and a model of the
board's 8 pins. Track 0 programs go through it, each judged by ITS OWN gate's judge:

ARMS
  spiflash  test/run_spiflash.py's image; table SCK -> J11 B20, MOSI -> J11 A20, CS -> AA20 (PP),
            MISO <- AB18 (IN); tb_t0's flash peer, adapted to the board pins. Judge (run_spiflash's
            host judge): >= 3 complete READ JEDEC ID replies on the PC UART, each EF 40 18; the peer
            saw 9F three times; and the PC's bytes == the same program's lane-0 RX on tb_t0 (the
            recording run), first 9. Also: a second load clears the table (+RELOADCHK).
  10baset   test/run_10baset.py's image with its push schedule from 'F'; TD+ -> J11 A20, TD- ->
            AA20 (PP). Judged on the ROUTED PINS (the bench's one-byte-per-cycle dump of the board
            lines) by run_10baset's own judges: frame_judge (the Manchester decoder, the 60 host
            bytes, the FCS by zlib.crc32 and its residue), non-vacuity, TP_IDL 15..22 cycles.
  ADDED 12-10 (bench_feed._programs() holds each table; each judged by ITS OWN runner's judge on
  the routed pins, the bench dump remapped to the runner's tb_t0 dump layout by `remap`):
  nec          run_nec baseband: OUT -> J11 A20 (PP). sigrok ir_nec: leader, address 00, command 45.
  nec_carrier  run_nec carrier: OUT -> J11 A20 (PP). carrier_judge: period 1580 +- 6, envelope.
  i2s          run_i2s: BCLK -> J11 B20, SD -> J11 A20, WS -> AA20 (PP). receiver_judge + sigrok i2s.
  mdio         run_mdio: MDC -> J11 B20 (PP), MDIO <-> AB21 (OD, its 4.7k pull-up); tb_t0's PHY
               (PEER 4) on those pins. host_judge on the PC's bytes, the PHY saw the write first,
               sigrok mdio, and PC == tb_t0's lane-0 RX (first 12).
  i2cread      run_i2cread (plain arm): SCL <-> J11 B20, SDA <-> J11 A20 (OD, modelled pull-ups,
               +PULLUP=03); tb_t0's 24C02-style target (PEER 6). host_judge, sigrok i2c, UM10204
               Sm timing, PC == tb_t0's lane-0 RX (first 10). Its schedule is LAGGED 1500 cycles
               (bench_feed.lagged: the clocked shifts park on the observed SCL rise, later through
               the registered pads; with no lag the run is red, TX-full, measured 12-10).
  onewire      run_onewire's fpga arm (READ ROM, RISE 2 us): DQ <-> AB21 (OD, its 4.7k), sense
               uio[3] <- AB18 (IN), AB18 JUMPERED to AB21 on the bench; test/ds18b20_model.v on that
               net (PEER 10). Recorded on tb_onewire (bench_feed._ow_record). run_onewire.judge,
               every check, on the bench's output + the PC's bytes; PC == tb_onewire's OW-RX.
  `--arm NAME` (repeatable) runs only those pass arms: no must-fires, no GATE token.
  Every pass arm also needs the bench's own verdict: every refusal answered 'E', every readback as
  sent, no monitor failure (a pad driven where the table did not enable it, during a load, at the
  wrong level, or against the peer), status after the run with no underrun, no TX-full, no
  CONFIG_ERR, no late push, and the 'S' trailer.
MUST-FIRES (each must be red for ITS OWN reason, the bench's tag)
  offdrive  core MF=1: board pin 7 (OFF in the table) driven while running     -> UNENABLED
  loaddrive core MF=2: every pad driven with the load byte                      -> LOADDRIVE
  badck     core MF=3: 'R' / 'F' checksums ignored (refusal block only)         -> RCK and FCK
  in8       core MF=4: the table check off, IN on chip pin 9 accepted           -> IN8
  txfull    MF=0, the spiflash schedule with 4 extra pushes behind the prefill  -> TXFULL
            (bench_feed.overfill; the sticky TX-full bit read back by '?')
POSITIVE TOKEN: `GATE bench-core: PASSED`.

HOW THE SCHEDULE IS MADE: fpga/sim/bench_feed.py (recorded on tb_t0 by fpga/sim/pushlog_mon.v,
a second iverilog root; see its docstring for what is UNVERIFIED).

RUN 12-10: GATE bench-core PASSED (2.8 min, 1 core, 58 MB peak) after two testbench fixes (a
nested-comment typo; the dump now starts one cycle after the release, past the registered pads). The engine is iverilog (the Track 0 benches' engine),
not fpga_engine's Verilator: fpga/sim/run_fpga_loader.py's Verilator path is not wired here.
⚠ IMAGES: written under the run_spiflash / run_10baset scratch-generator ids (the identical bytes
those runners write); a `run_bench_core` entry in test/sim_run.py SCRATCH_GENERATORS is owed --
that file was out of this draft's scope.
⚠ SIZE (an estimate, not a measurement): one process at a time, one core. tb_t0 runs ~8,000
cycles/s (test/t0_common.SIM_CPS); a pass arm here is ~2 x 82 k cycles of UART load at the bench's
16-cycle bit + ~4 k of chip load + the run (9 k / 12 k) + readbacks, ~100-190 k cycles, so tens of
seconds each if the chip-in-reset cycles run no slower; 2 recording runs + 7 bench runs + 6 builds.
iverilog's memory on these benches: 48 MB measured for tb_fpga_loader (run_fpga_loader's notes).
Usage: python fpga/sim/run_bench_core.py [--arm NAME ...]
"""
from __future__ import annotations

import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "test"))
sys.path.insert(0, HERE)
import t0_common as T                    # noqa: E402
import sim_run                           # noqa: E402
from toolchain import banner, tool       # noqa: E402
import bench_feed as BF                  # noqa: E402
import run_spiflash as SF                # noqa: E402
import run_10baset as E                  # noqa: E402
import run_nec as NEC                    # noqa: E402
import run_i2s as I2S                    # noqa: E402
import run_mdio as MD                    # noqa: E402
import run_i2cread as IC                 # noqa: E402
import run_onewire as RO                 # noqa: E402
import bench_progs as BP                 # noqa: E402
sys.path.insert(0, os.path.join(ROOT, "fpga", "host"))
import part_judges as PJ                 # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

TOP = "tb_bench_core"
SRCS = ["fpga/sim/tb_bench_core.v", "fpga/rtl/pe_bench_core.v", "test/ds18b20_model.v"] + T.RTL
#: the bench's simulated UART (tb_bench_core.v: SIM_UART_DIV) -- for the timeout estimate only
SIM_UART_DIV = 16


def build(tmp, mf):
    out = os.path.join(tmp, "tb_bench_core_mf%d.vvp" % mf)
    r = T.run([tool("iverilog"), "-g2012", "-I", ROOT, "-o", out, "-s", TOP,
               "-P%s.MF=%d" % (TOP, mf)] + SRCS)
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (out, (r.stdout + r.stderr)[-600:]))
    return out


def est_cycles(runcyc, loads):
    """UART loads (515 bytes x 10 bits) + the chip's load (7 a byte) + the run + slack"""
    return loads * 515 * 10 * SIM_UART_DIV + 512 * 7 + runcyc + 100000


def sim(vvp, img, plus, cycles):
    args = [vvp] + (["+IMG=%s" % img] if img else []) + list(plus)
    r = T.run(sim_run.vvp(args, images=[img] if img else []), timeout=T.sim_timeout(cycles))
    out = r.stdout + r.stderr
    stl = re.search(r"^STATUS .*$", out, re.M)
    return {"out": out,
            "ok": any(l.startswith("BENCH-CORE: ok") for l in out.splitlines()),
            "end": "\nEND" in out,
            "fails": re.findall(r"^\*\*\* BENCH-FAIL (\w+):", out, re.M),
            "failtxt": [l.strip() for l in out.splitlines() if l.startswith("*** BENCH-FAIL")],
            "pcrx": [int(x, 16) for x in re.findall(r"^PCRX ([0-9a-f]{2})$", out, re.M)],
            "cmds": re.findall(r"^SPICMD \d+ ([0-9a-f]{2})$", out, re.M),
            "status": stl.group(0) if stl else None}


def run_args(d, feedfile, nentries, extra=()):
    tb = ["+T%d=%02x" % (i, b) for i, b in enumerate(d["table"])]
    return (["+FEED=%s" % feedfile, "+FEEDN=%d" % nentries, "+RUNCYC=%d" % d["ncyc"]]
            + tb + d["bench_plus"] + list(extra))


def bench_problems(res):
    p = []
    if not res["end"]:
        p.append("the bench did not finish")
    if not res["ok"] or res["fails"]:
        p.append("bench: %s" % ("; ".join(res["failtxt"][:3]) or "no BENCH-CORE: ok line"))
    return p


def spiflash_judge(res, direct_rx):
    """run_spiflash's host judge on the PC's bytes, + the peer, + the direct run's bytes"""
    p = SF.host_judge({"rx": [(0, x, 0) for x in res["pcrx"]]})
    if res["cmds"][:3] != ["9f"] * 3:
        p.append("the flash saw commands %s, want 9f x 3" % res["cmds"][:3])
    if res["pcrx"][:9] != direct_rx[:9]:
        p.append("the PC's bytes %s != tb_t0's lane-0 RX %s (first 9)"
                 % (" ".join("%02X" % x for x in res["pcrx"][:9]),
                    " ".join("%02X" % x for x in direct_rx[:9])))
    return p


def eth_judge(dump):
    p, frs = E.frame_judge(dump, first=True)
    good = [f for f in frs if len(f) == 64 and f[:60] == E.FRAME]
    if good:
        f = good[0]
        print("    routed pins: frame %s, FCS %s" % (E.parse_eth(f), f[-4:].hex()))
        if not E.nonvacuity(f):
            p.append("NON-VACUITY: a flipped payload bit still passes the FCS check")
        tp = E.tpidl(dump, f)
        print("    TP_IDL: %s cycles after the last bit (15..22)" % tp)
        if tp is None or not 15 <= tp <= 22:
            p.append("TP_IDL %s cycles, want 15..22" % tp)
    return p


def remap(src, dst, bits):
    """the bench's dump (bit i = board pin i) -> the RUNNER'S OWN dump layout, so its judge reads
    the routed pins exactly where its tb_t0 dump put the chip's: bits = {runner bit: board pin}.
    Only the named bits are carried; the rest are 0."""
    tab = bytes(sum(((x >> bp) & 1) << db for db, bp in bits.items()) for x in range(256))
    with open(src, "rb") as fh:
        raw = fh.read()
    with open(dst, "wb") as fh:
        fh.write(raw.translate(tab))
    return dst


def pc_vs_direct(res, direct_rx, n):
    """the PC's bytes == the same program's lane-0 RX on tb_t0 (the recording run), first n"""
    if len(direct_rx) < n:
        return ["the recording run pushed %d lane-0 bytes, want >= %d" % (len(direct_rx), n)]
    if res["pcrx"][:n] != direct_rx[:n]:
        return ["the PC's bytes %s != tb_t0's lane-0 RX %s (first %d)"
                % (" ".join("%02X" % x for x in res["pcrx"][:n]),
                   " ".join("%02X" % x for x in direct_rx[:n]), n)]
    return []


def nec_judge(res, d, dump, tmp):
    """run_nec's baseband judge (sigrok ir_nec) on the routed pin: OUT -> J11 A20 = its bit 1"""
    j = remap(dump, os.path.join(tmp, "nec_judge.bin"), {1: 1})
    p, txt = NEC.nec_judge(j)
    print("    sigrok ir_nec: %s" % " | ".join(txt[:8]))
    return p


def nec_carrier_judge(res, d, dump, tmp):
    """run_nec's carrier judge (period 1580 +- 6, the envelope's first 39 units), bit 1"""
    j = remap(dump, os.path.join(tmp, "nec_carrier_judge.bin"), {1: 1})
    p, per, env = NEC.carrier_judge(j)
    print("    carrier period %s cycles; envelope %s" % (per, "".join(map(str, env))))
    return p


def i2s_judge(res, d, dump, tmp):
    """run_i2s's receiver + sigrok i2s, on its PEER 8 layout: BCLK bit 1 <- board 0, SD bit 2 <-
    board 1, WS bit 3 <- board 2"""
    j = remap(dump, os.path.join(tmp, "i2s_judge.bin"), {1: 0, 2: 1, 3: 2})
    rp, got = I2S.receiver_judge(j)
    sp, lines = I2S.sigrok_judge(j)
    print("    receiver %s" % ["%s %04X" % ("L" if w == 0 else "R", v) for w, v in got[:6]])
    print("    WS changes %s cycles after the LSB's BCLK fall (window 1..116)" % I2S.ws_offsets(j)[:6])
    print("    sigrok i2s: %s" % " | ".join(l.split(":", 1)[1].strip() for l in lines[:4] if ":" in l))
    return rp + sp


def mdio_judge(res, d, dump, tmp):
    """run_mdio's host judge on the PC's bytes, the PHY saw the write first, sigrok mdio on its
    PEER 4 layout (MDC bit 0 <- board 0, MDIO bit 1 <- board 3), and PC == tb_t0's lane-0 RX"""
    p = MD.host_judge({"rx": [(0, x, 0) for x in res["pcrx"]]})
    seen = re.findall(r"^MDIO \d+ ([RW]) (\d+) (\d+) ([0-9a-f]{4})$", res["out"], re.M)
    print("    peer: %s" % ", ".join("%s phy %s reg %s %s" % x for x in seen[:4]))
    for n, (ta, v) in enumerate(MD.reads({"rx": [(0, x, 0) for x in res["pcrx"]]})[:4]):
        print("    chip read %d: TA %s data 0x%04X" % (n, ta, v))
    if not seen or seen[0][0] != "W":
        p.append("the PHY never saw the write first")
    j = remap(dump, os.path.join(tmp, "mdio_judge.bin"), {0: 0, 1: 3})
    sp, _lines = MD.sigrok_judge(j)
    return p + sp + pc_vs_direct(res, d["direct_rx"], 12)


def i2cread_judge(res, d, dump, tmp):
    """run_i2cread's host judge (5B E2 twice) on the PC's bytes, sigrok i2c (the whole read twice)
    and UM10204's Standard-mode timing table, both on its PEER 6 layout (SCL bit 0 <- board 0,
    SDA bit 1 <- board 1), and PC == tb_t0's lane-0 RX"""
    r = {"rx": [(0, x, 0) for x in res["pcrx"]]}
    p = IC.host_judge(r)
    ev = re.findall(r"^I2CEV \d+ (.+)$", res["out"], re.M)
    print("    chip %s; target saw %s ..." % (IC.data_reads(r)[:2], " ".join(ev[:13])))
    j = remap(dump, os.path.join(tmp, "i2cread_judge.bin"), {0: 0, 1: 1})
    sp, n = IC.sigrok_judge(j)
    tp, m, fmax = IC.timing_judge(j)
    print("    sigrok: the whole read %d time(s); f_SCL max %.1f kHz" % (n, fmax or 0))
    print("    UM10204 Sm minima (measured ns): %s" % ", ".join(
        "%s %.0f" % (k, (m[k] or 0) * 1e9 / T.clock.hz()) for k in IC.SM_NS))
    return p + sp + tp + pc_vs_direct(res, d["direct_rx"], 10)


def onewire_judge(res, d, dump, tmp):
    """run_onewire's own judge (RO.parse + RO.judge, every check) on the bench's output, with the
    PC's bytes as the host stream (OW-RX: what the PC received, in order), over the recording's
    receive map; and PC == tb_onewire's OW-RX (all of them)"""
    txt = res["out"] + "\n" + "\n".join("OW-RX %d %02x" % (i, b) for i, b in enumerate(res["pcrx"]))
    checks = RO.judge(RO.parse(txt), d["rxmap"])
    for c, okc, det in checks:
        print("    %-58s %s %s" % (c, "ok " if okc else "***", det))
    p = ["run_onewire: %s (%s)" % (c, det) for c, okc, det in checks if not okc]
    if res["pcrx"] != d["direct_rx"]:
        p.append("the PC's bytes %s != tb_onewire's OW-RX %s"
                 % (" ".join("%02X" % x for x in res["pcrx"]),
                    " ".join("%02X" % x for x in d["direct_rx"])))
    return p


#: the data an arm with data slots writes on the switchboard: NOT the recording's (the schedule
#: must not depend on the bytes) and not the FRAM model's power-on contents
BENCH_DATA = (0x5A, 0xC3, 0x0F, 0xE1)


def i2cfram_judge(res, d, dump, tmp):
    """bench_progs.I2CFram on the MB85RC256V model (PEER 11): the part judge on the PC's bytes
    (every ACK slot an ACK, the read-back == BENCH_DATA, nothing after), the model saw exactly
    BENCH_DATA written at 0010..0013 and read them back, sigrok i2c (the two transactions, once,
    nothing after), UM10204 Standard-mode timing (run_i2cread's judge) on SCL bit 0 <- board 0,
    SDA bit 1 <- board 1"""
    data = d.get("run_data", BENCH_DATA)
    p, det = PJ.judge("i2c_fram_readback", bytes(res["pcrx"]),
                      dict(data_written=bytes(data)))
    print("    part judge: %s" % det)
    ev = re.findall(r"^FRAMEV \d+ (.+)$", res["out"], re.M)
    print("    FRAM saw: %s" % " | ".join(ev[:20]))
    a = BP.I2CFram.ADDR
    want_w = ["W %04x %02x" % (a + i, b) for i, b in enumerate(data)]
    want_r = ["R %04x %02x" % (a + i, b) for i, b in enumerate(data)]
    if [e for e in ev if e.startswith("W ")] != want_w:
        p.append("the FRAM's writes %s != %s" % ([e for e in ev if e.startswith("W ")], want_w))
    if [e for e in ev if e.startswith("R ")] != want_r:
        p.append("the FRAM's reads %s != %s" % ([e for e in ev if e.startswith("R ")], want_r))
    j = remap(dump, os.path.join(tmp, "i2cfram_judge.bin"), {0: 0, 1: 1})
    sp, sev = BP.I2CFram.sigrok_judge(j, data)
    print("    sigrok i2c: %d events%s" % (len(sev), "" if sp else " (the write + read, exactly)"))
    tp, m, fmax = IC.timing_judge(j)
    print("    UM10204 Sm minima (measured ns): %s; f_SCL max %.1f kHz" % (", ".join(
        "%s %.0f" % (k, (m[k] or 0) * 1e9 / T.clock.hz()) for k in IC.SM_NS), fmax or 0))
    return p + sp + tp


#: the pass arms added 12-10 (the first two, spiflash and 10baset, stay written out in main):
#: name -> the judge (res, derived, dump, tmp) -> [problem], run on the bench's dump
DUMP_ARMS = {"nec": nec_judge, "nec_carrier": nec_carrier_judge, "i2s": i2s_judge,
             "mdio": mdio_judge, "i2cread": i2cread_judge, "onewire": onewire_judge,
             "i2cfram": i2cfram_judge}
ALL_ARMS = ["spiflash", "10baset"] + list(DUMP_ARMS)


def dump_arm(name, d, vvp0, tmp):
    print("\n  pass arm: %s through the switchboard (table %s%s)"
          % (name, " ".join("%02x" % b for b in d["table"]),
             ", lag %d" % d["lag"] if d.get("lag") else ""))
    dump = os.path.join(tmp, "%s_bench.bin" % name)
    res = sim(vvp0, d["img"], run_args(d, d["feed"], len(d["entries"]), ["+DUMP=%s" % dump]),
              est_cycles(d["ncyc"], 1))
    print("    %s" % (res["status"] or "no STATUS line"))
    if res["pcrx"]:
        print("    PC bytes: %s" % " ".join("%02X" % x for x in res["pcrx"][:12]))
    pr = bench_problems(res)
    pr += DUMP_ARMS[name](res, d, dump, tmp) if os.path.isfile(dump) else ["no dump written"]
    for x in pr:
        print("    *** " + x)
    return ["%s: %s" % (name, x) for x in pr]


def main():
    import argparse
    ap = argparse.ArgumentParser(description="the bench switchboard's simulation gate")
    ap.add_argument("--arm", action="append", choices=ALL_ARMS,
                    help="run only these pass arms (repeatable); no must-fires, no GATE token")
    a = ap.parse_args()
    only = a.arm
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("BENCH SWITCHBOARD -- pe_bench_core in simulation (%s%s)"
          % (", ".join(only or ALL_ARMS), "" if only else ", must-fires"))
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_benchcore_")

    # ---- the schedules, recorded on tb_t0 ----
    print("\n  push schedules (tb_t0 + pushlog_mon)")
    feeds = {}
    vlog = None
    for prog in (only or ALL_ARMS):
        d = BF.derive(prog, tmp, vlog)
        vlog = d["vvp"] or vlog
        n = len(d["entries"])
        print("    %-11s %d pushes + mark at %d; first offsets %s; direct lane-0 RX %d bytes"
              % (prog, n - 1, d["entries"][-1][0], [e[0] for e in d["entries"][:4]], len(d["direct_rx"])))
        if n < 2:
            d["problems"].append("no push recorded")
        for x in d["problems"]:
            print("    *** %s: %s" % (prog, x))
        probs += ["schedule %s: %s" % (prog, x) for x in d["problems"]]
        if d.get("data_slots"):
            # the switchboard run writes BENCH_DATA, not the recording's bytes (as bench.py run
            # writes fresh ones): the schedule must not depend on them
            d["entries"] = BF.fill_data(d["entries"], d["data_slots"], BENCH_DATA)
            d["run_data"] = BENCH_DATA
            print("    %-11s data slots %s <- %s" % ("", d["data_slots"],
                                                     " ".join("%02X" % b for b in BENCH_DATA)))
        d["feed"] = BF.write_hex(os.path.join(tmp, "%s_feed.hex" % prog), d["entries"])
        feeds[prog] = d
    sf, eth = feeds.get("spiflash"), feeds.get("10baset")

    mfs = range(5) if not only else [0]
    print("\n  builds (MF %s)" % ", ".join(map(str, mfs)))
    vvp = {mf: build(tmp, mf) for mf in mfs}

    # ---- pass arms ----
    if sf is not None:
        probs += spiflash_arm(sf, vvp[0])
    if eth is not None:
        probs += eth_arm(eth, vvp[0], tmp)
    for name in DUMP_ARMS:
        if name in feeds:
            probs += dump_arm(name, feeds[name], vvp[0], tmp)
    if only:
        print()
        for x in probs:
            print("  *** %s" % x)
        print("=" * 78)
        print("  ARMS %s (partial run, no must-fires): %s"
              % (",".join(only), "PASSED" if not probs else "FAILED"))
        return 0 if not probs else 1
    return must_fires(sf, vvp, tmp, probs)


def spiflash_arm(sf, vvp0):
    probs = []
    print("\n  pass arm: spiflash through the switchboard")
    res = sim(vvp0, sf["img"], run_args(sf, sf["feed"], len(sf["entries"]), ["+RELOADCHK=1"]),
              est_cycles(sf["ncyc"], 2))
    print("    %s" % (res["status"] or "no STATUS line"))
    print("    PC bytes: %s" % " ".join("%02X" % x for x in res["pcrx"][:12]))
    pr = bench_problems(res) + spiflash_judge(res, sf["direct_rx"])
    for x in pr:
        print("    *** " + x)
    probs += ["spiflash: " + x for x in pr]
    return probs


def eth_arm(eth, vvp0, tmp):
    probs = []
    print("\n  pass arm: 10baset through the switchboard")
    dump = os.path.join(tmp, "eth_bench.bin")
    res = sim(vvp0, eth["img"], run_args(eth, eth["feed"], len(eth["entries"]), ["+DUMP=%s" % dump]),
              est_cycles(eth["ncyc"], 1))
    print("    %s" % (res["status"] or "no STATUS line"))
    pr = bench_problems(res)
    pr += eth_judge(dump) if os.path.isfile(dump) else ["no dump written"]
    for x in pr:
        print("    *** " + x)
    probs += ["10baset: " + x for x in pr]
    return probs


def must_fires(sf, vvp, tmp, probs):
    # ---- must-fires ----
    print("\n  must-fires")
    try:
        ovf = BF.write_hex(os.path.join(tmp, "spiflash_overfill_feed.hex"), BF.overfill(sf["entries"]))
        n_ovf = len(BF.overfill(sf["entries"]))
    except ValueError as e:
        ovf, n_ovf = None, 0
        probs.append("must-fire txfull could not be built: %s" % e)
        print("    txfull     *** NOT BUILT: %s" % e)
    arms = [("offdrive", 1, sf["img"], run_args(sf, sf["feed"], len(sf["entries"])), {"UNENABLED"}),
            ("loaddrive", 2, sf["img"], run_args(sf, sf["feed"], len(sf["entries"])), {"LOADDRIVE"}),
            ("badck", 3, None, ["+NORUN=1"], {"RCK", "FCK"}),
            ("in8", 4, None, ["+NORUN=1"], {"IN8"})]
    if ovf:
        arms.append(("txfull", 0, sf["img"], run_args(sf, ovf, n_ovf), {"TXFULL"}))
    for name, mf, img, plus, want in arms:
        r = sim(vvp[mf], img, plus, est_cycles(sf["ncyc"], 1 if img else 0))
        got = set(r["fails"])
        fired = r["end"] and want <= got
        print("    %-10s %s" % (name, ("RED: %s" % ", ".join(sorted(want))) if fired
                                  else "*** SURVIVED (tags %s, want %s)" % (sorted(got), sorted(want))))
        if not fired:
            probs.append("must-fire %s survived" % name)

    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE bench-core: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
