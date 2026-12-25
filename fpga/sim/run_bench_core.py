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
  PACE (12-13, the EDGE-PACED feed: pe_bench_core.v PACE, bench_feed.edge_paced): i2cfram and
  ina233 run edge-paced on SCL's falls (board pin 0, table bit 7). tb_bench_core's +RISECYC models
  the pull-up's rise (see RISE_10K for the derivation). Arms (PACE_ARMS):
  i2cfram_r10k / i2cfram_r30k / ina233_r10k   the edge-paced feed under the plain-10k / 30k rise:
               each program's own judge, unchanged.
  MUST-FIRES (red for their own reason = the arm passes):
  i2cfram_time_r10k / ina233_time_r10k   the OLD time-paced (lagged) feed at the 10k rise -> TXFULL.
  i2cfram_time_fail3   the OLD feed at the rise of the bench's 12-13 fail capture (fail3.dsl: a
               635-cycle SCL bit) -> TXFULL, and the PC's bytes == that failed run's record
               (capture3.json: 01 FF FF FF FF): the simulation reproduces the bench failure.
  i2cfram_early the edge-paced feed with every push after the prefill PACE_EARLY cycles earlier
               (before the pop that makes room) -> TXFULL. (A push late past the byte window is
               not a fault on an I2C master: measured, see PACE_EARLY.)
  SPI MASTER MODE 3 (12-22, bench_progs.SpiMode3; the W25Q128JV reads modes 0 and 3 alike, so the
  mode is judged off the pins: SCK 1 at every CS fall):
  spiflash_m3  run_spimodes.image(3) on PEER 5: spiflash_judge + MODE + sigrok spi cpol 1 cpha 1 +
               spiflash (EF 40 18) + non-vacuity (cpha 0 gives no ID).
  w25q_m3      W25QDataM3's three phases on PEER 14: w25q_judge + MODE (8 CS falls) + the wire judge
               on sigrok cpol 1 cpha 1 (MOSI per frame, SR, SFDP, read == written) + non-vacuity.
  m3_nopark    MUST-FIRE (an arm): the MODE-0 spiflash image under the mode-3 judges -> MODE red.
  spitgt_m1_1m (12-24, bench_progs.SpiTargetM1_1M): PEER 20 +SPIHALF=30 +SPIMODE=1 (mode 1 at 1 MHz), spitgt's
               judge, MISO only (as spitgt_1m: the PC gets nothing). No must-fire of its own (spitgt_1m has none).
  SPI TARGET MODES 2 / 3 (12-23, bench_progs.SpiTargetM2 / M3; PEER 20 +SPIMODE=2 / 3, SCK idles HIGH):
  spitgt_m2 / spitgt_m3  spitgt's judge (MISO == the feed, the PC's MOSI) + bench_progs.spitgt_mode_judge
               on the dump: SCK == CPOL 1 at all 6 CS falls, every data change >= 1/4 period from the
               sample edges (falls in mode 2, rises in mode 3).
  B3B (12-23, bench_progs.B3bBench; option 1): b3b_a's five lanes, 7 lines routed, PEER 24 (the Pico:
               SPI master 1 MHz mode 0 MISO only + the UART sender); the feed from bench_feed.b3b_record.
  b3b          the bench's verdict + the master's MISO + part_judges.b3b_rx + PC == the glue's RX + the RX-drops
               by lane + capture_judge.j_b3b on the routed pins.
  b3b_early / b3b_mode3  MUST-FIRES (arms): pushes before the room -> TX-full; the Pico in mode 3 -> MISO.
  m2_img0 / m3_img1  MUST-FIRES (arms): the wrong-CPOL image (spitgt's mode 0 / spitgt_m1's mode 1) under
               the mode-2 / mode-3 master, judged as m2 / m3 -> MARGIN red.
  MANCHESTER TX, IEEE 802.3 (12-25, bench_progs.Manch10 / Manch1; SLOW set): run_manch's image unchanged, A ->
               J11 A20, B -> AA20 (PP), LOOPED (8 bytes a frame, period measured), no peer.
  manch10 / manch1  h = 3 / 30: run_manch.decoder_judge (>= 2 frames == D5 DE AD BE, B == ~A) + (h = 30)
               sigrok `ook` + capture_judge.j_manch (the bench's capture judge) on the same dump.
  manch_thomas / manch_skew  MUST-FIRES (arms): run_manch's `thomas` (h = 3) / `skew` (h = 30) images -> BOTH
               decoders red (the arm passes only then).
  IRIG-B (B00x) + 1PPS LOCKED ONCE TO A REFERENCE PPS (12-25, bench_progs.IrigB*; SLOW set): an analytic
               EDGE-PACED feed keyed to the chip's own unit marker (uo_out[0] -> AB18, table bit 7); ref PPS =
               PEER 25 on J11 B20 -> uio[3]; IRIG -> J11 A20, 1PPS -> AA20.
  irig_sim     U = 300, one frame (+ a second reference edge mid-frame: the lock is one-time):
               run_irig.frame_judge + sigrok pwm + capture_judge.j_irig (lock latency, 1PPS - Pr = 20 cycles).
  irig_real    the bench image (U = 60,000), its first 8 units: IRIG 120,000 cycles, the marker 60,000 a fall,
               the lock latency.
  irig_short / irig_bad  MUST-FIRES (arms): every unit 10 cycles short / the minutes' BCD wrong in the feed ->
               frame_judge AND the capture judge red.
  PS/2 DEVICE -> HOST (12-25, bench_progs.Ps2Host: test/run_ps2.py's image; CLK uio[4] <- J11 B20, DATA uio[5]
  <- J11 A20, both IN, open-drain with +PULLUP=03; PEER 30 = tb_t0's PEER 3 on board pins, the sequence twice):
  ps2          part_judges.ps2_rx on the PC's bytes (10 frames; frames 3 and 8 with a wrong parity, flagged) +
               the peer's 10 frames + sigrok `ps2` on the routed pins (each frame's slice, run_ps2's way).
  ps2_mid      the peer starts 4 bits into its first frame (the bench window's arbitrary phase): ps2_rx must
               re-slice the bit stream at offset 7 (9 frames).
  ps2_late / ps2_nobad  MUST-FIRES (arms): run_ps2's 'late' image (each sample the next bit) / the peer with
               no bad parity (the live-parity rule) -> ps2_rx red.
  UART RECEIVE AT 230,400 (12-25, bench_progs.UartRx230: uart_rx.build at T = 260, gap 50; PEER 16 +UARTBAUD=230400,
  24 frames; the fast set, as the uartrx arms):
  uartrx230_0 / _p3 / _m3 / _badstop   part_judges.uart_rx230 (>= 20 frames; the badstop arm its framing error).
  uartrx230_p7 MUST-FIRE (an arm): the sender +7 % fast -> uart_rx230 red.
  SWD / JTAG, THE CHIP AS THE DEBUG HOST (12-25, bench_progs.SwdDpidr / JtagIdcode; the bench's peer is the Pico):
  swd          run_swd's image, SWCLK -> AB22 (PP), SWDIO <-> AB21 (OD, its 4.7k); tb_t0's SW-DP (PEER 1) on those
               pins; 8 reads. run_swd.host_judge + peer_judge (the switch seen, 8 answered, >= 1 refused: the
               non-vacuity) + sigrok swd + part_judges.swd_dpidr + capture_judge.j_swd on the dump + PC == tb_t0.
  jtag         run_jtag's image, TCK -> AA20, TMS -> AB18, TDI -> AB22 (PP), TDO <- AA18 (IN); tb_t0's TAP (PEER
               2); 8 reads. run_jtag.host_judge + JTAGCAP + sigrok jtag + part_judges.jtag_idcode +
               capture_judge.j_jtag on the dump + PC == tb_t0.
  swd_badpar / swd_noswitch / jtag_bypass / jtag_short  MUST-FIRES (arms; TAP_MF): the peer's wrong parity, no
               E79Eh (ACK 111), the TAP's BYPASS (FFFFFFFE), the walk one clock short -> each red on its reason.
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
import run_spimodes as SM                # noqa: E402  (12-22) the mode-3 image's sigrok judge
import run_10baset as E                  # noqa: E402
import run_nec as NEC                    # noqa: E402
import run_i2s as I2S                    # noqa: E402
import run_mdio as MD                    # noqa: E402
import run_i2cread as IC                 # noqa: E402
import run_onewire as RO                 # noqa: E402
import run_swd as SW                     # noqa: E402  (12-25) B31's program and its judges
import run_jtag as JT                    # noqa: E402  (12-25) B32's
import bench_progs as BP                 # noqa: E402
sys.path.insert(0, os.path.join(ROOT, "fpga", "host"))
import part_judges as PJ                 # noqa: E402
import pitw as PW                        # noqa: E402  (12-14) the v2.1 PIT width tests

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

TOP = "tb_bench_core"
SRCS = ["fpga/sim/tb_bench_core.v", "fpga/rtl/pe_bench_core.v", "test/ds18b20_model.v"] + T.RTL
#: the bench's simulated UART (tb_bench_core.v: SIM_UART_DIV) -- for the timeout estimate only
SIM_UART_DIV = 16


#: this bench's own speed floor (cycles a second) for a run's timeout: the glue + the chip + a
#: peer model run slower than tb_t0's 8,000 (12-11: the DS18B20 two-phase arm timed out at
#: t0_common's 8,000-based budget); a timeout is a guard against a hang, not a measurement
BENCH_CPS = 1000


def bench_timeout(cycles):
    return max(T.SIM_TIMEOUT_S, cycles // BENCH_CPS)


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
    r = T.run(sim_run.vvp(args, images=[img] if img else []), timeout=bench_timeout(cycles))
    out = r.stdout + r.stderr
    stl = re.search(r"^STATUS .*$", out, re.M)
    return {"out": out,
            "ok": any(l.startswith("BENCH-CORE: ok") for l in out.splitlines()),
            "end": "\nEND" in out,
            "fails": re.findall(r"^\*\*\* BENCH-FAIL (\w+):", out, re.M),
            "failtxt": [l.strip() for l in out.splitlines() if l.startswith("*** BENCH-FAIL")],
            "pcrx": [int(x, 16) for x in re.findall(r"^PCRX ([0-9a-f]{2})$", out, re.M)],
            "pcrx_ph": [[int(x, 16) for x in re.findall(r"^PCRX ([0-9a-f]{2})$", part, re.M)]
                        for part in re.split(r"PCRX-PHASE \d+", out)],
            "cmds": re.findall(r"^SPICMD \d+ ([0-9a-f]{2})$", out, re.M),
            "status": stl.group(0) if stl else None}


def run_args(d, feedfile, nentries, extra=()):
    tb = ["+T%d=%02x" % (i, b) for i, b in enumerate(d["table"])]
    ph = []
    if d.get("phases"):
        ph = ["+FEED2=%s" % d["feed2"], "+FEEDN2=%d" % len(d["phases"][1]["entries"])]
        if len(d["phases"]) > 2:
            ph += ["+FEED3=%s" % d["feed3"], "+FEEDN3=%d" % len(d["phases"][2]["entries"])]
        for n, phd in enumerate(d["phases"][1:], start=2):
            if phd.get("img") and phd["img"] != d["img"]:
                ph.append("+IMG%d=%s" % (n, phd["img"]))
    return (["+FEED=%s" % feedfile, "+FEEDN=%d" % nentries, "+RUNCYC=%d" % d["ncyc"]]
            + tb + d["bench_plus"] + ph + list(extra))


def bench_problems(res, allow=()):
    """`allow` (12-22, ARM_FAILS_OK): fail tags the arm expects; only those are dropped (its
    `BENCH-CORE: ok` line is then not required: the bench prints it only with no fail at all)"""
    p = []
    if not res["end"]:
        p.append("the bench did not finish")
    fails = [f for f in res["fails"] if f not in allow]
    txt = [t for t in res["failtxt"] if not any(t.startswith("*** BENCH-FAIL %s:" % a) for a in allow)]
    if fails or not (res["ok"] or (res["fails"] and not fails)):
        p.append("bench: %s" % ("; ".join(txt[:3]) or "no BENCH-CORE: ok line"))
    if allow and res["fails"]:
        print("    expected bench tags (ARM_FAILS_OK): %s" % sorted(set(res["fails"]) - set(fails)))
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


#: the host's wait between the DS18B20's phases, in simulation: the model's tCONV is shortened to
#: 2.5 ms (test/ds18b20_model.v T_CONV_NS, 150,000 cycles); 200,000 cycles (3.3 ms) covers it, as
#: the bench's 1.0 s covers the datasheet's 750 ms. The must-fire waits 0: phase 2's 'F' upload
#: alone (~50,000 cycles) is shorter than tCONV, so the scratchpad still holds +85 C.
DS_PHASEWAIT = {"ds18b20": 700000, "ds18b20_nowait": 0}      # 11.7 ms > the bench model's 10 ms tCONV
#: the W25Q128's waits in simulation (the model's busy: erase 50,000 cycles, program 2,000): after
#: the erase 60,000 and after the program 3,000 (the bench: 1.0 s >= tSE 400 ms, 0.05 s >= tPP 3 ms)
#: plus each phase's reload (~85,000 cycles of UART). The must-fire waits 0 after the erase: the
#: reload alone is ~85,000 cycles > 50,000, so it ALSO cuts the model's tSE to 200,000 (+W25_TSE).
PHASE_WAITS = {"ds18b20": [DS_PHASEWAIT["ds18b20"]], "ds18b20_nowait": [0],
               "w25q": [60000, 3000], "w25q_nowait": [0, 3000], "w25q_m3": [60000, 3000]}
ARM_PLUS = {"w25q_nowait": ["+W25_TSE=200000"]}


def ds18b20_parts(res, d):
    """-> (part judge problems, details, RO.judge checks) for a two-phase DS18B20 run"""
    maps = [ph["rxmap"] for ph in d["phases"]]
    pcs = [bytes(x) for x in res["pcrx_ph"]]
    cfg = dict(phases=[dict(rxmap=[list(r) for r in m]) for m in maps], _phase_pc=pcs)
    p, det = PJ.judge("ds18b20", b"".join(pcs), cfg)
    rx = list(pcs[0][:len(maps[0])]) + (list(pcs[1]) if len(pcs) > 1 else [])
    txt = res["out"] + "\n" + "\n".join("OW-RX %d %02x" % (i, b) for i, b in enumerate(rx))
    checks = RO.judge(RO.parse(txt), list(maps[0]) + list(maps[1]))
    return p, det, checks


def ds18b20_judge(res, d, dump, tmp):
    """the whole DS18B20 transaction, two phases, the host's wait between (DS_PHASEWAIT): the
    PART judge (part_judges.ds18b20, the bench's rule) on each phase's PC bytes, and
    run_onewire's own judge, every check, over both phases' receive maps (the model's ROM, the
    model's converted scratchpad = +25.0625 C, all six timing classes, presence / read sample /
    tINIT windows, sticky flags)"""
    p, det, checks = ds18b20_parts(res, d)
    print("    part judge: %s" % det)
    print("    PC phase bytes: %s" % [len(x) for x in res["pcrx_ph"]])
    for c, okc, dt in checks:
        print("    %-58s %s %s" % (c, "ok " if okc else "***", dt))
    return p + ["run_onewire: %s (%s)" % (c, dt) for c, okc, dt in checks if not okc]


def ds18b20_nowait_judge(res, d, dump, tmp):
    """MUST-FIRE: phase 2 starts before the model's conversion ends -> the scratchpad still reads
    the +85 C power-on value, and the part judge must say so (the fixed wait is what the
    bench's Convert T rests on). Red = this arm PASSES; anything else is a problem."""
    p, det, _checks = ds18b20_parts(res, d)
    print("    part judge (must be red, power-on value): %s / %s" % (p, det))
    if any("power-on" in x for x in p):
        return []
    return ["must-fire ds18b20_nowait survived: the part judge did not see the +85 C power-on value"]


def lan8720_judge(res, d, dump, tmp):
    """bench_progs.MdioLAN8720 on the LAN8720A model (PEER 12, PHYAD 1): the PART judge on the
    PC's bytes (PHY 1 present: 0007, C0Fx, the mask register written and read back 00AA then 0000;
    PHY 0 absent: FFFF / TA 11), exactly 8 reads; the PHY saw the 8 writes in order; sigrok mdio
    decodes frames (run_mdio's decoder over MDC bit 0 <- board 0, MDIO bit 1 <- board 3)"""
    plan = BP.MdioLAN8720.plan()
    p, det = PJ.judge("lan8720_mdio", bytes(res["pcrx"]), dict(mdio_plan=plan))
    print("    part judge: %s" % det)
    if det.get("present") != [1]:
        p.append("the part judge found PHYs %s, want [1] (the model's address)" % det.get("present"))
    seen = re.findall(r"^MDIO \d+ ([RW]) (\d+) (\d+) ([0-9a-f]{4})$", res["out"], re.M)
    w = [(int(a), int(r), int(v, 16)) for op, a, r, v in seen if op == "W"]
    want_w = [(ph, 30, val) for ph, val, _r, _w, _m in BP.MdioLAN8720.passes() if ph == 1]
    if [x for x in w if x[0] == 1] != want_w:
        p.append("the PHY's writes %s != %s" % ([x for x in w if x[0] == 1], want_w))
    print("    PHY saw: %s" % ", ".join("%s phy %s reg %s %s" % x for x in seen[:10]))
    j = remap(dump, os.path.join(tmp, "lan8720_judge.bin"), {0: 0, 1: 3})
    rc, lines = T.sigrok(j, 2, "mdio:mdc=0:mdio=1", "mdio")
    if rc != 0:
        p.append("sigrok-cli exited %d" % rc)
    print("    sigrok mdio: %d annotation lines" % len(lines))
    return p


def spifram_judge(res, d, dump, tmp):
    """bench_progs.SpiFramRS64V on the MB85RS64V model (PEER 13): the part judge on the PC's
    bytes (RDID 04 7F 03 02, read == BENCH_DATA), the model saw WREN then exactly BENCH_DATA
    written at 0040..0043 and read back, and sigrok spi decodes the four CS frames' MOSI bytes
    (SCK bit 0 <- board 0, MOSI bit 1 <- board 1, MISO bit 2 <- board 4, CS bit 3 <- board 2)"""
    data = d.get("run_data", BENCH_DATA)
    p, det = PJ.judge("spi_fram_rs64v", bytes(res["pcrx"]), dict(data_written=bytes(data)))
    print("    part judge: %s" % det)
    ev = re.findall(r"^RSEV \d+ (.+)$", res["out"], re.M)
    print("    FRAM saw: %s" % " | ".join(ev[:16]))
    a = BP.SpiFramRS64V.ADDR
    want_w = ["W %04x %02x" % (a + i, b) for i, b in enumerate(data)]
    want_r = ["R %04x %02x" % (a + i, b) for i, b in enumerate(data)]
    if [e for e in ev if e.startswith("W ")] != want_w:
        p.append("the FRAM's writes %s != %s" % ([e for e in ev if e.startswith("W ")], want_w))
    # the part prefetches the next address's byte on the SCK fall after the last bit (datasheet
    # READ: SO keeps shifting while CS is low): only the first len(data) reads are the program's
    if [e for e in ev if e.startswith("R ")][:len(data)] != want_r:
        p.append("the FRAM's reads %s != %s" % ([e for e in ev if e.startswith("R ")], want_r))
    if [e for e in ev if e.startswith("CMD")] != ["CMD 9f", "CMD 06", "CMD 02", "CMD 03"]:
        p.append("the FRAM's commands %s != 9f 06 02 03" % [e for e in ev if e.startswith("CMD")])
    j = remap(dump, os.path.join(tmp, "spifram_judge.bin"), {0: 0, 1: 1, 2: 4, 3: 2})
    rc, lines = T.sigrok(j, 4, "spi:clk=0:mosi=1:miso=2:cs=3:cpol=0:cpha=0", "spi=mosi-transfer")
    fr = [[w.upper() for w in l.split(":", 1)[1].split()] for l in lines if l.startswith("spi-1:")]
    a_hi, a_lo = a >> 8, a & 0xFF
    want_write = ["02", "%02X" % a_hi, "%02X" % a_lo] + ["%02X" % b for b in data]
    print("    sigrok spi MOSI frames: %s" % [" ".join(f) for f in fr[:4]])
    if rc != 0 or [f[:1] for f in fr] != [["9F"], ["06"], ["02"], ["03"]]:
        p.append("sigrok spi: rc %d, MOSI frames %s, want four: opcodes 9F 06 02 03" % (rc, fr[:5]))
    elif fr[2] != want_write or fr[3][:3] != ["03"] + want_write[1:3]:
        p.append("sigrok spi: WRITE %s / READ %s, want %s / 03 %s" % (fr[2], fr[3][:3], want_write,
                                                                   want_write[1:3]))
    return p


def w25q_parts(res, d):
    data = d.get("run_data", BENCH_DATA)
    pcs = [bytes(x) for x in res["pcrx_ph"]]
    p, det = PJ.judge("w25q_data", b"".join(pcs), dict(_phase_pc=pcs, data_written=bytes(data)))
    return p, det, data


def w25q_judge(res, d, dump, tmp):
    """bench_progs.W25QData's three phases on the W25Q128JV model (PEER 14): the part judge
    (both status reads not BUSY, SFDP 53 46 44 50, read == BENCH_DATA), the model ERASED the
    sector, PROGRAMMED exactly BENCH_DATA at 7FF000.., read it back; nothing was IGNORED"""
    p, det, data = w25q_parts(res, d)
    print("    part judge: %s" % det)
    ev = re.findall(r"^W25EV \d+ (.+)$", res["out"], re.M)
    print("    W25Q saw: %s" % " | ".join(ev[:24]))
    a = BP.W25QData.ADDR
    if "ERASE %06x" % a not in ev:
        p.append("the W25Q never erased %06x" % a)
    want_p = ["PROG %06x %02x" % (a + i, b) for i, b in enumerate(data)]
    if [e for e in ev if e.startswith("PROG")] != want_p:
        p.append("the W25Q's programs %s != %s" % ([e for e in ev if e.startswith("PROG")], want_p))
    if any(e.startswith("IGNORED") for e in ev):
        p.append("the W25Q ignored a command: %s" % [e for e in ev if e.startswith("IGNORED")])
    return p


def w25q_nowait_judge(res, d, dump, tmp):
    """MUST-FIRE: no wait after the erase (and a long model tSE): the program phase's status read
    shows BUSY and the program is ignored -> the part judge must be red on BUSY"""
    p, det, _data = w25q_parts(res, d)
    print("    part judge (must be red, BUSY): %s / %s" % (p, det))
    if any("BUSY" in x for x in p):
        return []
    return ["must-fire w25q_nowait survived: the part judge did not see BUSY"]


#: (12-22) SPI MASTER MODE 3 (bench_progs.SpiMode3): the W25Q run's CS frames (erase 2, program 3,
#: read 3) and the JEDEC run's minimum (three passes, spiflash_judge's)
W25Q_M3_CS_FALLS, SPIFLASH_M3_MIN = 8, 3
#: the arms whose dump must span EVERY phase: tb_bench_core dumps +RUNCYC cycles from the first release
#: (the held waits and reloads included; a once-run still ends at its mark), so their RUNCYC is this
#: window (w25q_m3: 6,000 + 60,000 + 12,000 + 3,000 + 16,000 run / wait cycles + two reloads)
DUMP_WHOLE = {"w25q_m3": 600000}


def spiflash_m3_judge(res, d, dump, tmp):
    """bench_progs.SpiFlashM3 (run_spimodes.image(3)) on tb_bench_core's flash peer (PEER 5):
    spiflash_judge (run_spiflash's host judge, the peer saw 9F x 3, PC == tb_t0's lane-0 RX), the
    MODE judge (SCK 1 at every CS fall, >= 3 falls), sigrok `spi` cpol 1 cpha 1 + `spiflash` (RDID
    EF 40 18, >= 3) on run_spimodes' layout, and its NON-VACUITY (cpha 0 must not give the ID)"""
    p = spiflash_judge(res, d["direct_rx"])
    mp, md = BP.SpiMode3.mode_judge(dump, n_min=SPIFLASH_M3_MIN)
    print("    MODE: %s; data margin to the SCK rises %s cycles" % (md, BP.SpiMode3.data_margin(dump)[0]))
    p += mp
    j = remap(dump, os.path.join(tmp, "spiflash_m3_judge.bin"), BP.SpiMode3.RUNNER)
    rc, ids, lines = SM.sigrok_ids(j, 3)
    if rc != 0:
        p.append("sigrok-cli exited %d: %s" % (rc, " | ".join(lines[:2])))
    elif len(ids) < SPIFLASH_M3_MIN or any(x != SF.JEDEC for x in ids):
        p.append("sigrok (cpol 1 cpha 1) decoded %s" % ids[:4])
    rc2, wrong, _l = SM.sigrok_ids(j, 2)
    print("    sigrok cpol 1 cpha 1: %d RDID %s; cpha 0: %s" % (len(ids), ids[:1], wrong[:2] or "no ID"))
    if rc2 == 0 and any(x == SF.JEDEC for x in wrong):
        p.append("non-vacuity: sigrok at cpha 0 still decoded the ID")
    return p


def m3_nopark_judge(res, d, dump, tmp):
    """MUST-FIRE: the MODE-0 spiflash image (SCK parked LOW) under the mode-3 judges: its own run is
    green (the flash peer, like the W25Q, reads both modes), and only the MODE judge sees CPOL 0 --
    it must be red. Red for that reason = this arm passes."""
    base = spiflash_judge(res, d["direct_rx"])
    mp, md = BP.SpiMode3.mode_judge(dump, n_min=SPIFLASH_M3_MIN)
    j = remap(dump, os.path.join(tmp, "m3_nopark_judge.bin"), BP.SpiMode3.RUNNER)
    rc, ids, _l = SM.sigrok_ids(j, 3)
    print("    MODE (must be red): %s / %s; sigrok cpol 1 cpha 1 still reads %d RDID (why the mode judge exists)"
          % (mp or "green", md, len(ids)))
    if base:
        return ["must-fire m3_nopark: its base run is not green: %s" % base]
    if any(x.startswith("MODE") for x in mp):
        return []
    return ["must-fire m3_nopark survived: the mode judge passed a mode-0 run"]


def w25q_m3_judge(res, d, dump, tmp):
    """bench_progs.W25QDataM3's three phases on the W25Q128JV model (PEER 14): w25q_judge (the part
    judge + the model erased, programmed BENCH_DATA, nothing ignored), the MODE judge (SCK 1 at all
    8 CS falls), the WIRE judge on sigrok `spi` cpol 1 cpha 1 (every frame's MOSI = the program's,
    the three phases in order, status not BUSY, SFDP 53 46 44 50, read == written), and its
    NON-VACUITY (the same at cpha 0 must NOT pass)"""
    p = w25q_judge(res, d, dump, tmp)
    mp, md = BP.SpiMode3.mode_judge(dump, n_want=W25Q_M3_CS_FALLS)
    print("    MODE: %s; data margin to the SCK rises %s cycles" % (md, BP.SpiMode3.data_margin(dump)[0]))
    p += mp
    data = d.get("run_data", BENCH_DATA)
    j = remap(dump, os.path.join(tmp, "w25q_m3_judge.bin"), BP.SpiMode3.RUNNER)
    rc, mosi, miso = BP.SpiMode3.frames(j, 1)
    wp, got = BP.W25QDataM3.wire_judge(mosi, miso, data)
    print("    sigrok cpol 1 cpha 1: %d frames, phases %s; MOSI %s" % (len(mosi), got,
          " | ".join(" ".join("%02X" % b for b in f[:6]) for f in mosi[:8])))
    if rc != 0:
        p.append("sigrok-cli exited %d" % rc)
    p += wp
    if got != list(BP.W25QDataM3.PHASES):
        p.append("the wire's phases %s, want %s" % (got, list(BP.W25QDataM3.PHASES)))
    rc2, mo2, mi2 = BP.SpiMode3.frames(j, 0)
    wp2, got2 = BP.W25QDataM3.wire_judge(mo2, mi2, data)
    print("    cpha 0 (non-vacuity, must fail): phases %s, %d problems" % (got2, len(wp2)))
    if rc2 == 0 and not wp2 and got2 == list(BP.W25QDataM3.PHASES):
        p.append("non-vacuity: the wire judge at cpha 0 passed too")
    return p


#: a loop arm's run: the first pass + this many more periods (2 wraps of the schedule)
LOOP_PASSES = 2


def eth_loop_judge(res, d, dump, tmp):
    """10BASE-T LOOPED: every whole frame on the routed pins carries the 60 bytes + a good FCS
    (frame_judge over all frames: >= 3 = one per pass, across two wraps), the NLPs 8..24 ms apart
    (nlp_judge: a NIC's link-up), and the bench's verdict (no TX-full / late push across the wraps)"""
    p, frs = E.frame_judge(dump, first=False)
    good = [f for f in frs if len(f) == 64 and f[:60] == E.FRAME]
    bad = [f for f in good if not E.fcs_ok(f)]
    print("    frames: %d decoded, %d whole with the host's bytes, %d with a bad FCS"
          % (len(frs), len(good), len(bad)))
    if len(good) < LOOP_PASSES + 1:
        p.append("%d good frames, want %d (one per pass)" % (len(good), LOOP_PASSES + 1))
    if bad:
        p.append("%d frames with a bad FCS" % len(bad))
    np_, pulses = E.nlp_judge(dump)
    print("    NLPs at %s (cycles), widths %s" % ([r for r, _w in pulses], [w for _r, w in pulses]))
    return p + np_


def eth_hello_judge(res, d, dump, tmp):
    """(12-20) 10BASE-T HELLO LOOPED: as eth_loop_judge, the frames == bench_progs.EthHello's 60
    bytes (the message), each FCS good (computed on chip), one per pass, the NLPs 8..24 ms apart"""
    frs, bad_pair, err = E.frames(dump)
    if err:
        return [err]
    want = BP.EthHello.frame()
    good = [f for f in frs if len(f) == 64 and f[:60] == want]
    bad = [f for f in good if not E.fcs_ok(f)]
    print("    frames: %d decoded, %d with the hello, %d with a bad FCS; payload %r"
          % (len(frs), len(good), len(bad), good[0][14:60] if good else None))
    p = ["TD- is not TD+'s complement on %d cycles" % bad_pair] if bad_pair else []
    if len(good) < LOOP_PASSES + 1:
        p.append("%d hello frames, want %d (one per pass)" % (len(good), LOOP_PASSES + 1))
    if bad:
        p.append("%d frames with a bad FCS" % len(bad))
    np_, _pulses = E.nlp_judge(dump)
    return p + np_


def uart_hello_judge(res, d, dump, tmp):
    """(12-20) UART HELLO LOOPED, on the routed pin (J11 A20 = bit 1): bench_progs.UartHello.judge --
    every 8N1 frame's stop bit, the text == the message repeated from the first byte"""
    p, det = BP.UartHello.judge(remap(dump, os.path.join(tmp, "uart_hello.bin"), {1: 1}))
    print("    UART HELLO: %s" % det)
    return p


def i2s_tone_judge(res, d, dump, tmp):
    """the 48 kHz TONE LOOPED: run_i2s's receiver on the routed pins (SD, BCLK, WS) -- every
    word the tone's, cyclically, over the whole run (three periods: across two wraps), every
    WS change inside the 20-cycle low phase; sigrok i2s decodes the same words"""
    j = remap(dump, os.path.join(tmp, "i2s_tone_judge.bin"), {1: 0, 2: 1, 3: 2})
    nwords = 2 * BP.I2STone.TONE_FRAMES * (LOOP_PASSES + 1) - 4
    p, got = BP.I2STone.receiver_judge(j, nwords)
    print("    receiver: %d words, first %s" % (len(got), ["%d:%04X" % x for x in got[:4]]))
    rc, lines = T.sigrok(j, 4, "i2s:sck=1:ws=3:sd=2", "i2s")
    vals = []
    for l in lines:
        m = re.match(r"i2s-1:\s*(Left|Right) channel:\s*([0-9a-fA-F]+)$", l)
        if m:
            vals.append((0 if m.group(1) == "Left" else 1, int(m.group(2), 16)))
    print("    sigrok i2s: %d words" % len(vals))
    if rc != 0 or len(vals) < nwords // 2 or any(v not in BP.I2STone.words() for v in vals[1:]):
        p.append("sigrok i2s: rc %d, %d words, not all the tone's" % (rc, len(vals)))
    return p


def nec_full_judge(res, d, dump, tmp):
    """the WHOLE NEC frame on the carrier, on the routed pin (J11 A20 = bit 1): every unit's
    envelope == the frame, the carrier's half-period, sigrok ir_nec on the envelope"""
    j = remap(dump, os.path.join(tmp, "nec_full.bin"), {1: 1})
    p, det = BP.NecCarrierFull.judge(j, tmp)
    print("    envelope %d units; sigrok ir_nec: %s" % (det["units"], " | ".join(det["sigrok"])))
    return p


def nec_rx_judge(res, d, dump, tmp):
    """IR RECEIVE: the PC's bytes (the chip's samples of PEER 15's TSOP-like output on J11 B20)
    decode to the frame the peer sent (00 / 45, complements right): part_judges.nec_rx"""
    p, det = PJ.judge("nec_rx", bytes(res["pcrx"]), {})
    print("    part judge: %s" % det)
    return p


#: the UART arms: name -> (baud error per mille, the tb's extra plusargs, the judge's cfg)
UART_ARMS = {"uartrx_0": (0, [], {}), "uartrx_p3": (30, [], {}), "uartrx_m3": (-30, [], {}),
             "uartrx_badstop": (0, ["+UARTBADSTOP=5"], dict(uart_badstop=True))}
#: the RECOVERED receive's arms (bench_progs.UartRec, HW-15's +-5 %): name -> (err per mille,
#: plusargs, judge cfg). uartrx_p5 (MUST-FIRE): the plain 8N1 program at +5 %, outside its
#: certified +-3 %, must be red -- the reason the recovered receive exists.
UREC_ARMS = {"uartrec_0": (0, [], {}), "uartrec_p3": (30, [], {}), "uartrec_m3": (-30, [], {}),
             "uartrec_p5": (50, [], {}), "uartrec_m5": (-50, [], {}),
             "uartrec_badstop": (0, ["+UARTBADSTOP=5"], dict(uart_badstop=True)),
             "uartrec_break": (0, ["+UARTBREAK=6"], dict(uart_break=True, uart_break_lost=2)),   # PEER 16's break REPLACES 2 frames (the Pico inserts one)
             "uartrec_p7": (70, [], {}), "uartrec_m7": (-70, [], {})}


def urec_judge_for(name):
    def j(res, d, dump, tmp):
        """HW-15 +-5 %: the recovered receive against PEER 16 at the arm's baud error:
        part_judges.uart_rec (>= 20 frames; the faults want their framing errors)"""
        cfg = dict(UREC_ARMS[name][2], uart_min=20)
        p, det = PJ.judge("uart_rec", bytes(res["pcrx"]), cfg)
        print("    part judge (err %+d per mille): %s" % (UREC_ARMS[name][0], det))
        if p:
            px = res["pcrx"]
            print("    frames (start, data, stop): %s" % " ".join("%02X/%02X/%02X" % tuple(px[i:i + 3])
                                                            for i in range(0, len(px) - 2, 3)))
        return p
    return j


def uartrx_p7_judge(res, d, dump, tmp):
    """MUST-FIRE: test/uart_rx.py's fixed-sample 8N1 at +7 % must fail the same judge the
    recovered receive passes at +7 % (uartrec_p7). (At +5 % a jitter-free sim still reads the
    plain program cleanly: 9.5 bits x 5 % = 0.475 bit < half a bit -- measured 12-11; at 7 %
    the drift is 0.665 bit.)"""
    p, det = PJ.judge("uart_rx", bytes(res["pcrx"]), dict(uart_min=20))
    print("    uart_rx at +7 %% (must be red): %s / %s" % (p[:2], det))
    return [] if p else ["must-fire uartrx_p7 survived: the plain 8N1 program read +7 % cleanly"]


def uart_judge_for(name):
    def j(res, d, dump, tmp):
        """HW-15: test/uart_rx.py's program through the switchboard against PEER 16 sending the
        pattern at the arm's baud error; part_judges.uart_rx on the PC's bytes (>= 20 frames)"""
        cfg = dict(UART_ARMS[name][2], uart_min=20)
        p, det = PJ.judge("uart_rx", bytes(res["pcrx"]), cfg)
        print("    part judge (err %+d per mille): %s" % (UART_ARMS[name][0], det))
        return p
    return j


#: (12-25) UART RECEIVE AT 230,400 (bench_progs.UartRx230: T = 260, gap 50): name -> (baud error per mille,
#: the tb's extra plusargs, the judge's cfg), on bench_feed's uartrx230_sim (PEER 16 +UARTBAUD=230400)
UART230_ARMS = {"uartrx230_0": (0, [], {}), "uartrx230_p3": (30, [], {}), "uartrx230_m3": (-30, [], {}),
                "uartrx230_badstop": (0, ["+UARTBADSTOP=5"], dict(uart_badstop=True))}


def uart230_judge_for(name):
    def j(res, d, dump, tmp):
        """(12-25) UART receive at 230,400: test/uart_rx.py's program at T = 260 through the switchboard against
        PEER 16 at 230,400 x (1 + err), gap 50; part_judges.uart_rx230 on the PC's bytes (>= 20 frames)"""
        cfg = dict(UART230_ARMS[name][2], uart_min=20)
        p, det = PJ.judge("uart_rx230", bytes(res["pcrx"]), cfg)
        print("    part judge (230,400, err %+d per mille): %s" % (UART230_ARMS[name][0], det))
        return p
    return j


def uartrx230_p7_judge(res, d, dump, tmp):
    """MUST-FIRE (12-25): the fixed-sample 8N1 at T = 260 with the sender +7 % fast (0.665 bit of drift by the
    stop sample) must fail uart_rx230, as uartrx_p7 at 115,200"""
    p, det = PJ.judge("uart_rx230", bytes(res["pcrx"]), dict(uart_min=20))
    print("    uart_rx230 at +7 %% (must be red): %s / %s" % (p[:2], det))
    return [] if p else ["must-fire uartrx230_p7 survived: the plain 8N1 program read 230,400 +7 % cleanly"]


#: (12-25) the PS/2 arms (bench_progs.Ps2Host, test/run_ps2.py's image; PEER 30, the sequence twice):
#: name -> (bench_feed program, the part judge's cfg). ps2_mid: the peer starts 4 bits into its first frame
#: (the bench window's arbitrary phase: part_judges.ps2_rx must re-slice the bit stream at offset 7)
#: ps2_mid's 8 (12-25, measured and derived): the peer's 10 frames with the first cut 4 bits in are 7 + 9 x 11
#: = 106 CLK falls; the program pushes a pair every 11 falls (run_ps2: 8 + 3 samples), so 106 // 11 = 9
#: pairs = 99 bits reach the PC and 7 stay in the RX register; past the 7-bit offset that is
#: (99 - 7) // 11 = 8 whole frames
PS2_ARMS = {"ps2": ("ps2_sim", dict(ps2_min=10)), "ps2_mid": ("ps2_mid_sim", dict(ps2_min=8))}
#: MUST-FIRES: name -> (bench_feed program, why it must be red). ps2_late = run_ps2's own must-fire image
#: (each sample ~1,300 cycles after the RISE: the next bit); ps2_nobad = the peer sends every parity RIGHT
#: (the judge's live-parity rule: the corrupted frame must be seen wrong)
PS2_MF = {"ps2_late": ("ps2_late_sim", "the late sample reads the next bit"),
          "ps2_nobad": ("ps2_nobad_sim", "no frame carries the device's wrong parity")}


def ps2_sigrok(dump, starts, tmp):
    """sigrok's `ps2` over each frame's OWN slice of the bench dump (bit 0 CLK = board 0, bit 1 DATA = board
    1: run_ps2's layout), as run_ps2.sigrok_judge (the pinned decoder closes a stop bit on the NEXT fall, so
    each slice runs to the next frame's first fall). The dump starts at cyc 2 (tb_bench_core: cyc > 1), the
    PS2TX cycles are cyc: slices are cut 2 earlier. -> (problems, data bytes, parity errors)"""
    with open(dump, "rb") as fh:
        raw = fh.read()
    words, perr = [], 0
    h = BP.Ps2Host.HALF
    for k in range(len(starts) - 1):
        part = os.path.join(tmp, "ps2_f%d.bin" % k)
        with open(part, "wb") as fh:
            fh.write(raw[max(0, starts[k] - 2 - 100):starts[k + 1] - 2 + h // 2 + 50])
        rc, lines = T.sigrok(part, 2, "ps2:clk=0:data=1", "ps2")
        os.remove(part)
        if rc != 0:
            return ["sigrok-cli exited %d -- the foreign judge did not run: %s" % (rc, " | ".join(lines[:3]))], [], 0
        for ln in lines:
            m = re.match(r"ps2-1:\s*Data:\s*([0-9A-Fa-f]{2})$", ln)
            if m:
                words.append(int(m.group(1), 16))
            if ln.lower().endswith("parity error"):
                perr += 1
    return [], words, perr


def ps2_judge_for(name):
    def j(res, d, dump, tmp):
        """(12-25) PS/2 device -> host: test/run_ps2.py's program through the switchboard against PEER 30
        (the device, open-drain on board 0 / 1); part_judges.ps2_rx on the PC's bytes; the peer sent every
        frame; on the plain arm, sigrok's `ps2` on the routed pins (each frame's slice) == the device's frames
        with exactly the corrupted ones' parity errors"""
        P = BP.Ps2Host
        p, det = PJ.judge("ps2_rx", bytes(res["pcrx"]), PS2_ARMS[name][1])
        print("    part judge: %s" % det)
        tx = re.findall(r"^PS2TX (\d+) (\d+) (\d) (\d)$", res["out"], re.M)
        want = P.SIM_REP * len(P.SEQ)
        if len(tx) != want:
            p.append("the peer sent %d frames, want %d" % (len(tx), want))
        if name == "ps2":
            starts = [int(c) for c, _b, _p, _s in tx]
            seq = [int(b) for _c, b, _p, _s in tx]
            nb = sum(1 for _c, _b, pb, _s in tx[:-1] if pb == "1")
            mj = os.path.join(tmp, "ps2_t0.bin")
            remap(dump, mj, {0: P.BOARD_CLK, 1: P.BOARD_DATA})
            sp, words, perr = ps2_sigrok(mj, starts, tmp)
            print("    sigrok ps2 (each frame's slice; the last frame has no closing fall): %s, %d parity error(s)"
                  % (" ".join("%02X" % w for w in words), perr))
            p += sp
            if not sp and (words != seq[:-1] or perr != nb):
                p.append("sigrok decoded %s with %d parity error(s); the device sent %s with %d"
                         % (["%02X" % w for w in words], perr, ["%02X" % b for b in seq[:-1]], nb))
        return p
    return j


def ps2_mf_for(name):
    def j(res, d, dump, tmp):
        """MUST-FIRE (12-25): part_judges.ps2_rx must be red (PS2_MF's reason)"""
        p, det = PJ.judge("ps2_rx", bytes(res["pcrx"]), dict(ps2_min=10))
        print("    ps2_rx (must be red: %s): %s / %s" % (PS2_MF[name][1], p[:2], det))
        return [] if p else ["must-fire %s survived: %s, and the judge passed" % (name, PS2_MF[name][1])]
    return j


#: the CAN arms: name -> (bit-rate error per mille, which frame (0..3) is corrupted, how,
#: the ACKs PEER 17 must see per frame). 4 frames a run; "bad" = one destuffed bit flipped after
#: the CRC (a CRC error), "stuff" = 6 equal bits (a stuff error): the chip must NOT ack them.
CAN_ARMS = {"can_ack": (0, None, None, [1, 1, 1, 1]),
            "can_ack_p15": (15, None, None, [1, 1, 1, 1]),
            "can_ack_m15": (-15, None, None, [1, 1, 1, 1]),
            "can_badcrc": (0, 1, "bad", [1, 0, 1, 1]),
            "can_stufferr": (0, 2, "stuff", [1, 1, 0, 1])}


def can_files(tmp, name):
    """the good frame's wire bits, the corrupted one's, the ACK slot's wire index -> plusargs"""
    good_b, good_w = BP.CanAck.frame()
    _e, bad, how, _a = CAN_ARMS[name]
    nst = len(BP.can_stuff(good_b))
    plus = []
    for tag, wire in (("1", good_w),) + ((("2", BP.CanAck.frame(flip=20)[1]),) if how == "bad" else ()):
        pth = os.path.join(tmp, "can_%s_%s.bits" % (name, tag))
        with open(pth, "w", encoding="ascii", newline="\n") as fh:
            fh.write("".join("%d\n" % b for b in wire))
        plus += ["+CANBITS%s=%s" % (tag, pth), "+CANNB%s=%d" % (tag, len(wire))]
    if how == "stuff":
        # 6 equal bits: the 5 data bits' run extended by one inside the stuffed span (wire bit 14)
        w2 = good_w[:14] + [good_w[13]] * 6 + good_w[14:]
        pth = os.path.join(tmp, "can_%s_2.bits" % name)
        with open(pth, "w", encoding="ascii", newline="\n") as fh:
            fh.write("".join("%d\n" % b for b in w2))
        plus += ["+CANBITS2=%s" % pth, "+CANNB2=%d" % len(w2)]
    plus += ["+CANACKBIT=%d" % (nst + 1), "+CANERR=%d" % CAN_ARMS[name][0], "+CANN=4"]
    if bad is not None:
        plus.append("+CANBADIDX=%d" % bad)
    return plus


def can_judge_for(name):
    def j(res, d, dump, tmp):
        """HW-9: the dongle (PEER 17) saw OUR ACK in each good frame's slot -- dominant at its
        sample point, never before the slot (form A), the delimiter recessive -- and NO ACK on a
        corrupted frame; the PC's bytes are the good frames' destuffed bits (part_judges.can_rx)"""
        acks = re.findall(r"^CANACK (\d+) (\d) (-?\d+) (-?\d+) (\d) (\d)$", res["out"], re.M)
        want = CAN_ARMS[name][3]
        p = []
        for f, ok, st, en, delim, early in acks:
            print("    frame %s: ACK %s, our dominant %s..%s cycles from the slot start, delimiter %s%s"
                  % (f, ok, st, en, "recessive" if delim == "1" else "*** DOMINANT",
                     "" if early == "0" else " *** EARLY"))
        if [int(a[1]) for a in acks] != want:
            p.append("ACKs seen %s, want %s" % ([int(a[1]) for a in acks], want))
        bad = CAN_ARMS[name][1]
        if any(a[5] == "1" for a in acks if int(a[0]) != bad):
            p.append("an ACK began before the slot (form A: never early)")
        for a in acks:
            if bad is not None and int(a[0]) == bad and a[2] != "-1":
                print("    (frame %s, corrupted: the chip drove dominant at %s..%s -- the program has no "
                      "error frames; reported, not judged)" % (a[0], a[2], a[3]))
        if any(a[1] == "1" and a[4] != "1" for a in acks if int(a[0]) != bad):
            p.append("an ACK ran into the delimiter")
        cfg = dict(can_good=sum(want), can_fault=CAN_ARMS[name][1] is not None)
        pp, det = PJ.judge("can_rx", bytes(res["pcrx"]), cfg)
        print("    part judge: %s" % det)
        return p + pp
    return j


def rs485_judge(res, d, dump, tmp):
    """HW-11: PEER 18 (two MAX3485s, A driving when DE, B's RO back to the chip): every message's
    DE high >= DE_LEAD_MIN_NS before its first start edge and low within [0, 1 bit] after its last
    stop bit's end; TX never moves while DE is low; the PC's bytes (the chip's own receive lane)
    == the messages (part_judges.rs485)"""
    T_ = 521
    p = []
    de = re.findall(r"^RSDE (\d+) (-?\d+) (-?\d+)$", res["out"], re.M)
    errs = re.findall(r"^RSERR (.+)$", res["out"], re.M)
    for m, lead, lag in de:
        print("    message %s: DE leads the start by %s cycles (%.2f us), falls %s cycles after the "
              "stop bit's end" % (m, lead, int(lead) / 60.0, lag))
    if not de:
        p.append("no message seen on the bus")
    lead_min = BP.Rs485.DE_LEAD_MIN_NS * 60 // 1000
    p += ["message %s: DE lead %s < %d cycles" % (m, l, lead_min) for m, l, _g in de if int(l) < lead_min]
    p += ["message %s: DE released %s cycles from the stop end, want 0..%d" % (m, g, T_)
          for m, _l, g in de if not 0 <= int(g) <= T_]
    p += ["TX moved while DE was low: %s" % e for e in errs[:3]]
    pp, det = PJ.judge("rs485", bytes(res["pcrx"]), dict(uart_min=8))
    print("    part judge: %s" % det)
    return p + pp


def ina233_judge(res, d, dump, tmp):
    """HW-14: run_smbus's image against the INA233 model (PEER 19): the part judge on the PC's
    bytes (every ACK, the PEC slots ACKed by the device, the calibration register read back ==
    BENCH_DATA's X, TI_MFR_ID 5449h, every read PEC == an independent CRC-8), the model saw the
    writes with good PECs, and the verdict pin (uo_out[3], judged in the tb) never pulled low"""
    p, det = PJ.judge("ina233", bytes(res["pcrx"]), dict(data_written=bytes(d["run_data"])))
    print("    part judge: %s" % det)
    ev = re.findall(r"^INAEV \d+ (.+)$", res["out"], re.M)
    print("    INA233 saw: %s" % " | ".join(ev))
    # (12-17) THE CLOSE: every transaction ends in a STOP, the last event included -- the board
    # run of 12-17 ended inside the last read's NACK clock (no STOP on the wire: the once-run's
    # mark came 300 cycles after the last receive; bench_feed's end_tail fixed it)
    n_s, n_p = sum(e == "S" for e in ev), sum(e == "P" for e in ev)
    if not ev or ev[-1] != "P" or n_s != n_p:
        p.append("the bus is not closed: %d START, %d STOP, last event %r" % (n_s, n_p, ev[-1] if ev else None))
    if any("PECBAD" in e for e in ev):
        p.append("the INA233 model refused a PEC: %s" % [e for e in ev if "PECBAD" in e])
    if "VERDICT-LOW" in res["out"]:
        p.append("the chip's PEC check failed (the verdict pin went low)")
    return p


def dmx_judge_for(L, tag):
    """B27 DMX512 looped, on the routed pin (J11 A20 = bit 1): L.judge (bench_progs.DmxLight or a
    DMX_SET colour) -- the BREAK / MAB / 513 slots on E1.11's grid, the slots == that light frame"""
    def judge(res, d, dump, tmp):
        p, det = L.judge(remap(dump, os.path.join(tmp, "%s.bin" % tag), {1: 1}))
        print("    DMX512 (%s): %s" % (tag, det))
        return p
    return judge


dmx_judge = dmx_judge_for(BP.DmxLight, "dmx")


#: (12-21) the AV demo's measured numbers, per arm (printed; the must-fire reads its own)
AV_RES = {}


def av_judge_for(L, tag, must_fire=False):
    """(12-21, the video) THE TONE AND THE LIGHT IN ONE RUN (bench_progs.AvDemo), both halves on the
    same dump: the I2S half by I2STone's receiver judge on the routed pins (BCLK board 0, SD 1, WS 2:
    every word the 500 Hz tone's cyclically over the whole run, every WS change inside the 20-cycle
    low phase); the DMX half by AvDemo.dmx_judge on AB18 (board 4): every whole frame's BREAK / MAB /
    41 slots on E1.11's grid, == the frame, break-to-break == the loop period. `must_fire`: the
    arm passes only if the DMX half is RED (the judge can fail)"""
    import run_i2s as R

    def judge(res, d, dump, tmp):
        j = remap(dump, os.path.join(tmp, "%s_i2s.bin" % tag), {1: 0, 2: 1, 3: 2})
        nwords = 2 * L.TONE.TONE_FRAMES * (LOOP_PASSES + 1) - 4
        ip, got = L.TONE.receiver_judge(j, nwords)
        offs = R.ws_offsets(j)
        dp, det = L.dmx_judge(remap(dump, os.path.join(tmp, "%s_dmx.bin" % tag), {1: 4}))
        AV_RES[tag] = dict(words=len(got), ws=(min(offs), max(offs)) if offs else None, dmx=det,
                           i2s_problems=ip, dmx_problems=dp)
        print("    I2S: %d words (want >= %d), first %s; WS offsets %s..%s cycles after the LSB's "
              "BCLK fall (window 1..%d)" % (len(got), nwords, ["%d:%04X" % x for x in got[:4]],
                                            min(offs) if offs else None, max(offs) if offs else None,
                                            L.TONE.SLOTS[0] + L.TONE.SLOTS[1] - 1))
        print("    DMX512 (%s): %s" % (tag, det))
        if must_fire:
            for x in ip + dp:
                print("    (must-fire) %s" % x)
            return [] if dp else ["MUST-FIRE SURVIVED: the DMX half passed at %s" % det]
        return ip + dp
    return judge


#: (12-21) the A-minor steps' measured numbers, per arm (printed as one AMRES json line each)
AM_RES = {}


def tone_pitch(dump, frame_cyc):
    """THE TONE'S PITCH MEASURED FROM THE SIM'S WIRE (the I2S dump remapped: BCLK bit 1, SD bit 2,
    WS bit 3): every whole LEFT word read as an I2S receiver reads it (SD at each BCLK rise, one-bit-
    delayed WS framing), with the cycle its WS change starts it; the sign changes of the left
    samples -> the high / low run lengths (frames) and the rising-to-rising periods (cycles).
    -> dict(frame_cyc = the measured WS-rise spacing set, frame_mean = their mean, periods = the rising-to-rising cycle set,
    highs / lows = the run-length sets, hz = 60 MHz / the mean period, n_rises)"""
    with open(dump, "rb") as fh:
        raw = fh.read()
    words, cur, ws_prev, ws_cur, t_cur, started = [], [], None, None, None, False
    ws_rise = []
    for i in range(1, len(raw)):
        if (raw[i] >> 3) & 1 and not (raw[i - 1] >> 3) & 1:
            ws_rise.append(i)
        if (raw[i] >> 1) & 1 and not (raw[i - 1] >> 1) & 1:        # BCLK rising
            sd, ws = (raw[i] >> 2) & 1, (raw[i] >> 3) & 1
            if started:
                cur.append(sd)
            if ws_prev is not None and ws != ws_prev:
                if started and len(cur) == 16:
                    words.append((ws_cur, t_cur, int("".join(map(str, cur)), 2)))
                cur, ws_cur, t_cur, started = [], ws, i, True
            ws_prev = ws
    left = [(t, v) for w, t, v in words if w == 0]
    pos = [v < 0x8000 for _t, v in left]
    flips = [k for k in range(1, len(pos)) if pos[k] != pos[k - 1]]
    rises = [left[k][0] for k in flips if pos[k]]
    runs = [(pos[a], b - a) for a, b in zip(flips, flips[1:])]
    per = [b - a for a, b in zip(rises, rises[1:])]
    fsp = sorted(set(b - a for a, b in zip(ws_rise, ws_rise[1:])))
    fmean = (ws_rise[-1] - ws_rise[0]) / (len(ws_rise) - 1) if len(ws_rise) > 1 else None
    return dict(frame_cyc=fsp, frame_mean=fmean, periods=sorted(set(per)), n_rises=len(rises),
                highs=sorted(set(n for h, n in runs if h)), lows=sorted(set(n for h, n in runs if not h)),
                hz=round(60e6 / (sum(per) / len(per)), 3) if per else None)


def am_judge_for(L, tag, must_fire=False):
    """(12-21, the video) ONE A-MINOR STEP (bench_progs.AmStep): av_judge_for's two halves (the I2S
    words == the tone's cyclically, WS inside the low phase; the DMX frames on E1.11's grid, == the
    frame, break-to-break == the loop period) PLUS THE PITCH from the sim's own I2S wire
    (tone_pitch): every WS-rise spacing 1,248 +- 2 cycles and their mean 1,248, >= 2 rising sign changes,
    every rising-to-rising period == N_EXPECT frames exactly, the high / low runs N_EXPECT // 2 and
    N_EXPECT - N_EXPECT // 2, and the measured Hz within CENTS_MAX of the note's true pitch.
    `must_fire`: the arm passes only if BOTH the pitch and the DMX half are RED"""
    import json
    import math
    base = av_judge_for(L, tag)

    def judge(res, d, dump, tmp):
        p = base(res, d, dump, tmp)
        j = os.path.join(tmp, "%s_i2s.bin" % tag)              # av_judge_for's remapped I2S dump
        m = tone_pitch(j, L.TONE.FRAME)
        n = L.N_EXPECT
        want = n * L.TONE.FRAME
        pp = []
        # WS lands 10 or 11 cycles after its BCLK fall (the 39-cycle bit's 10 / 10 / 10 / 9 slots), so
        # one spacing may be +-1; the MEAN over the run must be the frame exactly
        if (not m["frame_cyc"] or min(m["frame_cyc"]) < L.TONE.FRAME - 2 or max(m["frame_cyc"]) > L.TONE.FRAME + 2
                or abs(m["frame_mean"] - L.TONE.FRAME) > 0.01):
            pp.append("WS rises %s cycles apart (mean %s), want %d +- 2, mean %d"
                      % (m["frame_cyc"], m["frame_mean"], L.TONE.FRAME, L.TONE.FRAME))
        if m["n_rises"] < 2:
            pp.append("%d rising sign changes in the left samples, want >= 2" % m["n_rises"])
        if m["periods"] != [want]:
            pp.append("tone period %s cycles, want %d (N %d x %d)" % (m["periods"], want, n, L.TONE.FRAME))
        if m["highs"] and m["highs"] != [n // 2] or m["lows"] and m["lows"] != [n - n // 2]:
            pp.append("square halves high %s / low %s frames, want %d / %d"
                      % (m["highs"], m["lows"], n // 2, n - n // 2))
        f0 = L.true_hz()
        cents = 1200 * math.log2(m["hz"] / f0) if m["hz"] else None
        if cents is None or abs(cents) > L.CENTS_MAX:
            pp.append("measured %s Hz = %s cents from %s (%.3f Hz), want within %.0f"
                      % (m["hz"], None if cents is None else round(cents, 2), L.NOTE, f0, L.CENTS_MAX))
        av = AV_RES.get(tag, {})
        AM_RES[tag] = dict(note=L.NOTE, target_hz=round(f0, 3), hz=m["hz"],
                           cents=None if cents is None else round(cents, 2), n=n,
                           frames_measured=(m["periods"][0] // L.TONE.FRAME if len(m["periods"]) == 1 else None),
                           frame_cyc=m["frame_cyc"], frame_mean=m["frame_mean"], periods=m["periods"], highs=m["highs"], lows=m["lows"],
                           words=av.get("words"), ws=av.get("ws"), dmx=av.get("dmx"),
                           i2s_problems=av.get("i2s_problems"), dmx_problems=av.get("dmx_problems"),
                           pitch_problems=pp)
        print("    PITCH (%s): %s" % (tag, {k: AM_RES[tag][k] for k in ("note", "target_hz", "hz", "cents", "frames_measured",
                                                                       "frame_cyc", "frame_mean", "highs", "lows")}))
        print("    AMRES " + json.dumps({tag: AM_RES[tag]}, default=str))
        if must_fire:
            dp = av.get("dmx_problems") or []
            for x in pp:
                print("    (must-fire) %s" % x)
            if dp and pp:
                return []
            return ["MUST-FIRE SURVIVED: %s" % ("the pitch passed" if not pp else "the DMX half passed")]
        return p + pp
    return judge


def dshot_judge(res, d, dump, tmp):
    """ESC: DShot600 looped, on the routed pin (J11 A20 = bit 1): every packet's 16 bits by its
    high widths, the CRC, value 0, the packet period 60,000 +- 40 cycles, >= 3 packets (two wraps)"""
    p, det = BP.DShot600.judge(remap(dump, os.path.join(tmp, "dshot.bin"), {1: 1}))
    print("    DShot600: %s" % det)
    return p


#: (12-25) the Manchester arms: arm -> its bench_progs class (manch_thomas / manch_skew: MUST-FIRES)
MANCH_ARMS = {"manch10": BP.Manch10, "manch1": BP.Manch1, "manch_thomas": BP.ManchThomas,
              "manch_skew": BP.ManchSkew}
MANCH_MF = ("manch_thomas", "manch_skew")


def manch_wire(dump, name):
    """the bench dump -> capture_judge.j_manch (the capture's own judge) on board pins 1 (A) and 2 (B)"""
    import numpy as np
    import capture_judge as CJ
    ed = {b: (np.array(ts, np.int64), l0) for b, (ts, l0) in BP.spitgt_dump_edges(dump, {1: 1, 2: 2}).items()}
    n = os.path.getsize(dump)
    cfg = dict(program=name, table=[["OFF", 0], ["PP", 9], ["PP", 10]] + [["OFF", 0]] * 5)
    return CJ.j_manch(CJ.CHIP_HZ, ed, 0, n - 1, n, cfg)


def manch_judge_for(name):
    M = MANCH_ARMS[name]
    must_fire = name in MANCH_MF

    def judge(res, d, dump, tmp):
        """(12-25) MANCHESTER TX looped, on the routed pins (A = J11 A20 = bit 1, B = AA20 = bit 2: run_manch's
        own dump layout): run_manch.decoder_judge (>= 2 frames == D5 DE AD BE, B == ~A), at 1 Mb/s also
        run_manch.sigrok_judge (`ook`, invert=yes), and capture_judge.j_manch (the bench's capture judge) on
        the same dump. A MUST-FIRE (manch_thomas / manch_skew) passes only if BOTH decoders are red."""
        import run_manch as RM
        j = remap(dump, os.path.join(tmp, "%s.bin" % name), {1: 1, 2: 2})
        p = RM.decoder_judge(j, M.H)
        frames, _bp, _err = RM.decode(j, M.H)
        print("    run_manch decoder (h = %d): %s" % (M.H, [None if f is None else " ".join("%02X" % x for x in f)
                                                         for f in (frames or [])[:4]]))
        if M.H == 30 and not must_fire:
            sp, lines = RM.sigrok_judge(j)
            print("    sigrok ook (invert=yes): %s" % "; ".join(lines[:1]))
            p += sp
        wp, wd = manch_wire(dump, name)
        print("    wire (capture_judge.j_manch): %s %s" % (wd, wp or "ok"))
        if must_fire:
            print("    must-fire: run_manch %s, capture decoder %s" % ("RED" if p else "green", "RED" if wp else "green"))
            if p and wp:
                return []
            return ["MUST-FIRE SURVIVED: %s passed" % ("run_manch's decoder" if not p else "the capture decoder")]
        return p + ["wire: " + x for x in wp]
    return judge


#: (12-25) the IRIG-B arms (bench_progs.IrigB*; the bench's own "irig" -- U = 60,000, 3 frames, 181 M cycles --
#: is exported, not simulated: irig_real runs its image's real 1 ms unit, irig_sim its schedule's shape)
IRIG_ARMS = {"irig_sim": BP.IrigBSim, "irig_real": BP.IrigBReal, "irig_short": BP.IrigBShort,
             "irig_bad": BP.IrigBBad}
IRIG_MF = ("irig_short", "irig_bad")
IRIG_PINS = {0: 0, 1: 1, 2: 2, 4: 4}                 # ref, IRIG, 1PPS, the marker (board pins)


def irig_cfg(name):
    """the arm's config in bench.py's export form (capture_judge's _pin reads the table)"""
    tb = BP.IrigB.table()
    return dict(program=name, table=[[("OFF", "IN", "PP", "OD")[(b >> 4) & 3], b & 0xF] for b in tb])


def irig_wire(dump, name):
    """the bench dump -> capture_judge.j_irig (the capture's own judge) on board pins 0, 1, 2, 4"""
    import numpy as np
    import capture_judge as CJ
    ed = {b: (np.array(ts, np.int64), l0) for b, (ts, l0) in BP.spitgt_dump_edges(dump, IRIG_PINS).items()}
    n = os.path.getsize(dump)
    return CJ.j_irig(CJ.CHIP_HZ, ed, 0, n - 1, n, irig_cfg(name))


def irig_real_judge(res, d, dump, tmp):
    """(12-25) THE REAL 1 ms UNIT (bench_progs.IrigBReal: IrigB's image, U = 60,000, the stream's first 8 units):
    the first IRIG pulse (symbol 98, a '0') exactly 2 U = 120,000 cycles +- JITTER; the marker's falls after the
    lock exactly U apart (+- JITTER; the last, the run's end, not judged), >= 8; the lock latency 1..LAT_MAX + 2
    cycles (the reference's rise -> the first IRIG rise, both on board pins); no 1PPS pulse (8 units of zeros)"""
    C = BP.IrigBReal
    ed = BP.spitgt_dump_edges(dump, IRIG_PINS)
    n = os.path.getsize(dump)
    pi = BP._edge_pulses(ed[1][0], ed[1][1], 0, n)
    p = []
    if not pi or abs(pi[0][1] - 2 * C.U) > C.JITTER:
        p.append("IRIG pulses %s, want the first %d +- %d cycles" % (pi[:2], 2 * C.U, C.JITTER))
    t0 = pi[0][0] if pi else 0
    mf = [x for x in BP._edge_dirs(ed[4][0], ed[4][1], 0, n, False) if x >= t0]
    mg = [y - x for x, y in zip(mf, mf[1:])][:-1]
    if len(mg) < 7 or any(abs(g - C.U) > C.JITTER for g in mg):
        p.append("marker periods %s, want >= 7 of exactly %d +- %d" % (sorted(set(mg)), C.U, C.JITTER))
    rr = [x for x in BP._edge_dirs(ed[0][0], ed[0][1], 0, n, True) if x <= t0]
    lat = (t0 - rr[-1]) if (rr and pi) else None
    if lat is None or not 0 < lat <= C.LAT_MAX + 2:
        p.append("lock latency %s cycles, want 1..%d" % (lat, C.LAT_MAX + 2))
    pp = [x for x in BP._edge_pulses(ed[2][0], ed[2][1], 0, n) if x[0] >= t0]
    if pp:
        p.append("a 1PPS pulse %s in the first 8 units (want none)" % (pp[:1],))
    print("    IRIG real unit: first pulse %s, marker periods %s (%d falls), lock latency %s cycles"
          % (pi[:1], sorted(set(mg)), len(mf), lat))
    return p


def irig_judge_for(name):
    C = IRIG_ARMS[name]
    must_fire = name in IRIG_MF

    def judge(res, d, dump, tmp):
        """(12-25) IRIG-B + 1PPS on the routed pins, remapped to run_irig's PEER 7 layout (bit 0 IRIG = J11 A20,
        bit 1 1PPS = AA20, bit 2 the reference = J11 B20): run_irig.frame_judge (one frame == day 340
        12:34:56 year 26 SBS 45,296, every pulse a whole unit, the bit period 10 units, 1PPS 100 units high),
        sigrok `pwm` (run_irig.pwm_judge: 20 / 50 / 80 % duty), and capture_judge.j_irig (the bench's capture
        judge: + the lock latency, the 1PPS 20 cycles after the Pr edge, the marker one unit a fall) on the same
        dump. irig_real: irig_real_judge. A MUST-FIRE (irig_short / irig_bad) passes only if frame_judge AND
        the capture judge are both red."""
        import run_irig as R
        if name == "irig_real":
            return irig_real_judge(res, d, dump, tmp)
        xp = re.search(r"^XPPS (\d+)$", res["out"], re.M)
        print("    reference PPS (PEER 25) rises at %s" % (", ".join(re.findall(r"^XPPS (\d+)$", res["out"], re.M)) or "-"))
        j = remap(dump, os.path.join(tmp, "%s.bin" % name), {0: 1, 1: 2, 2: 0})
        fp, got, _sym = R.frame_judge(j, C.U)
        print("    run_irig frame_judge: decoded %s %s" % (got, fp[:2] or "ok"))
        p = list(fp)
        if not must_fire:
            sp, duty = R.pwm_judge(j)
            print("    sigrok pwm duty counts: %s" % duty)
            p += sp
        wp, wd = irig_wire(dump, name)
        print("    wire (capture_judge.j_irig): %s %s" % (wd, wp or "ok"))
        if must_fire:
            print("    must-fire: frame_judge %s, capture judge %s" % ("RED" if fp else "green", "RED" if wp else "green"))
            if fp and wp:
                return []
            return ["MUST-FIRE SURVIVED: %s passed" % ("run_irig.frame_judge" if not fp else "the capture judge")]
        if not xp:
            p.append("no XPPS line: PEER 25 never raised the reference")
        return p + ["wire: " + x for x in wp]
    return judge


def servo_judge(res, d, dump, tmp):
    """ESC / servo PWM looped: every high pulse PULSE_US (60,000 cycles) +- 2, rising edges 20 ms
    (1,200,000 cycles) +- 2 apart, >= 2 pulses"""
    with open(dump, "rb") as fh:
        a = [(x >> 1) & 1 for x in fh.read()]
    rises = [i for i in range(1, len(a)) if a[i] and not a[i - 1]]
    falls = [i for i in range(1, len(a)) if not a[i] and a[i - 1]]
    widths = [next((f for f in falls if f > r), None) for r in rises]
    widths = [f - r for r, f in zip(rises, widths) if f is not None]
    gaps = [y - x for x, y in zip(rises, rises[1:])]
    print("    servo: pulses %s cycles, periods %s" % (widths[:4], gaps[:3]))
    p = []
    want_w = BP.ServoPwm.PULSE_US * 60
    if len(widths) < 2 or any(abs(w - want_w) > 2 for w in widths):
        p.append("pulse widths %s, want %d +- 2 (>= 2 pulses)" % (widths[:4], want_w))
    if not gaps or any(abs(g - BP.ServoPwm.PERIOD) > 2 for g in gaps):
        p.append("periods %s, want %d +- 2" % (gaps[:3], BP.ServoPwm.PERIOD))
    return p


def clockout_judge(res, d, dump, tmp):
    """HW-5: every period of the routed pin exactly 60,000 board cycles, high exactly 30,000,
    across the loop's wraps (>= 3 periods): the program divides the clock with no jitter"""
    with open(dump, "rb") as fh:
        a = [(x >> 1) & 1 for x in fh.read()]
    rises = [i for i in range(1, len(a)) if a[i] and not a[i - 1]]
    falls = [i for i in range(1, len(a)) if not a[i] and a[i - 1]]
    # periods from BOTH edges (the run starts high: the dump has no first rise)
    per = sorted({y - x for x, y in zip(rises, rises[1:])} | {y - x for x, y in zip(falls, falls[1:])})
    hi = sorted({next(f for f in falls if f > r) - r for r in rises if any(f > r for f in falls)})
    print("    clock out: periods %s, highs %s (%d rises, %d falls)" % (per, hi, len(rises), len(falls)))
    p = []
    if len(rises) + len(falls) < 4 or per != [BP.ClockOut.PERIOD]:
        p.append("periods %s, want exactly [%d] over >= 4 edges" % (per, BP.ClockOut.PERIOD))
    if hi != [BP.ClockOut.HALF]:
        p.append("highs %s, want exactly [%d]" % (hi, BP.ClockOut.HALF))
    # the start-up high (dump start -> first fall): pinned, the capture judge checks the board's
    if not (a and a[0] == 1 and falls and falls[0] == BP.ClockOut.START_HIGH):
        p.append("start-up high %s, want exactly %d (bench_progs.ClockOut.START_HIGH)"
                 % (falls[0] if (a and a[0] and falls) else None, BP.ClockOut.START_HIGH))
    return p


def ws2812_judge(res, d, dump, tmp):
    """WS2812B: bench_progs.Ws2812.judge on the routed pin (J11 A20 = bit 1): every pulse in BOTH
    datasheet tables' windows, the 192 bits == the GRB feed, the latch low >= 280 us"""
    p, det = BP.Ws2812.judge(remap(dump, os.path.join(tmp, "ws.bin"), {1: 1}))
    print("    WS2812: %s" % det)
    return p


def ws2812_sk_judge(res, d, dump, tmp):
    """(B14, 12-16) bench_progs.Ws2812Sk6812.judge: every pulse in the SK6812 table's window, the 192
    bits == the GRB feed, the latch low >= 280 us"""
    p, det = BP.Ws2812Sk6812.judge(remap(dump, os.path.join(tmp, "wsk.bin"), {1: 1}))
    print("    WS2812 (SK6812 timing): %s" % det)
    return p


def ws2812_dark_judge(res, d, dump, tmp):
    """(12-16) bench_progs.Ws2812Dark.judge: 192 zero bits in the SK6812 windows, the latch"""
    p, det = BP.Ws2812Dark.judge(remap(dump, os.path.join(tmp, "wsd.bin"), {1: 1}))
    print("    WS2812 DARK: %s" % det)
    return p


def spitgt_judge_for(S):
    def judge(res, d, dump, tmp):
        """HW-6: PEER 20 (the class's mode at its SCK_HZ, waiting for READY) read every MISO byte ==
        the feed's (A0+k, 50+k); MOSI-capturing: the PC got every MOSI byte the master sent (30+k,
        C0+k), N transactions; MISO-only (SpiTarget1M, 12-20): the PC got nothing"""
        got = re.findall(r"^SPIM (\d+) ([0-9a-f]{2}) ([0-9a-f]{2}) ([0-9a-f]{2}) ([0-9a-f]{2})$", res["out"], re.M)
        p = []
        miso = [int(x, 16) for g in got for x in g[1:3]]
        print("    master: %d transactions, MISO %s" % (len(got), " ".join("%02X" % b for b in miso[:8])))
        if miso != S.miso():
            p.append("MISO %s != the feed %s" % (miso, S.miso()))
        pp, det = PJ.judge("spi_target" if S.MOSI_CAP else "spi_target_miso", bytes(res["pcrx"]), {})
        print("    part judge: %s" % det)
        return p + pp
    return judge


spitgt_judge = spitgt_judge_for(BP.SpiTarget)


#: (12-23) the SPI-target board pins (bench_feed's spitgt table: SCK 2, MOSI 3, CS 4, MISO 5) and the chip's
#: clock (a dump byte a cycle)
SPITGT_BOARD = dict(SCK=2, MOSI=3, CS=4, MISO=5)
CHIP_HZ = 60e6


def spitgt_mode_for(S):
    """(12-23) spitgt_m2 / spitgt_m3: spitgt's judge (MISO == the feed's, the part judge on the PC's MOSI) +
    bench_progs.spitgt_mode_judge on the dump: SCK == CPOL at every CS fall, every data change >= a quarter
    period from the mode's sample edges, N CS frames"""
    base = spitgt_judge_for(S)

    def judge(res, d, dump, tmp):
        p = base(res, d, dump, tmp)
        mp, md = BP.spitgt_mode_judge(S, BP.spitgt_dump_edges(dump, SPITGT_BOARD), 1 / CHIP_HZ)
        print("    MODE %d: %s" % (S.MODE, md))
        if md["cs_falls"] != S.N:
            mp.append("MODE: %d CS falls, want %d" % (md["cs_falls"], S.N))
        return p + mp
    return judge


def b3b_wire(dump, tmp):
    """the bench dump -> capture_judge.j_b3b (the capture's own judge) on the board pins' edges"""
    import numpy as np
    import capture_judge as CJ
    ed = {b: (np.array(ts, np.int64), l0) for b, (ts, l0) in BP.spitgt_dump_edges(dump, {b: b for b in range(8)}).items()}
    n = os.path.getsize(dump)
    return CJ.j_b3b(CJ.CHIP_HZ, ed, 0, n - 1, n, {})


def b3b_judge(res, d, dump, tmp):
    """(12-23) bench_progs.B3bBench through the switchboard (PEER 24 = the Pico): the bench's own verdict
    (bench_problems: no underrun, no TX-full), the master's MISO == the feed's (SPIM, A0+k 50+k), the PC
    bytes through part_judges.b3b_rx, the PC stream == the glue's decoded RX in order (RXK), the RX-drops
    (engine pushes RXP - RXK) by lane, and capture_judge.j_b3b on the routed pins (the capture's judge)"""
    B = BP.B3bBench
    got = re.findall(r"^SPIM (\d+) ([0-9a-f]{2}) ([0-9a-f]{2}) ([0-9a-f]{2}) ([0-9a-f]{2})$", res["out"], re.M)
    miso = [int(x, 16) for g in got for x in g[1:3]]
    p = [] if miso == B.miso() else ["master MISO %s != the feed %s" % (miso, B.miso())]
    stm = re.search(r"^STATUS st=([0-9a-f]{2})", res["out"], re.M)
    pp, det = PJ.judge("b3b_rx", bytes(res["pcrx"]), {"_status": int(stm.group(1), 16) if stm else None})
    rxp = [(int(k), int(b, 16)) for k, b, _t in re.findall(r"^RXP (\d) ([0-9a-f]{2}) (\d+)$", res["out"], re.M)]
    rxk = [(int(k), int(b, 16)) for k, b, _t in re.findall(r"^RXK (\d) ([0-9a-f]{2}) (\d+)$", res["out"], re.M)]
    by = {k: (sum(1 for x, _b in rxp if x == k), sum(1 for x, _b in rxk if x == k)) for k in sorted(set(x for x, _b in rxp))}
    print("    master: %d transactions, MISO %s" % (len(got), " ".join("%02X" % b for b in miso[:12])))
    print("    part judge b3b_rx: %s %s" % (det, pp or "ok"))
    print("    RX by lane (engine pushes, reached the PC): %s; RX-drops %d" % (by, len(rxp) - len(rxk)))
    if [b for _k, b in rxk] != list(res["pcrx"]):
        p.append("the PC's %d bytes != the glue's %d decoded RX payloads, in order" % (len(res["pcrx"]), len(rxk)))
    wp, wd = b3b_wire(dump, tmp)
    print("    wire (capture_judge.j_b3b): %s" % wd)
    d["b3b_result"] = dict(rx_by_lane=by, rx_drops=len(rxp) - len(rxk), part=det, wire=wd)
    return p + pp + ["wire: " + x for x in wp]


#: (12-23) B3b MUST-FIRES (arms on b3b's recording): b3b_early = every queue-1..3 push n >= 2 moved to its
#: pop n-2 minus 100 (BEFORE the pop that makes room) -> TX-full; b3b_mode3 = the Pico in SPI mode 3 (the
#: target's image is mode 0: its first SCK edge, a fall, already moves MISO a bit) -> the master's MISO wrong.
#: (Mode 1 is NOT one: the target's change edge is then the master's sample edge, a few cycles of hold, and
#: every byte still reads -- simulated 12-23.) Red for its reason = the arm passes; the bench's own verdict
#: is not added (a TX-full is the point of b3b_early)
B3B_EARLY = 100
B3B_MF = {"b3b_early": "TXFULL", "b3b_mode3": "MISO"}


def b3b_mf_for(name):
    def judge(res, d, dump, tmp):
        want = B3B_MF[name]
        if want == "TXFULL":
            red = "TXFULL" in res["fails"]
            print("    must be red on TX-full: fails %s" % res["fails"])
        else:
            got = re.findall(r"^SPIM (\d+) ([0-9a-f]{2}) ([0-9a-f]{2})", res["out"], re.M)
            miso = [int(x, 16) for g in got for x in g[1:3]]
            red = len(got) == BP.B3bBench.N and miso != BP.B3bBench.miso()
            print("    must be red on the master's MISO: %s" % " ".join("%02X" % b for b in miso))
        return [] if red else ["must-fire %s survived (want red on %s)" % (name, want)]
    return judge


#: (12-23) MUST-FIRES (arms): the WRONG-CPOL image (same CPHA) under the right master, judged as the mode:
#: arm -> (the image's program, the judged class, the peer's mode). Red on MARGIN (the image changes MISO
#: on the master's sample edge) = the arm passes; the bytes are recorded, not required (they may still read)
SPITGT_MF = {"m2_img0": ("spitgt", BP.SpiTargetM2, 2), "m3_img1": ("spitgt_m1", BP.SpiTargetM3, 3)}


def spitgt_mf_for(name):
    _src, S, _m = SPITGT_MF[name]

    def judge(res, d, dump, tmp):
        bp = spitgt_judge_for(S)(res, d, dump, tmp)
        mp, md = BP.spitgt_mode_judge(S, BP.spitgt_dump_edges(dump, SPITGT_BOARD), 1 / CHIP_HZ)
        print("    MODE %d (must be red on MARGIN): %s; %s; bytes: %s" % (S.MODE, mp or "green", md, bp or "as the feed"))
        if any(x.startswith("MARGIN") for x in mp):
            return []
        return ["must-fire %s survived: the mode judge passed a wrong-CPOL image (%s)" % (name, mp)]
    return judge


def usb_judge(res, d, dump, tmp):
    """HW-3 glue promises: the attach pad (AB18, bit 4) HIGH on every dumped cycle of the live run
    (the dump starts one cycle after the release) and the bench's monitor found nothing (it now
    expects HI driven); PEER 21's USBCHK: the chip's uio_in[3:2] == the pads whenever the chip does
    not drive them, over the J / K / SE0 pattern"""
    with open(dump, "rb") as fh:
        raw = fh.read()
    live = raw[:max(0, len(raw) - 300)]
    p = []
    low = sum(1 for x in live if not (x >> 4) & 1)
    print("    attach pad high on %d of %d live cycles" % (len(live) - low, len(live)))
    if not live or low:
        p.append("the attach pad was low on %d live cycles" % low)
    for l in re.findall(r"^USBMIS .*$", res["out"], re.M):
        print("    " + l)
    m = re.search(r"^USBCHK checked=(\d+) mismatches=(\d+)$", res["out"], re.M)
    print("    %s" % (m.group(0) if m else "no USBCHK line"))
    if not m or int(m.group(1)) < 1000 or int(m.group(2)):
        p.append("the D+ / D- feedback: %s" % (m.group(0) if m else "no USBCHK"))
    return p


# ================================================================ (12-22) HW-3 M1: usb_desc8
#: the bench fail tags an arm EXPECTS (each with its reason): only these are dropped from its verdict.
#: usb_desc8: the looped buffer load is refused while READY and lands in 2-deep queues before the USB
#: lane is live -> sticky TX-full by design (fpga/host/bench.py STATUS_ALLOWED, the bench's twin)
ARM_FAILS_OK = {"usb_desc8": ("TXFULL",)}


# ---- (12-25) B31 SWD / B32 JTAG: the chip as the debug host (bench_progs.SwdDpidr / JtagIdcode) ----
def tap_wire(fn, d, dump):
    """the bench dump -> capture_judge's own edge judge (j_swd / j_jtag) on the board pins' edges, with the
    arm's table (as b3b_wire): the capture judge is proved on the simulation before a capture reaches it"""
    import numpy as np
    import capture_judge as CJ
    ed = {b: (np.array(ts, np.int64), l0) for b, (ts, l0) in BP.spitgt_dump_edges(dump, {b: b for b in range(8)}).items()}
    n = os.path.getsize(dump)
    cfg = dict(table=[[CJ.MODE_NAMES[(b >> 4) & 3], b & 0xF] for b in d["table"]])
    return getattr(CJ, fn)(CJ.CHIP_HZ, ed, 0, n - 1, n, cfg)


def swd_parts(res, d, dump, tmp):
    """(12-25) everything the swd arm and its must-fires read: run_swd's host judge (trn, ACK, DPIDR, parity,
    released: every read), its peer judge, sigrok swd (SWCLK bit 0 <- board 6, SWDIO bit 1 <- board 3), the part
    judge, the capture judge on the dump"""
    S = BP.SwdDpidr
    r = {"rx": [(0, x, 0) for x in res["pcrx"]], "out": res["out"]}
    hp, reads = SW.host_judge(r)
    sw, ok, bad, resp = SW.peer_judge(r)
    print("    peer: switch seen %d, valid A5 requests %d, refused %d, answered %d" % (sw, ok, bad, resp))
    for n, x in enumerate(reads[:3]):
        print("    read %d: trn %d ACK %s DPIDR 0x%08X parity %d"
              % (n, x[0], x[1:4], sum(b << i for i, b in enumerate(x[4:36])), x[36]))
    j = remap(dump, os.path.join(tmp, "swd_judge.bin"), {0: S.BOARD_SWCLK, 1: S.BOARD_SWDIO})
    sp, lines = SW.sigrok_judge(j)
    print("    sigrok swd: %s" % " | ".join([l.split(":", 1)[1].strip() for l in lines if l.startswith("swd-1:")][:6]))
    pp, pdet = PJ.judge("swd_dpidr", bytes(res["pcrx"]), dict(swd_reads=S.NREADS))
    print("    part judge swd_dpidr: %s %s" % (pdet, pp or "ok"))
    wp, wd = tap_wire("j_swd", d, dump)
    print("    wire (capture_judge.j_swd): %s %s" % (wd, wp or "ok"))
    return dict(host=hp, reads=reads, peer=(sw, ok, bad, resp), sigrok=sp, part=pp, wire=wp)


def swd_judge(res, d, dump, tmp):
    """(12-25) B28 on PEER 1: every judge green, exactly NREADS reads, the peer saw the switch and answered
    every read and refused >= 1 request (the later loops' E79Eh: run_swd's non-vacuity), PC == tb_t0"""
    S = BP.SwdDpidr
    x = swd_parts(res, d, dump, tmp)
    sw, ok, bad, resp = x["peer"]
    p = list(x["host"])
    if len(x["reads"]) != S.NREADS:
        p.append("%d complete reads, want %d" % (len(x["reads"]), S.NREADS))
    if sw < 1 or ok < S.NREADS or resp < S.NREADS:
        p.append("the peer: switch %d, valid requests %d, answered %d (want >= 1, %d, %d)" % (sw, ok, resp, S.NREADS, S.NREADS))
    if bad < 1:
        p.append("non-vacuity: the peer never refused a request (the later loops' E79Eh must be)")
    return p + x["sigrok"] + x["part"] + ["wire: " + y for y in x["wire"]] + \
        pc_vs_direct(res, d["direct_rx"], 5 * S.NREADS)


def jtag_parts(res, d, dump, tmp):
    """(12-25) run_jtag's host judge (both loops' rule, here every read), the TAP's captures, sigrok jtag (TCK
    bit 0 <- board 2, TMS bit 1 <- board 4, TDI bit 2 <- board 6, TDO bit 3 <- board 5), the part judge, the
    capture judge on the dump"""
    J = BP.JtagIdcode
    r = {"rx": [(0, x, 0) for x in res["pcrx"]], "out": res["out"]}
    ids = JT.ids(r)
    hp = JT.host_judge(r)
    hp += ["read %d: 0x%08X, want 0x%08X" % (n, v, JT.IDCODE) for n, v in enumerate(ids) if n >= 2 and v != JT.IDCODE]
    caps = re.findall(r"^JTAGCAP \d+ (\d)$", res["out"], re.M)
    print("    TAP: Capture-DR %d time(s), IDCODE selected in %d" % (len(caps), caps.count("1")))
    print("    chip: %s" % ", ".join("0x%08X" % v for v in ids[:4]))
    j = remap(dump, os.path.join(tmp, "jtag_judge.bin"), {0: J.BOARD_TCK, 1: J.BOARD_TMS, 2: J.BOARD_TDI, 3: J.BOARD_TDO})
    sp, lines = JT.sigrok_judge(j)
    print("    sigrok jtag: %s" % " | ".join([l for l in lines if "0x" in l.lower()][:2]))
    pp, pdet = PJ.judge("jtag_idcode", bytes(res["pcrx"]), dict(jtag_reads=J.NREADS))
    print("    part judge jtag_idcode: %s %s" % (pdet, pp or "ok"))
    wp, wd = tap_wire("j_jtag", d, dump)
    print("    wire (capture_judge.j_jtag): %s %s" % (wd, wp or "ok"))
    return dict(host=hp, ids=ids, caps=caps, sigrok=sp, part=pp, wire=wp)


def jtag_judge(res, d, dump, tmp):
    """(12-25) B29 on PEER 2: every judge green, NREADS reads, the TAP captured IDCODE NREADS times, PC == tb_t0"""
    J = BP.JtagIdcode
    x = jtag_parts(res, d, dump, tmp)
    p = list(x["host"])
    if len(x["ids"]) != J.NREADS:
        p.append("%d complete IDCODE reads, want %d" % (len(x["ids"]), J.NREADS))
    if x["caps"].count("1") < J.NREADS:
        p.append("the TAP captured IDCODE %d time(s), want >= %d" % (x["caps"].count("1"), J.NREADS))
    return p + x["sigrok"] + x["part"] + ["wire: " + y for y in x["wire"]] + \
        pc_vs_direct(res, d["direct_rx"], 5 * J.NREADS)


#: (12-25) the SWD / JTAG MUST-FIRES (arms): arm -> (the program it runs, extra tb_bench_core plusargs, the reason
#: it must be red for: a word every red judge's line must hold). Red for its reason in the host judge AND the part
#: judge AND the capture judge (the bench's own verdict still clean) = the arm passes
TAP_MF = {"swd_badpar": ("swd", ["+BADPAR=1"], "parity"),
          "swd_noswitch": ("swd_noswitch", [], "ACK"),
          "jtag_bypass": ("jtag", ["+BYPASS=1"], "0x"),
          "jtag_short": ("jtag_short", [], "0x")}


def tap_mf_for(name):
    _src, _plus, why = TAP_MF[name]

    def judge(res, d, dump, tmp):
        x = (swd_parts if name.startswith("swd") else jtag_parts)(res, d, dump, tmp)
        p = []
        for k in ("host", "part", "wire"):
            hit = [y for y in x[k] if why in y]
            print("    must be red on %r in the %s judge: %s" % (why, k, hit[:1] or "*** GREEN"))
            if not hit:
                p.append("must-fire %s survived the %s judge (want red on %r): %s" % (name, k, why, x[k][:2]))
        return p
    return judge
BENCH_PROGS = os.path.join(ROOT, "fpga", "bench", "switchboard", "progs")


def usb_desc8_judge(res, d, dump, tmp):
    """THE GLUE'S PROMISE for usb_desc8 (the chip's side is `usb_desc8_host`): usb's pin checks (the
    attach pad high, D+ / D- fed back), the feed replayed EVERY pass AT ITS CYCLE -- every push the
    glue starts (tb_bench_core +PUSHLOG: its rt) is entry i of pass n at off_i + n x PERIOD + one
    constant, for every entry of every pass begun (2 wraps: passes 0, 1, 2) and nothing else, no
    late push -- and the TX-full, where it sets, set by the first pass's buffer load (the 2-deep
    queues before the USB lane is live). (The glue's own npush counter is cleared by the BREAK that
    stops a loop run, so the push count is taken from PUSHLOG, not from STATUS.)"""
    p = usb_judge(res, d, dump, tmp)
    # the allowance's own must-fire (synthetic results): TXFULL alone is dropped, any other tag beside
    # it stays red, and an arm without the allowance is red on TXFULL
    syn = lambda tags: dict(end=True, ok=False, fails=tags, failtxt=["*** BENCH-FAIL %s: x" % t for t in tags])
    al = ARM_FAILS_OK["usb_desc8"]
    mf = [bench_problems(syn(["TXFULL"]), al) == [], bool(bench_problems(syn(["TXFULL", "LATE"]), al)),
          bool(bench_problems(syn(["TXFULL"]))), bool(bench_problems(dict(syn([]), ok=False), al))]
    print("    ARM_FAILS_OK must-fires (TXFULL dropped; +LATE red; no allowance red; no ok line red): %s"
          % ("4/4" if all(mf) else mf))
    if not all(mf):
        p.append("ARM_FAILS_OK's allowance is not exact: %s" % mf)
    ents = d["entries"][:-1]
    per = d["loop_period"]
    got = [int(t) for _k, t in re.findall(r"^PUSHAT (\d+) rt (\d+) edges", res["out"], re.M)]
    # every entry of every pass, in order: the run's pushes must be a prefix of this, at least the
    # passes 0..LOOP_PASSES whole (a pass begun just before the BREAK may add a part of the next)
    want = [o + n * per for n in range(LOOP_PASSES + 2) for o, _t, _b, _m in ents]
    need = len(ents) * (LOOP_PASSES + 1)
    c = got[0] - want[0] if got else None
    print("    PUSHLOG: %d pushes (%d a pass), first at rt %s = entry 0's offset %d + %s"
          % (len(got), len(ents), got[:1], want[0], c))
    if c is None or abs(c) > 2 or len(got) < need or [t - c for t in got] != want[:len(got)]:
        bad = next((i for i, (x, y) in enumerate(zip(got, want)) if x - (c or 0) != y), len(got))
        p.append("the glue's pushes are not entry i at off_i + n x %d (+%s) for passes 0..%d: %d pushes, "
                 "first wrong %d (%s, want %s)" % (per, c, LOOP_PASSES, len(got), bad,
                                                   got[bad] if bad < len(got) else None,
                                                   want[bad] + (c or 0) if bad < len(want) else None))
    tf = re.search(r"^TXFULL-AT push (\d+) .*$", res["out"], re.M)
    print("    %s" % (tf.group(0) if tf else "no TX-full"))
    if tf and int(tf.group(1)) >= len(ents):
        p.append("TX-full first at push %s: not the first pass's (pre-live) load" % tf.group(1))
    return p


#: the chip-side proof's host (tb_usbdev, cycles from run entry; the glue's release ~ the same
#: origin): a Windows-shaped low-speed enumeration start, retries 1 ms (60,000 cycles) apart
D8_GETDESC = [0x80, 0x06, 0x00, 0x01, 0x00, 0x00, 0x40, 0x00]      # GET_DESCRIPTOR(device, 64): Windows'
D8_NCYC, D8_NCYC_MF = 700000, 230000
D8_EXPECT = [("ACK", 1), ("NAK", 2), ("NAK", 3), ("DESC", 4), ("ACK", 7), ("ACK", 10), ("NAK", 11),
             ("DESC", 12), ("DESC", 13), ("NAK", 15)]


def d8_host():
    import usbdev as V
    P, T = V.pkt, V.token
    s0, in0, ack = P(T(V.PID_SETUP, 0)), P(T(V.PID_IN, 0)), P([0x80, V.PID_ACK])
    d0 = P(V.data(V.PID_DATA0, D8_GETDESC))
    return [("A", 20000, s0), ("H", 0, d0),                       # 0, 1  SETUP + DATA0: ACK
            ("A", 80000, in0), ("A", 140000, in0),                # 2, 3  IN: NAK (nothing loaded yet)
            ("A", 200000, in0), ("R", 120, ack),                  # 4, 5  IN after pass 1's load: DATA1; ACK
            ("H", 2000, P(T(V.PID_OUT, 0))), ("H", 0, P(V.data(V.PID_DATA1, []))),   # 6, 7 status OUT ZLP
            ("A", 300000, V.se0(3000)),                           # 8     a bus reset (fence up, buffer empty)
            ("A", 320000, s0), ("H", 0, d0),                      # 9, 10 the retried GET_DESCRIPTOR: ACK
            ("A", 340000, in0), ("A", 400000, in0),               # 11 NAK; 12 DATA1 after pass 2 (0x01 + load)
            # 12 gets NO handshake (the host took it as corrupt): READY stays, pass 3's load at 600003 is
            # REFUSED, and the retry gets the same bits; its ACK clears READY; the IN after: NAK
            ("A", 620000, in0), ("R", 120, ack), ("A", 680000, in0)]   # 13, 14, 15


def d8_feed(path):
    """the EXPORTED feed.hex -> (pushes [(off, tag, byte)], period); refused if it has a loop point"""
    with open(path, encoding="ascii") as fh:
        raw = bytes(int(t, 16) for t in fh.read().split())
    ents = [((raw[i] << 16) | (raw[i + 1] << 8) | raw[i + 2], raw[i + 3], raw[i + 4])
            for i in range(0, len(raw), 5)]
    if not ents or not ents[-1][1] & 0x80 or any(f & 0x40 for _o, f, _b in ents):
        raise ValueError("%s: not a mark-ended feed without a loop point" % path)
    return [(o, f & 3, b) for o, f, b in ents[:-1]], ents[-1][0]


def d8_loads(pushes, period, ncyc):
    """the glue's replay as tb_usbdev 'A' pushes: entry i at off_i + n x PERIOD, every pass begun"""
    out, n = [], 0
    while n * period < ncyc:
        out += [("A", o + n * period, b, t) for o, t, b in pushes if o + n * period < ncyc]
        n += 1
    return out


def d8_sim(vvp, img, hf, lf, ncyc):
    import usbdev as V
    r = V.run(sim_run.vvp([vvp, "+IMG=%s" % img, "+HOST=%s" % hf, "+LOAD=%s" % lf, "+NCYC=%d" % ncyc],
                          images=[img]))
    out = r.stdout + r.stderr
    g = lambda pat: re.findall(pat, out, re.M)
    return {"tx": [(int(c), oe, o) for c, oe, o in g(r"^TX (\d+) (\d\d) (\d\d)$")],
            "hp": [(int(c), int(k)) for c, k in g(r"^HP (\d+) (\d+)$")],
            "lp": [(int(c), int(t), int(b)) for c, t, b in g(r"^LP (\d+) (\d+) (\d+)$")],
            "rd": [(int(c), int(v)) for c, v in g(r"^RD (\d+) (\d)$")],
            "tf": [int(c) for c in g(r"^TF (\d+)$")],
            "ad": [int(v) for _c, v in g(r"^AD (\d+) (\d+)$")],
            "fe": [(int(c), int(v)) for c, v in g(r"^FE (\d+) (\d)$")],
            "br": [int(c) for c in g(r"^BR (\d+)$")],
            "asserts": g(r"^\s*\*\*\* (?:ASSERT|FAIL) .*$"),
            "end": "\nEND" in out, "tail": out[-300:]}


def d8_lines(pid=None, crc_xor=0):
    import usbdev as V
    import run_usbbuf as UB
    return {"DESC": UB.line_bits(BP.UsbDesc8.packet(pid, crc_xor)), "ZLP": V.ZLP_LINE,
            "ACK": V.ACK_LINE, "NAK": V.NAK_LINE}


def d8_packets(res, host):
    """the device's packets -> [(kind, host packet answered, SOP after that packet's EOP, bits)]: kind
    by BIT-EXACT match with the golden lines (the descriptor's built from bench_progs.UsbDesc8 + its
    CRC16, the handshakes usbdev's), '?' for anything else"""
    import usbdev as V
    want = {k: [(l, 1 - l) for l in ln] + [(0, 0), (0, 0), (1, 0)] for k, ln in d8_lines().items()}
    out = []
    for t0, bits, _offs in V.device_packets(res["tx"]):
        kind = next((k for k, w in want.items() if bits == w), "?")
        prev = [(c, k) for c, k in res["hp"] if c < t0]
        kk = prev[-1][1] if prev else None
        sop = t0 - (prev[-1][0] + host[kk][2][1]) if prev else None
        out.append((kind, kk, sop, bits))
    return out


def d8_crc16_independent(data):
    """CRC-16/USB from its catalogue form (poly 0x8005 MSB-first on bit-reversed input, init 0xFFFF,
    reflected out, xorout 0xFFFF) -- not run_usbrx.crc16's reflected loop -> [lo, hi]"""
    c = 0xFFFF
    for b in data:
        b = int("{:08b}".format(b)[::-1], 2)
        for i in range(8):
            c = ((c << 1) ^ 0x8005) & 0xFFFF if ((c >> 15) ^ (b >> (7 - i))) & 1 else (c << 1) & 0xFFFF
    c = int("{:016b}".format(c)[::-1], 2) ^ 0xFFFF
    return [c & 0xFF, c >> 8]


def d8_sigrok(tmp, tag, res, ncyc, want):
    """sigrok usb_signalling -> usb_packet on the chip's wire (usbdev.wire_capture: its drive, the idle
    bus J): every reply's PID + bytes == `want` [(PID name, bytes)], no sigrok error (CRC16 / stuffing
    / SYNC / EOP checked by sigrok). -> (problems, decoded [(pid, data, errors)])"""
    import usbdev as V
    path = os.path.join(tmp, "usb_desc8_%s_wire.bin" % tag)
    with open(path, "wb") as fh:
        fh.write(bytes(V.wire_capture(res["tx"], ncyc)))
    rc, ev = V.sigrok_usb(path)
    pk = V.decoded_packets(ev)
    if rc != 0:
        return ["sigrok-cli rc %d: %s" % (rc, [t for _s, _c, t in ev][-3:])], []
    return V.sigrok_judge([(tag, 0, ncyc, want)], pk), [(p["pid"], p["data"], p["errors"]) for p in pk]


def usb_desc8_host(tmp):
    """THE CHIP'S SIDE OF M1 (12-22): test/usbdev.py's device on test/tb_usbdev.v (both unchanged), the
    loads = the EXPORTED progs/usb_desc8/feed.hex replayed as the glue does (every entry, every
    PERIOD), the host d8_host(). Judged: every device packet BIT-EXACT against its golden line and in
    the order D8_EXPECT; every reply 80..260 cycles after the host's EOP (usbdev's turnaround window,
    inside the 7.5-bit-time limit); READY 1 -> 0 -> 1 -> 0 (pass 1's load, the ACK, pass 2's load, the
    retry's ACK) with pass 3's load REFUSED while READY (no READY change, the retry bit-exact); the
    fence up at the reset and down at pass 2's 0x01; no address change; sigrok decodes DATA1 + the 8
    bytes with no CRC16 error; the CRC16 equal to a second, catalogue-form CRC. MUST-FIRES (the same
    judge, each red for ITS reason): the load's CRC16 broken (sigrok's CRC check), the toggle DATA0,
    no load at all (NAK)."""
    import usbdev as V
    print("\n  pass arm: usb_desc8_host -- the IN answered with the descriptor's DATA1 (tb_usbdev)")
    p = []
    prog = os.path.join(BENCH_PROGS, "usb_desc8")
    hexb = lambda f: bytes(int(t, 16) for t in open(f, encoding="ascii").read().split()
                           if not t.startswith("//"))
    img = T.write(BP.UsbDesc8.GEN, tmp, BP.UsbDesc8.NAME, BP.UsbDesc8.image())
    if hexb(os.path.join(prog, "image.hex")) != hexb(img):      # the whole store, as export writes it
        p.append("progs/usb_desc8/image.hex is not bench_progs.UsbDesc8.image()'s store (re-export)")
    pushes, period = d8_feed(os.path.join(prog, "feed.hex"))
    want_push, want_end = BP.UsbDesc8.schedule()
    if pushes != want_push or period != want_end:
        p.append("progs/usb_desc8/feed.hex is not bench_progs.UsbDesc8.schedule() (re-export)")
    pay = BP.UsbDesc8.payload()
    crc_a, crc_b = BP.UsbDesc8.packet()[-2:], d8_crc16_independent(pay)
    print("    descriptor bytes 0-7 %s, CRC16 %s (catalogue form %s), line %d bits, %d pushes a pass, "
          "period %d" % (" ".join("%02X" % b for b in pay), " ".join("%02X" % b for b in crc_a),
                         " ".join("%02X" % b for b in crc_b), len(d8_lines()["DESC"]), len(pushes), period))
    if crc_a != crc_b:
        p.append("CRC16 %s != the catalogue form's %s" % (crc_a, crc_b))
    vvp = os.path.join(tmp, "tb_usbdev.vvp")
    V.build(vvp)
    host = d8_host()

    def one(tag, loads, ncyc, expect):
        hf, lf = V.write_scripts(tmp, "d8_" + tag, host, loads)
        res = d8_sim(vvp, img, hf, lf, ncyc)
        q = [] if res["end"] else ["no END (%s)" % res["tail"]]
        pk = d8_packets(res, host)
        got = [(k, kk) for k, kk, _s, _b in pk]
        sops = [s for _k, _kk, s, _b in pk if s is not None]
        print("    [%s] device packets %s" % (tag, got))
        print("    [%s] SOP after the host's EOP: %s cycles (window %d..%d; %.1f..%.1f bit times)"
              % (tag, sops, V.TURN_LO, V.TURN_HI, min(sops or [0]) / V.D, max(sops or [0]) / V.D))
        if got != expect:
            q.append("device packets %s, golden %s" % (got, expect))
        bad = [s for s in sops if not V.TURN_LO <= s <= V.TURN_HI]
        if bad:
            q.append("SOP %s cycles after the host's EOP, outside %d..%d" % (bad, V.TURN_LO, V.TURN_HI))
        if res["asserts"]:
            q.append(res["asserts"][0].strip())
        carried = {"DESC": ("DATA1", pay), "ACK": ("ACK", []), "NAK": ("NAK", [])}
        sp, dec = d8_sigrok(tmp, tag, res, ncyc, [carried[k] for k, _kk in expect])
        print("    [%s] sigrok: %s" % (tag, [(a, " ".join("%02X" % x for x in b), e) for a, b, e in dec]))
        return res, q + sp, got

    loads = d8_loads(pushes, period, D8_NCYC)
    res, q, _got = one("base", loads, D8_NCYC, D8_EXPECT)
    rd = [v for _c, v in res["rd"]]
    rdc = [c for c, _v in res["rd"]]
    print("    READY %s; TX-full refusal first at %s; fence %s; bus resets %s; address changes %s"
          % (res["rd"], res["tf"][:1], res["fe"], res["br"], res["ad"]))
    if rd != [1, 0, 1, 0]:
        q.append("READY changes %s, golden [1, 0, 1, 0]" % rd)
    p3 = [c for c, t, _b in res["lp"] if 3 * period <= c < 3 * period + 1000 and t == 3]
    held = len(rdc) == 4 and len(p3) == len(pushes) - 1 and rdc[2] < min(p3) and max(p3) < rdc[3]
    if not held:
        q.append("pass 3's buffer load (%d tag-3 pushes at %s..) did not land while READY was held"
                 % (len(p3), p3[:1]))
    if not res["tf"]:
        q.append("no TX-full refusal (pass 0 before the lane is live, pass 3 while READY: both refuse)")
    if [v for _c, v in res["fe"]] != [1, 0] or len(res["br"]) != 1:
        q.append("fence %s / bus resets %s, golden up at the reset, down at pass 2's 0x01; one reset"
                 % (res["fe"], res["br"]))
    elif not (2 * period <= res["fe"][1][0] < 2 * period + 100):
        q.append("the fence fell at %d, not at pass 2's 0x01 (%d)" % (res["fe"][1][0], 2 * period + 3))
    if res["ad"]:
        q.append("address changed %s (no SET_ADDRESS was sent)" % res["ad"])
    p += q
    print("    base: %s" % ("PASS" if not q else "*** " + "; ".join(q)))
    # ---- must-fires: the same judge on a WRONG feed, each red for its own reason ----
    # (its reason: sigrok's CRC16 check / sigrok decodes DATA0 / the IN after the load NAKed)
    exp_mf = [x for x in D8_EXPECT if x[1] <= 7]
    for tag, why, ps, own in (
            ("mf_crc", "CRC16 broken", BP.UsbDesc8.schedule(crc_xor=0x0100)[0],
             lambda got, txt: "sigrok reports" in txt and "CRC" in txt.upper()),
            ("mf_data0", "toggle DATA0", BP.UsbDesc8.schedule(pid=BP.UsbDesc8.PID_DATA0)[0],
             lambda got, txt: "'DATA0'" in txt),
            ("mf_nak", "no load", [], lambda got, txt: ("NAK", 4) in got)):
        _r, mq, got = one(tag, d8_loads(ps, period, D8_NCYC_MF), D8_NCYC_MF, exp_mf)
        txt = " | ".join(mq)
        ok = bool(mq) and own(got, txt)
        print("    must-fire %s (%s): %s" % (tag, why, ("red  ok: " + txt[:160]) if ok
                                             else "*** " + (txt[:160] or "STAYED GREEN")))
        if not ok:
            p.append("must-fire %s not red for its reason (%s): %s" % (tag, why, txt[:200] or "green"))
    return ["usb_desc8_host: " + x for x in p]


def window_judge(res, d, dump, tmp):
    """HW-7: the window's bounds swept 1 cycle apart (PEER 22's offsets, A's fall to B's fall at the
    board pins): every pass's verdict from the pins (MARK = fired: early at B, late at hi; SCK right
    after B with no MARK = a hit), monotone (early < LO <= hit < HI <= late), every pass decided.
    The measured LO / HI (board-pin cycles) are the bench's targets: just inside / just outside."""
    W = BP.WindowPeer
    p, det = W.judge(dump, min_passes=len(W.sweep()) - 2, bounds=(W.SIM_LO, W.SIM_HI), classes=True)
    WIN_BOUNDS.update(lo=det.get("lo"), hi=det.get("hi"))
    st = BP._window_selftest()                 # the judge's own must-fires (synthetic dumps)
    print("    window judge selftest: %s" % (st or "4/4 (clean green, 3 faults red)"))
    p = p + st
    print("    window: %s" % {k: v for k, v in det.items() if k != "just"})
    ps = BP.WindowPeer.passes(dump)
    edges = [(o, v) for o, v, *_ in ps if o is not None and det.get("lo") is not None
             and (abs(o - det["lo"]) <= 1 or abs(o - det["hi"]) <= 1)]
    print("    at the bounds (offset, verdict): %s" % edges)
    if p:
        # the failing passes in full (offset, verdict, B fall, MARK rise, SCK rise), A-relative
        for k, (o, v, bf, mr, sr) in enumerate(ps):
            if o is None or v == "none" or 300 <= o <= 340 or 100 <= o <= 125:
                rel = lambda x: None if x is None else x - (bf - o if bf is not None else 0)
                print("      pass %3d: off %s %-5s B %s MARK %s SCK %s" % (k, o, v, rel(bf), rel(mr), rel(sr)))
    return p


#: the window arm's measured bounds (for the export's config)
WIN_BOUNDS = {}


#: THE PULL-UP RISE (12-13, the EDGE-PACED feed). tb_bench_core's +RISECYC delays a released
#: +PULLUP line's rise (inertial) to the inputs' threshold; the chip parks each clocked I2C shift
#: on the observed SCL rise, so the simulated in-byte SCL bit is 609 + RISECYC cycles (measured on
#: the i2cfram arm's dump, `scl_period`: 609 / 641 / 713 at RISECYC 0 / 32 / 104, and 622 ... 657
#: over 13 ... 48 in the 12-13 scan -- slope 1.00 once the rise is rounded UP to whole ns).
#: THE BENCH (DSLogic, 100 MS/s, 12-13 captures, the same measure): 617 cycles with 10k || 4.7k
#: (captures/i2cfram_4k7), 635 with 10k || 47k (captures/i2cfram_fail3); against tb_t0's own 604
#: that is +13 / +31, the fit +1.3 + 3.6 / kOhm (an RC rise to the threshold: 60 ns / kOhm, C ~ 100
#: pF at a mid-rail threshold). Plain 10k: 604 + 37.3 = 641.3 cycles -> RISECYC = 641.3 - 609 =
#: 32 (the switchboard's registered pad + synchroniser already add 5 at rise 0, so it is NOT 37).
#: 30k (three times the resistor): 604 + 1.3 + 108 - 609 = 104. The fail3 capture itself: 26.
RISE_10K = 32
RISE_30K = 104
RISE_FAIL3 = 635 - 609
#: the EDGE-PACED arms: name -> (program, rise cycles, feed: "edge" | "time" (the OLD time-paced
#: lagged feed and table) | "early" (the edge-paced feed with every push after the prefill
#: PACE_EARLY cycles earlier: before the pop that makes room), must-fire tag (None = a pass arm),
#: the PC bytes the must-fire must reproduce (hex) or None).
#: ⚠ MEASURED 12-13: a push LATE by more than the byte window (+6,000 cycles, arm `i2cfram_late`,
#: since removed) is NOT a fault on an I2C master: the run passed clean (no underrun, the data
#: right) -- the chip's clocked SHIFT waits for its byte (SCL held low) instead of underrunning. So
#: the edge-paced feed's must-fire is the EARLY side, the one the bench hit (TX-full).
PACE_EARLY = 2500
#: records/i2cfram_2026-12-13_capture3.json's pc_bytes: the bench's fail at 10k || 47k (fail3's
#: 635-cycle bit): T2's address-read ACK slot NACK (01), the four reads FF -- what the OLD feed's
#: TX-full produces in simulation around that bit (12-13 scan: push 9 dropped at RISECYC 24 / 26,
#: push 8 at 28 -- both in T2's address phase, the same PC bytes; push 11-13 at 13-20 give
#: D0 D1 D2 FF, the other failed runs' bytes; push 6-7 at 37-48)
PC_FAIL3 = "0000000000000000000001ffffffff"
PACE_ARMS = {
    "i2cfram_r10k": ("i2cfram", RISE_10K, "edge", None, None),
    "i2cfram_r30k": ("i2cfram", RISE_30K, "edge", None, None),
    "i2cfram_time_r10k": ("i2cfram", RISE_10K, "time", "TXFULL", None),
    "i2cfram_time_fail3": ("i2cfram", RISE_FAIL3, "time", "TXFULL", PC_FAIL3),
    "i2cfram_early": ("i2cfram", 0, "early", "TXFULL", None),
    "ina233_r10k": ("ina233", RISE_10K, "edge", None, None),
    "ina233_time_r10k": ("ina233", RISE_10K, "time", "TXFULL", None),
}


def scl_period(dump, pin=0):
    """the median SCL fall-to-fall gap (cycles) on board pin `pin` of the bench's dump, over the
    gaps inside a byte (< 1.5 x the shortest): the bit period the rise stretches"""
    with open(dump, "rb") as fh:
        a = [(x >> pin) & 1 for x in fh.read()]
    falls = [i for i in range(1, len(a)) if a[i - 1] and not a[i]]
    gaps = sorted(y - x for x, y in zip(falls, falls[1:]))
    if not gaps:
        return None
    gaps = [g for g in gaps if g < 1.5 * gaps[0]]
    return gaps[len(gaps) // 2]


#: the rise-0 bit period of each paced program, measured by its rise-0 arm in this run
SCL_BASE = {}


def pace_judge_for(name):
    prog, rise, feed, tag, at = PACE_ARMS[name]
    base = {"i2cfram": i2cfram_judge, "ina233": ina233_judge}[prog]

    def j(res, d, dump, tmp):
        """EDGE-PACED feed under a pull-up RISE (+RISECYC): the program's own judge, unchanged"""
        per = scl_period(dump)
        b = SCL_BASE.get(prog)
        print("    SCL bit %s cycles (rise %d; rise 0: %s -> +%s a bit)"
              % (per, rise, b, None if per is None or b is None else per - b))
        return base(res, d, dump, tmp)
    return j


def pace_mustfire(name, res):
    """a PACE must-fire is red for ITS reason: the bench's tag (TXFULL / UNDERRUN); where the arm
    reproduces a bench failure, the PC's bytes == that run's record, byte for byte"""
    prog, rise, feed, tag, pc_want = PACE_ARMS[name]
    m = re.search(r"^TXFULL-AT push (\d+)", res["out"], re.M)
    u = re.search(r"^UNDERRUN-AT push (\d+)", res["out"], re.M)
    pc = bytes(res["pcrx"]).hex()
    print("    must-fire %s (%s feed, rise %d): tags %s; TX-full at push %s, underrun at push %s; PC %s"
          % (name, feed, rise, sorted(set(res["fails"])), m and m.group(1), u and u.group(1), pc))
    p = []
    if tag not in res["fails"]:
        p.append("must-fire %s survived (tags %s, want %s)" % (name, sorted(set(res["fails"])), tag))
    if pc_want is not None and pc != pc_want:
        p.append("must-fire %s: PC %s, the bench's failed run recorded %s" % (name, pc, pc_want))
    return p


# ---- (12-14) THE v2.1 PIT WIDTH TESTS (fpga/host/pitw.py): a SNIFF run, then 'B' (the store) ----
#: the arm's results, for the must-fire arms that re-judge them (no second simulation)
PITW_RES = {}
#: must-fire arm -> the pass arm whose result it re-judges against a WRONG expected width
PITW_MF = {"pitw_lb_mf": "pitw_lb_bin_s0", "pitw_pico_mf": "pitw_pico_bin_s0",
           # (V21-9) a v2-class result against the width claim tier 1 would make (and another class),
           # and a VAL result against shifted values: both must be red
           "pitw_t1_lb_mf": "pitw_t1_lb_ws2812_s0", "pitw_t1_pico_mf": "pitw_t1_pico_sent_s6"}


def pitw_parse(out):
    """tb_bench_core's RBK / PITL / PITE / PITDONE / PITHELD lines -> dict"""
    mem = {int(a): int(v, 16) for a, v in re.findall(r"^RBK (\d+) ([0-9a-f]{2})$", out, re.M)}
    lv = re.search(r"^PITL ([0-9a-f]{2})$", out, re.M)
    done = re.search(r"^PITDONE (\d+)$", out, re.M)
    held = re.search(r"^PITHELD (\d+)$", out, re.M)
    return dict(store=bytes(mem.get(i, 0) for i in range(PW.STORE_BYTES)) if len(mem) == PW.STORE_BYTES
                else None,
                lv0=int(lv.group(1), 16) if lv else None,
                log=[(int(c), int(m, 16)) for c, m in re.findall(r"^PITE (\d+) ([0-9a-f]{2})$", out, re.M)],
                done=int(done.group(1)) if done else None, held=int(held.group(1)) if held else None)


def pitw_judge_for(name):
    def judge(res, d, dump, tmp):
        t = PW.TESTS[name]
        r = pitw_parse(res["out"])
        p = []
        if r["store"] is None:
            return ["no store readback ('B': an RBK line per store byte)"]
        if r["held"] is not None or r["done"] is None:
            p.append("the glue held the chip at PIT cycle %s before stages 1-3 finished (the mark "
                     "is too early)" % r["held"])
        else:
            ana = r["done"] - PW.budget_cycles(t)
            print("    PIT: start levels %s, first edges %s" % (r["lv0"], r["log"][:3]))
            print("    PIT: %d edges seen while it ran, stages 1-3 done at PIT cycle %d (%d after the budget 2^%d;"
                  " the mark allows %d)" % (len(r["log"]), r["done"], ana, t["b"], PW.analysis_cycles(t)))
        # 1. bit for bit against the golden of the capture the chip SAW
        want, gres = PW.golden_records(r["log"], r["lv0"] or 0, t, PW.budget_cycles(t) + 10)
        got = r["store"][PW.REC_AT:PW.REC_AT + 80]
        if want is None:
            print("    golden: %s" % gres.get("error"))
        elif got != want:
            p.append("records 40..119: chip %s != golden %s" % (got.hex(), want.hex()))
        else:
            print("    golden: records 40..119 bit-exact (wire %d %s)" % (PW.WIRE, got[30:40].hex()))
        # 2. the loopback's export expectation (the desk prediction the bench compares against)
        if t["src"] == "loop":
            pr, _r = PW.predict(t)
            if pr != got:
                p.append("the export's predicted record %s != the chip's %s" % (pr and pr.hex(), got.hex()))
        # 3. (V21-9) INFORMATION ONLY: the golden on the capture as read back by 'B' (partial: stage 3
        # owns store 128..135, pitw.S3_HEAD)
        sp, sd = PW.selfcheck(r["store"])
        print("    self-check (golden on the stored capture): %s" % (sd.get("selfcheck") or sp))
        p += sp
        # 4. the host judge (the bench's: tolerance from s, the clock and, for the Pico, its ppm)
        jp, det = PW.judge(r["store"], t)
        print("    host judge: %s" % ({k: v for k, v in det.items() if k != "record"}))
        p += jp
        PITW_RES[name] = r
        return p
    return judge


def pitw_mf_judge_for(name):
    def judge(res, d, dump, tmp):
        src = PITW_MF[name]
        r = PITW_RES.get(src) or pitw_parse(res["out"])
        if r["store"] is None:
            return ["must-fire %s: no store to re-judge" % name]
        t = PW.TESTS[src]
        good, _d = PW.judge(r["store"], t)
        mf = PW.mustfire(r["store"], t)
        print("    must-fire (%s's result against a wrong expectation: %s): %s"
              % (src, "a width record / another class" if t["expect"]["kind"] == "CLS"
                 else "every expected width + tol + 1 tick", "RED (good)" if not mf else "*** " + mf[0]))
        return (["must-fire %s: its base result is not green: %s" % (name, good)] if good else []) + mf
    return judge


#: the pass arms added 12-10 (the first two, spiflash and 10baset, stay written out in main):
#: name -> the judge (res, derived, dump, tmp) -> [problem], run on the bench's dump
DUMP_ARMS = {"nec": nec_judge, "nec_carrier": nec_carrier_judge, "i2s": i2s_judge,
             "mdio": mdio_judge, "i2cread": i2cread_judge, "onewire": onewire_judge,
             "i2cfram": i2cfram_judge, "ds18b20": ds18b20_judge,
             "ds18b20_nowait": ds18b20_nowait_judge, "lan8720": lan8720_judge,
             "spifram": spifram_judge, "w25q": w25q_judge, "w25q_nowait": w25q_nowait_judge,
             "spiflash_m3": spiflash_m3_judge, "w25q_m3": w25q_m3_judge, "m3_nopark": m3_nopark_judge,
             "10baset_loop": eth_loop_judge, "eth_hello": eth_hello_judge, "uart_hello": uart_hello_judge, "i2s_tone": i2s_tone_judge,
             "nec_carrier_full": nec_full_judge, "nec_rx": nec_rx_judge,
             **{n: uart_judge_for(n) for n in UART_ARMS},
             **{n: can_judge_for(n) for n in CAN_ARMS}, "rs485": rs485_judge,
             **{n: urec_judge_for(n) for n in UREC_ARMS}, "uartrx_p7": uartrx_p7_judge, "window": window_judge,
             **{n: ps2_judge_for(n) for n in PS2_ARMS}, **{n: ps2_mf_for(n) for n in PS2_MF},
             **{n: uart230_judge_for(n) for n in UART230_ARMS}, "uartrx230_p7": uartrx230_p7_judge,
             "ina233": ina233_judge, "dshot600": dshot_judge, "dmx": dmx_judge,
             **{n: manch_judge_for(n) for n in MANCH_ARMS},
             **{n: irig_judge_for(n) for n in IRIG_ARMS},
             **{n: dmx_judge_for(L, n) for n, L in BP.DMX_SET.items()},
             **{n: av_judge_for(L, n) for n, L in BP.AV_SET.items()},
             "av_loose": av_judge_for(BP.AvDemo, "av_loose", must_fire=True), "servo": servo_judge,
             **{n: am_judge_for(L, n) for n, L in BP.AM_SET.items()},
             "am_loose": am_judge_for(BP.AmLoose, "am_loose", must_fire=True),
             "ws2812": ws2812_judge, "ws2812_sk": ws2812_sk_judge, "ws2812_dark": ws2812_dark_judge, "clockout": clockout_judge, "spitgt": spitgt_judge,
             "spitgt_1m": spitgt_judge_for(BP.SpiTarget1M), "spitgt_m1": spitgt_judge_for(BP.SpiTargetM1),
             "spitgt_m1_1m": spitgt_judge_for(BP.SpiTargetM1_1M),
             "spitgt_m2": spitgt_mode_for(BP.SpiTargetM2), "spitgt_m3": spitgt_mode_for(BP.SpiTargetM3),
             "b3b": b3b_judge, **{n: b3b_mf_for(n) for n in B3B_MF},
             "swd": swd_judge, "jtag": jtag_judge, **{n: tap_mf_for(n) for n in TAP_MF},
             **{n: spitgt_mf_for(n) for n in SPITGT_MF},
             "usb": usb_judge, "usb_desc8": usb_desc8_judge, **{n: pace_judge_for(n) for n in PACE_ARMS},
             **{n: pitw_judge_for(n) for n in PW.TESTS if n in PW.SIM_ARMS},
             **{n: pitw_mf_judge_for(n) for n in PITW_MF}}
#: an arm that runs another arm's program (a must-fire on the same recording)
ARM_PROG = {"ds18b20_nowait": "ds18b20", "w25q_nowait": "w25q", "m3_nopark": "spiflash", **{n: v[0] for n, v in SPITGT_MF.items()}, **{n: "b3b" for n in B3B_MF}, "nec_rx": "nec_rx_sim",
            **{n: "uartrx_sim" for n in UART_ARMS}, **{n: "can_ack_sim" for n in CAN_ARMS},
            **{n: "uartrec_sim" for n in UREC_ARMS}, "uartrx_p7": "uartrx_sim", "window": "window_sim", "usb": "usb_sim",
            **{n: v[0] for n, v in PS2_ARMS.items()}, **{n: v[0] for n, v in PS2_MF.items()},
            **{n: "uartrx230_sim" for n in UART230_ARMS}, "uartrx230_p7": "uartrx230_sim",
            **{n: v[0] for n, v in PACE_ARMS.items()}, **PITW_MF,
            **{n: v[0] for n, v in TAP_MF.items() if v[0] != n}}
#: (12-22) arms on another bench (no switchboard): name -> fn(tmp) -> problems
HOST_ARMS = {"usb_desc8_host": usb_desc8_host}
ALL_ARMS = ["spiflash", "10baset"] + list(DUMP_ARMS) + list(HOST_ARMS)
#: THE TWO SETS (12-11, audit #14): FAST = the glue's own proof (spiflash, 10baset, the 5 must-fires)
#: + the arms that run in about a minute or two each; SLOW = the long ones (the NEC frames, 1-Wire,
#: the loops, the phased must-fires). `--set fast` prints `GATE bench-core-fast: PASSED`, `--set
#: slow` `GATE bench-core-slow: PASSED`; no --set and no --arm = every arm + the must-fires:
#: `GATE bench-core: PASSED`. Every arm is in exactly one set (checked at start).
SLOW_ARMS = ["nec", "nec_carrier", "nec_carrier_full", "nec_rx", "onewire", "ds18b20", "ds18b20_nowait",
             "10baset_loop", "eth_hello", "uart_hello", "i2s_tone", "servo", "clockout", "dshot600", "dmx", *BP.DMX_SET, *BP.AV_SET, "av_loose", *BP.AM_SET, "am_loose", "w25q_nowait", "ws2812", "ws2812_sk", "ws2812_dark",
             # (12-14) the PIT width arms, ~2-4 min each: the FAST set keeps the loopback's BIN arm and its
             # must-fire (the glue's GEN + 'B' proof); the rest run here
             *[n for n in PW.SIM_ARMS if n != "pitw_lb_bin_s0"], "pitw_pico_mf",
             "pitw_t1_lb_mf", "pitw_t1_pico_mf",
             # (12-23) B3b on the bench: a recording pass + ~7 ms runs
             "b3b", *B3B_MF,
             # (12-25) PS/2 device -> host: 630,200 cycles each (10 frames at 12.5 kHz)
             *PS2_ARMS, *PS2_MF,
             # (12-22) HW-3 M1: 3 loop passes of 200,000 cycles through the glue; the chip-side proof
             "usb_desc8", "usb_desc8_host",
             # (12-25) Manchester TX (10 / 1 Mb/s) + its two must-fires: short arms, kept out of FAST so
             # the fast gate's set is unchanged
             *MANCH_ARMS,
             # (12-25) IRIG-B: one frame at U = 300 (~0.31 M cycles), the real unit (~0.72 M), 2 must-fires
             *IRIG_ARMS]
FAST_ARMS = [a for a in ALL_ARMS if a not in SLOW_ARMS]


def dump_arm(name, d, vvp0, tmp):
    print("\n  pass arm: %s through the switchboard (table %s%s)"
          % (name, " ".join("%02x" % b for b in d["table"]),
             ", lag %d" % d["lag"] if d.get("lag") else ""))
    dump = os.path.join(tmp, "%s_bench.bin" % name)
    if name in PITW_MF and PITW_MF[name] in PITW_RES:
        # a PIT width must-fire on a result already simulated in this run: re-judged, not re-run
        pr = DUMP_ARMS[name]({"out": ""}, d, dump, tmp)
        for x in pr:
            print("    *** " + x)
        return ["%s: %s" % (name, x) for x in pr]
    runc = d["ncyc"] + sum(ph["ncyc"] + 100000 for ph in d.get("phases", [])[1:]) \
        + sum(PHASE_WAITS.get(name, [0]))
    res = sim(vvp0, d["img"], run_args(d, d["feed"], len(d["entries"]), ["+DUMP=%s" % dump]),
              est_cycles(runc, 1))
    print("    %s" % (res["status"] or "no STATUS line"))
    if res["pcrx"]:
        print("    PC bytes: %s" % " ".join("%02X" % x for x in res["pcrx"][:12]))
    if name in ("i2cfram", "ina233") and os.path.isfile(dump):
        SCL_BASE[name] = scl_period(dump)
    if name in PACE_ARMS and PACE_ARMS[name][3]:
        # a PACE must-fire: red for its own reason is the pass (its judge is not run: the run
        # is red by design)
        pr = pace_mustfire(name, res) if res["end"] else ["the bench did not finish"]
        for x in pr:
            print("    *** " + x)
        return ["%s: %s" % (name, x) for x in pr]
    pr = [] if name in B3B_MF else bench_problems(res, ARM_FAILS_OK.get(name, ()))   # (12-23) a b3b must-fire: its own reason only
    pr += DUMP_ARMS[name](res, d, dump, tmp) if os.path.isfile(dump) else ["no dump written"]
    for x in pr:
        print("    *** " + x)
    return ["%s: %s" % (name, x) for x in pr]


def main():
    import argparse
    ap = argparse.ArgumentParser(description="the bench switchboard's simulation gate")
    ap.add_argument("--arm", action="append", choices=ALL_ARMS,
                    help="run only these pass arms (repeatable); no must-fires, no GATE token")
    ap.add_argument("--set", choices=("fast", "slow"),
                    help="fast: the fast arms + the must-fires; slow: the slow arms")
    a = ap.parse_args()
    if set(SLOW_ARMS) - set(ALL_ARMS) or set(FAST_ARMS) & set(SLOW_ARMS):
        print("*** the arm sets are inconsistent: %s" % sorted(set(SLOW_ARMS) - set(ALL_ARMS)))
        return 1
    only = a.arm
    gate_name = "bench-core"
    if a.set:
        only = FAST_ARMS if a.set == "fast" else SLOW_ARMS
        gate_name = "bench-core-%s" % a.set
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
    derived = {}
    import copy
    for prog in (only or ALL_ARMS):
        if prog in HOST_ARMS:
            continue                                # its own bench (usb_desc8_host: tb_usbdev)
        src = ARM_PROG.get(prog, prog)
        if src in derived and src in ("i2cfram", "ina233", "b3b", "swd", "jtag"):
            d = copy.deepcopy(derived[src])         # the PACE arms share their program's recording
        else:
            d = BF.derive(src, tmp, vlog)
            derived[src] = copy.deepcopy(d)
        vlog = d.get("vvp") or vlog     # the compiled tb_t0 (a dict key, not a run)
        if prog in PACE_ARMS:
            _p, rise, feed, _tag, _at = PACE_ARMS[prog]
            if feed == "time":                      # the OLD time-paced (lagged) feed and table
                d["entries"], d["table"] = d["entries_time"], d["table_time"]
            elif feed == "early":
                d["entries"], lp = BF.edge_paced(d["raw_pushes"], d["pace_falls"], d["lag"], d["ncyc"],
                                                 extra=-PACE_EARLY)
                d["problems"] = BF.problems(d["entries"]) + lp
            d["bench_plus"] = list(d["bench_plus"]) + (["+RISECYC=%d" % rise] if rise else [])
            print("    %-11s %s feed, rise %d cycles" % (prog, feed, rise))
        n = len(d["entries"])
        print("    %-11s %d pushes + mark at %d; first offsets %s; direct lane-0 RX %d bytes"
              % (prog, n - 1, d["entries"][-1][0] if d["entries"] else -1,
                 [e[0] for e in d["entries"][:4]], len(d["direct_rx"])))
        if n < 2 and not d.get("rx_only"):
            d["problems"].append("no push recorded")
        for x in d["problems"]:
            print("    *** %s: %s" % (prog, x))
        probs += ["schedule %s: %s" % (prog, x) for x in d["problems"]]
        if d.get("data_slots"):
            # the switchboard run writes BENCH_DATA, not the recording's bytes (as bench.py run
            # writes fresh ones): the schedule must not depend on them. A program's data_mask
            # (a reserved bit, as bench.py applies) is applied here too
            m = d.get("data_mask") or [0xFF] * len(d["data_slots"])
            rd = tuple(b & m[i % len(m)] for i, b in enumerate(BENCH_DATA[:len(d["data_slots"])]))
            d["entries"] = BF.fill_data(d["entries"], d["data_slots"], rd)
            d["run_data"] = rd
            print("    %-11s data slots %s <- %s" % ("", d["data_slots"],
                                                     " ".join("%02X" % b for b in BENCH_DATA)))
        d["feed"] = BF.write_hex(os.path.join(tmp, "%s_feed.hex" % prog), d["entries"],
                                 d.get("loop_point"))
        if prog == "window":
            wf = os.path.join(tmp, "window_delays.txt")
            with open(wf, "w", encoding="ascii", newline="\n") as fh:
                fh.write("".join("%x\n" % x for x in BP.WindowPeer.sweep()))      # $readmemh: hex
            d["bench_plus"] = list(d["bench_plus"]) + ["+WINDLYS=%s" % wf,
                                                       "+WINDN=%d" % len(BP.WindowPeer.sweep())]
        if prog in CAN_ARMS:
            d["bench_plus"] = list(d["bench_plus"]) + can_files(tmp, prog)
            cp, cd = BP.CanAck.cert_problems()
            print("    %-11s lane_cert CAN ACK (form A, the bench's bus): %s; max bus %s m"
                  % ("", cp or "certified", cd.get("max_len")))
            probs += ["%s: lane_cert: %s" % (prog, x) for x in cp]
        if prog in UART_ARMS:
            d["bench_plus"] = list(d["bench_plus"]) + ["+UARTERR=%d" % UART_ARMS[prog][0]] \
                + UART_ARMS[prog][1]
        if prog in UREC_ARMS:
            d["bench_plus"] = list(d["bench_plus"]) + ["+UARTERR=%d" % UREC_ARMS[prog][0]] \
                + UREC_ARMS[prog][1]
        if prog == "uartrx_p7":
            d["bench_plus"] = list(d["bench_plus"]) + ["+UARTERR=70"]
        if prog in UART230_ARMS:                    # (12-25) 230,400
            d["bench_plus"] = list(d["bench_plus"]) + ["+UARTERR=%d" % UART230_ARMS[prog][0]] \
                + UART230_ARMS[prog][1]
        if prog == "uartrx230_p7":
            d["bench_plus"] = list(d["bench_plus"]) + ["+UARTERR=70"]
        if d.get("loop_point") is not None or d.get("loop_mark_only") or d.get("loop_analytic"):
            # a LOOP arm: the run lasts LOOP_PASSES periods past the first pass, then a BREAK
            d["ncyc"] = d["entries"][-1][0] + LOOP_PASSES * d["loop_period"]
            d["bench_plus"] = list(d["bench_plus"]) + ["+LOOP=1"]
            print("    %-11s LOOP: loop point %s, period %d cycles, run %d cycles"
                  % ("", d.get("loop_point"), d["loop_period"], d["ncyc"]))
        if d.get("phases"):
            waits = PHASE_WAITS[prog]
            for n, phd in enumerate(d["phases"][1:], start=2):
                if phd.get("data_slots"):
                    phd["entries"] = BF.fill_data(phd["entries"], phd["data_slots"], BENCH_DATA)
                    d["run_data"] = BENCH_DATA
                d["feed%d" % n] = BF.write_hex(os.path.join(tmp, "%s_feed%d.hex" % (prog, n)),
                                               phd["entries"])
                print("    %-11s phase %d: %d pushes + mark at %d; host wait before it %d cycles"
                      % ("", n, len(phd["entries"]) - 1, phd["entries"][-1][0], waits[n - 2]))
            d["bench_plus"] = (list(d["bench_plus"]) + ["+PHASEWAIT=%d" % waits[0]]
                               + (["+PHASEWAIT3=%d" % waits[1]] if len(waits) > 1 else [])
                               + ARM_PLUS.get(prog, []))
        if prog == "b3b" or prog in B3B_MF:
            d["bench_plus"] = list(d["bench_plus"]) + ["+POPLOG=1"]
            print("    %-11s b3b recording: %s" % ("", d.get("b3b")))
        if prog == "b3b_early":
            ps, _p, _d = BP.B3bBench.schedule(d["rec_pops"], d["b3b"]["trigger"], early=B3B_EARLY)
            d["entries"] = BF.with_mark(ps, d["ncyc"])
            d["feed"] = BF.write_hex(os.path.join(tmp, "%s_feed.hex" % prog), d["entries"])
            print("    %-11s must-fire: queues 1-3 pushed %d before the room" % ("", B3B_EARLY))
        if prog == "b3b_mode3":
            d["bench_plus"] = list(d["bench_plus"]) + ["+SPIMODE=3"]
        if prog in SPITGT_MF:
            # (12-23) the wrong-CPOL image's own recording, the master in the judged class's mode
            d["bench_plus"] = [x for x in d["bench_plus"] if not x.startswith("+SPIMODE=")] \
                + ["+SPIMODE=%d" % SPITGT_MF[prog][2]]
            print("    %-11s must-fire: %s's image, the master in mode %d" % ("", SPITGT_MF[prog][0], SPITGT_MF[prog][2]))
        if prog in TAP_MF and TAP_MF[prog][1]:
            # (12-25) a SWD / JTAG must-fire on its program's recording: the peer's fault plusarg
            d["bench_plus"] = list(d["bench_plus"]) + TAP_MF[prog][1]
            print("    %-11s must-fire: %s with %s" % ("", TAP_MF[prog][0], " ".join(TAP_MF[prog][1])))
        if prog in DUMP_WHOLE:
            d["ncyc"] = DUMP_WHOLE[prog]
            print("    %-11s the dump spans every phase: RUNCYC %d" % ("", d["ncyc"]))
        feeds[prog] = d
    sf, eth = feeds.get("spiflash"), feeds.get("10baset")

    mfs = range(5) if (not only or a.set == "fast") else [0]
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
    for name, fn in HOST_ARMS.items():
        if name in (only or ALL_ARMS):
            probs += fn(tmp)
    if only and a.set != "fast":
        print()
        for x in probs:
            print("  *** %s" % x)
        print("=" * 78)
        if a.set:
            print("  GATE %s: %s" % (gate_name, "PASSED" if not probs else "FAILED"))
        else:
            print("  ARMS %s (partial run, no must-fires): %s"
                  % (",".join(only), "PASSED" if not probs else "FAILED"))
        return 0 if not probs else 1
    return must_fires(sf, vvp, tmp, probs, gate_name)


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


def must_fires(sf, vvp, tmp, probs, gate_name="bench-core"):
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
    print("  GATE %s: %s" % (gate_name, "PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
