"""bench_feed -- THE PUSH SCHEDULE a program's own simulation fed it, for the bench switchboard's
'F' command (docs/BENCH_SWITCHBOARD.md §2c, Nathan's option 1, 12-09).

HOW THE SCHEDULE IS PRODUCED -- RECORDED, NOT RE-DERIVED. The program runs on its own Track 0
bench, test/tb_t0.v, with test/host_feed.vh's feeder (which tops up a queue only while the chip's
internal `tx_cnt` says it has room -- the view a board glue does not have). A second iverilog root
module, fpga/sim/pushlog_mon.v, watches tb_t0's `ui_in` and prints one `PUSH <k> <tag> <byte>` line
per byte pushed after the load, k = the cycle (after the PROG fall that ends the load) at which the
high nibble was set. Nothing in test/ is edited: `iverilog -s tb_t0 -s pushlog_mon`.
  The other route the brief named -- replaying host_feed.vh's decision offline -- was NOT taken: the
decision reads `tx_cnt`, which changes at the chip's pops, so replaying it needs the pop times,
i.e. the same simulation.

THE ENTRIES (the 'F' wire format, 5 bytes each, fpga/rtl/pe_bench_core.v):
    off[23:16] off[15:8] off[7:0] {mark, 00000, tag[1:0]} byte
plus one MARK entry last: its offset ends a once-run (the glue holds the chip ST_SETTLE cycles
later) or is a loop's period. Here it is max(NCYC, last push + 14): the recording's own length.
EDGE-PACED programs (12-13, a `pace` key: i2cfram, ina233): the offset is {N[23:12], d[11:0]} --
d cycles after the pacing pin's N-th fall -- see `edge_paced` and pe_bench_core.v PACE.

⚠ UNVERIFIED (nothing here has been run; written 12-09):
  * that the chip's pops come at the same cycles after the PROG fall under the switchboard's load
    sequence (pe_fpga_core's: reset 16 cycles, ...) as under tb_t0's (reset 4 cycles, ...). The
    whole replay rests on it; the run's own status (underrun / TX-full, read back by '?') is the
    check, and run_bench_core's pass arms are red if either is set.
  * the 1:1 offset mapping (pushlog_mon.v's header): tb_t0 changes pins on falling edges, the glue
    on rising edges; the argument is that both are first seen by the chip k edges after PROG-low
    is first seen.
  * that the overfill must-fire's four extra pushes all land before the program's first pop
    (`overfill` refuses to build it if the recorded schedule leaves less room than that).

Usage (a helper; run_bench_core.py imports it):
    python fpga/sim/bench_feed.py spiflash|10baset|nec|nec_carrier|i2s|mdio|i2cread|onewire [--out DIR]
"""
from __future__ import annotations

import argparse
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "test"))
import t0_common as T                    # noqa: E402  the Track 0 bench driver (build, run, sim)
import sim_run                           # noqa: E402
from toolchain import tool               # noqa: E402

#: the glue's push and its checks (fpga/rtl/pe_bench_core.v: PUSH_CYC, FIRST_OFF, FEED_N)
PUSH_CYC, FIRST_OFF, FEED_N = 14, 3, 1024
#: (12-14) a LEVEL entry: the tag value that stands for flag bit 5 (`wire` ORs it into the flags
#: byte), and the cycles it occupies in the schedule (pe_bench_core.v LVL_CYC)
LVL, LVL_CYC = 0x20, 4
#: (12-21) a SYN entry's flag (pe_bench_core 'F' bit 3, carried in the entry's tag like LVL): its
#: byte is a SELECTOR, the pushed byte is the glue's content engine's (pe_bench_song). Accepted by
#: the glue only after an 'M' song; the tag's low 2 bits stay the queue.
SYN = 0x08
OFF_MAX = (1 << 24) - 1
ENTRY_BYTES = 5
LOGGER = "fpga/sim/pushlog_mon.v"
#: the board pins' table byte: {2'b00, mode, pin}; modes as the glue
OFF, IN, PP, OD = 0, 1, 2, 3


def tbyte(mode, pin):
    return (mode << 4) | pin


def _programs():
    """name -> how to run it on tb_t0 and how to route it on the switchboard. Imported lazily:
    each runner sets up its own path and stdout on import.

    Keys: gen / name / image (the runner's scratch-generator id, file name, image builder),
    ncyc (the recording's and the bench run's length), t0_plus (tb_t0's plusargs: the runner's
    own), table (8 board-pin bytes), bench_plus (tb_bench_core's plusargs: its peer and pulls),
    and optionally lag (cycles every push after the first two is moved LATER: see `lagged`)."""
    import run_spiflash as SF            # noqa: E402
    import run_10baset as E              # noqa: E402
    import run_nec as NEC                # noqa: E402
    import run_i2s as I2S                # noqa: E402
    import run_mdio as MD                # noqa: E402
    import run_i2cread as IC             # noqa: E402
    import bench_progs as BP             # noqa: E402  (the programs adapted to the real parts)
    nec_base = NEC.baseband_feed()
    nec_car = NEC.carrier_feed()
    return {
        # SCK = uo_out[1] (pin 9) -> J11 B20 (0), MOSI = uo_out[2] (10) -> J11 A20 (1),
        # CS = uo_out[3] (11) -> AA20 (2), MISO = uio[0] <- AB18 (4)
        "spiflash": dict(gen=SF.GEN, name="spiflash_bench.hex", image=SF.image, ncyc=SF.NCYC,
                         t0_plus=lambda tmp: ["+PEER=5", "+SMODE=0"] + T.feed_args((SF.CMD,)),
                         table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0,
                                tbyte(IN, 0), 0, 0, 0],
                         bench_plus=["+PEER=5"]),
        # TD+ = uo_out[1] (9) -> J11 A20 (1), TD- = uo_out[2] (10) -> AA20 (2): the dump's bits
        # 1 and 2, the layout run_10baset's judges read. 12000 cycles = run_10baset's own
        # must-fire window: the first frame and its link pulse.
        # 10BASE-T LOOPED (audit #2): the program's own 16 ms loop (E.PERIOD: one frame + one
        # NLP per pass), replayed by the glue every PERIOD from the loop point (the prefill
        # runs once), so a PC NIC sees link pulses every 16 ms and a frame each. Recorded over
        # two passes and checked periodic.
        "10baset_loop": dict(gen=E.GEN, name="eth_loop_bench.hex", image=E.image, ncyc=2 * E.PERIOD + 2000,
                             t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % len(E.feed()),
                                                  "+FEEDHEX=%s" % _hexfeed(tmp, "eth_feed.hex", E.feed())],
                             table=[0, tbyte(PP, 9), tbyte(PP, 10), 0, 0, 0, 0, 0],
                             bench_plus=[], loop=dict(n=len(E.feed()), period=E.PERIOD)),
        # (12-20, the video) 10BASE-T HELLO LOOPED (bench_progs.EthHello): 10baset_loop's image, pins
        # and loop; the payload a readable message
        "eth_hello": dict(gen=BP.EthHello.GEN, name=BP.EthHello.NAME, image=BP.EthHello.image,
                          ncyc=2 * E.PERIOD + 2000,
                          t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % len(BP.EthHello.feed()),
                                               "+FEEDHEX=%s" % _hexfeed(tmp, "eth_hello_feed.hex", BP.EthHello.feed())],
                          table=[0, tbyte(PP, 9), tbyte(PP, 10), 0, 0, 0, 0, 0],
                          bench_plus=[], loop=dict(n=len(BP.EthHello.feed()), period=E.PERIOD)),
        # (12-20, the video) UART HELLO LOOPED (bench_progs.UartHello): uart_tx's lane at 115200,
        # uo_out[0] (8) -> J11 A20 (1) PP; the message recorded over 3 lines, the loop MEASURED
        "uart_hello": dict(gen=BP.UartHello.GEN, name=BP.UartHello.NAME, image=BP.UartHello.image,
                           ncyc=3 * len(BP.UartHello.MESSAGE) * 10 * 521 + 20000,
                           t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % len(BP.UartHello.MESSAGE),
                                                "+FEEDHEX=%s" % _hexfeed(tmp, "uart_hello_feed.hex",
                                                                         BP.UartHello.MESSAGE)],
                           table=[0, tbyte(PP, 8), 0, 0, 0, 0, 0, 0], bench_plus=[],
                           loop=dict(n=len(BP.UartHello.MESSAGE), period=None, lag=0)),
        # I2S TONE LOOPED for the PCM5102A (bench_progs.I2STone: 48.08 kHz, a 1 kHz square wave):
        # the i2s config's pins; recorded over three tone periods, the period measured and checked
        "i2s_tone": dict(gen=I2S.GEN, name=BP.I2STone.NAME, image=BP.I2STone.image,
                         ncyc=3 * BP.I2STone.TONE_FRAMES * BP.I2STone.FRAME + 5000,
                         t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % len(BP.I2STone.feed()),
                                              "+FEEDHEX=%s" % _hexfeed(tmp, "i2s_tone_feed.hex",
                                                                       BP.I2STone.feed())],
                         table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0, 0, 0, 0, 0],
                         bench_plus=[], loop=dict(n=len(BP.I2STone.feed()),
                                                  period=BP.I2STone.TONE_FRAMES * BP.I2STone.FRAME,
                                                  lag=100)),
        "10baset": dict(gen=E.GEN, name="eth_bench.hex", image=E.image, ncyc=12000,
                        t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % len(E.feed()),
                                             "+FEEDHEX=%s" % _hexfeed(tmp, "eth_feed.hex", E.feed())],
                        table=[0, tbyte(PP, 9), tbyte(PP, 10), 0, 0, 0, 0, 0],
                        bench_plus=[]),
        # NEC IR, baseband (run_nec's first arm, the IR receiver module's output form):
        # OUT = uo_out[1] (9) -> J11 A20 (1), PP. One whole frame: run_nec's own ncyc.
        "nec": dict(gen=NEC.GEN, name="nec_bench.hex", image=lambda: NEC.image(NEC.unit_program(NEC.UNIT)),
                    ncyc=(len(NEC.frame_units()) + 8 + 4) * NEC.UNIT + 3000,
                    t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % len(nec_base),
                                         "+FEEDHEX=%s" % _hexfeed(tmp, "nec_feed.hex", nec_base)],
                    table=[0, tbyte(PP, 9), 0, 0, 0, 0, 0, 0],
                    bench_plus=[]),
        # NEC IR, the 38 kHz carrier (run_nec's second arm: what drives an IR LED): the same pin,
        # the first NCARRIER_UNITS units, run_nec's own length
        "nec_carrier": dict(gen=NEC.GEN, name="nec_carrier_bench.hex",
                            image=lambda: NEC.image(NEC.carrier_program(), d=NEC.HALF),
                            ncyc=NEC.NCARRIER_UNITS * 43 * NEC.HALF + 3000,
                            t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % len(nec_car),
                                                 "+FEEDHEX=%s" % _hexfeed(tmp, "nec_carrier_feed.hex",
                                                                          nec_car)],
                            table=[0, tbyte(PP, 9), 0, 0, 0, 0, 0, 0],
                            bench_plus=[]),
        # I2S to a PCM5102A: BCLK = uo_out[1] (9) -> J11 B20 (0), SD = uo_out[2] (10) -> J11 A20
        # (1), WS = uo_out[3] (11) -> AA20 (2), all PP. run_i2s's own length (4 frames + 3000).
        "i2s": dict(gen=I2S.GEN, name="i2s_bench.hex", image=I2S.image, ncyc=4 * I2S.FRAME + 3000,
                    t0_plus=lambda tmp: ["+PEER=8"] + T.feed_args(I2S.FEED),
                    table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0, 0, 0, 0, 0],
                    bench_plus=[]),
        # MDIO clause 22 (a LAN8720 on the bench): MDC = uo_out[1] (9) -> J11 B20 (0), PP;
        # MDIO = uio[2] <-> AB21 (3), OD -- AB21's own 4.7k pull-up is the bus pull-up (the
        # bench models it: PULL bit 3). The PHY model is tb_t0's PEER 4 on those board pins.
        "mdio": dict(gen=MD.GEN, name="mdio_bench.hex", image=MD.image, ncyc=MD.NCYC,
                     t0_plus=lambda tmp: ["+PEER=4"] + T.feed_args(MD.FEED),
                     table=[tbyte(PP, 9), 0, 0, tbyte(OD, MD.MDIO), 0, 0, 0, 0],
                     bench_plus=["+PEER=4"]),
        # (12-25) B31 SWD DPIDR (bench_progs.SwdDpidr: run_swd's image): SWCLK = uo_out[1] (9) -> AB22 (6),
        # PP; SWDIO = uio[2] <-> AB21 (3), OD (its 4.7k: the turnaround's released 1). Recorded on tb_t0's
        # SW-DP (PEER 1: the host's pops are its own clock's, the peer only answers), cut by `end_rx` right
        # after the 8th read's 5th push; the switchboard arm runs PEER 1 on the board pins. swd_noswitch:
        # the must-fire's image (no E79Eh), its own recording (the feed is A5 alone).
        **{n: dict(gen=BP.SwdDpidr.GEN, name=nm, image=(lambda v=v: BP.SwdDpidr.image(v)),
                   ncyc=BP.SwdDpidr.ncyc(),
                   t0_plus=(lambda tmp, v=v: ["+PEER=1"] + T.feed_args(BP.SwdDpidr.feed(v))),
                   table=BP.SwdDpidr.table(), bench_plus=["+PEER=1"],
                   end_rx=5 * BP.SwdDpidr.NREADS)
           for n, v, nm in (("swd", "ok", BP.SwdDpidr.NAME), ("swd_noswitch", "noswitch", "swd_noswitch_bench.hex"))},
        # (12-25) B32 JTAG IDCODE (bench_progs.JtagIdcode: run_jtag's image): TCK uo_out[1] (9) -> AA20 (2),
        # TMS uo_out[2] (10) -> AB18 (4), TDI uo_out[3] (11) -> AB22 (6), all PP; TDO uio[0] <- AA18 (5), IN.
        # Recorded on tb_t0's TAP (PEER 2: the self-clocked shifts are the chip's own clock), cut after the
        # 8th read's 5th push; the arm runs PEER 2 on the board pins. jtag_short: the must-fire's image (the
        # walk one clock short; feed 5F 01), its own recording.
        **{n: dict(gen=BP.JtagIdcode.GEN, name=nm, image=(lambda v=v: BP.JtagIdcode.image(v)),
                   ncyc=BP.JtagIdcode.ncyc(),
                   t0_plus=(lambda tmp, v=v: ["+PEER=2"] + T.feed_args(BP.JtagIdcode.feed(v))),
                   table=BP.JtagIdcode.table(), bench_plus=["+PEER=2"],
                   end_rx=5 * BP.JtagIdcode.NREADS)
           for n, v, nm in (("jtag", "ok", BP.JtagIdcode.NAME), ("jtag_short", "short", "jtag_short_bench.hex"))},
        # I2C read, 100 kHz: SCL = uio[1] <-> J11 B20 (0), SDA = uio[2] <-> J11 A20 (1), both OD
        # with a modelled pull-up on each (+PULLUP=03: on the bench, the breakout's resistors).
        # The target is tb_t0's PEER 6 on those board pins. LAG: see `lagged` -- the chip's
        # clocked shifts park on the OBSERVED SCL rise, which the board's registered pads (and,
        # on the bench, the bus's RC rise) make later than on tb_t0, so the pops drift late.
        "i2cread": dict(gen=IC.GEN, name="i2cread_bench.hex", image=IC.image, ncyc=IC.NCYC,
                        t0_plus=lambda tmp: ["+PEER=6"] + T.feed_args(IC.FEED),
                        table=[tbyte(OD, IC.SCL), tbyte(OD, IC.SDA), 0, 0, 0, 0, 0, 0],
                        bench_plus=["+PEER=6", "+PULLUP=03"], lag=LAG_I2C),
        # MDIO to a LAN8720A (bench_progs.MdioLAN8720): MDC = uo_out[1] (9) -> J11 B20 (0), PP;
        # MDIO = uio[2] <-> AB21 (3), OD (its 4.7k is the bus pull-up, as "mdio"). Recorded on
        # tb_t0's PHY (PEER 4, address 3: the pops are the chip's MDC, not the PHY's), cut by
        # `end_rx` right after the 8th read; the switchboard arm runs PEER 12 (the LAN8720A).
        "lan8720": dict(gen=BP.MdioLAN8720.GEN, name=BP.MdioLAN8720.NAME, image=BP.MdioLAN8720.image,
                        ncyc=16 * BP.MdioLAN8720.pass_cycles(),
                        t0_plus=lambda tmp: ["+PEER=4", "+FN=%d" % len(BP.MdioLAN8720.feed()),
                                             "+FEEDHEX=%s" % _hexfeed(tmp, "lan8720_feed.hex",
                                                                      BP.MdioLAN8720.feed())],
                        table=[tbyte(PP, 9), 0, 0, tbyte(OD, BP.MdioLAN8720.MDIO), 0, 0, 0, 0],
                        bench_plus=["+PEER=12", "+PHYAD=1"],
                        end_rx=3 * len(BP.MdioLAN8720.passes())),
        # SPI FRAM MB85RS64V (bench_progs.SpiFramRS64V): RDID, WREN, WRITE 4, READ 4; one pass,
        # parked. The SPI flash's pins: SCK = uo_out[1] -> J11 B20 (0), MOSI = uo_out[2] -> J11
        # A20 (1), CS = uo_out[3] -> AA20 (2), MISO = uio[0] <- AB18 (4). Recorded on tb_t0's
        # flash (PEER 5): an SPI master's pops are its own clock's. The switchboard arm runs PEER
        # 13 (the MB85RS64V). No lag: SPI shifts do not park on a peer's edge.
        "spifram": dict(gen=BP.SpiFramRS64V.GEN, name=BP.SpiFramRS64V.NAME, image=BP.SpiFramRS64V.image,
                        ncyc=BP.SpiFramRS64V.NCYC,
                        t0_plus=lambda tmp: ["+PEER=5", "+SMODE=0", "+FN=%d" % len(BP.SpiFramRS64V.feed()),
                                             "+FEEDHEX=%s" % _hexfeed(tmp, "spifram_feed.hex",
                                                                      BP.SpiFramRS64V.feed())],
                        table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0, tbyte(IN, 0), 0, 0, 0],
                        bench_plus=["+PEER=13"],
                        pattern=BP.SpiFramRS64V.feed(), data_pos=BP.SpiFramRS64V.data_positions(),
                        end_rx=4 + BP.SpiFramRS64V.NDATA),
        # W25Q128JV DATA READ (bench_progs.W25QData): three images on the SPI flash's pins, run
        # as the three phases of "w25q" (erase; the host's wait; program fresh data; wait; status
        # + SFDP + read). Each recorded on tb_t0's flash (PEER 5; the pops are the master's clock).
        # The switchboard arm runs PEER 14 (the W25Q128JV) with a 10k pull-up on /CS (+PULLUP=04:
        # the wiring sheet's, so /CS stays high while the chip is held between phases).
        **{name: dict(gen=BP.W25QData.GEN, name="spiflash_%s_bench.hex" % name,
                      image=(lambda nm=name: BP.W25QData.image(nm)), ncyc=BP.W25QData.PHASES[name][3],
                      t0_plus=(lambda tmp, nm=name: ["+PEER=5", "+SMODE=0",
                                                     "+FN=%d" % len(BP.W25QData.PHASES[nm][1]),
                                                     "+FEEDHEX=%s" % _hexfeed(tmp, "%s_feed.hex" % nm,
                                                                              BP.W25QData.PHASES[nm][1])]),
                      table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0, tbyte(IN, 0), 0, 0, 0],
                      bench_plus=["+PEER=14", "+PULLUP=04"],
                      pattern=BP.W25QData.PHASES[name][1] if BP.W25QData.PHASES[name][2] else None,
                      data_pos=BP.W25QData.PHASES[name][2] or None,
                      # no end_rx: each image is ONE pass, then the lane parks (T.image's REARM)
                      )
           for name in BP.W25QData.PHASES},
        "w25q": dict(phases_of=[("w25erase", BP.W25QData.ERASE_WAIT_S),
                                ("w25prog", BP.W25QData.PROG_WAIT_S), ("w25read", 0.0)],
                     table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0, tbyte(IN, 0), 0, 0, 0],
                     bench_plus=["+PEER=14", "+PULLUP=04"]),
        # (12-22) SPI MASTER MODE 3 on the W25Q128JV: the B1 / B1b pins, table and peers, the images
        # parking SCK HIGH before every CS fall. spiflash_m3 = run_spimodes.image(3) (recorded on
        # tb_t0's flash in mode 3, +SMODE=3); w25q_m3 = W25QDataM3's three phases (each recorded on
        # the same peer in mode 3; the switchboard arm runs PEER 14 with the /CS 10k, as "w25q")
        "spiflash_m3": dict(gen=BP.SpiFlashM3.GEN, name=BP.SpiFlashM3.NAME, image=BP.SpiFlashM3.image,
                            ncyc=SF.NCYC,
                            t0_plus=lambda tmp: ["+PEER=5", "+SMODE=3"] + T.feed_args((SF.CMD,)),
                            table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0,
                                   tbyte(IN, 0), 0, 0, 0],
                            bench_plus=["+PEER=5"]),
        **{name: dict(gen=BP.W25QDataM3.GEN, name="spiflash_%s_bench.hex" % name,
                      image=(lambda nm=name: BP.W25QDataM3.image(nm)), ncyc=BP.W25QDataM3.PHASES[name][3],
                      t0_plus=(lambda tmp, nm=name: ["+PEER=5", "+SMODE=3",
                                                     "+FN=%d" % len(BP.W25QDataM3.PHASES[nm][1]),
                                                     "+FEEDHEX=%s" % _hexfeed(tmp, "%s_feed.hex" % nm,
                                                                              BP.W25QDataM3.PHASES[nm][1])]),
                      table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0, tbyte(IN, 0), 0, 0, 0],
                      bench_plus=["+PEER=14", "+PULLUP=04"],
                      pattern=BP.W25QDataM3.PHASES[name][1] if BP.W25QDataM3.PHASES[name][2] else None,
                      data_pos=BP.W25QDataM3.PHASES[name][2] or None)
           for name in BP.W25QDataM3.PHASES},
        "w25q_m3": dict(phases_of=[("w25erase_m3", BP.W25QDataM3.ERASE_WAIT_S),
                                   ("w25prog_m3", BP.W25QDataM3.PROG_WAIT_S), ("w25read_m3", 0.0)],
                        table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0, tbyte(IN, 0), 0, 0, 0],
                        bench_plus=["+PEER=14", "+PULLUP=04"]),
        # NEC, THE WHOLE FRAME ON THE CARRIER (bench_progs.NecCarrierFull): OUT = uo_out[1] (9) ->
        # J11 A20 (1), PP: the nec_carrier config's pin. Recorded for REC_BYTES pushes (tb_t0's
        # pattern holds 256 bytes), then `extend`ed at the program's own pop spacing (6,320).
        "nec_carrier_full": dict(gen=BP.NecCarrierFull.GEN, name="nec_carrier_full_bench.hex",
                                 image=BP.NecCarrierFull.image,
                                 ncyc=(BP.NecCarrierFull.REC_BYTES + 2) * BP.NecCarrierFull.period(),
                                 t0_plus=lambda tmp: ["+PEER=8", "+FN=256",
                                                      "+FEEDHEX=%s" % _hexfeed(tmp, "nec_full_feed.hex",
                                                                               BP.NecCarrierFull.feed()[:256])],
                                 table=[0, tbyte(PP, 9), 0, 0, 0, 0, 0, 0], bench_plus=[],
                                 extend=dict(full=BP.NecCarrierFull.feed(), period=BP.NecCarrierFull.period(),
                                             rec=BP.NecCarrierFull.REC_BYTES)),
        # NEC RECEIVE (bench_progs.NecReceive): a TSOP38238's output -> J11 B20 (0) -> uio[3], IN.
        # No feed: the mark alone (the window). "nec_rx" is the bench's (279 ms: two frames of a
        # remote repeating every 108 ms); "nec_rx_sim" the switchboard arm's (one frame).
        "nec_rx": dict(gen=BP.NecReceive.GEN, name="nec_rx_bench.hex", image=BP.NecReceive.image,
                       rx_only=BP.NecReceive.WINDOW, table=[tbyte(IN, BP.NecReceive.S), 0, 0, 0, 0, 0, 0, 0],
                       bench_plus=["+PEER=15", "+PULLUP=01"]),
        "nec_rx_sim": dict(gen=BP.NecReceive.GEN, name="nec_rx_bench.hex", image=BP.NecReceive.image,
                           rx_only=300000 + 125 * 33750, table=[tbyte(IN, BP.NecReceive.S), 0, 0, 0, 0, 0, 0, 0],
                           bench_plus=["+PEER=15", "+PULLUP=01"]),
        # UART RECEIVE at 115200 (bench_progs.UartRx): RX = uio[3] <- J11 B20 (0), IN. No feed:
        # the window. The bench's "uartrx" (279 ms) and the arms' (24 frames of PEER 16).
        "uartrx": dict(gen=BP.UartRx.GEN, name=BP.UartRx.NAME, image=BP.UartRx.image,
                       rx_only=BP.UartRx.WINDOW, table=[tbyte(IN, 3), 0, 0, 0, 0, 0, 0, 0],
                       bench_plus=["+PEER=16", "+PULLUP=01"]),
        "uartrx_sim": dict(gen=BP.UartRx.GEN, name=BP.UartRx.NAME, image=BP.UartRx.image,
                           rx_only=20000 + 24 * (10 + BP.UartRx.GAP_BITS) * 545,
                           table=[tbyte(IN, 3), 0, 0, 0, 0, 0, 0, 0],
                           bench_plus=["+PEER=16", "+PULLUP=01", "+UARTN=24",
                                       "+UARTGAP=%d" % BP.UartRx.GAP_BITS]),
        # (12-25) UART RECEIVE AT 230,400 (bench_progs.UartRx230): UartRx's pins and window, T = 260; the arms'
        # PEER 16 at +UARTBAUD=230400 with UartRx230's gap (50 bits: the PC link at 115,200 keeps up), 24 frames
        "uartrx230": dict(gen=BP.UartRx230.GEN, name=BP.UartRx230.NAME, image=BP.UartRx230.image,
                          rx_only=BP.UartRx230.WINDOW, table=[tbyte(IN, 3), 0, 0, 0, 0, 0, 0, 0],
                          bench_plus=["+PEER=16", "+PULLUP=01", "+UARTBAUD=%d" % BP.UartRx230.BAUD]),
        "uartrx230_sim": dict(gen=BP.UartRx230.GEN, name=BP.UartRx230.NAME, image=BP.UartRx230.image,
                              rx_only=20000 + 24 * (10 + BP.UartRx230.GAP_BITS) * 273,
                              table=[tbyte(IN, 3), 0, 0, 0, 0, 0, 0, 0],
                              bench_plus=["+PEER=16", "+PULLUP=01", "+UARTN=24", "+UARTBAUD=%d" % BP.UartRx230.BAUD,
                                          "+UARTGAP=%d" % BP.UartRx230.GAP_BITS]),
        # (12-25) PS/2 DEVICE -> HOST (bench_progs.Ps2Host, test/run_ps2.py's image): CLK = uio[4] <- J11
        # B20 (0), DATA = uio[5] <- J11 A20 (1), both IN; open-drain, the 4.7k pull-ups (+PULLUP=03). No
        # feed: the window. The bench's "ps2" (279 ms of the Pico's stream) and the arms' (PEER 30: the
        # sequence twice; ps2_mid's first frame cut 4 bits in; the must-fires' late image / no bad parity)
        "ps2": dict(gen=BP.Ps2Host.GEN, name=BP.Ps2Host.NAME, image=BP.Ps2Host.image,
                    rx_only=BP.Ps2Host.WINDOW, table=BP.Ps2Host.table_bytes(),
                    bench_plus=BP.Ps2Host.sim_plus()),
        "ps2_sim": dict(gen=BP.Ps2Host.GEN, name=BP.Ps2Host.NAME, image=BP.Ps2Host.image,
                        rx_only=BP.Ps2Host.sim_window(), table=BP.Ps2Host.table_bytes(),
                        bench_plus=BP.Ps2Host.sim_plus()),
        "ps2_mid_sim": dict(gen=BP.Ps2Host.GEN, name=BP.Ps2Host.NAME, image=BP.Ps2Host.image,
                            rx_only=BP.Ps2Host.sim_window(), table=BP.Ps2Host.table_bytes(),
                            bench_plus=BP.Ps2Host.sim_plus(skip=BP.Ps2Host.SIM_SKIP)),
        "ps2_late_sim": dict(gen=BP.Ps2Host.GEN, name="ps2_bench_late.hex",
                             image=lambda: BP.Ps2Host.image("late"),
                             rx_only=BP.Ps2Host.sim_window(), table=BP.Ps2Host.table_bytes(),
                             bench_plus=BP.Ps2Host.sim_plus()),
        "ps2_nobad_sim": dict(gen=BP.Ps2Host.GEN, name=BP.Ps2Host.NAME, image=BP.Ps2Host.image,
                              rx_only=BP.Ps2Host.sim_window(), table=BP.Ps2Host.table_bytes(),
                              bench_plus=BP.Ps2Host.sim_plus(bad=-1)),
        # CAN RECEIVE + ACK (bench_progs.CanAck): TX = uio[2] -> J11 B20 (0), PP (+ the TXD
        # pull-up: +PULLUP=01); RX = uio[3] <- J11 A20 (1), IN. No feed: the window; the bench's
        # "can_ack" (279 ms) and the arms' "can_ack_sim" (PEER 17's frames).
        "can_ack": dict(gen=BP.CanAck.GEN, name="can_ack_bench.hex", image=BP.CanAck.image,
                        rx_only=BP.CanAck.WINDOW,
                        table=[tbyte(PP, BP.CanAck.TX), tbyte(IN, BP.CanAck.RX), 0, 0, 0, 0, 0, 0],
                        bench_plus=["+PEER=17", "+PULLUP=01"]),
        # (12-15) THE SAME PROGRAM, PINS AND WINDOW, the second bench SETUP (B10): the Pico's
        # can_frames.py through a second SN65HVD230 sends the frames (good, or its faults: a bad CRC,
        # a stuff error, +-1.5 % bit rate) with the dongle in LISTEN-ONLY; can_ack is the dongle in
        # NORMAL mode. Its own config so the record names the setup and its --fault names
        "can_frames": dict(gen=BP.CanAck.GEN, name="can_ack_bench.hex", image=BP.CanAck.image,
                           rx_only=BP.CanAck.WINDOW,
                           table=[tbyte(PP, BP.CanAck.TX), tbyte(IN, BP.CanAck.RX), 0, 0, 0, 0, 0, 0],
                           bench_plus=["+PEER=17", "+PULLUP=01"]),
        "can_ack_sim": dict(gen=BP.CanAck.GEN, name="can_ack_bench.hex", image=BP.CanAck.image,
                            rx_only=5000 + 4 * 90 * 125,
                            table=[tbyte(PP, BP.CanAck.TX), tbyte(IN, BP.CanAck.RX), 0, 0, 0, 0, 0, 0],
                            bench_plus=["+PEER=17", "+PULLUP=01"]),
        # RS-485 (bench_progs.Rs485): TX uo_out[0] (8) -> J11 B20 (0) PP, RX uio[3] <- J11 A20
        # (1) IN, DE uo_out[1] (9) -> AA20 (2) PP. Recorded on tb_t0 with no peer (the TX lane's pops
        # are its own clock's), three messages; the arm runs PEER 18 (two MAX3485s back to back).
        "rs485": dict(gen=BP.Rs485.GEN, name=BP.Rs485.NAME, image=BP.Rs485.image,
                      # three whole messages; the run ends 20 bits into the third gap (not mid-message)
                      ncyc=(3 * (len(BP.Rs485.MSG) * 10 + 1 + BP.Rs485.GAP_BITS) - 40) * 521,
                      t0_plus=lambda tmp: ["+PEER=8"] + T.feed_args(BP.Rs485.MSG),
                      table=[tbyte(PP, 8), tbyte(IN, 3), tbyte(PP, 9), 0, 0, 0, 0, 0],
                      bench_plus=["+PEER=18", "+PULLUP=02"]),
        # PMBus + PEC on the INA233 (bench_progs.Ina233): run_smbus's image; SCL = uio[1] <-> J11
        # B20 (0), SDA = uio[2] <-> J11 A20 (1), OD, the EVM's pull-ups (+PULLUP=03). Recorded on
        # tb_t0's SMBus device (PEER 9: a clocked I2C master's pops are its own clock's); the arm
        # runs PEER 19 (the INA233 model). Two passes, cut after the second's last receive; the
        # data slots = X's two bytes. Lagged as the other I2C schedules.
        "ina233": dict(gen=BP.Ina233.GEN, name=BP.Ina233.NAME, image=BP.Ina233.image, ncyc=420000,
                       t0_plus=lambda tmp: ["+PEER=9", "+FN=%d" % len(BP.Ina233.feed()),
                                            "+FEEDHEX=%s" % _hexfeed(tmp, "ina233_feed.hex", BP.Ina233.feed())],
                       table=[tbyte(OD, 1), tbyte(OD, 2), 0, 0, 0, 0, 0, 0],
                       bench_plus=["+PEER=19", "+PULLUP=03", "+I2CA=40"], lag=LAG_I2C,
                       pace=dict(board_pin=0, chip_pin=1),     # EDGE-PACED on SCL, as i2cfram
                       data_mask=[0xFF, 0x7F],
                       pattern=BP.Ina233.feed(), data_pos=BP.Ina233.data_positions(), end_rx=22,
                       # the close after the PEC read: NACK clock + STOP = 4 x d (302) + margin (12-17)
                       end_tail=4 * 302 + 2 * END_RX_MARGIN),
        # ESC: DShot600 LOOPED (bench_progs.DShot600): uo_out[1] (9) -> J11 A20 (1), PP; a packet
        # (2 bytes, value 0) every 60,000 cycles; recorded over 5 packets, the loop point found
        "dshot600": dict(gen=BP.DShot600.GEN, name=BP.DShot600.NAME, image=BP.DShot600.image,
                         ncyc=6 * BP.DShot600.PERIOD,
                         t0_plus=lambda tmp: ["+PEER=8"] + T.feed_args(BP.DShot600.feed()),
                         table=[0, tbyte(PP, 9), 0, 0, 0, 0, 0, 0], bench_plus=[],
                         loop=dict(n=2, period=BP.DShot600.PERIOD, lag=0)),
        # (12-25) MANCHESTER TX, IEEE 802.3 (bench_progs.Manch10 / Manch1): run_manch's image unchanged, A =
        # uo_out[1] (9) -> J11 A20 (1), B = uo_out[2] (10) -> AA20 (2), both PP (10BASE-T's pins); LOOPED: 8
        # bytes a frame, recorded over FRAMES_REC frames on tb_t0 (PEER 8: no peer, the pops are the chip's
        # own), the loop point and the period MEASURED. manch_thomas / manch_skew: the must-fires' images
        **{n: manch_entry(M) for n, M in (("manch10", BP.Manch10), ("manch1", BP.Manch1),
                                          ("manch_thomas", BP.ManchThomas), ("manch_skew", BP.ManchSkew))},
        # (12-25) IRIG-B + 1PPS LOCKED TO A REFERENCE PPS (bench_progs.IrigB): an ANALYTIC, EDGE-PACED schedule
        # (`paced`: computed, not recorded -- the lock comes whenever the reference does, so the pushes are
        # keyed to the chip's own unit marker's falls on board pin 4, table bit 7). Ref PPS -> J11 B20 (0) ->
        # uio[3] IN; IRIG uo_out[1] -> J11 A20 (1), 1PPS uo_out[2] -> AA20 (2), marker uo_out[0] -> AB18 (4), PP.
        # "irig" = the bench's (U = 60,000, 3 frames: not simulable, 181 M cycles); the arms run irig_sim
        # (U = 300, one frame), irig_real (U = 60,000, the first 8 units) and the must-fires irig_short /
        # irig_bad, all on PEER 25 (the reference PPS: +XPPS after the release; irig_sim adds a second edge
        # mid-frame that the one-time lock must ignore)
        **{n: irig_entry(C, plus) for n, C, plus in (
            ("irig", BP.IrigB, ["+PEER=25", "+XPPS=%d" % BP.IrigB.XPPS]),
            ("irig_sim", BP.IrigBSim, ["+PEER=25", "+XPPS=%d" % BP.IrigB.XPPS, "+PPSN=2",
                                        "+PPSPER=%d" % (500 * BP.IrigBSim.U)]),
            ("irig_real", BP.IrigBReal, ["+PEER=25", "+XPPS=%d" % BP.IrigB.XPPS]),
            ("irig_short", BP.IrigBShort, ["+PEER=25", "+XPPS=%d" % BP.IrigB.XPPS]),
            ("irig_bad", BP.IrigBBad, ["+PEER=25", "+XPPS=%d" % BP.IrigB.XPPS]))},
        # (12-19) B27 DMX512 to a real PAR light, LOOPED (bench_progs.DmxLight): run_dmx's image,
        # uo_out[1] (9) -> J11 A20 (1) PP into the MAX3485's DI; one 513-slot frame (a 171-byte
        # pattern x 3) recorded over 3 frames, the loop point and the period MEASURED (period None)
        "dmx": dmx_entry(BP.DmxLight, "dmx"),
        # (12-20) the colour set: the same program, other CHANNELS (bench_progs.DMX_SET)
        **{n: dmx_entry(L, n) for n, L in BP.DMX_SET.items()},
        # (12-21, the video) THE TONE AND THE LIGHT AT ONCE (bench_progs.AvDemo): one image, I2S on lane 0 /
        # queue 0 (i2s_tone's pins), DMX on lane 1 / queue 1 (uio[5] -> AB18), one 119,808-cycle loop;
        # the variants differ in the DMX frame's bytes alone. av_loose: the must-fire (DMX at 255 / 255)
        **{n: av_entry(L, n) for n, L in BP.AV_SET.items()},
        "av_loose": av_entry(BP.AvDemo, "av_loose", image=lambda: BP.AvDemo.image(255, 255)),
        # (12-21, the video) THE A-MINOR SEQUENCE (bench_progs.AmStep / AM_SET): AvDemo's image and pins,
        # one note's period a loop = one DMX frame; am_loose: the must-fire (the pitch wrong, DMX 255 / 255)
        **{n: av_entry(L, n) for n, L in BP.AM_SET.items()},
        "am_loose": av_entry(BP.AmLoose, "am_loose", image=lambda: BP.AmLoose.image(255, 255)),
        # (12-21, a2/glue-repeat) THE MELODY: the AV demo's image, table and recorded schedule
        # (av_record), every I2S push and DMX slots 0-7 turned into SYN entries for the glue's
        # content engine; the song ('M') = bench_progs.AvMelody's 30 s piece + its light scenes
        "av_melody": melody_entry(BP.AvMelody, "av_melody"),
        # (12-22) THE MAB MUST-FIRE: the melody with the DMX MAB at 715 cycles (11.92 us < E1.11's 12):
        # run_glue_song's MAB check must turn RED on it (exported to a scratch dir, never to the bench)
        "av_melody_mab715": melody_entry(type("AvMelodyMab715", (BP.AvMelody,), dict(MAB=715)),
                                         "av_melody_mab715"),
        # ESC / servo PWM LOOPED (bench_progs.ServoPwm): no host data; the feed is the mark (20 ms)
        "servo": dict(gen=BP.ServoPwm.GEN, name=BP.ServoPwm.NAME, image=BP.ServoPwm.image,
                      rx_only=BP.ServoPwm.PERIOD, loop_mark_only=True,
                      table=[0, tbyte(PP, 9), 0, 0, 0, 0, 0, 0], bench_plus=[]),
        # HW-5 CLOCK OUT (bench_progs.ClockOut): 1 kHz from the board clock, uo_out[1] -> J11 A20
        "clockout": dict(gen=BP.ClockOut.GEN, name=BP.ClockOut.NAME, image=BP.ClockOut.image,
                         rx_only=BP.ClockOut.PERIOD, loop_mark_only=True,
                         table=[0, tbyte(PP, 9), 0, 0, 0, 0, 0, 0], bench_plus=[]),
        # WS2812B NeoPixel Stick 8 (bench_progs.Ws2812: the T1L fix): uo_out[1] (9) -> J11 A20 (1)
        # PP, through the level shifter to the stick's DIN. One frame + the latch low, once.
        "ws2812": ws2812_entry(BP.Ws2812),
        # (B14, 12-16) the same frame timed for the SK6812 stick on the bench (bench_progs.Ws2812Sk6812)
        "ws2812_sk": ws2812_entry(BP.Ws2812Sk6812),
        # (12-16) GO DARK: the same, every pixel 000000 (bench_progs.Ws2812Dark)
        "ws2812_dark": ws2812_entry(BP.Ws2812Dark),
        # (B26) a program generated at run time (fpga/host/loop_ws2812.py `register`)
        **EXTRA,
        # HW-6 SPI TARGET (bench_progs.SpiTarget): an ANALYTIC schedule (the master paces the pops;
        # the master runs on READY's clock): SCK uio[4] <- AA20 (2), MOSI uio[5] <- AB21 (3), CS
        # uio[6] <- AB18 (4), all IN; MISO uio[7] -> AA18 (5), READY uo_out[1] -> AB22 (6), PP.
        "spitgt": dict(gen=BP.SpiTarget.GEN, name=BP.SpiTarget.NAME, image=BP.SpiTarget.image,
                       analytic=BP.SpiTarget.schedule,
                       table=[0, 0, tbyte(IN, 4), tbyte(IN, 5), tbyte(IN, 6), tbyte(PP, 7), tbyte(PP, 9), 0],
                       bench_plus=["+PEER=20"]),
        # (12-20) the PICO_SPI_SCK / _TCSS witnesses (bench_progs.SpiTarget1M / SpiTargetM1): spitgt's
        # pins, table and schedule; PEER 20 at 1 MHz (+SPIHALF=30) / in mode 1 (+SPIMODE=1)
        "spitgt_1m": dict(gen=BP.SpiTarget1M.GEN, name=BP.SpiTarget1M.NAME, image=BP.SpiTarget1M.image,
                          analytic=BP.SpiTarget1M.schedule,
                          table=[0, 0, tbyte(IN, 4), tbyte(IN, 5), tbyte(IN, 6), tbyte(PP, 7), tbyte(PP, 9), 0],
                          bench_plus=["+PEER=20", "+SPIHALF=30"]),
        "spitgt_m1": dict(gen=BP.SpiTargetM1.GEN, name=BP.SpiTargetM1.NAME, image=BP.SpiTargetM1.image,
                          analytic=BP.SpiTargetM1.schedule,
                          table=[0, 0, tbyte(IN, 4), tbyte(IN, 5), tbyte(IN, 6), tbyte(PP, 7), tbyte(PP, 9), 0],
                          bench_plus=["+PEER=20", "+SPIMODE=1"]),
        # (12-24) the mode-1 witness at 1 MHz, MISO only (bench_progs.SpiTargetM1_1M): spitgt's pins, table and
        # schedule; PEER 20 at 1 MHz in mode 1 (tb_bench_core's spim_step takes SPIHALF and SPIMODE independently)
        "spitgt_m1_1m": dict(gen=BP.SpiTargetM1_1M.GEN, name=BP.SpiTargetM1_1M.NAME, image=BP.SpiTargetM1_1M.image,
                             analytic=BP.SpiTargetM1_1M.schedule,
                             table=[0, 0, tbyte(IN, 4), tbyte(IN, 5), tbyte(IN, 6), tbyte(PP, 7), tbyte(PP, 9), 0],
                             bench_plus=["+PEER=20", "+SPIHALF=30", "+SPIMODE=1"]),
        # (12-23) modes 2 / 3 (bench_progs.SpiTargetM2 / M3): spitgt's pins, table and schedule; PEER 20 in
        # that mode (+SPIMODE=2 / 3: SCK idles HIGH)
        **{"spitgt_m%d" % m: dict(gen=S.GEN, name=S.NAME, image=S.image, analytic=S.schedule,
                                  table=[0, 0, tbyte(IN, 4), tbyte(IN, 5), tbyte(IN, 6), tbyte(PP, 7), tbyte(PP, 9), 0],
                                  bench_plus=["+PEER=20", "+SPIMODE=%d" % m])
           for m, S in ((2, BP.SpiTargetM2), (3, BP.SpiTargetM3))},
        # (12-23) B3b ON THE BENCH (bench_progs.B3bBench): the five-lane contention image, 7 lines routed;
        # the schedule from one switchboard-sim recording pass (b3b_record) + the Pico's queue 0
        "b3b": dict(record=b3b_record, table=BP.B3bBench.table_bytes(), bench_plus=BP.B3bBench.bench_plus()),
        # HW-3 USB device pins (bench_progs.UsbPins): D+ uio[3] PP <-> J11 B20 (0), D- uio[2] PP <->
        # J11 A20 (1), the attach pull-up HI (chip pin 12) PP -> AB18 (4). No feed: a window.
        # (12-15) the BENCH's "usb" is LOOPED (the mark alone, as clockout / servo): HI is up only
        # while the run is live, and a host's attach debounce alone is >= 100 ms -- the once-run's
        # 200,000 cycles (3.3 ms) could never be seen. `bench.py run` loops it for --seconds. The
        # switchboard arm's once-run window is "usb_sim" (run_bench_core ARM_PROG "usb": "usb_sim").
        "usb": dict(gen=BP.UsbPins.GEN, name=BP.UsbPins.NAME, image=BP.UsbPins.image, rx_only=200000,
                    loop_mark_only=True,
                    table=[tbyte(PP, 3), tbyte(PP, 2), 0, 0, tbyte(PP, 12), 0, 0, 0],
                    bench_plus=["+PEER=21"]),
        "usb_sim": dict(gen=BP.UsbPins.GEN, name=BP.UsbPins.NAME, image=BP.UsbPins.image, rx_only=200000,
                        table=[tbyte(PP, 3), tbyte(PP, 2), 0, 0, tbyte(PP, 12), 0, 0, 0],
                        bench_plus=["+PEER=21"]),
        # (12-22) HW-3 M1, THE FIRST DATA PACKET (bench_progs.UsbDesc8): "usb"'s image, pins and table;
        # an ANALYTIC LOOPED feed (computed, not recorded: the device program pops nothing from a
        # queue, the buffer is the host's), the glue replaying every entry each PERIOD (no loop
        # point: entry 0 at off_0 + n x PERIOD): tag 2 0x01 + the descriptor's DATA1 load.
        "usb_desc8": dict(gen=BP.UsbDesc8.GEN, name=BP.UsbDesc8.NAME, image=BP.UsbDesc8.image,
                          analytic=BP.UsbDesc8.schedule, loop_analytic=True,
                          table=[tbyte(PP, 3), tbyte(PP, 2), 0, 0, tbyte(PP, 12), 0, 0, 0],
                          bench_plus=["+PEER=21", "+PUSHLOG=1"]),     # PUSHLOG: the arm times every push
        # UART RECEIVE, RECOVERED (bench_progs.UartRec): RX = uio[3] <- J11 B20 (0), IN; lane 1.
        # The bench's "uartrec" (279 ms) and the arms' "uartrec_sim" (24 frames of PEER 16, gap 30)
        "uartrec": dict(gen=BP.UartRec.GEN, name=BP.UartRec.NAME, image=BP.UartRec.image,
                        rx_only=BP.UartRec.WINDOW, table=[tbyte(IN, 3), 0, 0, 0, 0, 0, 0, 0],
                        bench_plus=["+PEER=16", "+PULLUP=01"]),
        "uartrec_sim": dict(gen=BP.UartRec.GEN, name=BP.UartRec.NAME, image=BP.UartRec.image,
                            rx_only=20000 + 24 * (10 + BP.UartRec.GAP_BITS) * 550,
                            table=[tbyte(IN, 3), 0, 0, 0, 0, 0, 0, 0],
                            bench_plus=["+PEER=16", "+PULLUP=01", "+UARTN=24",
                                        "+UARTGAP=%d" % BP.UartRec.GAP_BITS]),
        # HW-7 WINDOW PEER (bench_progs.WindowPeer): A uo_out[0] -> J11 B20 (0), SCK uo_out[1] ->
        # J11 A20 (1), MARK uo_out[2] -> AA20 (2), all PP; B uio[3] <- AB18 (4), IN. No feed: the
        # program loops itself; the bench's window 279 ms, the arm's long enough for the sweep.
        "window": dict(gen=BP.WindowPeer.GEN, name=BP.WindowPeer.NAME, image=BP.WindowPeer.image,
                       rx_only=(1 << 24) - 4096,
                       table=[tbyte(PP, 8), tbyte(PP, 9), tbyte(PP, 10), 0, tbyte(IN, 3), 0, 0, 0],
                       bench_plus=["+PEER=22"]),
        "window_sim": dict(gen=BP.WindowPeer.GEN, name=BP.WindowPeer.NAME, image=BP.WindowPeer.image,
                           rx_only=(len(BP.WindowPeer.sweep()) + 2) * 1300,
                           table=[tbyte(PP, 8), tbyte(PP, 9), tbyte(PP, 10), 0, tbyte(IN, 3), 0, 0, 0],
                           bench_plus=["+PEER=22", "+PULLUP=10"]),
        # I2C FRAM MB85RC256V (fpga/sim/bench_progs.I2CFram: a 2-byte-address write of 4 bytes,
        # then a random read of them; one pass, parked). SCL = uio[1] <-> J11 B20 (0), SDA =
        # uio[2] <-> J11 A20 (1), both OD, the breakout's pull-ups (+PULLUP=03). Recorded on tb_t0
        # with PEER 6 (the 24C02-style target): a master's pops are its own clock's and the ACK
        # slots are all ACKs there too, so the schedule is the MB85RC256V's. The switchboard arm
        # runs PEER 11 (the MB85RC256V model). data: the pattern positions of D0..D3, which
        # bench.py fills with fresh random bytes per run. Lagged as i2cread (same d, same pads).
        # EDGE-PACED (12-13, `pace`): the bench's plain-10k bus stretched every SCL bit ~37 cycles
        # past the recording and the time-paced feed went TX-full at its 7th push; the feed is
        # now keyed to SCL's falls (board pin 0 = the chip's uio[1]), see `edge_paced`.
        "i2cfram": dict(gen=BP.I2CFram.GEN, name="i2cread_fram_bench.hex", image=BP.I2CFram.image,
                        ncyc=BP.I2CFram.NCYC,
                        t0_plus=lambda tmp: ["+PEER=6", "+FN=%d" % len(BP.I2CFram.feed()),
                                             "+FEEDHEX=%s" % _hexfeed(tmp, "i2cfram_feed.hex",
                                                                      BP.I2CFram.feed())],
                        table=[tbyte(OD, BP.I2CFram.SCL), tbyte(OD, BP.I2CFram.SDA), 0, 0, 0, 0, 0, 0],
                        bench_plus=["+PEER=11", "+PULLUP=03"], lag=LAG_I2C,
                        pace=dict(board_pin=0, chip_pin=BP.I2CFram.SCL),
                        pattern=BP.I2CFram.feed(), data_pos=BP.I2CFram.data_positions()),
        # 1-Wire DS18B20, READ ROM (run_onewire's `fpga` arm: the PA100T image, 2 us init, 13 us
        # sample, ROM_TXN): DQ = uio[2] (Q) <-> AB21 (3), OD -- AB21's 4.7k is the DS18B20's
        # pull-up; the sense pin uio[3] (S) <- AB18 (4), IN, which the BENCH JUMPERS TO AB21 (the
        # program samples on S: tb_onewire wires one DQ net to both). Recorded on tb_onewire
        # (not tb_t0): see `_ow_record`. No lag: the slots are self-timed, the pops are the chip's.
        # 1-Wire DS18B20, THE WHOLE TRANSACTION in two phases (bench_progs.OneWireDS18B20): READ
        # ROM + CONVERT T, the host's fixed wait (chip held, DQ idles high), READ SCRATCHPAD. The
        # same pins and jumper as "onewire". Each phase recorded on tb_onewire like "onewire".
        "ds18b20": dict(gen="run_onewire", name=BP.OneWireDS18B20.NAME,
                        phases=[(BP.OneWireDS18B20.PHASE1, 0.0), (BP.OneWireDS18B20.PHASE2, 0.0)],
                        wait_s=BP.OneWireDS18B20.WAIT_S,
                        table=[0, 0, 0, tbyte(OD, 2), tbyte(IN, 3), 0, 0, 0],
                        bench_plus=["+PEER=10"]),
        "onewire": dict(gen="run_onewire", name="ow_bench.hex", record=_ow_record,
                        table=[0, 0, 0, tbyte(OD, 2), tbyte(IN, 3), 0, 0, 0],
                        bench_plus=["+PEER=10"]),
        # THE v2.1 PIT WIDTH TESTS (12-14, fpga/host/pitw.py): a SNIFF image (wire uio[3], budget
        # 2^b, prescale s) and a schedule computed, not recorded: the loopback's LEVEL entries (the
        # glue's GEN pin, board pin 0 -> uio[3], nothing wired) or the Pico's mark alone (its pulses
        # on board pin 0 -> uio[3]; PEER 23 in the simulation). After the run, 'B' reads the store.
        **{n: dict(pitw=n) for n in _pitw().TESTS},
    }


def ws2812_entry(W):
    """a WS2812 program's entry (bench_progs.Ws2812 or a variant of it): one frame + the latch low,
    once; recorded on tb_t0 with its GRB feed (PEER 8: no peer, the pops are its own clock's).
    uo_out[1] (9) -> J11 A20 (board pin 1), PP."""
    return dict(gen=W.GEN, name=W.NAME, image=W.image,
                ncyc=W.ncyc(),                                   # pre-low + frame + latch
                t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % len(W.feed()),
                                     "+FEEDHEX=%s" % _hexfeed(tmp, "ws_%s_feed.hex" % W.NAME.split(".")[0],
                                                              W.feed())],
                table=[0, tbyte(PP, 9), 0, 0, 0, 0, 0, 0], bench_plus=[])


def manch_entry(M):
    """(12-25) a Manchester program's entry (bench_progs.Manch10 or a subclass): run_manch.image(H, VARIANT),
    the 8-byte frame (run_manch.FEED) cycled by tb_t0's host_feed.vh, LOOPED with the body lagged M.LAG"""
    return dict(gen=M.GEN, name=M.NAME, image=M.image, ncyc=M.FRAMES_REC * M.frame_cycles(),
                t0_plus=lambda tmp: ["+PEER=8"] + T.feed_args(M.feed()),
                table=[0, tbyte(PP, 9), tbyte(PP, 10), 0, 0, 0, 0, 0], bench_plus=[],
                loop=dict(n=len(M.feed()), period=None, lag=M.LAG))


def irig_entry(C, plus):
    """(12-25) an IRIG-B program's entry (bench_progs.IrigB or a subclass): its image, its analytic edge-paced
    schedule (C.schedule: offsets {N, d} on the marker's falls), the table (C.table) + the pacing bit on board
    pin 4 (derive's `paced` branch), the dump's length C.ncyc(), the bench once-run's wall-time bound"""
    return dict(gen=C.GEN, name=C.NAME, image=C.image, paced=C.schedule, ncyc=C.ncyc(), table=C.table(),
                pace=dict(board_pin=C.BOARD_MARK, chip_pin=C.MARK), bench_plus=list(plus),
                run_s_max=C.run_s_max())


def dmx_entry(L, name):
    """(B27) DMX512 LOOPED (bench_progs.DmxLight or a DMX_SET colour): run_dmx's image, uo_out[1] (9) ->
    J11 A20 (1) PP into the MAX3485's DI; one 513-slot frame (a 171-byte pattern x 3) recorded over 3
    frames, the loop point and the period MEASURED (period None)"""
    return dict(gen=L.GEN, name=L.NAME, image=L.image,
                ncyc=3 * (6000 + 720 + 513 * 2664) + 60000,
                t0_plus=lambda tmp: ["+PEER=8", "+FN=%d" % L.NPAT,
                                     "+FEEDHEX=%s" % _hexfeed(tmp, "%s_feed.hex" % name, L.pattern())],
                table=[0, tbyte(PP, 9), 0, 0, 0, 0, 0, 0], bench_plus=[],
                loop=dict(n=513, period=None, lag=0))


#: (12-21) AV demo: where a DMX push sits after the I2S push before it (I2S pushes are 312 cycles
#: apart, a push takes PUSH_CYC = 14: mid-way leaves ~140 cycles either side), and how much later
#: than the twin's own top-up it is first placed (the slot is 2,664 cycles; the queue is 2 deep)
AV_DMX_SNAP, AV_DMX_LAG = 156, 600
#: the I2S pushes' lag (i2s_tone's 100: host_feed.vh's top-up follows each pop by a cycle or two of
#: synchroniser jitter; the glue's replay is exact, so it lands after the pop)
AV_I2S_LAG = 100


def av_record(L, tmp, image=None, name=None):
    """(12-21) THE AV DEMO'S TWO-QUEUE SCHEDULE (bench_progs.AvDemo). tb_t0 feeds queue 0 only, so
    each lane is recorded ALONE on tb_t0 + pushlog_mon, the same words as in the combined image:
      I2S  AvTone's image (I2STone's, lanes 1-4 parked). tb_t0's pattern holds 256 bytes and the
           500 Hz tone is 384, so it is recorded with the 192-byte half-size pattern (48 frames at
           the same level: SER's pops do not depend on the bytes) and the bytes are then RELABELLED
           with the 384-byte feed, push i <- feed[i % 384] -- checked: the recorded bytes are the
           192-byte pattern cyclically, in order.
      DMX  AvDemo.twin (the same DMX words on lane 0 / queue 0 / uo_out[1]), the 41-byte frame;
           checked cyclic; RETAGGED to queue 1, moved AV_DMX_LAG later, then SNAPPED to
           AV_DMX_SNAP cycles after the I2S push before it (so no two pushes collide, the same way
           every period).
    -> derive's record tuple: (combined image path, merged pushes, output, [], ncyc, extra)"""
    import bench_progs as BP
    A = L
    vvp = os.path.join(tmp, "t0_pushlog_av.vvp")
    if not os.path.isfile(vvp):
        build_logger(vvp)
    ncyc = 3 * A.PERIOD + 6000
    # --- I2S alone
    half = []
    for f in range(BP.I2STone.TONE_FRAMES):
        v = A.TONE.TONE_A if f < BP.I2STone.TONE_FRAMES // 2 else (-A.TONE.TONE_A) & 0xFFFF
        half += [v >> 8, v & 0xFF, v >> 8, v & 0xFF]
    full = A.TONE.feed()
    ti = T.write(A.GEN, tmp, "bench_avtone_rec.hex", A.TONE.image())
    tp, tout, _rx = record(vvp, ti, ncyc, ["+PEER=8", "+FN=%d" % len(half),
                                           "+FEEDHEX=%s" % _hexfeed(tmp, "avtone_half.hex", half)])
    p = []
    if [b for _k, _t, b in tp] != [half[i % len(half)] for i in range(len(tp))] or any(t for _k, t, _b in tp):
        p.append("the I2S recording's bytes are not the 192-byte pattern cyclically on queue 0")
    # relabelled, and LAGGED here (pushes 2.. moved AV_I2S_LAG later, `lagged`'s rule) rather than by
    # loop_schedule's body-only lag, so the DMX pushes are placed among the I2S pushes' FINAL offsets
    tp = [(k + (AV_I2S_LAG if i >= 2 else 0), 0, full[i % len(full)]) for i, (k, _t, _b) in enumerate(tp)]
    # --- DMX alone (the twin)
    fr = A.frame()
    di = T.write(A.GEN, tmp, "bench_avdmx_rec.hex", A.twin())
    dp, dout, _rx = record(vvp, di, ncyc, ["+PEER=8", "+FN=%d" % len(fr),
                                           "+FEEDHEX=%s" % _hexfeed(tmp, "avdmx_frame.hex", fr)])
    if [b for _k, _t, b in dp] != [fr[i % len(fr)] for i in range(len(dp))] or any(t for _k, t, _b in dp):
        p.append("the DMX recording's bytes are not the frame cyclically on queue 0")
    tk = [k for k, _t, _b in tp]
    moved = []
    for k, _t, b in dp:
        t = k + AV_DMX_LAG
        prev = [x for x in tk if x <= t]
        t = (prev[-1] if prev else tk[0]) + AV_DMX_SNAP
        # (the prologue's pushes are not 312 apart) clear of every push already placed, both sides
        while any(abs(t - x) < PUSH_CYC + 2 for x in tk + [m for m, _q, _b in moved]):
            t += PUSH_CYC
        moved.append((t, A.Q, b))
    if p:
        raise RuntimeError("av_record: " + "; ".join(p))
    pushes = sorted(tp + moved)
    img = T.write(A.GEN, tmp, name or A.NAME, (image or A.image)())
    extra = dict(av_i2s_pushes=len(tp), av_dmx_pushes=len(moved))
    return img, pushes, tout + dout, [], ncyc, extra


def av_entry(L, name, image=None):
    """(12-21) the AV demo's entry: I2S BCLK uo_out[1] (9) -> J11 B20 (0), SD uo_out[2] (10) -> J11
    A20 (1), WS uo_out[3] (11) -> AA20 (2) (the i2s_tone config's pins), DMX TX uio[5] -> AB18 (4),
    all PP. LOOPED: one tone period = one DMX frame = 119,808 cycles; per loop 384 I2S + 41 DMX
    pushes (the lags are av_record's: loop_schedule's lag 0)"""
    return dict(gen=L.GEN, name=L.NAME,
                record=lambda tmp: av_record(L, tmp, image, None if image is None else "bench_%s.hex" % name),
                table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0, tbyte(PP, L.TX), 0, 0, 0],
                bench_plus=[], loop=dict(n=len(L.TONE.feed()) + L.NSLOT, period=L.PERIOD, lag=0))


#: (12-21) the content engine's selectors (pe_bench_song): an I2S frame's four pushes (L_hi, L_lo,
#: R_hi, R_lo; bit 1 = the frame ends after it), the DMX start code (+ the scene latch), a channel
MEL_I2S_SEL = (0x00, 0x01, 0x00, 0x03)
MEL_DMX_START, MEL_DMX_CH = 0xC0, 0x80


def melody_syn(L, entries, loop_point):
    """(12-21) THE MELODY'S FEED: the AV schedule's entries with the SAME offsets, tags' queues and
    loop point; every I2S push (queue 0) and DMX slots 0..len(CHANNELS) (queue 1) become SYN
    entries whose byte is the content engine's selector, by the push's index in its queue (I2S
    i % 4 -> MEL_I2S_SEL, DMX j % NSLOT: 0 -> start + latch, 1..7 -> channel 0..6); the other DMX
    slots stay literal (00). CHECKED: the loop body holds whole I2S frames and whole DMX frames, so
    pass n's entry has the same selector as pass 0's (the glue replays the body unchanged)."""
    p = []
    body = entries[loop_point:-1]
    ni = sum(1 for _o, t, _b, _m in body if t == 0)
    nd = sum(1 for _o, t, _b, _m in body if t == L.Q)
    if ni % 4 or nd % L.NSLOT:
        p.append("melody: the loop body holds %d I2S pushes / %d DMX pushes, not whole frames" % (ni, nd))
    out, i, j = [], 0, 0
    for off, tag, byte, mark in entries:
        if mark:
            out.append((off, tag, byte, mark))
        elif tag == 0:
            out.append((off, SYN | 0, MEL_I2S_SEL[i % 4], 0))
            i += 1
        elif tag == L.Q:
            s = j % L.NSLOT
            if s == 0:
                out.append((off, SYN | L.Q, MEL_DMX_START, 0))
            elif s <= len(L.CHANNELS):
                out.append((off, SYN | L.Q, MEL_DMX_CH | (s - 1), 0))
            else:
                out.append((off, tag, 0x00, 0))
            j += 1
        else:
            p.append("melody: entry at %d on queue %d" % (off, tag))
            out.append((off, tag, byte, mark))
    return out, p


def melody_entry(L, name):
    """(12-21) the melody's entry: AvDemo's table (I2S BCLK / SD / WS -> board 0 / 1 / 2, DMX TX
    uio[5] -> AB18 (4), all PP), its recorded loop schedule, the bytes made SYN (melody_syn), and
    the song: the 'M' payload of L.song() (exported as song.hex; 'G' bit 2)"""
    return dict(gen=L.GEN, name=L.NAME, record=lambda tmp: av_record(L, tmp),
                table=[tbyte(PP, 9), tbyte(PP, 10), tbyte(PP, 11), 0, tbyte(PP, L.TX), 0, 0, 0],
                bench_plus=[], loop=dict(n=len(L.TONE.feed()) + L.NSLOT, period=L.PERIOD, lag=0),
                syn=lambda entries, lp: melody_syn(L, entries, lp),
                song=lambda: L.payload(L.song()))


#: (B26, 12-15) programs REGISTERED AT RUN TIME: name -> entry. fpga/host/loop_ws2812.py registers the
#: WS2812 program it builds from a sniff, then exports it through `fpga/host/bench.py export`'s own
#: code (derive -> record on tb_t0), the path every bench program takes.
EXTRA = {}


def register(name, entry):
    """add (or replace) a run-time program; refused if it would shadow a fixed one"""
    if name in _programs() and name not in EXTRA:
        raise ValueError("%s is a fixed program of bench_feed" % name)
    EXTRA[name] = entry


#: tb_onewire's tail after the feed is consumed (its `repeat (6400) @(negedge clk)`)
OW_TAIL = 6400
OW_VARIANT, OW_RISE_NS = "fpga", 2003


def _ow_record(tmp, _vvp=None, txn=None, name="ow_bench.hex"):
    """THE 1-WIRE RECORDING: test/tb_onewire.v + pushlog_mon (root tb_onewire), built as
    run_onewire builds its `fpga` arm (RISE 2003 ns, the board's clock period, part offset 0),
    run with run_onewire's own image (onewire.build("fpga")) and feed (`txn`, default ROM_TXN;
    POLLIDX past the end: no poll -- a transaction here never polls). -> (img, pushes, out, rx, ncyc, extra) -- ncyc = the last push's end + the
    bench's 6,400-cycle tail; extra = the receive map (run_onewire.judge's input)."""
    import onewire                       # noqa: E402
    import run_onewire as RO             # noqa: E402
    import clock                         # noqa: E402
    img = os.path.join(tmp, name)
    onewire.write_hex(img, onewire.build(OW_VARIANT))
    sim_run.scratch_image("run_onewire", img)
    lines, rxmap = onewire.engine(OW_VARIANT).feed_file(RO.ROM_TXN if txn is None else txn)
    if any(r[0] == "poll" for r in rxmap):
        raise ValueError("a recorded schedule cannot poll (the pops would wait on the part)")
    fpath = os.path.join(tmp, "onewire_feed12.hex")
    with open(fpath, "w", encoding="ascii", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")
    vvp = os.path.join(tmp, "ow_pushlog.vvp")
    ps = RO.variant_ps(OW_VARIANT)
    r = T.run([tool("iverilog"), "-g2012", "-I", T.ROOT, "-o", vvp, "-s", "tb_onewire",
               "-s", "pushlog_mon", "-DPUSHLOG_TOP=tb_onewire", "-DPE_CLK_PS=%d" % ps,
               "-Ptb_onewire.RISE_NS=%d" % OW_RISE_NS, "-Ptb_onewire.T_PH_NS=0"]
              + RO.CE5_SIM_SOURCES + [LOGGER])
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (vvp, (r.stdout + r.stderr)[-600:]))
    rel = lambda q: os.path.abspath(q).replace(os.sep, "/")   # tmp may sit on another drive
    args = [vvp, "+IMG=" + rel(img), "+NBYTES=%d" % RO._STORE_BYTES, "+FEED=" + rel(fpath),
            "+NFEED=%d" % len(lines), "+POLLIDX=%d" % len(rxmap)]
    r = T.run(sim_run.vvp(args, images=[rel(img)]), timeout=T.SIM_TIMEOUT_S)
    out = r.stdout + r.stderr
    pushes = [(int(k), int(t), int(b, 16))
              for k, t, b in re.findall(r"^PUSH (-?\d+) (\d) ([0-9a-f]{2})$", out, re.M)]
    rx = [int(v, 16) for _i, v in re.findall(r"^OW-RX (\d+) ([0-9a-f]{2})", out, re.M)]
    ncyc = (pushes[-1][0] + PUSH_CYC + OW_TAIL) if pushes else 0
    return img, pushes, out, rx, ncyc, dict(rxmap=rxmap)


#: run_i2cread's lag (cycles): far below one I2C byte (9 clocked bits x 2 d = ~5,400 cycles at
#: d = 302) and far above the simulated drift (~1 cycle a parked rise, ~50 rises a transaction)
LAG_I2C = 1500


def lagged(pushes, lag):
    """PEER-PACED PROGRAMS (spec §2c's "margin"): every push after the first two (the queue's
    prefill, made before the program's first pop) moves `lag` cycles LATER. host_feed.vh tops a
    queue up the moment a pop makes room, so on tb_t0 each later push sits a few cycles behind a
    pop; when the chip's pops come later on the board (a clocked shift parks on an observed edge
    that the registered pads delay), the recorded cycle would find the queue still full
    (TX-full). Late by `lag` instead: the queue's second slot still holds the next byte, so the
    push only has to land before THAT one is consumed -- the run's underrun bit is the check.
    Order and spacing are kept (a uniform shift)."""
    if not lag:
        return list(pushes)
    return list(pushes[:2]) + [(k + lag, t, b) for k, t, b in pushes[2:]]


#: THE EDGE-PACED FEED (12-13; fpga/rtl/pe_bench_core.v PACE, docs/BENCH_SWITCHBOARD.md §2c).
#: The glue counts the pacing pin's falls; it sees a fall PACE_L cycles after the chip's flop
#: changed the pin (the registered pad, 2 synchroniser flops, the count) -- pushlog_mon's EDGE j
#: is the chip's change, so the glue's edge time is j + PACE_L. An entry's offset is {N, d}:
#: N in bits 23:12, d in bits 11:0.
PACE_L, PACE_DW = 4, 12
PACE_NMAX, PACE_DMAX = (1 << (24 - PACE_DW)) - 2, (1 << PACE_DW) - 1
#: a push whose target is less than this before the next fall is moved onto that fall (N + 1,
#: d = 0): the glue keeps only the LATEST edge's time, so an entry must never come up after the
#: edge past its own (that is `late`); a board whose bit is a cycle or two shorter than the
#: recording's still has PACE_GUARD - 14 cycles of room
PACE_GUARD = 32
#: the least d after a fall (N >= 1): the glue counts the fall at the edge it stamps e_t, and the
#: feeder sees the new count one cycle later (rt = e_t + 1), so d = 0 would always be `late`
#: (12-13: ina233's moved-onto-a-fall entries were, measured); 2 leaves a cycle to spare
PACE_DMIN = 2
#: the bench table's pacing bit (the glue's 'R' byte bit 7)
PACE_BIT = 0x80


def pace_table(table, pace):
    """the routing table with the pacing pin's bit 7 set"""
    t = list(table)
    t[pace["board_pin"]] |= PACE_BIT
    return t


def edge_paced(pushes, falls, lag, ncyc, extra=0):
    """THE EDGE-PACED SCHEDULE (12-13). The recorded pushes (k = cycles after the release) and the
    pacing pin's falls on the same recording (pushlog_mon EDGE j ... 0) -> (entries, problems).
    The prefill (pushes 0 .. LOOP_POINT-1, made before the program's first pop) keeps its
    recorded cycle: N = 0, d = k (the time-paced entry, bit for bit). Every later push is LAGGED
    as `lagged` (target k + lag + extra) and keyed to the LAST fall the glue has seen by then: N =
    that fall's number (1-based), d = target - its glue time. On the board the push then follows
    the fall it was recorded after, however late that fall comes: the drift does not accumulate.
    The mark (end = the recording's end, as with_mark) is keyed the same way, d capped at
    PACE_DMAX (the run ends <= 4095 cycles after the last fall it waits for). `extra` (a
    must-fire): every push after the prefill that much later (< 0: earlier, kept >= 14 apart)."""
    import bisect
    seen = [j + PACE_L for j in falls]
    p = []

    def key(t, cap=False):
        n = bisect.bisect_right(seen, t)
        if n < len(seen) and seen[n] - t < PACE_GUARD:
            t, n = seen[n], n + 1
        if n and t - seen[n - 1] < PACE_DMIN:
            t = seen[n - 1] + PACE_DMIN
        d = t - (seen[n - 1] if n else 0)
        if cap:
            d = min(d, PACE_DMAX)
        if n > PACE_NMAX or not 0 <= d <= PACE_DMAX:
            p.append("target %d: edge %d, delay %d outside {%d bits, %d bits}"
                     % (t, n, d, 24 - PACE_DW, PACE_DW))
        return (n << PACE_DW) | (d & PACE_DMAX), t

    ents, last = [], 0
    for i, (k, tg, b) in enumerate(pushes):
        tgt = k if i < LOOP_POINT else max(k + lag + extra, last + PUSH_CYC)   # extra < 0: kept in order
        off, last = key(tgt)
        ents.append((off, tg, b, 0))
    end = max([ncyc, last + PUSH_CYC])
    off, _t = key(end, cap=True)
    ents.append((off, 0, 0, 1))
    return ents, p


def pace_split(off):
    """an edge-paced offset -> (N, d)"""
    return off >> PACE_DW, off & PACE_DMAX


def edges_of(out, level=0):
    """pushlog_mon's EDGE lines -> the cycles j of the changes to `level` (0: the falls)"""
    return [int(j) for j, v in re.findall(r"^EDGE (\d+) (\d)$", out, re.M) if int(v) == level]


def _hexfeed(tmp, name, f):
    p = os.path.join(tmp, name)
    with open(p, "w", encoding="ascii", newline="\n") as fh:
        fh.write("\n".join("%02x" % b for b in f) + "\n")
    return p


def build_logger(out):
    """tb_t0 + pushlog_mon, two roots; test/ untouched"""
    r = T.run([tool("iverilog"), "-g2012", "-I", T.ROOT, "-o", out, "-s", T.TOP, "-s", "pushlog_mon",
               T.BENCH] + T.RTL + [LOGGER])
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (out, (r.stdout + r.stderr)[-600:]))


def b3b_record(tmp):
    """(12-23) THE B3B RECORDING PASS (bench_progs.B3bBench): the image through the switchboard simulation
    (tb_bench_core, PEER 24: the Pico's master + UART sender) with ONLY the prefill and +POPLOG -- every
    lane consume, valid or not (an underrun is a consume at the same cycle: the lanes' timing does not
    depend on the bytes), and the Pico's trigger -- then B3bBench.schedule. -> derive's record tuple."""
    import bench_progs as BP
    import run_bench_core as R
    B = BP.B3bBench
    img = T.write(B.GEN, tmp, B.NAME, B.image())
    vvp = os.path.join(tmp, "tb_bench_core_mf0.vvp")
    if not os.path.isfile(vvp):
        vvp = R.build(tmp, 0)
    # EVERY QUEUE KEPT FULL: a LOOP of one push per queue every REC_LOOP cycles (TX-full, by design: a push on a
    # full queue is dropped and flagged), so every consume finds a byte and is a logged pop (an underrunning
    # consume raises no e_host_pop); the bytes do not move the pops
    ents = [(3 + 14 * i, q, B.qbyte(q, 0), 0) for i, q in enumerate(B.PREFILL_ORDER)] + [(B.REC_LOOP, 0, 0, 1)]
    feed = write_hex(os.path.join(tmp, "b3b_rec_feed.hex"), ents)
    d = dict(table=B.table_bytes(), ncyc=B.REC_END, bench_plus=B.bench_plus())
    res = R.sim(vvp, img, R.run_args(d, feed, len(ents), ["+POPLOG=1", "+LOOP=1"]), R.est_cycles(B.REC_END, 1))
    out = res["out"]
    pops = {}
    for q, t in re.findall(r"^POP (\d) (\d+)$", out, re.M):
        pops.setdefault(int(q), []).append(int(t))
    go = re.findall(r"^SPIM-GO rt (\d+)$", out, re.M)
    p = [] if res["end"] else ["the recording pass did not finish"]
    if "TXFULL" not in res["fails"]:
        p.append("the recording pass did not keep its queues full (no TX-full)")
    if not go:
        return img, B.prefill(), out, [], B.REC_END, dict(record_problems=p + ["the recording: no trigger (lane 1's CS rise)"])
    trig = int(go[0])
    pushes, sp, det = B.schedule(pops, trig)
    rxk = [(int(k), int(b, 16)) for k, b, _t in re.findall(r"^RXK (\d) ([0-9a-f]{2}) (\d+)$", out, re.M)]
    det.update(pops={q: len(v) for q, v in sorted(pops.items())}, rx_by_lane={k: sum(1 for x, _b in rxk if x == k)
                                                                            for k in sorted(set(x for x, _b in rxk))})
    return img, pushes, out, [], B.end(trig), dict(record_problems=p + sp, b3b=det, rec_pops=pops, rec_rxk=rxk)


def record(vvp, img, ncyc, plus):
    """-> ([(k, tag, byte)], the run's output, its lane-0 RX bytes)"""
    args = [vvp, "+IMG=%s" % img, "+NCYC=%d" % ncyc] + list(plus)
    r = T.run(sim_run.vvp(args, images=[img]), timeout=T.sim_timeout(ncyc))
    out = r.stdout + r.stderr
    pushes = [(int(k), int(t), int(b, 16))
              for k, t, b in re.findall(r"^PUSH (-?\d+) (\d) ([0-9a-f]{2})$", out, re.M)]
    rx = [int(d) for _c, d, ln in re.findall(r"^RX (\d+) (\d+) (\d+)$", out, re.M) if ln == "0"]
    return pushes, out, rx


def with_mark(pushes, ncyc):
    """entries (off, tag, byte, mark): the pushes, then the end / period mark"""
    end = max([ncyc] + [k + PUSH_CYC for k, _t, _b in pushes])
    return [(k, t, b, 0) for k, t, b in pushes] + [(end, 0, 0, 1)]


def problems(entries):
    """the glue's own upload checks, in advance: a schedule it would refuse is red here"""
    p = []
    if len(entries) > FEED_N:
        p.append("%d entries > the buffer's %d" % (len(entries), FEED_N))
    prev_end = FIRST_OFF
    for i, (off, tag, byte, mark) in enumerate(entries):
        lvl = tag == LVL                 # a LEVEL entry (the glue's GEN, 12-14): byte = the level
        syn = (tag & ~3) == SYN          # (12-21) a SYN entry: byte = the content engine's selector
        if not 0 <= off <= OFF_MAX:
            p.append("entry %d: offset %d outside 24 bits" % (i, off))
        if off < prev_end:
            p.append("entry %d: offset %d < %d (the previous push's end, or the first push's CDC3 wait)"
                     % (i, off, prev_end))
        if mark and i != len(entries) - 1:
            p.append("entry %d: a mark that is not the last entry" % i)
        if not ((0 <= tag <= 3 and 0 <= byte <= 255) or (lvl and byte in (0, 1) and not mark)
                or (syn and 0 <= byte <= 255 and not mark)):
            p.append("entry %d: tag %r / byte %r out of range" % (i, tag, byte))
        prev_end = off + (LVL_CYC if lvl else PUSH_CYC)
    return p


def wire(entries, lp=None):
    """the 'F' entries; `lp`: the index of the LOOP POINT entry (flag bit 6), or None"""
    out = bytearray()
    for i, (off, tag, byte, mark) in enumerate(entries):
        out += bytes([(off >> 16) & 0xFF, (off >> 8) & 0xFF, off & 0xFF,
                      (0x80 if mark else 0) | (0x40 if i == lp else 0) | tag, byte])
    return bytes(out)


def write_hex(path, entries, lp=None):
    with open(path, "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%02x\n" % b for b in wire(entries, lp)))
    return path


#: the queue's prefill: host_feed.vh fills the 2-deep queue before the first pop, so pushes 0
#: and 1 are the prologue; every later push follows a pop
LOOP_POINT = 2


LOOP_TOL = 8


def loop_schedule(pushes, n, period=None, lag=0):
    """THE LOOP SCHEDULE (pe_bench_core LOOP with a loop point): the recording's pushes over two
    or more passes of a pattern of `n` bytes -> (entries, loop point, period, problems). The
    prologue = pushes 0..1 (the prefill), the body = pushes 2..n+1 (one pattern's worth, the
    next pass's prefetch included), the mark at off_2 + period. `period`: the program's own
    (10BASE-T's 960,000) or None = measured (off_{2+n} - off_2). CHECKED: every body push
    recurs one period later with the same byte -- the steady state IS periodic -- else the
    glue's replay would drift from the chip's pops."""
    p = []
    # THE LOOP POINT IS FOUND, NOT ASSUMED: the first L >= 2 (past the prefill) from which every
    # one of the next n pushes recurs exactly one period later with the same byte (12-11: on the
    # I2S tone push 2 is the first pop's top-up, earlier than the steady state's slot)
    # (12-11: the recurrence is within LOOP_TOL cycles, not exact -- host_feed.vh's top-up follows
    # each pop through the chip's synchroniser, a cycle or two of jitter; the glue's replay is
    # exact, so the body is LAGGED by `lag` cycles -- `lagged`'s argument -- to land after the pop)
    per, L = period, None
    for cand in range(LOOP_POINT, max(LOOP_POINT, len(pushes) - 2 * n) + 1):
        pc = per if per is not None else pushes[cand + n][0] - pushes[cand][0]
        if all(abs(pushes[i + n][0] - pushes[i][0] - pc) <= LOOP_TOL and pushes[i + n][1:] == pushes[i][1:]
               for i in range(cand, cand + n)):
            L, per = cand, pc
            break
    if L is None:
        return [], LOOP_POINT, period, ["no loop point: no run of %d pushes recurs at one period "
                                        "(%d pushes recorded)" % (n, len(pushes))]
    body = list(pushes[:L]) + [(k + lag, t, b) for k, t, b in pushes[L:L + n]]
    mark = pushes[L][0] + lag + per
    if body[-1][0] + PUSH_CYC > mark:
        p.append("the body's last push ends after the mark")
    return [(k, t, b, 0) for k, t, b in body] + [(mark, 0, 0, 1)], L, per, p


def overfill(entries, n=4):
    """THE TX-FULL MUST-FIRE'S SCHEDULE: n extra copies of entry 1, back to back right after it.
    host_feed.vh fills the 2-deep queue first (entries 0 and 1), so the extras land on a full queue
    unless the program pops first -> the chip's sticky TX-full. Refused (ValueError) when the
    recorded entry 2 starts too soon to fit them, rather than shifting anything silently."""
    if len(entries) < 3:
        raise ValueError("overfill: fewer than 3 entries")
    o1, t1, b1, _m = entries[1]
    extra = [(o1 + PUSH_CYC * j, t1, b1, 0) for j in range(1, n + 1)]
    if entries[2][0] < extra[-1][0] + PUSH_CYC:
        raise ValueError("overfill: entry 2 at %d, the extras need until %d"
                         % (entries[2][0], extra[-1][0] + PUSH_CYC))
    return entries[:2] + extra + entries[2:]


#: cycles after the last wanted receive before the once-run's mark
END_RX_MARGIN = 300


def end_at_rx(out, pushes, rx, n, tail=None):
    """-> (ncyc, pushes, rx) cut at the n-th lane-0 RX's cycle + END_RX_MARGIN (tb_t0's
    `RX <cyc> <data> <lane>`; its cycle origin is the PROG fall, as pushlog_mon's k).
    `tail` (12-17): the RUN ends that many cycles after the receive instead (a program whose
    close -- the NACK clock + STOP of an SMBus read -- comes after its last receive: the INA233
    run on the board 12-17 ended inside the NACK, no STOP on the wire); the PUSHES are still cut
    at END_RX_MARGIN, so a longer tail never lets the next pass's prefetch in."""
    cyc = [int(c) for c, _d, ln in re.findall(r"^RX (\d+) (\d+) (\d+)$", out, re.M) if ln == "0"]
    if len(cyc) < n:
        raise RuntimeError("the recording received %d lane-0 bytes, end_rx wants %d" % (len(cyc), n))
    cut = cyc[n - 1] + END_RX_MARGIN
    end = cyc[n - 1] + max(END_RX_MARGIN, tail or 0)
    return end, [x for x in pushes if x[0] + PUSH_CYC <= cut], rx[:n]


def extend(pushes, X):
    """the recorded pushes' first X["rec"] (the prefill and the first pops), checked to settle on
    the program's own pop spacing X["period"] from push 2 on, then EXTENDED at that spacing to the
    whole X["full"] feed. -> (pushes, problems)"""
    rec, per, full = X["rec"], X["period"], X["full"]
    p = []
    if len(pushes) < rec:
        return pushes, ["%d pushes recorded, the extension needs %d" % (len(pushes), rec)]
    head = pushes[:rec]
    gaps = [head[i + 1][0] - head[i][0] for i in range(2, rec - 1)]
    if any(g != per for g in gaps):
        p.append("the recorded pushes from 2 on are not %d apart: %s" % (per, sorted(set(gaps))))
    if [b for _k, _t, b in head] != list(full[:rec]):
        p.append("the recorded bytes are not the feed's first %d" % rec)
    out = list(head) + [(head[-1][0] + (i - rec + 1) * per, 0, full[i]) for i in range(rec, len(full))]
    return out, p


def data_slots(pushes, P):
    """THE DATA SLOTS: the feed entries whose byte is a data byte of the program (P["data_pos"],
    positions in its cycling pattern P["pattern"]), which bench.py run fills with fresh random
    bytes per run. Checked here: the recorded pushes ARE the pattern, cyclically, in order (one
    queue; host_feed.vh pushes the pattern's next byte each time) -- else the positions would
    not name the right entries. -> (entry indices, problems)"""
    pat, pos = P.get("pattern"), P.get("data_pos")
    if not pat or not pos:
        return [], []
    got = [b for _k, _t, b in pushes]
    want = [pat[i % len(pat)] for i in range(len(got))]
    if got != want or any(t != 0 for _k, t, _b in pushes):
        return [], ["the recorded pushes are not the pattern cyclically on queue 0: data slots unknown"]
    return [i for i in range(len(got)) if i % len(pat) in pos], []


def fill_data(entries, slots, data):
    """the entries with data[j % len(data)] in slot j's byte (the run's fresh bytes)"""
    out = list(entries)
    for j, i in enumerate(slots):
        k, t, _b, m = out[i]
        out[i] = (k, t, data[j % len(data)], m)
    return out


def _pitw():
    sys.path.insert(0, os.path.join(ROOT, "fpga", "host"))
    import pitw                          # noqa: E402
    return pitw


def pitw_segfile(tmp, test):
    """PEER 23's segments: "<level> <picoseconds>" per line (the Pico's PIO counts at 150 MHz)"""
    W = _pitw()
    path = os.path.join(tmp, "pwseg_%s.txt" % test["step"])
    with open(path, "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%d %.3f\n" % (l, n * 1e12 / W.PIO_HZ) for l, n in test["segs"]))
    return path


def _derive_pitw(name, tmp, vvp):
    W = _pitw()
    t = W.TESTS[name]
    img = T.write("run_bench_core", tmp, "bench_%s.hex" % name, W.image(t))
    entries = W.feed_entries(t)
    plus = ["+RBK=1"]
    if t["src"] == "pico":
        plus += ["+PEER=23", "+PWPIN=%d" % W.BOARD_PIN_PICO, "+PWSEG=%s" % pitw_segfile(tmp, t)]
    return dict(img=img, entries=entries, problems=problems(entries), ncyc=entries[-1][0],
                table=W.table(t), bench_plus=plus, direct_rx=[], direct_out="", vvp=vvp, lag=0,
                raw_pushes=[], data_slots=[], data_pos=None, loop_point=None,
                rx_only=t["src"] == "pico", pitw=name)


def derive(prog, tmp, vvp=None):
    """Write the program's image (under its own runner's scratch-generator id), record its push
    schedule on tb_t0, and return what the switchboard run needs."""
    P = _programs()[prog]
    extra = {}
    if "pitw" in P:                      # a PIT width test (fpga/host/pitw.py): computed, no recording
        return _derive_pitw(P["pitw"], tmp, vvp)
    if "phases_of" in P:                 # phases that are whole programs of their own (own image)
        phs = []
        for sub, wait in P["phases_of"]:
            s = derive(sub, tmp)
            s.update(wait_after_s=wait, rxmap=None)
            phs.append(s)
        d = dict(phs[0])
        d.update(problems=[("%s: " % sub) + x for (sub, _w), ph in zip(P["phases_of"], phs)
                           for x in ph["problems"]],
                 table=P["table"], bench_plus=P["bench_plus"], phases=phs,
                 wait_s=[ph["wait_after_s"] for ph in phs], data_slots=[], data_pos=None)
        return d
    if "phases" in P:                    # a phased 1-Wire program: each phase recorded alone
        phs = []
        for n, (txn, _w) in enumerate(P["phases"]):
            img, pushes, out, rx, ncyc, ex = _ow_record(tmp, txn=txn, name=P["name"])
            ents = with_mark(pushes, ncyc)
            phs.append(dict(entries=ents, problems=problems(ents), ncyc=ncyc, direct_rx=rx,
                            direct_out=out, rxmap=ex["rxmap"], raw_pushes=pushes))
        d = dict(img=img, entries=phs[0]["entries"], ncyc=phs[0]["ncyc"],
                 problems=[("phase %d: " % (i + 1)) + x for i, ph in enumerate(phs)
                           for x in ph["problems"]] + ([] if all(len(ph["entries"]) > 1 for ph in phs)
                                                        else ["a phase recorded no push"]),
                 table=P["table"], bench_plus=P["bench_plus"], direct_rx=phs[0]["direct_rx"],
                 direct_out=phs[0]["direct_out"], vvp=None, lag=0,
                 raw_pushes=phs[0]["raw_pushes"], data_slots=[], data_pos=None,
                 phases=phs, wait_s=P["wait_s"], rxmap=phs[0]["rxmap"])
        return d
    if "paced" in P:                     # (12-25) an ANALYTIC EDGE-PACED schedule (IRIG-B: offsets {N, d})
        img = T.write(P["gen"], tmp, P["name"], P["image"]())
        entries, pp = P["paced"]()
        return dict(img=img, entries=entries, problems=problems(entries) + pp, ncyc=P["ncyc"],
                    table=pace_table(P["table"], P["pace"]), bench_plus=P["bench_plus"], direct_rx=[],
                    direct_out="", vvp=vvp, lag=0, raw_pushes=[], data_slots=[], data_pos=None,
                    loop_point=None, pace=dict(P["pace"]), run_s_max=P.get("run_s_max"))
    if "analytic" in P:                  # a schedule computed, not recorded (a peer-paced program)
        img = T.write(P["gen"], tmp, P["name"], P["image"]())
        pushes, end = P["analytic"]()
        entries = with_mark(pushes, end)
        # loop_analytic (12-22, usb_desc8): a LOOP with no loop point -- the glue replays every
        # entry each pass, PERIOD = the mark's offset (pe_bench_core.v LOOP)
        lp = dict(loop_analytic=True, loop_period=end) if P.get("loop_analytic") else {}
        return dict(img=img, entries=entries, problems=problems(entries), ncyc=end,
                    table=P["table"], bench_plus=P["bench_plus"], direct_rx=[], direct_out="",
                    vvp=vvp, lag=0, raw_pushes=pushes, data_slots=[], data_pos=None, loop_point=None,
                    **lp)
    if "rx_only" in P:                   # a receive-only program: no push, the mark is the window
        img = T.write(P["gen"], tmp, P["name"], P["image"]())
        entries = [(P["rx_only"], 0, 0, 1)]
        return dict(img=img, entries=entries, problems=problems(entries), ncyc=P["rx_only"],
                    table=P["table"], bench_plus=P["bench_plus"], direct_rx=[], direct_out="",
                    vvp=vvp, lag=0, raw_pushes=[], data_slots=[], data_pos=None, loop_point=None,
                    rx_only=True, loop_mark_only=P.get("loop_mark_only", False),
                    loop_period=P["rx_only"] if P.get("loop_mark_only") else None)
    if "record" in P:                    # a program recorded on its own bench (1-Wire)
        img, pushes, out, rx, ncyc, extra = P["record"](tmp)
    else:
        img = T.write(P["gen"], tmp, P["name"], P["image"]())
        if vvp is None:
            vvp = os.path.join(tmp, "t0_pushlog.vvp")
            build_logger(vvp)
        ncyc = P["ncyc"]
        plus = P["t0_plus"](tmp)
        if P.get("pace"):
            plus = plus + ["+EDGEPIN=%d" % P["pace"]["chip_pin"]]   # the pacing pin's changes
        pushes, out, rx = record(vvp, img, ncyc, plus)
        if P.get("end_rx"):
            # END THE RUN right after the program's last wanted receive (+ END_RX_MARGIN): the
            # recording ran longer, and the pushes past that point (the next pass's prefetch)
            # are dropped, so the bench run does not start another pass's frames
            ncyc, pushes, rx = end_at_rx(out, pushes, rx, P["end_rx"], P.get("end_tail"))
    loop_point = None
    if P.get("extend"):
        pushes, ep = extend(pushes, P["extend"])
        extra["extend_problems"] = ep
        ncyc = pushes[-1][0] + PUSH_CYC
    if P.get("loop"):
        entries, loop_point, period, lpp = loop_schedule(pushes, P["loop"]["n"], P["loop"]["period"],
                                                         P["loop"].get("lag", 0))
        extra.update(loop_period=period, loop_problems=lpp)
    else:
        entries = with_mark(lagged(pushes, P.get("lag", 0)), ncyc)
    if P.get("syn"):
        # (12-21) the content engine's entries: the same offsets, SYN bytes (melody_syn); the song
        entries, synp = P["syn"](entries, loop_point)
        extra.update(syn_problems=synp, song=P["song"]())
    slots, sp = data_slots(pushes, P)
    sp += (extra.get("loop_problems", []) + extra.get("extend_problems", []) + extra.get("record_problems", [])
           + extra.get("syn_problems", []))
    table = P["table"]
    if P.get("pace"):
        # EDGE-PACED: the time-paced schedule is kept (`entries_time`, the must-fire's old feed)
        falls = edges_of(out, 0)
        if not falls:
            sp.append("pace: the recording shows no fall of chip pin %d" % P["pace"]["chip_pin"])
        ep, epp = edge_paced(pushes, falls, P.get("lag", 0), ncyc)
        sp += ["pace: " + x for x in epp]
        extra.update(entries_time=entries, table_time=list(table), pace=dict(P["pace"]),
                     pace_falls=falls)
        entries, table = ep, pace_table(table, P["pace"])
    d = dict(img=img, entries=entries, problems=problems(entries) + sp, ncyc=ncyc,
             table=table, bench_plus=P["bench_plus"], direct_rx=rx, direct_out=out,
             vvp=vvp, lag=P.get("lag", 0), raw_pushes=pushes, data_slots=slots,
             data_pos=P.get("data_pos"), loop_point=loop_point, data_mask=P.get("data_mask"))
    d.update(extra)
    return d


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("program", choices=sorted(_programs()))
    ap.add_argument("--out", default=None, help="directory for the feed file (default: a temp dir)")
    a = ap.parse_args()
    tmp = tempfile.mkdtemp(prefix="pe_benchfeed_")
    d = derive(a.program, tmp)
    path = write_hex(os.path.join(a.out or tmp, "%s_feed.hex" % a.program), d["entries"])
    n = len(d["entries"])
    sh = (lambda o: "%d+%d" % pace_split(o)) if d.get("pace") else (lambda o: "%d" % o)
    print("%s: %d pushes + 1 mark at %s; first offsets %s; %s; feed %s"
          % (a.program, n - 1, sh(d["entries"][-1][0]), [sh(e[0]) for e in d["entries"][:4]],
             "EDGE-PACED {fall N + d} on board pin %d" % d["pace"]["board_pin"] if d.get("pace")
             else "time-paced", path))
    for x in d["problems"]:
        print("  *** " + x)
    return 1 if d["problems"] or n < 2 else 0


if __name__ == "__main__":
    sys.exit(main())
