/* tb_bench_core.v -- THE BENCH SWITCHBOARD IN SIMULATION (docs/BENCH_SWITCHBOARD.md §3.1).
 *
 * fpga/rtl/pe_bench_core.v (the chip inside, unchanged) against a model of the PC on its UART and a
 * model of the BOARD on its 8 pads: each pad line resolves the glue's drive, a peer's drive, and the
 * board's pull (the FPGA's PULLDOWN on every pin; the 4.7k pull-up on AB21, index 3, wins there).
 * The PC drives every command as bytes on the UART (spec §2d); the bench judges the glue's own
 * replies, and prints what the runner (fpga/sim/run_bench_core.py) judges against each program's
 * own judge.
 *
 *   +IMG=<hex>            the program image (PE_STORE_BYTES bytes), sent with the loader's frame
 *   +FEED=<hex> +FEEDN=n  the feed: n entries in the WIRE format (5 bytes each, one per line;
 *                         fpga/sim/bench_feed.py writes it)
 *   +T0..+T7=<hex>        the routing table bytes {2'b00, mode, pin} (board pin 0..7)
 *   +PEER=5               the SPI flash peer (tb_t0 PEER 5, mode 0, adapted to BOARD pins):
 *                         SCK = board 0, MOSI = board 1, CS = board 2, MISO driven on board 4.
 *                         +JID=<hex> (default EF4018).
 *   +PEER=4               the MDIO PHY (tb_t0 PEER 4, IEEE 802.3 clause 22, on BOARD pins): MDC =
 *                         board 0, MDIO = board 3 (AB21, its 4.7k pull-up). +PHYAD=<n> (default 3).
 *                         Prints MDIO <cyc> <R|W> <phy> <reg> <data hex>, as tb_t0.
 *   +PEER=6               the I2C target (tb_t0 PEER 6, a 24C02-style memory at +I2CA=<hex>,
 *                         default 50; mem[10h..11h] = 5B E2), open-drain on BOARD pins: SCL =
 *                         board 0, SDA = board 1. +STRETCH=<n> as tb_t0. Prints I2CEV lines.
 *   +PEER=10              the DS18B20 (test/ds18b20_model.v, as test/tb_onewire.v wires it): DQ =
 *                         board 3 (AB21; its 4.7k pull-up, a released line rising after OW_RISE_NS,
 *                         inertial, as tb_onewire's RISE_NS), and board 4 (AB18) JUMPERED to it on
 *                         the bench (the program's sense pin). Prints, after the run, what
 *                         test/run_onewire.py's judge reads: the model's report (OW-T, OW-MODEL),
 *                         OW-SAMPLE read / presence and OW-INIT (measured as tb_onewire does, from
 *                         the BOARD pad's fall), OW-STICKY (the chip's flags, the last cycle before
 *                         the glue holds it), and OW-BENCH: END when the once-run ended.
 *   +PEER=12              the LAN8720A over MDIO (PEER 4's frame engine on the same BOARD pins, MDC
 *                         board 0, MDIO board 3) with the part's registers (Microchip/SMSC LAN8720A
 *                         rev 1.4): 2 = 0007h, 3 = C0F1h (rev 1), 30 = Interrupt Mask, bits 7:1 R/W,
 *                         the rest read 0; every other register reads 0000. Address +PHYAD (the
 *                         PHYAD0 strap: 0 or 1). The PHY changes MDIO AT the MDC rise (as PEER 4).
 *   +PEER=14              the W25Q128JV (mode 0; erase / program / read / status / SFDP / JEDEC
 *                         ID; see w25_step) on PEER 5's BOARD pins. +W25_TSE / +W25_TPP (busy
 *                         cycles), +W25_SECT. W25EV lines. Keeps its memory across phases.
 *   +IMG2 / +IMG3, +FEED3=<hex> +FEEDN3=n +PHASEWAIT3=c   a phase's own image (a reload, 'R'
 *                         again) and a THIRD phase, as +FEED2 / +PHASEWAIT.
 *   +PEER=13              the MB85RS64V SPI FRAM (mode 0; written from its datasheet; see
 *                         rsfram_step) on PEER 5's BOARD pins: SCK 0, MOSI 1, CS 2, MISO 4. RSEV lines.
 *   +PEER=15              an NEC remote as a TSOP38238's OUTPUT (active low) on board pin 0, from
 *                         +NECSTART cycles after the release; +NECADDR / +NECCMD (00 / 45).
 *   +PEER=16              a UART sender on board pin 0 (8N1, 115200 x (1 + +UARTERR/1000), byte k =
 *                         37k + 5, +UARTN frames, +UARTGAP idle bits each, +UARTBADSTOP=f). (12-25) +UARTBAUD=<b>:
 *                         b x (1 + +UARTERR/1000) instead (the bit PE_FPGA_CLK_HZ / b cycles, not 521).
 *   +PEER=17              THE CAN BUS: a CAN 2.0A transmitter (the dongle) + two transceivers (see
 *                         can_step): chip TXD = board 0, chip RXD = board 1. +CANBITS1/+CANNB1 (the
 *                         frame's wire bits), +CANBITS2/+CANNB2 + +CANBADIDX (a corrupted frame),
 *                         +CANACKBIT, +CANERR (per mille), +CANN, +CANSTART, +CANTD / +CANRD. CANACK lines.
 *   +PEER=18              RS-485: two MAX3485s (A: DI board 0, DE board 2; B's RO board 1, +RSD late).
 *                         RSDE / RSERR lines.
 *   +PEER=19              the TI INA233 (PMBus with PEC; MFR_CALIBRATION D4h R/W, TI_MFR_ID E0h) on
 *                         SCL board 0 / SDA board 1, address +I2CA (set 40). INAEV / VERDICT-LOW lines.
 *   +PEER=20              an SPI master (mode 0 | +SPIMODE=1/2/3, +SPIHALF cycles a half-period) that waits for READY
 *                         (board 6) then runs +SPIN transactions +SPIPER apart from +SPID0: SCK 2, MOSI
 *                         3, CS 4, MISO 5. SPIM lines.
 *   +PEER=24              (12-23) THE B3B BENCH PEER (bench_progs.B3bBench; the Pico's b3b_peer.py): PEER 20
 *                         with NO MOSI (board 3 is not driven by it) + a UART SENDER on board 3 (8N1, 521
 *                         cycles a bit, +B3UN frames back to back with +B3UGAP idle bits, from +B3USTART
 *                         cycles after PEER 20's trigger, byte k = 0x20 + (37 k + 5) % 95). PEER 20's
 *                         trigger (board 6's first rise) is the chip's SPI-master CS rise. SPIM lines.
 *   +POPLOG=1             (12-23) one `POP <queue> <rt>` line per lane consume (the chip's e_host_pop, whether
 *                         the queue held a byte or not) and `RXK <lane> <byte> <rt>` per RX payload the glue
 *                         decodes (the lane the PC stream does not carry), `RXP <lane> <byte> <rt>` per engine RX
 *                         push (before the one-deep host register: RXP - RXK = the RX-drops): the b3b passes.
 *   +PEER=30              (12-25) THE PS/2 DEVICE (a keyboard; tb_t0 PEER 3 adapted to BOARD pins, the Pico's
 *                         fpga/bench/pico/ps2_device.py; bench_progs.Ps2Host): CLK = board 0, DATA = board 1,
 *                         open-drain (pulled low or released: +PULLUP=03 the 4.7k pull-ups). Sends +PSREP
 *                         (default 1) times the +PSN (<= 8) frames +PSB0.. +PSB7 (start 0, 8 data LSB first, odd
 *                         parity, stop 1), CLK half period +PSH cycles (default 2400: 12.5 kHz), DATA changed in
 *                         the middle of CLK high, +PSIDLE half periods idle after each frame (default 4, tb_t0's);
 *                         list frame +PSBAD carries a wrong parity bit, list frame +PSSTOPBAD a stop bit 0
 *                         (default -1: none); +PSSKIP=<b>: the FIRST frame starts at its bit b (the peer caught
 *                         mid-frame). From 200 cycles after the release (tb_t0's). Prints PS2TX <c> <byte>
 *                         <badpar> <badstop> per frame (tb_t0's line + the stop flag).
 *   +PEER=11              the MB85RC256V I2C FRAM (2-byte memory address, 32 KB; written from its
 *                         datasheet; see fram_step), open-drain on BOARD pins: SCL = board 0, SDA =
 *                         board 1; device address +I2CA (default 50). Prints FRAMEV lines.
 *   +PEER=31              (12-27) TWO PARTS AT ONCE (fpga/host/four.py): PEER 14's flash on its pins (0, 1, 2, 4)
 *                         and PEER 11's I2C FRAM on SCL = board 5, SDA = board 3. +NOFLASH=1: the flash absent.
 *   +PEER=1               (12-25) THE SWD TARGET (tb_t0 PEER 1, an ADIv5 SW-DP, adapted to BOARD pins:
 *                         bench_progs.SwdDpidr; the bench's is the Pico's swd_target.py): SWCLK = board 6
 *                         (AB22), SWDIO = board 3 (AB21, its 4.7k pull-up: the turnaround reads 1). +ID=<hex>
 *                         (default 2BA01477), +BADPAR=1, +TDLY=<n>, as tb_t0. Prints SWDLR / SWDSW / SWDREQ /
 *                         SWDRESP lines, as tb_t0 (test/run_swd.py's peer_judge reads them).
 *   +PEER=2               (12-25) THE JTAG TAP (tb_t0 PEER 2, IEEE 1149.1, adapted to BOARD pins:
 *                         bench_progs.JtagIdcode; the bench's is the Pico's jtag_tap.py): TCK = board 2 (AA20),
 *                         TMS = board 4 (AB18), TDI = board 6 (AB22), TDO driven on board 5 (AA18) in Shift-DR /
 *                         Shift-IR only. +ID=<hex> (default 4BA00477), +BYPASS=1, as tb_t0. JTAGCAP lines.
 *   +PEER=23              (12-14) A PULSE SOURCE -- the Pico 2's PIO in fpga/bench/pico/pulse_sweep.py --
 *                         on board pin +PWPIN (default 0), from simulation time 0 (the Pico runs on
 *                         its own, not from the release): +PWSEG=<file> holds +PWN lines "<level>
 *                         <picoseconds>" (decimal), played in a loop; every duration is scaled by
 *                         (1 + +PWPPM / 1e6) (the Pico's crystal against the board's, signed ppm).
 *                         Real-time delays: the edges fall anywhere inside a board clock cycle.
 *   +PEER=25              (12-25) A REFERENCE PPS (the Pico's pps_source.py; tb_t0's PEER 7 on board pins, for
 *                         bench_progs.IrigB): board pin +PPSPIN (default 0) LOW from the release, HIGH from +XPPS
 *                         (default 2000) cycles after it for +PPSHI (default 6000); +PPSN (default 1) pulses
 *                         +PPSPER apart (a later edge the one-time lock ignores). XPPS <cyc> lines at each rise.
 *                         Any other PEER: no peer.
 *   (a table byte with bit 6: the glue's GEN pin -- its pad driven with the feed's LEVEL entries,
 *    12-14; the monitor expects it driven with dut.gen while the run is live)
 *   +RBK=1                (12-14) after the run, 'B': the chip's store (512 bytes) to the PC, then
 *                         its checksum; prints RBK <addr> <hex> per byte. With a SNIFF image the
 *                         bench also logs the PIT's view (tb_pit's): PITL <start levels>, PITE <pit
 *                         cycle> <changed mask> per change of the masked synchronised bus, PITDONE
 *                         <pit cycle> when stages 1-3 finish, PITHELD <pit cycle> if the glue held the
 *                         chip first (the run's mark came too early: the results are not complete).
 *   +PULLUP=<hex>         board pins with a pull-up (an open-drain bus's resistor, a breakout's
 *                         own), OR-ed with AB21's (bit 3, always). Every other pin: PULLDOWN.
 *   +RISENS=<ns> / +RISECYC=<cycles>   (12-13) THE PULL-UP RISE: on the +PULLUP pins a released
 *                         line reaches the inputs' threshold this long after it is let go (inertial,
 *                         rise only; as PEER 10's OW_RISE_NS). Default 0: the line as before.
 *                         Prints TXFULL-AT / UNDERRUN-AT push <n> when the chip's sticky flag sets
 *                         (which push of the feed was in flight); +PUSHLOG=1 prints each push's cycle.
 *   (a table byte with bit 7: the glue's PACING PIN, the edge-paced feed; the run is preceded by a
 *    'G' with the loop flag, which must be refused)
 *   +LOOP=1               'G' with the loop flag (default once): the run lasts the load + +RUNCYC
 *                         cycles, then a BREAK stops it (bench.py run --loop's stop); no trailer
 *   +RUNCYC=<n>           cycles dumped from the release (+DUMP=<file>: one byte per cycle, bit i =
 *                         board pin i's resolved level -- bits 1 and 2 are TD+ / TD- when the table
 *                         routes 10BASE-T there, the layout test/run_10baset.py's judges read)
 *   +FEED2=<hex> +FEEDN2=n +PHASEWAIT=c   a SECOND PHASE (a phased config, fpga/host/bench.py):
 *                         after the first once-run ends and is read back, c cycles with the chip
 *                         HELD (the host's wait), then 'F' with this feed, 'G', the same checks.
 *                         Its PC bytes follow a `PCRX-PHASE 2` line.
 *   +SONG=<hex> +SONGN=n  (12-21) THE CONTENT ENGINE: n bytes of an 'M' payload (AH AL NS scenes NH
 *                         NL entries, one byte per line; fpga/sim/run_glue_song.py writes it). The
 *                         run then checks the new refusals first -- the feed (it carries SYN
 *                         entries) refused with no song (FSYNNOSONG), 'G' bit 2 refused with no
 *                         song (GSEQNOSONG), an 'M' with a bad checksum (MCK) -- then sends 'M'
 *                         ('K'), the feed, 'G' without bit 2 refused (GNOSEQ), and 'G' with bit 2
 *                         (SEQ; bit 1 is LIVE since 12-25). Without +SONG nothing here runs: every other arm's output is as
 *                         before.
 *   +NORUN=1              the refusal block only (no load, no run)
 *   +LIVE=1               (12-25) THE LIVE RUN (USB enumeration's glue path): after the load and the
 *                         table, 'F' with no entries, 'G' 03 (LIVE + loop: refused), 'G' 02 (LIVE: a plain
 *                         'K'); then a bus reset on the pads (D+ = board 0, D- = board 1, both driven low
 *                         +LIVERST cycles, default 3000; +PULLUP=02 idles D- high), which must reach the PC
 *                         as FE 01; 'P' 1 (02 01) -- the reset acknowledgement -- must be answered FE 'K'
 *                         and drop the chip's fence; 'P' with +LIVELOAD=<hex bytes> (tag 3, a buffer load)
 *                         FE 'K' and READY set; a 'P' with a bad checksum FE 'E' and nothing pushed; then a
 *                         BREAK. Prints LIVE <step> lines; a failure is *** BENCH-FAIL LIVE<x>.
 *   +RELOADCHK=1          after the run, a second load: the table must be cleared
 *
 * THE MONITOR (every cycle, from reset): the bench's OWN expectation of each pad, from the table it
 * sent and accepted ('K') and the chip's pins (`dut.chip`), one cycle late (PAD_OUT_LAT = 1):
 *   * a pad driven where the expectation is not       *** BENCH-FAIL UNENABLED / LOADDRIVE
 *     (LOADDRIVE: the chip was in reset or loading, or not yet released by a PROG fall)
 *   * a routed pad not driven while the run is on      *** BENCH-FAIL ROUTE
 *   * a driven pad at the wrong level                  *** BENCH-FAIL VALUE
 *   * the glue and the peer driving one line apart     *** BENCH-FAIL CONT
 * ⚠ "*** BENCH-FAIL", NOT "*** FAIL": test/sim_run.py's monitor judge reads `*** FAIL <tag>` for the
 * tags of the test/ .vh monitors; these are this bench's verdicts, read by its runner.
 *
 * Prints: PCRX <hex> (each byte the PC received after 'G''s K, the trailer excluded),
 * SPICMD <cyc> <hex> (the flash peer), STATUS st=<hex> runst=<hex> fl=<n> npush=<n>,
 * DUMPN <n>, BENCH-MON fails=<n>, and `BENCH-CORE: ok` only when nothing failed.
 *
 * ⚠ THE SIMULATED UART runs at UART_DIV = SIM_UART_DIV (16) cycles a bit and the BREAK at SIM_BRK
 * (2000) cycles -- the board's are 115200 (521) and 20 ms. Protocol and framing are the same;
 * only the bit time differs (a 512-byte load is 82 k cycles here, 2.7 M at 115200).
 */
`default_nettype none
`timescale 1ns / 1ps
module tb_bench_core;
  parameter integer MF           = 0;      // the core's must-fire knob (run_bench_core -P)
  parameter integer OW_RISE_NS   = 2003;   // PEER 10: DQ's pull-up rise (run_onewire's fpga arm)
  parameter integer SIM_UART_DIV = 16;
  parameter integer SIM_BRK      = 2000;
  localparam integer DIV = SIM_UART_DIV;

  reg clk = 0, rst_n = 0, rx = 1;
  wire tx;
  wire [5:0] led;
  wire [7:0] pad_oe, pad_o, pad_in;
  `include "fpga/sim/fpga_clock.vh"
  always #(PE_CLK_HALF_NS) clk = ~clk;

  pe_bench_core #(.CLK_HZ(PE_FPGA_CLK_HZ), .UART_DIV(SIM_UART_DIV), .BRK_CYC(SIM_BRK), .MF(MF)) dut (
      .clk(clk), .rst_n(rst_n), .uart_rx(rx), .uart_tx(tx), .led(led),
      .pad_in(pad_in), .pad_oe(pad_oe), .pad_o(pad_o));

  // ---- the board: each line = the glue's drive, else the peer's, else the pull ----
  reg  [7:0] peer_oe = 8'h00, peer_v = 8'h00;
  localparam [7:0] PULL_AB21 = 8'b0000_1000;   // AB21's 4.7k pull-up; PULLDOWN everywhere else
  reg  [7:0] pullup_x = 8'h00;                  // +PULLUP: the bus resistors fitted on the bench
  wire [7:0] PULL = PULL_AB21 | pullup_x;
  wire [7:0] line;
  // PEER 10's DQ net (tb_onewire's bus): the glue's open-drain low on AB21 (1 ns off the clock edge,
  // as tb_onewire's master pad), the part's pull, the pull-up's inertial rise; AB18 jumpered to it
  localparam integer OW_DQ = 3, OW_SNS = 4;
  reg  ow_on = 1'b0;
  wire ow_m_low, ow_dev_pull, ow_dq;
  assign #1 ow_m_low = pad_oe[OW_DQ] & ~pad_o[OW_DQ];
  assign #(OW_RISE_NS, 0) ow_dq = ~(ow_m_low | ow_dev_pull);
  // tCONV 10 ms here (the model's default 2.5 ms): the DS18B20 arms' Convert T must outlast the
  // gap between the phases when the host does NOT wait (~4 ms of phase-1 tail, upload, reset), so
  // the no-wait must-fire reads the +85 C power-on value (12-11: at 2.5 ms it survived)
  ds18b20_model #(.T_CONV_NS(10000000)) u_ds (.dq(ow_on ? ow_dq : 1'b1), .pull(ow_dev_pull));
  // THE PULL-UP RISE (12-13, +RISENS / +RISECYC): on a +PULLUP pin, a released line reaches the
  // inputs' threshold rise_ns after it is let go -- an RC rise, modelled as an INERTIAL delay on the
  // 0 -> 1 change only (a release shorter than rise_ns never shows high), as PEER 10's DQ
  // (OW_RISE_NS). Everyone on the line (the glue's pad input, the peer) sees the delayed level.
  // The fall is immediate (a driven pull-down). rise_ns = 0 (the default): the line as before.
  integer four_nf = 0;                                    // PEER 31: 1 = the flash is not there
  integer rise_ns = 0, b_rise = 0, pushlog = 0, poplog = 0;
  wire [7:0] line_raw, line_rise;
  // WHICH PUSH (12-13): the push in flight when the chip's sticky TX-full / a lane's underrun
  // first sets (dut.npush = the pushes completed, so the in-flight one is entry npush, 0-based);
  // +PUSHLOG=1 also prints each push's start cycle (the glue's rt) and its pacing edge count
  reg txf_q = 1'b0, und_q = 1'b0;
  always @(posedge clk) begin
    if (dut.chip_rst_n === 1'b1) begin
      if (dut.chip.tx_full_sticky === 1'b1 && !txf_q)
        $display("TXFULL-AT push %0d (0-based, the %0d-th) rt %0d", dut.npush, dut.npush + 1, dut.rt);
      if ((|dut.chip.u_eng.lane_underrun) === 1'b1 && !und_q)
        $display("UNDERRUN-AT push %0d (0-based) rt %0d", dut.npush, dut.rt);
      txf_q = (dut.chip.tx_full_sticky === 1'b1);
      und_q = ((|dut.chip.u_eng.lane_underrun) === 1'b1);
      if (pushlog && dut.fs == 4'd5 && dut.fph == 4'd1)
        $display("PUSHAT %0d rt %0d edges %0d", dut.npush, dut.rt - 1, dut.ecnt);
      // (12-23) +POPLOG: every lane consume (valid or not: an underrun is a consume too) and every RX payload
      if (poplog && dut.chip.e_host_pop === 1'b1 && dut.chip.ub_sel !== 1'b1)
        $display("POP %0d %0d", dut.chip.q_sel, dut.rt);
      if (poplog && dut.chip.e_rx_push === 1'b1)
        $display("RXP %0d %02x %0d", dut.chip.e_rx_lane, dut.chip.e_rx_data, dut.rt);
      if (poplog && dut.f_lane === 1'b1)
        $display("RXK %0d %02x %0d", dut.f_kind, dut.f_data, dut.rt);
    end else begin
      txf_q = 1'b0; und_q = 1'b0;
    end
  end
  genvar g;
  generate for (g = 0; g < 8; g = g + 1) begin : g_line
    assign line_raw[g] = (ow_on && (g == OW_DQ || g == OW_SNS)) ? ow_dq
                       : pad_oe[g] ? pad_o[g] : peer_oe[g] ? peer_v[g] : PULL[g];
    assign #(rise_ns, 0) line_rise[g] = line_raw[g];
    assign line[g] = (rise_ns > 0 && pullup_x[g]) ? line_rise[g] : line_raw[g];
  end endgenerate
  assign pad_in = line;

  `include "test/store_filler.vh"
  reg  [7:0] img [0:PE_STORE_BYTES-1];
  reg  [7:0] fdb [0:5*1024-1];
  reg  [7:0] fdb2 [0:5*1024-1];
  reg  [7:0] fdb3 [0:5*1024-1];
  reg  [7:0] img2 [0:PE_STORE_BYTES-1];
  reg  [7:0] img3 [0:PE_STORE_BYTES-1];
  reg  [7:0] fx  [0:9];
  reg  [7:0] got [0:4095];
  reg  [7:0] rb  [0:14];
  integer    ngot = 0, fails = 0, mfails = 0, i, k, base, gbase, feedn, peer, runcyc, norun, reload, loopf;
  integer    songn;                                // (12-21) +SONGN: the 'M' payload's bytes
  reg [8*256-1:0] songfile;
  reg  [7:0] sdb [0:8191];
  integer    feedn2, phasewait, ph, feedn3, phasewait3, nph, has_img2, has_img3, fn_ph;
  reg [8*256-1:0] feedfile2, feedfile3, imgfile2, imgfile3;
  integer    fd, nd, t;
  integer    livef, liverst, ln_n, np0, lpos;
  reg [127:0] liveload;
  reg [8*256-1:0] lpkt;
  integer    lpf, lpo, lpm, lpp, lt0;
  reg [8*256-1:0] imgfile, feedfile, dumpfile;
  reg  [7:0] b, sum, rep, img_ck, st;
  reg  [63:0] tbl_run;
  reg  [7:0] tb_tbl [0:7];
  reg        tb_tbl_ok = 1'b0;

  task fail(input [8*12-1:0] tag, input [8*96-1:0] msg);
    begin
      fails = fails + 1;
      $display("*** BENCH-FAIL %0s: %0s", tag, msg);
    end
  endtask

  // ---- the PC, receiving (sampled mid-bit on falling edges) ----
  initial begin : pc_rx
    reg [7:0] rb_b;
    integer j;
    forever begin
      @(negedge clk);
      if (tx === 1'b0) begin
        repeat (DIV / 2) @(negedge clk);
        for (j = 0; j < 8; j = j + 1) begin repeat (DIV) @(negedge clk); rb_b[j] = tx; end
        repeat (DIV) @(negedge clk);
        got[ngot] = rb_b; ngot = ngot + 1;
      end
    end
  end

  // ---- the PC, sending ----
  task send(input [7:0] v);
    integer j;
    begin
      @(negedge clk); rx = 1'b0; repeat (DIV) @(negedge clk);
      for (j = 0; j < 8; j = j + 1) begin rx = v[j]; repeat (DIV) @(negedge clk); end
      rx = 1'b1; repeat (DIV) @(negedge clk);
    end
  endtask
  task brk;
    begin
      @(negedge clk); rx = 1'b0; repeat (SIM_BRK + 500) @(negedge clk);
      rx = 1'b1; repeat (20 * DIV) @(negedge clk);
    end
  endtask
  task wait_bytes(input integer n);
    begin
      t = 0;
      while (ngot < n && t < 60 * 10 * DIV) begin @(negedge clk); t = t + 1; end
    end
  endtask
  task reply(output [7:0] r);
    begin
      wait_bytes(base + 1);
      r = (ngot > base) ? got[base] : 8'h00;
    end
  endtask

  // the loader's frame (BREAK first)
  task cmd_load(output [7:0] r);
    begin
      brk; base = ngot;
      send(8'hA5); send(8'h5A); sum = 8'h00;
      for (i = 0; i < PE_STORE_BYTES; i = i + 1) begin send(img[i]); sum = sum + img[i]; end
      img_ck = 8'h00 - sum;
      send(img_ck);
      reply(r);
    end
  endtask
  // 'R' -- tv[8*i +: 8] = board pin i; bad = a wrong checksum
  task cmd_r(input [63:0] tv, input integer bad, output [7:0] r);
    begin
      base = ngot; send("R"); sum = 8'h00;
      for (i = 0; i < 8; i = i + 1) begin send(tv[8*i +: 8]); sum = sum + tv[8*i +: 8]; end
      send(8'h00 - sum + (bad ? 8'h01 : 8'h00));
      reply(r);
    end
  endtask
  // 'F' -- src 0: the +FEED entries, src 1: fx[] (the bench's own two); bad = a wrong checksum
  task cmd_f(input integer src, input integer n, input integer bad, output [7:0] r);
    begin
      base = ngot; send("F"); sum = 8'h00;
      send(n[15:8]); send(n[7:0]); sum = n[15:8] + n[7:0];
      for (i = 0; i < 5 * n; i = i + 1) begin
        b = (src == 1) ? fx[i] : (src == 2) ? fdb2[i] : (src == 3) ? fdb3[i] : fdb[i];
        send(b); sum = sum + b;
      end
      send(8'h00 - sum + (bad ? 8'h01 : 8'h00));
      reply(r);
    end
  endtask
  // 'M' (12-21) -- the +SONG payload; bad = a wrong checksum
  task cmd_m(input integer bad, output [7:0] r);
    begin
      base = ngot; send("M"); sum = 8'h00;
      for (i = 0; i < songn; i = i + 1) begin send(sdb[i]); sum = sum + sdb[i]; end
      send(8'h00 - sum + (bad ? 8'h01 : 8'h00));
      reply(r);
    end
  endtask
  task cmd_g(input [7:0] flags, output [7:0] r);
    begin base = ngot; send("G"); send(flags); reply(r); end
  endtask
  // (12-25) LIVE: 'P' n (tag byte) x n ck; bad = a wrong checksum
  reg [7:0] lp_tag [0:15];
  reg [7:0] lp_byte [0:15];
  task cmd_p(input integer n, input integer bad);
    begin
      send("P"); send(n[7:0]); sum = n[7:0];
      for (i = 0; i < n; i = i + 1) begin
        send(lp_tag[i]); send(lp_byte[i]); sum = sum + lp_tag[i] + lp_byte[i];
      end
      send(8'h00 - sum + (bad ? 8'h01 : 8'h00));
    end
  endtask
  // (12-25) LIVE: wait for the escape FE <code> at or after got[from]; -> its index, or -1
  integer esc_at;
  task wait_esc(input integer from, input [7:0] code, input integer limit);
    integer w, j;
    begin
      esc_at = -1; w = 0;
      while (esc_at < 0 && w < limit) begin
        for (j = from; j + 1 < ngot; j = j + 1)
          if (esc_at < 0 && got[j] == 8'hFE && got[j + 1] == code) esc_at = j;
        if (esc_at < 0) begin @(negedge clk); w = w + 1; end
      end
    end
  endtask
  // '?' -> rb[0..14]; a bad frame is a failure of its own
  task cmd_q;
    begin
      base = ngot; send("?"); wait_bytes(base + 15);
      sum = 8'h00;
      for (i = 0; i < 15; i = i + 1) rb[i] = (ngot > base + i) ? got[base + i] : 8'h00;
      for (i = 1; i < 15; i = i + 1) sum = sum + rb[i];
      if (ngot < base + 15 || rb[0] != "K" || sum != 8'h00)
        fail("READBACK", "'?' did not answer K + 13 bytes + a good checksum");
    end
  endtask
  // 'B' (12-14): 'K', 512 store bytes, the checksum -> rbk_m[]; a bad answer is a failure of its own
  reg  [7:0] rbk_m [0:PE_STORE_BYTES-1];
  integer    rbkf;
  task cmd_b;
    begin
      base = ngot; send("B");
      t = 0;                       // 514 bytes at 10 x DIV cycles each, + the chip's reset and frames
      while (ngot < base + PE_STORE_BYTES + 2 && t < (PE_STORE_BYTES + 40) * 10 * DIV + 60000) begin
        @(negedge clk); t = t + 1;
      end
      sum = 8'h00;
      for (i = 0; i < PE_STORE_BYTES; i = i + 1) begin
        rbk_m[i] = (ngot > base + 1 + i) ? got[base + 1 + i] : 8'h00;
        sum = sum + rbk_m[i];
      end
      sum = sum + ((ngot > base + 1 + PE_STORE_BYTES) ? got[base + 1 + PE_STORE_BYTES] : 8'h00);
      if (ngot < base + PE_STORE_BYTES + 2 || got[base] != "K" || sum != 8'h00)
        fail("RBK", "'B' did not answer K + 512 store bytes + a good checksum");
      else $display("  B: K + %0d store bytes, checksum ok", PE_STORE_BYTES);
      for (i = 0; i < PE_STORE_BYTES; i = i + 1) $display("RBK %0d %02x", i, rbk_m[i]);
    end
  endtask
  task expect_rep(input [7:0] r, input [7:0] want, input [8*12-1:0] tag, input [8*96-1:0] what);
    begin
      if (r == want) $display("  %0s: '%c'", what, r);
      else begin
        fails = fails + 1;
        $display("*** BENCH-FAIL %0s: %0s answered 0x%02x, want '%c'", tag, what, r, want);
      end
    end
  endtask

  // ---- THE MONITOR (see the header) ----
  reg [7:0] exp_oe_q = 8'h00, exp_o_q = 8'h00, exp_oe, exp_o;
  reg       exp_run_q = 1'b0, in_load_q = 1'b1, run_armed = 1'b0, prog_prev = 1'b0;
  reg       c_rst, c_prog, in_load, exp_run, ce, cv;
  reg [1:0] mm;
  reg [3:0] mp;
  integer   mi;
  task mon_fail(input [8*12-1:0] tag, input integer pin);
    begin
      mfails = mfails + 1; fails = fails + 1;
      if (mfails <= 8) $display("*** BENCH-FAIL %0s: board pin %0d at %0t (pad_oe=%b exp=%b)",
                                tag, pin, $time, pad_oe, exp_oe_q);
    end
  endtask
  // ⭐ 12-11: the monitor runs AFTER the peers' step in the same falling edge (#0.002 > their
  // #0.001): its expectation for the next cycle must see an input a peer just moved, as the glue
  // does at the next rising edge (an output that follows an input combinationally -- the SPI
  // target's MISO enable, gated by CS -- gave a one-cycle false ROUTE when sampled before)
  // the run state (read by the peers' step at #0.001: unchanged timing)
  always @(negedge clk) if (rst_n) begin
    c_rst = dut.chip.rst_n; c_prog = dut.chip.ui_in[7];
    if (!c_rst) run_armed = 1'b0;
    else if (prog_prev && !c_prog) run_armed = 1'b1;
    prog_prev = c_prog;
  end
  always @(negedge clk) begin
    #0.002;
    if (rst_n) begin
      in_load = !c_rst || c_prog || !run_armed;
      exp_run = !in_load && tb_tbl_ok;
      // the pads now, against the expectation one cycle ago
      for (mi = 0; mi < 8; mi = mi + 1) begin
        if (pad_oe[mi] === 1'b1 && !exp_oe_q[mi])
          mon_fail(in_load_q ? "LOADDRIVE" : "UNENABLED", mi);
        else if (exp_run_q && exp_run && pad_oe[mi] !== exp_oe_q[mi])
          mon_fail("ROUTE", mi);
        if (pad_oe[mi] === 1'b1 && exp_oe_q[mi] && pad_o[mi] !== exp_o_q[mi])
          mon_fail("VALUE", mi);
        if (pad_oe[mi] === 1'b1 && peer_oe[mi] && pad_o[mi] !== peer_v[mi])
          mon_fail("CONT", mi);
      end
      // the expectation for the next cycle, from the bench's table and the chip's pins
      for (mi = 0; mi < 8; mi = mi + 1) begin
        mm = tb_tbl[mi][5:4]; mp = tb_tbl[mi][3:0];
        if (mp == 12)            begin ce = 1'b1; cv = 1'b1; end                // HI (12-11)
        else if (mp >= 8 && mp <= 11) begin ce = 1'b1; cv = dut.chip.uo_out[mp - 8]; end
        else if (mp < 8)         begin ce = dut.chip.uio_oe[mp]; cv = dut.chip.uio_out[mp]; end
        else                     begin ce = 1'b0; cv = 1'b0; end
        exp_oe[mi] = exp_run && ((mm == 2'd2 && ce) || (mm == 2'd3 && mp < 8 && ce && !cv));
        exp_o[mi]  = (mm == 2'd2) ? cv : 1'b0;
        if (tb_tbl[mi][6]) begin exp_oe[mi] = exp_run; exp_o[mi] = dut.gen; end   // GEN (12-14)
      end
      exp_oe_q = exp_oe; exp_o_q = exp_o; exp_run_q = exp_run; in_load_q = in_load;
    end
  end

  // ---- PEER 5: the SPI flash, mode 0 (tb_t0's, on BOARD pins: SCK 0, MOSI 1, CS 2, MISO 4) ----
  reg        sp_sck_prev, sp_cs_prev, sp_resp, sp_on = 1'b0;
  integer    sp_n, sp_k, cyc = 0;
  reg [7:0]  sp_cmd;
  reg [23:0] sp_id;
  localparam integer P_SCK = 0, P_MOSI = 1, P_CS = 2, P_MISO = 4;
  task spi_step;
    reg sck, cs, lead, trail;
    begin
      sck = line[P_SCK]; cs = line[P_CS];
      if (cs && !sp_cs_prev) peer_oe[P_MISO] = 1'b0;           // deselect: MISO released
      if (!cs && sp_cs_prev) begin sp_n = 0; sp_k = 0; sp_cmd = 8'h00; sp_resp = 1'b0; end
      lead  = !cs && (sck != sp_sck_prev) && (sp_sck_prev == 1'b0);   // CPOL 0: the rise
      trail = !cs && (sck != sp_sck_prev) && (sp_sck_prev != 1'b0);
      if (trail && sp_resp) begin                               // CPHA 0: shift on the trailing edge
        peer_oe[P_MISO] = 1'b1;
        peer_v[P_MISO] = (sp_k < 24) ? sp_id[23 - sp_k] : 1'b1;
        sp_k = sp_k + 1;
      end
      if (lead && sp_n < 8) begin                               // sample on the leading edge
        sp_cmd = {sp_cmd[6:0], line[P_MOSI]};
        sp_n = sp_n + 1;
        if (sp_n == 8) begin
          sp_resp = (sp_cmd == 8'h9F);
          $display("SPICMD %0d %02x", cyc, sp_cmd);
        end
      end
      sp_sck_prev = sck; sp_cs_prev = cs;
    end
  endtask
  // ---- PEER 13: the MB85RS64V SPI FRAM, mode 0 (SCK 0, MOSI 1, CS 2, MISO 4: PEER 5's pins) ----
  // From its datasheet (RAMXEED DS501-00015-6v1-E): opcode MSB first, sampled on the SCK rise,
  // SO changed on the fall; RDID 9F -> 04 7F 03 02; WREN 06 sets WEL; WRITE 02 + 2 address bytes
  // (13 bits) + data, only with WEL, WEL cleared at the CS rise that ends a WRITE / WRSR; READ 03
  // + 2 address bytes, data out from the next fall; addresses increment, 1FFFh wraps to 0000h;
  // SO released (high-Z) while CS is high. Power-on contents rf_mem[a] = a[7:0] ^ a[12:8] ^ 3C.
  // Prints RSEV <cyc> <CMD hh|W aaaa hh|R aaaa hh|WEL n|NOWEL> lines.
  reg        rf_sck_prev, rf_cs_prev, rf_wel, rf_out_on;
  integer    rf_n, rf_k, rf_ob;
  reg [7:0]  rf_cmd, rf_sh, rf_ob_byte;
  reg [12:0] rf_addr;
  reg [7:0]  rf_mem [0:8191];
  reg [31:0] rf_id;
  task rsfram_step;
    reg sck, cs, rise, fall;
    begin
      sck = line[P_SCK]; cs = line[P_CS];
      if (cs && !rf_cs_prev) begin                                  // deselect
        peer_oe[P_MISO] = 1'b0; rf_out_on = 1'b0;
        if (rf_cmd == 8'h02 || rf_cmd == 8'h01) begin rf_wel = 1'b0; $display("RSEV %0d WEL 0", cyc); end
      end
      if (!cs && rf_cs_prev) begin rf_n = 0; rf_k = 0; rf_cmd = 8'h00; rf_sh = 8'h00; end
      rise = !cs && sck && !rf_sck_prev;
      fall = !cs && !sck && rf_sck_prev;
      if (rise) begin                                               // sample SI
        rf_sh = {rf_sh[6:0], line[P_MOSI]}; rf_n = rf_n + 1;
        if (rf_n % 8 == 0) begin
          rf_k = rf_n / 8;                                          // bytes in
          if (rf_k == 1) begin
            rf_cmd = rf_sh;
            $display("RSEV %0d CMD %02x", cyc, rf_sh);
            if (rf_sh == 8'h06) begin rf_wel = 1'b1; $display("RSEV %0d WEL 1", cyc); end
            if (rf_sh == 8'h9F) begin rf_out_on = 1'b1; rf_ob = 0; end
          end else if ((rf_cmd == 8'h02 || rf_cmd == 8'h03) && rf_k == 2) rf_addr[12:8] = rf_sh[4:0];
          else if ((rf_cmd == 8'h02 || rf_cmd == 8'h03) && rf_k == 3) begin
            rf_addr[7:0] = rf_sh;
            if (rf_cmd == 8'h03) begin rf_out_on = 1'b1; rf_ob = 0; end
          end else if (rf_cmd == 8'h02 && rf_k >= 4) begin
            if (rf_wel) begin
              rf_mem[rf_addr] = rf_sh;
              $display("RSEV %0d W %04x %02x", cyc, rf_addr, rf_sh);
            end else $display("RSEV %0d NOWEL", cyc);
            rf_addr = rf_addr + 13'd1;
          end
        end
      end
      if (fall && rf_out_on) begin                                  // SO on the fall
        if (rf_ob % 8 == 0) begin
          if (rf_cmd == 8'h9F) begin
            if (rf_ob < 32) rf_ob_byte = rf_id[31 - rf_ob -: 8];
          end else begin
            rf_ob_byte = rf_mem[rf_addr];
            $display("RSEV %0d R %04x %02x", cyc, rf_addr, rf_ob_byte);
            rf_addr = rf_addr + 13'd1;
          end
        end
        peer_oe[P_MISO] = 1'b1;
        peer_v[P_MISO] = (rf_cmd == 8'h9F && rf_ob >= 32) ? rf_id[0] : rf_ob_byte[7 - (rf_ob % 8)];
        rf_ob = rf_ob + 1;
      end
      rf_sck_prev = sck; rf_cs_prev = cs;
    end
  endtask

  // ---- PEER 14: the W25Q128JV, mode 0, on PEER 5's BOARD pins (SCK 0, MOSI 1, CS 2, MISO 4) ----
  // From its datasheet (Winbond rev F, 8.1.2 + 7.1): 06 WREN sets WEL; 05 reads Status Register-1
  // (bit 0 BUSY, bit 1 WEL), repeatedly while CS is low; 20 + 3 address bytes erases the 4 KB
  // sector (to FF) at the CS rise after EXACTLY 4 bytes, only with WEL; 02 + 3 address bytes + data
  // programs (new = old AND data, the page address wrapping) at the CS rise, only with WEL; 03 +
  // 3 address bytes reads; 5A + 3 address bytes + a dummy byte reads the SFDP table ("SFDP" at 0);
  // 9F JEDEC ID EF 40 18. While BUSY every command but 05 is ignored. WEL clears at the end of an
  // erase / program. BUSY lasts +W25_TSE / +W25_TPP cycles (simulation: 50000 / 2000; the part's
  // max are 400 ms / 3 ms). Only the sector at +W25_SECT (default 7FF000) is modelled; it powers up
  // as wq_mem[a] = a[7:0] ^ 8'h5A (NOT erased); every other address reads FF and ignores programs.
  // Prints W25EV <cyc> <CMD hh|ERASE aaaaaa|PROG aaaaaa hh|R aaaaaa hh|SR hh|IGNORED hh|BUSYDONE>.
  reg        wq_sck_prev, wq_cs_prev, wq_wel, wq_out_on, wq_busy;
  integer    wq_n, wq_k, wq_ob, wq_tse, wq_tpp, wq_busy_left, wq_nprog;
  reg [7:0]  wq_cmd, wq_sh, wq_ob_byte, wq_sr;
  reg [23:0] wq_addr, wq_sect;
  reg [7:0]  wq_mem [0:4095];
  reg [7:0]  wq_pa [0:255];
  reg [7:0]  wq_pd [0:255];
  reg [7:0]  wq_sfdp [0:15];
  function [7:0] wq_rd(input [23:0] a);
    wq_rd = ((a & 24'hFFF000) == wq_sect) ? wq_mem[a[11:0]] : 8'hFF;
  endfunction
  task w25_step;
    reg sck, cs, rise, fall;
    integer q;
    begin
      sck = line[P_SCK]; cs = line[P_CS];
      if (wq_busy) begin
        wq_busy_left = wq_busy_left - 1;
        if (wq_busy_left <= 0) begin wq_busy = 1'b0; wq_wel = 1'b0; $display("W25EV %0d BUSYDONE", cyc); end
      end
      if (cs && !wq_cs_prev) begin                                  // CS rise: execute
        peer_oe[P_MISO] = 1'b0; wq_out_on = 1'b0;
        if (!wq_busy && wq_cmd == 8'h20 && wq_n == 32 && wq_wel) begin
          $display("W25EV %0d ERASE %06x", cyc, wq_addr);
          if ((wq_addr & 24'hFFF000) == wq_sect) for (q = 0; q < 4096; q = q + 1) wq_mem[q] = 8'hFF;
          wq_busy = 1'b1; wq_busy_left = wq_tse;
        end else if (!wq_busy && wq_cmd == 8'h02 && wq_nprog > 0 && wq_wel) begin
          for (q = 0; q < wq_nprog; q = q + 1) begin
            $display("W25EV %0d PROG %06x %02x", cyc, {wq_addr[23:8], wq_pa[q]}, wq_pd[q]);
            if (({wq_addr[23:8], 8'h00} & 24'hFFF000) == wq_sect)
              wq_mem[{wq_addr[11:8], wq_pa[q]}] = wq_mem[{wq_addr[11:8], wq_pa[q]}] & wq_pd[q];
          end
          wq_busy = 1'b1; wq_busy_left = wq_tpp;
        end else if (wq_cmd == 8'h02 || wq_cmd == 8'h20)
          $display("W25EV %0d IGNORED %02x (busy %0d wel %0d bits %0d)", cyc, wq_cmd, wq_busy, wq_wel, wq_n);
      end
      if (!cs && wq_cs_prev) begin wq_n = 0; wq_k = 0; wq_cmd = 8'h00; wq_sh = 8'h00; wq_nprog = 0; end
      rise = !cs && sck && !wq_sck_prev;
      fall = !cs && !sck && wq_sck_prev;
      if (rise) begin
        wq_sh = {wq_sh[6:0], line[P_MOSI]}; wq_n = wq_n + 1;
        if (wq_n % 8 == 0) begin
          wq_k = wq_n / 8;
          if (wq_k == 1) begin
            wq_cmd = wq_sh;
            $display("W25EV %0d CMD %02x", cyc, wq_sh);
            if (wq_busy && wq_sh != 8'h05) $display("W25EV %0d IGNORED %02x (busy)", cyc, wq_sh);
            else if (wq_sh == 8'h06) wq_wel = 1'b1;
            else if (wq_sh == 8'h05 || wq_sh == 8'h9F) begin wq_out_on = 1'b1; wq_ob = 0; end
          end else if (wq_k >= 2 && wq_k <= 4) begin
            wq_addr = {wq_addr[15:0], wq_sh};
            if (wq_k == 4 && wq_cmd == 8'h03 && !wq_busy) begin wq_out_on = 1'b1; wq_ob = 0; end
          end else if (wq_k == 5 && wq_cmd == 8'h5A && !wq_busy) begin wq_out_on = 1'b1; wq_ob = 0; end
          else if (wq_k >= 5 && wq_cmd == 8'h02 && wq_nprog < 256) begin
            wq_pa[wq_nprog] = wq_addr[7:0] + (wq_k - 5); wq_pd[wq_nprog] = wq_sh; wq_nprog = wq_nprog + 1;
          end
        end
      end
      if (fall && wq_out_on) begin
        if (wq_ob % 8 == 0) begin
          wq_sr = {6'd0, wq_wel, wq_busy};
          case (wq_cmd)
            8'h05: begin wq_ob_byte = wq_sr; $display("W25EV %0d SR %02x", cyc, wq_sr); end
            8'h9F: wq_ob_byte = (wq_ob < 8) ? 8'hEF : (wq_ob < 16) ? 8'h40 : 8'h18;
            8'h5A: begin wq_ob_byte = wq_sfdp[(wq_addr[3:0] + wq_ob / 8) & 15]; end
            default: begin
              wq_ob_byte = wq_rd(wq_addr + wq_ob / 8);
              $display("W25EV %0d R %06x %02x", cyc, wq_addr + wq_ob / 8, wq_ob_byte);
            end
          endcase
        end
        peer_oe[P_MISO] = 1'b1;
        peer_v[P_MISO] = wq_ob_byte[7 - (wq_ob % 8)];
        wq_ob = wq_ob + 1;
      end
      wq_sck_prev = sck; wq_cs_prev = cs;
    end
  endtask

  // ---- PEER 15: an NEC remote as a TSOP38238 sees it -- its OUTPUT on board pin 0: LOW during
  // a mark, HIGH otherwise (the module's pull-up). From +NECSTART (default 300000) cycles after the
  // release: one frame (leader 16 + 8 units, 32 bits LSB first, the stop), 562.5 us = 33750 cycles
  // a unit, address +NECADDR (default 00), command +NECCMD (default 45), complements right.
  integer    nec_u, nec_n, nec_start;
  reg [7:0]  nec_addr, nec_cmd;
  reg        nec_units [0:255];
  task nec_build;
    integer bi, k, ii;
    reg [7:0] by;
    begin
      nec_n = 0;
      for (k = 0; k < 16; k = k + 1) begin nec_units[nec_n] = 1'b1; nec_n = nec_n + 1; end
      for (k = 0; k < 8; k = k + 1) begin nec_units[nec_n] = 1'b0; nec_n = nec_n + 1; end
      for (bi = 0; bi < 4; bi = bi + 1) begin
        by = (bi == 0) ? nec_addr : (bi == 1) ? ~nec_addr : (bi == 2) ? nec_cmd : ~nec_cmd;
        for (k = 0; k < 8; k = k + 1) begin
          nec_units[nec_n] = 1'b1; nec_n = nec_n + 1;
          for (ii = 0; ii < (by[k] ? 3 : 1); ii = ii + 1) begin nec_units[nec_n] = 1'b0; nec_n = nec_n + 1; end
        end
      end
      nec_units[nec_n] = 1'b1; nec_n = nec_n + 1;
    end
  endtask
  task necrx_step;
    begin
      peer_oe[0] = 1'b1;
      nec_u = (cyc - nec_start) / 33750;
      peer_v[0] = !(cyc >= nec_start && nec_u < nec_n && nec_units[nec_u]);
    end
  endtask

  // ---- PEER 16: a UART SENDER (the Pico's uart_sender.py) on board pin 0, 8N1, LSB first, at
  // 115200 x (1 + +UARTERR per mille): byte k = (37 k + 5) & FF, +UARTN frames from +UARTSTART
  // (default 20000) cycles after the release, each followed by +UARTGAP idle bits. +UARTBADSTOP=f:
  // frame f's stop bit is 0 (a framing error). Bit edges at round(start + n x T_bit). (12-25) +UARTBAUD=<b>: T_bit
  // = PE_FPGA_CLK_HZ / b x (1 + err) (bench_progs.UartRx230: 230400, 260.4 cycles); absent: 521 x (1 + err), as before.
  integer    ua_n, ua_gap, ua_start, ua_err, ua_bad, ua_fr, ua_bit, ua_brk, ua_baud;
  real       ua_tb, ua_t;
  reg [7:0]  ua_b;
  task uart_step;
    begin
      peer_oe[0] = 1'b1;
      ua_t = cyc - ua_start;
      if (ua_t < 0) peer_v[0] = 1'b1;
      else begin
        ua_fr = $rtoi(ua_t / ((10 + ua_gap) * ua_tb));
        ua_bit = $rtoi((ua_t - ua_fr * (10 + ua_gap) * ua_tb) / ua_tb);
        ua_b = (37 * ua_fr + 5) & 8'hFF;
        if (ua_fr >= ua_n) peer_v[0] = 1'b1;
        else if (ua_bit == 0) peer_v[0] = 1'b0;
        else if (ua_bit <= 8) peer_v[0] = ua_b[ua_bit - 1];
        else if (ua_bit == 9) peer_v[0] = (ua_fr == ua_bad) ? 1'b0 : 1'b1;
        else peer_v[0] = 1'b1;
        // a BREAK (+UARTBREAK=f): frame f and the next one replaced by the line held LOW
        // (then a MARK of 3 bits before the next frame, as a real sender's break ends -- without
        // it the next start bit has no falling edge: 12-11 sim)
        if (ua_brk >= 0 && (ua_fr == ua_brk || (ua_fr == ua_brk + 1 && ua_bit < 10 + ua_gap - 3)))
          peer_v[0] = 1'b0;
      end
    end
  endtask

  // ---- PEER 17: THE CAN BUS -- the USB-CAN dongle (a CAN 2.0A transmitter), two SN65HVD230s, the
  // bus. The dongle sends +CANN frames of the wire bits in +CANBITS1 (+CANBITS2 for frame
  // +CANBADIDX: a corrupted one), each bit 120 x (1 + +CANERR/1000) cycles, frame f starting at
  // +CANSTART + f x 90 bits, recessive in the ACK slot (+CANACKBIT, the wire index). The bus is
  // dominant when either TXD is low, each through the transceiver's driver delay (+CANTD, default 6
  // cycles = 100 ns) and its receiver delay to RXD (+CANRD, 6). The chip's TXD = board pin 0 (its
  // pad, a 10k pull-up: +PULLUP=01), its RXD = board pin 1 (driven here).
  // At the ACK slot the dongle samples the bus at 75 % of its bit (its sample point): ACK seen if
  // dominant; the delimiter (the next bit) must be recessive at its sample point; the chip's
  // dominant on the bus must not begin before the slot's start. Prints, per frame:
  //   CANACK <frame> <ack 0|1> <our dominant start> <end> (cycles from the slot start; -1 none)
  //          <delimiter recessive 0|1> <early 0|1>
  reg        cn_w1 [0:255];
  reg        cn_w2 [0:255];
  integer    cn_nb1, cn_nb2, cn_n, cn_start, cn_err, cn_bad, cn_ackbit, cn_td, cn_rd, cn_has2;
  integer    cn_f, cn_k, cn_last_f, cn_dst, cn_den, cn_slot0;
  real       cn_tb, cn_t, cn_pos;
  reg        cn_ack, cn_delim, cn_early, cn_dtx, cn_dom;
  reg [63:0] cn_tx_sh, cn_bus_sh;
  reg [8*256-1:0] cn_file;
  // the dongle's TXD history (its own driver delay)
  reg [63:0] cn_dtx_sh;
  function cn_dtx_d(input integer k);
    cn_dtx_d = cn_dtx_sh[k];
  endfunction
  always @(negedge clk) cn_dtx_sh <= {cn_dtx_sh[62:0], cn_dtx};
  task can_step;
    integer frlen, nb;                 // (12-11: nb was a 1-bit reg -- the dongle never sent)
    begin
      frlen = 90;
      cn_t = cyc - cn_start;
      cn_dtx = 1'b1;
      cn_f = -1; cn_k = -1;
      if (cn_t >= 0) begin
        cn_f = $rtoi(cn_t / (frlen * cn_tb));
        cn_pos = cn_t - cn_f * frlen * cn_tb;
        cn_k = $rtoi(cn_pos / cn_tb);
        if (cn_f < cn_n) begin
          nb = (cn_f == cn_bad && cn_has2) ? cn_nb2 : cn_nb1;
          if (cn_k < nb && cn_k != cn_ackbit)
            cn_dtx = (cn_f == cn_bad && cn_has2) ? cn_w2[cn_k] : cn_w1[cn_k];
        end
      end
      // the bus: each TXD through its driver delay; RXD = the bus through the receiver delay
      cn_tx_sh = {cn_tx_sh[62:0], line[0] !== 1'b0};           // the chip's TXD (its pad)
      cn_dom = !cn_tx_sh[cn_td] || !cn_dtx_d(cn_td);
      cn_bus_sh = {cn_bus_sh[62:0], !cn_dom};
      peer_oe[1] = 1'b1; peer_v[1] = cn_bus_sh[cn_rd];
      // the dongle's view of frame cn_f's ACK slot and delimiter
      if (cn_f >= 0 && cn_f < cn_n) begin
        if (cn_f != cn_last_f) begin
          if (cn_last_f >= 0)
            $display("CANACK %0d %0d %0d %0d %0d %0d", cn_last_f, cn_ack, cn_dst, cn_den, cn_delim, cn_early);
          cn_last_f = cn_f; cn_ack = 1'b0; cn_delim = 1'b0; cn_early = 1'b0; cn_dst = -1; cn_den = -1;
        end
        cn_slot0 = $rtoi(cn_start + cn_f * frlen * cn_tb + cn_ackbit * cn_tb);
        // our dominant on the bus (the chip's TXD after its driver delay)
        if (!cn_tx_sh[cn_td]) begin
          if (cn_dst < 0) begin
            cn_dst = cyc - cn_slot0;
            if (cn_k < cn_ackbit) cn_early = 1'b1;
          end
          cn_den = cyc - cn_slot0;
        end
        if (cn_k == cn_ackbit && cn_pos - cn_k * cn_tb >= 0.75 * cn_tb && cn_pos - cn_k * cn_tb < 0.75 * cn_tb + 1.0)
          cn_ack = cn_dom;
        if (cn_k == cn_ackbit + 1 && cn_pos - cn_k * cn_tb >= 0.75 * cn_tb && cn_pos - cn_k * cn_tb < 0.75 * cn_tb + 1.0)
          cn_delim = !cn_dom;
      end else if (cn_f >= cn_n && cn_last_f >= 0) begin
        $display("CANACK %0d %0d %0d %0d %0d %0d", cn_last_f, cn_ack, cn_dst, cn_den, cn_delim, cn_early);
        cn_last_f = -2;
      end
    end
  endtask

  // ---- PEER 18: RS-485, two MAX3485s back to back. A: DI = board pin 0 (the chip's TX), DE (= /RE,
  // tied) = board pin 2; the bus = A's DI while A's DE is high, else idle (the modules' bias:
  // recessive 1). B listens: RO = the bus, +RSD cycles late (default 6 = 100 ns), on board pin 1.
  // Per message: RSDE <n> <DE rise -> first start edge, cycles> <DE fall - (last start edge + 10
  // bits), cycles>; RSERR <cycle> if DI moves while DE is low.
  integer    rs_d, rs_n, rs_rise, rs_lead, rs_last_start;
  reg        rs_de_p, rs_di_p, rs_in_msg, rs_seen;
  integer    rs_frame_end;
  reg [63:0] rs_bus_sh;
  task rs485_step;
    reg di, de;
    begin
      di = line[0] !== 1'b0; de = line[2] === 1'b1;
      if (de && !rs_de_p) begin rs_rise = cyc; rs_lead = -1; rs_in_msg = 1'b1; end
      if (rs_in_msg && di != rs_di_p && !di && cyc >= rs_frame_end) begin   // a START bit's edge
        if (rs_lead < 0) rs_lead = cyc - rs_rise;
        rs_last_start = cyc; rs_frame_end = cyc + 10 * 521 - 260;          // inside the frame until then
        rs_seen = 1'b1;
      end
      if (!de && rs_de_p && rs_in_msg) begin
        $display("RSDE %0d %0d %0d", rs_n, rs_lead, cyc - (rs_last_start + 10 * 521));
        rs_n = rs_n + 1; rs_in_msg = 1'b0;
      end
      if (rs_seen && run_armed && !de && di != rs_di_p) $display("RSERR %0d DI moved with DE low", cyc);
      rs_bus_sh = {rs_bus_sh[62:0], de ? di : 1'b1};
      peer_oe[1] = 1'b1; peer_v[1] = rs_bus_sh[rs_d];
      rs_de_p = de; rs_di_p = di;
    end
  endtask

  // ---- PEER 19: the TI INA233 (SBOS790A Table 6-4) on SCL board 0 / SDA board 1, address +I2CA
  // (default 40h): WRITE WORD = addr cmd lo hi PEC -- the PEC (CRC-8 07h over every byte from the
  // address) ACKed only if right (NACK otherwise: printed PECBAD); D4h (MFR_CALIBRATION) stored;
  // READ WORD = addr cmd Sr addr+R, then lo hi PEC (the PEC over addr, cmd, addr+R, lo, hi).
  // Registers: D4h (R/W, power-on 0001h), E0h TI_MFR_ID 5449h, 19h CAPABILITY B0h (byte), others 0.
  // Drives SDA low only. INAEV lines; VERDICT-LOW if the chip's uo_out[3] is ever pulled low.
  reg        in_scl_p, in_sda_p, in_rd;
  integer    in_st, in_n, in_k;
  reg [7:0]  in_sh, in_out, in_cmd, in_crc, in_lo, in_hi, in_rcrc;
  reg [15:0] in_cal, in_word;
  reg [7:0]  in_rb [0:2];
  reg        in_vlow = 1'b0;
  function [7:0] in_crc8(input [7:0] c, input [7:0] b);
    integer q; reg [7:0] r;
    begin
      r = c ^ b;
      for (q = 0; q < 8; q = q + 1) r = r[7] ? ((r << 1) ^ 8'h07) : (r << 1);
      in_crc8 = r;
    end
  endfunction
  task ina_step;
    reg scl, sda;
    begin
      scl = (line[I_SCL] !== 1'b0); sda = (line[I_SDA] !== 1'b0);
      if (scl && in_scl_p && in_sda_p && !sda) begin                 // START / Sr
        $display("INAEV %0d %0s", cyc, in_st == 0 ? "S" : "Sr");
        if (in_st == 0) in_crc = 8'h00;
        in_st = 1; in_n = 0; in_sh = 8'h00; peer_oe[I_SDA] = 1'b0;
      end else if (scl && in_scl_p && !in_sda_p && sda) begin        // STOP
        in_st = 0; peer_oe[I_SDA] = 1'b0;
        $display("INAEV %0d P", cyc);
      end else if (scl && !in_scl_p) begin
        if (in_st == 1 || in_st == 3) begin in_sh = {in_sh[6:0], sda}; in_n = in_n + 1; end
        else if (in_st == 6) begin
          if (sda) begin in_st = 8; $display("INAEV %0d NACK", cyc); end else in_st = 7;
        end
      end else if (!scl && in_scl_p) begin
        if (in_st == 1 && in_n == 8) begin                           // the address byte
          in_rd = in_sh[0];
          if (in_sh[7:1] == ic_a7[6:0]) begin
            in_crc = in_crc8(in_crc, in_sh);
            peer_oe[I_SDA] = 1'b1; peer_v[I_SDA] = 1'b0; in_st = 2;
          end else in_st = 8;
        end else if (in_st == 3 && in_n == 8) begin                  // a written byte
          if (in_k == 0) begin in_cmd = in_sh; in_crc = in_crc8(in_crc, in_sh); end
          else if (in_k == 1) begin in_lo = in_sh; in_crc = in_crc8(in_crc, in_sh); end
          else if (in_k == 2) begin in_hi = in_sh; in_crc = in_crc8(in_crc, in_sh); end
          in_k = in_k + 1;
          if (in_k == 4) begin                                       // the PEC
            if (in_sh == in_crc) begin
              if (in_cmd == 8'hD4) in_cal = {in_hi, in_lo};
              $display("INAEV %0d W %02x %02x%02x PECOK", cyc, in_cmd, in_hi, in_lo);
              peer_oe[I_SDA] = 1'b1; peer_v[I_SDA] = 1'b0; in_st = 4;
            end else begin
              $display("INAEV %0d W %02x PECBAD got %02x want %02x", cyc, in_cmd, in_sh, in_crc);
              in_st = 8;                                             // NACK the PEC
            end
          end else begin peer_oe[I_SDA] = 1'b1; peer_v[I_SDA] = 1'b0; in_st = 4; end
        end else if (in_st == 2 || in_st == 4) begin                 // the end of our ACK
          peer_oe[I_SDA] = 1'b0;
          if (in_st == 2 && in_rd) begin
            in_word = (in_cmd == 8'hD4) ? in_cal : (in_cmd == 8'hE0) ? 16'h5449 :
                      (in_cmd == 8'h19) ? 16'h00B0 : 16'h0000;
            in_rb[0] = in_word[7:0]; in_rb[1] = in_word[15:8];
            in_rb[2] = in_crc8(in_crc8(in_crc, in_rb[0]), in_rb[1]);
            $display("INAEV %0d R %02x %04x PEC %02x", cyc, in_cmd, in_word, in_rb[2]);
            in_k = 0; in_out = in_rb[0];
            peer_oe[I_SDA] = !in_out[7]; peer_v[I_SDA] = 1'b0; in_n = 1; in_st = 5;
          end else begin
            if (in_st == 2) in_k = 0;
            in_st = 3; in_n = 0; in_sh = 8'h00;
          end
        end else if (in_st == 5) begin
          if (in_n < 8) begin peer_oe[I_SDA] = !in_out[7 - in_n]; peer_v[I_SDA] = 1'b0; in_n = in_n + 1; end
          else begin peer_oe[I_SDA] = 1'b0; in_st = 6; end
        end else if (in_st == 7) begin                               // after the master's ACK
          in_k = in_k + 1;
          in_out = (in_k < 3) ? in_rb[in_k] : 8'hFF;
          peer_oe[I_SDA] = !in_out[7]; peer_v[I_SDA] = 1'b0; in_n = 1; in_st = 5;
        end
      end
      in_scl_p = scl; in_sda_p = sda;
      if (dut.chip.uo_out[3] === 1'b0 && run_armed) begin
        if (!in_vlow) $display("VERDICT-LOW %0d", cyc);
        in_vlow = 1'b1;
      end
    end
  endtask

  // ---- PEER 20: an SPI MASTER (the Pico), mode 0 at +SPIMHZ (default 500 kHz), waiting for READY
  // (board pin 6) to rise, then transaction k (2 bytes, CS low around them) at READY + +SPID0 +
  // k x +SPIPER cycles (defaults 60000 / 120000), +SPIN transactions (6): SCK board 2, MOSI board
  // 3, CS board 4 (driven here), MISO board 5 (read at each SCK rise). MOSI k = 30+k, C0+k.
  // Prints SPIM <k> <miso0> <miso1> <mosi0> <mosi1>.
  integer    sm_t0, sm_k, sm_n, sm_d0, sm_per, sm_half, sm_ph, sm_b, sm_mode;
  reg        sm_ready_p, sm_go;
  reg [15:0] sm_out, sm_in;
  task spim_step;
    integer t, inb;
    begin
      peer_oe[2] = 1'b1; peer_oe[3] = (peer != 24); peer_oe[4] = 1'b1;   // PEER 24: board 3 is its UART
      // (12-23) CPOL = sm_mode >= 2: SCK idles at CPOL (before, between and after the frames)
      if (!sm_go) begin
        peer_v[2] = (sm_mode >= 2); peer_v[4] = 1'b1; peer_v[3] = 1'b0;
        if (line[6] === 1'b1 && !sm_ready_p) begin sm_go = 1'b1; sm_t0 = cyc; sm_k = 0;
          if (poplog) $display("SPIM-GO rt %0d", dut.rt); end
        sm_ready_p = (line[6] === 1'b1);
      end else if (sm_k < sm_n) begin
        t = cyc - (sm_t0 + sm_d0 + sm_k * sm_per);
        // CS falls at t = 0; 16 bits of 2 half-periods each from t = 4 half-periods; CS rises after
        if (t < 0) begin peer_v[4] = 1'b1; peer_v[2] = (sm_mode >= 2); end
        else begin
          sm_ph = t / sm_half;
          // bit 15 on MOSI AT the CS fall: the target samples its first MOSI bit d after CS falls
          // (pe_proto.SPITarget, CPHA 0), so a master presents it before CS falls (12-11 sim)
          if (t == 0) begin sm_out = {8'h30 + sm_k[7:0], 8'hC0 + sm_k[7:0]}; sm_in = 16'h0;
                            if (sm_mode % 2 == 0) peer_v[3] = sm_out[15]; end   // CPHA 1 (modes 1, 3): bit 15 at the first edge
          peer_v[4] = (sm_ph >= 4 + 32 + 2);
          sm_b = (sm_ph - 4) / 2;
          if (sm_ph >= 4 && sm_ph < 4 + 32) begin
            peer_v[3] = sm_out[15 - sm_b];
            // mode 0: low then high (MOSI set at the fall / CS, sampled at the rise); mode 1 (12-20): high
            // then low (MOSI set at the rise, sampled at the fall). Both: the master samples MISO at the
            // START of the bit's second half (mode 0 the rise, mode 1 the fall) -- the line below.
            // (12-23) modes 2 / 3 are modes 1 / 0's levels inverted: SCK is high in the bit's FIRST half
            // when CPOL ^ CPHA (modes 1, 2), else in its second half (modes 0, 3); the sample stays mid-bit
            peer_v[2] = ((sm_ph - 4) % 2 == (((sm_mode >= 2) != (sm_mode % 2 == 1)) ? 0 : 1));
            if ((sm_ph - 4) % 2 == 1 && t % sm_half == 0) sm_in[15 - sm_b] = line[5];
          end else peer_v[2] = (sm_mode >= 2);
          if (sm_ph == 4 + 32 + 4 && t % sm_half == 0) begin
            $display("SPIM %0d %02x %02x %02x %02x", sm_k, sm_in[15:8], sm_in[7:0], sm_out[15:8], sm_out[7:0]);
            sm_k = sm_k + 1;
          end
        end
      end else begin peer_v[4] = 1'b1; peer_v[2] = (sm_mode >= 2); end
    end
  endtask

  // ---- PEER 24 (12-23): THE B3B BENCH PEER's UART sender on board 3 (PEER 20's trigger + +B3USTART)
  integer    bu_n, bu_gap, bu_start, bu_fr, bu_bit, bu_t;
  reg [7:0]  bu_b;
  task b3bu_step;
    begin
      peer_oe[3] = 1'b1;
      bu_t = sm_go ? cyc - (sm_t0 + bu_start) : -1;
      if (bu_t < 0) peer_v[3] = 1'b1;
      else begin
        bu_fr = bu_t / ((10 + bu_gap) * 521);
        bu_bit = (bu_t - bu_fr * (10 + bu_gap) * 521) / 521;
        bu_b = 8'h20 + (37 * bu_fr + 5) % 95;
        if (bu_fr >= bu_n) peer_v[3] = 1'b1;
        else if (bu_bit == 0) peer_v[3] = 1'b0;
        else if (bu_bit <= 8) peer_v[3] = bu_b[bu_bit - 1];
        else peer_v[3] = 1'b1;
      end
    end
  endtask

  // ---- PEER 30 (12-25): THE PS/2 DEVICE -- tb_t0's PEER 3 (test/tb_t0.v ps2_frames) on BOARD pins: CLK = board 0,
  // DATA = board 1; uio_oe_tb / uio_drv[4] / [5] -> peer_oe / peer_v[PS_CLK] / [PS_DAT] (it only ever drives 0:
  // open-drain, the line's +PULLUP otherwise). Its own process, on negedges, counted by `cyc`, as tb_t0's.
  // Added to it: +PSREP repeats of the list, +PSSKIP (the first frame cut), +PSSTOPBAD (a stop bit 0),
  // +PSIDLE (the idle after a frame, in half periods; tb_t0's 4 is the default).
  localparam integer PS_CLK = 0, PS_DAT = 1;
  reg [7:0] ps_byte [0:7];
  integer   ps_n, ps_h, ps_bad, ps_rep, ps_skip, ps_idle, ps_stopbad;
  task ps2_frames;
    integer r, f, b, t0, fi;
    reg [10:0] fr;
    begin
      fi = 0;
      for (r = 0; r < ps_rep; r = r + 1)
        for (f = 0; f < ps_n; f = f + 1) begin
          fr = {(f == ps_stopbad) ? 1'b0 : 1'b1, ~(^ps_byte[f]) ^ (f == ps_bad), ps_byte[f], 1'b0};
          $display("PS2TX %0d %0d %0d %0d", cyc, ps_byte[f], f == ps_bad, f == ps_stopbad);
          for (b = (fi == 0) ? ps_skip : 0; b < 11; b = b + 1) begin
            // DATA changes in the middle of CLK high, then CLK low for a half period
            peer_oe[PS_DAT] = ~fr[b]; peer_v[PS_DAT] = 1'b0;
            t0 = cyc; while (cyc < t0 + ps_h / 2) @(negedge clk);
            peer_oe[PS_CLK] = 1'b1; peer_v[PS_CLK] = 1'b0;            // CLK falls: the host samples
            t0 = cyc; while (cyc < t0 + ps_h) @(negedge clk);
            peer_oe[PS_CLK] = 1'b0;                                    // CLK released (rises)
            t0 = cyc; while (cyc < t0 + ps_h / 2) @(negedge clk);
          end
          peer_oe[PS_DAT] = 1'b0;                                      // DATA released: idle
          t0 = cyc; while (cyc < t0 + ps_idle * ps_h) @(negedge clk);
          fi = fi + 1;
        end
    end
  endtask
  initial begin : ps2_proc
    wait (sp_on);
    if (peer == 30) begin
      repeat (200) @(negedge clk);
      ps2_frames;
    end
  end

  // ---- PEER 21: USB pins -- drives D+ (board 0) / D- (board 1) through J, K, SE0 every 2,000 cycles
  // whenever the chip is not driving them, and checks the chip's uio_in[3] / [2] == the pads then
  integer    us_chk = 0, us_bad = 0;
  task usbpins_step;
    reg [1:0] st;
    begin
      // the check first (the lines as they settled), then the next cycle's drive
      // (not while the glue's loader still drives uio_in: the first cycles after the release)
      if (run_armed && !dut.loading && !dut.chip.uio_oe[3] && !dut.chip.uio_oe[2] && pad_oe[0] !== 1'b1) begin
        us_chk = us_chk + 1;
        if (dut.chip.uio_in[3] !== line[0] || dut.chip.uio_in[2] !== line[1]) begin
          us_bad = us_bad + 1;
          if (us_bad <= 6) $display("USBMIS cyc %0d uio_in[3:2] %b%b line[0:1] %b%b oe %b%b rst %b pad_oe %b",
                                    cyc, dut.chip.uio_in[3], dut.chip.uio_in[2], line[0], line[1],
                                    dut.chip.uio_oe[3], dut.chip.uio_oe[2], dut.chip.rst_n, pad_oe);
        end
      end
      st = (cyc / 2000) % 3;                                    // J (D- high), K (D+ high), SE0
      peer_oe[0] = !pad_oe[0]; peer_oe[1] = !pad_oe[1];
      peer_v[0] = (st == 1); peer_v[1] = (st == 0);
    end
  endtask

  // ---- PEER 22: THE WINDOW PEER (the Pico) -- per falling edge of A (board pin 0) it drops B (board
  // pin 4) the next +WINDLYS delay later (cycles at the board pins; <= 0 = no B this pass) and
  // releases B when A rises. Prints WINP <pass> <A fall> <delay>.
  reg [31:0] wp_d [0:255];
  integer    wp_n, wp_k, wp_t, wp_cur;
  reg        wp_a_p;
  reg [8*256-1:0] wp_file;
  task window_step;
    reg a;
    begin
      a = line[0];
      peer_oe[4] = 1'b1;
      if (!a && wp_a_p === 1'b1) begin                         // A falls: a pass
        wp_cur = (wp_k < wp_n) ? wp_d[wp_k] : 0;
        wp_t = cyc;
        $display("WINP %0d %0d %0d", wp_k, cyc, wp_cur);
        wp_k = wp_k + 1;
      end
      if (a) peer_v[4] = 1'b1;
      else if (wp_cur > 0 && cyc - wp_t >= wp_cur) peer_v[4] = 1'b0;
      wp_a_p = a;
    end
  endtask

  // ---- PEER 4: the MDIO PHY (tb_t0's, on BOARD pins: MDC 0, MDIO 3) ----
  // tb_t0's mdio_step with its pins renamed: uo_out[1] -> line[M_MDC], uio_in[2] -> line[M_MDIO],
  // uio_oe_tb[2] / uio_drv[2] -> peer_oe / peer_v[M_MDIO]. Nothing else changed.
  localparam integer M_MDC = 0, M_MDIO = 3;
  reg        md_prev;
  integer    md_ones, md_n, md_resp, md_phy;
  reg [31:0] md_sh;
  reg [15:0] md_reg2, md_reg16, md_out, md_reg30, md_lan_id2;
  reg [1:0]  md_op;
  reg [4:0]  md_pa, md_ra;
  task mdio_step;
    reg b;
    begin
      if (line[M_MDC] & ~md_prev) begin
        b = line[M_MDIO];
        if (md_resp >= 0) begin                       // a read: drive at this rise
          md_resp = md_resp + 1;
          if (md_resp == 1) begin peer_oe[M_MDIO] = 1'b1; peer_v[M_MDIO] = 1'b0; end   // TA bit 2
          else if (md_resp <= 17) peer_v[M_MDIO] = md_out[17 - md_resp];
          else begin peer_oe[M_MDIO] = 1'b0; md_resp = -1; md_ones = 0; end
        end else if (md_n < 0) begin                  // preamble / idle
          if (!b && md_ones >= 32) begin md_n = 1; md_sh = 32'h0; end
          md_ones = b ? md_ones + 1 : 0;
        end else begin
          md_sh = {md_sh[30:0], b};
          md_n = md_n + 1;
          if (md_n == 14) begin                      // ST(2nd) OP PHYAD REGAD in
            md_op = md_sh[11:10]; md_pa = md_sh[9:5]; md_ra = md_sh[4:0];
            if (md_op == 2'b10 && md_pa == md_phy[4:0]) begin
              if (peer == 12)                           // the LAN8720A's registers
                md_out = (md_ra == 5'd2) ? 16'h0007 : (md_ra == 5'd3) ? md_lan_id2 :
                         (md_ra == 5'd30) ? md_reg30 : 16'h0000;
              else
                md_out = (md_ra == 5'd2) ? md_reg2 : (md_ra == 5'd16) ? md_reg16 : 16'hFFFF;
              $display("MDIO %0d R %0d %0d %04x", cyc, md_pa, md_ra, md_out);
              md_resp = 0; md_n = -1;
            end else if (md_op != 2'b01 || md_pa != md_phy[4:0]) begin
              md_n = -1; md_ones = 0;                // not ours: wait for a preamble
            end
          end else if (md_n == 32) begin              // a write: TA (2) + 16 data bits in
            if (peer != 12 && md_ra == 5'd16) md_reg16 = md_sh[15:0];
            if (peer == 12 && md_ra == 5'd30) md_reg30 = md_sh[15:0] & 16'h00FE;   // bits 7:1 R/W
            $display("MDIO %0d W %0d %0d %04x", cyc, md_pa, md_ra, md_sh[15:0]);
            md_n = -1; md_ones = 0;
          end
        end
      end
      md_prev = line[M_MDC];
    end
  endtask

  // ---- PEER 1 (12-25): the SWD target (tb_t0's swd_step, test/tb_t0.v:139-226, on BOARD pins: SWCLK 6,
  // SWDIO 3) -- its pins renamed: uo_out[1] -> line[S_CLK], uio_in[2] -> line[S_DIO], uio_oe_tb[2] /
  // uio_drv[2] -> peer_oe / peer_v[S_DIO]. Nothing else changed: line reset (>= 50 ones), E79Eh after one,
  // a second line reset, a request; a DP read of address 0 answered ACK OK + DPIDR + parity, each bit
  // changed AT the SWCLK rise (+TDLY cycles later), SWDIO released after; anything else locks it out
  // until the next line reset. AB21's 4.7k pull-up (PULL bit 3) is the released level.
  localparam integer S_CLK = 6, S_DIO = 3;
  reg        sw_prev, sw_mode, sw_ready, sw_seen0, sw_badpar;
  integer    sw_ones, sw_cap, sw_reqn, sw_resp, sw_tdly, sw_pend_at, sw_fv;
  reg [15:0] sw_sh;
  reg [7:0]  sw_req;
  reg [31:0] sw_id;
  reg        sw_pend_oe, sw_pend_v, sw_b;
  integer    sw_ow;
  task swd_drive;               // schedule the target's SWDIO, TDLY cycles from now
    input oe, v;
    begin
      sw_pend_oe = oe; sw_pend_v = v; sw_pend_at = cyc + sw_tdly;
    end
  endtask
  task swd_step;
    reg rise;
    begin
      if (sw_pend_at >= 0 && cyc >= sw_pend_at) begin
        peer_oe[S_DIO] = sw_pend_oe; peer_v[S_DIO] = sw_pend_v; sw_pend_at = -1;
      end
      rise = line[S_CLK] & ~sw_prev;
      sw_prev = line[S_CLK];
      if (rise) begin
        if (sw_resp >= 0) begin
          sw_resp = sw_resp + 1;
          if (sw_resp == 1)       swd_drive(1'b1, 1'b1);           // ACK[0] (OK = 001)
          else if (sw_resp <= 3)  swd_drive(1'b1, 1'b0);           // ACK[1], ACK[2]
          else if (sw_resp <= 35) swd_drive(1'b1, sw_id[sw_resp - 4]);
          else if (sw_resp == 36) swd_drive(1'b1, (^sw_id) ^ sw_badpar);
          else begin
            swd_drive(1'b0, 1'b1);                                  // turnaround: release
            sw_resp = -1;
          end
        end else begin
          sw_b = line[S_DIO];
          sw_ow = sw_ones;
          sw_ones = sw_b ? sw_ones + 1 : 0;
          if (sw_cap > 0) begin
            sw_sh = {sw_b, sw_sh[15:1]};
            sw_cap = sw_cap + 1;
            if (sw_cap == 17) begin
              if (sw_sh == 16'hE79E) begin
                sw_mode = 1'b1;
                $display("SWDSW %0d", cyc);
              end
              sw_cap = 0;
            end
          end else if (sw_ow >= 50 && !sw_b) begin
            sw_sh = {sw_b, sw_sh[15:1]};
            sw_cap = 2;
          end
          if (sw_ones == 50) begin
            $display("SWDLR %0d", cyc);
            sw_reqn = -1; sw_seen0 = 1'b0;
            if (sw_mode) sw_ready = 1'b1;
          end
          if (sw_ready && sw_ones < 50) begin
            if (sw_reqn < 0) begin
              if (!sw_b) sw_seen0 = 1'b1;
              else if (sw_seen0) begin
                sw_req = 8'h01; sw_reqn = 1;
              end
            end else begin
              sw_req[sw_reqn] = sw_b;
              sw_reqn = sw_reqn + 1;
              if (sw_reqn == 8) begin
                sw_reqn = -1; sw_seen0 = 1'b0;
                if (sw_req[0] && !sw_req[6] && sw_req[7]
                    && (sw_req[5] == (sw_req[1] ^ sw_req[2] ^ sw_req[3] ^ sw_req[4]))) begin
                  $display("SWDREQ %0d %02x 1", cyc, sw_req);
                  if (sw_req[2] && !sw_req[1] && !sw_req[3] && !sw_req[4]) begin
                    sw_resp = 0;
                    $display("SWDRESP %0d", cyc);
                  end else
                    sw_ready = 1'b0;
                end else begin
                  $display("SWDREQ %0d %02x 0", cyc, sw_req);
                  sw_ready = 1'b0;                 // protocol error: lock out
                end
              end
            end
          end
        end
      end
    end
  endtask

  // ---- PEER 2 (12-25): the JTAG TAP (tb_t0's jtag_step, test/tb_t0.v:228-294, on BOARD pins: TCK 2,
  // TMS 4, TDI 6, TDO 5) -- its pins renamed: uo_out[1] / [2] / [3] -> line[J_TCK] / [J_TMS] / [J_TDI],
  // uio_oe_tb[0] / uio_drv[0] -> peer_oe / peer_v[J_TDO]. Nothing else changed: the 16-state controller,
  // TMS / TDI sampled on TCK rising, TDO changed on TCK falling, driven only in Shift-DR / Shift-IR;
  // Test-Logic-Reset selects IDCODE (+BYPASS=1: BYPASS, a 1-bit register capturing 0).
  localparam integer J_TCK = 2, J_TMS = 4, J_TDI = 6, J_TDO = 5;
  localparam [3:0] J_TLR = 0, J_RTI = 1, J_SDR = 2, J_CDR = 3, J_SHDR = 4, J_E1DR = 5,
                   J_PDR = 6, J_E2DR = 7, J_UDR = 8, J_SIR = 9, J_CIR = 10, J_SHIR = 11,
                   J_E1IR = 12, J_PIR = 13, J_E2IR = 14, J_UIR = 15;
  reg [3:0]  jt_st;
  reg        jt_prev, jt_tms, jt_tdi;
  reg [31:0] jt_dr, jt_id;
  reg [3:0]  jt_ir, jt_irsh;
  integer    jt_bypass;
  function [3:0] jt_next;
    input [3:0] s;
    input tms;
    case (s)
      J_TLR:  jt_next = tms ? J_TLR  : J_RTI;
      J_RTI:  jt_next = tms ? J_SDR  : J_RTI;
      J_SDR:  jt_next = tms ? J_SIR  : J_CDR;
      J_CDR:  jt_next = tms ? J_E1DR : J_SHDR;
      J_SHDR: jt_next = tms ? J_E1DR : J_SHDR;
      J_E1DR: jt_next = tms ? J_UDR  : J_PDR;
      J_PDR:  jt_next = tms ? J_E2DR : J_PDR;
      J_E2DR: jt_next = tms ? J_UDR  : J_SHDR;
      J_UDR:  jt_next = tms ? J_SDR  : J_RTI;
      J_SIR:  jt_next = tms ? J_TLR  : J_CIR;
      J_CIR:  jt_next = tms ? J_E1IR : J_SHIR;
      J_SHIR: jt_next = tms ? J_E1IR : J_SHIR;
      J_E1IR: jt_next = tms ? J_UIR  : J_PIR;
      J_PIR:  jt_next = tms ? J_E2IR : J_PIR;
      J_E2IR: jt_next = tms ? J_UIR  : J_SHIR;
      default: jt_next = tms ? J_SDR : J_RTI;     // J_UIR
    endcase
  endfunction
  localparam [3:0] IR_IDCODE = 4'b1110, IR_BYPASS = 4'b1111;
  task jtag_step;
    reg rise, fall;
    begin
      rise = line[J_TCK] & ~jt_prev;
      fall = ~line[J_TCK] & jt_prev;
      jt_prev = line[J_TCK];
      if (rise) begin
        jt_tms = line[J_TMS]; jt_tdi = line[J_TDI];
        case (jt_st)
          J_CDR: begin
            jt_dr = (jt_ir == IR_IDCODE) ? jt_id : 32'h0;
            $display("JTAGCAP %0d %0d", cyc, jt_ir == IR_IDCODE);
          end
          J_SHDR: jt_dr = (jt_ir == IR_IDCODE) ? {jt_tdi, jt_dr[31:1]} : {31'h0, jt_tdi};
          J_CIR:  jt_irsh = 4'b0001;
          J_SHIR: jt_irsh = {jt_tdi, jt_irsh[3:1]};
          J_UIR:  jt_ir = jt_irsh;
          default: ;
        endcase
        jt_st = jt_next(jt_st, jt_tms);
        if (jt_st == J_TLR) jt_ir = jt_bypass ? IR_BYPASS : IR_IDCODE;
      end
      if (fall) begin
        if (jt_st == J_SHDR) begin
          peer_oe[J_TDO] = 1'b1; peer_v[J_TDO] = jt_dr[0];
        end else if (jt_st == J_SHIR) begin
          peer_oe[J_TDO] = 1'b1; peer_v[J_TDO] = jt_irsh[0];
        end else
          peer_oe[J_TDO] = 1'b0;
      end
    end
  endtask

  // ---- PEER 6: the I2C target (tb_t0's, open-drain on BOARD pins: SCL 0, SDA 1) ----
  // tb_t0's i2c_step with its pins renamed: uio_in[1] / [2] -> line[I_SCL] / [I_SDA],
  // uio_oe_tb / uio_drv -> peer_oe / peer_v (it only ever drives 0). Nothing else changed.
  integer    I_SCL = 0, I_SDA = 1;                        // PEER 31 moves them (5, 3); every other peer: 0, 1
  reg        ic_scl_p, ic_sda_p, ic_rd, ic_addr_ok;
  integer    ic_st, ic_n, ic_str, ic_hold, ic_ptr, ic_a7;
  reg [7:0]  ic_sh, ic_out;
  reg [7:0]  ic_mem [0:255];
  task i2c_step;
    reg scl, sda;
    begin
      scl = (line[I_SCL] !== 1'b0); sda = (line[I_SDA] !== 1'b0);
      if (ic_hold > 0) begin                      // clock stretch in progress
        ic_hold = ic_hold - 1;
        if (ic_hold == 0) peer_oe[I_SCL] = 1'b0;
      end
      if (scl && ic_scl_p && ic_sda_p && !sda) begin           // START (or repeated)
        ic_st = 1; ic_n = 0; ic_sh = 8'h00; peer_oe[I_SDA] = 1'b0;
        $display("I2CEV %0d S", cyc);
      end else if (scl && ic_scl_p && !ic_sda_p && sda) begin  // STOP
        ic_st = 0; peer_oe[I_SDA] = 1'b0;
        $display("I2CEV %0d P", cyc);
      end else if (scl && !ic_scl_p) begin                     // SCL rising: sample
        if (ic_st == 1 || ic_st == 3) begin
          ic_sh = {ic_sh[6:0], sda}; ic_n = ic_n + 1;
        end else if (ic_st == 6) begin
          if (sda) begin ic_st = 0; $display("I2CEV %0d NACK", cyc); end
          else ic_st = 7;                                       // ACK: next byte
        end
      end else if (!scl && ic_scl_p) begin                     // SCL falling: drive
        if (ic_st == 1 && ic_n == 8) begin
          ic_addr_ok = (ic_sh[7:1] == ic_a7[6:0]); ic_rd = ic_sh[0];
          $display("I2CEV %0d ADDR %02x", cyc, ic_sh);
          if (ic_addr_ok) begin peer_oe[I_SDA] = 1'b1; peer_v[I_SDA] = 1'b0; ic_st = 2; end
          else ic_st = 0;
        end else if (ic_st == 3 && ic_n == 8) begin
          $display("I2CEV %0d W %02x", cyc, ic_sh);
          if (ic_ptr < 0) ic_ptr = ic_sh; else begin ic_mem[ic_ptr] = ic_sh; ic_ptr = (ic_ptr + 1) % 256; end
          peer_oe[I_SDA] = 1'b1; peer_v[I_SDA] = 1'b0; ic_st = 4;
        end else if (ic_st == 2 || ic_st == 4) begin            // end of our ACK clock
          peer_oe[I_SDA] = 1'b0;
          if (ic_str > 0) begin peer_oe[I_SCL] = 1'b1; peer_v[I_SCL] = 1'b0; ic_hold = ic_str; end
          if (ic_st == 2 && ic_rd) begin
            ic_st = 5; ic_n = 0; ic_out = ic_mem[ic_ptr];
            $display("I2CEV %0d R %02x", cyc, ic_out);
            ic_ptr = (ic_ptr + 1) % 256;
            peer_oe[I_SDA] = !ic_out[7]; peer_v[I_SDA] = 1'b0; ic_n = 1;
          end else begin
            if (ic_st == 2) ic_ptr = -1;                        // a write: the pointer next
            ic_st = 3; ic_n = 0; ic_sh = 8'h00;
          end
        end else if (ic_st == 5) begin
          if (ic_n < 8) begin peer_oe[I_SDA] = !ic_out[7 - ic_n]; peer_v[I_SDA] = 1'b0; ic_n = ic_n + 1; end
          else begin peer_oe[I_SDA] = 1'b0; ic_st = 6; end      // release for the master's ACK
        end else if (ic_st == 7) begin                          // after the master's ACK
          ic_out = ic_mem[ic_ptr];
          $display("I2CEV %0d R %02x", cyc, ic_out);
          ic_ptr = (ic_ptr + 1) % 256;
          peer_oe[I_SDA] = !ic_out[7]; peer_v[I_SDA] = 1'b0; ic_n = 1; ic_st = 5;
        end
      end
      ic_scl_p = scl; ic_sda_p = sda;
    end
  endtask

  // ---- PEER 11: the MB85RC256V I2C FRAM (SCL board 0, SDA board 1), from its datasheet ----
  // (Fujitsu MB85RC256V DS501-00017: device code 1010, A2..A0 = +I2CA's low 3 bits (default
  // 0x50); a WRITE's first two data bytes are the memory address, high byte first, bit 15
  // ignored (32 KB); then each byte is written at once (no write cycle time) and the address
  // increments, 7FFFh wrapping to 0000h; a READ sends mem[addr++] until the master NACKs; a
  // repeated START keeps the address (random read). Only its own device code is ACKed.)
  // The memory powers up as fr_mem[a] = a[7:0] ^ a[14:8] ^ 8'h96 -- NOT the bytes a run writes,
  // so a read-back equal to them is the write's. Prints FRAMEV <cyc> <S|P|Sr|ADDR hh|W aaaa hh|
  // R aaaa hh|NACK|NOACK hh> lines. Drives SDA low only (open drain), never SCL (no stretch).
  reg        fr_scl_p, fr_sda_p, fr_rd;
  integer    fr_st, fr_n, fr_nab;
  reg [7:0]  fr_sh, fr_out;
  reg [14:0] fr_addr;
  reg [7:0]  fr_mem [0:32767];
  task fram_step;
    reg scl, sda;
    begin
      scl = (line[I_SCL] !== 1'b0); sda = (line[I_SDA] !== 1'b0);
      if (scl && fr_scl_p && fr_sda_p && !sda) begin             // START or repeated START
        $display("FRAMEV %0d %0s", cyc, fr_st == 0 ? "S" : "Sr");
        fr_st = 1; fr_n = 0; fr_sh = 8'h00; peer_oe[I_SDA] = 1'b0;
      end else if (scl && fr_scl_p && !fr_sda_p && sda) begin    // STOP
        fr_st = 0; peer_oe[I_SDA] = 1'b0;
        $display("FRAMEV %0d P", cyc);
      end else if (scl && !fr_scl_p) begin                       // SCL rising: sample
        if (fr_st == 1 || fr_st == 3) begin
          fr_sh = {fr_sh[6:0], sda}; fr_n = fr_n + 1;
        end else if (fr_st == 6) begin                           // the master's ACK / NACK
          if (sda) begin fr_st = 8; $display("FRAMEV %0d NACK", cyc); end
          else fr_st = 7;
        end
      end else if (!scl && fr_scl_p) begin                       // SCL falling: drive
        if (fr_st == 1 && fr_n == 8) begin                       // the device address byte
          fr_rd = fr_sh[0];
          if (fr_sh[7:1] == ic_a7[6:0]) begin
            $display("FRAMEV %0d ADDR %02x", cyc, fr_sh);
            peer_oe[I_SDA] = 1'b1; peer_v[I_SDA] = 1'b0; fr_st = 2;
          end else begin
            $display("FRAMEV %0d NOACK %02x", cyc, fr_sh);
            fr_st = 8;                                           // not ours: wait for START
          end
        end else if (fr_st == 3 && fr_n == 8) begin              // a written byte
          if (fr_nab == 0) fr_addr[14:8] = fr_sh[6:0];
          else if (fr_nab == 1) fr_addr[7:0] = fr_sh;
          else begin
            fr_mem[fr_addr] = fr_sh;
            $display("FRAMEV %0d W %04x %02x", cyc, fr_addr, fr_sh);
            fr_addr = fr_addr + 15'd1;
          end
          fr_nab = fr_nab + 1;
          peer_oe[I_SDA] = 1'b1; peer_v[I_SDA] = 1'b0; fr_st = 4;
        end else if (fr_st == 2 || fr_st == 4) begin             // the end of our ACK clock
          peer_oe[I_SDA] = 1'b0;
          if (fr_st == 2 && fr_rd) begin
            fr_out = fr_mem[fr_addr];
            $display("FRAMEV %0d R %04x %02x", cyc, fr_addr, fr_out);
            fr_addr = fr_addr + 15'd1;
            peer_oe[I_SDA] = !fr_out[7]; peer_v[I_SDA] = 1'b0; fr_n = 1; fr_st = 5;
          end else begin
            if (fr_st == 2) fr_nab = 0;                          // a write: the address next
            fr_st = 3; fr_n = 0; fr_sh = 8'h00;
          end
        end else if (fr_st == 5) begin
          if (fr_n < 8) begin peer_oe[I_SDA] = !fr_out[7 - fr_n]; peer_v[I_SDA] = 1'b0; fr_n = fr_n + 1; end
          else begin peer_oe[I_SDA] = 1'b0; fr_st = 6; end       // released for the master's ACK
        end else if (fr_st == 7) begin                           // after the master's ACK
          fr_out = fr_mem[fr_addr];
          $display("FRAMEV %0d R %04x %02x", cyc, fr_addr, fr_out);
          fr_addr = fr_addr + 15'd1;
          peer_oe[I_SDA] = !fr_out[7]; peer_v[I_SDA] = 1'b0; fr_n = 1; fr_st = 5;
        end
      end
      fr_scl_p = scl; fr_sda_p = sda;
    end
  endtask

  // ---- PEER 10: the master-side timing, tb_onewire's measurement on the board pad ----
  realtime ow_t_mfall = 0, ow_t_mrise = 0, ow_t_rel = 0, ow_ts = 0;
  reg      ow_want_pres = 1'b0;
  integer  ow_n_rd = 0, ow_n_pr = 0, ow_n_in = 0;
  real     ow_rd_mn = 0, ow_rd_mx = 0, ow_pr_mn = 0, ow_pr_mx = 0, ow_in_mn = 0, ow_in_mx = 0;
  reg [3:0] ow_stk = 4'h0;                 // {underrun, rx_drop, config_err, tx_full}
  // the model's read states, as literals (tb_onewire's: S_TXROM 3, S_TXSP 4, S_CONV 5, S_PRES 7)
  wire ow_reading = (u_ds.state == 3) || (u_ds.state == 4) || (u_ds.state == 5);
  always @(posedge ow_m_low) ow_t_mfall = $realtime;
  always @(negedge ow_m_low) begin
    ow_t_mrise = $realtime;
    if (ow_on && ow_reading && ow_t_mrise - ow_t_mfall < 60000.0) begin
      if (ow_n_in == 0 || ow_t_mrise - ow_t_mfall < ow_in_mn) ow_in_mn = ow_t_mrise - ow_t_mfall;
      if (ow_n_in == 0 || ow_t_mrise - ow_t_mfall > ow_in_mx) ow_in_mx = ow_t_mrise - ow_t_mfall;
      ow_n_in = ow_n_in + 1;
    end
  end
  always @(u_ds.state) if (ow_on && u_ds.state == 7) begin
    ow_t_rel = u_ds.t_rst_rise; ow_want_pres = 1'b1;
  end
  // the sample instant: lane 0's SHIFTIN writeback minus the chip's 2-flop input synchroniser
  // (the pad goes RAW into uio_in, so the synchroniser is the only one)
  always @(posedge clk) if (ow_on && dut.chip.rst_n === 1'b1 && dut.chip.u_eng.st === 2'd2
                            && dut.chip.u_eng.cur == 0 && dut.chip.u_eng.a_op === 3'd2) begin
    ow_ts = $realtime - 2.0 * PE_CLK_NS;
    if (ow_want_pres) begin
      ow_want_pres = 1'b0;
      if (ow_n_pr == 0 || ow_ts - ow_t_rel < ow_pr_mn) ow_pr_mn = ow_ts - ow_t_rel;
      if (ow_n_pr == 0 || ow_ts - ow_t_rel > ow_pr_mx) ow_pr_mx = ow_ts - ow_t_rel;
      ow_n_pr = ow_n_pr + 1;
    end else if (ow_reading && ow_ts - ow_t_mfall < 60000.0) begin
      if (ow_n_rd == 0 || ow_ts - ow_t_mfall < ow_rd_mn) ow_rd_mn = ow_ts - ow_t_mfall;
      if (ow_n_rd == 0 || ow_ts - ow_t_mfall > ow_rd_mx) ow_rd_mx = ow_ts - ow_t_mfall;
      ow_n_rd = ow_n_rd + 1;
    end
  end
  // the chip's sticky flags, the last cycle it runs (the glue holds it in reset after a run)
  always @(negedge clk) if (ow_on && run_armed && dut.chip.rst_n === 1'b1)
    ow_stk = {dut.chip.u_eng.lane_underrun[0], dut.chip.rx_drop_sticky,
              dut.chip.u_eng.config_err, dut.chip.tx_full_sticky};

  // ---- the PIT's view (12-14, tb_pit's E / L lines): the masked synchronised bus from the PIT's
  //      first cycle; PITDONE when stages 1-3 are done, PITHELD if the glue held the chip first ----
  integer pit_pc = -1;
  reg     pit_fin = 1'b0;
  reg [7:0] pit_prev, pit_mk;
  always @(posedge clk) begin
    if (dut.chip_rst_n !== 1'b1) begin
      if (pit_pc >= 0 && !pit_fin) begin $display("PITHELD %0d", pit_pc); pit_fin = 1'b1; end
      pit_pc = -1;
    end else if (dut.chip.pit_run === 1'b1 && !pit_fin) begin
      pit_mk = (dut.chip.pit_mask == 8'h00) ? 8'hFF : dut.chip.pit_mask;
      if (pit_pc < 0) begin
        pit_pc = 0; pit_prev = dut.chip.uio_q1;
        $display("PITL %h", dut.chip.uio_q1 & pit_mk);
      end else begin
        pit_pc = pit_pc + 1;
        if (((dut.chip.uio_q1 ^ pit_prev) & pit_mk) != 8'h00)
          $display("PITE %0d %h", pit_pc, (dut.chip.uio_q1 ^ pit_prev) & pit_mk);
        if (dut.chip.u_s0.done === 1'b1) begin $display("PITDONE %0d", pit_pc); pit_fin = 1'b1; end
      end
      pit_prev = dut.chip.uio_q1;
    end
  end
  // ---- PEER 25 (12-25): A REFERENCE PPS (the Pico's fpga/bench/pico/pps_source.py; tb_t0's PEER 7 on board
  // pins) for bench_progs.IrigB: board pin +PPSPIN (default 0, J11 B20 -> uio[3] IN) driven LOW from the
  // release, HIGH from +XPPS (default 2000) cycles after it for +PPSHI (default 6000) cycles; +PPSN (default 1)
  // such pulses, +PPSPER cycles apart (a later edge the chip's one-time lock must ignore). Prints XPPS <cyc>
  // at each rise (cyc counted from the release, as every peer here).
  integer pps_x, pps_hi, pps_n, pps_per, pps_pin, pps_k;
  task pps_step;
    begin
      peer_oe[pps_pin] = 1'b1;
      pps_k = (pps_per > 0 && cyc >= pps_x) ? (cyc - pps_x) / pps_per : 0;
      peer_v[pps_pin] = (cyc >= pps_x) && (pps_k < pps_n) && ((cyc - pps_x - pps_k * pps_per) < pps_hi);
      if (cyc >= pps_x && pps_k < pps_n && (cyc - pps_x - pps_k * pps_per) == 0)
        $display("XPPS %0d", cyc);
    end
  endtask

  // ---- PEER 23: the pulse source (the Pico's PIO), real-time, looped, from time 0 ----
  integer   pw_n = 0, pw_pin = 0, pw_ppm = 0, pw_i, pw_fd, pw_r;
  reg       pw_lv [0:4095];
  real      pw_ps [0:4095];
  reg [8*256-1:0] pw_file;
  initial begin : pulse_src
    integer lv; real d;
    #1;
    if (peer == 23) begin
      if (!$value$plusargs("PWPIN=%d", pw_pin)) pw_pin = 0;
      if (!$value$plusargs("PWPPM=%d", pw_ppm)) pw_ppm = 0;
      if (!$value$plusargs("PWSEG=%s", pw_file)) pw_file = "none";
      pw_fd = $fopen(pw_file, "r");
      if (pw_fd == 0) $display("*** BENCH-FAIL PWSEG: %0s not readable", pw_file);
      else begin
        while (!$feof(pw_fd) && pw_n < 4096) begin
          pw_r = $fscanf(pw_fd, "%d %f\n", lv, d);
          if (pw_r == 2) begin pw_lv[pw_n] = lv; pw_ps[pw_n] = d; pw_n = pw_n + 1; end
        end
        $fclose(pw_fd);
      end
      $display("PULSESRC %0d segments on board pin %0d, %0d ppm", pw_n, pw_pin, pw_ppm);
      if (pw_n > 0) begin
        peer_oe[pw_pin] = 1'b1;
        forever for (pw_i = 0; pw_i < pw_n; pw_i = pw_i + 1) begin
          peer_v[pw_pin] = pw_lv[pw_i];
          #(pw_ps[pw_i] * (1.0 + pw_ppm / 1.0e6) / 1000.0);
        end
      end
    end
  end

  // the peer and the dump run from the release (the monitor's run_armed), on falling edges,
  // after the monitor has sampled the pads
  always @(negedge clk) begin
    #0.001;
    if (run_armed && !sp_on) begin
      sp_on = 1'b1; cyc = 0;
      sp_sck_prev = line[P_SCK]; sp_cs_prev = line[P_CS]; sp_n = 0; sp_k = 0; sp_resp = 1'b0;
      wq_sck_prev = line[P_SCK]; wq_cs_prev = line[P_CS]; wq_wel = 1'b0; wq_out_on = 1'b0;
      wq_busy = 1'b0; wq_busy_left = 0; wq_n = 0; wq_k = 0; wq_ob = 0; wq_cmd = 8'h00; wq_nprog = 0;
      wq_addr = 24'd0;
      rf_sck_prev = line[P_SCK]; rf_cs_prev = line[P_CS]; rf_wel = 1'b0; rf_out_on = 1'b0;
      rf_n = 0; rf_k = 0; rf_ob = 0; rf_cmd = 8'h00; rf_addr = 13'd0; rf_id = 32'h047F0302;
      md_prev = line[M_MDC]; md_ones = 0; md_n = -1; md_resp = -1;
      md_reg2 = 16'h0141; md_reg16 = 16'h0000; md_reg30 = 16'h0000; md_lan_id2 = 16'hC0F1;
      ic_scl_p = 1'b1; ic_sda_p = 1'b1; ic_st = 0; ic_n = 0; ic_hold = 0; ic_ptr = 0;
      fr_scl_p = 1'b1; fr_sda_p = 1'b1; fr_st = 0; fr_n = 0; fr_nab = 0; fr_addr = 15'd0;
      in_scl_p = 1'b1; in_sda_p = 1'b1; in_st = 0; in_n = 0; in_k = 0; in_cal = 16'h0001; in_crc = 8'h00;
      // (12-25) PEER 1 / PEER 2: tb_t0's own start state (test/tb_t0.v:636-639), on the board pins
      sw_prev = line[S_CLK]; sw_mode = 1'b0; sw_ready = 1'b0; sw_seen0 = 1'b0;
      sw_ones = 0; sw_cap = 0; sw_reqn = -1; sw_resp = -1; sw_pend_at = -1; sw_sh = 16'h0;
      jt_prev = line[J_TCK]; jt_st = J_TLR; jt_ir = jt_bypass ? IR_BYPASS : IR_IDCODE;
      jt_dr = 32'h0; jt_irsh = 4'h0;
    end
    if (sp_on) begin
      cyc = cyc + 1;
      // the dump starts PAD_OUT_LAT (1) cycle after the release: the pads are registered, so the
      // first cycle's line is the pre-drive level, not the chip's (12-10: that one sample read as a
      // spurious rising edge and run_10baset's first_frame_cut cut the frame off before it began)
      if (fd != 0 && cyc > 1 && nd < runcyc) begin $fwrite(fd, "%c", line); nd = nd + 1; end
      if (peer == 5) spi_step;
      else if (peer == 31) begin if (!four_nf) w25_step; fram_step; end
      else if (peer == 4 || peer == 12) mdio_step;
      else if (peer == 6) i2c_step;
      else if (peer == 11) fram_step;
      else if (peer == 22) window_step;
      else if (peer == 21) usbpins_step;
      else if (peer == 20) spim_step;
      else if (peer == 24) begin spim_step; b3bu_step; end
      else if (peer == 19) ina_step;
      else if (peer == 18) rs485_step;
      else if (peer == 17) can_step;
      else if (peer == 16) uart_step;
      else if (peer == 15) necrx_step;
      else if (peer == 14) w25_step;
      else if (peer == 13) rsfram_step;
      else if (peer == 25) pps_step;
      else if (peer == 1) swd_step;                  // (12-25) the SW-DP
      else if (peer == 2) jtag_step;                 // (12-25) the TAP
    end
  end

  initial begin
    fd = 0; nd = 0;
    if (!$value$plusargs("IMG=%s", imgfile)) imgfile = "none";
    if (!$value$plusargs("FEED=%s", feedfile)) feedfile = "none";
    if (!$value$plusargs("FEEDN=%d", feedn)) feedn = 0;
    if (!$value$plusargs("FEED2=%s", feedfile2)) feedfile2 = "none";
    if (!$value$plusargs("FEEDN2=%d", feedn2)) feedn2 = 0;
    if (!$value$plusargs("PHASEWAIT=%d", phasewait)) phasewait = 0;
    if (!$value$plusargs("FEED3=%s", feedfile3)) feedfile3 = "none";
    if (!$value$plusargs("FEEDN3=%d", feedn3)) feedn3 = 0;
    if (!$value$plusargs("PHASEWAIT3=%d", phasewait3)) phasewait3 = 0;
    has_img2 = $value$plusargs("IMG2=%s", imgfile2);
    has_img3 = $value$plusargs("IMG3=%s", imgfile3);
    nph = (feedn3 > 0) ? 3 : (feedn2 > 0) ? 2 : 1;
    if (!$value$plusargs("PEER=%d", peer)) peer = 0;
    if (!$value$plusargs("NOFLASH=%d", four_nf)) four_nf = 0;
    if (peer == 31) begin I_SCL = 5; I_SDA = 3; end
    if (!$value$plusargs("RUNCYC=%d", runcyc)) runcyc = 0;
    if (!$value$plusargs("NORUN=%d", norun)) norun = 0;
    if (!$value$plusargs("LIVE=%d", livef)) livef = 0;
    if (!$value$plusargs("LIVERST=%d", liverst)) liverst = 3000;
    if (!$value$plusargs("LIVELOAD=%h", liveload)) liveload = 128'd0;
    if (!$value$plusargs("LIVELOADN=%d", ln_n)) ln_n = 0;
    lpf = 0;
    if ($value$plusargs("LIVEPKT=%s", lpkt)) lpf = $fopen(lpkt, "r");
    if (!$value$plusargs("RELOADCHK=%d", reload)) reload = 0;
    if (!$value$plusargs("LOOP=%d", loopf)) loopf = 0;
    if (!$value$plusargs("SONGN=%d", songn)) songn = 0;
    if (songn > 0 && !$value$plusargs("SONG=%s", songfile)) songn = 0;
    if (songn > 0) $readmemh(songfile, sdb, 0, songn - 1);
    if (!$value$plusargs("RBK=%d", rbkf)) rbkf = 0;
    if (!$value$plusargs("JID=%h", sp_id)) sp_id = 24'hEF4018;
    if (!$value$plusargs("PHYAD=%d", md_phy)) md_phy = 3;
    // (12-25) PEER 1 / 2: tb_t0's plusargs (test/tb_t0.v:581-586), the same names and defaults
    if (!$value$plusargs("TDLY=%d", sw_tdly)) sw_tdly = 0;
    if (!$value$plusargs("BADPAR=%d", sw_fv)) sw_fv = 0;
    sw_badpar = sw_fv[0];
    if (!$value$plusargs("ID=%h", sw_id)) sw_id = (peer == 2) ? 32'h4BA00477 : 32'h2BA01477;
    jt_id = sw_id;
    if (!$value$plusargs("BYPASS=%d", jt_bypass)) jt_bypass = 0;
    if (!$value$plusargs("I2CA=%h", ic_a7)) ic_a7 = 'h50;
    if (!$value$plusargs("STRETCH=%d", ic_str)) ic_str = 0;
    if (!$value$plusargs("PULLUP=%h", pullup_x)) pullup_x = 8'h00;
    // RISECYC -> whole ns, rounded UP (a rise of n cycles must not land a hair inside cycle n: 26 x
    // 16.667 = 433.3 ns rounded to 433 showed as 25 cycles)
    if ($value$plusargs("RISECYC=%d", b_rise)) rise_ns = (b_rise * PE_CLK_PERIOD_PS + 999) / 1000;
    if (!$value$plusargs("RISENS=%d", b_rise)) b_rise = 0; else rise_ns = b_rise;
    if (rise_ns > 0) $display("RISE %0d ns on the +PULLUP pins %02x", rise_ns, pullup_x);
    if (!$value$plusargs("PUSHLOG=%d", pushlog)) pushlog = 0;
    if (!$value$plusargs("NECSTART=%d", nec_start)) nec_start = 300000;
    if (!$value$plusargs("PPSPIN=%d", pps_pin)) pps_pin = 0;          // (12-25) PEER 25
    if (!$value$plusargs("XPPS=%d", pps_x)) pps_x = 2000;
    if (!$value$plusargs("PPSHI=%d", pps_hi)) pps_hi = 6000;
    if (!$value$plusargs("PPSN=%d", pps_n)) pps_n = 1;
    if (!$value$plusargs("PPSPER=%d", pps_per)) pps_per = 0;
    pps_k = 0;
    if (!$value$plusargs("WINDN=%d", wp_n)) wp_n = 0;
    if (wp_n > 0 && $value$plusargs("WINDLYS=%s", wp_file)) $readmemh(wp_file, wp_d, 0, wp_n - 1);
    wp_k = 0; wp_cur = 0; wp_t = 0; wp_a_p = 1'b1;
    if (!$value$plusargs("SPIN=%d", sm_n)) sm_n = 6;
    if (!$value$plusargs("SPID0=%d", sm_d0)) sm_d0 = 60000;
    if (!$value$plusargs("SPIPER=%d", sm_per)) sm_per = 120000;
    if (!$value$plusargs("SPIHALF=%d", sm_half)) sm_half = 60;       // 500 kHz at 60 MHz
    if (!$value$plusargs("B3UN=%d", bu_n)) bu_n = 0;
    if (!$value$plusargs("B3UGAP=%d", bu_gap)) bu_gap = 0;
    if (!$value$plusargs("B3USTART=%d", bu_start)) bu_start = 0;
    if (!$value$plusargs("POPLOG=%d", poplog)) poplog = 0;
    if (!$value$plusargs("SPIMODE=%d", sm_mode)) sm_mode = 0;        // 0 | 1 (12-20, SpiTargetM1) | 2 | 3 (12-23)
    sm_go = 1'b0; sm_ready_p = 1'b0;
    if (!$value$plusargs("RSD=%d", rs_d)) rs_d = 6;
    rs_n = 0; rs_rise = 0; rs_lead = -1; rs_last_start = 0; rs_de_p = 1'b0; rs_di_p = 1'b1;
    rs_in_msg = 1'b0; rs_bus_sh = {64{1'b1}}; rs_seen = 1'b0; rs_frame_end = 0;
    if (!$value$plusargs("CANNB1=%d", cn_nb1)) cn_nb1 = 0;
    if (!$value$plusargs("CANNB2=%d", cn_nb2)) cn_nb2 = 0;
    if (cn_nb1 > 0 && $value$plusargs("CANBITS1=%s", cn_file)) $readmemb(cn_file, cn_w1, 0, cn_nb1 - 1);
    cn_has2 = (cn_nb2 > 0) && $value$plusargs("CANBITS2=%s", cn_file);
    if (cn_has2) $readmemb(cn_file, cn_w2, 0, cn_nb2 - 1);
    if (!$value$plusargs("CANN=%d", cn_n)) cn_n = 4;
    if (!$value$plusargs("CANSTART=%d", cn_start)) cn_start = 5000;
    if (!$value$plusargs("CANERR=%d", cn_err)) cn_err = 0;
    if (!$value$plusargs("CANBADIDX=%d", cn_bad)) cn_bad = -1;
    if (!$value$plusargs("CANACKBIT=%d", cn_ackbit)) cn_ackbit = 0;
    if (!$value$plusargs("CANTD=%d", cn_td)) cn_td = 6;
    if (!$value$plusargs("CANRD=%d", cn_rd)) cn_rd = 6;
    cn_tb = 120.0 * (1000.0 + cn_err) / 1000.0;
    cn_tx_sh = {64{1'b1}}; cn_bus_sh = {64{1'b1}}; cn_dtx_sh = {64{1'b1}}; cn_dtx = 1'b1;
    cn_last_f = -1;
    if (!$value$plusargs("UARTN=%d", ua_n)) ua_n = 24;
    if (!$value$plusargs("UARTGAP=%d", ua_gap)) ua_gap = 20;
    if (!$value$plusargs("UARTSTART=%d", ua_start)) ua_start = 20000;
    if (!$value$plusargs("UARTERR=%d", ua_err)) ua_err = 0;
    if (!$value$plusargs("UARTBADSTOP=%d", ua_bad)) ua_bad = -1;
    if (!$value$plusargs("UARTBREAK=%d", ua_brk)) ua_brk = -1;
    if (!$value$plusargs("UARTBAUD=%d", ua_baud)) ua_baud = 0;
    ua_tb = (ua_baud > 0 ? (1.0 * PE_FPGA_CLK_HZ) / ua_baud : 521.0) * (1000.0 + ua_err) / 1000.0;
    if (!$value$plusargs("PSN=%d", ps_n)) ps_n = 0;
    if (!$value$plusargs("PSH=%d", ps_h)) ps_h = 2400;
    if (!$value$plusargs("PSBAD=%d", ps_bad)) ps_bad = -1;
    if (!$value$plusargs("PSSTOPBAD=%d", ps_stopbad)) ps_stopbad = -1;
    if (!$value$plusargs("PSREP=%d", ps_rep)) ps_rep = 1;
    if (!$value$plusargs("PSSKIP=%d", ps_skip)) ps_skip = 0;
    if (!$value$plusargs("PSIDLE=%d", ps_idle)) ps_idle = 4;
    if (!$value$plusargs("PSB0=%h", b)) b = 0; ps_byte[0] = b;
    if (!$value$plusargs("PSB1=%h", b)) b = 0; ps_byte[1] = b;
    if (!$value$plusargs("PSB2=%h", b)) b = 0; ps_byte[2] = b;
    if (!$value$plusargs("PSB3=%h", b)) b = 0; ps_byte[3] = b;
    if (!$value$plusargs("PSB4=%h", b)) b = 0; ps_byte[4] = b;
    if (!$value$plusargs("PSB5=%h", b)) b = 0; ps_byte[5] = b;
    if (!$value$plusargs("PSB6=%h", b)) b = 0; ps_byte[6] = b;
    if (!$value$plusargs("PSB7=%h", b)) b = 0; ps_byte[7] = b;
    if (!$value$plusargs("NECADDR=%h", nec_addr)) nec_addr = 8'h00;
    if (!$value$plusargs("NECCMD=%h", nec_cmd)) nec_cmd = 8'h45;
    nec_build;
    ow_on = (peer == 10);
    for (i = 0; i < 256; i = i + 1) ic_mem[i] = i[7:0] ^ 8'hA5;     // tb_t0's memory image
    ic_mem[16] = 8'h5B; ic_mem[17] = 8'hE2;
    for (i = 0; i < 32768; i = i + 1) fr_mem[i] = i[7:0] ^ {1'b0, i[14:8]} ^ 8'h96;
    for (i = 0; i < 8192; i = i + 1) rf_mem[i] = i[7:0] ^ {3'b000, i[12:8]} ^ 8'h3C;
    if (!$value$plusargs("W25_TSE=%d", wq_tse)) wq_tse = 50000;
    if (!$value$plusargs("W25_TPP=%d", wq_tpp)) wq_tpp = 2000;
    if (!$value$plusargs("W25_SECT=%h", wq_sect)) wq_sect = 24'h7FF000;
    for (i = 0; i < 4096; i = i + 1) wq_mem[i] = i[7:0] ^ 8'h5A;
    // JESD216 SFDP header: "SFDP", minor 6 major 1 (rev 1.6), NPH 0, FF, parameter header 0
    wq_sfdp[0] = 8'h53; wq_sfdp[1] = 8'h46; wq_sfdp[2] = 8'h44; wq_sfdp[3] = 8'h50;
    wq_sfdp[4] = 8'h06; wq_sfdp[5] = 8'h01; wq_sfdp[6] = 8'h00; wq_sfdp[7] = 8'hFF;
    for (i = 8; i < 16; i = i + 1) wq_sfdp[i] = 8'h00;
    if (!$value$plusargs("T0=%h", b)) b = 0; tbl_run[7:0]   = b;
    if (!$value$plusargs("T1=%h", b)) b = 0; tbl_run[15:8]  = b;
    if (!$value$plusargs("T2=%h", b)) b = 0; tbl_run[23:16] = b;
    if (!$value$plusargs("T3=%h", b)) b = 0; tbl_run[31:24] = b;
    if (!$value$plusargs("T4=%h", b)) b = 0; tbl_run[39:32] = b;
    if (!$value$plusargs("T5=%h", b)) b = 0; tbl_run[47:40] = b;
    if (!$value$plusargs("T6=%h", b)) b = 0; tbl_run[55:48] = b;
    if (!$value$plusargs("T7=%h", b)) b = 0; tbl_run[63:56] = b;
    if (!$value$plusargs("DUMP=%s", dumpfile)) dumpfile = "";
    for (i = 0; i < 8; i = i + 1) tb_tbl[i] = 8'h00;
    if (!norun) begin
      $readmemh(imgfile, img);
      if (^img[0] === 1'bx || ^img[PE_STORE_BYTES - 1] === 1'bx) begin
        $display("*** BENCH-FAIL IMG: %0s did not load a whole store", imgfile);
        $finish;
      end
      if (feedn > 0) $readmemh(feedfile, fdb, 0, 5 * feedn - 1);
      if (feedn2 > 0) $readmemh(feedfile2, fdb2, 0, 5 * feedn2 - 1);
      if (feedn3 > 0) $readmemh(feedfile3, fdb3, 0, 5 * feedn3 - 1);
      if (has_img2) $readmemh(imgfile2, img2);
      if (has_img3) $readmemh(imgfile3, img3);
    end
    if (dumpfile != 0) fd = $fopen(dumpfile, "wb");

    repeat (8) @(posedge clk); rst_n = 1;
    repeat (20) @(posedge clk);

    // ---- 1. the refusals (spec §2a, §2d): each answered 'E', nothing applied ----
    cmd_r(64'h0000_0000_0000_0019, 0, rep); expect_rep(rep, "E", "IN8",    "R: IN on chip pin 9 (uo_out[1])");
    cmd_r(64'h0000_0000_0000_003A, 0, rep); expect_rep(rep, "E", "OD8",    "R: OD on chip pin 10 (uo_out[2])");
    cmd_r(64'h0000_0000_0000_1010, 0, rep); expect_rep(rep, "E", "DUP",    "R: board pins 0 and 1 both IN to uio[0]");
    cmd_r(64'h0000_0000_2200_0000, 0, rep); expect_rep(rep, "E", "PPAB21", "R: PP on board pin 3 (AB21)");
    cmd_r(64'h0000_0000_0000_002D, 0, rep); expect_rep(rep, "E", "PIN12",  "R: PP on chip pin 13");
    cmd_r(64'h0000_0000_0000_001C, 0, rep); expect_rep(rep, "E", "IN12",   "R: IN on chip pin 12 (HI is PP only)");
    cmd_r(64'h0000_0000_0000_2222, 0, rep); expect_rep(rep, "E", "DUPPP",  "R: board pins 0 and 1 both PP on uio[2]");
    cmd_r(64'h0000_0000_0000_B1B2, 0, rep); expect_rep(rep, "E", "PACE2",  "R: two pacing pins (bit 7 on board pins 0 and 1)");
    cmd_r(64'h0000_0000_0000_0071, 0, rep); expect_rep(rep, "E", "BIT6",   "R: bit 6 (GEN) on an OD entry");
    cmd_r(64'h0000_0000_0000_5150, 0, rep); expect_rep(rep, "E", "GEN2",   "R: two GEN pins (bit 6 on board pins 0 and 1)");
    cmd_r(64'h0000_0000_5000_0000, 0, rep); expect_rep(rep, "E", "GENAB21", "R: GEN on board pin 3 (AB21)");
    cmd_r(64'h0000_0000_0000_0059, 0, rep); expect_rep(rep, "E", "GENUO",  "R: GEN on an IN to chip pin 9 (uo_out)");
    cmd_r(64'h0000_0000_0000_0029, 1, rep); expect_rep(rep, "E", "RCK",    "R: a good table, bad checksum");
    // two entries: offsets 3 and 17 (= 3 + 14), tag 0, 9F
    fx[0] = 8'h00; fx[1] = 8'h00; fx[2] = 8'h03; fx[3] = 8'h00; fx[4] = 8'h9F;
    fx[5] = 8'h00; fx[6] = 8'h00; fx[7] = 8'h11; fx[8] = 8'h00; fx[9] = 8'h9F;
    cmd_f(1, 2, 1, rep); expect_rep(rep, "E", "FCK", "F: two good entries, bad checksum");
    fx[7] = 8'h0A;                                            // 10 < 3 + 14: overlapping pushes
    cmd_f(1, 2, 0, rep); expect_rep(rep, "E", "FORDER", "F: entries closer than one push (14 cycles)");
    fx[7] = 8'h11; fx[8] = 8'hC0;                             // the mark ALSO flagged loop point
    cmd_f(1, 2, 0, rep); expect_rep(rep, "E", "LPMARK", "F: the loop point on the mark entry");
    fx[3] = 8'h40; fx[8] = 8'h40;                             // two loop points (and no mark)
    cmd_f(1, 2, 0, rep); expect_rep(rep, "E", "LPTWO", "F: two loop points");
    fx[3] = 8'h20; fx[8] = 8'hA0;                             // a LEVEL entry flagged as the mark
    cmd_f(1, 2, 0, rep); expect_rep(rep, "E", "LVLMARK", "F: a LEVEL entry (bit 5) on the mark");
    fx[3] = 8'h20; fx[7] = 8'h06; fx[8] = 8'h00;              // 6 < 3 + LVL_CYC (4) after a LEVEL entry
    cmd_f(1, 2, 0, rep); expect_rep(rep, "E", "LVLORDER", "F: an entry closer than LVL_CYC after a LEVEL entry");
    fx[3] = 8'h10; fx[7] = 8'h11;                             // flag bit 4 (reserved)
    cmd_f(1, 2, 0, rep); expect_rep(rep, "E", "FBIT4", "F: flag bit 4 set (reserved)");
    fx[3] = 8'h00; fx[8] = 8'h00;
    base = ngot; send("B"); reply(rep); expect_rep(rep, "E", "BNOIMG", "B before any load");
    cmd_q;
    if ({rb[1], rb[2], rb[3], rb[4], rb[5], rb[6], rb[7], rb[8]} != 64'd0 || rb[13][3] || rb[9] != 0 || rb[10] != 0)
      fail("RB0", "after the refusals: the table or the feed is not empty (something was applied)");
    else $display("  readback after the refusals: table empty, feed empty, table_ok 0");
    cmd_g(8'h00, rep); expect_rep(rep, "E", "GNOIMG", "G before any load");

    if (!norun) begin
      // ---- 2. the load ----
      cmd_load(rep); expect_rep(rep, "K", "LOAD", "the loader's frame (BREAK, A5 5A, image, ck)");
      cmd_q;
      if (rb[11] != img_ck || !rb[13][4] || rb[13][3])
        fail("RB1", "after the load: image checksum / img_ok / table_ok not as sent");
      // ---- (12-25) THE LIVE RUN ----
      if (livef) begin
        cmd_r(tbl_run, 0, rep); expect_rep(rep, "K", "LIVE-R", "R: the program's table");
        if (rep == "K") begin
          for (i = 0; i < 8; i = i + 1) tb_tbl[i] = tbl_run[8*i +: 8];
          tb_tbl_ok = 1'b1;
        end
        cmd_f(0, 0, 0, rep); expect_rep(rep, "K", "LIVE-F", "F with no entries");
        cmd_g(8'h03, rep); expect_rep(rep, "E", "LIVE-GLOOP", "G LIVE + loop");
        cmd_g(8'h02, rep); expect_rep(rep, "K", "LIVE-G", "G LIVE: a plain K");
        gbase = ngot;
        repeat (PE_STORE_BYTES * 7 + 20000) @(negedge clk);       // the load, then the program idles
        // ONE USB PACKET FIRST (+LIVEPKT=<file>: "<offset> <dm> <dp>" lines, test/usbdev.pkt's host
        // packet; 2 releases both): the lane goes live at its first receive (pe_engine.v usb_on), and only
        // a live lane's bus-reset counter runs (usb_rst_en = usb_sv & usb_on)
        if (lpf != 0) begin
          lt0 = 0;
          while ($fscanf(lpf, "%d %d %d\n", lpo, lpm, lpp) == 3) begin
            repeat (lpo - lt0) @(negedge clk);
            lt0 = lpo;
            if (lpm == 2) begin peer_oe[0] = 1'b0; peer_oe[1] = 1'b0; end
            else begin peer_v[1] = lpm[0]; peer_v[0] = lpp[0]; peer_oe[0] = 1'b1; peer_oe[1] = 1'b1; end
          end
          $fclose(lpf);
          peer_oe[0] = 1'b0; peer_oe[1] = 1'b0;
          repeat (20000) @(negedge clk);                           // the device's NAK, then idle
          $display("LIVE packet sent, the lane live %0d", dut.chip.u_eng.usb_on);
        end
        // a bus reset: SE0 on the pads
        peer_v[0] = 1'b0; peer_v[1] = 1'b0; peer_oe[0] = 1'b1; peer_oe[1] = 1'b1;
        repeat (liverst) @(negedge clk);
        peer_oe[0] = 1'b0; peer_oe[1] = 1'b0;
        wait_esc(gbase, 8'h01, 200 * 10 * DIV);
        if (esc_at < 0) fail("LIVENOTE", "the bus reset never reached the PC as FE 01");
        else $display("LIVE notice FE 01 at PC byte %0d", esc_at - gbase);
        if (dut.chip.usb_fence !== 1'b1) fail("LIVERST", "the chip's fence is not up after the bus reset");
        // 'P' 1 (02 01): the reset acknowledgement
        lpos = ngot; np0 = dut.npush;
        lp_tag[0] = 8'h02; lp_byte[0] = 8'h01; cmd_p(1, 0);
        wait_esc(lpos, "K", 60 * 10 * DIV);
        if (esc_at < 0) fail("LIVEPK1", "'P' (the reset ack) not answered FE K");
        repeat (200) @(negedge clk);
        if (dut.npush != np0 + 1) fail("LIVEPN1", "'P' 1: not exactly one push");
        if (dut.chip.usb_fence !== 1'b0) fail("LIVEFENCE", "the reset ack did not drop the fence (tag or byte lost)");
        else $display("LIVE reset ack pushed, fence down");
        // 'P' with the buffer load (tag 3): +LIVELOAD=<hex> (first byte most significant), +LIVELOADN=n
        for (i = 0; i < ln_n; i = i + 1) begin
          lp_tag[i] = 8'h03; lp_byte[i] = liveload[8*(ln_n - 1 - i) +: 8];
        end
        lpos = ngot; np0 = dut.npush;
        cmd_p(ln_n, 0);
        wait_esc(lpos, "K", 60 * 10 * DIV);
        if (esc_at < 0) fail("LIVEPK2", "'P' (the buffer load) not answered FE K");
        repeat (16 * ln_n + 200) @(negedge clk);
        if (dut.npush != np0 + ln_n) fail("LIVEPN2", "'P' load: not exactly n pushes");
        if (dut.chip.ub_ready !== 1'b1) fail("LIVEREADY", "the buffer load did not set READY");
        else $display("LIVE buffer load of %0d bytes pushed, READY set", ln_n);
        // a bad checksum: FE E, nothing pushed
        lpos = ngot; np0 = dut.npush;
        lp_tag[0] = 8'h02; lp_byte[0] = 8'h01; cmd_p(1, 1);
        wait_esc(lpos, "E", 60 * 10 * DIV);
        if (esc_at < 0) fail("LIVEPE", "a bad-checksum 'P' not answered FE E");
        repeat (200) @(negedge clk);
        if (dut.npush != np0) fail("LIVEPNE", "a refused 'P' pushed something");
        else $display("LIVE bad-checksum P refused (FE E), nothing pushed");
        brk;
        if (dut.live !== 1'b0 || dut.lmode !== 1'b0) fail("LIVEBRK", "the BREAK did not end the LIVE run");
        for (i = gbase; i < ngot; i = i + 1) $display("PCRX %02x", got[i]);
      end else begin
      // ---- 3. the table and the feed ----
      cmd_r(tbl_run, 0, rep); expect_rep(rep, "K", "ROUTE-R", "R: the program's table");
      if (rep == "K") begin
        for (i = 0; i < 8; i = i + 1) tb_tbl[i] = tbl_run[8*i +: 8];
        tb_tbl_ok = 1'b1;
      end
      if (songn > 0) begin
        // (12-21) the content engine's refusals, then the song
        cmd_f(0, feedn, 0, rep); expect_rep(rep, "E", "FSYNNOSONG", "F: SYN entries with no song");
        cmd_g(8'h04, rep); expect_rep(rep, "E", "GSEQNOSONG", "G bit 2 (SEQ) with no song");
        cmd_m(1, rep); expect_rep(rep, "E", "MCK", "M: the song, bad checksum");
        cmd_m(0, rep); expect_rep(rep, "K", "SONG", "M: the song");
      end
      cmd_f(0, feedn, 0, rep); expect_rep(rep, "K", "FEED", "F: the recorded push schedule");
      cmd_q;
      if ({rb[8], rb[7], rb[6], rb[5], rb[4], rb[3], rb[2], rb[1]} != tbl_run ||
          {rb[9], rb[10]} != feedn || !rb[13][3] || !rb[13][7])
        fail("RB2", "readback: the table / feed length / table_ok / feed mark is not what was sent");
      // ---- 4. the run (and, with +FEED2, a second phase: the same image and table, the
      //         second feed, after +PHASEWAIT cycles with the chip HELD -- the host's wait) ----
      for (ph = 1; ph <= nph; ph = ph + 1) begin
        if (ph >= 2) begin
          $display("PHASE %0d after %0d cycles held", ph, ph == 2 ? phasewait : phasewait3);
          repeat (ph == 2 ? phasewait : phasewait3) @(negedge clk);
          if ((ph == 2 && has_img2) || (ph == 3 && has_img3)) begin
            // this phase's own image: a reload (BREAK, load), which clears the table: 'R' again
            for (i = 0; i < PE_STORE_BYTES; i = i + 1) img[i] = (ph == 2) ? img2[i] : img3[i];
            tb_tbl_ok = 1'b0;
            cmd_load(rep); expect_rep(rep, "K", "LOADPH", "the phase's image");
            cmd_r(tbl_run, 0, rep); expect_rep(rep, "K", "ROUTEPH", "R: the table again");
            if (rep == "K") tb_tbl_ok = 1'b1;
          end
          fn_ph = (ph == 2) ? feedn2 : feedn3;
          cmd_f(ph, fn_ph, 0, rep); expect_rep(rep, "K", "FEEDPH", "F: the phase's schedule");
          cmd_q;
          if ({rb[9], rb[10]} != fn_ph || !rb[13][3] || !rb[13][7])
            fail("RB3", "readback: the phase's feed length / table_ok / mark is not what was sent");
        end
        if (ph == 1 && !loopf && (tbl_run & 64'h8080_8080_8080_8080) != 64'd0) begin
          cmd_g(8'h01, rep); expect_rep(rep, "E", "GLOOPPACE", "G loop with a pacing pin (an edge-paced feed)");
        end
        if (songn > 0) begin
          cmd_g(loopf ? 8'h01 : 8'h00, rep); expect_rep(rep, "E", "GNOSEQ", "G without SEQ, a SYN feed");
        end
        cmd_g((loopf ? 8'h01 : 8'h00) | (songn > 0 ? 8'h04 : 8'h00), rep); expect_rep(rep, "K", "GO", "G");
        gbase = ngot;
        t = 0;
        if (loopf) begin
          // a LOOP run: +RUNCYC cycles from the 'G' (the load + the passes), then a BREAK --
          // bench.py run --loop's stop (the chip held, pads OFF); no trailer, never 'ended'
          repeat (PE_STORE_BYTES * 7 + runcyc) @(negedge clk);
          brk;
          $display("LOOP-STOPPED after %0d cycles, %0d pushes", PE_STORE_BYTES * 7 + runcyc, dut.npush);
        end else begin
          while (dut.ended !== 1'b1 && t < PE_STORE_BYTES * 7 + runcyc + 50000) begin
            @(negedge clk); t = t + 1;
          end
          if (dut.ended !== 1'b1) fail("ENDTMO", "the once-run never ended (no mark entry reached)");
        end
        // the PC side drains: no new byte for 40 byte times
        k = ngot; t = 0;
        while (t < 40 * 10 * DIV) begin
          @(negedge clk); t = t + 1;
          if (ngot != k) begin k = ngot; t = 0; end
        end
        if (ph >= 2) $display("PCRX-PHASE %0d", ph);
        for (i = gbase; i < ngot - (loopf ? 0 : 2); i = i + 1) $display("PCRX %02x", got[i]);
        if (!loopf && (ngot < gbase + 2 || got[ngot - 2] != "S"))
          fail("TRAILER", "no 'S' + status trailer at the run's end");
        st = got[ngot - 1];
        cmd_q;
        if (loopf) st = rb[12];
        $display("STATUS st=%02x runst=%02x fl=%0d npush=%0d late=%0d",
                 rb[12], rb[13], {rb[9], rb[10]}, dut.npush, rb[13][5]);
        if (rb[12] != st) fail("STATUS", "the readback's status differs from the trailer's");
        if (rb[12][1]) fail("UNDERRUN", "status bit 1: a lane underran -- the run does not count");
        if (rb[12][4]) fail("TXFULL", "status bit 4: the feeder pushed onto a full queue (sticky TX-full)");
        if (rb[12][5]) fail("CFGERR", "status bit 5: the chip refused the program (CONFIG_ERR)");
        if (rb[13][5]) fail("LATE", "the feeder pushed after an entry's cycle");
        if (rb[13][6]) fail("OVF", "the glue's PC FIFO overflowed");
        if (!loopf && (rb[13][0] || !rb[13][1])) fail("RUNST", "after the end: still live, or not marked ended");
        if (loopf && (rb[13][0] || !rb[13][2])) fail("RUNST", "after the loop's BREAK: still live, or loop not set");
      end
      // ---- 4b. (12-14) the store readback ('B') after the run ----
      if (rbkf) cmd_b;
      // ---- 5. a new load clears the table ----
      if (reload) begin
        cmd_load(rep); expect_rep(rep, "K", "RELOAD", "a second load");
        tb_tbl_ok = 1'b0;
        cmd_q;
        if ({rb[1], rb[2], rb[3], rb[4], rb[5], rb[6], rb[7], rb[8]} != 64'd0 || rb[13][3])
          fail("RELOAD", "a new load did not clear the table");
        else $display("  a new load cleared the table");
      end
      end   // (12-25) the LIVE run / the normal run
    end
    if (fd != 0) $fclose(fd);
    if (ow_on) begin
      u_ds.report;
      $display("OW-SAMPLE read n=%0d min_ns=%0.1f max_ns=%0.1f hi_ns=15000.0", ow_n_rd, ow_rd_mn, ow_rd_mx);
      $display("OW-SAMPLE presence n=%0d min_ns=%0.1f max_ns=%0.1f lo_ns=60000.0 hi_ns=75000.0",
               ow_n_pr, ow_pr_mn, ow_pr_mx);
      $display("OW-INIT n=%0d min_ns=%0.1f max_ns=%0.1f lo_ns=1000.0", ow_n_in, ow_in_mn, ow_in_mx);
      $display("OW-STICKY underrun=%0b rx_drop=%0b config_err=%0b tx_full=%0b",
               ow_stk[3], ow_stk[2], ow_stk[1], ow_stk[0]);
      if (!norun && dut.ended === 1'b1) $display("OW-BENCH: END");
    end
    if (peer == 21) $display("USBCHK checked=%0d mismatches=%0d", us_chk, us_bad);
    $display("DUMPN %0d", nd);
    $display("BENCH-MON fails=%0d", mfails);
    if (fails == 0) $display("BENCH-CORE: ok -- refusals, load, table, feed, run, readback");
    $display("END");
    $finish;
  end
endmodule
`default_nettype wire
