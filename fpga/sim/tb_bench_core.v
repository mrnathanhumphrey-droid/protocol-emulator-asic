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
 *   +PEER=11              the MB85RC256V I2C FRAM (2-byte memory address, 32 KB; written from its
 *                         datasheet; see fram_step), open-drain on BOARD pins: SCL = board 0, SDA =
 *                         board 1; device address +I2CA (default 50). Prints FRAMEV lines.
 *                         Any other PEER: no peer.
 *   +PULLUP=<hex>         board pins with a pull-up (an open-drain bus's resistor, a breakout's
 *                         own), OR-ed with AB21's (bit 3, always). Every other pin: PULLDOWN.
 *   +LOOP=1               'G' with the loop flag (default once)
 *   +RUNCYC=<n>           cycles dumped from the release (+DUMP=<file>: one byte per cycle, bit i =
 *                         board pin i's resolved level -- bits 1 and 2 are TD+ / TD- when the table
 *                         routes 10BASE-T there, the layout test/run_10baset.py's judges read)
 *   +NORUN=1              the refusal block only (no load, no run)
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
  ds18b20_model u_ds (.dq(ow_on ? ow_dq : 1'b1), .pull(ow_dev_pull));
  genvar g;
  generate for (g = 0; g < 8; g = g + 1) begin : g_line
    assign line[g] = (ow_on && (g == OW_DQ || g == OW_SNS)) ? ow_dq
                   : pad_oe[g] ? pad_o[g] : peer_oe[g] ? peer_v[g] : PULL[g];
  end endgenerate
  assign pad_in = line;

  `include "test/store_filler.vh"
  reg  [7:0] img [0:PE_STORE_BYTES-1];
  reg  [7:0] fdb [0:5*1024-1];
  reg  [7:0] fx  [0:9];
  reg  [7:0] got [0:4095];
  reg  [7:0] rb  [0:14];
  integer    ngot = 0, fails = 0, mfails = 0, i, k, base, gbase, feedn, peer, runcyc, norun, reload, loopf;
  integer    fd, nd, t;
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
        b = src ? fx[i] : fdb[i];
        send(b); sum = sum + b;
      end
      send(8'h00 - sum + (bad ? 8'h01 : 8'h00));
      reply(r);
    end
  endtask
  task cmd_g(input [7:0] flags, output [7:0] r);
    begin base = ngot; send("G"); send(flags); reply(r); end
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
  always @(negedge clk) begin
    if (rst_n) begin
      c_rst = dut.chip.rst_n; c_prog = dut.chip.ui_in[7];
      if (!c_rst) run_armed = 1'b0;
      else if (prog_prev && !c_prog) run_armed = 1'b1;
      prog_prev = c_prog;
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
        if (mp >= 8 && mp <= 11) begin ce = 1'b1; cv = dut.chip.uo_out[mp - 8]; end
        else if (mp < 8)         begin ce = dut.chip.uio_oe[mp]; cv = dut.chip.uio_out[mp]; end
        else                     begin ce = 1'b0; cv = 1'b0; end
        exp_oe[mi] = exp_run && ((mm == 2'd2 && ce) || (mm == 2'd3 && mp < 8 && ce && !cv));
        exp_o[mi]  = (mm == 2'd2) ? cv : 1'b0;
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
  // ---- PEER 4: the MDIO PHY (tb_t0's, on BOARD pins: MDC 0, MDIO 3) ----
  // tb_t0's mdio_step with its pins renamed: uo_out[1] -> line[M_MDC], uio_in[2] -> line[M_MDIO],
  // uio_oe_tb[2] / uio_drv[2] -> peer_oe / peer_v[M_MDIO]. Nothing else changed.
  localparam integer M_MDC = 0, M_MDIO = 3;
  reg        md_prev;
  integer    md_ones, md_n, md_resp, md_phy;
  reg [31:0] md_sh;
  reg [15:0] md_reg2, md_reg16, md_out;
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
              md_out = (md_ra == 5'd2) ? md_reg2 : (md_ra == 5'd16) ? md_reg16 : 16'hFFFF;
              $display("MDIO %0d R %0d %0d %04x", cyc, md_pa, md_ra, md_out);
              md_resp = 0; md_n = -1;
            end else if (md_op != 2'b01 || md_pa != md_phy[4:0]) begin
              md_n = -1; md_ones = 0;                // not ours: wait for a preamble
            end
          end else if (md_n == 32) begin              // a write: TA (2) + 16 data bits in
            if (md_ra == 5'd16) md_reg16 = md_sh[15:0];
            $display("MDIO %0d W %0d %0d %04x", cyc, md_pa, md_ra, md_sh[15:0]);
            md_n = -1; md_ones = 0;
          end
        end
      end
      md_prev = line[M_MDC];
    end
  endtask

  // ---- PEER 6: the I2C target (tb_t0's, open-drain on BOARD pins: SCL 0, SDA 1) ----
  // tb_t0's i2c_step with its pins renamed: uio_in[1] / [2] -> line[I_SCL] / [I_SDA],
  // uio_oe_tb / uio_drv -> peer_oe / peer_v (it only ever drives 0). Nothing else changed.
  localparam integer I_SCL = 0, I_SDA = 1;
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

  // the peer and the dump run from the release (the monitor's run_armed), on falling edges,
  // after the monitor has sampled the pads
  always @(negedge clk) begin
    #0.001;
    if (run_armed && !sp_on) begin
      sp_on = 1'b1; cyc = 0;
      sp_sck_prev = line[P_SCK]; sp_cs_prev = line[P_CS]; sp_n = 0; sp_k = 0; sp_resp = 1'b0;
      md_prev = line[M_MDC]; md_ones = 0; md_n = -1; md_resp = -1;
      md_reg2 = 16'h0141; md_reg16 = 16'h0000;
      ic_scl_p = 1'b1; ic_sda_p = 1'b1; ic_st = 0; ic_n = 0; ic_hold = 0; ic_ptr = 0;
      fr_scl_p = 1'b1; fr_sda_p = 1'b1; fr_st = 0; fr_n = 0; fr_nab = 0; fr_addr = 15'd0;
    end
    if (sp_on) begin
      cyc = cyc + 1;
      // the dump starts PAD_OUT_LAT (1) cycle after the release: the pads are registered, so the
      // first cycle's line is the pre-drive level, not the chip's (12-10: that one sample read as a
      // spurious rising edge and run_10baset's first_frame_cut cut the frame off before it began)
      if (fd != 0 && cyc > 1 && nd < runcyc) begin $fwrite(fd, "%c", line); nd = nd + 1; end
      if (peer == 5) spi_step;
      else if (peer == 4) mdio_step;
      else if (peer == 6) i2c_step;
      else if (peer == 11) fram_step;
    end
  end

  initial begin
    fd = 0; nd = 0;
    if (!$value$plusargs("IMG=%s", imgfile)) imgfile = "none";
    if (!$value$plusargs("FEED=%s", feedfile)) feedfile = "none";
    if (!$value$plusargs("FEEDN=%d", feedn)) feedn = 0;
    if (!$value$plusargs("PEER=%d", peer)) peer = 0;
    if (!$value$plusargs("RUNCYC=%d", runcyc)) runcyc = 0;
    if (!$value$plusargs("NORUN=%d", norun)) norun = 0;
    if (!$value$plusargs("RELOADCHK=%d", reload)) reload = 0;
    if (!$value$plusargs("LOOP=%d", loopf)) loopf = 0;
    if (!$value$plusargs("JID=%h", sp_id)) sp_id = 24'hEF4018;
    if (!$value$plusargs("PHYAD=%d", md_phy)) md_phy = 3;
    if (!$value$plusargs("I2CA=%h", ic_a7)) ic_a7 = 'h50;
    if (!$value$plusargs("STRETCH=%d", ic_str)) ic_str = 0;
    if (!$value$plusargs("PULLUP=%h", pullup_x)) pullup_x = 8'h00;
    ow_on = (peer == 10);
    for (i = 0; i < 256; i = i + 1) ic_mem[i] = i[7:0] ^ 8'hA5;     // tb_t0's memory image
    ic_mem[16] = 8'h5B; ic_mem[17] = 8'hE2;
    for (i = 0; i < 32768; i = i + 1) fr_mem[i] = i[7:0] ^ {1'b0, i[14:8]} ^ 8'h96;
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
    end
    if (dumpfile != 0) fd = $fopen(dumpfile, "wb");

    repeat (8) @(posedge clk); rst_n = 1;
    repeat (20) @(posedge clk);

    // ---- 1. the refusals (spec §2a, §2d): each answered 'E', nothing applied ----
    cmd_r(64'h0000_0000_0000_0019, 0, rep); expect_rep(rep, "E", "IN8",    "R: IN on chip pin 9 (uo_out[1])");
    cmd_r(64'h0000_0000_0000_003A, 0, rep); expect_rep(rep, "E", "OD8",    "R: OD on chip pin 10 (uo_out[2])");
    cmd_r(64'h0000_0000_0000_1010, 0, rep); expect_rep(rep, "E", "DUP",    "R: board pins 0 and 1 both IN to uio[0]");
    cmd_r(64'h0000_0000_2200_0000, 0, rep); expect_rep(rep, "E", "PPAB21", "R: PP on board pin 3 (AB21)");
    cmd_r(64'h0000_0000_0000_002C, 0, rep); expect_rep(rep, "E", "PIN12",  "R: PP on chip pin 12");
    cmd_r(64'h0000_0000_0000_0029, 1, rep); expect_rep(rep, "E", "RCK",    "R: a good table, bad checksum");
    // two entries: offsets 3 and 17 (= 3 + 14), tag 0, 9F
    fx[0] = 8'h00; fx[1] = 8'h00; fx[2] = 8'h03; fx[3] = 8'h00; fx[4] = 8'h9F;
    fx[5] = 8'h00; fx[6] = 8'h00; fx[7] = 8'h11; fx[8] = 8'h00; fx[9] = 8'h9F;
    cmd_f(1, 2, 1, rep); expect_rep(rep, "E", "FCK", "F: two good entries, bad checksum");
    fx[7] = 8'h0A;                                            // 10 < 3 + 14: overlapping pushes
    cmd_f(1, 2, 0, rep); expect_rep(rep, "E", "FORDER", "F: entries closer than one push (14 cycles)");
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
      // ---- 3. the table and the feed ----
      cmd_r(tbl_run, 0, rep); expect_rep(rep, "K", "ROUTE-R", "R: the program's table");
      if (rep == "K") begin
        for (i = 0; i < 8; i = i + 1) tb_tbl[i] = tbl_run[8*i +: 8];
        tb_tbl_ok = 1'b1;
      end
      cmd_f(0, feedn, 0, rep); expect_rep(rep, "K", "FEED", "F: the recorded push schedule");
      cmd_q;
      if ({rb[8], rb[7], rb[6], rb[5], rb[4], rb[3], rb[2], rb[1]} != tbl_run ||
          {rb[9], rb[10]} != feedn || !rb[13][3] || !rb[13][7])
        fail("RB2", "readback: the table / feed length / table_ok / feed mark is not what was sent");
      // ---- 4. the run ----
      cmd_g(loopf ? 8'h01 : 8'h00, rep); expect_rep(rep, "K", "GO", "G");
      gbase = ngot;
      t = 0;
      while (dut.ended !== 1'b1 && t < PE_STORE_BYTES * 7 + runcyc + 50000) begin
        @(negedge clk); t = t + 1;
      end
      if (dut.ended !== 1'b1) fail("ENDTMO", "the once-run never ended (no mark entry reached)");
      // the PC side drains: no new byte for 40 byte times
      k = ngot; t = 0;
      while (t < 40 * 10 * DIV) begin
        @(negedge clk); t = t + 1;
        if (ngot != k) begin k = ngot; t = 0; end
      end
      for (i = gbase; i < ngot - 2; i = i + 1) $display("PCRX %02x", got[i]);
      if (ngot < gbase + 2 || got[ngot - 2] != "S")
        fail("TRAILER", "no 'S' + status trailer at the run's end");
      st = got[ngot - 1];
      cmd_q;
      $display("STATUS st=%02x runst=%02x fl=%0d npush=%0d late=%0d",
               rb[12], rb[13], {rb[9], rb[10]}, dut.npush, rb[13][5]);
      if (rb[12] != st) fail("STATUS", "the readback's status differs from the trailer's");
      if (rb[12][1]) fail("UNDERRUN", "status bit 1: a lane underran -- the run does not count");
      if (rb[12][4]) fail("TXFULL", "status bit 4: the feeder pushed onto a full queue (sticky TX-full)");
      if (rb[12][5]) fail("CFGERR", "status bit 5: the chip refused the program (CONFIG_ERR)");
      if (rb[13][5]) fail("LATE", "the feeder pushed after an entry's cycle");
      if (rb[13][6]) fail("OVF", "the glue's PC FIFO overflowed");
      if (rb[13][0] || !rb[13][1]) fail("RUNST", "after the end: still live, or not marked ended");
      // ---- 5. a new load clears the table ----
      if (reload) begin
        cmd_load(rep); expect_rep(rep, "K", "RELOAD", "a second load");
        tb_tbl_ok = 1'b0;
        cmd_q;
        if ({rb[1], rb[2], rb[3], rb[4], rb[5], rb[6], rb[7], rb[8]} != 64'd0 || rb[13][3])
          fail("RELOAD", "a new load did not clear the table");
        else $display("  a new load cleared the table");
      end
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
    $display("DUMPN %0d", nd);
    $display("BENCH-MON fails=%0d", mfails);
    if (fails == 0) $display("BENCH-CORE: ok -- refusals, load, table, feed, run, readback");
    $display("END");
    $finish;
  end
endmodule
`default_nettype wire
