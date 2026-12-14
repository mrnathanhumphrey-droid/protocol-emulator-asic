/* tb_crc.v -- the CRC unit (opcode 15, Nathan 12-06, docs/CRC_DESIGN.md).
 *
 * ONE RUN PER INVOCATION; `test/run_crc.py` builds the images and judges every line
 * below against test/crc_model.py (and test/symgen_model.py for the SER arms). The
 * bench drives and records, it judges nothing.
 *
 *   +IMG=<hex>      the image
 *   +NCYC=<n>       cycles to record after run entry
 *   +FEEDN=<n>      feed TX queue 0 with n bytes (1..16), cycling, from
 *   +FEEDH=<hex>      a hex string, the FIRST byte leftmost
 *   +RXN=<n>        drive n bits on uio[2] (idle HIGH) from cycle +RXT, +RXD cycles a
 *   +RXH=<hex>        bit, the FIRST bit the MOST significant of the n-bit value
 *   +QUIESCENT      nothing is meant to retire (a refusal arm)
 *   +IMG2=<hex>     OPTIONAL SECOND PHASE (12-07, the coverage of the unit's state after use):
 *                   after the first window the host feed stops, the chip is RESET (rst_n low,
 *                   the image reloaded -- the reset is the only way the unit's owner and
 *                   configuration return to 0) and this image runs for +NCYC2 cycles, with an
 *                   RX peer from +RXN2 / +RXH2 / +RXT2 / +RXD2 (no host feed in phase 2)
 *
 * Prints, cycles counted from run entry:
 *   EV <c> <oe3..0> <out3..0>   every change of uio[3:0]'s drive
 *   CF <c> <byte>               every byte the CRC unit folds in (wire order)
 *   CT <c> <byte>               every byte it emits / checks (the staged byte, wire order)
 *   SG <c> <byte>               every symbol-generator load (host order)
 *   RX <c> <data> <lane>        every received byte
 *   FLT cfg=<0|1> ovr=<0|1> und=<lane mask> badop=<0|1>   the fault flags at the end
 *   CRC reg=<hex> bad=<0|1> n=<n>             the unit at the end
 *   END
 * and, with +IMG2, a line `PHASE 2` and the same lines again for the second window.
 */

`default_nettype none
`timescale 1ns / 1ps

`include "test/imgload.vh"
`include "test/imgpatch.vh"
module tb_crc;

  reg        clk = 0, rst_n = 0, ena = 1;
  reg  [7:0] ui_in = 8'h00;
  reg  [7:0] uio_drv = 8'h00;
  reg  [7:0] uio_oe_tb = 8'h00;
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [7:0] uio_in;

  wire [7:0] ob_oe  = uio_oe_tb;
  wire [7:0] ob_val = uio_drv;
`include "test/od_bus.vh"

  `include "test/pe_clock.vh"

  always #(PE_CLK_HALF_NS) clk = ~clk;

`include "test/store_filler.vh"
  localparam integer IMG_MAX = PE_STORE_BYTES;
  reg [7:0] img [0:IMG_MAX-1];
  integer   img_bytes;
  reg [8*256-1:0] imgfile;

  localparam integer PIN_PROG = 7;
  localparam integer PIN_PTR  = 5;
  localparam integer PIN_WR   = 6;

  integer i, k, cyc, ncyc, feedn, rxn, rxt, rxd, rb;
  reg [127:0] feedh;
  reg [511:0] rxh;
  reg [8*256-1:0] imgfile2;
  reg [7:0]   prev_drv;

`include "test/progress.vh"
  initial if ($test$plusargs("QUIESCENT")) pg_quiescent_ok = 1'b1;
`include "test/host_feed.vh"

  task load_and_run;
    begin
      @(negedge clk);
      ui_in = 8'h00; uio_oe_tb = 8'h00; uio_drv = 8'h00;
      rst_n = 0;
      repeat (4) @(posedge clk);
      @(negedge clk); rst_n = 1;
      @(posedge clk);
      @(negedge clk); ui_in[PIN_PROG] = 1'b1;
      uio_oe_tb = 8'hFF;
      repeat (3) @(posedge clk); @(negedge clk); ui_in[PIN_PTR] = 1'b1; repeat (3) @(posedge clk);
      @(negedge clk); ui_in[PIN_PTR] = 1'b0; repeat (3) @(posedge clk);
      for (i = 0; i < img_bytes; i = i + 1) begin
        @(negedge clk); uio_drv = img[i];
        @(posedge clk); @(posedge clk);
        @(negedge clk); ui_in[PIN_WR] = 1'b1;
        @(posedge clk); @(posedge clk); @(posedge clk);
        @(negedge clk); ui_in[PIN_WR] = 1'b0;
        @(posedge clk);
      end
      // RUN: the bench drives only uio[2] (the RX peer, idle HIGH)
      @(negedge clk); ui_in[PIN_PROG] = 1'b0;
      uio_oe_tb = 8'h04;
      uio_drv   = 8'hFF;
    end
  endtask

  initial begin
    if (!$value$plusargs("IMG=%s", imgfile)) imgfile = "none";
    if (!$value$plusargs("NCYC=%d", ncyc)) ncyc = 4000;
    if (!$value$plusargs("FEEDN=%d", feedn)) feedn = 0;
    if (!$value$plusargs("FEEDH=%h", feedh)) feedh = 128'h0;
    if (!$value$plusargs("RXN=%d", rxn)) rxn = 0;
    if (!$value$plusargs("RXH=%h", rxh)) rxh = 512'h0;
    if (!$value$plusargs("RXT=%d", rxt)) rxt = 400;
    if (!$value$plusargs("RXD=%d", rxd)) rxd = 24;
    $readmemh(imgfile, img);
    `PE_REQUIRE_IMG_LOADED(imgfile)
    `PE_APPLY_IMG_PATCHES(img)
    img_bytes = 0;
    for (i = 0; i < IMG_MAX; i = i + 1)
      if (^img[i] !== 1'bx) img_bytes = i + 1;
    hf_init;
    if (feedn > 0) begin
      hf_n(0, feedn);
      for (i = 0; i < feedn; i = i + 1) hf_put(0, i, feedh[8 * (feedn - 1 - i) +: 8]);
    end
    load_and_run;
    if (feedn > 0) hf_en = 1'b1;
    run_window;
    if ($value$plusargs("IMG2=%s", imgfile2)) begin
      // phase 2: stop the feed (the feeder pushes only into masked-in queues), let a push in
      // flight finish, then reset, reload and run the second image
      hf_mask = 4'b0000;
      repeat (40) @(negedge clk);
      hf_en = 1'b0;
      if (!$value$plusargs("NCYC2=%d", ncyc)) ncyc = 4000;
      if (!$value$plusargs("RXN2=%d", rxn)) rxn = 0;
      if (!$value$plusargs("RXH2=%h", rxh)) rxh = 512'h0;
      if (!$value$plusargs("RXT2=%d", rxt)) rxt = 400;
      if (!$value$plusargs("RXD2=%d", rxd)) rxd = 24;
      for (i = 0; i < IMG_MAX; i = i + 1) img[i] = 8'hxx;
      $readmemh(imgfile2, img);
      begin : phase2_img
        `PE_REQUIRE_IMG_LOADED(imgfile2)
      end
      img_bytes = 0;
      for (i = 0; i < IMG_MAX; i = i + 1)
        if (^img[i] !== 1'bx) img_bytes = i + 1;
      $display("PHASE 2");
      load_and_run;
      run_window;
    end
    $finish;
  end

  task run_window;
    begin
    cyc = 0;
    prev_drv = {uio_oe[3:0], uio_out[3:0]};
    for (k = 0; k < ncyc; k = k + 1) begin
      @(posedge clk); cyc = cyc + 1;
      if ({uio_oe[3:0], uio_out[3:0]} !== prev_drv)
        $display("EV %0d %b %b", cyc, uio_oe[3:0], uio_out[3:0]);
      prev_drv = {uio_oe[3:0], uio_out[3:0]};
      if (dut.u_eng.crc_fold === 1'b1)
        $display("CF %0d %0d", cyc, dut.u_eng.crc_fbyte);
      if (dut.u_eng.crc_take === 1'b1)
        $display("CT %0d %0d", cyc, dut.u_eng.crc_stg);
      if (dut.u_eng.sg_ld === 1'b1)
        $display("SG %0d %0d", cyc, dut.u_eng.sg_byte);
      if (dut.u_eng.rx_push === 1'b1)
        $display("RX %0d %0d %0d", cyc, dut.u_eng.rx_data, dut.u_eng.rx_lane);
      // the RX peer: rxn bits from cycle rxt, rxd cycles each, first bit = rxh[rxn-1]
      @(negedge clk);
      if (rxn > 0 && cyc >= rxt && cyc < rxt + rxn * rxd && ((cyc - rxt) % rxd) == 0) begin
        rb = (cyc - rxt) / rxd;
        uio_drv[2] = rxh[rxn - 1 - rb];
      end
      if (rxn > 0 && cyc == rxt + rxn * rxd) uio_drv[2] = 1'b1;
    end
    $display("FLT cfg=%0d ovr=%0d und=%b badop=%0d", dut.u_eng.config_err_m, dut.u_eng.sticky_ovr_m,
             dut.u_eng.lane_underrun_m, dut.bad_op);
    $display("CRC reg=%h bad=%0d n=%0d", dut.u_eng.crc_reg, dut.u_eng.crc_bad, dut.u_eng.crc_n);
    $display("END");
    end
  endtask

  parameter integer SPL_CFG = 2;
  // the fallback rung (run_crc's EN_CRC = 0 arm: the loader refuses opcode 15)
  parameter integer EN_CRC_CFG = 1;

  tt_um_protocol_emulator #(.SPL(SPL_CFG), .EN_CRC(EN_CRC_CFG)) dut (
      .ui_in(ui_in), .uo_out(uo_out),
      .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
      .ena(ena), .clk(clk), .rst_n(rst_n)
  );

endmodule

`default_nettype wire
