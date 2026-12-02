/* tb_pair.v -- v2 primitive 3, bundle 2 (Wilson 11-08): the complementary pin
 * pair, SHIFTI, and the self-timed byte.
 *
 * ONE RUN PER INVOCATION; `test/run_pair.py` builds the images, predicts every
 * line below (its golden) and compares exactly. The bench drives and records,
 * it judges nothing.
 *
 *   +IMG=<hex>    the image
 *   +NCYC=<n>     cycles to record after run entry
 *   +FEED=<0|1>   feed TX queue 0 with the bytes A5 3C 96 0F (host_feed.vh)
 *   +RXB=<byte>   drive a UART-shaped byte on uio[2] (start 0, 8 bits LSB
 *   +RXT=<c>        first, stop 1) from cycle c, +RXD=<d> cycles a bit
 *   +SGLD         also print the symbol generator's load strobes (run_symgen's
 *                 T9 latency arms, RTL-10)
 *   +FLMON        also print every flag count's move (run_flags' T11 arms, RTL-10)
 *
 * Prints, cycles counted from run entry:
 *   EV <c> <oe1><oe0> <out1><out0>   every change of uio[1:0]'s drive
 *   CB <c> <l_ckbit[0]>              every change of lane 0's bit counter
 *   RX <c> <data> <lane>             every received byte
 *   SG <c>                           every SER load strobe (+SGLD only)
 *   FP <c> <f> / FC <c> <f>          flag f's posted / consumed count moved (+FLMON only)
 *   END
 */

`default_nettype none
`timescale 1ns / 1ps

`include "test/imgload.vh"
`include "test/imgpatch.vh"
module tb_pair;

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

  integer i, k, cyc, ncyc, feed, rxb, rxt, rxd, sgld, flmon, fq;
  reg [2:0] fl_pq [0:7];
  reg [2:0] fl_cq [0:7];
  reg [3:0] prev_drv;
  reg [3:0] prev_cb;

  // Included ABOVE the stimulus (as every other bench does): the `initial`
  // below assigns `hf_en`, and the pinned iverilog rejects a use before its
  // declaration. `progress.vh` first: `host_feed.vh` drives its `pg_pushing`.
`include "test/progress.vh"

  // QUIESCENT BY DECLARATION (the coverage sweep, 11-20): run_symgen's non-owner SER
  // arm is a refusal -- config_err before any action retires -- so progress.vh's
  // vacuity rule would read it as "nothing to check". The runner declares it with
  // +QUIESCENT, the same pattern as tb_arm2 / tb_equiv / tb_status / tb_reload.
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
    if (!$value$plusargs("NCYC=%d", ncyc)) ncyc = 2000;
    if (!$value$plusargs("FEED=%d", feed)) feed = 0;
    if (!$value$plusargs("RXB=%d", rxb)) rxb = -1;
    if (!$value$plusargs("RXT=%d", rxt)) rxt = 200;
    if (!$value$plusargs("RXD=%d", rxd)) rxd = 40;
    sgld = $test$plusargs("SGLD");
    flmon = $test$plusargs("FLMON");
    $readmemh(imgfile, img);
    `PE_REQUIRE_IMG_LOADED(imgfile)
    `PE_APPLY_IMG_PATCHES(img)
    img_bytes = 0;
    for (i = 0; i < IMG_MAX; i = i + 1)
      if (^img[i] !== 1'bx) img_bytes = i + 1;
    hf_init;
    if (feed) hf_set(0, 8'hA5, 8'h3C, 8'h96, 8'h0F);
    load_and_run;
    if (feed) hf_en = 1'b1;
    cyc = 0;
    prev_drv = {uio_oe[1:0], uio_out[1:0]};
    prev_cb  = dut.u_eng.l_ckbit[0];
    for (k = 0; k < ncyc; k = k + 1) begin
      @(posedge clk); cyc = cyc + 1;
      if ({uio_oe[1:0], uio_out[1:0]} !== prev_drv)
        $display("EV %0d %b%b %b%b", cyc, uio_oe[1], uio_oe[0], uio_out[1], uio_out[0]);
      prev_drv = {uio_oe[1:0], uio_out[1:0]};
      if (dut.u_eng.l_ckbit[0] !== prev_cb)
        $display("CB %0d %0d", cyc, dut.u_eng.l_ckbit[0]);
      prev_cb = dut.u_eng.l_ckbit[0];
      if (dut.u_eng.rx_push === 1'b1)
        $display("RX %0d %0d %0d", cyc, dut.u_eng.rx_data, dut.u_eng.rx_lane);
      if (sgld != 0 && dut.u_eng.sg_ld === 1'b1)
        $display("SG %0d", cyc);
      if (flmon != 0)
        for (fq = 0; fq < 8; fq = fq + 1) begin
          if (cyc > 1 && dut.u_eng.fl_post[fq] !== fl_pq[fq]) $display("FP %0d %0d", cyc, fq);
          if (cyc > 1 && dut.u_eng.fl_cons[fq] !== fl_cq[fq]) $display("FC %0d %0d", cyc, fq);
          fl_pq[fq] = dut.u_eng.fl_post[fq];
          fl_cq[fq] = dut.u_eng.fl_cons[fq];
        end
      // the RX peer: a start bit, 8 data bits LSB first, a stop bit
      @(negedge clk);
      if (rxb >= 0) begin
        if (cyc == rxt) uio_drv[2] = 1'b0;
        if (cyc > rxt && cyc <= rxt + 8 * rxd && ((cyc - rxt) % rxd) == 0)
          uio_drv[2] = (rxb >> ((cyc - rxt) / rxd - 1)) & 1;
        if (cyc == rxt + 9 * rxd) uio_drv[2] = 1'b1;
      end
    end
    // the engine's two fault flags at the end (run_symgen's refusal arms read them)
    $display("FLT cfg=%0d ovr=%0d", dut.u_eng.config_err_m, dut.u_eng.sticky_ovr_m);
    $display("END");
    $finish;
  end

  parameter integer SPL_CFG = 2;

  tt_um_protocol_emulator #(.SPL(SPL_CFG)) dut (
      .ui_in(ui_in), .uo_out(uo_out),
      .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
      .ena(ena), .clk(clk), .rst_n(rst_n)
  );

endmodule

`default_nettype wire
