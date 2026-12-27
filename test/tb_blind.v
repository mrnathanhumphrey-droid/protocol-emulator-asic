// tb_blind -- the blind test's PUSH RECORDER (12-26): one chip, one image, test/host_feed.vh on queue 0, for the
// fast simulator (tb_t0 + fpga/sim/pushlog_mon.v on iverilog take ~100 s for a trial's 8 ms; the bench waits on it).
//   +IMG=<image> +FEED=<bytes, one hex per line> +OUT=<log> +NCYC=<cycles after the release>
// The log, in fpga/sim/pushlog_mon.v's own time base (m counts rising edges from 1 at the first that sees PROG low;
// the switchboard's release edge is m = 0):
//   PUSH <k> <tag> <byte>   k = the edge at which the high nibble was set
//   PINS <m> <uo_out> <uio lines>   at every change (sampled on the falling edge after): the uio lines pulled up
//   DONE underrun=<b> full=<b> loadbad=<n>
// fpga/host/blind_bench.py `selfcheck` compares its pushes and edges with tb_t0 + pushlog_mon entry by entry.
`timescale 1ns / 1ps

`include "test/imgload.vh"
`define HF_PAT_N 4096
module tb_blind;
  reg        clk = 0, rst_n = 0, ena = 1;
  reg  [7:0] ui_in = 8'h00, uio_drv = 8'h00;
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [7:0] uio_in = (uio_oe & uio_out) | (~uio_oe & uio_drv);
`include "test/store_filler.vh"
  localparam integer IMG_MAX = PE_STORE_BYTES;
  localparam integer PIN_PROG = 7, PIN_PTR = 5, PIN_WR = 6;
  reg  [7:0] img [0:IMG_MAX-1];
  integer    img_bytes = IMG_MAX, i, ncyc, fd, ffd, r, nfeed, loadbad;
  reg [8*256-1:0] imgfile, outfile, feedfile;
  reg [7:0]  fb;

  `include "test/pe_clock.vh"
  always #(PE_CLK_HALF_NS) clk = ~clk;   // the target's clock, never typed

  tt_um_protocol_emulator #(.SPL(2)) dut (
      .ui_in(ui_in), .uo_out(uo_out),
      .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
      .ena(ena), .clk(clk), .rst_n(rst_n)
  );
`include "test/progress.vh"
`include "test/host_feed.vh"

  reg        armed = 1'b0, prog_q = 1'b0, wr_q = 1'b0, lo = 1'b0;
  integer    m = 0, k_hi = 0;
  reg  [3:0] hi;
  reg  [1:0] tag;
  reg  [15:0] pins_q;
  always @(posedge clk) begin
    if (prog_q && !ui_in[7]) begin armed = 1'b1; m = 1; end
    else if (armed) m = m + 1;
    if (armed && ui_in[6] && !wr_q) begin
      if (!lo) begin hi = ui_in[4:1]; tag = {ui_in[5], ui_in[0]}; k_hi = m - 3; lo = 1'b1; end
      else begin $fdisplay(fd, "PUSH %0d %0d %02x", k_hi, tag, {hi, ui_in[4:1]}); lo = 1'b0; end
    end
    prog_q = ui_in[7];
    wr_q   = ui_in[6];
  end
  always @(negedge clk) if (armed) begin
    if (m == 1 || {uo_out, uio_in} != pins_q) $fdisplay(fd, "PINS %0d %02x %02x", m, uo_out, uio_in);
    pins_q = {uo_out, uio_in};
  end

  initial begin
    if (!$value$plusargs("IMG=%s", imgfile)) begin $display("tb_blind: FATAL -- +IMG required"); $finish; end
    if (!$value$plusargs("OUT=%s", outfile)) begin $display("tb_blind: FATAL -- +OUT required"); $finish; end
    if (!$value$plusargs("FEED=%s", feedfile)) begin $display("tb_blind: FATAL -- +FEED required"); $finish; end
    if (!$value$plusargs("NCYC=%d", ncyc)) begin $display("tb_blind: FATAL -- +NCYC required"); $finish; end
    $readmemh(imgfile, img);
    begin : chk_img
      `PE_REQUIRE_IMG_LOADED(imgfile)
    end
    hf_init;
    nfeed = 0;
    ffd = $fopen(feedfile, "r");
    while (!$feof(ffd) && nfeed < HF_PAT) begin
      r = $fscanf(ffd, "%h\n", fb);
      if (r == 1) begin hf_put(0, nfeed, fb); nfeed = nfeed + 1; end
    end
    $fclose(ffd);
    if (nfeed > 0) hf_n(0, nfeed);
    fd = $fopen(outfile, "w");
    repeat (4) @(negedge clk);
    rst_n = 1;
    @(negedge clk);
    ui_in[PIN_PROG] = 1'b1;
    repeat (3) @(negedge clk); ui_in[PIN_PTR] = 1'b1; repeat (3) @(negedge clk);
    ui_in[PIN_PTR] = 1'b0; repeat (3) @(negedge clk);
    for (i = 0; i < IMG_MAX; i = i + 1) begin
      uio_drv = img[i];
      @(negedge clk); @(negedge clk);
      ui_in[PIN_WR] = 1'b1;
      @(negedge clk); @(negedge clk); @(negedge clk);
      ui_in[PIN_WR] = 1'b0;
      @(negedge clk);
    end
    loadbad = 0;
    for (i = 0; i < IMG_MAX; i = i + 1)
      if (dut.u_store.g_mem.peek(i[8:0]) !== img[i]) loadbad = loadbad + 1;
    ui_in[PIN_PROG] = 1'b0;
    uio_drv = 8'hFF;
    hf_en = (nfeed > 0);
    while (m < ncyc) @(negedge clk);
    $fdisplay(fd, "DONE underrun=%b full=%0d loadbad=%0d", dut.u_eng.lane_underrun, dut.tx_full_sticky, loadbad);
    $fclose(fd);
    $finish;
  end
endmodule
