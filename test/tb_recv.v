// tb_recv -- CLOCK RECOVERY: the recovered receive against an off-nominal peer (Wilson 11-26).
// One chip; a PEER drives uio3 with ONE long NRZ frame (bits from +BITS=<file>, one 0/1 per
// line, LSB-first bytes) at a bit time of BITP cycles x (1 + ERR/1000), in REAL time, so an
// off-nominal rate drifts across the clock grid. The bench logs every RX byte the engine pushes
// (lane and data, read at the engine's own push), for run_recv.py to compare with what was sent.
//   +IMG=<image> +NBYTES=<n> +OUT=<log> +BITS=<bit file> +BITP=<cycles> +ERR=<per-mille>
//   +START=<cycle the frame starts> +NCYC=<n>
//   optional +GBIT=<k> +GOFF=<c> +GLEN=<c>: a GLITCH -- bit k's level inverted for GLEN cycles from
//   GOFF cycles into it (run_can.py's SJW-clamp must-fire: a dominant spike off the bit grid).
// Log: R <cycle> <lane> <byte>, and a final S cycles=<n> live1=<0|1> cfg=<0|1> crc=<0|1>
// serr=<0|1> vo=<uio[0] out> voe=<uio[0] oe>.
`timescale 1ns / 1ps

`include "test/imgload.vh"
module tb_recv;

  reg        clk = 0, rst_n = 0, ena = 1;
  reg  [7:0] ui_in = 8'h00, uio_drv = 8'hFF;
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [7:0] uio_in = (uio_oe & uio_out) | (~uio_oe & uio_drv);

`include "test/store_filler.vh"
  localparam integer IMG_MAX = PE_STORE_BYTES;
  localparam integer PIN_PROG = 7, PIN_PTR = 5, PIN_WR = 6, P_RX = 3;
  localparam integer NB_MAX = 4096;

  reg  [7:0] img [0:IMG_MAX-1];
  reg        bits [0:NB_MAX-1];
  integer    pk;
  integer    img_bytes, i, ncyc, fd, nbits, bitp, err, start, cyc = 0;
  integer    gbit, goff, glen;
  reg [8*256-1:0] imgfile, outfile, bitfile;
  reg        running = 1'b0;
  real       tbit;

  `include "test/pe_clock.vh"

  always #(PE_CLK_HALF_NS) clk = ~clk;

`ifdef TB_REC_MASK
  tt_um_protocol_emulator #(.SPL(2), .REC_MASK(`TB_REC_MASK)) dut (
`else
  tt_um_protocol_emulator #(.SPL(2)) dut (
`endif
      .ui_in(ui_in), .uo_out(uo_out),
      .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
      .ena(ena), .clk(clk), .rst_n(rst_n)
  );

`include "test/progress.vh"

  always @(posedge clk) if (running) begin
    cyc <= cyc + 1;
    if (dut.u_eng.rx_push) $fdisplay(fd, "R %0d %0d %0d", cyc, dut.u_eng.rx_lane, dut.u_eng.rx_data);
  end

  // the PEER: idle high, then the frame in real time from cycle START
  initial begin : peer
    wait (running);
    while (cyc < start) @(negedge clk);
    #(PE_CLK_HALF_NS / 3.0);                      // never on a clock edge
    for (pk = 0; pk < nbits; pk = pk + 1) begin
      uio_drv[P_RX] = bits[pk];
      if (pk == gbit) begin
        #(2.0 * PE_CLK_HALF_NS * goff);  uio_drv[P_RX] = ~bits[pk];
        #(2.0 * PE_CLK_HALF_NS * glen);  uio_drv[P_RX] = bits[pk];
        #(tbit - 2.0 * PE_CLK_HALF_NS * (goff + glen));
      end else
        #(tbit);
    end
    uio_drv[P_RX] = 1'b1;
  end

  initial begin
    if (!$value$plusargs("IMG=%s", imgfile)) begin $display("tb_recv: FATAL -- +IMG required"); $finish; end
    if (!$value$plusargs("NBYTES=%d", img_bytes)) begin $display("tb_recv: FATAL -- +NBYTES required"); $finish; end
    if (!$value$plusargs("OUT=%s", outfile)) begin $display("tb_recv: FATAL -- +OUT required"); $finish; end
    if (!$value$plusargs("BITS=%s", bitfile)) begin $display("tb_recv: FATAL -- +BITS required"); $finish; end
    if (!$value$plusargs("BITP=%d", bitp)) bitp = 120;
    if (!$value$plusargs("ERR=%d", err)) err = 0;
    if (!$value$plusargs("GBIT=%d", gbit)) gbit = -1;
    if (!$value$plusargs("GOFF=%d", goff)) goff = 0;
    if (!$value$plusargs("GLEN=%d", glen)) glen = 0;
    if (!$value$plusargs("START=%d", start)) start = 400;
    if (!$value$plusargs("NCYC=%d", ncyc)) ncyc = 20000;
    if (!$value$plusargs("NBITS=%d", nbits)) begin $display("tb_recv: FATAL -- +NBITS required"); $finish; end
    tbit = 2.0 * PE_CLK_HALF_NS * bitp * (1.0 + err / 1000.0);
    $readmemh(imgfile, img);
    $readmemb(bitfile, bits);
    begin : chk_img
      `PE_REQUIRE_IMG_LOADED(imgfile)
    end
    fd = $fopen(outfile, "w");
    repeat (4) @(negedge clk);
    rst_n = 1;
    @(negedge clk);
    ui_in[PIN_PROG] = 1'b1;
    repeat (3) @(negedge clk); ui_in[PIN_PTR] = 1'b1; repeat (3) @(negedge clk);
    ui_in[PIN_PTR] = 1'b0; repeat (3) @(negedge clk);
    for (i = 0; i < img_bytes; i = i + 1) begin
      uio_drv = img[i];
      @(negedge clk); @(negedge clk);
      ui_in[PIN_WR] = 1'b1;
      @(negedge clk); @(negedge clk); @(negedge clk);
      ui_in[PIN_WR] = 1'b0;
      @(negedge clk);
    end
    ui_in[PIN_PROG] = 1'b0;
    uio_drv = 8'hFF;
    running = 1'b1;
    while (cyc < ncyc) @(negedge clk);
    running = 1'b0;
    // vo / voe: uio[0] as the program left it (run_can's verdict images branch on VPIN 13 / 14
    // and drive the verdict there, 12-07)
    $fdisplay(fd, "S cycles=%0d live1=%0d cfg=%0d crc=%0d serr=%0d vo=%0d voe=%0d", cyc, dut.u_eng.l_live[1],
              dut.u_eng.config_err, dut.u_eng.can_crc_ok, dut.u_eng.can_serr, uio_out[0], uio_oe[0]);
    $fclose(fd);
    $finish;
  end
endmodule
