/* tb_glue_song.v -- THE CONTENT ENGINE ALONE, AT THE FULL SONG'S LENGTH (12-21, a2/glue-repeat).
 *
 * pe_bench_song (fpga/rtl/pe_bench_core.v, the same module the glue instantiates) driven the way
 * pe_bench_core's feeder drives it -- the byte taken at the push's start, the side effect (`go`)
 * one cycle later -- in the EXACT push order of the melody's feed: entries 0..N-1 once, then
 * LP..N-1 per pass (the glue's LOOP). Only the time BETWEEN pushes is shortened (4 cycles, not the
 * 14..312 of the run): the engine has no clock of its own -- it advances on pushes -- so its bytes
 * depend on the push ORDER only (the full-chip run, fpga/sim/run_glue_song.py, checks the times).
 * The RAMs are written through the module's own write ports from the 'M' payload, as the parser
 * does (the parser itself is checked in the full-chip runs).
 *
 *   +SONG=<hex> +SONGN=n   the 'M' payload (AH AL NS scenes NH NL entries), one byte a line
 *   +ORD=<hex> +ORDN=n     the feed's entries, 2 bytes each: {kind, byte}; kind 0 = I2S SYN,
 *                          1 = DMX SYN, 2 = DMX literal, 3 = I2S literal (the mark is not listed)
 *   +LP=<n>                the loop point;   +NPASS=<n>  passes after the first
 *   +OUTI=<file> +OUTD=<file>   every I2S / DMX pushed byte, in order (binary)
 * Prints SONG-TB pushes=<n> i2s=<n> dmx=<n> cycles=<n>.
 */
`default_nettype none
`timescale 1ns / 1ps
module tb_glue_song;
  parameter integer MF = 0;
  reg clk = 0, rst_n = 0;
  `include "fpga/sim/fpga_clock.vh"
  always #(PE_CLK_HALF_NS) clk = ~clk;   // the target's clock, never typed (the engine counts pushes, not time)
  integer ncyc = 0;
  always @(posedge clk) ncyc <= ncyc + 1;

  reg         start = 0, sng_we = 0, scr_we = 0, go = 0;
  reg  [7:0]  sng_wa = 0, scr_wa = 0, scr_wd = 0, sel = 0, go_sel = 0;
  reg  [52:0] sng_wd = 0;
  reg  [8:0]  song_len = 1;
  reg  [15:0] amp = 0;
  reg  [4:0]  sc_n = 0;
  wire [7:0]  byte_o;
  pe_bench_song #(.MF(MF)) dut (
      .clk(clk), .rst_n(rst_n), .start(start), .song_len(song_len), .amp(amp), .sc_n(sc_n),
      .sng_we(sng_we), .sng_wa(sng_wa), .sng_wd(sng_wd), .scr_we(scr_we), .scr_wa(scr_wa),
      .scr_wd(scr_wd), .sel(sel), .byte_o(byte_o), .go(go), .go_sel(go_sel));

  reg  [7:0] sdb [0:8191];
  reg  [7:0] ord [0:4095];
  integer songn, ordn, lp, npass, i, k, p, ns, ne, fi, fd, ni, nd, np, e0;
  reg [8*256-1:0] songfile, ordfile, outi, outd;
  reg  [7:0] kind, b;

  task push(input [7:0] kd, input [7:0] bv);
    begin
      @(negedge clk); sel = bv;
      @(negedge clk);                               // the feeder registers the byte at the push's start
      b = (kd == 0 || kd == 1) ? byte_o : bv;
      if (kd == 0 || kd == 3) begin $fwrite(fi, "%c", b); ni = ni + 1; end
      else begin $fwrite(fd, "%c", b); nd = nd + 1; end
      if (kd == 0 || kd == 1) begin go = 1; go_sel = bv; end
      @(negedge clk); go = 0;
      @(negedge clk);
      np = np + 1;
    end
  endtask

  initial begin
    if (!$value$plusargs("SONGN=%d", songn)) songn = 0;
    if (!$value$plusargs("SONG=%s", songfile)) songn = 0;
    if (!$value$plusargs("ORDN=%d", ordn)) ordn = 0;
    if (!$value$plusargs("ORD=%s", ordfile)) ordn = 0;
    if (!$value$plusargs("LP=%d", lp)) lp = 0;
    if (!$value$plusargs("NPASS=%d", npass)) npass = 0;
    if (!$value$plusargs("OUTI=%s", outi)) outi = "song_i2s.bin";
    if (!$value$plusargs("OUTD=%s", outd)) outd = "song_dmx.bin";
    if (songn == 0 || ordn == 0) begin $display("*** SONG-TB: need +SONG/+SONGN and +ORD/+ORDN"); $finish; end
    $readmemh(songfile, sdb, 0, songn - 1);
    $readmemh(ordfile, ord, 0, 2 * ordn - 1);
    fi = $fopen(outi, "wb"); fd = $fopen(outd, "wb");
    ni = 0; nd = 0; np = 0;
    repeat (4) @(posedge clk); rst_n = 1;
    // ---- the RAMs, through the write ports (the parser's order) ----
    amp = {sdb[0], sdb[1]}; ns = sdb[2]; sc_n = ns[4:0];
    for (i = 0; i < 16 * ns; i = i + 1) begin
      @(negedge clk); scr_we = 1; scr_wa = i[7:0]; scr_wd = sdb[3 + i];
    end
    @(negedge clk); scr_we = 0;
    k = 3 + 16 * ns;
    ne = {sdb[k], sdb[k + 1]}; song_len = ne[8:0]; k = k + 2;
    for (i = 0; i < ne; i = i + 1) begin
      e0 = k + 8 * i;
      @(negedge clk); sng_we = 1; sng_wa = i[7:0];
      sng_wd = {sdb[e0][0], sdb[e0 + 1][3:0], sdb[e0 + 2], sdb[e0 + 3], sdb[e0 + 4],
                sdb[e0 + 5], sdb[e0 + 6], sdb[e0 + 7]};
    end
    @(negedge clk); sng_we = 0;
    // ---- 'G': start, then the pushes ----
    @(negedge clk); start = 1; @(negedge clk); start = 0;
    repeat (4) @(negedge clk);
    for (i = 0; i < ordn; i = i + 1) push(ord[2 * i], ord[2 * i + 1]);
    for (p = 0; p < npass; p = p + 1)
      for (i = lp; i < ordn; i = i + 1) push(ord[2 * i], ord[2 * i + 1]);
    $fclose(fi); $fclose(fd);
    $display("SONG-TB pushes=%0d i2s=%0d dmx=%0d cycles=%0d", np, ni, nd, ncyc);
    $finish;
  end
endmodule
`default_nettype wire
