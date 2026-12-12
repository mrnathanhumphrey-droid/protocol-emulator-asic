// tb_pit -- v2 PIT chunk 1: the SNIFF-mode capture, checked BIT FOR BIT against
// model/pit_capture_golden.py by test/run_pit_capture.py.
//   +IMG=<sniff image .hex> +NBYTES=512 +STIM=<stimulus> +OUT=<dump> +NCYC=<n>
// The stimulus: one line per uio change, "<cycles after the PIT starts> <hex>".
// The bench logs every change of the MASKED synchronised bus (dut.uio_q1) as
// "E <pit cycle> <hex changed-mask>" -- cycle 0 = the PIT's first cycle, the
// numbering pit_capture_golden.encode takes -- then dumps store 0..511 as
// "M <addr> <hex>".
`timescale 1ns / 1ps

`include "test/imgload.vh"
module tb_pit;

  reg        clk = 0, rst_n = 0, ena = 1;
  reg  [7:0] ui_in = 8'h00, uio_drv = 8'h00;
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [7:0] uio_in = (uio_oe & uio_out) | (~uio_oe & uio_drv);
`include "test/store_filler.vh"
  localparam integer IMG_MAX = PE_STORE_BYTES;
  localparam integer PIN_PROG = 7, PIN_PTR = 5, PIN_WR = 6;

  reg  [7:0] img [0:IMG_MAX-1];
  // stage 3's record writes 128..135 LAST (option (a), Wilson 11-05): the store
  // as that write starts, for the decoded-message check
  reg  [7:0] pre [0:IMG_MAX-1];
  reg        snap = 1'b0;
  integer    sa;
  always @(posedge clk) if (rst_n === 1'b1 && !snap && dut.u_s0.u_s12.s3_rec_wr === 1'b1) begin
    snap <= 1'b1;
    for (sa = 0; sa < IMG_MAX; sa = sa + 1) pre[sa] <= dut.u_store.g_mem.peek(sa[8:0]);
  end
  integer    img_bytes, i, ncyc, fd, sfd, pc = -1, a, n_st, st_cyc, st_val, r, s0wait;
  reg [8*256-1:0] imgfile, stimfile, outfile;
  reg [7:0]  prevq, mk;
  reg        done = 1'b0;

  `include "test/pe_clock.vh"

  always #(PE_CLK_HALF_NS) clk = ~clk;   // the target's clock, never typed

  tt_um_protocol_emulator #(.SPL(2)) dut (
      .ui_in(ui_in), .uo_out(uo_out),
      .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
      .ena(ena), .clk(clk), .rst_n(rst_n)
  );

  // the edge log, from the bench's own view of the synchronised bus
  // +RUNS=n (default 1; 11-17): run the PIT n times WITHOUT A RESET, PROG raised
  // and the image reloaded between runs (the host's re-run, docs/HOST_INTERFACE.md),
  // so (a) one-shot flags set in run 1 are seen to FALL (coverage) and (b) gate
  // pit-clk's two-run checks see stale state (Wilson 11-17: st_done). +STIM2=<f>:
  // runs 2.. play that stimulus instead (a different one: stale state that happens
  // to equal the fresh value shows). Only run 1 is logged (E / L / K lines); with
  // RUNS > 1 each run adds "R <run> <last cycle> <table cycle> <capture-done cycle>
  // <records> <edges> <store writes>"; the store is dumped after the last run.
  // RUNS=1 is the old bench, line for line.
  integer    runs, run_i = 0, n_edge = 0, n_wr = 0, cap_at = -1, cap_n = -1, tbl_at = -1;
  reg [8*256-1:0] stimfile2;
  reg        have_stim2 = 1'b0;
  // +IMG2=<f> (V21-8, 12-12): runs 2.. load this image instead of +IMG's -- the host re-running with a
  // different SNIFF image (a smaller prescale: the prescale latch must be REPLACED, not kept)
  reg [8*256-1:0] imgfile2;
  reg        have_img2 = 1'b0;
  reg  [7:0] img2 [0:IMG_MAX-1];
  always @(posedge clk) if (rst_n === 1'b1 && !done) begin
    if (dut.pit_run === 1'b1) begin
      mk = (dut.pit_mask == 8'h00) ? 8'hFF : dut.pit_mask;
      if (pc < 0) begin
        pc = 0;
        prevq = dut.uio_q1;
        // the starting levels the capture must write to byte 39 (Wilson 10-29)
        if (run_i == 0) $fdisplay(fd, "L %h", dut.uio_q1 & mk);
      end else begin
        pc = pc + 1;
        if (((dut.uio_q1 ^ prevq) & mk) != 8'h00) n_edge = n_edge + 1;
        if (dut.pit_we === 1'b1 || dut.s0_we === 1'b1) n_wr = n_wr + 1;
        if (dut.pit_cap_done === 1'b1 && cap_at < 0) begin cap_at = pc; cap_n = dut.pit_cap_n; end
        if (dut.u_s0.tbl_done === 1'b1 && tbl_at < 0) tbl_at = pc;
        if (run_i == 0 && ((dut.uio_q1 ^ prevq) & mk) != 8'h00)
          $fdisplay(fd, "E %0d %h", pc, (dut.uio_q1 ^ prevq) & mk);
        prevq = dut.uio_q1;
        // the clocked bus's second capture (Wilson 11-06): its cycle 0 -- an E at
        // a later cycle t is its edge t - K (gate pit-clk)
        if (run_i == 0 && dut.ck_arm === 1'b1) $fdisplay(fd, "K %0d", pc);
      end
    end
  end

  initial begin
    if (!$value$plusargs("IMG=%s", imgfile)) begin $display("tb_pit: FATAL -- +IMG required"); $finish; end
    if (!$value$plusargs("NBYTES=%d", img_bytes)) begin $display("tb_pit: FATAL -- +NBYTES required"); $finish; end
    if (!$value$plusargs("STIM=%s", stimfile)) begin $display("tb_pit: FATAL -- +STIM required"); $finish; end
    if (!$value$plusargs("OUT=%s", outfile)) begin $display("tb_pit: FATAL -- +OUT required"); $finish; end
    if (!$value$plusargs("NCYC=%d", ncyc)) ncyc = 200000;
    // +S0WAIT=1: end as soon as stage 0 (chunk 2) has written its table
    if (!$value$plusargs("S0WAIT=%d", s0wait)) s0wait = 0;
    if (!$value$plusargs("RUNS=%d", runs)) runs = 1;
    if ($value$plusargs("STIM2=%s", stimfile2)) have_stim2 = 1'b1;
    if ($value$plusargs("IMG2=%s", imgfile2)) have_img2 = 1'b1;
    $readmemh(imgfile, img);
    `PE_REQUIRE_IMG_LOADED(imgfile)
    if (have_img2) begin : img2_load
      $readmemh(imgfile2, img2);
      `PE_REQUIRE_IMG_LOADED(imgfile2)
    end
    fd = $fopen(outfile, "w");
    repeat (4) @(negedge clk);
    rst_n = 1;
    @(negedge clk);
    for (run_i = 0; run_i < runs; run_i = run_i + 1) begin
    if (run_i > 0) begin
      // between runs: PROG up, wait for the PIT to stop, then the next run's
      // cycle count starts again from its first cycle
      ui_in[PIN_PROG] = 1'b1;
      while (dut.pit_run !== 1'b0) @(negedge clk);
      pc = -1; n_edge = 0; n_wr = 0; cap_at = -1; cap_n = -1; tbl_at = -1;
    end
    ui_in[PIN_PROG] = 1'b1;
    repeat (3) @(negedge clk); ui_in[PIN_PTR] = 1'b1; repeat (3) @(negedge clk);
    ui_in[PIN_PTR] = 1'b0; repeat (3) @(negedge clk);
    for (i = 0; i < img_bytes; i = i + 1) begin
      uio_drv = (run_i > 0 && have_img2) ? img2[i] : img[i];
      @(negedge clk); @(negedge clk);
      ui_in[PIN_WR] = 1'b1;
      @(negedge clk); @(negedge clk); @(negedge clk);
      ui_in[PIN_WR] = 1'b0;
      @(negedge clk);
    end
    // a first line at a NEGATIVE cycle is the bus's level BEFORE the PIT
    // starts (the start-levels byte, coverage 10-29); otherwise the bus is 0
    if (run_i > 0 && have_stim2) sfd = $fopen(stimfile2, "r");
    else                         sfd = $fopen(stimfile, "r");
    if (sfd == 0) begin $display("tb_pit: FATAL -- run %0d: stimulus file did not open", run_i + 1); $finish; end
    st_cyc = 0;
    r = $fscanf(sfd, "%d %h\n", st_cyc, st_val);
    uio_drv = (r == 2 && st_cyc < 0) ? st_val[7:0] : 8'h00;
    ui_in[PIN_PROG] = 1'b0;
    ui_in = 8'h00;
    // wait for the PIT to start, then play the stimulus on its own clock
    while (pc < 0) @(negedge clk);
    if (r == 2 && st_cyc >= 0) begin
      while (pc < st_cyc) @(negedge clk);
      uio_drv = st_val[7:0];
    end
    while (!$feof(sfd)) begin
      r = $fscanf(sfd, "%d %h\n", st_cyc, st_val);
      if (r == 2) begin
        while (pc < st_cyc) @(negedge clk);
        uio_drv = st_val[7:0];
      end
    end
    $fclose(sfd);
    // S0WAIT=1: until stage 0's TABLE is written (gate pit-s0); S0WAIT=2: until
    // stages 1-2 are done too (gate pit-s12, Wilson 10-31); S0WAIT=0 (the
    // capture gate): until the capture has STOPPED AND WRITTEN ITS STATUS
    // (u_pit.st_done: drained, then bytes 2, 28, 29) -- it used to run on to
    // NCYC with nothing left to record (red-team 5, Wilson 11-05). Measured:
    // ending on `stopped` alone dumped quiet_budget before bytes 28/29 landed.
    while (pc < ncyc && !(s0wait == 1 && dut.u_s0.tbl_done === 1'b1)
                     && !(s0wait == 2 && dut.u_s0.done === 1'b1)
                     && !(s0wait == 0 && dut.u_pit.st_done === 1'b1)) @(negedge clk);
    if (runs > 1) $fdisplay(fd, "R %0d %0d %0d %0d %0d %0d %0d", run_i + 1, pc, tbl_at, cap_at, cap_n, n_edge, n_wr);
    end  // runs
    done = 1'b1;
    // the store settles before the dump: the LATCH store makes a write visible
    // one cycle later than flops (staged, then the next low half-cycle), so a
    // write in stage 0's last cycle would race a dump taken at once (pc is
    // frozen by `done`, so the count printed is unchanged)
    repeat (2) @(negedge clk);
    // the store's own view of each byte (both MEM_TYPE arms define peek)
    for (a = 0; a < IMG_MAX; a = a + 1)
      $fdisplay(fd, "M %0d %h", a, dut.u_store.g_mem.peek(a[8:0]));
    if (snap) for (a = 0; a < IMG_MAX; a = a + 1) $fdisplay(fd, "P %0d %h", a, pre[a]);
    $fdisplay(fd, "X stopped=%0d", dut.pit_stopped);
    $fdisplay(fd, "S s0done=%0d pc=%0d s12done=%0d", dut.u_s0.tbl_done, pc, dut.u_s0.done);
    $fclose(fd);
    $display("tb_pit: %0d PIT cycles -> %0s", pc, outfile);
    $finish;
  end
endmodule
