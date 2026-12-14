/* pushlog_mon.v -- RECORDS THE PUSH SCHEDULE of a tb_t0 run, for the bench switchboard's feeder
 * (docs/BENCH_SWITCHBOARD.md §2c; fpga/sim/bench_feed.py builds and runs it).
 *
 * A SECOND ROOT MODULE (`iverilog -s tb_t0 -s pushlog_mon`), so test/tb_t0.v and
 * test/host_feed.vh are not edited: it reads tb_t0's own `ui_in` and `clk` by absolute
 * hierarchical name, sampled at each rising edge (the chip's view: tb_t0 changes its pins on the
 * falling edge).
 *
 * THE TIME BASE (the switchboard's): offset 0 is the PROG fall that ends the load (tb_t0's
 * `cyc = 0`). With m = 1 at the first rising edge that sees PROG low, a nibble set at tb_t0's
 * falling edge N(k) is first seen at rising edge m = k + 1, and WR -- raised 2 falling edges after
 * the nibble (host_feed.vh hf_push_nib) -- is first seen high at m = k + 3. So a byte whose
 * high-nibble WR rise is seen at m was started at offset k = m - 3: the switchboard sets its high
 * nibble at its own clock edge k after the release, which the chip first sees at edge k + 1, the
 * same distance from PROG-low-seen as here.
 *
 * Prints, per byte pushed after the load:  PUSH <k> <tag> <byte hex>
 * and once at the PROG fall:              PUSHLOG-ARM <sim time>
 * ⚠ It reads the PINS, not host_feed.vh's counters: a push the chip would miss is still logged.
 * THE ROOT is tb_t0 unless `PUSHLOG_TOP names another bench that drives the chip's ui_in the same
 * way (12-10: -DPUSHLOG_TOP=tb_onewire, test/tb_onewire.v, for the 1-Wire arm).
 *
 * THE PACING PIN (12-13, the EDGE-PACED feed, docs/BENCH_SWITCHBOARD.md §2c): with +EDGEPIN=<n>
 * (a chip uio pin, 0..7) it also prints, at each change of tb_t0's RESOLVED uio_in[n] (the bus
 * line, as the board pad would carry it):   EDGE <j> <level>
 * j = the rising edge at which the chip changed it (the line is sampled on the falling edge after,
 * so there is no race with the chip's own flops), in the same time base as PUSH's k: m counts
 * rising edges from 1 at the first that sees PROG low, the glue's release edge being m = 0.
 * Only on tb_t0 (the default root): no other bench has the line.
 */
`timescale 1ns / 1ps
`ifndef PUSHLOG_TOP
`define PUSHLOG_TOP tb_t0
`define PUSHLOG_EDGES
`endif
module pushlog_mon;
  reg        armed = 1'b0, prog_q = 1'b0, wr_q = 1'b0, lo = 1'b0;
  integer    m = 0, k_hi = 0;
  reg  [3:0] hi;
  reg  [1:0] tag;
  always @(posedge `PUSHLOG_TOP.clk) begin
    if (prog_q && !`PUSHLOG_TOP.ui_in[7]) begin
      armed = 1'b1; m = 1; lo = 1'b0;
      $display("PUSHLOG-ARM %0t", $time);
    end else if (armed) m = m + 1;
    if (`PUSHLOG_TOP.ui_in[7]) armed = 1'b0;                 // a new load: the next fall re-arms
    if (armed && `PUSHLOG_TOP.ui_in[6] && !wr_q) begin       // a PUSH (WR) rise
      if (!lo) begin
        hi = `PUSHLOG_TOP.ui_in[4:1]; tag = {`PUSHLOG_TOP.ui_in[5], `PUSHLOG_TOP.ui_in[0]}; k_hi = m - 3; lo = 1'b1;
      end else begin
        $display("PUSH %0d %0d %02x", k_hi, tag, {hi, `PUSHLOG_TOP.ui_in[4:1]});
        lo = 1'b0;
      end
    end
    prog_q = `PUSHLOG_TOP.ui_in[7];
    wr_q   = `PUSHLOG_TOP.ui_in[6];
  end
`ifdef PUSHLOG_EDGES
  integer epin = -1;
  reg     e_q  = 1'b1;
  initial if (!$value$plusargs("EDGEPIN=%d", epin)) epin = -1;
  always @(negedge `PUSHLOG_TOP.clk) if (epin >= 0) begin
    if (armed && (`PUSHLOG_TOP.uio_in[epin] !== 1'b0) != e_q)
      $display("EDGE %0d %0d", m, (`PUSHLOG_TOP.uio_in[epin] !== 1'b0));
    e_q = (`PUSHLOG_TOP.uio_in[epin] !== 1'b0);
  end
`endif
endmodule
