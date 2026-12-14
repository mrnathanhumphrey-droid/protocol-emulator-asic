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
 */
`timescale 1ns / 1ps
`ifndef PUSHLOG_TOP
`define PUSHLOG_TOP tb_t0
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
endmodule
