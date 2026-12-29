// v2e2_mon -- a second top beside tb_arm2 for test/run_v2e2_backstop.py's store-end arms (V2E8,
// 12-29). It reads the engine and judges nothing. At the end of the run it prints one line:
//   V2E2MON arms=<FT ARMs lane 0 dispatched> last=<the last one's byte address>
//           cfgerr=<config_err at the end> live0=<lane 0 live at the end>
`timescale 1ns / 1ps
module v2e2_mon;
  integer    arms = 0, last = -1;
  // ST_WB (2) on lane 0 with an ARM (opcode 6) whose FALLTHROUGH bit, mod[1], is set
  always @(posedge tb_arm2.dut.u_eng.clk)
    if (tb_arm2.dut.u_eng.rst_n === 1'b1 && tb_arm2.dut.u_eng.st == 2'd2 &&
        tb_arm2.dut.u_eng.cur == 0 && tb_arm2.dut.u_eng.a_op == 5'd6 &&
        tb_arm2.dut.u_eng.a_mod[1]) begin
      arms = arms + 1;
      last = tb_arm2.dut.u_eng.l_pc[0];
    end
  final $display("V2E2MON arms=%0d last=%0d cfgerr=%b live0=%b", arms, last,
                 tb_arm2.dut.e_cfg_err, tb_arm2.dut.u_eng.l_live[0]);
endmodule
