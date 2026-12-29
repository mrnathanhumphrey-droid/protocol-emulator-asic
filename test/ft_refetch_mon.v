// ft_refetch_mon -- a second top beside tb_arm2 for test/run_ftflush.py's refetch_section (12-29).
// It reads the engine and judges nothing. One line per event, each with the cycle and the lane:
//   FTREF W <cyc> <lane> <pc> <word>   an action's writeback: the byte address and the word it ran
//   FTREF F <cyc> <lane>               a fetch issued (P_REQ)
//   FTREF T <cyc> <lane>               a FALLTHROUGH timeout (the K6 drop)
//   FTREF E <cyc> <lane> kv= pst= own= pedge= want= load= tmo=    a FALLTHROUGH edge
//     kv    where the edge word is {capture, buffer, spare, head}: 0000 = absent, it is refetched
//     pst   the fetch port's state; own = the port is on this lane; pedge = on an edge word
//     want  the lane's own slot request is the oldest one (the scan would pick it)
//     load  another lane's buffered word loads in this cycle; tmo = the edge is on the deadline
// The states are literals (P_SCAN 0, P_REQ 1, P_WAIT 2, P_CAP 3; ST_IDLE 0, ST_WB 2): see
// test/progress.vh on comparing with a hierarchical localparam.
`timescale 1ns / 1ps
module ft_refetch_mon;
  localparam integer K = 5;
  integer cyc = 0, l, z;
  reg     want, load;
  always @(posedge tb_arm2.dut.u_eng.clk) if (tb_arm2.dut.u_eng.rst_n === 1'b1) begin
    cyc = cyc + 1;
    if (tb_arm2.dut.u_eng.st == 2'd2)
      $display("FTREF W %0d %0d %0d %h", cyc, tb_arm2.dut.u_eng.cur,
               tb_arm2.dut.u_eng.l_pc[tb_arm2.dut.u_eng.cur], tb_arm2.dut.u_eng.cur_act);
    if (tb_arm2.dut.u_eng.hdr_done && tb_arm2.dut.u_eng.pst == 3'd1)
      $display("FTREF F %0d %0d", cyc, tb_arm2.dut.u_eng.pl);
    if (tb_arm2.dut.u_eng.tmo_drop === 1'b1)
      $display("FTREF T %0d %0d", cyc, tb_arm2.dut.u_eng.winner);
    for (l = 0; l < K; l = l + 1)
      if (tb_arm2.dut.u_eng.ft_edge_flush[l] === 1'b1) begin
        want = tb_arm2.dut.u_eng.primed && tb_arm2.dut.u_eng.sq_n[l] != 2'd0 &&
               tb_arm2.dut.u_eng.l_actv[tb_arm2.dut.u_eng.hix[l]] && !tb_arm2.dut.u_eng.l_bufv[l];
        load = 1'b0;
        for (z = 0; z < K; z = z + 1) begin
          if (tb_arm2.dut.u_eng.sq_ok[z] && tb_arm2.dut.u_eng.sq_old[z*K+l]) want = 1'b0;
          if (z != l && tb_arm2.dut.u_eng.l_bufv[z] &&
              !(tb_arm2.dut.u_eng.l_actv[tb_arm2.dut.u_eng.hix[z]] &&
                tb_arm2.dut.u_eng.l_actv[tb_arm2.dut.u_eng.six[z]])) load = 1'b1;
        end
        $display("FTREF E %0d %0d kv=%b pst=%0d own=%b pedge=%b want=%b load=%b tmo=%b", cyc, l,
                 tb_arm2.dut.u_eng.ft_kv[l], tb_arm2.dut.u_eng.pst, tb_arm2.dut.u_eng.pl == l,
                 tb_arm2.dut.u_eng.pedge, want, load,
                 tb_arm2.dut.u_eng.st == 2'd0 && tb_arm2.dut.u_eng.dec_v &&
                 tb_arm2.dut.u_eng.winner == l && tb_arm2.dut.u_eng.w_armed);
      end
  end
endmodule
