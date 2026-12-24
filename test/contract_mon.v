// contract_mon.v -- SIX RTL CONTRACTS, WATCHED FROM THE TEST SIDE (12-24; model/rtl_contracts.py)
//
// A second top-level beside a bench (iverilog -s <tb> -s contract_mon), reading the engine
// hierarchically through `CMON_ENG` (the runner passes -DCMON_ENG=<tb>.dut.u_eng), so no bench
// and no src/ file changes -- the usbpri_mon.v precedent. Killer and judge: test/run_contracts.py.
// Every clause reads the engine's registers and decodes the event itself; none re-evaluates
// the RTL expression it checks (the release, the tag, the order are each recomputed here).
//
// THE CLAUSES (each prints `*** ASSERT contract_mon <TAG>: ...`; sim_run's judge reads it):
//   DISPREL   disp_released_only (Lean hwin): at a decision cycle (ck_dec, dec_v) the winner is
//             live and its timestamp has arrived -- now - ts, as the signed TS_W-bit difference,
//             is not negative. Computed from l_live / l_timestamp / now, never from rel_q.
//   PEDGE     pedge (Lean htag): from an FT ARM's capture (cap_armft) until its edge word lands
//             (or the arming ends), every fetch issued for the lane at the ARM's address + 2 words
//             issues tagged; and no fetch issues tagged at any other address.
//   PC1FIRST  pc1_first (Lean hpet): after an FT ARM's no-swap writeback (ST_WB with ft_k6),
//             until the lane's head is valid again (PC+1 landed) or the arming ends, no fetch for
//             the lane issues tagged.
//   HEADREL   head_at_release (Lean hhead): at an idle decision cycle, a lane in +HRMASK (the
//             lanes lane_cert certifies with lateness 0 on every word; the runner computes it)
//             that is released (rel_q), not armed and not the one decided has a valid head.
//   K7        one fetch pointer per lane: judged by the ENGINE's own SLOTORD assertion (the head
//             holds the word at the lane's PC); this monitor counts its window -- second fetches
//             (a slot fetch issued with the spare full, `pb`), which read the shared pointer.
//
// NON-VACUITY: one summary line at the end of every run,
//   CMON dec=<n> cont=<n> ftarm=<n> eiss=<n> nsw=<n> nswiss=<n> slot=<n> second=<n> hwait=<n>
//        vdisp=<n> vpedge=<n> vpc1=<n> vhead=<n>
//   dec     decision cycles naming a lane          cont    ... with another live lane not yet due
//   ftarm   FT ARM captures (raised)               eiss    issues of an armed edge word
//   nsw     no-swap writebacks                     nswiss  issues for a lane inside its window
//   slot    slot-path issues behind a valid head   second  ... of them second fetches (pb)
//   hwait   idle cycles a +HRMASK lane waits released and undecided
//
// THE TEST-SIDE PLANT, M_CMON_DISP_UNREL (disp_released_only's must-fire): the scheduler's
// `ready` also offers every live, unarmed, head-valid lane whose timestamp has NOT arrived, so
// the argmin can name an unreleased lane. Forced, not edited (re-forced on every change: the
// usbpri_mon.v note on iverilog's one-shot force). The other plants are scratch copies of
// src/pe_engine.v built by the runner (SCRATCH_MUTANTS there).
//
// Sampled at the negedge (every posedge update settled), as usbpri_mon.v.
`ifndef CMON_ENG
`define CMON_ENG tb_pair.dut.u_eng
`endif
`ifndef CMON_AB
`define CMON_AB 4
`endif
`ifndef CMON_AW
`define CMON_AW 9
`endif
`ifndef CMON_TSW
`define CMON_TSW 16
`endif
module contract_mon;
  localparam [2:0] P_SCAN = 3'd0, P_REQ = 3'd1, P_CAP = 3'd3;
  localparam [1:0] ST_WB = 2'd2;
  localparam integer NL = 5;
  localparam integer AW = `CMON_AW;
  localparam integer TSW = `CMON_TSW;
  localparam [AW-1:0] AB = `CMON_AB;

  reg [NL-1:0] hrmask = {NL{1'b0}};
  initial begin
    if (!$value$plusargs("HRMASK=%b", hrmask)) hrmask = {NL{1'b0}};
    if ($bits(`CMON_ENG.ready) != NL)
      $display("*** ASSERT contract_mon CMON: written for %0d lanes, the engine has %0d", NL,
               $bits(`CMON_ENG.ready));
    if ($bits(`CMON_ENG.paddr) != AW)
      $display("*** ASSERT contract_mon CMON: address width %0d, the engine's is %0d", AW,
               $bits(`CMON_ENG.paddr));
    if ($bits(`CMON_ENG.now) != TSW)
      $display("*** ASSERT contract_mon CMON: timestamp width %0d, the engine's is %0d", TSW,
               $bits(`CMON_ENG.now));
  end

  // per lane: live, armed, timestamp arrived, head valid (the engine's arrays, read by lane)
  wire [NL-1:0] live, armd, due, hv;
  genvar gi;
  generate
    for (gi = 0; gi < NL; gi = gi + 1) begin : g_l
      wire [TSW-1:0] dd = `CMON_ENG.now - `CMON_ENG.l_timestamp[gi];
      assign live[gi] = (`CMON_ENG.l_live[gi] === 1'b1);
      assign armd[gi] = (`CMON_ENG.l_armed[gi] === 1'b1);
      assign due[gi]  = (dd[TSW-1] === 1'b0);
      assign hv[gi]   = (`CMON_ENG.l_actv[`CMON_ENG.hix[gi]] === 1'b1);
    end
  endgenerate

`ifdef M_CMON_DISP_UNREL
  wire [NL-1:0] du_rdy = (`CMON_ENG.ready_hd & `CMON_ENG.fl_ok) | (live & ~armd & ~due & hv);
  always @(du_rdy) force `CMON_ENG.ready = du_rdy;
`endif

  integer n_dec = 0, n_cont = 0, n_ftarm = 0, n_eiss = 0, n_nsw = 0, n_nswiss = 0;
  integer n_slot = 0, n_second = 0, n_hwait = 0;
  integer v_disp = 0, v_pedge = 0, v_pc1 = 0, v_head = 0;
  reg [2:0]    pst_q = 3'd7;
  reg [NL-1:0] own = {NL{1'b0}}, nw = {NL{1'b0}};
  reg [AW-1:0] ea [0:NL-1];
  integer i;

  wire          go    = (`CMON_ENG.ck_live === 1'b1) && (`CMON_ENG.hdr_done === 1'b1);
  wire [2:0]    pst   = `CMON_ENG.pst;
  wire [2:0]    pl    = `CMON_ENG.pl;
  wire [AW-1:0] paddr = `CMON_ENG.paddr;
  wire          iss   = (pst == P_REQ) && (pst_q == P_SCAN);
  wire          cap   = (pst == P_CAP) && (`CMON_ENG.pkill === 1'b0);
  wire          dec   = (`CMON_ENG.ck_dec === 1'b1) && (`CMON_ENG.dec_v === 1'b1);
  wire [2:0]    win   = `CMON_ENG.winner;
  wire          tmo   = (`CMON_ENG.ck_tmo === 1'b1);
  wire [NL-1:0] efl   = `CMON_ENG.ft_edge_flush;

  always @(negedge `CMON_ENG.clk) begin
    if (go) begin
      // ---- DISPREL
      if (dec) begin
        n_dec = n_dec + 1;
        if (|(live & ~due & ~({{(NL-1){1'b0}}, 1'b1} << win))) n_cont = n_cont + 1;
        if (!live[win] || !due[win]) begin
          v_disp = v_disp + 1;
          $display("*** ASSERT contract_mon DISPREL: the dispatcher named lane %0d, live %0d, timestamp %0d not yet due at now %0d, at %0t",
                   win, live[win], `CMON_ENG.l_timestamp[win], `CMON_ENG.now, $time);
        end
      end
      // ---- issues: PEDGE, PC1FIRST, the K7 window (the window state as of the last cycle)
      if (iss) begin
        if (own[pl] && paddr == ea[pl]) begin
          n_eiss = n_eiss + 1;
          if (`CMON_ENG.pedge !== 1'b1) begin
            v_pedge = v_pedge + 1;
            $display("*** ASSERT contract_mon PEDGE: lane %0d's edge word (%0d) issued untagged, at %0t",
                     pl, paddr, $time);
          end
        end else if (`CMON_ENG.pedge === 1'b1) begin
          v_pedge = v_pedge + 1;
          $display("*** ASSERT contract_mon PEDGE: a fetch for lane %0d at %0d issued tagged, not its edge word (owed %0d, edge word %0d), at %0t",
                   pl, paddr, own[pl], ea[pl], $time);
        end
        if (nw[pl]) begin
          n_nswiss = n_nswiss + 1;
          if (`CMON_ENG.pedge === 1'b1) begin
            v_pc1 = v_pc1 + 1;
            $display("*** ASSERT contract_mon PC1FIRST: lane %0d issued a tagged fetch (%0d) after its no-swap writeback, before PC+1 landed, at %0t",
                     pl, paddr, $time);
          end
        end
        if ((`CMON_ENG.pbr1 === 1'b1) && hv[pl]) begin
          n_slot = n_slot + 1;
          if (`CMON_ENG.pb === 1'b1) n_second = n_second + 1;
        end
      end
      // ---- the windows close: the edge word landed, PC+1 landed (head valid), the arming ended
      for (i = 0; i < NL; i = i + 1) begin
        if (own[i] && ((cap && pl == i && paddr == ea[i]) || efl[i] || !live[i] || (tmo && win == i)))
          own[i] = 1'b0;
        if (nw[i] && (hv[i] || efl[i] || !live[i] || (tmo && win == i)))
          nw[i] = 1'b0;
      end
      // ---- the windows open
      if (cap && (`CMON_ENG.cap_armft === 1'b1)) begin
        n_ftarm = n_ftarm + 1;
        own[pl] = 1'b1;
        ea[pl]  = paddr + AB + AB;
      end
      if ((`CMON_ENG.st === ST_WB) && (`CMON_ENG.ft_k6 === 1'b1)) begin
        n_nsw = n_nsw + 1;
        nw[`CMON_ENG.cur] = 1'b1;
      end
      // ---- HEADREL
      if (`CMON_ENG.ck_dec === 1'b1)
        for (i = 0; i < NL; i = i + 1)
          if (hrmask[i] && (`CMON_ENG.rel_q[i] === 1'b1) && !armd[i] &&
              !((`CMON_ENG.dec_v === 1'b1) && win == i)) begin
            n_hwait = n_hwait + 1;
            if (!hv[i]) begin
              v_head = v_head + 1;
              $display("*** ASSERT contract_mon HEADREL: lane %0d (lateness 0) waits released and undecided with an empty head (ts %0d, now %0d), at %0t",
                       i, `CMON_ENG.l_timestamp[i], `CMON_ENG.now, $time);
            end
          end
    end
    pst_q = pst;
  end
  final $display("CMON dec=%0d cont=%0d ftarm=%0d eiss=%0d nsw=%0d nswiss=%0d slot=%0d second=%0d hwait=%0d vdisp=%0d vpedge=%0d vpc1=%0d vhead=%0d",
                 n_dec, n_cont, n_ftarm, n_eiss, n_nsw, n_nswiss, n_slot, n_second, n_hwait,
                 v_disp, v_pedge, v_pc1, v_head);
endmodule
