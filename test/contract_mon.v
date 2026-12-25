// contract_mon.v -- NINE RTL CONTRACTS, WATCHED FROM THE TEST SIDE (12-24; model/rtl_contracts.py)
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
//   EDFORDER / SLOTOWE / SLOTCNT  edf_order and slot_owe (a2/dstar): see their block below.
//   ARMRAISE  slot_traffic_iff_arm (its "if" half, the true form): see its block below.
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
    if ($bits(`CMON_ENG.l_d[0]) != 8)
      $display("*** ASSERT contract_mon CMON: D_sched width 8, the engine's is %0d",
               $bits(`CMON_ENG.l_d[0]));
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
  // ======================================================================== (12-24, a2/dstar)
  // EDFORDER  edf_order (Lean hedf): at a decision cycle, the winner is the serial argmin over
  //           `ready` of key = l_timestamp + l_d - now (TS_W bits, unsigned, the RTL's offset
  //           form), ties to the LOWEST index. Recomputed here from l_timestamp / l_d / now, not
  //           read from key_q. "later" = the winner's key exceeds the argmin's (the contract's
  //           <= broken); "tie" = equal keys, a higher index named (the RTL's tie rule broken).
  // SLOTOWE   slot_owe: a shadow of each lane's owed-word count sq_n, stepped from the events --
  //           an ARM capture (cap_raise, not killed) sets 2, any other filed capture of the
  //           lane takes 1 off (floor 0), an FT timeout pick or an FT edge flush clears it,
  //           reset clears it -- compared with the engine's sq_n every cycle.
  // SLOTCNT   slot_owe's consequence (K6SlotCount.slot_issues_le): from reset, a lane's slot
  //           fetches (issued behind a valid head by the requester) never exceed 2 x its ARM
  //           captures.
  // counts: edfc = decisions with two or more ready lanes, edft = ... of which the least key
  //         is tied, raise = ARM captures, siss = slot issues, owe = cycles with some sq_n != 0
  function [TSW-1:0] ekey(input integer l);
    ekey = (`CMON_ENG.l_timestamp[l] + {{(TSW-8){1'b0}}, `CMON_ENG.l_d[l]}) - `CMON_ENG.now;
  endfunction
  integer n_edfc = 0, n_edft = 0, n_raise = 0, n_siss = 0, n_owe = 0;
  integer v_edf = 0, v_owe = 0, v_cnt = 0;
  integer k, bi, nmin;
  reg [TSW-1:0] bk, kk;
  reg [1:0]     sh [0:NL-1];
  reg           sh_v = 1'b0;
  integer       c_raise [0:NL-1], c_siss [0:NL-1];
  reg [2:0]     pst_e = 3'd7;
  reg [NL-1:0]  hv_e = {NL{1'b0}};
  reg [4:0]     rdy;
  initial for (k = 0; k < NL; k = k + 1) begin sh[k] = 2'd0; c_raise[k] = 0; c_siss[k] = 0; end

  always @(negedge `CMON_ENG.clk) begin
    if (`CMON_ENG.rst_n !== 1'b1) begin
      for (k = 0; k < NL; k = k + 1) begin sh[k] = 2'd0; c_raise[k] = 0; c_siss[k] = 0; end
      sh_v = 1'b1;
    end else if (`CMON_ENG.ck_live === 1'b1) begin
      // ---- EDFORDER
      rdy = `CMON_ENG.ready;
      if (dec) begin
        bi = -1; nmin = 0; bk = {TSW{1'b0}};
        for (k = 0; k < NL; k = k + 1)
          if (rdy[k] === 1'b1) begin
            kk = ekey(k);
            if (bi < 0 || kk < bk) begin bi = k; bk = kk; nmin = 1; end
            else if (kk == bk) nmin = nmin + 1;
          end
        if ((rdy[0] + rdy[1] + rdy[2] + rdy[3] + rdy[4]) >= 2) n_edfc = n_edfc + 1;
        if (nmin >= 2) n_edft = n_edft + 1;
        if (bi >= 0 && win != bi) begin
          v_edf = v_edf + 1;
          $display("*** ASSERT contract_mon EDFORDER: the dispatcher named lane %0d (key %0d), the EDF argmin is lane %0d (key %0d) -- %0s, ready %b, at %0t",
                   win, ekey(win), bi, bk, (ekey(win) == bk) ? "a tie to a higher index" : "a later deadline",
                   rdy, $time);
        end
      end
      // ---- SLOTOWE: compare the shadow (stepped last cycle) with the engine
      if (sh_v)
        for (k = 0; k < NL; k = k + 1)
          if (`CMON_ENG.sq_n[k] !== sh[k]) begin
            v_owe = v_owe + 1;
            $display("*** ASSERT contract_mon SLOTOWE: lane %0d owes %0d slot word(s), the capture / flush events give %0d, at %0t",
                     k, `CMON_ENG.sq_n[k], sh[k], $time);
            sh[k] = `CMON_ENG.sq_n[k];
          end
      for (k = 0; k < NL; k = k + 1) if (sh[k] != 2'd0) begin n_owe = n_owe + 1; k = NL; end
      // ---- SLOTCNT: a slot issue (P_SCAN -> P_REQ by the requester: branch 1's issue needs an
      //      empty head, the requester's a valid one, read at the scan)
      if (go && (pst == P_REQ) && (pst_e == P_SCAN) && (`CMON_ENG.pbr1 === 1'b1) && hv_e[pl]) begin
        n_siss = n_siss + 1;
        c_siss[pl] = c_siss[pl] + 1;
        if (c_siss[pl] > 2 * c_raise[pl]) begin
          v_cnt = v_cnt + 1;
          $display("*** ASSERT contract_mon SLOTCNT: lane %0d's slot fetch %0d after only %0d ARM capture(s), at %0t",
                   pl, c_siss[pl], c_raise[pl], $time);
        end
      end
      // ---- the shadow's step, for the next cycle (the RTL's write order: the capture, then the
      //      timeout pick's clear, then the edge flush's clear)
      if (go && cap) begin
        if (`CMON_ENG.cap_raise === 1'b1) begin
          sh[pl] = 2'd2;
          n_raise = n_raise + 1;
          c_raise[pl] = c_raise[pl] + 1;
        end else if (sh[pl] != 2'd0) sh[pl] = sh[pl] - 2'd1;
      end
      if (tmo) sh[win] = 2'd0;
      for (k = 0; k < NL; k = k + 1) if (efl[k] === 1'b1) sh[k] = 2'd0;
      sh_v = 1'b1;
    end
    pst_e = pst;
    hv_e  = hv;
  end

  // ======================================================================== (12-24)
  // ARMRAISE  slot_traffic_iff_arm, its "if" half in the TRUE form (the "only if" half -- only an
  //           ARM capture sets sq_n -- is slot_owe's SLOTOWE and issue_at_capture's SLOTRAISE):
  //           on a slot-buffer build (EN_SLOTBUF = 1), every capture (P_CAP, not killed) of a
  //           word whose opcode is ARM, plain or FALLTHROUGH, made while NEITHER ft_ne NOR ft_nt
  //           is pending for that lane, raises the lane's slot request on that capture: the
  //           engine's cap_raise is 1 in that cycle AND sq_n[lane] reads 2 the next cycle
  //           (excused, and counted, when the same clock's timeout pick of the lane or its edge
  //           flush clears sq_n -- the RTL's write order, as SLOTOWE's shadow).
  //           Judged from the captured word itself (s_wrdata's opcode field), the pending latches
  //           and the parameter -- not from cap_isarm.
  //           EXCLUDED, and counted apart (no raise, by design): an EN_SLOTBUF = 0 build (xsb);
  //           an ARM captured while ft_ne is pending -- an FT ARM's edge word still owed (xne);
  //           while ft_nt only -- its timeout word still owed (xnt). An ARM at an FT ARM's
  //           PC+1 / PC+2 therefore gets no slot request: the root of the empty-head plain-edge
  //           patterns B and C (hK1).
  // counts: arm = in-scope ARM captures, armfx = of them effect excused, xne / xnt / xsb
`ifndef CMON_OPARM
`define CMON_OPARM 6
`endif
  integer n_arm = 0, n_armfx = 0, n_xne = 0, n_xnt = 0, n_xsb = 0, v_arm = 0;
  reg          ar_p = 1'b0;        // an in-scope ARM captured last cycle, its effect owed now
  reg [2:0]    ar_l = 3'd0;
  reg [AW-1:0] ar_a = {AW{1'b0}};
  wire [4:0]   cop  = `CMON_ENG.s_wrdata[8 * `CMON_AB - 1 -: 5];
  always @(negedge `CMON_ENG.clk) begin
    if (`CMON_ENG.rst_n !== 1'b1) ar_p = 1'b0;
    else if (`CMON_ENG.ck_live === 1'b1) begin
      if (ar_p && (`CMON_ENG.sq_n[ar_l] !== 2'd2)) begin
        v_arm = v_arm + 1;
        $display("*** ASSERT contract_mon ARMRAISE: lane %0d's ARM (%0d), captured with no FT word pending, left sq_n %0d (not 2), at %0t",
                 ar_l, ar_a, `CMON_ENG.sq_n[ar_l], $time);
      end
      ar_p = 1'b0;
      if (go && cap && (cop == `CMON_OPARM)) begin
        if (`CMON_ENG.EN_SLOTBUF == 0) n_xsb = n_xsb + 1;
        else if (`CMON_ENG.ft_ne[pl] === 1'b1) n_xne = n_xne + 1;
        else if (`CMON_ENG.ft_nt[pl] === 1'b1) n_xnt = n_xnt + 1;
        else begin
          n_arm = n_arm + 1;
          if (`CMON_ENG.cap_raise !== 1'b1) begin
            v_arm = v_arm + 1;
            $display("*** ASSERT contract_mon ARMRAISE: lane %0d's ARM (%0d) captured with no FT word pending raised no slot request, at %0t",
                     pl, paddr, $time);
          end else if ((tmo && win == pl) || (efl[pl] === 1'b1)) n_armfx = n_armfx + 1;
          else begin ar_p = 1'b1; ar_l = pl; ar_a = paddr; end
        end
      end
    end
  end

  final $display("CMON dec=%0d cont=%0d ftarm=%0d eiss=%0d nsw=%0d nswiss=%0d slot=%0d second=%0d hwait=%0d edfc=%0d edft=%0d raise=%0d siss=%0d owe=%0d arm=%0d armfx=%0d xne=%0d xnt=%0d xsb=%0d vdisp=%0d vpedge=%0d vpc1=%0d vhead=%0d vedf=%0d vowe=%0d vcnt=%0d varm=%0d",
                 n_dec, n_cont, n_ftarm, n_eiss, n_nsw, n_nswiss, n_slot, n_second, n_hwait,
                 n_edfc, n_edft, n_raise, n_siss, n_owe, n_arm, n_armfx, n_xne, n_xnt, n_xsb,
                 v_disp, v_pedge, v_pc1, v_head, v_edf, v_owe, v_cnt, v_arm);
endmodule
