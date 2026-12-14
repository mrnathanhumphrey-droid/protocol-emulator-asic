// LN1 trace export (TR-2) for the Lean replay of JLane.step -- see ci/ln1_replay.py.
// Promoted from probe_tr1/probe_tr1_mon.v unchanged apart from the names.
// A second top beside tb_w; reads tb_w.dut.u_eng by hierarchical reference,
// so no other tracked file changes. Sampled at negedge + 1: registers hold what
// the edge that STARTED cycle t wrote (what the edge ending it reads), and the
// combinational winner / wb_dly are their cycle-t values.
// `E / `CLK name the engine and clock: tb_w.* under iverilog (two tops);
// the Verilator build takes one top, so it builds tr_top below and redefines them.
`default_nettype none
`timescale 1ns / 1ps
`ifndef E
`define E tb_w.dut.u_eng
`define CLK tb_w.clk
`endif
`ifdef TR1_VL_TOP
module tr_top;
  tb_w u_tb ();
  tr_mon u_mon ();
endmodule
`endif
module tr_mon;
  integer fd, cyc, maxrows, l, s, sel, actv, oos, live, started, aw;
  integer hk [0:4];                  // TR-2
  integer hop, hlv, armm, notm, capm;
  reg [63:0] hd;
  initial aw = $bits(`E.l_act[0]);   // ACT_W; PINW = 4 at N_PINS = 12
  // DEF-18 (12-03): the opcode and pin field widths are read from the engine, not typed. This
  // decoded a 3-bit opcode (v1's) at act[W-1 -: 3] and the level at act[W-4-PINW]; v2's opcode is
  // OP_W = 5 bits (pe_engine: a_op = act[ACT_W-1 -: OP_W], a_lvl = act[ACT_W-1-OP_W-PINW]), so
  // hkind and oos bit 2 read op[4:2] and a pin bit. $bits of the engine's own fields fits both.
  integer opw, pinw;
  initial begin opw = $bits(`E.a_op); pinw = $bits(`E.a_pin); end
  // RTL-6 (slot buffer piece 5, docs/REPLAY_FIELD_MAP.md): the columns model/replay_k6.py
  // reads, APPENDED after `cappend`. Mapping (agent 1's section of the field map):
  //   buf l_bufv | bnpf npfw(l_buf) (no flop: the buffer's class is recomputed at its load)
  //   pb pb | npf npfw(slot) from l_cls/l_act (no flop: folded into the slot's class)
  //   pkill pkill | pedge pedge && pst != P_SCAN (every RTL read of pedge is gated off P_SCAN;
  //   P_CAP does not clear it, the next scan does) | bedge tg_b | sedge tg_s
  //   win_raw winner (the EDF argmin before the armed mask: `w_armed` masks after it)
  //   sreq sq_v/sq_w | pick pf_v/pf_w | usb_rx st == WB & usb_act | hit arm_hit
  //   ret st == WB & act_retire | xd wb_dly - l_t[cur] (WB only) | fnpf npfw(cap_word) at P_CAP
  //   pc<l> l_pc, paddr paddr: (byte - ACT_BASE) / ACT_BYTES, -1 when not a word address
  // npfw is the RTL's own no-prefetch term (g_sreq h_npf / s_npf): pre_cls C_BR, or C_REARM at
  // level 0 (a chaining re-arm).
  integer k6, bufm, bnpfm, npfm, bedm, sedm, hitm, xdv, pcw [0:4], paw, wfm;
  function integer npfw(input [63:0] w);
    reg [63:0] c;
    begin
      c = `E.pre_cls(w[$bits(`E.l_act[0])-1:0]);
      npfw = (c[`E.C_BR] || (c[`E.C_REARM] && !((w >> (aw - 1 - opw - pinw)) & 1))) ? 1 : 0;
    end
  endfunction
  function integer wix(input integer b);
    begin
      if (b < `E.ACT_BASE || ((b - `E.ACT_BASE) % `E.ACT_BYTES) != 0) wix = -1;
      else wix = (b - `E.ACT_BASE) / `E.ACT_BYTES;
    end
  endfunction
  reg [8*512-1:0] path, meta;
  initial begin
    if (!$value$plusargs("TRACE=%s", path)) begin
      $display("tr_mon: FATAL -- +TRACE required"); $finish;
    end
    if (!$value$plusargs("META=%s", meta)) meta = "";
    if (!$value$plusargs("MAXROWS=%d", maxrows)) maxrows = 200000;
    // RTL-6: the replay_k6 columns only on request -- lean/JLane/Replay.lean (LN1) accepts a
    // trace of exactly 22 or 40 columns, so the default export stays TR-2/40
    k6 = $test$plusargs("K6COLS");
    fd = $fopen(path, "w");
    cyc = 0; started = 0;
  end

  always @(negedge `CLK) begin
    #1;
    if (!started && `E.primed && `E.now_inc) begin
      started = 1;
      live = 0;
      for (l = 0; l < 5; l = l + 1)
        live = live | (`E.l_live[l] << l);
      $fwrite(fd, "# arm=%0s live=%0d dly=%0d,%0d,%0d,%0d,%0d spl=2 k=5 lrefill=4\n",
              meta, live,
              `E.l_t[0], `E.l_t[1],
              `E.l_t[2], `E.l_t[3],
              `E.l_t[4]);
      // TR-2: the v1 header unchanged up to `oos`, the v2 columns after it
      $fwrite(fd, "cycle,now,st,cur,pst,pl,prr,pbr1,pslot,winq_v,winq,win_v,win,wb_dly,ts0,ts1,ts2,ts3,ts4,sel,actv,oos,hkind0,hkind1,hkind2,hkind3,hkind4,hcnt0,hcnt1,hcnt2,hcnt3,hcnt4,ckph0,ckph1,ckph2,ckph3,ckph4,armed,notmo,cappend");
      if (k6) $fwrite(fd, ",buf,bnpf,pb,npf,pkill,pedge,bedge,sedge,win_raw_v,win_raw,sreq_v,sreq,pick_v,pick,usb_rx,hit,ret,xd,fnpf,pc0,pc1,pc2,pc3,pc4,paddr,wf");
      $fwrite(fd, "\n");
    end
    if (started && cyc < maxrows) begin
      sel = 0; actv = 0; oos = 0;
      // the slot index s (= 2*lane + slot) walked directly: a bench never
      // recomputes an RTL-internal index (gate_bench_indices)
      for (s = 0; s < 10; s = s + 1)
        actv = actv | (`E.l_actv[s] << s);
      for (l = 0; l < 5; l = l + 1) begin
        sel = sel | (`E.l_sel[l] << l);
        if (`E.l_hcnt[l] != 0) oos = oos | 8;
        // bit 4 (value 16) widened (Lean agent, TR-1 decisions): ANY armed lane,
        // timeout or not -- an armed winner takes the timeout-halt branch v1 lacks
        if (`E.l_armed[l]) oos = oos | 16;
        // bit 2 (value 4) widened (Lean agent, OOS GO): the STATE "a live lane's
        // head is a chaining re-arm" (REARM, level 0), not only its WB event --
        // want_fetch leaves that lane's spare empty, which v1 does not model.
        // Field offsets as pe_engine: op = act[W-1 -: OP_W], lvl = act[W-1-OP_W-PINW] (DEF-18).
        hd = `E.l_act[`E.hix[l]];
        if (`E.l_live[l] && `E.l_actv[`E.hix[l]]
            && ((hd >> (aw - opw)) & ((1 << opw) - 1)) == 7 && !((hd >> (aw - 1 - opw - pinw)) & 1))
          oos = oos | 4;
      end
      if ((`E.st == 1 || `E.st == 2)
          && `E.ck_act)                          oos = oos | 1;
      if (`E.st == 2 && `E.ck_hold_eff) oos = oos | 2;
      if (`E.st == 2 && `E.a_op == 3'd7
          && !`E.a_lvl)                           oos = oos | 4;
      if (!`E.run)                                oos = oos | 32;
      if (`E.config_err)                          oos = oos | 64;
      if (`E.hst == 1 || `E.hst == 2
          || `E.hst == 3)                         oos = oos | 128;
      // ---- TR-2 (PORT_SPEC §7): head kind, hold count, phase, arm masks ----
      // hkind: 0 ordinary, 1 looping re-arm, 2 chaining re-arm, 3 clocked
      // phase (SHIFT/SHIFTIN, level 1, real clock pin), 4 OP_ARM, 5 invalid
      armm = 0; notm = 0; capm = 0;
      for (l = 0; l < 5; l = l + 1) begin
        hd = `E.l_act[`E.hix[l]];
        hop = (hd >> (aw - opw)) & ((1 << opw) - 1);       // DEF-18: OP_W bits
        hlv = (hd >> (aw - 1 - opw - pinw)) & 1;
        if (!`E.l_actv[`E.hix[l]])                       hk[l] = 5;
        else if (hop == 7)                               hk[l] = hlv ? 1 : 2;
        else if ((hop == 1 || hop == 2) && hlv
                 && `E.l_clkpin[l] < 12)                 hk[l] = 3;
        else if (hop == 6)                               hk[l] = 4;
        else                                             hk[l] = 0;
        armm = armm | (`E.l_armed[l] << l);
        notm = notm | (`E.l_notmo[l] << l);
        capm = capm | ((`E.l_ckwait[l] & `E.l_mode[l]) << l);
      end
      $fwrite(fd, "%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,",
              cyc, `E.now, `E.st, `E.cur,
              `E.pst, `E.pl, `E.prr,
              `E.pbr1, `E.pslot,
              `E.winner_v_q, `E.winner_q,
              `E.winner_v, `E.winner,
              `E.wb_dly,
              `E.l_timestamp[0], `E.l_timestamp[1],
              `E.l_timestamp[2], `E.l_timestamp[3],
              `E.l_timestamp[4], sel, actv, oos);
      $fwrite(fd, "%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d",
              hk[0], hk[1], hk[2], hk[3], hk[4],
              `E.l_hcnt[0], `E.l_hcnt[1], `E.l_hcnt[2], `E.l_hcnt[3],
              `E.l_hcnt[4],
              `E.l_ckph[0], `E.l_ckph[1], `E.l_ckph[2], `E.l_ckph[3],
              `E.l_ckph[4], armm, notm, capm);
      // ---- RTL-6 (piece 5): the replay_k6 columns, appended (+K6COLS only) ----
      if (k6) begin
      bufm = 0; bnpfm = 0; npfm = 0; sedm = 0; hitm = 0;
      for (l = 0; l < 5; l = l + 1) begin
        bufm  = bufm  | (`E.l_bufv[l] << l);
        bnpfm = bnpfm | (npfw(`E.l_buf[l]) << l);
        hitm  = hitm  | (`E.arm_hit[l] << l);
        pcw[l] = wix(`E.l_pc[l]);
      end
      bedm = 0;
      for (s = 0; s < 10; s = s + 1) begin
        npfm = npfm | ((`E.l_cls[s][`E.C_BR] || (`E.l_cls[s][`E.C_REARM]
                        && !((`E.l_act[s] >> (aw - 1 - opw - pinw)) & 1))) << s);
        sedm = sedm | (`E.tg_s[s] << s);
      end
      for (l = 0; l < 5; l = l + 1)
        bedm = bedm | (`E.tg_b[l] << l);
      xdv = 0;
      if (`E.st == 2) begin
        xdv = `E.wb_dly;
        xdv = xdv - `E.l_t[`E.cur];
      end
      paw = wix(`E.paddr);
      // POS-1 item 2 (12-10): the window counter's fire per lane (pe_engine win_fire: EARLY or
      // LATE) -- the lane's timestamp := now and its no-timeout bit cleared, so its next pick
      // takes the ARM's timeout path; the K6 model takes it as the input `wf`
      wfm = 0;
      for (l = 0; l < 5; l = l + 1)
        wfm = wfm | (`E.win_fire[l] << l);
      $fwrite(fd, ",%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d,%0d",
              bufm, bnpfm, `E.pb, npfm, `E.pkill, (`E.pedge && `E.pst != 0) ? 1 : 0, bedm, sedm,
              `E.winner_v, `E.winner, `E.sq_v, `E.sq_w, `E.pf_v, `E.pf_w,
              (`E.st == 2 && `E.usb_act) ? 1 : 0, hitm,
              (`E.st == 2 && `E.act_retire) ? 1 : 0, xdv,
              (`E.pst == 3) ? npfw(`E.cap_word) : 0,
              pcw[0], pcw[1], pcw[2], pcw[3], pcw[4], paw, wfm);
      end
      $fwrite(fd, "\n");
      cyc = cyc + 1;
      if (cyc == maxrows) $fflush(fd);
    end
  end
endmodule
