  // formal/engine_props.sv -- THE SCHEDULER AND FETCH-PATH CONTRACTS AS SAFETY PROPERTIES OF pe_engine.
  // Not a module: formal/make_engine_props.py inserts this text before pe_engine's `endmodule`, in a
  // copy, so every name below is the engine's own register or wire. src/ is never edited.
  //
  // One property per line, tagged `// @TAG`. The generator turns each into a separate goal (see its
  // docstring); model/gate_engine_proof.py proves every goal and maps the tags to the contracts of
  // model/rtl_contracts.py. Program bytes, pin levels, host traffic: all free.

  // ---- THE ENVIRONMENT, as project.v wires it
  reg f_init = 1'b1;
  always @(posedge clk) f_init <= 1'b0;
  always @* if (f_init) assume (!rst_n);
  // project.v: `eng_rst_n <= eng_run`, or low by the power-on reset
  reg f_run = 1'b0;
  always @(posedge clk) f_run <= run;
  always @* assume (!rst_n || f_run);
  // project.v: the edge strobes are the synchronised pins against their last value
  reg [N_PINS-1:0] f_pin;
  always @(posedge clk) f_pin <= pin_in;
  always @* if (!f_init) begin
    assume (pin_rise == (pin_in & ~f_pin));
    assume (pin_fall == (~pin_in & f_pin));
  end

  //@GOALS
  wire f_ok = !f_init && rst_n;
  reg [N_LANES-1:0] f_f1, f_f2;            // a flush 1 / 2 cycles ago
  always @(posedge clk or negedge rst_n)
    if (!rst_n) begin f_f1 <= 0; f_f2 <= 0; end
    else begin f_f1 <= flush_ev; f_f2 <= f_f1; end
  localparam [TS_W-1:0] F_LATE = (1 << (TS_W-2)) + (1 << (TS_W-3));      // 24,576 cycles
  wire [TS_W-1:0] f_kw = (l_timestamp[winner] + {{(TS_W-D_W){1'b0}}, l_d[winner]}) - now;

  generate for (gi = 0; gi < N_LANES; gi = gi + 1) begin : F
    wire [TS_W-1:0] late = now - l_timestamp[gi];
    wire [TS_W-1:0] key  = (l_timestamp[gi] + {{(TS_W-D_W){1'b0}}, l_d[gi]}) - now;
    wire named = dec_v && winner == gi;

    // ---- THE SCOPE (model/gate_engine_proof.py checks each on the program images)
    // S1: a live lane whose time has come, not held by a WAIT or an untimed ARM, is under 24,576
    //     cycles late (a WAIT's lane is capped by the RTL itself, `wcap`: property LATE). Said on
    //     the stamp, never on `rel_q`: a lane released WRONGLY must stay in view (M_NOTMO_WRAP)
    wire due = l_live[gi] && !late[TS_W-1] && !(l_armed[gi] && l_notmo[gi]);
    always @* if (f_ok) assume (!(due && !wblk[gi] && late >= F_LATE));
    // S2: a windowed ARM is a one-pin edge ARM
    always @* if (f_ok) assume (!(l_armwin[gi] && l_arm2[gi]));
    // S3: a recovered-receive word's bit is 16 cycles or more
    always @* if (f_ok) assume (!(l_cls[hix[gi]][C_USB] && l_act[hix[gi]][LOWX+BQW+BPW +: DLY_W] < 16));

    always @* if (f_ok) begin
      // the contracts
      assert (!named || (l_live[gi] && !late[TS_W-1])); // @DLIVE
      assert (!named || l_actv[hix[gi]]); // @DHEAD
      assert (!named || !(l_armed[gi] && l_notmo[gi])); // @DARM
      assert (!named || fl_ok[gi]); // @DFLAG
      assert (!(dec_v && ready[gi]) || f_kw <= key); // @DEDF
      assert (!ready[gi] || dec_v); // @DNAME
      assert (!(flush_ev[gi] && (f_f1[gi] || f_f2[gi]))); // @K8
      assert (!arm_hit[gi] || l_armed[gi]); // @K10
      // the registered release and key are exact, every cycle
      assert (rel_q[gi] == (l_live[gi] & ~late[TS_W-1] & ~(l_armed[gi] & l_notmo[gi]))); // @REL
      assert (!l_live[gi] || key_q[gi] == key); // @KEY
      assert (hz_q[gi] == (l_hcnt[gi] == 0)); // @HZ
      assert (!due || late <= F_LATE + 2); // @LATE
      // what the induction needs
      assert (!(st != ST_IDLE && cur == gi && l_armed[gi])); // @NOARM
      assert (!(st != ST_IDLE && cur == gi && late[TS_W-1])); // @BUSY
      assert (!(arm_hit[gi] && win_fire[gi] && (l_live[gi] || l_arm2[gi]))); // @X1
      assert (!(l_armed[gi] && l_armwin[gi] && w_on[gi] && w_pe[gi] && !l_arm2[gi] && l_live[gi] && l_armpin[gi] < N_PINS) || (f_pin[l_armpin[gi]] == l_armedge[gi])); // @WPE
      assert (!(arm_hit[gi] && rr_hit[gi])); // @X2
      assert (!(win_fire[gi] && rr_hit[gi])); // @X3
      assert (!(st == ST_WB && cur == gi && rr_hit[gi])); // @X4
      assert (!(l_live[gi] && l_armwin[gi] && !l_armed[gi])); // @AW
      assert (!(l_live[gi] && l_armwin[gi] && !l_notmo[gi])); // @AWN
      assert (hdr_done || (st == ST_IDLE && !l_armwin[gi] && !l_armed[gi])); // @HD1
      assert (hdr_done || (now == 0 && l_timestamp[gi] == 0)); // @T0
      assert (l_cls[2*gi] == pre_cls(l_act[2*gi]) && l_cls[2*gi+1] == pre_cls(l_act[2*gi+1])); // @CLS
      assert (!(rr_hit[gi] || (gi == 0 && rean_hit)) || late[TS_W-1]); // @ANCH
      assert (sq_n[gi] <= 2); // @SQN
    end
    // each of these MUST be refuted: the situation the contracts speak about can arise
    //@VACUITY
    //  dispatch    (!named)
    //  contention  (!(dec_v && ready[gi] && winner != gi))
    //  flush       (!flush_ev[gi])
    //  edge        (!arm_hit[gi])
    //  window      (!(l_live[gi] && l_armed[gi] && l_notmo[gi] && l_armwin[gi]))
    //  waiting     (!(l_live[gi] && wblk[gi] && late == (1 << (TS_W-2))))
  end endgenerate

  always @* if (f_ok) begin
    assert (!sq_v || l_live[sq_w]); // @SQL
    assert ((hst == H_DONE) == hdr_done && (!primed || hdr_done)); // @HD2
    assert (cur_cls == pre_cls(cur_act)); // @CLSC
    assert (st != 2'd3); // @ST3
    assert (cur < N_LANES && cur_rel == cur); // @RNG
    assert (pl < N_LANES && prr < N_LANES && hl < N_LANES); // @RNGP
    assert (winner_q < N_LANES && pf_q < N_LANES && winner < N_LANES && sq_w < N_LANES); // @RNGW
    assert (!(rean_hit && (arm_hit[0] || win_fire[0] || (st == ST_WB && cur == 0)))); // @X5
  end

  // ==== THE FETCH PATH, GROUP A: what one cycle may do ==========================
  // Judged as the engine's own simulation checks judge it: from the state of the cycle before
  // (`p_*`), recomputed here and never read from the requester's own wires.
  localparam integer F_NL = N_LANES;
  reg p_ok = 1'b0;
  always @(posedge clk) p_ok <= f_ok;
  reg [N_LANES-1:0] p_fl, p_hv, p_sv, p_bv, p_sel, p_okv, p_sqv, p_half, p_ckp, p_ne, p_nt;
  reg [3:0]         p_kv [0:N_LANES-1];
  wire [3:0]        f_kv [0:N_LANES-1];   // where a lane's edge word is: {arriving, buffer, spare, head}
  reg [ACT_W-1:0]   p_hact [0:N_LANES-1], p_sact [0:N_LANES-1], p_bact [0:N_LANES-1];
  reg [1:0]         p_sqn [0:N_LANES-1], p_av [0:N_LANES-1];
  reg [ACT_W-1:0]   p_cap;
  reg [2:0]         p_pst;
  reg [LW-1:0]      p_pl, p_win;
  reg               p_kill, p_pedge, p_tmo, p_primed, p_hdr, p_usbp, p_usb, p_usbx, p_filed, p_raise;
  reg [TS_W-1:0]    p_now;
  // raise order by capture: f_o[a*N+b] = a's last ARM capture is before b's (a strict total order)
  reg [N_LANES*N_LANES-1:0] f_o, p_o;
  integer f_i, f_j;
  wire f_filed = hdr_done && pst == P_CAP && !pkill;
  wire f_raise = f_filed && (s_wrdata[ACT_BYTES*8-1 -: OP_W] == OP_ARM) && !ft_ne[pl] && !ft_nt[pl];
  always @(posedge clk) begin
    p_fl <= ft_edge_flush; p_bv <= l_bufv; p_ne <= ft_ne; p_nt <= ft_nt;
    p_cap <= s_wrdata[ACT_BYTES*8-1 -: ACT_W]; p_pst <= pst; p_pl <= pl; p_kill <= pkill;
    p_pedge <= pedge; p_tmo <= tmo_drop; p_win <= winner; p_primed <= primed; p_hdr <= hdr_done;
    p_usb <= usb_on; p_now <= now; p_o <= f_o; p_filed <= f_filed; p_raise <= f_raise;
    p_usbx <= (st == ST_WB) && usb_act;
    p_usbp <= pf_v_q && l_live[pf_q] && !l_actv[hix[pf_q]] && !ft_flush[pf_q] &&
              (pf_q == USB_LANE[LW-1:0]) && usb_on;
  end
  always @(posedge clk or negedge rst_n)
    if (!rst_n) begin
      for (f_i = 0; f_i < F_NL; f_i = f_i + 1)
        for (f_j = 0; f_j < F_NL; f_j = f_j + 1) f_o[f_i*F_NL+f_j] <= (f_i < f_j);
    end else if (f_raise)
      for (f_i = 0; f_i < F_NL; f_i = f_i + 1) if (f_i != pl) begin
        f_o[f_i*F_NL+pl] <= 1'b1;
        f_o[pl*F_NL+f_i] <= 1'b0;
      end
  wire f_iss  = p_ok && p_hdr && p_pst == P_SCAN && pst == P_REQ;   // the scan issued a fetch
  wire f_slot = f_iss && pbr1 && p_hv[pl];                          // ... by the slot requester

  generate for (gi = 0; gi < N_LANES; gi = gi + 1) begin : FP
    wire hrl = l_cls[hix[gi]][C_REARM] && !l_act[hix[gi]][ACT_W-1-OP_W-PINW];
    wire srl = l_cls[six[gi]][C_REARM] && !l_act[six[gi]][ACT_W-1-OP_W-PINW];
    wire npf = l_cls[hix[gi]][C_BR] || hrl || (l_actv[six[gi]] && (l_cls[six[gi]][C_BR] || srl));
    wire okv = l_live[gi] && l_actv[hix[gi]] && !l_bufv[gi] && (!npf || (ft_nt[gi] && !ft_ne[gi])) &&
               !ft_flush[gi];
    assign f_kv[gi] = {pst == P_CAP && pl == gi && pedge && !pkill, tg_b[gi] && l_bufv[gi],
                       tg_s[six[gi]] && l_actv[six[gi]], tg_s[hix[gi]] && l_actv[hix[gi]]};
    always @(posedge clk) begin
      p_hv[gi] <= l_actv[hix[gi]]; p_sv[gi] <= l_actv[six[gi]]; p_sel[gi] <= l_sel[gi];
      p_okv[gi] <= okv; p_sqv[gi] <= okv && sq_n[gi] != 0 && primed;
      p_half[gi] <= l_armhalf[gi]; p_ckp[gi] <= l_ckpark[gi]; p_kv[gi] <= f_kv[gi];
      p_hact[gi] <= l_act[hix[gi]]; p_sact[gi] <= l_act[six[gi]]; p_bact[gi] <= l_buf[gi];
      p_sqn[gi] <= sq_n[gi]; p_av[gi] <= {l_actv[2*gi+1], l_actv[2*gi]};
    end
    wire fl  = p_ok && p_fl[gi];
    wire tmo = p_ok && p_tmo && p_win == gi;
    wire cap = p_ok && p_filed && p_pl == gi;
    wire fly = (pst == P_REQ || pst == P_WAIT || pst == P_CAP) && !pkill && pl == gi;
    wire hv = l_actv[hix[gi]], sv = l_actv[six[gi]];
    wire rse = p_ok && p_raise && p_pl == gi;
    always @* if (f_ok) begin
      // K1 (by the tag; that the tag is on the edge word is group B's), K3
      assert (!(fl && p_kv[gi][1]) || (l_actv[hix[gi]] && l_sel[gi] != p_sel[gi] && l_act[hix[gi]] == p_sact[gi])); // @K1S
      assert (!(fl && p_kv[gi][1:0] == 2'b01) || (l_actv[hix[gi]] && l_sel[gi] == p_sel[gi] && l_act[hix[gi]] == p_hact[gi])); // @K1H
      assert (!(fl && p_kv[gi][1:0] == 0 && |p_kv[gi][3:2]) || (l_actv[hix[gi]] && l_sel[gi] == p_sel[gi] && l_act[hix[gi]] == (p_kv[gi][3] ? p_cap : p_bact[gi]))); // @K1B
      assert (!fl || (!l_actv[six[gi]] && !l_bufv[gi] && (|p_kv[gi] || !l_actv[hix[gi]]))); // @K2
      assert (!(fl && !p_ckp[gi]) || l_timestamp[gi] == p_now + (p_half[gi] ? {{(TS_W-DLY_W+1){1'b0}}, l_t[gi][DLY_W-1:1]} : {TS_W{1'b0}})); // @K4
      // K5: a fetch in flight at an edge is killed, at a timeout iff it is the edge word; a killed fetch files nothing
      assert (!(fl && p_pl == gi && (p_pst == P_REQ || p_pst == P_WAIT)) || (pkill && pl == gi)); // @K5E
      assert (!(tmo && p_pl == gi && (p_pst == P_REQ || p_pst == P_WAIT)) || pkill == (p_kill || p_pedge)); // @K5T
      assert (!(p_ok && p_pst == P_CAP && p_kill && p_pl == gi) || ((p_bv[gi] || ({l_actv[2*gi+1], l_actv[2*gi]} & ~p_av[gi]) == 0) && (p_bv[gi] || !l_bufv[gi]))); // @K5K
      assert (!(fl && f_iss && pl == gi)); // @K9
      assert (!(tmo && f_iss && pl == gi)); // @K9T
      // the request count: set by an ARM's capture, one off per capture, ended by a flush
      assert (!p_ok || sq_n[gi] == ((fl || tmo) ? 2'd0 : rse ? 2'd2 : (cap && p_sqn[gi] != 0) ? p_sqn[gi] - 2'd1 : p_sqn[gi])); // @SQNX
      // a fetch in flight lands in an empty place
      assert (!(fly && !pb) || !l_actv[fix]); // @FLYS
      assert (!fly || !l_bufv[gi]); // @FLYB
      assert (!(l_bufv[gi] && !hv && pf_v_q && pf_q == gi)); // @PFB
      assert (!(fly && pb && pedge && !hv) || !sv); // @PBE
      // at most one edge word per lane, held or owed, and a tag only on a valid place
      assert ((tg_s[hix[gi]] & hv) + (tg_s[six[gi]] & sv) + (tg_b[gi] & l_bufv[gi]) + ft_ne[gi] <= 3'd1); // @TAG1
      assert (!(tg_s[hix[gi]] && !hv) && !(tg_s[six[gi]] && !sv) && !(tg_b[gi] && !l_bufv[gi])); // @TAGV
      assert (!(fly && pedge) || ft_ne[gi]); // @FLYE
      assert (!(f_slot && pl != gi && p_sqv[gi] && p_o[gi*F_NL+pl])); // @FCFS
    end
  end endgenerate
  always @* if (f_ok) begin
    assert (!f_slot || p_primed); // @K12
    assert (!f_slot || p_okv[pl]); // @NPF
    assert (!f_slot || p_sqn[pl] != 0); // @OWE
    assert (!(f_slot && p_usbp)); // @BELOW
    assert (!(p_ok && p_hdr && p_pst == P_SCAN && |p_sqv) || f_slot || (f_iss && p_usbp && pl == USB_LANE)); // @SERVED
    assert (!p_ok || (usb_on == (p_usb || p_usbx))); // @K13
    assert (!pkill || pst == P_REQ || pst == P_WAIT || pst == P_CAP); // @PKPST
  end
  // sq_old is the capture order on the lanes with a request, and that order is a strict total one
  reg f_sqo, f_sqd, f_tot, f_tra;
  integer f_a, f_b, f_c;
  always @* begin
    f_sqo = 1'b1; f_sqd = 1'b1; f_tot = 1'b1; f_tra = 1'b1;
    for (f_a = 0; f_a < N_LANES; f_a = f_a + 1) begin
      if (sq_old[f_a*F_NL+f_a]) f_sqd = 1'b0;     // never older than itself
      for (f_b = 0; f_b < N_LANES; f_b = f_b + 1) if (f_a != f_b) begin
        if (sq_n[f_a] != 0 && sq_n[f_b] != 0 && sq_old[f_a*F_NL+f_b] != f_o[f_a*F_NL+f_b]) f_sqo = 1'b0;
        if (f_o[f_a*F_NL+f_b] == f_o[f_b*F_NL+f_a]) f_tot = 1'b0;
        for (f_c = 0; f_c < N_LANES; f_c = f_c + 1) if (f_c != f_a && f_c != f_b)
          if (f_o[f_a*F_NL+f_b] && f_o[f_b*F_NL+f_c] && !f_o[f_a*F_NL+f_c]) f_tra = 1'b0;
      end
    end
  end
  always @* if (f_ok) begin
    assert (f_sqo); // @SQOLD
    assert (f_sqd); // @SQDIA
    assert (f_tot); // @OASYM
    assert (f_tra); // @OTRANS
  end

  // ==== THE FETCH PATH, GROUP B: which word is where ============================
  // Ghost state (read by the properties only, never by the engine): the address each held word came
  // from, the EDGE MARK set when a word is fetched as an FT ARM's edge word -- it moves with the word
  // and, unlike the engine's tag, no timeout clears it -- and each lane's CHAIN: open from the capture
  // of an FT ARM that raises to its edge or timeout, with the place of that ARM while it is held.
  localparam [AW-1:0] F_AT = ACT_BYTES[AW-1:0], F_A2 = ACT_BYTES[AW-1:0] + ACT_BYTES[AW-1:0];   // sums at AW bits: they wrap
  reg [AW-1:0]      g_a [0:NSLOT-1], g_ab [0:N_LANES-1], g_ea [0:N_LANES-1];
  reg [NSLOT-1:0]   g_es;
  reg [N_LANES-1:0] g_eb, g_open, g_in, g_buf, g_sl, g_drop;
  wire [ACT_W-1:0]  f_cw = s_wrdata[ACT_BYTES*8-1 -: ACT_W];
  function f_ftw(input [ACT_W-1:0] w); f_ftw = (w[ACT_W-1 -: OP_W] == OP_ARM) && w[1]; endfunction
  integer g_i;
  always @(posedge clk or negedge rst_n)
    if (!rst_n) begin
      g_es <= 0; g_eb <= 0; g_open <= 0; g_in <= 0; g_buf <= 0; g_sl <= 0; g_drop <= 0;
      for (g_i = 0; g_i < NSLOT; g_i = g_i + 1) g_a[g_i] <= 0;
      for (g_i = 0; g_i < N_LANES; g_i = g_i + 1) begin g_ab[g_i] <= 0; g_ea[g_i] <= 0; end
    end else begin
      for (g_i = 0; g_i < N_LANES; g_i = g_i + 1)
        if (l_bufv[g_i] && !tmo_ldblk[g_i] && !(l_actv[hix[g_i]] && l_actv[six[g_i]])) begin   // the buffer loads
          g_a [l_actv[hix[g_i]] ? six[g_i] : hix[g_i]] <= g_ab[g_i];
          g_es[l_actv[hix[g_i]] ? six[g_i] : hix[g_i]] <= g_eb[g_i];
          if (g_buf[g_i]) begin g_buf[g_i] <= 1'b0; g_sl[g_i] <= l_sel[g_i] ^ l_actv[hix[g_i]]; end
        end
      if (f_filed) begin
        if (cap_tobuf) begin g_ab[pl] <= paddr; g_eb[pl] <= pedge; end
        else begin g_a[cix] <= paddr; g_es[cix] <= pedge; end
        if (f_raise) g_drop[pl] <= 1'b0;
        if (f_raise && f_ftw(f_cw)) begin
          g_open[pl] <= 1'b1; g_in[pl] <= 1'b1; g_buf[pl] <= cap_tobuf; g_sl[pl] <= cix[0];
          g_ea[pl] <= paddr + F_A2;
        end
      end
      if (st == ST_WB && cur_act[ACT_W-1 -: OP_W] == OP_ARM && g_in[cur] && !g_buf[cur] && g_sl[cur] == l_sel[cur]) g_in[cur] <= 1'b0;
      if (tmo_drop) begin g_open[winner] <= 1'b0; g_in[winner] <= 1'b0; g_buf[winner] <= 1'b0; g_drop[winner] <= 1'b1; end
      for (g_i = 0; g_i < N_LANES; g_i = g_i + 1)
        if (ft_edge_flush[g_i]) begin
          g_open[g_i] <= 1'b0; g_in[g_i] <= 1'b0; g_buf[g_i] <= 1'b0;
          g_es[hix[g_i]] <= 1'b0; g_es[six[g_i]] <= 1'b0; g_eb[g_i] <= 1'b0;      // the edge's own path now
          if (|f_kv[g_i][3:2] && f_kv[g_i][1:0] == 0) g_a[hix[g_i]] <= f_kv[g_i][3] ? paddr : g_ab[g_i];
        end
    end

  reg [N_LANES-1:0] p_af;                               // an FT ARM was waiting
  integer f_k;
  always @(posedge clk) for (f_k = 0; f_k < N_LANES; f_k = f_k + 1) p_af[f_k] <= l_armed[f_k] && l_armft[f_k];

  generate for (gi = 0; gi < N_LANES; gi = gi + 1) begin : FB
    wire hv = l_actv[hix[gi]], sv = l_actv[six[gi]], bv = l_bufv[gi], lv = l_live[gi];
    wire th = tg_s[hix[gi]] & hv, ts = tg_s[six[gi]] & sv, tb = tg_b[gi] & bv;
    wire fly = (pst == P_REQ || pst == P_WAIT || pst == P_CAP) && !pkill && pl == gi;
    wire drp = st == ST_IDLE && primed && !config_err && dec_v && winner == gi && l_armed[gi] && l_armft[gi] &&
               !ft_edge_flush[gi];                                          // the drop, as the dispatch writes it
    wire ne = ft_ne[gi], nt = ft_nt[gi], op = g_open[gi];
    wire inb = op && g_in[gi] && g_buf[gi];                                 // the ARM is in the buffer,
    wire ins = op && g_in[gi] && !g_buf[gi] && g_sl[gi] != l_sel[gi];       // ... the spare,
    wire inh = op && g_in[gi] && !g_buf[gi] && g_sl[gi] == l_sel[gi];       // ... the head,
    wire wt  = op && !g_in[gi];                                             // ... or armed and waiting
    wire [AW-1:0] ah = g_a[hix[gi]], as = g_a[six[gi]], ab = g_ab[gi], ea = g_ea[gi], pc = l_pc[gi];
    wire hlv = l_act[hix[gi]][ACT_W-1-OP_W-PINW], slv = l_act[six[gi]][ACT_W-1-OP_W-PINW];
    wire hnp = l_cls[hix[gi]][C_BR] || (l_cls[hix[gi]][C_REARM] && !hlv);   // no fetch past it
    wire snp = l_cls[six[gi]][C_BR] || (l_cls[six[gi]][C_REARM] && !slv);
    wire [AW-1:0] nh = (l_cls[hix[gi]][C_REARM] && hlv) ? l_base[gi] : ah + F_AT;     // the successor
    wire [AW-1:0] ns = (l_cls[six[gi]][C_REARM] && slv) ? l_base[gi] : as + F_AT;
    wire [AW-1:0] na = !hv ? pc : sv ? ns : nh;                             // the next word to fetch
    wire fth = hv && f_ftw(l_act[hix[gi]]), fts = sv && f_ftw(l_act[six[gi]]), ftb = bv && f_ftw(l_buf[gi]);
    always @* if (f_ok) begin
      // THE DISCARD: from an FT timeout to the lane's next raise
      assert (!g_drop[gi] || !((g_es[hix[gi]] && hv) || (g_es[six[gi]] && sv))); // @DROPS
      assert (!g_drop[gi] || !(g_eb[gi] && bv)); // @DROPB
      assert (!g_drop[gi] || !(fly && pedge)); // @DROPF
      assert (!g_drop[gi] || !(ne || nt || op)); // @DROPO
      assert (!(p_ok && p_af[gi] && !(l_armed[gi] && l_armft[gi])) || p_fl[gi] || (p_tmo && p_win == gi)); // @FTEND
      assert (!(tmo_drop && winner == gi) || (hv && !nt)); // @TMOPC1
      // two arms of the drop that are never taken (test/gate_coverage.py cites them), each as the RTL
      // line's own condition with every enclosing test of the drop, spelled out and not `tmo_drop`
      assert (!(drp && tg_s[hix[gi]])); // @TMOHEAD
      assert (!(drp && pl == gi && pedge && pst == P_CAP && !pkill && cap_tobuf)); // @TMOBUF
      // the chain: closed, nothing owed, tagged or in flight as an edge word; open, exactly one edge word
      assert (op || !(ne || nt || th || ts || tb || (fly && pedge))); // @CSHUT
      assert (!op || {2'b0, th} + {2'b0, ts} + {2'b0, tb} + {2'b0, ne} == 3'd1); // @CONE
      assert ((!(hv || sv) || ((g_es[hix[gi]] & hv) == th && (g_es[six[gi]] & sv) == ts)) && (g_eb[gi] & bv) == tb); // @CMARK
      assert (!(op && fly) || (pedge ? ne : nt)); // @CFLY
      assert (!(op && fly && pb && !pedge) || ts); // @CPB
      assert (!op || sq_n[gi] == {1'b0, ne} + {1'b0, nt}); // @CSQ
      assert (!wt || (l_armed[gi] && l_armft[gi] && !l_ckpark[gi])); // @CWAIT
      assert (!(op && g_in[gi]) || (g_buf[gi] ? (ftb && !tb && ne && nt) : (l_actv[2*gi+g_sl[gi]] && f_ftw(l_act[2*gi+g_sl[gi]]) && !tg_s[2*gi+g_sl[gi]]))); // @CARM
      assert (!l_ckpark[gi] || (l_armed[gi] && !l_armft[gi] && l_notmo[gi] && !l_armwin[gi])); // @CPARK
      assert (!(g_in[gi] && !op) && !(g_buf[gi] && !g_in[gi])); // @CGH
      assert (!(op && lv) || {1'b0, hv} + {1'b0, sv} + {1'b0, bv} >= {1'b0, g_in[gi]} + {1'b0, !ne} + {1'b0, !nt}); // @CCNT
      assert (!(inb && lv) || (ne && nt && hv)); // @CINB
      assert (!(ins && lv) || (hv && !th && nt && (!bv || tb) && (ne || tb || (fly && pedge)) && !(fly && !pedge))); // @CINS
      assert (!(wt && lv) || (!th && (!sv || ts) && ({1'b0, hv} + {1'b0, bv & !tb} == {1'b0, !nt}))); // @CWP
      assert (!(inh && lv) || ({1'b0, sv & !ts} + {1'b0, bv & !tb} == {1'b0, !nt})); // @CIH
      assert (!(lv && l_armed[gi] && l_armft[gi]) || wt); // @CARMD
      assert (hdr_done || !(hv || sv || bv || op || ne || nt || sq_n[gi] != 0 || l_ftv[gi])); // @HDE
      // the addresses
      assert (!(lv && hv) || ah == pc); // @AHEAD
      assert (!(lv && !hv && !op) || (!sv && !bv)); // @AGAP
      assert (!(lv && hv && (sv && (!op || inb || ins))) || (as == nh && !hnp)); // @ASPARE
      assert (!(lv && bv && (!op || inb)) || (hv && ab == (sv ? ns : nh) && !(sv ? snp : hnp))); // @ABUF
      assert (!(lv && hv && !op) || l_fpc[gi] == (bv ? ab : sv ? as : ah) + F_AT); // @AFPC
      assert (!(lv && fly && !op) || (paddr == na && !(hv && (sv ? snp : hnp)))); // @AFLY
      assert (!(op && lv && g_in[gi]) || ea == (inb ? ab : ins ? as : ah) + F_A2); // @AARM
      assert (!(wt && lv) || ea == pc + F_AT); // @AWT
      assert (!(op && lv) || l_fpc[gi] == (nt ? ea - F_AT : ne ? ea : ea + F_AT)); // @AFP
      assert (!((th && ah != ea) || (ts && as != ea) || (tb && ab != ea))); // @ATAG
      assert (!(op && lv && ((inh && sv && !ts && as != ea - F_AT) || ((inh || wt) && bv && !tb && ab != ea - F_AT)))); // @ATMO
      assert (!(op && fly) || paddr == (pedge ? ea : ea - F_AT)); // @AFLE
      assert (!(lv && fly && !pb) || ((pslot == l_sel[gi]) == (!hv && !pedge))); // @ASLOT
      // an FT ARM that raised nothing stands at the last one's PC+1 / PC+2, so the backstop halts it
      assert (!(lv && fth && !inh) || (l_ftv[gi] && (pc == l_ftpc[gi] + F_AT || pc == l_ftpc[gi] + F_A2))); // @UHEAD
      assert (!(lv && ((fts && !op) || (fts && inb) || (ftb && !op)))); // @UBACK
      assert (!(wt && lv) || (l_ftv[gi] && pc == l_ftpc[gi] + F_AT)); // @UWAIT
      assert (!(st != ST_IDLE && cur == gi) || (hv && l_act[hix[gi]] == cur_act)); // @CURH
      assert (!(l_armed[gi] || (st != ST_IDLE && cur == gi)) || primed); // @PRM
    end
    wire tmo = tmo_drop && winner == gi;
    // the timeout, in every place the edge word can be: each MUST be refuted
    //@VACUITY
    //  timeout     (!tmo)
    //  tmospare    (!(tmo && ts))
    //  tmoload     (!(tmo && tb && !(hv && sv)))
    //  tmoflight   (!(tmo && fly && pedge && pst != P_CAP))
    //  tmocapture  (!(tmo && fly && pedge && pst == P_CAP))
    //  tmosecond   (!(drp && pl == gi && pedge && pst == P_CAP && !pkill && pb))
    //  tmoowed     (!(tmo && ne && !(fly && pedge)))
    //  tmoscan     (!(tmo && ne && hv && !bv && sq_n[gi] != 0 && pst == P_SCAN))
    //  dropped     (!(g_drop[gi] && lv && fly))
    //  edgekept    (!(ft_edge_flush[gi] && |f_kv[gi]))
  end endgenerate
  always @* if (f_ok) begin
    assert (pst <= P_CAP && (hdr_done || (pst == P_SCAN && !pkill))); // @PSTR
  end
