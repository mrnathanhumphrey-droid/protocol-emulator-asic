  // formal/engine_props.sv -- THE SCHEDULER CONTRACTS AS SAFETY PROPERTIES OF pe_engine.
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
