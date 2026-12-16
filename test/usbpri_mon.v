// usbpri_mon.v -- usb_priority_k6, THE USB LANE'S PRIORITY, WATCHED (12-15, Lean premise hpri)
//
// A second top-level beside a USB bench (iverilog -s <tb> -s usbpri_mon), reading the engine
// hierarchically through `USBPRI_ENG` (the runner passes -DUSBPRI_ENG=<tb>.dut.u_eng), so no
// bench and no src/ file changes (the harden of record hashes src/; the benches are sweep
// inputs). The usb_startup_probe precedent.
//
// THE CONTRACT (model/rtl_contracts.py usb_priority_k6; K6Prio / K6Usb premise `hpri`):
//   idle  /\  rel u <= now  /\  headValid u   ==>   win e = some u        (u = the USB lane, 0)
// as RTL signals, each the engine's own:
//   idle       st == ST_IDLE (encoding 2'd0, pe_engine.v) /\ primed /\ !config_err -- the
//              decision cycle the engine's NAMES / K11 checks read (`ck_dec`)
//   released   rel_q[0]: TF1's registered release term (live, the timestamp arrived by signed
//              difference, not armed-without-timeout). An armed lane's timestamp is its
//              deadline, so an ARMED lane is released exactly when its timeout is due
//   headValid  l_actv[hix[0]]: the lane's head slot holds a valid word
//   win        dec_v /\ winner == 0: the EDF argmin over `ready` names lane 0 (`win` is the
//              UNMASKED scheduler; an armed winner is the dispatcher's timeout pick, as winA)
// A violation prints `*** ASSERT pe_engine USBPRI: ...`; sim_run's judge reads it on every run.
// ⚠ `ready` adds three gates the Lean release does not model: the SDA hold (hz_q), the clocked
// receive's capture gate and the flag ENABLE (fl_ok). A precondition cycle such a gate holds
// is NOT excused: it is a violation like any other, reported with the gate named, because
// the premise as stated would then be stronger than the RTL.
//
// NON-VACUITY: one summary line at the end of every run,
//   USBPRI pre=<n> armed=<n> fttmo=<n> contested=<n> gated=<n> viol=<n>
//   pre        idle cycles meeting the precondition
//   armed      ... of which the USB lane was armed past its deadline (its timeout pick)
//   fttmo      ... of which that pick is a FALLTHROUGH timeout (it disarms, no halt)
//   contested  ... of which another lane was ready too (rdy_rel /\ head /\ flag, `ck_rdy`):
//              the cycles where EDF had a choice to make
//   gated      ... of which a gate outside the Lean release held lane 0 (see above)
//   viol       ... of which the scheduler did not name lane 0
//
// THE PLANTED FAULT, M_USB_PRI_PASSOVER (test side only): at every contested precondition
// cycle the scheduler's `ready` loses lane 0, so the argmin names another ready lane -- a
// scheduler that passes over the released, head-valid USB lane. Forced, not edited: the
// engine's text is untouched. Killer: test/run_usbpri.py.
//
// Sampled at the negedge (every posedge update settled; `winner` / `dec_v` are the
// combinational pick of the state the next posedge acts on), as usb_startup_probe.
`ifndef USBPRI_ENG
`define USBPRI_ENG tb_usbdev.dut.u_eng
`endif
module usbpri_mon;
  // five lanes (pe_isa.N_LANES): the bit masks below are written for it, and the
  // initial check says so loudly if the engine ever has another count
  wire [4:0] rdy_oth = `USBPRI_ENG.ck_rdy & 5'b11110;
  wire       idle    = (`USBPRI_ENG.st === 2'd0) && (`USBPRI_ENG.primed === 1'b1) &&
                       (`USBPRI_ENG.config_err === 1'b0);
  wire       rel0    = (`USBPRI_ENG.rel_q[0] === 1'b1);
  wire       hv0     = (`USBPRI_ENG.l_actv[`USBPRI_ENG.hix[0]] === 1'b1);
  wire       pre     = idle && rel0 && hv0;
  wire       named0  = (`USBPRI_ENG.dec_v === 1'b1) && (`USBPRI_ENG.winner === 3'd0);
  wire       arm0    = (`USBPRI_ENG.l_armed[0] === 1'b1);
  wire       ft0     = arm0 && (`USBPRI_ENG.ft_fall_on === 1'b1) && (`USBPRI_ENG.l_armft[0] === 1'b1);
  wire       hold0   = (`USBPRI_ENG.hz_q[0] !== 1'b1);
  wire       flag0   = (`USBPRI_ENG.fl_ok[0] !== 1'b1);
  wire       capg0   = (`USBPRI_ENG.rdy_rel[0] !== 1'b1) && !hold0;
  wire       gate0   = hold0 || flag0 || capg0;
`ifdef M_USB_PRI_PASSOVER
  // the plant: lane 0 dropped from `ready` (= ready_hd & fl_ok, pe_engine.v) at every
  // contested precondition cycle -- read from ready_hd / fl_ok / rel_q / ck_rdy, none of
  // which reads `ready`, so the force is not a loop
  // ⛔ RE-FORCED ON EVERY CHANGE: iverilog evaluates a forced expression ONCE, when the force
  // executes ("procedural continuous assignments are not yet fully supported"), so a single
  // `initial force` froze `ready` at its time-0 X and the engine never dispatched (measured
  // 12-15: 0 writebacks). Re-issuing the force whenever an input moves tracks the value.
  wire       pv_hit  = pre && (|rdy_oth);
  wire [4:0] pv_rdy  = `USBPRI_ENG.ready_hd & `USBPRI_ENG.fl_ok & ~{4'b0000, pv_hit};
  always @(pv_rdy) force `USBPRI_ENG.ready = pv_rdy;
`endif
  integer n_pre = 0, n_arm = 0, n_ft = 0, n_con = 0, n_gate = 0, n_viol = 0;
  initial if ($bits(`USBPRI_ENG.ready) != 5)
    $display("*** ASSERT pe_engine USBPRI: the monitor is written for 5 lanes, the engine has %0d",
             $bits(`USBPRI_ENG.ready));
  always @(negedge `USBPRI_ENG.clk) if (`USBPRI_ENG.ck_live === 1'b1 && pre) begin
    n_pre <= n_pre + 1;
    if (arm0) n_arm <= n_arm + 1;
    if (ft0) n_ft <= n_ft + 1;
    if (|rdy_oth) n_con <= n_con + 1;
    if (gate0) n_gate <= n_gate + 1;
    if (!named0) begin
      n_viol <= n_viol + 1;
      $display("*** ASSERT pe_engine USBPRI: idle, USB lane released (ts %0d, now %0d, armed %0d) with a valid head, but the scheduler named lane %0d (decision %b; ready %b, others ready %b, key0 %0d, hold %0d flag %0d capture %0d), at %0t",
               `USBPRI_ENG.l_timestamp[0], `USBPRI_ENG.now, arm0, `USBPRI_ENG.winner, `USBPRI_ENG.dec_v,
               `USBPRI_ENG.ready, rdy_oth, `USBPRI_ENG.key_q[0], hold0, flag0, capg0, $time);
    end
  end
  final $display("USBPRI pre=%0d armed=%0d fttmo=%0d contested=%0d gated=%0d viol=%0d",
                 n_pre, n_arm, n_ft, n_con, n_gate, n_viol);
endmodule
