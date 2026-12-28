"""gate_lane_cert -- the stage 6 certificate as a gate (Wilson 11-14: red now, green after the
program fix). Runs model/lane_cert.py on usbdev's image and checks the SHIFTI spacing rule;
every must-fire must turn its check red, or the gate is not testing what it says.

  check 1  proof_constants.spacing_of reads SHIFTI's low 8 delay bits (RTL l.1892)
  check 2  lane_cert on usbdev: certificate, release-after-writeback, arming, next-SOP fetch
           deadline, first sample, turnaround, other lanes, correction A -- all green
  M_LC_ARMJ_FLOOR   arm_j's premise weakened to the ARM floor     -> check 2 red at an arm_j
  M_LC_LATE_SOP     an extra 40-cycle nop before a handshake copy's arm_sop -> red (armed after
                    the earliest SOP: the certificate's own premise fails)
  M_LC_SHIFTI_FULL  spacing_of reads SHIFTI's whole delay field   -> check 1 red
  M_LC_LAT_IGNORED  the certificate's lateness zeroed -> check 3 red (the control's flush
                    refill lateness on PC+2 vanishes: the gate notices it lost its teeth)
  check 3  FALLTHROUGH (ArmFT, F4) under POS-4 route (b) (Wilson 12-01 OD-12): usbdev with one
           handshake copy's (HALF) arm_sop made FALLTHROUGH (ARM_MOD_FT), its PC+2 a USB receive.
           (a) LIFTED: on the USB lane alone with no ARM on another lane it is accepted (no FT
           refusal), pe_isa.pos4_lifted names it, and the certificate with that PC+2 floored at
           0 (as lane_cert does for a lifted word) holds, PC+2 below flush_refill_late.
           (b) CONTROL: the same program plus an ARM on the other lanes (image_other_arm) is not
           lifted: refused twice (a SHIFTIN at PC+2; HALF with FALLTHROUGH), and the
           certificate puts flush_refill_late on its PC+2 (the pre-POS-4 rule)
  check 4  CORESIDENT_USB (Wilson 11-14 ruling 2): proof_constants' certified usb_other_R is
           the current certificate's (gen_cert_constants), and the rule it derives refuses an
           image whose other lanes act every coresident_usb - 1 cycles and accepts one at
           coresident_usb (56 refused, 57 accepted today)
  M_LC_CERT_STALE   a stored usb_other_R one below the certificate -> check 4 red
  check 5  the branch-1 budget B and per-lane lateness per image (Wilson 11-14): model/branch_budget.json
           is today's certificate (gen_branch_budget) for every image (universe + run_branch_check)
  M_LC_BUDGET_STALE a recorded B four above its certificate      -> check 5 red
  M_LC_NOPIN_ALL    every word counted as touching a pin (the NopSplit classifier off) -> the
                    record's max_late_pin is stale on every image the split moves (check 5 red)
  M_LC_ARMGATE_OFF  no generic-lane ARM gated (branch_budget.arm_gate off) -> the UART-receive
                    images' max_late_pin is stale (check 5 red)
  M_LC_UART_FRAME_SHORT the arming premise's frame one bit short (the next start edge a bit
                    earlier: the arming margin negative, the ARM stays in J) -> stale (red)
  check 6  a negative UART arming margin (arm_gate) is refused: uart_rx_board with its REARM
           70 cycles longer is uncertified, by name
  M_LC_ARMMARGIN_OFF  the refusal off -> check 6 fails (its image certifies)
  check 7  the USB lane report's failures (lane_cert.full_report) are a refusal: usbrx_main
           (arm_sop at EOP + 311 against TIPD 78) is uncertified, by name
  M_LC_USBFAIL_OFF  the report's failures ignored -> check 7 fails
  check 8  the 1.6a queue check with the certified lateness in J (program_a2.queue_slot,
           lateness=True) is part of A2's verdict: branch_cmp_lo's window certificate fails it
           and is refused; what image_budget returns passes it
  M_LC_QUEUE_OFF  the 1.6a check skipped -> the returned certificate fails 1.6a
  check 31 THE SDA HOLD, UNCONDITIONAL (Nathan 12-27; branch_budget.hold_refusal, Lean
           HoldInv.hold_invisible + gap_rule_chip): every image with an open-drain clocked lane
           holds every release gap after a hold-loading dispatch >= the lane's max Rr + 2 + HS,
           late lane or not. ckod lane 0's SHIFT 1 shorter (gap exactly at the rule) certifies
           with hold_margin 0; 2 shorter (one cycle short, no lane late) is refused by name; the
           record's images the rule refuses name it
  M_LC_HOLD_TWIN_PASS  the clean twin must certify (as required)
  M_LC_HOLD_SHORT      the one-short image must be refused
  M_LC_HOLD_OFF        the rule switched off (branch_budget.HOLD_MUT) -> the one-short image
                       certifies (check 31 red)
  M_LC_HOLD_REFUSED_OFF  a word the RTL refuses (ck_refuse) counted as loading
                       (branch_budget.HOLD_REFUSED_MUT) -> ckdegen / ckdegen2 refused (red)
  M_LC_EDF_OFF      the EDF response scheme (K6Edf.closeA_joint_rel_edf) never tried -> every
                    image it certifies loses its B (check 5 red)
  THE ARMING PREMISE (Wilson 11-14 ruling 1): a handshake copy's arm_sop moved late by raising
  the READBIT before it by n (the chain grows by exactly n; no word shifts), n0 = the generated
  deadline (lane_cert.arm_premise_bounds) - its armed-by bound on the real program:
  M_LC_ARM_EDGE_PASS  n0: armed exactly at the deadline           -> must PASS
  M_LC_ARM_EDGE_FAIL  n0 + 1: one past it                          -> must be red
  M_LC_ARM_100        n = 100 (armed at EOP + 163 on today's program) -> must be red
  check 9  branch_budget.slot_ready names its theorem's premise (Wilson 11-17): PC+2 after a plain
           PC+1 is ready only at d >= p1b2_plain_min_d (Buf.p1b2_margin_plain_scan: 4);
           not ready at d = 3, ready at d = 4, ready after an ARM PC+1 (m1 / m3) at d = 3
  M_LC_SLOT_SPACING_OFF  the premise unchecked -> PC+2 ready at d = 3 (check 9 red)
  check 10 a FALLTHROUGH ARM's timeout word is ready only while P1B2_FILL_SCAN + L <= T
           (Buf.p1b2_margin_timeout_scan), tested directly (Wilson 11-17): L passed in, for
           L = 0 and L = 5 the rule drops it at T = FILL + L - 1 and keeps it at FILL + L; end
           to end, spacing 60 / T 35 certifies and the certificate loop called the rule
           (image_budget timeout_rule_calls). Image header through pe_isa.d_fields. The rule is
           tested as it will apply once ft_timeout is proved; while it is owed (Wilson 11-19, the
           K6 order theorem) the word is never in the certificate's ready set
  M_LC_SLOT_TIMEOUT_OFF  the rule off -> the word stays ready at T = FILL + L - 1 (check 10 red)
  check 11 a branch at a plain ARM's PC+1: neither its fall-through PC+2 (the requester never
           fetches behind a held no-prefetch word, BufEng.SReqB, Wilson 11-19) nor its taken
           target (Wilson 11-17, rule (1) removed) is ready; PC+1 is
  M_LC_SLOT_BRANCH_OFF  the taken target marked ready (check 11 red)
  M_LC_SLOT_BRPC1_OFF   PC+2 marked ready behind the branch PC+1 (check 11 red)
  check 12 a FALLTHROUGH ARM B at plain ARM A's PC+1: A's slot gives PC+1, PC+2, never PC+3 (A
           fetches two words; Wilson 11-17, rule (2) removed); B's own rule keeps its two words
  M_LC_SLOT_PC3_OFF  A's PC+3 marked ready (check 12 red)
  check 13 the readiness registry (branch_budget.READY_RULES, Wilson 11-17): every rule names its
           theorem(s); a proved rule's are at the Lean gate (gate_lean_build.KEY); every emitted
           rule is registered and every registered rule exercised; owed / counterfactual words
           never reach slot_ready (the certificate). Step 3 (Wilson 11-19): every proved rule
           names its run theorem (branch_budget.RUN_THM), at the Lean gate, its premise classes
           (gate_lean_build.PREMISES applies) equal to the rule's conditions both ways; each
           condition is tested (broken: refused; its COND_OFF switch set: ready); bridges
           (pc1_not_npf -> npf_no_issue_T) at the Lean gate. A spare-possible ARM's words go
           to the spare-capture rules (pc1_spare / pc2_plain_spare / pc2_arm_spare, SpareB,
           Wilson 11-20), never to the rules whose theorems take hempty
  M_LC_REG_NOTHEOREM  a proved rule with no theorem          (check 13 red)
  M_LC_REG_NOTLEAN    a theorem not at the Lean gate          (check 13 red)
  M_LC_REG_UNREG      an emitted rule not registered          (check 13 red)
  M_LC_REG_LEAK       owed / counterfactual words reach ready (check 13 red)
  M_LC_REG_PREMISE_DROP  a premise class dropped from a rule's conditions (check 13 red)
  M_LC_SPARE_READY    hempty untested: a spare-possible ARM's words under the hempty rules
                      (check 13 red)
  M_LC_FT_TMO_NSWAP   the S3 split off (branch_budget.FT_TMO_NSWAP_MUT, Wilson 11-25): a planted
                      FT ARM past the primed prefix has its PC+1 under ft_timeout, whose requester
                      premises hq2 / hold2 can fail there (check 13 red)
  M_LC_FT_TMO_RR      ft_timeout_rr's room unchecked (branch_budget.FT_TMO_RR_MUT, Wilson 11-29):
                      the planted FT ARM at T = Rr + 25 + B keeps its PC+1 (check 13 red)
  check 13r THE CLOSURE'S PREMISES ON LANE_CERT'S NUMBERS (step 2c, 12-15; part of check 13):
           K6Rel.wb_closeA_D_rel / head_rel_K6's applies classes (gate_lean_build.PREMISES)
           equal CLOSE_EVAL + CLOSE_NOT_EVAL both ways; on every generic lane of every image the
           window scheme certifies (gen_branch_budget.corpus, slot off) lane_cert's own lat / Z /
           Rr / xr and branch_budget's K / m / S discharge rr_base (hRr, hRrT), head_cert_rel
           (CertCR on the release gaps), nonarm_gap (hgap) and span_min / span_fixpoint (hG, hK
           per pair). The release gap: lane_cert's own gap (word_gaps takes the edge's rebase
           cycle on the first writeback of every word an ARM's edge enters, K6Close.cA). A
           planted lane (ARM -> self-timed SHIFT at price Rr + 3) is refused by check 22 and here
  M_LC_CLOSE_XR_OFF     Rr without the FT PC+1's xr = 1: hRrT fails (check 13r red)
  M_LC_CLOSE_Z_SHORT    every Z one short: CertCR's Rr <= Z fails (check 13r red)
  M_LC_CLOSE_REBASE_OFF lane_cert.EDGE_REBASE off: the planted lane passes (red)
  M_LC_CLOSE_M_ONE      m(y, z) = 1 for every pair: hG fails (check 13r red)
           EVERY SHIPPED-CERTIFIED PROGRAM (12-27, Nate's ruling): 13r covers every image the
           record (branch_budget.json) stamps certified, each rebuilt under the record's own
           certificate (branch_budget.image_budget: slot off, the SPI master premises' gaps on a
           declared SPI-target lane, the window scheme, else EDF); the EDF images' closure is
           K6Edf's (EDFC_THMS: span_edf, hGe: ds y + Rr z + 2 <= ds z + G, and hK). Coverage
           both ways: a shipped-certified program not evaluated is red
  M_LC_CLOSE_EDF_OFF    the EDF scheme not rebuilt: the EDF programs unevaluated (check 13r red)
  M_LC_CLOSE_SPI_GAPS_OFF the SPI master premises left out: B differs / uncovered (13r red)
  M_LC_CLOSE_EDF_M_ONE  m = 1 on the EDF images: hGe fails (check 13r red)
  M_LC_CLOSE_Z_SHORT_EDF / _SPI  Z one short on that family only (check 13r red)
  M_LC_EDF_HGE_OLD      branch_budget._edf_R by the old engine's span rule (EDF_HGE_MUT): the
                        record's EDF R short of K6Edf's hK (check 13r red)
           THE GRID ROUTE ON K6 (12-27, K6Grid.closeA_joint_rel_grid; GRIDC_THMS): on a
           GRID_ROUTE_K6 lane y0 of an EDF image the closure is K6Grid's -- y0's window count from
           the other lanes' release grid (_grid_k6: grid_scope, PackBound exactly,
           K0 = 3 M0 + S + 3), y0's classes on its certificate at R0 = K0 - 1 (the record's EDF R,
           larger, is implied), every other lane by EDF with y0's grid Rr as a competitor
  M_LC_CLOSE_GRID_OFF   the grid route not applied: pair_busy / uart_tx_busy hgap short (13r red)
  M_LC_CLOSE_GRID_JITTER  the grid count by independent jitter: K0 too large (check 13r red)
           THE GAP UP TO THE NEXT JOB'S LATENESS (12-27, K6GapL.closeA_joint_rel_gl; GLC_THMS):
           the RTL's writeback adds the price to the stored timestamp (pe_engine.v l.5187), so a
           job decided late can open its next release before it lands (the SPI target: the MISO
           SHIFT after the CS edge waits for its head, the SCK ARM after it is released 19 cycles
           on). On a window image whose non-ARM writebacks fall short of Rr + 3 the closure is
           K6GapL's: gap + lat(next job) >= Rr + 3 (gap_late_problems)
  M_LC_CLOSE_GAP_LATE_OFF  the gap not relaxed: the five sptgt images short (check 13r red)
  check 13s (a2/dstar, ruling (b)): hB with the slot charged -- every lane's B covers a recount
           of the other lanes' slot fetches and branch-1 refills in its own window
  M_LC_SLOT_CHARGE_OFF  CHARGE_SLOT = False (the slot-less B): hB short (check 13s red)
  M_LC_SLOT_PHI_OFF     the slot charge without Phi_z(start) (K6SlotCount.slot_issues_le) -> check 13s red
  check 13p (a2/dstar R3 (g)): K6PlainEmptyP.closeA_joint_rel_t_PSE's hLe -- on every certified
           lane, the word after a plain ARM reachable with an empty head (route B: an FT ARM's
           timeout falls through to it; route C: it is an FT ARM's unraised PC+2) is >= 23 + B late
  M_LC_EMPTY_FLOOR_OFF  lane_cert.EMPTY_FLOOR = False (the floor off) -> check 13p red
  check 13e (a2/dstar): the EDF / D* theorems' classes both ways; span_edf, dstar20_scope,
           plain_scope evaluated on the certified corpus and reported
  M_LC_CLOSE_S_SHORT    S y one short wherever it is positive: hSD fails on the lanes beside a
                        timed (FT) ARM (check 13r red)
  M_LC_CLOSE_UNTIMED_ON every ARM counted as timed and nD >= 1 for every lane (the count before
                        step 2f): hSD fails (check 13r red)
           The USB lane (task 2): K6Prio.wb_prio_K6 / head_prio_K6's classes on every
           window-certified USB image's (b') certificate: usb_rr_base and usb_gap discharged;
           and usb_cert_rel discharged (USB_CERT_REL_OPEN empty, checked both ways)
           The closure on a USB image (step 2d): K6Usb.wb_closeA_D_usb / head_usb_K6's classes
           equal the two tables above plus USBJ_EVAL, both ways; usb_pick_lag (hKu: the USB
           lane's K u = 4) within _disarm_S's USB window (K u <= 1 + usb_maxRr)
           The K11-free counterparts (step 2e): K6Nk's wb_closeA_D_rel_nk / head_rel_K6_nk in
           CLOSE_THMS (same classes, evaluated); the other gate_lean_build.NK_OF theorems ask
           exactly their original's classes plus NK_NOT_EVAL's (CloseBKNk's masked-pick budget
           hD, disarm_s), both ways
           Untimed arms never picked (step 2f): K6Timed's wb_closeA_D_rel_t / head_rel_K6_t and
           wb_closeA_D_usb_t / head_usb_K6_t ask the same classes with disarm_s EVALUATED
           (T_EVAL): per pair nD(y, z) = the timed-arming-end span count (_disarm_t; 0 for a lane
           with no timed ARM), hGD with GD = K y + K z - 1, hSD against branch_budget's S y
  check 14 the slot under contention (ContendB.slot_wait_fcfs_two, FCFS by capture): another
           lane with an ARM is an older requester, wait contend_per_lane (8) each; a word is
           ready only while its free-port margin covers the wait (PC+1 not at wait 8; PC+2 from
           d = dmin + 8; the FALLTHROUGH timeout word from T = FILL + 8 + L); idle neighbours 0
  M_LC_CONTEND_OFF    contention ignored, wait 0 (check 14 red)
  check 15 slot depth above slot_depth (2) is refused by the certificate (no theorem; Wilson
           11-17), and the record / stamp sources never read the counterfactual (drain_table's
           prefetch columns, a `ready` set, counterfactual=True)
  M_LC_DEPTH_GT2     depth 3 certified (check 15 red)
  M_LC_STAMP_READS_CF a stamp source importing drain_table (check 15 red)
  check 16 the host-interval premises (tipd_fast, min_packet) count device cycles at the device
           clock's slow edge, clock.SOURCE_PPM: a stand-in 20000 ppm moves both below 0 ppm's
  M_LC_PPM_IGNORED    SOURCE_PPM left out (check 16 red)
  check 17 an edge-paced lane with no T_ext and a late lane: queue_refusal refuses by name
           ("1.6a not checkable"), never raises out of the certificate
  M_LC_EDGEPACED_CRASH  the catch removed (check 17 red)
  check 18 the window bound's S counts the FALLTHROUGH disarms (ArmFT.disarm_noDec; (b') removes
           stalls only, Wilson 11-18): usbdev_dev's lanes 1-4 are charged USB lane 0's one disarm
           per window, R 24 (23 without it), and a lane with no FALLTHROUGH neighbour gets S 0
  M_LC_DISARM_S_OFF   the disarms left out of S (check 18 red)
  check 19 every generic lane's R names its theorem (branch_budget.R_RULES, Wilson 11-18): a lane
           with a FALLTHROUGH ARM is flushed at its own edges and cites
           RespWinB.wb_bound_winBK_fl (ft_race lane 0), an unflushed lane the window bound
           (usbdev_dev lanes 1-4); every proved rule's theorems are at the Lean gate; EDF on a
           flushed lane is owed and refused by the certificate
  M_LC_RRULE_FLUSH_OFF  a flushed lane's R cited as unflushed (check 19 red)
  check 20 the restart's start conditions (RestartB.restart_runBK -> GapRunT, step 3d): at every
           FALLTHROUGH ARM of every certified image -- the image universe slot off and at slot 2,
           and check 10's image at slot 2 (edge word ready) -- Z[c2] >= DSTAR + B - 1 and
           lat[c3] + gp[c2] >= HEAD_SLACK + B - 1 (lane_cert.restart_margins: the word after the
           edge word covers a refill timed from the flush); at least one USB-lane row and one
           generic row with the edge word ready. The certificate does not enforce this itself:
           an edge late after its release certifies with hZS0 short (11-18: +100 -> -5).
           ⛔ DECLARED EXEMPTION (Wilson 12-01, option 1; RESTART_EXEMPT, owner agent 1, clears
           after lock with option 3: the Lean restart theorem extended to lifted words, then the
           exemption removed): ONLY a USB-lane FALLTHROUGH ARM lifted under POS-4 route (b)
           (pe_isa.pos4_lifted), named, whose route (b) bound (lane_cert.route_b_margin, from
           constants: 44 vs TIPD 78 today) has margin >= 0 is reported EXEMPT by name with the
           measured minimum (lane_cert.ROUTE_B_MEASURED_MIN) beside it, and not counted red.
           Exempt rows do not count toward the non-vacuity rows. Everything else fail-closed
  M_LC_RESTART_LATE_EDGE  every FALLTHROUGH edge 100 cycles after its release (check 20 red)
  check 20p (12-25) K6PlainP.plain_start_terms: at every plain (non-FALLTHROUGH, SE0 included)
           ARM edge of every certified image, slot off and at slot 2, the edge word w0 and each
           successor c meet off + rb + Z[w0] + 2 >= DSTAR + B and off + gp[w0] + lat[c] + 2 >=
           HEAD_SLACK + B (lane_cert.plain_restart_margins; PLAIN_RESTART_FLOOR puts them in the
           certificate). Non-vacuous: a USB-lane row, a generic row and an SE0 row
  M_LC_PLAIN_RESTART_OFF  lane_cert.PLAIN_RESTART_FLOOR = False -> check 20p red
           Also the clocked park's rise (a plain edge: off = hdly; lane_cert.park_restart_margins;
           non-vacuous: a park row), and the empty-head restart's d-terms at d = 23 + B
           (K6PlainEmptyP.plain_start_terms_at; lane_cert.empty_restart_margins; non-vacuous: an
           empty-head row -- usbdev's route C ARM w104)
  M_LC_PARK_HDLY_OFF      lane_cert.PARK_HDLY_MUT (hdly taken as 0) -> check 20p's park rows red
           (12-26) the retiring-HIGH park (a SHIFT's last HIGH retires, its rise enters the
           successor): park_ret rows (w0 = c) and park_fill rows (c loaded before the last HIGH)
  M_LC_PARK_RET_OFF0      PARK_RET_OFF0_MUT (the successor entry at offset 0) -> park_ret red
  M_LC_PARK_FILL_ONEPHASE PARK_FILL_MUT (the hold as one LOW phase) -> park_fill red (12-27: on ckdense lane 0's rows,
                          d = 20, since check 31 leaves no certified clocked SHIFT below d = 39)
  M_LC_EMPTY_DTERM_OFF    lane_cert.EMPTY_DTERM_FLOOR = False -> check 20p's empty-head rows red
  M_LC_RB_BOUND_FAIL      a lifted word's route (b) bound raised past TIPD (check 20 red, for
                          that reason: the exemption cannot excuse a bad case)
  check 21 the run-level contract list (model/rtl_contracts.py, Wilson 11-19): every contract
           premise of a run-level theorem (gate_lean_build.PREMISES) maps to an RTL contract,
           every RTL contract it names is defined, and every RTL contract has a must-fire --
           registered in gate_mutant_kills when "present", else listed "owed (RTL batch)".
           And the milestone (rtl_contracts.COMPOSITION, slot_on_composition): proved only when
           every step is; a proved step's theorems at the Lean gate; an owed step says what
  M_RC_PREMISE_ORPHAN  a contract premise with no RTL contract    (check 21 red)
  M_RC_CONTRACT_NO_MF  an RTL contract (K6) with no must-fire entry (check 21 red)
  M_RC_COMP_EARLY      slot_on_composition proved with steps owed (check 21 red)
  check 22 L4 hfree's gap premise (HfreeB.hrel_of_gap, 11-21): gap >= Rr + 3 on every non-ARM
           writeback of every window-certified image, slot off and 2 (ARMs meet HrelS by their
           edge; that case on runBK is owed, rtl_contracts.COMPOSITION)
  M_LC_HFREE_EDF    the check over the EDF-certified images (pair_busy, uart_tx_busy short)
                    -> check 22 red
  check 22e the EDF images at gap >= Rr + 2 (RespEdfLe.wb_close_edf_le: hfree at or before the
           release, 11-23): the short writebacks are exactly EDF_HFREE_OWED, both ways
  M_LC_EDF_LE_STRICT the EDF check at the strict Rr + 3 (pair_busy short) -> check 22e red
  check 22g THE GRID ROUTE (MixedClose.wb_close_mixed, 11-23): for each GRID_ROUTE lane y0 of an
           EDF-certified image (slot off and 2): the other lanes carry no ARM and every price is a
           positive multiple of the lane's period (GridPack.grid_run; they start together: no
           header offset); y0's lateness is 0; the packing bound PackBound -- the most other-lane
           decisions in a K-window, 3 cycles apart, one per (lane, release), each within
           [release, release + Q_z] -- evaluated EXACTLY (search, every window offset over the
           hyperperiod), K iterated to 3M + S + 3 (S = 0: no FALLTHROUGH ARM); y0's every
           writeback gap >= R0 + 3 (hrel0, strict). Its writebacks then leave check 22e's shorts
  M_LC_GRID_JITTER  the window count with independent jitter (branch_budget._decisions, no grid)
                    -> check 22g red
  check 23 ONE PRICE PER WORD (Wilson 11-22, closing the class): every pricing path -- the stamp
           (cert_stamp._tuple), A2 (program_a2.lanes_of), lane_cert (_price) and spacing_of --
           equals pe_isa.dispatch_delay (the RTL's wb_dly) on every word of every image. A
           disagreement is red unless it is named in PRICE_DEBT; a PRICE_DEBT entry no longer
           seen is red too (remove it): fail-closed both ways
  M_LC_PRICE_BYPASS lane_cert prices from the raw delay field, not dispatch_delay -> check 23 red
  M_LC_PRICE_DEBT_STALE a PRICE_DEBT entry nothing disagrees with (a fixed path left listed)
                    -> check 23 red
  M_LC_SYMDEF_PAYLOAD SYMDEF's payload read as its delay (it is priced at the header period t,
                    Wilson 11-22, as cert_stamp and A2 price it) -> check 22 red on the
                    symbol-generator images; n/a on an ISA without OP_SYMDEF
  M_LC_FT_UNSEEN    no ARM read as FALLTHROUGH                    -> check 3 red (no FT path:
                    (a) finds no lifted PC+2, (b) no refusal and no floor)
  M_LC_FT_NOFLOOR   no lateness floor after the flush             -> check 3 red (the
                    control's PC+2 is not late by the flush refill)
  check 24 THE TIMEOUT'S LAG IS RESET (ArmW.halfRange_after_tmo, 11-23): a FALLTHROUGH timeout
           keeps ts, so its lateness (up to K + 1) is carried, and check 22's gap pays back only
           each writeback's own. From every timed FALLTHROUGH ARM's timeout (PC+1) of every lane
           of every window-certified image (slot off and 2), every path must reach, before a
           second timed FALLTHROUGH ARM, a no-timeout ARM (its edge rebases ts: the lag is reset,
           ArmW.halfRange_episode) or a timed plain ARM (its timeout halts the lane) -- or carry
           a gap surplus sum(gap - (Rr + 3)) >= K + 1 (ArmW.reset_at_wb). Vacuous (no timed
           FALLTHROUGH ARM) is red
  M_LC_TMO_CHAIN    every no-timeout ARM read as a timed FALLTHROUGH ARM (the timeouts chain)
                    -> check 24 red
  check 25 FT EDGE READINESS ONLY IN THE EDGE-FIRST ORDER (Wilson 11-24): at slot 2, every FT
           arming of every image whose edge word is counted ready (ft_edge_inputs) is beyond the
           lane's primed prefix (offset >= slot_depth: priming loads head + spare, agent 1
           11-24): there the edge word is the ARM's first
           slot fetch and ft_edge_margin_scan + the port-wait test bound its capture by the edge
           (K10). An ARM captured at start-up (PC+1 primed first) is ft_edge_startup (owed) and
           charged the refetch. Vacuous (no FT arming) is red
  M_LC_FT_STARTUP_READY the start-up order not told apart (an ARM at start-up gets ft_edge)
                    -> check 25 red
  check 26 THE RENAMING'S PREMISES, ENFORCED PER IMAGE (Wilson 11-24, option 3): every FT arming
           of the corpus (slot off) with branch_budget.ft_premise_rows' three sound conditions --
           (a) hnpf: PC+2 not a no-prefetch word; (b) hsrn: offset 0 (never renamed) or beyond
           the primed prefix at a free port; (c) hsurv: T >= FILL + 2 * wait + L (or no timeout)
           -- every certified image's armings pass all three, and each planted image is refused
           with its reason. Vacuous (no FT arming) is red.
           12-06 K6 REPOINT (K6 the run of record): hsrn and hsurv RETIRED
           (branch_budget.FT_PREM_RETIRED) -- their planted images are no longer refused for
           them, and no run theorem behind READY_RULES (RUN_THM, gate_lean_build.PREMISES) may
           cite them. 12-07 (item 6): hnpf RETIRED too, measured on the RTL (the planted hnpf
           image traced at 15 edge phases, replay_k6 GREEN on every row)
  M_LC_FT_HNPF      a planted FT ARM whose PC+2 is a BRANCH_BIT: NOT refused citing hnpf (retired)
  M_LC_FT_HSRN      a planted FT ARM at offset 1: NOT refused citing hsrn (retired on K6)
  M_LC_FT_HSURV     a planted FT ARM with timeout 4 < FILL: NOT refused citing hsurv (retired)
  M_LC_FT_RETIRE_OFF the retirement undone (branch_budget.FT_RETIRE_MUT): the planted hsrn /
                    hsurv images refused citing them again (they still reach the cases)
  M_LC_FT_RETIRED_CITED a run theorem planted citing hsrn -> check 26 red
  M_LC_FT_WINDOW_OFF the K6P window unchecked (branch_budget.FT_WINDOW_MUT) -> check 13 red: the
                    FT run theorems (pc1_heldP6 / pc1_readyP6 / ready_ft_edge_tagP6) hold on the
                    RTL-side run only where no other lane is armed plain or parks (ft_window)
  M_LC_FT_NESTED_PC1 / _PC2  a planted FT ARM at another FT ARM's PC+1 / PC+2, refused citing the
                    nesting (check 27; agent 1 11-24: the RTL mishandles a nested FT ARM)
  M_LC_FT_NEST_OFF  the nesting refusal off (branch_budget.FT_NEST_MUT): the planted images are not
                    refused for it
  (each must-fire also needs the refusal: with branch_budget.FT_PREM_MUT the planted images
   are not refused for that reason -> red)
  check 28 THE RECOVERED / CAN RECEIVE PRICED (DEF-16, docs/PRICING_CLKREC_CANACK.md section 1):
           lane_cert's eps_max reproduces the ruled tables; clean NRZ and CAN images certify
  M_LC_REC_D33      a recovered receive at d = 33 (< 34: reanFloor below D*) refused
  M_LC_REC_EPS_OVER an NRZ lane declaring eps above H / (N d) refused
  M_LC_CAN_EPS_OVER a CAN lane declaring eps above min(SJW, H) / (10 d) refused
  M_LC_REC_UNDECLARED a recovered receive with no declared bus premise refused (fail closed)
  M_LC_REC_D34_PASS / M_LC_REC_CLEAN_PASS  the boundary d = 34 and the clean images certify
           (each refusal must-fire also runs with its lane_cert switch: the switch lets it through)
  check 29 THE CAN ACK, FORM A (section 2): the ruled envelope (500 k, 40 m alone) certifies
  M_LC_CANACK_LEN_1M a bus 1 m longer than form A allows refused (CAN_ACK_MUT lets it through)
  M_LC_CANACK_EARLY  an ACK released before slot + e refused;  M_LC_CANACK_UNDECLARED no bus refused
  M_LC_CANACK_CLEAN_PASS / _EDGE_PASS  40 m and the longest certified length certify
  M_LC_CANACK_OWNER_PASS  CAN_LANE as the CRC owner: a VPIN 13 branch after its START (the
           unit's CRC_OK, lane_cert.crc_owned_words, 12-07) certified; M_LC_CANACK_OWNER_OFF the
           rule off (CAN_ACK_OWNER_MUT) refuses it as CRC15; M_LC_CANACK_OWNER_PRESTART a branch
           ahead of the START still refused
  check 30 THE WINDOW COUNTER (section 5): run_window's simulated B delays fall in the regions the
           certificate states; M_LC_WIN_ACCEPT_WIDE (accept one cycle wider, WIN_MUT lets it
           through), M_LC_WIN_EARLY_UNSEEN (EARLY claimed before WIN's writeback),
           M_LC_WIN_ARMED_LATE (window closes before arming), M_LC_WIN_UNDECLARED -- refused;
           M_LC_WIN_CLEAN_PASS / _EDGE_PASS certify
Static, < 2 s. Usage: python model/gate_lane_cert.py [dir holding usbdev.py]
"""
from __future__ import annotations

import contextlib
import io
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def _setup(img_dir=None):
    sys.path[:0] = [HERE, os.path.join(ROOT, "test")]
    import lane_cert as LC                           # (puts test/ first on the path itself)
    import proof_constants as PC
    if img_dir:
        sys.path.insert(0, img_dir)                  # the image module given wins
    import usbdev as V
    return LC, PC, V


def check_spacing(PC, I):
    w = I._unpack(I.ACT_FIELDS, I.act_shifti(0xA5, 1, 40), I.ACT_BYTES)
    got = PC.spacing_of(w, I)
    return got == 40, "spacing_of(SHIFTI 0xA5 @ 40) = %d (want 40)" % got


def run_cert(LC, img, quiet=True):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf) if quiet else contextlib.nullcontext():
        fails = LC.full_report(img, "usbdev")
    return fails, buf.getvalue()


def ft_program(LC, V, I):
    """usbdev's program with one handshake copy's arm_sop (an edge ARM, not after an SE0 ARM, not
    the lane's first word, whose PC+2 is a SHIFTIN) made FALLTHROUGH: (program, word)"""
    img = V.image()
    g = LC.lane_graph(img, I.USB_LANE, I)
    base = min(g)
    preds = {w: [p for p in g if w in g[p][1]] for w in g}
    for w in sorted(g):
        if (w == base or LC.arm_kind(g[w][0], I) != "edge" or not preds[w] or
                all(LC.arm_kind(g[q][0], I) == "se0" for q in preds[w])):
            continue
        if w + 2 in g and g[w + 2][0]["op"] == I.OP_SHIFTIN:
            p = V.device_program()
            x = g[w][0]
            bit = I.ARM_MOD_FT
            p[w - base] = I.act(x["op"], x["pin"], x["level"], 500, count=x["count"], q=x["q"],
                                pinb=x["pinb"], mod=x["mod"] | bit)
            return p, w
    return None, None


def image_other_arm(V, I, prog):
    """`prog` as usbdev's lane 0 with the other lanes' shared region holding an ARM (a plain
    edge ARM, then usbdev's REARM; image_others_at's layout): POS-4's lift does not apply"""
    l0 = I.ACT_BASE
    lp = l0 + len(prog) * I.ACT_BYTES
    p = list(prog) + [I.act_arm(1, 0, 500), I.act(I.OP_REARM, 0, 0, 500)]
    hs = [I.hdr(V.DM, I.PIN_NONE, 1, V.D, 0, 2 * V.D, 3 * V.D, l0)]
    hs += [I.hdr(I.UO0 + n - 1, I.UO0 + n - 1, 1, 500, 0, 200, 240, lp)
           for n in range(1, I.N_LANES)]
    return I.join_image(hs, p)


def _ft_case(LC, I, img, w):
    """(PC+2 refused, HALF + FT refused, w in pos4_lifted, PC+2 lateness or None, k) for FT ARM w
    of `img`; the certificate floors as lane_cert.full_report does (a lifted ARM's PC+2 at 0,
    every other at ft_flush_late)"""
    import proof_constants as PC
    fails, _o = run_cert(LC, img)
    refused = any(f[0] == "FT" and f[1].startswith("w%d PC+2" % w) for f in fails)
    halfed = any(f[0] == "FT" and f[1].startswith("w%d HALF" % w) for f in fails)
    lifted = I.pos4_lifted(img) if hasattr(I, "pos4_lifted") else set()
    k = PC.load()
    g, preds, gaps = LC.build(img, I.USB_LANE, LC.premises(k), I)
    fts = LC.ft_paths(g, I)
    floor = {c2: (0 if a in lifted else LC.ft_flush_late(0))
             for a, (_c1, c2) in fts.items() if c2 in g}
    xr = {c1: 1 for c1, _c2 in fts.values() if c1 in g}
    cert = LC.certificate(g, preds, gaps, k, 0, 2, floor=floor, xr=xr)
    late = cert[0].get(fts[w][1], 0) if (w in fts and cert is not None) else None
    return refused, halfed, w in lifted, late, k


def check_ft(LC, V, I):
    """POS-4 route (b) (Wilson 12-01 OD-12) on a handshake copy's arm_sop made FALLTHROUGH (it keeps
    its HALF bit; its PC+2 is a USB receive):
    (a) LIFTED -- usbdev's image (USB lane alone, no ARM on another lane): no FT refusal for it,
        pe_isa.pos4_lifted names it, and the certificate with its PC+2 floored at 0 (as
        lane_cert computes a lifted word) holds with that PC+2 below flush_refill_late;
    (b) CONTROL -- the same program with an ARM on the other lanes (image_other_arm): the lift
        does not apply, both refusals fire (a SHIFTIN at PC+2; HALF with FALLTHROUGH) and the
        certificate puts the flush refill's lateness (flush_refill_late) on PC+2"""
    p, w = ft_program(LC, V, I)
    if p is None:
        return False, "no handshake arm_sop with a SHIFTIN at PC+2 to test on"
    r_a, h_a, l_a, late_a, k = _ft_case(LC, I, V.image(prog=p), w)
    ok_a = (not r_a and not h_a and l_a and late_a is not None
            and late_a < k["flush_refill_late"])
    r_b, h_b, l_b, late_b, _k = _ft_case(LC, I, image_other_arm(V, I, p), w)
    floored = late_b is not None and late_b >= k["flush_refill_late"]
    ok_b = r_b and h_b and not l_b and floored
    return ok_a and ok_b, (
        "arm_sop w%d made FALLTHROUGH: (a) LIFTED (USB lane alone) %s -- refused %s, pos4_lifted "
        "%s, PC+2 late %s < flush_refill_late %d; (b) CONTROL (+ an ARM on another lane) %s -- "
        "PC+2 refused %s, HALF + FALLTHROUGH refused %s, PC+2 late by the flush refill %s"
        % (w, "OK" if ok_a else "BAD", r_a or h_a, l_a, late_a, k["flush_refill_late"],
           "OK" if ok_b else "BAD", r_b, h_b, floored))


def image_others_at(V, I, d):
    """usbdev's image with every other lane's word acting every `d` cycles (usbdev.image's own
    layout; its other lanes act every 500)"""
    p = V.device_program()
    l0 = I.ACT_BASE
    lp = l0 + len(p) * I.ACT_BYTES
    p = p + [I.act(I.OP_REARM, 0, 0, d)]
    hs = [I.hdr(V.DM, I.PIN_NONE, 1, V.D, 0, 2 * V.D, 3 * V.D, l0)]
    hs += [I.hdr(I.UO0 + n - 1, I.UO0 + n - 1, 1, 500, 0, 200, 240, lp)
           for n in range(1, I.N_LANES)]
    return I.join_image(hs, p)


def arming_case(LC, V, I, n):
    """(armed late?, armed-by, deadline, word) with the READBIT before the first handshake copy's
    arm_sop raised by n"""
    g = LC.lane_graph(V.image(), I.USB_LANE, I)
    base = min(g)
    for w in sorted(g):
        x = g[w][0]
        if x["op"] == I.OP_READBIT and any(LC.arm_kind(g[t][0], I) == "edge" for t in g[w][1]):
            sop = next(t for t in g[w][1] if LC.arm_kind(g[t][0], I) == "edge")
            p = V.device_program()
            p[w - base] = I.act(x["op"], x["pin"], x["level"], x["delay"] + n, count=x["count"],
                                q=x["q"], pinb=x["pinb"], mod=x["mod"])
            f, _o = run_cert(LC, V.image(prog=p))
            wb, dl = LC.full_report.last.get("arm_wb", {}).get(sop, (None, None))
            return any(e[1] == "armed late w%d" % sop for e in f), wb, dl, sop
    return None, None, None, None


def check_coresident(PC, V, I):
    import gen_cert_constants as G
    k = PC.load()
    cur = G.certified()
    fresh = all(k.get(c) == v for c, v in cur.items())
    lim = k["coresident_usb"]
    refused = bool(PC.usb_coresident_problems(image_others_at(V, I, lim - 1), k))
    accepted = not PC.usb_coresident_problems(image_others_at(V, I, lim), k)
    ok = fresh and refused and accepted
    return ok, ("usb_other_R stored %s, certificate %s (%s); coresident_usb %d: %d refused %s, "
                "%d accepted %s" % (k.get("usb_other_R"), cur.get("usb_other_R"),
                                    "current" if fresh else "STALE", lim, lim - 1, refused, lim,
                                    accepted))


def _slot_graph(I, d, pc1_arm=False):
    """ARM w0 -> PC+1 w1 -> PC+2 w2 -> w3 -> w0, PC+1 -> PC+2 released d apart (rd = gaps[w1][-1]
    + the held part of gaps[w2], here none). w3 is a LOOP (no-prefetch): w0 is captured into an
    empty head (arm_capture_empty, Wilson 11-19)"""
    arm = {"op": I.OP_ARM, "mod": 0, "delay": 0}
    plain = {"op": I.OP_LEVEL, "mod": 0, "delay": 0}
    loop = {"op": I.OP_LOOP, "mod": 0, "delay": 0}
    g = {0: (arm, [1]), 1: (arm if pc1_arm else plain, [2]), 2: (plain, [3]), 3: (loop, [0])}
    gaps = {0: [1], 1: [d], 2: [5], 3: [5]}
    return g, gaps


def check_slot_spacing(BB, PC, I):
    """check 9: branch_budget.slot_ready marks PC+2 ready only under its theorem's premise --
    Buf.p1b2_margin_plain_scan needs d >= p1b2_plain_min_d (4): at d = 3 PC+2 is NOT ready, at
    d = 4 it is; PC+1 ready either way; PC+1 a plain edge ARM (p1b2_margin_arm_scan, m1 / m3, no
    premise) keeps PC+2 ready at d = 3"""
    k = PC.load()
    dmin = k["p1b2_plain_min_d"]
    g3, gp3 = _slot_graph(I, dmin - 1)
    g4, gp4 = _slot_graph(I, dmin)
    gm, gpm = _slot_graph(I, dmin - 1, pc1_arm=True)
    lo = BB.slot_ready(g3, I, 2, gp3, k)
    hi = BB.slot_ready(g4, I, 2, gp4, k)
    m13 = BB.slot_ready(gm, I, 2, gpm, k)
    # dmin == 4: the literal premise of Buf.p1b2_margin_plain_scan (`4 ≤ d`)
    ok = dmin == 4 and 1 in lo and 2 not in lo and 2 in hi and 2 in m13
    return ok, ("slot_ready PC+2: d = %d %s, d = %d %s, m1/m3 at d = %d %s (p1b2_plain_min_d %d)"
                % (dmin - 1, "not ready" if 2 not in lo else "READY",
                   dmin, "ready" if 2 in hi else "NOT READY",
                   dmin - 1, "ready" if 2 in m13 else "NOT READY", dmin))


def check_slot_contend(BB, PC, I):
    """check 14: the slot under contention (ContendB, FCFS by capture, Wilson 11-17) -- another
    lane with an ARM is an older requester (slot_contenders 1, slot_wait = contend_per_lane);
    a word is ready only while its free-port margin covers the wait: at wait 8, PC+1 (margin 0)
    is not ready, PC+2 at d = dmin + 8 is and at dmin + 7 is not; the FALLTHROUGH timeout word
    needs T >= FILL + wait + L; an image whose other lanes have no ARM waits 0"""
    import lane_cert as LC
    k = PC.load()
    cpl = k["contend_per_lane"]
    dmin = k["p1b2_plain_min_d"]
    fill = k["p1b2_fill_scan"]
    probs = []
    gA, gpA = _slot_graph(I, dmin)
    idle = {0: ({"op": I.OP_LEVEL, "mod": 0, "delay": 0}, [0])}
    graphs = {0: (gA, None, gpA), 1: (gA, None, gpA), 2: (idle, None, {0: [5]})}
    nc, wt = BB.slot_contenders(graphs, I, 0), BB.slot_wait(graphs, I, 0, k)
    if nc != 1 or wt != cpl:
        probs.append("contenders %d, wait %d (want 1, %d)" % (nc, wt, cpl))
    free = BB.slot_ready(gA, I, 2, gpA, k, contend=0)
    busy = BB.slot_ready(gA, I, 2, gpA, k, contend=cpl)
    if not ({1, 2} <= free) or (busy & {1, 2}):
        probs.append("free port %s, wait %d %s (want {1, 2} then none)"
                     % (sorted(free), cpl, sorted(busy)))
    g8, gp8 = _slot_graph(I, dmin + cpl)
    g7, gp7 = _slot_graph(I, dmin + cpl - 1)
    if 2 not in BB.slot_ready(g8, I, 2, gp8, k, contend=cpl) or \
            2 in BB.slot_ready(g7, I, 2, gp7, k, contend=cpl):
        probs.append("PC+2 at d = dmin + wait not ready, or at dmin + wait - 1 ready")
    prem = LC.premises(k)
    tres = {}
    for T in (fill + cpl - 1, fill + cpl):
        g, _p, gaps = LC.build(_ft_slot_image(I, T, d1=60), 0, prem, I)
        (a, (c1, _c2)), = LC.ft_paths(g, I).items()
        rdy = BB.slot_ready(g, I, 2, gaps, k, contend=cpl, statuses=("proved", "owed"))
        tres[T] = c1 in rdy and c1 not in BB.slot_timeout_drop(g, I, rdy, {a: 0}, k, contend=cpl)
    if tres[fill + cpl - 1] or not tres[fill + cpl]:
        probs.append("timeout word at wait %d: T %d %s, T %d %s"
                     % (cpl, fill + cpl - 1, tres[fill + cpl - 1], fill + cpl, tres[fill + cpl]))
    img = _ft_slot_image(I, TIMEOUT_E2E[0], d1=TIMEOUT_E2E[1])
    g_img = {l: LC.build(img, l, prem, I) for l in I.lane_programs(img)}
    if BB.slot_wait(g_img, I, 0, k) != 0:
        probs.append("check 10's image (other lanes idle) waits %d" % BB.slot_wait(g_img, I, 0, k))
    return not probs, ("; ".join(probs[:3]) if probs else
                       "one older requester: wait %d; PC+1 / PC+2 ready free, not at wait %d; "
                       "PC+2 ready from d = %d; timeout word from T = FILL + %d; idle neighbours "
                       "wait 0" % (cpl, cpl, dmin + cpl, cpl))


#: the sources that make the record and the stamp, and what they must never read (Wilson 11-17)
CF_SOURCES = ("model/gen_branch_budget.py", "model/cert_stamp.py")
CF_TOKENS = ("drain_table", "ready=", "counterfactual=True")


def cf_reads(texts):
    """[(source, token)]: a record / stamp source that reads the counterfactual"""
    return [(src, t) for src, txt in texts.items() for t in CF_TOKENS if t in txt]


def check_depth(BB, PC, I, texts=None):
    """check 15: depth above the buffer's is refused (Wilson 11-17): with SLOT = slot_depth + 1
    check 10's image has no certificate and the reason names the depth; at slot_depth it
    certifies. And the record / stamp sources never read the counterfactual (the drain table's
    prefetch columns, a `ready` set, `counterfactual=True`)."""
    k = PC.load()
    dep = k["slot_depth"]
    img = _ft_slot_image(I, TIMEOUT_E2E[0], d1=TIMEOUT_E2E[1])
    saved = BB.SLOT
    try:
        BB.SLOT = dep + 1
        r3 = BB.image_budget(img)
        BB.SLOT = dep
        r2 = BB.image_budget(img)
    finally:
        BB.SLOT = saved
    if texts is None:
        texts = {}
        for src in CF_SOURCES:
            with open(os.path.join(ROOT, src), encoding="utf-8") as fh:
                texts[src] = fh.read()
    reads = cf_reads(texts)
    ok = (r3["B"] is None and "slot depth" in (r3["reason"] or "") and r2["B"] is not None
          and not reads)
    return ok, ("SLOT %d: %s; SLOT %d: %s; record / stamp read the counterfactual: %s"
                % (dep + 1, "refused" if r3["B"] is None else "CERTIFIED B %s" % r3["B"],
                   dep, "B %s" % r2["B"] if r2["B"] is not None else "NO CERTIFICATE",
                   ", ".join("%s (%s)" % x for x in reads) if reads else "none"))


def check_ppm(LC):
    """check 16: the host-interval premises count device cycles at the device clock's slow edge
    (clock.SOURCE_PPM): with a stand-in 20000 ppm, tipd_fast and min_packet both drop below
    their values at 0 ppm; at the declared ppm they equal floor(nominal x (1 - ppm / 1e6))"""
    import clock
    saved = dict(clock.SOURCE_PPM)
    try:
        cur = LC.premises()
        clock.SOURCE_PPM.clear()
        clock.SOURCE_PPM.update({t: 0 for t in saved})
        p0 = LC.premises()
        clock.SOURCE_PPM.update({t: 20000 for t in saved})
        p2 = LC.premises()
    finally:
        clock.SOURCE_PPM.clear()
        clock.SOURCE_PPM.update(saved)
    moved = p2["tipd_fast"] < p0["tipd_fast"] and p2["min_packet"] < p0["min_packet"]
    return moved, ("tipd_fast %d / min_packet %d at the declared %d ppm; at 0 ppm %d / %d, at "
                   "20000 ppm %d / %d" % (cur["tipd_fast"], cur["min_packet"],
                                          max(saved.values()), p0["tipd_fast"],
                                          p0["min_packet"], p2["tipd_fast"], p2["min_packet"]))


def check_edge_paced(BB):
    """check 17: an edge-paced lane (a peer-released SPI target, gate_a2_program's image) with no
    T_ext registered for its image, and a late lane: queue_refusal refuses by name ("1.6a not
    checkable ... EDGE-PACED") instead of raising out of the certificate"""
    import pe_proto
    tg = pe_proto.SPITarget(mode=0, sck=4, mosi_pin=5, nbytes=3)
    img = pe_proto.image({0: tg.program()}, {0: tg.header()}, t_ext=tg.t_ext())
    try:
        why = BB.queue_refusal(img, 0, {0: {"max_late": 1}})
    except ValueError as exc:      # EdgePacedNoTExt (a ValueError) escaping: the defect, red
        return False, "queue_refusal raised %s: %s" % (type(exc).__name__, str(exc)[:70])
    ok = bool(why) and "not checkable" in why and "EDGE-PACED" in why
    return ok, "edge-paced lane, no T_ext, a late lane: %s" % ((why or "NOT REFUSED")[:90])


#: check 18's expected figures (Wilson 11-18): usbdev_dev's lanes 1-4 response with USB lane 0's
#: FALLTHROUGH disarm charged (23 before the disarm was counted)
DISARM_IMAGE, DISARM_LANES, DISARM_R = "usbdev_dev.hex", (1, 2, 3, 4), 24


def check_disarm_s(BB, LC):
    """check 18: S counts the other lanes' FALLTHROUGH disarms -- usbdev_dev's lanes 1-4 at R 24
    with B and J 1 unchanged; and _disarm_S is 0 for a lane whose neighbours have no FALLTHROUGH
    ARM (a plain-ARM image's lane 1)"""
    import gen_branch_budget as GB
    import proof_constants as PC
    corp = dict(GB.corpus())
    r = BB.image_budget(corp[DISARM_IMAGE])
    if r["B"] is None:
        return False, "%s not certified: %s" % (DISARM_IMAGE, (r["reason"] or "")[:70])
    Rs = {l: (r["lanes"].get(l) or {}).get("R") for l in DISARM_LANES}
    js = {l: 1 + (r["lanes"].get(l) or {}).get("max_late", 0) for l in DISARM_LANES}
    I = LC._isa()
    prem = LC.premises(PC.load())
    plain = corp["sptgt_m0_image.hex"]
    progs = I.lane_programs(plain)
    graphs = {l: LC.build(plain, l, prem, I) for l in progs}
    s0 = BB._disarm_S(1, sorted(progs), graphs, {l: 0 for l in progs}, 40)
    ok = all(v == DISARM_R for v in Rs.values()) and all(v == 1 for v in js.values()) and s0 == 0
    return ok, ("%s lanes 1-4 R %s (want %d), J %s; plain image S %d"
                % (DISARM_IMAGE, sorted(set(Rs.values()), key=str), DISARM_R,
                   sorted(set(js.values())), s0))


def check_r_rules(BB, LC):
    """check 19: the R registry -- ft_race's lane 0 (FALLTHROUGH, USB receive not live) rests on
    window_flushed (edf_flushed under EDF, owed), usbdev_dev's certified lanes 1-4 on window; every
    proved rule's theorems are at the Lean gate (gate_lean_build.KEY)"""
    import gen_branch_budget as GB
    import gate_lean_build as GL
    import proof_constants as PC
    I = LC._isa()
    corp = dict(GB.corpus())
    prem = LC.premises(PC.load())
    g0 = LC.build(corp["ft_race.hex"], 0, prem, I)[0]
    rw, re_ = BB.r_rule(g0, I, "window"), BB.r_rule(g0, I, "edf")
    r = BB.image_budget(corp[DISARM_IMAGE])
    rl = sorted({(r["lanes"].get(l) or {}).get("r_rule") for l in DISARM_LANES}, key=str)
    missing = sorted(t for v in BB.R_RULES.values() if v["status"] == "proved"
                     for t in v["theorems"] if t.split(".")[-1] not in GL.KEY)
    owed_ok = BB.R_RULES[re_]["status"] == "owed" if re_ in BB.R_RULES else False
    ok = rw == "window_flushed" and re_ == "edf_flushed" and owed_ok and rl == ["window"] \
        and not missing
    return ok, ("ft_race lane 0: %s / %s%s; %s lanes 1-4: %s; theorems not at the Lean gate: %s"
                % (rw, re_, " (owed)" if owed_ok else "", DISARM_IMAGE, rl, missing or "none"))


def check_hfree(BB, LC, I, scheme="window", slack=3, owed=None, covered=frozenset()):
    """check 22 (L4 hfree, 11-21): HfreeB.hrel_of_gap's premise -- gap >= Rr + 3 on every non-ARM
    writeback (lane_cert.hfree_short) of every lane of every image the WINDOW scheme certifies
    (the composition's response bound, RespWinB.wb_bound_winBK_fl), the image universe slot off
    and at slot 2, read from each lane's certified fixpoint. `scheme="edf"` (must-fire
    M_LC_HFREE_EDF): the same check over the EDF-certified images, where pair_busy and
    uart_tx_busy are short (their EDF hfree is owed separately, rtl_contracts.COMPOSITION)."""
    import gen_branch_budget as GB
    orig = LC.certificate
    per = {}

    def spy(g, preds, gaps, k, B, tail, *a, **kw):
        r = orig(g, preds, gaps, k, B, tail, *a, **kw)
        if r is not None:
            per[min(g)] = (g, gaps, r[2])
        return r
    saved = BB.SLOT
    rows, nimg, nwb = [], 0, 0
    shorts = set()
    LC.certificate = spy
    try:
        for slot in (None, 2):
            BB.SLOT = slot
            for name, img in GB.corpus():
                per.clear()
                if BB._image_budget(img, scheme=scheme)["B"] is None:
                    continue
                nimg += 1
                for base, (g, gaps, Rr) in sorted(per.items()):
                    nwb += sum(len(gaps[w]) for w in g if g[w][0]["op"] != I.OP_ARM)
                    for w, i, gp, rr in LC.hfree_short(g, gaps, Rr, I, slack):
                        rows.append("%s (slot %s) w%d wb %d gap %d < Rr %d + %d"
                                    % (name, slot, w, i, gp, rr, slack))
                        if (name, base) not in covered:
                            shorts.add((name, base, w))
    finally:
        LC.certificate = orig
        BB.SLOT = saved
    if nimg == 0:
        return False, "no %s-certified image: the check is vacuous" % scheme
    if owed is not None:
        new, gone = sorted(shorts - owed), sorted(owed - shorts)
        if new or gone:
            return False, ("EDF gap >= Rr + %d: short and not owed %s; owed but no longer short "
                           "(remove it) %s" % (slack, new[:3], gone))
        return True, ("EDF gap >= Rr + %d (RespEdfLe.wb_close_edf_le) on %d writebacks of %d "
                      "EDF-certified image runs; short exactly the owed %s"
                      % (slack, nwb, nimg, sorted(owed)))
    if rows:
        return False, "%d writeback(s) short of hrel_of_gap: %s" % (len(rows), "; ".join(rows[:3]))
    return True, ("gap >= Rr + 3 on all %d non-ARM writebacks of %d %s-certified image runs "
                  "(slot off and 2): HfreeB.hrel_of_gap's premise" % (nwb, nimg, scheme))


def _ft_prem_image(I, case):
    """check 26's planted images (check 10's shape, _ft_slot_image): "hnpf" -- the ARM beyond the
    primed prefix with its PC+2 a BRANCH_BIT (no-prefetch); "hsrn" -- the ARM at offset 1;
    "hsurv" -- the ARM beyond the prefix with timeout 4 (< P1B2_FILL_SCAN 9)"""
    T, d1 = TIMEOUT_E2E
    if case == "hsrn":
        return _ft_slot_image(I, T, d1=d1, lead=1)
    if case == "hsurv":
        return _ft_slot_image(I, 4, d1=d1, lead=3)
    lead = 3
    l0 = I.ACT_BASE
    prog = [I.act(I.OP_LEVEL, I.UO0, 0, d1) for _ in range(lead)]
    prog += [I.act_arm(1, 0, T, ft=True), I.act(I.OP_REARM, 0, 1, d1),
             I.act_branch_bit(1, 0, lead + 3, min(max(I.BR_W_MIN, d1), I.BR_W_MAX)),
             I.act(I.OP_LEVEL, I.UO0, 0, d1), I.act(I.OP_REARM, 0, 1, d1)]
    lp = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    headers = [I.hdr(I.UO0, I.UO0, 1, d1, 0, *I.d_fields(d1), l0)]
    for j in range(1, I.N_LANES):
        headers.append(I.hdr(j + 1, j + 1, 0, 500, 0, 200, 240, lp))
    return I.join_image(headers, prog)


def _ft_nest_image(I, gap):
    """check 27's planted image: _ft_slot_image's lane 0 (lead 3, beyond the primed prefix) with a
    second FT ARM at the first one's PC+`gap` (1 or 2)"""
    T, d1 = TIMEOUT_E2E
    l0 = I.ACT_BASE
    prog = [I.act(I.OP_LEVEL, I.UO0, 0, d1) for _ in range(3)]
    prog.append(I.act_arm(1, 0, T, ft=True))
    if gap == 2:
        prog.append(I.act(I.OP_REARM, 0, 1, d1))
    prog += [I.act_arm(1, 0, T, ft=True), I.act(I.OP_REARM, 0, 1, d1),
             I.act(I.OP_LEVEL, I.UO0, 1, d1), I.act(I.OP_LEVEL, I.UO0, 0, d1),
             I.act(I.OP_REARM, 0, 1, d1)]
    lp = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    headers = [I.hdr(I.UO0, I.UO0, 1, d1, 0, *I.d_fields(d1), l0)]
    for j in range(1, I.N_LANES):
        headers.append(I.hdr(j + 1, j + 1, 0, 500, 0, 200, 240, lp))
    return I.join_image(headers, prog)


def check_ft_nested(BB, LC, I, mut=False):
    """check 27 (agent 1 / Wilson 11-24): no certified image has an FT ARM at another FT ARM's
    PC+1 or PC+2, and the planted nested images (PC+1, PC+2) are refused citing it.
    -> (ok, message, {gap: (refused, reason)}). `mut`: branch_budget.FT_NEST_MUT."""
    import gen_branch_budget as GB
    import proof_constants as PC
    k = PC.load()
    saved = (BB.SLOT, BB.FT_NEST_MUT)
    nft, bad, planted = 0, [], {}
    try:
        BB.SLOT, BB.FT_NEST_MUT = None, mut
        for name, img in GB.corpus():
            lanes = sorted(I.lane_programs(img))
            graphs = BB._graphs(img, lanes, {}, LC.premises(k), I)
            for l in lanes:
                g = graphs[l][0]
                if not g:
                    continue
                nft += len(LC.ft_paths(g, I))
                pairs = BB.ft_nested(g, I)
                if pairs and BB.image_budget(img)["B"] is not None:
                    bad.append("%s lane %d %s" % (name, l, pairs))
        for gap in (1, 2):
            r = BB.image_budget(_ft_nest_image(I, gap))
            planted[gap] = (r["B"] is None and "a nested FT ARM" in (r["reason"] or ""),
                            r["reason"])
    finally:
        BB.SLOT, BB.FT_NEST_MUT = saved
    miss = [g for g, (ok, _r) in planted.items() if not ok]
    if bad or miss:
        return False, ("certified images with a nested FT ARM %s; planted nested images not "
                       "refused for it: PC+%s" % (bad[:3], miss)), planted
    return True, ("%d FT ARMs in the corpus, none nested in a certified image; the planted nested "
                  "images (PC+1, PC+2) refused" % nft), planted


def check_ft_premises(BB, LC, I, mut=False, retire_mut=False, cite=None):
    """check 26 (Wilson 11-24, option 3 ENFORCED; 12-06 K6 repoint): the renaming's premises
    hnpf / hsrn / hsurv per image. A premise in branch_budget.FT_PREM_RETIRED (K6 run of record)
    is no longer refused -- its planted image must NOT be refused citing it, and no run theorem
    the certificate cites (RUN_THM's, via gate_lean_build.PREMISES) may list it as a contract
    premise; the others are enforced as before. `mut`: FT_PREM_MUT; `retire_mut`: FT_RETIRE_MUT;
    `cite` (thm, premise): plant a retired premise in a run theorem's contracts (must-fire).
    -> (ok, message, table rows, {case: (as expected, reason)})."""
    import gen_branch_budget as GB
    import gate_lean_build as LB
    import proof_constants as PC
    k = PC.load()
    saved = (BB.SLOT, BB.FT_PREM_MUT, BB.FT_RETIRE_MUT)
    table, bad, planted = [], [], {}
    try:
        BB.SLOT, BB.FT_PREM_MUT, BB.FT_RETIRE_MUT = None, mut, retire_mut
        need = [c for c in ("hnpf", "hsrn", "hsurv")
                if c not in BB.FT_PREM_RETIRED or BB.FT_RETIRE_MUT]
        for name, img in GB.corpus():
            r = BB.image_budget(img)
            rows = r.get("ft_premises")
            cert = r["B"] is not None
            if rows is None:
                lanes = sorted(I.lane_programs(img))
                rows = BB.ft_premise_rows(BB._graphs(img, lanes, {}, LC.premises(k), I), I, k)
            for row in rows:
                table.append(dict(row, image=name, certified=cert))
                if cert and any(row[c] is False for c in need):
                    bad.append("%s lane %d w%d" % (name, row["lane"], row["arm"]))
        for case in ("hnpf", "hsrn", "hsurv"):
            r = BB.image_budget(_ft_prem_image(I, case))
            refused = r["B"] is None and ("contract premise %s" % case) in (r["reason"] or "")
            planted[case] = (refused == (case in need), r["reason"])
        # a retired premise cited by no run theorem behind READY_RULES
        cited = []
        for rid, rt in sorted(BB.RUN_THM.items()):
            if rt.get("run_status") != "proved":
                continue
            thm = rt["run_thm"]
            keys = set(LB.PREMISES.get(thm, {}).get("contract", {}))
            if cite and cite[0] == thm:
                keys.add(cite[1])
            cited += ["%s (%s) cites %s" % (thm, rid, p)
                      for p in sorted(keys & set(BB.FT_PREM_RETIRED))]
    finally:
        BB.SLOT, BB.FT_PREM_MUT, BB.FT_RETIRE_MUT = saved
    if not table:
        return False, "no FT arming in the corpus: the check is vacuous", table, planted
    miss = [c for c, (ok, _r) in planted.items() if not ok]
    if bad or miss or cited:
        return False, ("certified armings failing a premise %s; planted images not as expected "
                       "%s; retired premises cited %s" % (bad[:3], miss, cited[:3])), table, planted
    return True, ("%d FT armings: every certified one passes %s; planted images refused (%s), "
                  "retired (%s) not refused and cited by no run theorem"
                  % (len(table), " / ".join(need), ", ".join(c for c in sorted(planted) if c in need),
                     ", ".join(sorted(BB.FT_PREM_RETIRED)))), table, planted


def check_ft_edge_order(BB, LC, I, startup_mut=False):
    """check 25 (Wilson 11-24): no FT arming in a lane's primed prefix has its edge word counted
    ready. -> (ok, message). `startup_mut` (must-fire M_LC_FT_STARTUP_READY): the start-up order
    not told apart (branch_budget.FT_STARTUP_MUT)."""
    import gen_branch_budget as GB
    import proof_constants as PC
    k = PC.load()
    depth = k["slot_depth"]
    saved = (BB.SLOT, BB.FT_STARTUP_MUT)
    rows, bad = [], []
    try:
        BB.SLOT, BB.FT_STARTUP_MUT = 2, startup_mut
        for name, img in GB.corpus():
            lanes = sorted(I.lane_programs(img))
            graphs = BB._graphs(img, lanes, {}, LC.premises(k), I)
            fi = BB.ft_edge_inputs(img)
            for l in lanes:
                g = graphs[l][0]
                for a, v in sorted(fi.get(l, {}).items()):
                    off = a - min(g)
                    rows.append((name, l, a, off, v["edge_ready"]))
                    if v["edge_ready"] and off < depth:
                        bad.append("%s lane %d w%d (offset %d < %d)" % (name, l, a, off, depth))
    finally:
        BB.SLOT, BB.FT_STARTUP_MUT = saved
    if not rows:
        return False, "no FT arming in the corpus: the check is vacuous"
    if bad:
        return False, ("edge word counted ready for an ARM captured at start-up (the timeout "
                       "word primed first): %s" % "; ".join(bad[:3]))
    nr = sum(1 for r in rows if r[4])
    ns = sum(1 for r in rows if r[3] < depth)
    return True, ("%d FT armings at slot 2: %d with the edge word ready, all beyond the primed "
                  "prefix (offset >= %d); %d at start-up, not ready (ft_edge_startup owed, "
                  "refetch charged)" % (len(rows), nr, depth, ns))


def check_tmo_reset(BB, LC, I, chain_mut=False):
    """check 24 (ArmW, 11-23): the lag a FALLTHROUGH timeout carries is reset before the next
    timeout can add to it. From each timed FALLTHROUGH ARM's PC+1, every path to its next ARM ends
    at a no-timeout ARM (edge only: the rebase resets the lag), a timed plain ARM (its timeout
    halts), or a timed FALLTHROUGH ARM reached with gap surplus sum(gap - (Rr + 3)) >= K + 1
    (K = the lane's max Rr + 1). `chain_mut` (must-fire M_LC_TMO_CHAIN): every no-timeout ARM
    read as a timed FALLTHROUGH ARM."""
    import gen_branch_budget as GB
    import proof_constants as PC
    orig = LC.certificate
    per = {}

    def spy(g, preds, gaps, k, B, tail, *a, **kw):
        r = orig(g, preds, gaps, k, B, tail, *a, **kw)
        if r is not None:
            per[min(g)] = (g, gaps, r[2])
        return r

    def timed_ft(x):
        if chain_mut and x["op"] == I.OP_ARM and x["delay"] == 0:
            return True
        return PC.arm_is_ft(x, I) and x["delay"] != 0

    saved = BB.SLOT
    rows, n = [], {"timed_ft": 0, "edge_reset": 0, "halts": 0, "surplus": 0, "loop": 0}
    LC.certificate = spy
    try:
        for slot in (None, 2):
            BB.SLOT = slot
            for name, img in GB.corpus():
                per.clear()
                if BB._image_budget(img, scheme="window")["B"] is None:
                    continue
                for base, (g, gaps, Rr) in sorted(per.items()):
                    K = max(Rr.values()) + 1
                    for a in sorted(g):
                        if not timed_ft(g[a][0]):
                            continue
                        n["timed_ft"] += 1
                        stack = [(a + 1, 0, frozenset())]
                        while stack:
                            w, sur, seen = stack.pop()
                            if w not in g:
                                continue
                            xw, succ = g[w]
                            if xw["op"] == I.OP_ARM:
                                if timed_ft(xw):
                                    if sur >= K + 1:
                                        n["surplus"] += 1
                                    else:
                                        rows.append("%s (slot %s) lane %d: timeout of w%d reaches "
                                                    "timed FALLTHROUGH ARM w%d, surplus %d < K + 1 = %d"
                                                    % (name, slot, base, a, w, sur, K + 1))
                                elif xw["delay"] == 0:
                                    n["edge_reset"] += 1
                                else:
                                    n["halts"] += 1
                                continue
                            if w in seen:
                                n["loop"] += 1
                                continue
                            s2 = sur + sum(gp - (Rr[w] + 3) for gp in gaps[w])
                            for s_ in succ:
                                stack.append((s_, s2, seen | {w}))
    finally:
        LC.certificate = orig
        BB.SLOT = saved
    if n["timed_ft"] == 0:
        return False, "no timed FALLTHROUGH ARM in the window-certified images: the check is vacuous"
    if rows:
        return False, "%d timeout path(s) chain without reset: %s" % (len(rows), "; ".join(rows[:3]))
    return True, ("%d timed FALLTHROUGH ARM(s): every timeout path reset -- %d at a no-timeout "
                  "ARM's edge, %d at a halting ARM, %d by gap surplus, %d loops with no ARM"
                  % (n["timed_ft"], n["edge_reset"], n["halts"], n["surplus"], n["loop"]))


#: ⛔ OWED, NOT AN EXEMPTION (check 22e, rtl_contracts.COMPOSITION edf_hfree): EDF writebacks
#: short of gap >= Rr + 2 and not covered by the grid route (check 22g), (image, lane base word,
#: word). Exact both ways. Empty since 11-23: uart_tx_busy lane 0 moved to GRID_ROUTE.
#: Nate 12-20: owed for now, window route holds on every word; revisit. (uart_tx_real lane 4,
#: the UART-rx: its two ARM-successor words, EDF gap 20 short of Rr + 2.)
#: 12-24 (Nate, option 2): both entries REMOVED -- uart_tx_real_image.hex is uncertified under the
#: slot charge (lane 1: no lateness certificate at B = 20, slot charge 16; K6SlotCount bound with
#: Phi), so check 22e no longer evaluates its words. The debt is not paid; the image's claim is
#: withdrawn. Re-add both if the image is re-certified.
EDF_HFREE_OWED = set()

#: the grid route (check 22g, MixedClose.wb_close_mixed): image -> the lane y0 bounded by the
#: window argument with hM from the other lanes' release grid
GRID_ROUTE = {"uart_tx_busy_image.hex": 0}
#: check 13r (12-27): the grid route on K6 (K6Grid.closeA_joint_rel_grid) -- image -> y0. The old
#: engine's GRID_ROUTE above stays check 22g's; pair_busy lane 0, which the old engine took by
#: RespEdfLe (gap >= Rr + 2), is on the grid here too (R0 14 against its gap 40)
GRID_ROUTE_K6 = {"uart_tx_busy_image.hex": 0, "pair_busy.hex": 0}


def _pack_max(K, jobs, r):
    """PackBound evaluated exactly: the most placements at cycles of [r, r + K), 3 apart, each a
    distinct job (lo, hi) with lo <= t <= hi (search)"""
    from functools import lru_cache
    jobs = [j for j in jobs if j[1] >= r and j[0] < r + K]

    @lru_cache(maxsize=None)
    def best(t, used):
        if t >= r + K:
            return 0
        b = best(t + 1, used)
        for i, (lo, hi) in enumerate(jobs):
            if not (used >> i) & 1 and lo <= t <= hi:
                b = max(b, 1 + best(t + 3, used | (1 << i)))
        return b
    return best(r, 0)


def check_grid_route(BB, LC, I, jitter_mut=False):
    """check 22g: MixedClose.wb_close_mixed's premises for each GRID_ROUTE lane, from the image and
    the EDF certificate. -> (ok, message, {(image, y0 base word)} covered). `jitter_mut` (must-fire
    M_LC_GRID_JITTER): the window count with independent jitter (no grid)."""
    import math
    import gen_branch_budget as GB
    orig = LC.certificate
    per = {}

    def spy(g, preds, gaps, k, B, tail, *a, **kw):
        r = orig(g, preds, gaps, k, B, tail, *a, **kw)
        if r is not None:
            per[min(g)] = (g, gaps, r[0], r[2])
        return r
    saved = BB.SLOT
    rows, covered, notes, nrun = [], set(), [], 0
    LC.certificate = spy
    try:
        for slot in (None, 2):
            BB.SLOT = slot
            for name, img in GB.corpus():
                if name not in GRID_ROUTE:
                    continue
                per.clear()
                if BB._image_budget(img, scheme="edf")["B"] is None:
                    rows.append("%s (slot %s): not EDF-certified" % (name, slot))
                    continue
                nrun += 1
                lanes = sorted(I.lane_programs(img))
                y0 = GRID_ROUTE[name]
                bw = {l: I.read_header(img, l)["base_word"] for l in lanes}
                if any(bw[l] not in per for l in lanes):
                    rows.append("%s (slot %s): a lane without a certificate" % (name, slot))
                    continue
                g0g, g0gaps, lat0, rr0 = per[bw[y0]]
                if max(lat0.values()) != 0:
                    rows.append("%s (slot %s): y0 lateness %d != 0" % (name, slot, max(lat0.values())))
                    continue
                if any(LC.PC.arm_is_ft(x, I) for x, _s in g0g.values()) or any(
                        x["op"] == I.OP_ARM for l in lanes for x, _s in per[bw[l]][0].values()):
                    rows.append("%s (slot %s): an ARM (S and the grid need none)" % (name, slot))
                    continue
                grid = {}
                for z in lanes:
                    if z == y0:
                        continue
                    g, gaps, _lat, rr = per[bw[z]]
                    prices = [LC._price(x, I) for x, _s in g.values()]
                    if min(prices) <= 0:
                        rows.append("%s (slot %s) lane %d: a zero price" % (name, slot, z))
                        break
                    pd = 0
                    for pr in prices:
                        pd = math.gcd(pd, pr)
                    grid[z] = (pd, max(rr.values()), g, gaps)
                else:
                    H = 1
                    for pd, _q, _g, _gp in grid.values():
                        H = H * pd // math.gcd(H, pd)
                    K = 3
                    for _ in range(50):
                        if jitter_mut:
                            M = sum(BB._decisions(g, gp, K, q) or 99 for _pd, q, g, gp in grid.values())
                        else:
                            M = 0
                            for r in range(H):
                                jobs = [(pd * k, pd * k + q) for pd, q, _g, _gp in grid.values()
                                        for k in range((r - q) // pd - 1, (r + K) // pd + 2)]
                                M = max(M, _pack_max(K, jobs, r))
                        Kn = 3 * M + 0 + 3
                        if Kn == K:
                            break
                        K = Kn
                    else:
                        rows.append("%s (slot %s): K does not settle" % (name, slot))
                        continue
                    R0 = K - 1
                    short = [(w, gp) for w, (x, _s) in g0g.items() if x["op"] != I.OP_ARM
                             for gp in g0gaps[w] if gp < R0 + 3]
                    if short:
                        rows.append("%s (slot %s) lane %d: R0 %d (M %d, K %d), gap %d < R0 + 3"
                                    % (name, slot, y0, R0, M, K, min(gp for _w, gp in short)))
                        continue
                    covered.add((name, bw[y0]))
                    notes.append("%s (slot %s) lane %d: M %d, K %d, R0 %d <= min gap %d - 3"
                                 % (name, slot, y0, M, K, R0,
                                    min(gp for w, (x, _s) in g0g.items() for gp in g0gaps[w])))
    finally:
        LC.certificate = orig
        BB.SLOT = saved
    if nrun == 0:
        return False, "no GRID_ROUTE image run: the check is vacuous", covered
    if rows:
        return False, "; ".join(rows[:3]), covered
    return True, "; ".join(notes), covered


#: check 13r (12-27), K6Grid.closeA_joint_rel_grid's grid scope: the words the other lanes may
#: carry -- the RTL moves their timestamps only at the writeback add (pe_engine.v ts_n: no ARM edge,
#: no window verdict, no re-anchor, no WAIT cap), so they stay on their grid (grid_runK)
GRID_OTHER_OPS = ("OP_LEVEL", "OP_REARM")


def _grid_k6(LC, BB, I, y0, lanes, graphs, rmax, jitter=False):
    """K6Grid's grid route for lane y0 of an EDF image, from the certificate's own numbers: ->
    (K0, M0, {lane: period}) or the reason it does not apply. grid_scope (hnoarm, hreb0): no ARM
    word on any lane; the other lanes carry only GRID_OTHER_OPS. grid_route: each other lane's
    period Pd the gcd of its prices, every price a positive multiple (hprice); g0 = 0, every
    timestamp 0 at reset (hg0, pe_engine.v l.220); Q its largest Rr (hQ); PackBound evaluated
    exactly (_pack_max, every window offset over the hyperperiod) and K0 iterated to
    3 M0 + S + 3 (hK0, hpack0). `jitter` (must-fire M_LC_CLOSE_GRID_JITTER): the count with
    independent jitter (branch_budget._decisions, no grid)."""
    import math
    other = {getattr(I, o) for o in GRID_OTHER_OPS}
    for l in lanes:
        for x, _s in graphs[l][0].values():
            if x["op"] == I.OP_ARM:
                return "lane %d carries an ARM (grid_scope)" % l
            if l != y0 and x["op"] not in other:
                return "lane %d carries a word outside %s (grid_scope)" % (l, "/".join(GRID_OTHER_OPS))
    grid = {}
    for z in lanes:
        if z == y0:
            continue
        g, _p, gaps = graphs[z]
        prices = [LC._price(x, I) for x, _s in g.values()]
        if min(prices) <= 0:
            return "lane %d: a zero price (hprice)" % z
        pd = 0
        for pr in prices:
            pd = math.gcd(pd, pr)
        grid[z] = (pd, rmax[z], g, gaps)
    H = 1
    for pd, _q, _g, _gp in grid.values():
        H = H * pd // math.gcd(H, pd)
    K = 3
    for _ in range(50):
        if jitter:
            M = sum(BB._decisions(g, gp, K, q) or 99 for _pd, q, g, gp in grid.values())
        else:
            M = 0
            for r in range(H):
                jobs = [(pd * kk, pd * kk + q) for pd, q, _g, _gp in grid.values()
                        for kk in range((r - q) // pd - 1, (r + K) // pd + 2)]
                M = max(M, _pack_max(K, jobs, r))
        Kn = 3 * M + BB._disarm_S(y0, lanes, graphs, rmax, K) + 3
        if Kn == K:
            return K, M, {z: v[0] for z, v in sorted(grid.items())}
        K = Kn
    return "K0 does not settle"


#: ⛔ TRACKED DEBT, NOT AN EXEMPTION (check 23): pricing disagreements known and owed, each
#: (path, image, lane, opcode name) -> who owes it. Exact both ways: an unlisted disagreement is
#: red, and an entry whose disagreement is gone is red (remove it in the commit that fixes it).
PRICE_DEBT = {
    # program_a2.lanes_of reads SHIFTI's whole field (296 / 552 / 808: the immediate's bits + 40);
    # the RTL's a_dly is the low 8 bits (40). Agent 1 routes lanes_of through dispatch_delay
    # after the a2/q16a merge (11-22), with every consumer's before / after figures.
    **{("program_a2", n, 0, "OP_SHIFTI"): "agent 1: route lanes_of (11-22)"
       for n in ("pair_busy.hex", "pair_tx.hex", "usbbuf_usb.hex", "usbdev_dev.hex",
                 "usbdev_fpga.hex")},
}


def check_pricing(LC, I):
    """check 23 (Wilson 11-22): every pricing path equals pe_isa.dispatch_delay on every word of
    every image (the record's corpus). -> (ok, message)."""
    import gen_branch_budget as GB
    import proof_constants as PC
    import cert_stamp as CS
    import gate_degenerate_fields as dgf
    a2dir = os.path.join(HERE, "a2")
    if a2dir not in sys.path:
        sys.path.append(a2dir)
    import program_a2 as A2
    name = {v: k for k, v in vars(I).items() if k.startswith("OP_") and isinstance(v, int)}
    seen, nwords, nimg = {}, 0, 0
    for img_name, img in GB.corpus():
        nimg += 1
        hdrs = {ln: I.read_header(img, ln) for ln in range(I.N_LANES)}
        for ln in range(I.N_LANES):
            ws = list(PC.lane_words(img, ln, I))
            if not ws:
                continue
            g = LC.lane_graph(img, ln, I)
            for w, x in ws:
                nwords += 1
                want = I.dispatch_delay(x, hdrs[ln])
                got = {"cert_stamp": CS._tuple(x, hdrs[ln]["t"])[3],
                       "spacing_of": PC.spacing_of(x, I, hdrs[ln]),
                       "lane_cert": LC._price(g[w][0], I) if w in g else want}
                for path, v in got.items():
                    if v != want:
                        seen.setdefault((path, img_name, ln, name.get(x["op"], x["op"])), (w, v, want))
        # A2 prices the walk's actions, in the walk's order (dgf.walk), each lane's header in hand
        raw = {}
        for ln, h, a in dgf.walk(img):
            raw.setdefault(ln, []).append((h, a))
        # no handler (ruling E): lanes_of raises nothing of its own -- it is dgf.walk, run
        # unguarded just above on the same image, plus BRANCH_OPS' branch_wait; measured 11-23,
        # nothing raised on any of the 89 corpus images. A raise here fails the gate loudly.
        for ln, _h, acts in A2.lanes_of(img):
            for (h, a), b in zip(raw.get(ln, []), acts):
                want = I.dispatch_delay(a, h)
                if b["delay"] != want:
                    seen.setdefault(("program_a2", img_name, ln, name.get(a["op"], a["op"])),
                                    (None, b["delay"], want))
    new = sorted(k for k in seen if k not in PRICE_DEBT)
    gone = sorted(k for k in PRICE_DEBT if k not in seen)
    if new or gone:
        return False, ("%s%s" % ("; ".join("%s prices %s lane %d %s at %s, dispatch_delay %s"
                                            % (k[0], k[1], k[2], k[3], seen[k][1], seen[k][2])
                                            for k in new[:3]),
                                 ("; PRICE_DEBT entry no longer seen (remove it): %s" % gone)
                                 if gone else ""))
    return True, ("4 pricing paths equal dispatch_delay on all %d words of %d images; tracked "
                  "debt %d: %s" % (nwords, nimg, len(PRICE_DEBT),
                                   "; ".join("%s %s lane %d %s (%s)" % (k + (v,))
                                             for k, v in sorted(PRICE_DEBT.items()))))


#: ⛔ DECLARED EXEMPTION, SCOPED TIGHT (check 20; Wilson 12-01, option 1 -- option 2 rejected):
#: the FALLTHROUGH ARMs lifted under POS-4 route (b) on the USB lane, each named (image, word) ->
#: (owner, ruling, clears by). Such an ARM's edge word is fetched FIRST at its capture and kept
#: at the flush, so the restart theorem's refill-after-flush start conditions (hZS0 / hHS0) do not
#: describe it; its argument is instead route (b)'s ready-by-edge bound (lane_cert.route_b_margin,
#: recomputed every run, margin >= 0 required -- a lifted word whose bound fails stays RED, the
#: exemption cannot excuse it; must-fire M_LC_RB_BOUND_FAIL) with the measured minimum
#: (lane_cert.ROUTE_B_MEASURED_MIN) beside it. Every other FALLTHROUGH ARM stays under check 20,
#: fail-closed. Exact both ways: an exempted row not listed here is red, and an entry no row used
#: is red (remove it with the exemption).
RESTART_EXEMPT = {
    (n, 90): ("agent 1", "Wilson 12-01 (check 20 option 1; POS-4 route (b), 0d2e886)",
              "after lock: Lean restart theorem extended to lifted words (option 3), then the "
              "exemption removed (docs/V2_PLAN.md LATER-25)")
    for n in ("usbdev_dev.hex", "usbdev_fpga.hex")
}


def check_restart(BB, LC, I, late_edge=0, rb_mut=False):
    """check 20 (step 3d, 11-18): the restart's start conditions hold at every FALLTHROUGH ARM of
    every certified image (lane_cert.restart_margins: hZS0, hHS0 >= 0) -- the record's image
    universe with the slot off and at slot 2, and check 10's generic-lane image at slot 2 (its
    edge word ready). Non-vacuous: at least one USB-lane row (rbase 2) and one generic-lane row
    with the edge word ready, both MEETING the conditions -- an exempt row does not count (it
    shows the route (b) bound, not that the restart conditions were checked and hold). `late_edge`
    (the must-fire): every FALLTHROUGH ARM's edge that many cycles after its release.
    ⛔ THE ROUTE (b) EXEMPTION (Wilson 12-01, RESTART_EXEMPT): a short row is exempt only when its
    ARM is in pe_isa.pos4_lifted(image), on the USB lane's certificate (rbase 2), named in
    RESTART_EXEMPT, its route (b) bound (lane_cert.route_b_margin) has margin >= 0, and that
    bound equals usbdev.hs_edge_bound's at the default constants (one bound, two encodings).
    `rb_mut` (must-fire M_LC_RB_BOUND_FAIL): the bound's D* term raised by its margin + 1."""
    import gen_branch_budget as GB
    orig = LC.certificate
    rows = []

    def spy(g, preds, gaps, k, B, tail, iters=200, floor=None, xr=None, rbase=2, ready=None,
            ready_entry=None):
        if late_edge:
            fts = LC.ft_paths(g, I)
            gaps = {w: (v[:-1] + [v[-1] + late_edge] if w in fts else v) for w, v in gaps.items()}
        r = orig(g, preds, gaps, k, B, tail, iters=iters, floor=floor, xr=xr, rbase=rbase,
                 ready=ready, ready_entry=ready_entry)
        if r is not None:
            for a, c2, mz, mh in LC.restart_margins(g, preds, gaps, k, B, r):
                rows.append({"ctx": CTX[0], "image": CTX[1], "img": CTX[2], "rbase": rbase,
                             "a": a, "ready": bool(ready and c2 in ready), "mz": mz, "mh": mh})
        return r
    CTX = [None, None, None]
    saved = BB.SLOT
    keep = []
    LC.certificate = spy
    try:
        T, d1 = TIMEOUT_E2E
        cases = [("%s (slot %s)" % (n, s), s, img, n) for s in (None, 2)
                 for n, img in GB.corpus()]
        # the ARM beyond the primed prefix (Wilson 11-24): at word 0 it is captured at start-up
        # and its edge word is not ready (ft_edge_startup), so no generic row would exist
        cases.append(("check 10's image, edge-first (slot 2)", 2, _ft_slot_image(I, T, d1=d1,
                                                                                 lead=3), None))
        for name, slot, img, iname in cases:
            BB.SLOT = slot
            CTX[:] = [name, iname, img]
            n0 = len(rows)
            if BB._image_budget(img)["B"] is not None:
                keep.extend(rows[n0:])
    finally:
        LC.certificate = orig
        BB.SLOT = saved
    # the last fixpoint per (image, lane, ARM) is the certified one
    last = {}
    for r in keep:
        last[(r["ctx"], r["rbase"], r["a"])] = r
    rs = list(last.values())
    import proof_constants as PCm
    import usbdev as V
    k0 = PCm.load()
    hs = V.hs_edge_bound()
    lifted, rb = {}, {}
    bad, exempt, used = [], [], set()
    for r in rs:
        if not (r["mz"] < 0 or (r["mh"] is not None and r["mh"] < 0)):
            continue
        short = "%s a %d: hZS0 %+d hHS0 %s" % (r["ctx"], r["a"], r["mz"], r["mh"])
        if r["image"] not in lifted:
            lifted[r["image"]] = I.pos4_lifted(r["img"]) if r["image"] else set()
        if r["rbase"] != 2 or r["a"] not in lifted[r["image"]]:
            bad.append(short)                     # not a route (b) word: fail-closed as before
            continue
        key = (r["image"], r["a"])
        if key not in rb:
            b0 = LC.route_b_margin(r["img"], r["a"])
            k = k0
            if rb_mut and b0 is not None:     # M_LC_RB_BOUND_FAIL: D* raised by margin + 1
                k = dict(k0, dstar=k0["dstar"] + max(b0[2], 0) + 1)
            rb[key] = (b0, LC.route_b_margin(r["img"], r["a"], k=k))
        b0, b = rb[key]
        if b is None:
            bad.append(short + " (lifted; route (b) bound not computable)")
        elif b[2] < 0:
            bad.append(short + " (lifted; route (b) bound fails: %d vs TIPD %d, margin %+d)" % b)
        elif b0 is None or (b0[0], b0[1]) != (hs["edge_word"], hs["tipd"]):
            bad.append(short + " (lifted; route (b) bound %s disagrees with usbdev.hs_edge_bound "
                       "%d vs TIPD %d)" % (b0, hs["edge_word"], hs["tipd"]))
        elif key not in RESTART_EXEMPT:
            bad.append(short + " (lifted, bound holds, but not declared in RESTART_EXEMPT)")
        else:
            used.add(key)
            exempt.append("%s a %d: EXEMPT route (b) bound %d vs TIPD %d, margin %+d; measured "
                          "min %d (run_usbaddr / run_usbrst, 0d2e886)"
                          % ((r["ctx"], r["a"]) + b + (LC.ROUTE_B_MEASURED_MIN,)))
    stale = sorted(k for k in RESTART_EXEMPT if k not in used)
    bad += ["RESTART_EXEMPT entry %s a %d exempts no row (remove it)" % k for k in stale]
    ex_ids = {(r["ctx"], r["rbase"], r["a"]) for r in rs
              if (r["image"], r["a"]) in used and r["rbase"] == 2}
    met = [r for r in rs if (r["ctx"], r["rbase"], r["a"]) not in ex_ids]
    usb = [r for r in met if r["rbase"] == 2]
    gen = [r for r in met if r["rbase"] != 2 and r["ready"]]
    mz = min([r["mz"] for r in met] or [None])
    mh = min([r["mh"] for r in met if r["mh"] is not None] or [None])
    ok = bool(usb) and bool(gen) and not bad
    check_restart.exempt = exempt
    return ok, ("%d FALLTHROUGH ARM(s) on certified images, %d exempt under route (b) (Wilson "
                "12-01, RESTART_EXEMPT); of the rest %d USB lane, %d generic with the edge word "
                "ready: least margin hZS0 %s, hHS0 %s%s"
                % (len(rs), len(rs) - len(met), len(usb), len(gen), mz, mh,
                   "" if not bad else "; SHORT: " + "; ".join(bad[:3])))


def check_slot_branch(BB, PC, I):
    """check 11: a branch at a plain ARM's PC+1 -- neither its fall-through PC+2 (ARM + 2, even at
    d >= p1b2_plain_min_d: the requester never fetches behind a held no-prefetch word,
    BufEng.SReqB, Wilson 11-19) nor its taken target (word 4; Wilson 11-17, rule (1) removed) is
    ready; PC+1 itself is (pc1_plain)"""
    k = PC.load()
    dmin = k["p1b2_plain_min_d"]
    arm = {"op": I.OP_ARM, "mod": 0, "delay": 0}
    br = {"op": min(I.BRANCH_OPS), "mod": 0, "delay": 0}
    plain = {"op": I.OP_LEVEL, "mod": 0, "delay": 0}
    loop = {"op": I.OP_LOOP, "mod": 0, "delay": 0}
    # w3 / w4 loop back (no-prefetch): ARM w0 is captured into an empty head
    g = {0: (arm, [1]), 1: (br, [2, 4]), 2: (plain, [3]), 3: (loop, [0]), 4: (loop, [0])}
    gaps = {0: [1], 1: [dmin], 2: [5], 3: [5], 4: [5]}
    r = BB.slot_ready(g, I, 2, gaps, k)
    ok = 1 in r and 2 not in r and 4 not in r
    return ok, ("branch at PC+1 (d = %d): PC+1 %s, fall-through PC+2 %s, taken target %s"
                % (dmin, "ready" if 1 in r else "NOT READY",
                   "not ready" if 2 not in r else "READY",
                   "not ready" if 4 not in r else "READY"))


def check_slot_pc3(BB, PC, I):
    """check 12: a FALLTHROUGH ARM B at plain ARM A's PC+1 -- A's slot makes PC+1 and PC+2 ready,
    never PC+3 (A fetches two words; Wilson 11-17, rule (2) removed); B's own FALLTHROUGH rule
    keeps its PC+1 / PC+2 (A's PC+2 / PC+3)"""
    k = PC.load()
    dmin = k["p1b2_plain_min_d"]
    arm = {"op": I.OP_ARM, "mod": 0, "delay": 0}
    ft = {"op": I.OP_ARM, "mod": I.ARM_MOD_FT, "delay": 40}
    plain = {"op": I.OP_LEVEL, "mod": 0, "delay": 0}
    g = {0: (arm, [1]), 1: (ft, [2, 3]), 2: (plain, [4]), 3: (plain, [4]), 4: (plain, [0])}
    gaps = {0: [1], 1: [dmin], 2: [5], 3: [5], 4: [5]}
    by = BB.slot_ready_by_arm(g, I, 2, gaps, k)
    a, b = by.get(0, set()), by.get(1, set())
    ok = 1 in a and 2 in a and 3 not in a and b == {2, 3}
    return ok, ("FALLTHROUGH ARM at PC+1: ARM A's slot PC+1 %s, PC+2 %s, PC+3 %s; ARM B's own %s"
                % ("ready" if 1 in a else "NOT READY", "ready" if 2 in a else "NOT READY",
                   "not ready" if 3 not in a else "READY", sorted(b)))


def check_registry(BB, PC, I, rules=None, run=None):
    """check 13: the readiness registry (Wilson 11-17). Every rule in branch_budget.READY_RULES
    names its theorem(s) (none only when counterfactual); a proved rule's theorems are all at the
    Lean gate (gate_lean_build.KEY); every rule slot_ready_tagged emits on graphs exercising each
    rule is registered, and each registered rule is exercised; no owed / counterfactual word
    reaches slot_ready (the certificate's ready set)."""
    import gate_lean_build as LB
    rules = BB.READY_RULES if rules is None else rules
    k = PC.load()
    dmin = k["p1b2_plain_min_d"]
    probs = []
    for rid, r in sorted(rules.items()):
        st, th = r.get("status"), tuple(r.get("theorems") or ())
        if st not in ("proved", "owed", "counterfactual"):
            probs.append("%s: status %r" % (rid, st))
        if st != "counterfactual" and not th:
            probs.append("%s: no theorem" % rid)
        if st == "proved":
            probs += ["%s: %s not at the Lean gate" % (rid, t) for t in th
                      if t.split(".")[-1] not in LB.KEY]
    arm = {"op": I.OP_ARM, "mod": 0, "delay": 0}
    ft = {"op": I.OP_ARM, "mod": I.ARM_MOD_FT, "delay": 40}
    plain = {"op": I.OP_LEVEL, "mod": 0, "delay": 0}
    cases = [(_slot_graph(I, dmin), 2), (_slot_graph(I, dmin, pc1_arm=True), 2),
             (_slot_graph(I, dmin), 3),
             (({0: (ft, [1, 2]), 1: (plain, [3]), 2: (plain, [3]), 3: (plain, [0])},
               {0: [1], 1: [5], 2: [5], 3: [5]}), 2),
             # the FT ARM beyond the primed prefix: ft_edge (the one above is ft_edge_startup)
             (_cond_case(BB, I, k, "ft_edge", None)[:2], 2),
             (({0: (arm, [1]), 1: (ft, [2, 3]), 2: (plain, [4]), 3: (plain, [4]),
                4: (plain, [0])}, {0: [1], 1: [dmin], 2: [5], 3: [5], 4: [5]}), 2),
             # a spare-possible ARM (w3 plain): its words go to the spare-capture rules (SpareB)
             (_cond_case(BB, I, k, "pc2_plain", "arm_capture_empty")[:2], 2),
             (_cond_case(BB, I, k, "pc2_arm", "arm_capture_empty")[:2], 2)]
    seen = set()
    for (g, gaps), depth in cases:
        tagged = BB.slot_ready_tagged(g, I, depth, gaps, k)
        ready = BB.slot_ready(g, I, depth, gaps, k)
        seen |= {r for _a, _w, r in tagged}
        unreg = {r for _a, _w, r in tagged if r not in rules}
        probs += ["rule %s emitted, not registered" % r for r in sorted(unreg)]
        good = {w for _a, w, r in tagged if rules.get(r, {}).get("status") == "proved"}
        leak = {w for _a, w, r in tagged if w in ready and w not in good}
        probs += ["word %d ready through an unproved rule" % w for w in sorted(leak)]
    probs += ["rule %s registered, never exercised" % r for r in sorted(set(rules) - seen)]
    rp, nconds = _run_thm_problems(BB, PC, I, rules, run if run is not None else BB.RUN_THM)
    probs += rp
    st = {}
    for r in rules.values():
        st[r.get("status")] = st.get(r.get("status"), 0) + 1
    return not probs, (("; ".join(probs[:3])) if probs else
                       "%d rules (%s), all exercised; unproved words kept out of ready; "
                       "run theorems: %d conditions each tested by its switch, matched both ways "
                       "to gate_lean_build.PREMISES; bridge %s"
                       % (len(rules), ", ".join("%d %s" % (n, s) for s, n in sorted(st.items())),
                          nconds, ", ".join("%s -> %s" % kv for kv in sorted(BB.BRIDGES.items()))))


#: check 13r (step 2c, 12-15): the closure's premise classes (gate_lean_build.PREMISES applies of
#: CLOSE_THMS) evaluated on lane_cert's own numbers. Each evaluated class names what it checks;
#: CLOSE_NOT_EVAL names where the others are checked, or why not -- together equal to the
#: theorems' applies, both ways
CLOSE_THMS = ("wb_closeA_D_rel", "head_rel_K6",
              # step 2e (12-15): the same closure with no K11 (K6Nk) -- the same classes
              "wb_closeA_D_rel_nk", "head_rel_K6_nk")
CLOSE_EVAL = {
    "rr_base": "hRr: K + lat <= Rr + 1 at every word (Rr = lat + R + xr, R = K - 1); hRrT: "
               "K + lat <= Rr at each FT ARM's PC+1 (the first writeback after a timeout)",
    "head_cert_rel": "CertCR with lane_cert's Rr / Z / lat on the release gaps: Rr <= Z, "
                     "Rr + D* + B <= Z at a branch, the Z chain, the head lateness HD / HN",
    "nonarm_gap": "hgap: release gap >= Rr + 3 on every writeback of a non-ARM word; an FT ARM's "
                  "timeout T (its delay, less the rebase after an ARM) >= Rr + 3 (a plain ARM's "
                  "arming meets the second disjunct: no timeout before its edge, as check 22)",
    "span_min": "hm1 / hspan: m(y, z) = branch_budget._decisions >= 1, G(y, z) its least span on "
                "z's release gaps (the release chain, K6Close.rel_chainA_ge)",
    "span_fixpoint": "hG: K y + Rr z <= G(y, z) for every word of z; hK: 3 M + S + 3 <= K y",
}
CLOSE_NOT_EVAL = {
    "disarm_s": "NOT evaluated for these theorems: branch_budget._disarm_S counts FALLTHROUGH "
                "disarms (0 for a lane with none) where hnD1 / hspanD count every end of z "
                "(nD >= 1), so literally S falls short; the _t closures (T_EVAL, untimed arms "
                "never picked) count timed ends only and are evaluated",
    "rr_room": "checked by check 13's ft_timeout_rr rule (branch_budget.RR_ROOM: T >= Rr + 26 + B)",
}
#: check 13r, the USB lane (step 2c task 2): K6Prio.wb_prio_K6 / head_prio_K6's applies classes,
#: on the USB lane of every window-certified image with a USB receive, the (b') certificate
#: (lane_cert.full_report, tail 2)
USB_THMS = ("wb_prio_K6", "head_prio_K6")
USB_EVAL = {
    "usb_rr_base": "hRr: lat + 2 <= Rr at every word (Rr = lat + 2 + tail + xr); hRrT: lat + 3 <= "
                   "Rr at each FT ARM's PC+1",
    "usb_gap": "hgap: release gap >= Rr + 3 on every writeback of a non-ARM word; an FT ARM's "
               "timeout T >= Rr + 3",
    "usb_cert_rel": "CertCR with lane_cert's USB Rr / Z / lat on the release gaps; its shortfall "
                    "must be exactly USB_CERT_REL_OPEN (empty)",
}
USB_NOT_EVAL = {
    "rr_room": "checked by check 13's ft_timeout_rr rule (branch_budget.RR_ROOM)",
}
#: check 13r, the closure on a USB image (step 2d, 12-15): K6Usb.wb_closeA_D_usb / head_usb_K6's
#: applies classes are CLOSE's (asked of the lanes other than the USB lane), USB's (the USB lane)
#: and the USB lane's pick lag. Every class but usb_pick_lag is evaluated (or placed) above on
#: the same lanes: the generic lanes' classes on every lane but the USB one, its pairs with the
#: USB lane as a competitor included (rmax = usb_maxRr), the USB classes on the USB lane
USBJ_THMS = ("wb_closeA_D_usb", "head_usb_K6")
#: the Lean K u of the USB lane (hKu: 4 <= K u; K6Usb.prio_pickA: its pick within release + 2)
USB_PICK_LAG = 4
USBJ_EVAL = {
    "usb_pick_lag": "hKu: K u = 4 (prio_pickA: the USB lane's timeout pick within release + 2, "
                    "so now + 1 <= ts + 4); K u <= 1 + usb_maxRr, so branch_budget._disarm_S's "
                    "window for the USB lane (K y + 1 + rmax) covers the K y + K u - 1 that hGD "
                    "spaces its picks over",
}
#: CLOSED 12-15 (Nate's ruling): step 2c found lane_cert's (b') USB Z one short at usbdev_dev /
#: usbdev_fpga w29 / w38 / w41 (a BRANCH entered by a plain ARM's edge kept its full price in
#: word_gaps). word_gaps now takes the edge's rebase on every word type (lane_cert._edge_rebased);
#: those Z moved 9 -> 10, lat / Rr / B / the record did not. Kept, empty, both ways: any
#: shortfall turns check 13r red
USB_CERT_REL_OPEN = set()
#: check 13r, step 2e (12-15): the other K11-free counterparts at the Lean gate
#: (gate_lean_build.NK_OF: K6Nk's wb_closeA_D / head / late closures, CloseBKNk's bridged-run one).
#: Each asks exactly its original's classes -- placed where the original's are, outside this check
#: -- plus NK_NOT_EVAL's, both ways (the _rel pair is in CLOSE_THMS above, evaluated)
NK_NOT_EVAL = {
    "disarm_s": "NOT evaluated on the bridged run: CloseBKNk's hD, the masked picks of other armed "
                "lanes in a window where y waits, is branch_budget._disarm_S's FALLTHROUGH disarm "
                "charge on the superseded engine -- reported, not discharged literally",
}
#: check 13r, step 2f (12-15): the closures with untimed arms never picked (K6Timed; the RTL's
#: rel_q excludes l_armed & l_notmo, contract untimed_unreleased). The same classes as CLOSE_THMS
#: (resp. USBJ_THMS) with disarm_s moved from CLOSE_NOT_EVAL into T_EVAL, evaluated
T_THMS = ("wb_closeA_D_rel_t", "head_rel_K6_t")
USBJT_THMS = ("wb_closeA_D_usb_t", "head_usb_K6_t")
T_EVAL = {
    "disarm_s": "hspanD over timed arming ends: nD(y, z) = 1 + the most timed ARMs after a timed "
                "ARM on one path with release distance + ts opening < GD (0 for a lane with no "
                "timed ARM; timed = FALLTHROUGH, or a plain ARM with a delay, not windowed); hGD: "
                "K y + K z <= GD + 1 (GD = K y + K z - 1, K u = USB_PICK_LAG); hSD: the sum over "
                "z != y of nD(y, z) <= branch_budget's S y, with which hK holds",
}
#: check 13r (12-25): the closure on the RTL-faithful run (K6HaltHeadP.closeA_joint_rel_t_PSH, and
#: K6FlagProgP's FLAG_WAIT closure PSHFO). Its classes are the _t closures' (rr_room on hwinP, the
#: NoSwapWinP window, as on hwinA) plus PSH_EVAL's, evaluated by other checks of this gate, and,
#: per theorem, the PSH_NOT_EVAL classes named in PSH_THMS -- both ways
PSH_THMS = {"closeA_joint_rel_t_PSH": (), "closeA_joint_rel_t_PSHFO": ("flag_obligations",)}
PSH_EVAL = {
    "plain_restart_cert": "hCp / hCe: the stretch certificate from a plain edge (held: f + 1; "
                          "empty head: the refill's s) -- CertCR as head_cert_rel's, its start "
                          "terms K6PlainP.plain_start_terms / K6PlainEmptyP.plain_start_terms_at "
                          "(d = 23 + B) checked by check 20p (lane_cert floors them)",
    "empty_edge_floor": "hLe: lat >= 24 + B - rOff on the word after an empty-head plain edge "
                        "(check 13p; lane_cert.EMPTY_FLOOR)",
    "nopark_scope": "hpk: no lane ever parks -- PSH's scope; check 20p counts the certified "
                    "contexts with no park-capable lane (lane_cert.park_restart_margins: none)",
}
PSH_NOT_EVAL = {
    "flag_obligations": "hoblig (PSHFO, ObligAcks): each ack a POST already written back before "
                        "the WAIT's cycle, or a SET lane whose next writeback in the window is the "
                        "POST -- a program-order fact the compiler discharges (the compiler's side, "
                        "Nate 12-25; mixed acks 12-26); placed, not evaluated here",
}
#: must-fire switches for check 13r
CLOSE_MUT = None
#: check 13r (12-26): EVERY SHIPPED-CERTIFIED PROGRAM. The record's certificate is
#: branch_budget.image_budget's: slot off (BB.SLOT None, the record), the named SPI master
#: premises' gaps on a declared SPI-target lane (spi_premise.premise_gaps), the window scheme,
#: and where that finds no B the EDF scheme. Check 13r rebuilds each image's certificate that way
#: and evaluates the closure of ITS scheme: the window images CLOSE_THMS' / T_THMS' span rule
#: (hG / hK), the EDF images K6Edf's (EDFC_THMS: hGe / hK, span_edf). Every image the record
#: stamps certified must be evaluated with the record's B (coverage, both ways); the image
#: family a word comes from is "base" (window, no premise), "spi" (window, the master premises'
#: gaps) or "edf" (the EDF scheme) -- the family-scoped must-fires plant on one family only
_CLOSE_FAMILY = "base"
#: K6Edf's closures (a2/dstar): CLOSE_THMS' _t classes with span_fixpoint replaced by span_edf
EDFC_THMS = ("wb_closeA_D_rel_edf", "head_rel_K6_edf")
#: K6Grid's closures (12-27): the EDF closures with one lane y0 on the grid route (GRID_ROUTE_K6)
GRIDC_THMS = ("wb_closeA_D_rel_grid", "head_rel_K6_grid")
GRIDC_EVAL = {
    "grid_route": "hK0: 3 M0 + S + 3 <= K0, hpack0: PackBound -- the most other-lane decisions in "
                  "a K0-window, 3 cycles apart, one per (lane, release), each within [release, "
                  "release + Q z] -- evaluated exactly (_grid_k6); hprice: every price of another "
                  "lane a positive multiple of its period; hg0: every timestamp 0 at reset; hQ: Q z "
                  "its largest Rr. y0's own classes on its certificate at R0 = K0 - 1",
    "grid_scope": "hnoarm / hreb0: no ARM word on any lane (no lane armed, no rebase bit set); "
                  "the other lanes carry only GRID_OTHER_OPS",
}
#: K6GapL's closures (12-27): the _t closures with the gap up to the next job's lateness
GLC_THMS = ("wb_closeA_D_rel_gl", "head_rel_K6_gl")
GLC_EVAL = {
    "nonarm_gap_late": "hgap's middle case on a window image whose writebacks fall short of "
                       "Rr + 3: release gap + lat(next) >= Rr + 3 on every writeback of a non-ARM "
                       "word (gap_late_problems; next = the word itself before its last writeback, "
                       "each successor after it); an FT ARM's timeout T >= Rr + 3 as nonarm_gap",
}
#: span_edf's text for the closure evaluated on the EDF-certified images (EDF_EVAL's span_edf is
#: check 13e's report on the window images; the same Lean class, here gated)
EDFC_EVAL = {
    "span_edf": "hGe: ds y + Rr z + 2 <= ds z + G(y, z) for every writeback of z (Rr z its "
                "largest), m(y, z) >= 1 the least m whose span G on z's release gaps meets it; "
                "hK: 3 M + S + 3 <= K y (K y = R y + 1, S = branch_budget._disarm_S at K y)",
}


#: a2/dstar (12-24): the EDF / D* theorems' premise classes (gate_lean_build.EDF_OF, dstar_k6,
#: dstar20_k6, nocharge_plain, dstar_k6_b0). Their other classes are CLOSE's / T_EVAL's; these
#: three are new. None is the record's closure (the record runs K6Timed's span rule), so they are
#: EVALUATED and REPORTED (how many images / pairs meet them), not gated per image; the class
#: lists are gated both ways.
EDF_THMS = ("wb_closeA_D_rel_edf", "head_rel_K6_edf", "dstar_k6", "dstar20_k6",
            "nocharge_plain", "dstar_k6_b0")
EDF_EVAL = {
    "span_edf": "hGe: ds y + Rr z + 2 <= ds z + G(y, z) per pair (EDF span rule, K6Edf), with "
                "m = 1 and G = z's least release gap; hK: 3 M + S + 3 <= K",
    "dstar20_scope": "hdly: every delay >= 20; hnoend / hnotmo: no ARM word on any lane",
    "plain_scope": "no ARM and no branch word on any lane (hunA, hnoend, hreb0, hsq0, h0b1, hbr1 "
                   "follow on such an image; hbr1 is the RTL's pf_q rule)",
}


def check_edf_classes(BB, LC, PC, I):
    """check 13e (a2/dstar): the EDF / D* theorems' classes both ways, and the three new ones
    evaluated on every window-certified image (reported, not gated: not the record's closure)."""
    import gate_lean_build as LB
    import gen_branch_budget as GB
    probs = []
    known = (set(CLOSE_EVAL) | set(CLOSE_NOT_EVAL) | set(T_EVAL) | set(EDF_EVAL))
    for thm in EDF_THMS:
        if thm not in LB.KEY or thm not in LB.PREMISES:
            probs.append("%s not at the Lean gate" % thm)
            continue
        lean = set(LB.PREMISES[thm]["applies"])
        probs += ["%s: premise class %s neither evaluated nor placed" % (thm, c)
                  for c in sorted(lean - known)]
    asked = set()
    for thm in EDF_THMS:
        asked |= set(LB.PREMISES.get(thm, {}).get("applies", {}))
    probs += ["EDF_EVAL class %s is asked by no EDF theorem" % c for c in sorted(set(EDF_EVAL) - asked)]
    gref = {}
    orig_graphs = BB._graphs

    def gspy(*a, **kw):
        r = orig_graphs(*a, **kw)
        gref["g"] = r
        return r
    nimg = npair = nedf = nscope20 = nplain = nplain_j1 = 0
    BB._graphs = gspy
    try:
        for name, img in GB.corpus():
            gref.clear()
            with contextlib.redirect_stdout(io.StringIO()):
                r = BB._image_budget(img, scheme="window")
            if r["B"] is None or "g" not in gref:
                continue
            nimg += 1
            graphs = gref["g"]
            lanes = sorted(graphs)
            ds = {l: I.read_header(img, l)["dsched"] for l in lanes}
            ops = {l: {graphs[l][0][w][0]["op"] for w in graphs[l][0]} for l in lanes}
            arms = any(I.OP_ARM in ops[l] for l in lanes)
            brs = any(ops[l] & set(I.BRANCH_OPS) for l in lanes)
            gmin = {l: min((graphs[l][2][w][-1] for w in graphs[l][0]), default=0) for l in lanes}
            rr = {l: r["lanes"][l]["R"] + r["lanes"][l]["max_late"]
                  for l in lanes if l in r["lanes"]}
            for y in rr:
                for z in rr:
                    if z == y:
                        continue
                    npair += 1
                    if ds[y] + rr[z] + 2 <= ds[z] + gmin[z]:
                        nedf += 1
            if not arms and min(gmin.values() or [0]) >= 20:
                nscope20 += 1
            if not arms and not brs:
                nplain += 1
                if all(r["lanes"][l]["max_late"] == 0 for l in r["lanes"]):
                    nplain_j1 += 1
    finally:
        BB._graphs = orig_graphs
    if not nimg:
        probs.append("no window-certified image read (vacuous)")
    msg = ("EDF / D* classes both ways on %d theorems; on %d certified images: span_edf holds on "
           "%d of %d lane pairs (m = 1), dstar20_scope on %d images, plain_scope on %d (all lanes "
           "J = 1 on %d)" % (len(EDF_THMS), nimg, nedf, npair, nscope20, nplain, nplain_j1))
    return (not probs), ("; ".join(probs[:4]) if probs else msg)


def check_slot_charge(BB, LC, PC, I):
    """check 13s (a2/dstar, Nate's ruling (b)): hB evaluated with the new B. For every lane of
    every window-certified image, the budget its certificate ran at (branch_budget's B_lane) covers
    a RECOUNT of what K6SlotCharge.hB_of_counts charges in that lane's own window 23 + B: slot
    charge x (fetches per ARM x the other lanes' ARMs (arm_window_count) + Phi_z(start) <= 2 on
    each other lane with an ARM, K6SlotCount.slot_issues_le), plus L_REFILL x the other
    lanes' late words (br1_window_count) and the USB lane's refills. Non-vacuous: an image with a
    positive slot charge is seen. Must-fire M_LC_SLOT_CHARGE_OFF: CHARGE_SLOT = False."""
    import gen_branch_budget as GB
    k = PC.load()
    fpa = k["slot_fetches_per_arm"]
    probs = []
    gref = {}
    orig_graphs = BB._graphs

    def gspy(*a, **kw):
        r = orig_graphs(*a, **kw)
        gref["g"] = r
        return r
    nimg = nlane = nslot = 0
    BB._graphs = gspy
    try:
        for name, img in GB.corpus():
            gref.clear()
            with contextlib.redirect_stdout(io.StringIO()):
                r = BB._image_budget(img, scheme="window")
            if r["B"] is None or "g" not in gref:
                continue
            nimg += 1
            graphs = gref["g"]
            usb = I.USB_LANE if I.USB_LANE in graphs and graphs[I.USB_LANE][1] is None else None
            lat = {}
            for l in graphs:
                if l == usb:
                    lat[l] = LC.full_report.last["usb_graph"][2]
                elif l in r["lanes"]:
                    lat[l] = r["lanes"][l]["lat"]
            usb_n = LC.full_report.last.get("usb_refills", 0) if usb is not None else 0
            for y, ent in r["lanes"].items():
                By = ent.get("B_lane")
                if By is None:
                    probs.append("%s lane %s: no B_lane recorded" % (name, y))
                    continue
                nlane += 1
                W = 23 + By
                slot = sum(k["slot_charge"] * BB.slot_fetch_bound(fpa, 
                    graphs[z][0], graphs[z][2], lat[z], W, I, force_phi=True)
                    for z in graphs if z != y and z in lat)
                br1 = 0
                if y != usb:
                    br1 = k["l_refill"] * (sum(LC.br1_window_count(graphs[z][0], graphs[z][2],
                                                                   lat[z], W)
                                               for z in graphs if z != y and z != usb and z in lat)
                                           + usb_n)
                if slot:
                    nslot += 1
                if slot + br1 > By:
                    probs.append("%s lane %s: hB short -- slot %d + branch-1 %d > B %d"
                                 % (name, y, slot, br1, By))
    finally:
        BB._graphs = orig_graphs
    if not nslot:
        probs.append("no lane with a positive slot charge seen (vacuous)")
    msg = ("hB with the slot charged: %d lanes on %d certified images covered, %d with a positive "
           "slot charge" % (nlane, nimg, nslot))
    return (not probs), ("; ".join(probs[:4]) if probs else msg)


#: K6PlainEmptyP.closeA_joint_rel_t_PSE, premise hLe: `24 + Bc <= (P f).rOff y + lat y (f + 1)`
#: -- the gate's own copy of the 24 (and rOff >= 1, K6ArmP.one_le_rOff), not lane_cert's
HLE_EMPTY = 24

#: (12-26) THE RETIRING-HIGH PARK. The RTL parks on EVERY HIGH-phase dispatch of a self-clocked
#: action on an open-drain lane (pe_engine.v:5415: ck_act & ck_is_high & ck_park_en & ~l_mode, no
#: ~ck_retire term), and a SHIFT's LAST HIGH RETIRES (ck_retire = ck_shift & ck_is_high &
#: ck_bits_done, :2723): the PC advances, so that rise enters the SUCCESSOR c, not the parked word
#: (lane_cert.park_restart_margins prices w0 = w). Measured 12-26 on the corpus trace bench: 108 of
#: 975 I2C park rises were on a retiring HIGH, the head valid at every one (a planted head drop
#: made the counter fire on both kinds). Two row kinds, both gate-side (lane_cert untouched):
#:   park_ret   K6PlainP.plain_start_terms with w0 = c: off = min(hdly(w), hdly(c)) (ck_hdly reads
#:              the HEAD's delay at the rise, :1821 / :1835); rb = 1 iff off == 0;
#:              margin Z = off + rb + Z[c] + 2 - (DSTAR + B),
#:              margin L = min over successors c' of c of off + gp[c] + lat[c'] + 2 - (HEAD_SLACK + B)
#:   park_fill  the successor is loaded before the retiring HIGH: the SHIFT holds (count + 1) LOW
#:              phases of d and count HIGH phases of hdly before its last HIGH, and c's fetch lands
#:              within EMPTY_EDGE_LATE - 1 + B (= 23 + B) of w's first dispatch; margin =
#:              hold - (23 + B). >= 0 rules the empty-head rise out (its d-terms would be short by
#:              26 at off 0: measured 12-26).
#: must-fire switches: PARK_RET_OFF0_MUT (the successor entry's offset taken as 0 -> park_ret
#: short); PARK_FILL_MUT (the hold counted as one LOW phase -> park_fill short on the d = 20 words)
PARK_RET_OFF0_MUT = False
PARK_FILL_MUT = False


def park_retire_rows(img, g, gaps, k, B, cert, LC, I):
    """[(kind, w, c or None, off or hold, margin Z, margin L or None)] for the retiring-HIGH park
    on a park-capable lane (as lane_cert.park_restart_margins decides it): kind "park_ret" per
    successor c of each self-clocked SHIFT w, kind "park_fill" per w (margin Z = the fill margin)."""
    if not g:
        return []
    lane = next(iter(g.values()))[0].get("lane")
    h = I.read_header(img, lane)
    if h["mode"] != 0 or not h["clkpin"] < I.N_PINS:
        return []
    half = bool(h["flags"] & I.FLAG_HALF_HIGH)
    lat, Z, _Rr = cert
    D, HS = k["dstar"], k["head_slack"]
    hd = lambda x: (x["delay"] >> 1) if half else x["delay"]
    out = []
    for w in sorted(g):
        x = g[w][0]
        if not (x["op"] == I.OP_SHIFT and x["level"] == 1 and not x["mod"] & I.MOD_SELF_TIMED):
            continue
        n = x.get("count", 0)
        hold = x["delay"] if PARK_FILL_MUT else (n + 1) * x["delay"] + n * hd(x)
        out.append(("park_fill", w, None, hold, hold - (LC.EMPTY_EDGE_LATE - 1 + B), None))
        for c in sorted(g[w][1]):
            if c not in g:
                continue
            off = 0 if PARK_RET_OFF0_MUT else min(hd(x), hd(g[c][0]))
            rb = 1 if off == 0 else 0
            cs = [c2 for c2 in g[c][1] if c2 in g]
            ml = min(off + gaps[c][-1] + lat[c2] + 2 - (HS + B) for c2 in cs) if cs else None
            out.append(("park_ret", w, c, off, off + rb + Z[c] + 2 - (D + B), ml))
    return out


def check_plain_restart(BB, LC, I):
    """check 20p (12-25): K6PlainP.plain_start_terms -- the restart's start terms at every plain
    (non-FALLTHROUGH, SE0 included: EngBP.pe = hit && !ft) ARM edge of every certified image, the
    image universe slot off and at slot 2, on the record's path (branch_budget.image_budget, the
    measured master premise gaps included) (lane_cert.plain_restart_margins: margin Z, margin L >= 0).
    lane_cert.PLAIN_RESTART_FLOOR puts the terms in the certificate; this is its witness.
    Non-vacuous: at least one USB-lane row (rbase 2), one generic-lane row and one SE0 row.
    Must-fire M_LC_PLAIN_RESTART_OFF: lane_cert.PLAIN_RESTART_FLOOR = False (usbdev's QUAL ARMs
    short: check 20p red).
    The CLOCKED PARK's rise is a plain edge too (K6HaltHeadP: `armed := arms || parks`):
    lane_cert.park_restart_margins on every park-capable lane (open-drain, real clock pin,
    self-clocked SHIFT / SHIFTIN), off = hdly; non-vacuous: at least one park row. Must-fire
    M_LC_PARK_HDLY_OFF: lane_cert.PARK_HDLY_MUT (hdly taken as 0) -> the park rows short.
    The EMPTY-HEAD restart (K6PlainEmptyP.plain_start_terms_at's d-terms, inside hCe) at every
    plain ARM reachable with an empty head (lane_cert.empty_head_succ, routes B / C), charged at
    d = 23 + B (lane_cert.empty_restart_margins; EMPTY_DTERM_FLOOR puts them in the certificate):
    margins >= 0. Non-vacuous: at least one empty-head row (usbdev's route C ARM w104). Must-fire
    M_LC_EMPTY_DTERM_OFF: lane_cert.EMPTY_DTERM_FLOOR = False -> those rows short."""
    import gen_branch_budget as GB
    orig = LC.certificate
    rows = []
    CTX = [None, None]

    def spy(g, preds, gaps, k, B, tail, iters=200, floor=None, xr=None, rbase=2, ready=None,
            ready_entry=None):
        r = orig(g, preds, gaps, k, B, tail, iters=iters, floor=floor, xr=xr, rbase=rbase,
                 ready=ready, ready_entry=ready_entry)
        if r is not None:
            for a, w0, se0, mz, ml in LC.plain_restart_margins(g, gaps, k, B, r, ready_entry, I):
                rows.append({"ctx": CTX[0], "rbase": rbase, "kind": "arm", "a": a, "w0": w0,
                             "se0": se0, "mz": mz, "ml": ml})
            for w, hd, mz, ml in LC.park_restart_margins(CTX[1], g, gaps, k, B, r, I):
                rows.append({"ctx": CTX[0], "rbase": rbase, "kind": "park", "a": w, "w0": w,
                             "se0": False, "hdly": hd, "mz": mz, "ml": ml})
            for p, route, fa, w0, mz, ml in LC.empty_restart_margins(g, gaps, k, B, r, I):
                rows.append({"ctx": CTX[0], "rbase": rbase, "kind": "empty", "a": p,
                             "w0": w0, "se0": False, "route": route, "ft": fa, "mz": mz,
                             "ml": ml})
            for kind, w, c, v, mz, ml in park_retire_rows(CTX[1], g, gaps, k, B, r, LC, I):
                rows.append({"ctx": CTX[0], "rbase": rbase, "kind": kind, "a": w,
                             "w0": w if c is None else c, "se0": False, "v": v, "mz": mz,
                             "ml": ml})
        return r
    saved = BB.SLOT
    keep = []
    cert_ctx = []
    LC.certificate = spy
    try:
        for s in (None, 2):
            BB.SLOT = s
            for n, img in GB.corpus():
                CTX[:] = ["%s (slot %s)" % (n, s), img]
                n0 = len(rows)
                with contextlib.redirect_stdout(io.StringIO()):
                    # the record's entry point (measured master premise gaps included)
                    ok = BB.image_budget(img)["B"] is not None
                if ok:
                    keep.extend(rows[n0:])
                    cert_ctx.append(CTX[0])
    finally:
        LC.certificate = orig
        BB.SLOT = saved
    # the last fixpoint per (image, lane certificate, ARM, edge word) is the certified one
    last = {}
    for r in keep:
        last[(r["ctx"], r["rbase"], r["kind"], r["a"], r["w0"])] = r
    allr = list(last.values())
    rs = [r for r in allr if r["kind"] == "arm"]
    pk = [r for r in allr if r["kind"] == "park"]
    em = [r for r in allr if r["kind"] == "empty"]
    pr = [r for r in allr if r["kind"] == "park_ret"]
    pf = [r for r in allr if r["kind"] == "park_fill"]
    bad = ["%s %s w%d -> w%d: margin Z %+d, L %s" % (r["ctx"], r["kind"], r["a"], r["w0"],
                                                     r["mz"], r["ml"])
           for r in rs + pk + em + pr + pf if r["mz"] < 0 or (r["ml"] is not None and r["ml"] < 0)]
    if not pk:
        bad.append("vacuous: no park row on a certified image")
    if not (pr and pf):
        bad.append("vacuous: no retiring-HIGH park row (park_ret %d, park_fill %d)" % (len(pr), len(pf)))
    if not em:
        bad.append("vacuous: no empty-head plain edge on a certified image")
    usb = [r for r in rs if r["rbase"] == 2]
    gen = [r for r in rs if r["rbase"] != 2]
    se0 = [r for r in rs if r["se0"]]
    if not (usb and gen and se0):
        bad.append("vacuous: USB rows %d, generic rows %d, SE0 rows %d (each must be > 0)"
                   % (len(usb), len(gen), len(se0)))
    mz = min([r["mz"] for r in rs] or [None])
    ml = min([r["ml"] for r in rs if r["ml"] is not None] or [None])
    # PSH's scope (hpk: no lane ever parks; gate_lean_build.PREMISES nopark_scope): the certified
    # contexts with no park-capable lane
    parky = {r["ctx"] for r in pk}
    nopark = [c for c in cert_ctx if c not in parky]
    pz = min([r["mz"] for r in pk] or [None])
    pl = min([r["ml"] for r in pk if r["ml"] is not None] or [None])
    ez = min([r["mz"] for r in em] or [None])
    el = min([r["ml"] for r in em if r["ml"] is not None] or [None])
    rz = min([r["mz"] for r in pr] or [None])
    rl = min([r["ml"] for r in pr if r["ml"] is not None] or [None])
    fz = min([r["mz"] for r in pf] or [None])
    return (not bad), ("%d plain ARM edge(s) on certified images (%d USB lane, %d generic, %d SE0): "
                       "least margin Z %s, L %s; %d clocked park rise(s): least margin Z %s, L %s; "
                       "%d retiring-HIGH park rise(s) into the successor: least margin Z %s, L %s, "
                       "%d successor fill(s): least margin %s; "
                       "%d empty-head plain edge(s), d = 23 + B: least margin Z %s, L %s; "
                       "PSH scope (hpk, no park-capable lane): %d of %d certified contexts%s"
                       % (len(rs), len(usb), len(gen), len(se0), mz, ml, len(pk), pz, pl,
                          len(pr), rz, rl, len(pf), fz, len(em),
                          ez, el, len(nopark), len(cert_ctx),
                          "" if not bad else "; SHORT: " + "; ".join(bad[:3])))


def check_empty_floor(BB, LC, PC, I):
    """check 13p (a2/dstar R3 (g), 12-24): K6PlainEmptyP.closeA_joint_rel_t_PSE's hLe on every lane
    of every window-certified image. The gate finds, on each lane's reachable words, every plain
    ARM p the head can be EMPTY after (route B: an FT ARM with a timeout falls through to p at its
    PC+1; route C: p is an FT ARM's PC+2, captured without a slot raise -- hk1scan's patterns) and
    asserts the certificate's lateness on each successor c of p is >= 24 + B - 1 (B the lane's
    B_lane, rOff = 1 its least value). Non-vacuous: a certified image with such a word is seen.
    Must-fire M_LC_EMPTY_FLOOR_OFF: lane_cert.EMPTY_FLOOR = False."""
    import gen_branch_budget as GB
    probs = []
    gref = {}
    orig_graphs = BB._graphs

    def gspy(*a, **kw):
        r = orig_graphs(*a, **kw)
        gref["g"] = r
        return r

    def succ_empty(g):
        out = []
        for a in sorted(g):
            x = g[a][0]
            if not PC.arm_is_ft(x, I):
                continue
            for p in ((a + 1,) if x["delay"] != 0 else ()) + (a + 2,):
                if p in g and p in g[a][1] and g[p][0]["op"] == I.OP_ARM \
                        and not PC.arm_is_ft(g[p][0], I):
                    out += [(p, c) for c in g[p][1]]
        return out
    nimg = nhit = 0
    BB._graphs = gspy
    try:
        for name, img in GB.corpus():
            gref.clear()
            with contextlib.redirect_stdout(io.StringIO()):
                r = BB._image_budget(img, scheme="window")
            if r["B"] is None or "g" not in gref:
                continue
            graphs = gref["g"]
            usb = I.USB_LANE if I.USB_LANE in graphs and graphs[I.USB_LANE][1] is None else None
            seen = False
            for l in graphs:
                ent = r["lanes"].get(l)
                if ent is None:
                    continue
                lat = (LC.full_report.last["usb_graph"][2] if l == usb else ent.get("lat"))
                By = ent.get("B_lane")
                for p, c in succ_empty(graphs[l][0]):
                    seen = True
                    nhit += 1
                    if lat is None or By is None:
                        probs.append("%s lane %d w%d: no lateness / B_lane to check" % (name, l, c))
                        continue
                    need = HLE_EMPTY + By - 1
                    if lat.get(c, 0) < need:
                        probs.append("%s lane %d: hLe fails at w%d after plain ARM w%d -- lat %d < "
                                     "24 + B - rOff = %d" % (name, l, c, p, lat.get(c, 0), need))
            nimg += seen
    finally:
        BB._graphs = orig_graphs
    if not nhit:
        probs.append("no certified image with an empty-head plain ARM edge seen (vacuous)")
    msg = ("hLe (K6PlainEmptyP.closeA_joint_rel_t_PSE): %d empty-head plain-edge successors on %d "
           "certified images, each lat >= 23 + B" % (nhit, nimg))
    return (not probs), ("; ".join(probs[:4]) if probs else msg)


def _disarm_t(LC, PC, I, g, preds, gaps, GD):
    """K6Timed's nD(y, z) for lane z's graph and GD = GD(y, z): (nD, #timed ARMs, #plain timed
    ARMs). hspanD over timed ends (EngBA.endsT): from a timed end p1, the timed end with >= nD
    timed ends in [p1, p1 + n) has its ts >= z's release at p1 + 1 plus GD. On the graph: from a
    timed ARM a1 (its end), along every path from a1's successors (release distance d, z's release
    at p1 + 1 being the successor's), the j-th timed ARM w after a1 has its ts at d + price(w) less
    the rebase after an ARM; nD = 1 + the largest j with d + that < GD. A lane with no timed ARM
    has no timed end (the RTL never releases an untimed armed lane: untimed_unreleased): nD = 0.
    CLOSE_MUT "untimed_on": every ARM timed and nD >= 1 (the count before step 2f)"""
    allarm = CLOSE_MUT == "untimed_on"

    def timed(x):
        return x["op"] == I.OP_ARM and (allarm or PC.arm_is_ft(x, I)
                                        or (x["delay"] != 0 and not LC.arm_win(x, I)))
    arms = [a for a in g if timed(g[a][0])]
    nplain = sum(1 for a in arms if not PC.arm_is_ft(g[a][0], I))
    if not arms:
        return (1 if allarm else 0), 0, 0
    cs = {a: LC._price(g[a][0], I) - (1 if any(g[p][0]["op"] == I.OP_ARM for p in preds[a])
                                       else 0) for a in arms}
    cmin = min(min(cs.values()), 0)
    best = 0
    for a1 in arms:
        seen, steps = {}, 0
        stack = [(s, 0, 0) for s in g[a1][1] if s in g]
        while stack:
            w, d, j = stack.pop()
            steps += 1
            if steps > 2_000_000:
                raise RuntimeError("_disarm_t: path search did not settle")
            if d + cmin >= GD or seen.get((w, d), -1) >= j:
                continue
            seen[(w, d)] = j
            if timed(g[w][0]):
                j += 1
                if d + cs[w] < GD:
                    best = max(best, j)
            dn = d + sum(gaps[w])
            stack += [(s, dn, j) for s in g[w][1] if s in g]
    return best + 1, len(arms), nplain


def release_gaps(LC, PC, I, g, preds, gaps):
    """(gaps on the RELEASE, [edge-entered words]): K6 sets the rebase bit at an edge, so the
    release chain counts dly + ext - reb (K6Close.cA). Since 12-15 lane_cert.word_gaps takes that
    cycle itself on every word type (_edge_rebased), so its gaps ARE the release gaps; returned
    as they are. The list: the SHIFT / SHIFTIN / SHIFTI / BRANCH words an ARM's edge enters
    (the ones the 12-15 fix moved), counted for non-vacuity. CLOSE_MUT "rebase_off" switches
    lane_cert.EDGE_REBASE off (check_close_premises)"""
    fts = LC.ft_paths(g, I)
    out, fixed = {}, []
    for w, gs in gaps.items():
        x = g[w][0]
        op = x["op"]
        armp = [p for p in preds[w] if g[p][0]["op"] == I.OP_ARM]
        st = ((op in (I.OP_SHIFT, I.OP_SHIFTIN) and x["mod"] & I.MOD_SELF_TIMED)
              or op == I.OP_SHIFTI)
        kept = op in I.BRANCH_OPS or st
        edge_in = any(not PC.arm_is_ft(g[p][0], I) or fts.get(p, (None, None))[1] == w
                      for p in armp)
        out[w] = list(gs)
        if armp and kept and edge_in:
            fixed.append(w)
    return out, fixed


def close_cert_problems(LC, PC, I, k, g, preds, gaps, B, K, kw, cert):
    """{class: [problem]} for rr_base, head_cert_rel and nonarm_gap of one lane: its certificate
    `cert` = (lat, Z, Rr) as lane_cert.certificate computed it with `kw` (xr, floor), its window
    K (rbase = K - 1), on the release gaps. Also (#FT PC+1 checked, #words corrected)."""
    lat, Z, Rr = cert
    if CLOSE_MUT == "xr_off":
        Rr = {w: Rr[w] - (kw.get("xr") or {}).get(w, 0) for w in Rr}
    if CLOSE_MUT == "z_short" or CLOSE_MUT == "z_short_" + _CLOSE_FAMILY:
        Z = {w: Z[w] - 1 for w in Z}
    D, HS = k["dstar"], k["head_slack"]
    gc, fixed = release_gaps(LC, PC, I, g, preds, gaps)
    npf = {w: g[w][0]["op"] in I.BRANCH_OPS for w in g}
    gp = {w: gc[w][-1] for w in g}
    rd = {(a, b): gp[a] + sum(gc[b][:-1]) for a in g for b in g[a][1]}
    ret = {a for a in g if LC.ARM_RETIRE and g[a][0]["op"] == I.OP_ARM
           and not g[a][0]["mod"] & I.ARM_MOD_LEVEL2 and not g[a][0]["mod"] & I.ARM_MOD_FT}
    floor = kw.get("floor") or {}

    def zr(a, b):
        if a not in ret:
            return Z[a] - rd[(a, b)]
        prop = max([Z[p] + D + B - rd[(p, a)] for p in preds[a]] or [-10 ** 9])
        return max(min(Rr[a] - rd[(a, b)], -LC.ARM_RETIRE_GAP), prop - rd[(a, b)])
    pr = {"rr_base": [], "head_cert_rel": [], "nonarm_gap": []}
    c1s = {c1 for c1, _c2 in LC.ft_paths(g, I).values() if c1 in g}
    for w in g:
        if K + lat[w] > Rr[w] + 1:
            pr["rr_base"].append("hRr w%d: K %d + lat %d > Rr %d + 1" % (w, K, lat[w], Rr[w]))
        if w in c1s and K + lat[w] > Rr[w]:
            pr["rr_base"].append("hRrT w%d (FT PC+1): K %d + lat %d > Rr %d" % (w, K, lat[w], Rr[w]))
    for w in g:
        need = Rr[w] + (D + B if npf[w] else 0)
        for p in preds[w]:
            need = max(need, zr(p, w) + D + B)
        if Z[w] < need:
            pr["head_cert_rel"].append("Z[w%d] %d < %d" % (w, Z[w], need))
    for c in g:
        v = floor.get(c, 0)
        for b in preds[c]:
            if npf[b]:
                v = max(v, Rr[b] + HS + B - gp[b])
            for a in preds[b]:
                v = max(v, zr(a, b) + HS + B - gp[b])
        if lat[c] < v:
            pr["head_cert_rel"].append("lat[w%d] %d < %d" % (c, lat[c], v))
    for w in g:
        if g[w][0]["op"] == I.OP_ARM:
            if not PC.arm_is_ft(g[w][0], I):
                continue
            # an FT ARM's writeback: hgap's first case reads its delay, the timeout T (the
            # deadline, ArmFT.arm_release_T), less the rebase after an ARM -- not lane_cert's gap,
            # which is the edge path's distance
            T = LC._price(g[w][0], I) - (1 if any(g[p][0]["op"] == I.OP_ARM for p in preds[w])
                                         else 0)
            if T < Rr[w] + 3:
                pr["nonarm_gap"].append("w%d (FT ARM): timeout %d < Rr %d + 3" % (w, T, Rr[w]))
            continue
        for i, gg in enumerate(gc[w]):
            if gg < Rr[w] + 3:
                pr["nonarm_gap"].append("w%d wb %d: release gap %d < Rr %d + 3" % (w, i, gg, Rr[w]))
    return pr, len(c1s), len(fixed)


def gap_late_problems(LC, PC, I, g, preds, gaps, cert):
    """K6GapL.closeA_joint_rel_gl's hgap middle case (nonarm_gap_late, 12-27): a writeback of a
    non-ARM word opens its next release up to the next job's lateness -- release gap + lat(next)
    >= Rr + 3, `next` the word itself before its last writeback (no retirement: the same lateness)
    and each successor after it. The RTL's writeback adds the price to the STORED timestamp
    (pe_engine.v ST_WB, l.5187), so the next release can come before a late job lands; the
    certificate's lateness of the job it opens covers that. An FT ARM's timeout stays
    nonarm_gap's (strict); a plain ARM's arming meets the third case (check 22)."""
    lat, _Z, Rr = cert
    gc, _f = release_gaps(LC, PC, I, g, preds, gaps)
    out = []
    for w in g:
        if g[w][0]["op"] == I.OP_ARM:
            continue
        n = len(gc[w])
        for i, gg in enumerate(gc[w]):
            for s_ in ([w] if i < n - 1 else g[w][1]):
                if gg + lat[s_] < Rr[w] + 3:
                    out.append("w%d wb %d: release gap %d + lat %d (w%d) < Rr %d + 3"
                               % (w, i, gg, lat[s_], s_, Rr[w]))
    return out


def _close_plant(LC, PC, I, k):
    """check 13r's planted lane: plain ARM 0 -> self-timed SHIFT 1 (8 bits at price p) -> LEVEL 2
    -> 0, R 10, with p = Rr[1] + 3: after the ARM's edge the release gap is p - 1 (lane_cert's
    _edge_rebased), so check 22 and the closure both refuse it. {class: [problem]}"""
    R = 10
    arm = {"op": I.OP_ARM, "mod": 0, "delay": 0}
    lvl = {"op": I.OP_LEVEL, "mod": 0, "delay": 40}
    probe = {0: (arm, [1]), 1: ({"op": I.OP_SHIFT, "mod": I.MOD_SELF_TIMED, "delay": 40}, [2]),
             2: (lvl, [0])}
    preds = {0: [2], 1: [0], 2: [1]}
    gaps = {0: [40], 1: [40] * 8, 2: [40]}
    cert = LC.certificate(probe, preds, gaps, k, 0, 0, rbase=R)
    p = cert[2][1] + 3
    gaps = {0: [40], 1: LC._edge_rebased([p] * 8, CLOSE_MUT != "rebase_off"), 2: [40]}
    cert = LC.certificate(probe, preds, gaps, k, 0, 0, rbase=R)
    pr, _n1, _nf = close_cert_problems(LC, PC, I, k, probe, preds, gaps, 0, R + 1, {}, cert)
    # an FT ARM (T 40): its PC+1 carries xr = 1 (full_report / branch_budget's xr), hRrT's case
    ft = {"op": I.OP_ARM, "mod": I.ARM_MOD_FT, "delay": 40}
    gF = {0: (ft, [1, 2]), 1: (lvl, [3]), 2: (lvl, [3]), 3: (lvl, [0])}
    pF = {0: [3], 1: [0], 2: [0], 3: [1, 2]}
    gpF = {0: [40], 1: [40], 2: [40], 3: [40]}
    kwF = {"xr": {1: 1}}
    certF = LC.certificate(gF, pF, gpF, k, 0, 0, rbase=R, **kwF)
    prF, nF, _nf = close_cert_problems(LC, PC, I, k, gF, pF, gpF, 0, R + 1, kwF, certF)
    return pr, LC.hfree_short(probe, gaps, cert[2], I, 3), prF, nF


def check_close_premises(BB, LC, PC, I):
    """check 13r (step 2c, 12-15): the closure in the certificate's terms (K6Rel.wb_closeA_D_rel /
    head_rel_K6). Its applies classes (gate_lean_build.PREMISES) equal CLOSE_EVAL + CLOSE_NOT_EVAL
    both ways; every evaluated class holds on lane_cert's own numbers for every generic lane of
    every image the window scheme certifies (the record, slot off): rr_base, head_cert_rel and
    nonarm_gap on the lane's final certificate; span_min / span_fixpoint per pair of lanes with
    branch_budget's m(y, z), K y, S y. The planted lane (_close_plant) is refused for its release
    gap while check 22's lane_cert gap passes it. Non-vacuous: lanes, FT PC+1 words and
    edge-corrected gaps all seen."""
    import gate_lean_build as LB
    import gen_branch_budget as GB
    k = PC.load()
    probs = []
    for thm in CLOSE_THMS:
        if thm not in LB.KEY or thm not in LB.PREMISES:
            probs.append("%s not at the Lean gate" % thm)
            continue
        lean = set(LB.PREMISES[thm]["applies"])
        mine = set(CLOSE_EVAL) | set(CLOSE_NOT_EVAL)
        probs += ["%s: premise class %s neither evaluated nor placed" % (thm, c)
                  for c in sorted(lean - mine)]
        probs += ["%s: class %s is no premise class of it" % (thm, c) for c in sorted(mine - lean)]
    for thm in USB_THMS:
        if thm not in LB.KEY or thm not in LB.PREMISES:
            probs.append("%s not at the Lean gate" % thm)
            continue
        lean = set(LB.PREMISES[thm]["applies"])
        mine = set(USB_EVAL) | set(USB_NOT_EVAL)
        probs += ["%s: premise class %s neither evaluated nor placed" % (thm, c)
                  for c in sorted(lean - mine)]
        probs += ["%s: class %s is no premise class of it" % (thm, c) for c in sorted(mine - lean)]
    for thm in USBJ_THMS:
        if thm not in LB.KEY or thm not in LB.PREMISES:
            probs.append("%s not at the Lean gate" % thm)
            continue
        lean = set(LB.PREMISES[thm]["applies"])
        mine = (set(CLOSE_EVAL) | set(CLOSE_NOT_EVAL) | set(USB_EVAL) | set(USB_NOT_EVAL)
                | set(USBJ_EVAL))
        probs += ["%s: premise class %s neither evaluated nor placed" % (thm, c)
                  for c in sorted(lean - mine)]
        probs += ["%s: class %s is no premise class of it" % (thm, c) for c in sorted(mine - lean)]
    # step 2f: the _t closures -- CLOSE's (resp. USBJ's) classes with disarm_s evaluated
    t_rest = set(CLOSE_EVAL) | set(T_EVAL) | (set(CLOSE_NOT_EVAL) - set(T_EVAL))
    for thms, mine in ((T_THMS, t_rest),
                       (USBJT_THMS, t_rest | set(USB_EVAL) | set(USB_NOT_EVAL) | set(USBJ_EVAL))):
        for thm in thms:
            if thm not in LB.KEY or thm not in LB.PREMISES:
                probs.append("%s not at the Lean gate" % thm)
                continue
            lean = set(LB.PREMISES[thm]["applies"])
            probs += ["%s: premise class %s neither evaluated nor placed" % (thm, c)
                      for c in sorted(lean - mine)]
            probs += ["%s: class %s is no premise class of it" % (thm, c)
                      for c in sorted(mine - lean)]
    # 12-25: the RTL-run closures -- the _t classes, PSH_EVAL's, and each one's PSH_NOT_EVAL
    for thm, extra in sorted(PSH_THMS.items()):
        if thm not in LB.KEY or thm not in LB.PREMISES:
            probs.append("%s not at the Lean gate" % thm)
            continue
        lean = set(LB.PREMISES[thm]["applies"])
        mine = t_rest | set(PSH_EVAL) | set(extra)
        probs += ["%s: placed class %s is not in PSH_NOT_EVAL" % (thm, c)
                  for c in sorted(set(extra) - set(PSH_NOT_EVAL))]
        probs += ["%s: premise class %s neither evaluated nor placed" % (thm, c)
                  for c in sorted(lean - mine)]
        probs += ["%s: class %s is no premise class of it" % (thm, c) for c in sorted(mine - lean)]
    # 12-26: K6Edf's closures, evaluated on the EDF-certified images -- the _t classes with
    # span_fixpoint replaced by span_edf (EDFC_EVAL), both ways
    for thm in EDFC_THMS:
        if thm not in LB.KEY or thm not in LB.PREMISES:
            probs.append("%s not at the Lean gate" % thm)
            continue
        lean = set(LB.PREMISES[thm]["applies"])
        mine = (t_rest - {"span_fixpoint"}) | set(EDFC_EVAL)
        probs += ["%s: premise class %s neither evaluated nor placed" % (thm, c)
                  for c in sorted(lean - mine)]
        probs += ["%s: class %s is no premise class of it" % (thm, c) for c in sorted(mine - lean)]
    # 12-27: K6GapL's closures -- the _t closures' classes with nonarm_gap_late for nonarm_gap
    for thm in GLC_THMS:
        if thm not in LB.KEY or thm not in LB.PREMISES:
            probs.append("%s not at the Lean gate" % thm)
            continue
        lean = set(LB.PREMISES[thm]["applies"])
        mine = (t_rest - {"nonarm_gap"}) | set(GLC_EVAL)
        probs += ["%s: premise class %s neither evaluated nor placed" % (thm, c)
                  for c in sorted(lean - mine)]
        probs += ["%s: class %s is no premise class of it" % (thm, c) for c in sorted(mine - lean)]
    # 12-27: K6Grid's closures -- the EDF closures' classes plus the grid's, both ways
    for thm in GRIDC_THMS:
        if thm not in LB.KEY or thm not in LB.PREMISES:
            probs.append("%s not at the Lean gate" % thm)
            continue
        lean = set(LB.PREMISES[thm]["applies"])
        mine = (t_rest - {"span_fixpoint"}) | set(EDFC_EVAL) | set(GRIDC_EVAL)
        probs += ["%s: premise class %s neither evaluated nor placed" % (thm, c)
                  for c in sorted(lean - mine)]
        probs += ["%s: class %s is no premise class of it" % (thm, c) for c in sorted(mine - lean)]
    if not set(T_EVAL) <= set(CLOSE_NOT_EVAL) or set(T_EVAL) & (set(CLOSE_EVAL) | set(USB_EVAL)
                                                               | set(USBJ_EVAL)):
        probs.append("T_EVAL is not a class moved out of CLOSE_NOT_EVAL")
    # step 2e: the K11-free counterparts outside CLOSE_THMS ask their original's classes plus
    # NK_NOT_EVAL's, both ways; every NK_NOT_EVAL class is asked by one of them
    nk_extra = set()
    for thm, orig in sorted(LB.NK_OF.items()):
        if thm in CLOSE_THMS:
            continue
        if thm not in LB.KEY or thm not in LB.PREMISES or orig not in LB.PREMISES:
            probs.append("%s (or its original %s) not at the Lean gate" % (thm, orig))
            continue
        lean = set(LB.PREMISES[thm]["applies"])
        base = set(LB.PREMISES[orig]["applies"])
        extra = lean - base
        nk_extra |= extra
        probs += ["%s: class %s of its original %s not asked" % (thm, c, orig)
                  for c in sorted(base - lean)]
        probs += ["%s: premise class %s neither its original's nor placed" % (thm, c)
                  for c in sorted(extra - set(NK_NOT_EVAL))]
    probs += ["NK_NOT_EVAL class %s is asked by no K11-free counterpart" % c
              for c in sorted(set(NK_NOT_EVAL) - nk_extra)]
    if (set(CLOSE_EVAL) & set(CLOSE_NOT_EVAL) or set(USB_EVAL) & set(USB_NOT_EVAL)
            or set(USBJ_EVAL) & (set(CLOSE_NOT_EVAL) | set(USB_NOT_EVAL))
            or set(NK_NOT_EVAL) & (set(CLOSE_EVAL) | set(USB_EVAL) | set(USBJ_EVAL))):
        probs.append("a class both evaluated and not")
    orig_cert, orig_graphs = LC.certificate, BB._graphs
    calls, gref = {}, {}

    def spy(g, preds, gaps, kk, B, tail, *a, **kw):
        r = orig_cert(g, preds, gaps, kk, B, tail, *a, **kw)
        calls[id(g)] = (preds, B, kw, r)
        calls[(id(g), tail)] = (preds, B, kw, r)
        return r

    def gspy(*a, **kw):
        r = orig_graphs(*a, **kw)
        gref["g"] = r
        return r
    import spi_premise as SP
    rec = GB.load()["images"]
    # the shipped setting's certified programs: the record's stamp (cert_stamp), what A2 reads
    shipped = {n for n, v in rec.items() if (v.get("cert") or {}).get("status") == "certified"}
    seen, fam_n, edf_short = {}, {"base": 0, "spi": 0, "edf": 0}, []
    grid_rows, gl_rows = [], []
    nedf_pair = 0
    hge_min = None
    saved = BB.SLOT
    nimg = nlane = nc1 = nfix = npair = 0
    nusb = nc1u = nlag = 0
    ndp = ndpos = ntimed = nplain_t = 0
    hsd_min = hk_min = None
    usb_short = set()
    LC.certificate, BB._graphs = spy, gspy
    saved_rb = LC.EDGE_REBASE
    try:
        LC.EDGE_REBASE = CLOSE_MUT != "rebase_off"
        BB.SLOT = None
        for name, img in GB.corpus():
            # the record's certificate (branch_budget.image_budget): the SPI master premises'
            # gaps where the image declares its master, the window scheme, then EDF
            pg = {} if CLOSE_MUT == "spi_gaps_off" else SP.premise_gaps(img)["gaps"]
            for scheme in (("window",) if CLOSE_MUT == "edf_off" else ("window", "edf")):
                calls.clear()
                gref.clear()
                with contextlib.redirect_stdout(io.StringIO()):
                    r = BB._image_budget(img, premise_gaps=pg, scheme=scheme)
                if r["B"] is not None:
                    break
            if r["B"] is None:
                continue
            fam = "edf" if scheme == "edf" else ("spi" if pg else "base")
            globals()["_CLOSE_FAMILY"] = fam
            seen[name] = (fam, r["B"])
            fam_n[fam] += 1
            if name in shipped and r["B"] != rec[name]["B"]:
                probs.append("%s: rebuilt certificate B %s, the record's %s"
                             % (name, r["B"], rec[name]["B"]))
            nimg += 1
            graphs = gref["g"]
            usb = I.USB_LANE if I.USB_LANE in graphs and graphs[I.USB_LANE][1] is None else None
            lanes = sorted(graphs)
            rmax, K = {}, {}
            # 12-27: an EDF image on the grid route (K6Grid): y0 is bounded by the grid
            y0 = (GRID_ROUTE_K6.get(name) if scheme == "edf" and CLOSE_MUT != "grid_off" else None)
            for l in lanes:
                g, preds, gaps = graphs[l]
                if l == usb:
                    rmax[l] = LC.full_report.last["usb_maxRr"]
                    # usb_pick_lag (step 2d): the Lean K u within _disarm_S's USB window
                    nlag += 1
                    if USB_PICK_LAG > 1 + rmax[l]:
                        probs.append("%s USB usb_pick_lag: K u %d > 1 + usb_maxRr %d"
                                     % (name, USB_PICK_LAG, rmax[l]))
                    pu = {w: [p for p in g if w in g[p][1]] for w in g}
                    _pu, Bu, kwu, cu = calls[(id(g), 2)]
                    if cu is None:
                        probs.append("%s: no (b') USB certificate" % name)
                        continue
                    pr, n1, _nf = close_cert_problems(LC, PC, I, k, g, pu, gaps, Bu, 0, kwu, cu)
                    nusb += 1
                    nc1u += n1
                    latu, _Zu, Rru = cu
                    if CLOSE_MUT == "xr_off":
                        Rru = {w: Rru[w] - (kwu.get("xr") or {}).get(w, 0) for w in Rru}
                    c1u = {c1 for c1, _c2 in LC.ft_paths(g, I).values() if c1 in g}
                    for w in g:
                        if latu[w] + 2 > Rru[w] or (w in c1u and latu[w] + 3 > Rru[w]):
                            probs.append("%s USB usb_rr_base w%d: lat %d, Rr %d%s"
                                         % (name, w, latu[w], Rru[w],
                                            " (FT PC+1)" if w in c1u else ""))
                    probs += ["%s USB usb_gap: %s" % (name, x) for x in pr["nonarm_gap"][:2]]
                    for x in pr["head_cert_rel"]:
                        if x.startswith("Z[w"):
                            usb_short.add((name, int(x[3:x.index("]")])))
                        else:
                            probs.append("%s USB usb_cert_rel: %s" % (name, x))
                    continue
                preds_c, B, kw, cert = calls[id(g)]
                K[l] = kw["rbase"] + 1
                if K[l] != r["lanes"][l]["R"] + 1:
                    probs.append("%s lane %d: certificate rbase %d, record R %d"
                                 % (name, l, kw["rbase"], r["lanes"][l]["R"]))
                rmax[l] = max(cert[2].values())
                if l == y0:
                    continue                    # K6Grid: evaluated below at the grid's K
                pr, n1, nf = close_cert_problems(LC, PC, I, k, g, preds, gaps, B, K[l], kw, cert)
                strict = [x for x in pr["nonarm_gap"] if "(FT ARM)" not in x]
                if strict and scheme == "window" and CLOSE_MUT != "gap_late_off":
                    # 12-27: K6GapL.closeA_joint_rel_gl -- the gap up to the next job's lateness
                    late = gap_late_problems(LC, PC, I, g, preds, gaps, cert)
                    pr["nonarm_gap"] = ([x for x in pr["nonarm_gap"] if "(FT ARM)" in x]
                                        + ["(late) " + x for x in late])
                    if not late:
                        gl_rows.append("%s lane %d: %d writebacks short of Rr + 3, met up to the "
                                       "next job's lateness" % (name, l, len(strict)))
                nlane += 1
                nc1 += n1
                nfix += nf
                for c, ps in pr.items():
                    probs += ["%s lane %d %s: %s" % (name, l, c, x) for x in ps[:2]]
            M0 = None
            if y0 is not None:
                # K6Grid.closeA_joint_rel_grid: y0's window count from the other lanes' release
                # grid (grid_route, grid_scope), its classes on its certificate at the grid's K
                g0g, p0g, gp0g = graphs[y0]
                preds_c, B0, kw0, _c0 = calls[id(g0g)]
                gr = _grid_k6(LC, BB, I, y0, lanes, graphs, rmax, jitter=CLOSE_MUT == "grid_jitter")
                if isinstance(gr, str):
                    probs.append("%s grid_route lane %d: %s" % (name, y0, gr))
                    continue
                K0, M0, Pd0 = gr
                if r["lanes"][y0]["R"] < K0 - 1:
                    probs.append("%s grid_route lane %d: record R %d below the grid's R0 %d"
                                 % (name, y0, r["lanes"][y0]["R"], K0 - 1))
                cert0 = orig_cert(g0g, preds_c, gp0g, k, B0, 0, **dict(kw0, rbase=K0 - 1))
                if cert0 is None or max(cert0[0].values()) != max(_c0[0].values()):
                    probs.append("%s grid_route lane %d: no certificate at R0 %d with the record's "
                                 "lateness" % (name, y0, K0 - 1))
                    continue
                K[y0] = K0
                rmax[y0] = max(cert0[2].values())
                pr, n1, nf = close_cert_problems(LC, PC, I, k, g0g, preds_c, gp0g, B0, K0,
                                                 dict(kw0, rbase=K0 - 1), cert0)
                nlane += 1
                nc1 += n1
                nfix += nf
                for c, ps in pr.items():
                    probs += ["%s lane %d %s (grid R0 %d): %s" % (name, y0, c, K0 - 1, x)
                              for x in ps[:2]]
                grid_rows.append("%s lane %d: M0 %d, K0 %d (R0 %d vs the record's EDF R %d), "
                                 "periods %s" % (name, y0, M0, K0, K0 - 1,
                                                 r["lanes"][y0]["R"], Pd0))
            if scheme == "edf":
                ds = {l: I.read_header(img, l)["dsched"] for l in lanes}
            for y in K:
                M = 0
                for z in (() if y == y0 else lanes):
                    if z == y:
                        continue
                    gz, pz, gpz = graphs[z]
                    if pz is None:
                        pz = {w: [p for p in gz if w in gz[p][1]] for w in gz}
                    if scheme == "edf":
                        # K6Edf.closeA_joint_rel_edf, span_edf: hGe for every writeback n of z
                        # (Rr z n <= rmax z); the least m >= 1 (hm1) whose span on z's release
                        # gaps (hspan, K6Close.rel_chainA_ge) meets it
                        gcz, _f = release_gaps(LC, PC, I, gz, pz, gpz)
                        need = ds[y] + rmax[z] + 2 - ds[z]
                        m = 1 if CLOSE_MUT == "edf_m_one" else next(
                            (mm for mm in range(1, 41) if LC.span_min(gz, gcz, mm) >= need), None)
                        if m is None:
                            probs.append("%s span_edf hGe: no m <= 40 with ds %d (lane %d) + Rr %d "
                                         "(lane %d) + 2 <= ds %d + G" % (name, ds[y], y, rmax[z],
                                                                         z, ds[z]))
                            continue
                        G = LC.span_min(gz, gcz, m)
                        nedf_pair += 1
                        sl = ds[z] + G - (ds[y] + rmax[z] + 2)
                        if hge_min is None or sl < hge_min[0]:
                            hge_min = (sl, name, y, z)
                        if sl < 0:
                            probs.append("%s span_edf hGe: ds %d (lane %d) + Rr %d (lane %d) + 2 > "
                                         "ds %d + G %d (m %d, release gaps)"
                                         % (name, ds[y], y, rmax[z], z, ds[z], G, m))
                        M += m
                        continue
                    m = BB._decisions(gz, gpz, K[y], rmax[z])
                    if CLOSE_MUT == "m_one":
                        m = 1
                    if m is None or m < 1:
                        probs.append("%s: m(%d, %d) %s" % (name, y, z, m))
                        continue
                    gcz, _f = release_gaps(LC, PC, I, gz, pz, gpz)
                    G = LC.span_min(gz, gcz, m)
                    npair += 1
                    if K[y] + rmax[z] > G:
                        probs.append("%s span_fixpoint hG: K %d (lane %d) + Rr %d (lane %d) > "
                                     "G %d (m %d, release gaps)" % (name, K[y], y, rmax[z], z, G, m))
                    M += m
                if y == y0:
                    M = M0                      # grid_route hK0: 3 M0 + S + 3 <= K0
                S = BB._disarm_S(y, lanes, graphs, rmax, K[y])
                if 3 * M + S + 3 > K[y]:
                    probs.append("%s %s hK: 3 * %d + %d + 3 > K %d (lane %d)"
                                 % (name, "grid_route" if y == y0 else
                                    "span_edf" if scheme == "edf" else "span_fixpoint",
                                    M, S, K[y], y))
                # step 2f, disarm_s for the _t closures: nD per pair, hGD, hSD against S y
                St = 0
                for z in lanes:
                    if z == y:
                        continue
                    gz, pz, gpz = graphs[z]
                    if pz is None:
                        pz = {w: [p for p in gz if w in gz[p][1]] for w in gz}
                    Kz = USB_PICK_LAG if z == usb else K[z]
                    GD = K[y] + Kz - 1
                    if K[y] + Kz > GD + 1:
                        probs.append("%s disarm_s hGD: K %d + K %d > GD %d + 1 (lanes %d, %d)"
                                     % (name, K[y], Kz, GD, y, z))
                    nD, nt, npl = _disarm_t(LC, PC, I, gz, pz, gpz, GD)
                    St += nD
                    ndp += 1
                    ndpos += nD > 0
                    ntimed += nt
                    nplain_t += npl
                Sl = max(S - 1, 0) if CLOSE_MUT == "s_short" else S
                if St > Sl:
                    probs.append("%s disarm_s hSD: sum nD %d > S %d (lane %d)" % (name, St, Sl, y))
                if hsd_min is None or Sl - St < hsd_min[0]:
                    hsd_min = (Sl - St, name, y)
                if hk_min is None or K[y] - (3 * M + Sl + 3) < hk_min[0]:
                    hk_min = (K[y] - (3 * M + Sl + 3), name, y)
    finally:
        LC.certificate, BB._graphs = orig_cert, orig_graphs
        BB.SLOT = saved
        LC.EDGE_REBASE = saved_rb
        globals()["_CLOSE_FAMILY"] = "base"
    # coverage: every program the record stamps certified was evaluated, under its own scheme
    miss = sorted(shipped - set(seen))
    if miss:
        probs.append("shipped-certified programs not evaluated (%d of %d): %s"
                     % (len(miss), len(shipped), ", ".join(miss[:4])))
    if not grid_rows:
        probs.append("vacuous: no image evaluated on the grid route (GRID_ROUTE_K6 %s)"
                     % sorted(GRID_ROUTE_K6))
    if not gl_rows:
        probs.append("vacuous: no lane met its gap only up to the next job's lateness (K6GapL)")
    if not fam_n["edf"] or not nedf_pair or not fam_n["spi"]:
        probs.append("vacuous: %d EDF images (%d pairs), %d SPI-premise images"
                     % (fam_n["edf"], nedf_pair, fam_n["spi"]))
    if usb_short != USB_CERT_REL_OPEN:
        probs.append("USB usb_cert_rel: short and not listed %s; listed and no longer short %s"
                     % (sorted(usb_short - USB_CERT_REL_OPEN)[:4],
                        sorted(USB_CERT_REL_OPEN - usb_short)[:4]))
    pl, short22, plF, nF = _close_plant(LC, PC, I, k)
    if not pl["nonarm_gap"] or not short22:
        probs.append("planted lane: release gap %s, check 22 %s (want both refused)"
                     % ("refused" if pl["nonarm_gap"] else "PASSED", "SHORT" if short22 else "PASSED"))
    # the FT ARM's PC+1 (hRrT): no window-certified generic lane of the record carries an FT ARM
    # today, so the planted FT lane is where hRrT is exercised; its own classes must hold
    probs += ["planted FT lane %s: %s" % (c, x) for c, ps in sorted(plF.items()) for x in ps[:2]]
    if not nusb or not nlag:
        probs.append("vacuous: no window-certified USB image (%d, pick lag %d)" % (nusb, nlag))
    if not ndp or not ndpos:
        probs.append("vacuous: disarm_s on %d pairs, %d with a timed end" % (ndp, ndpos))
    if not nimg or not nlane or not (nc1 + nF) or not nfix or not npair:
        probs.append("vacuous: %d images, %d lanes, %d + %d planted FT PC+1, %d corrected gaps, "
                     "%d pairs" % (nimg, nlane, nc1, nF, nfix, npair))
    if probs:
        return False, "; ".join(probs[:4])
    extra = sorted(set(seen) - shipped)
    return True, ("EVERY SHIPPED-CERTIFIED PROGRAM: %d of %d the record stamps certified, under "
                  "the record's certificate (slot off; %d window, %d window with the SPI master "
                  "premises, %d EDF), + %d window-certified the record refuses later (%s). "
                  "%s (EDF images): span_edf on %d pairs, tightest hGe slack %d (%s lanes %d, %d). "
                  "%s (the grid route on K6): %s. "
                  "%s (the gap up to the next job's lateness): %d lanes -- %s. "
                  % (len(shipped & set(seen)), len(shipped),
                     len([n for n, (f, _b) in seen.items() if f == "base" and n in shipped]),
                     fam_n["spi"], fam_n["edf"], len(extra), ", ".join(extra),
                     "/".join(EDFC_THMS), nedf_pair, hge_min[0], hge_min[1], hge_min[2],
                     hge_min[3], "/".join(GRIDC_THMS), "; ".join(grid_rows), "/".join(GLC_THMS),
                     len(gl_rows), "; ".join(gl_rows))) + (
                  "%s: classes %s evaluated, %s placed; on %d certified images (slot off), "
                  "%d generic lanes, %d FT PC+1 words (hRrT; + %d on the planted FT lane), %d "
                  "edge-entered gaps on the release, %d lane pairs (hG / hK): lane_cert's numbers "
                  "discharge them; the planted release gap refused. %s on %d USB lanes (%d FT "
                  "PC+1 words): usb_rr_base, usb_gap, usb_cert_rel discharged (OPEN %d). "
                  "%s: the classes above, both ways, and usb_pick_lag (K u %d) on %d USB lanes. "
                  "K11-free counterparts: %d with their original's classes (+ %s placed). "
                  "%s / %s (untimed never picked): disarm_s evaluated on %d pairs (%d with a "
                  "timed ARM, %d timed ARM words, %d of them plain timed), hSD tightest S - sum "
                  "nD = %d (%s lane %d), hK tightest K - (3M + S + 3) = %d (%s lane %d)"
                  % ("/".join(CLOSE_THMS), ", ".join(sorted(CLOSE_EVAL)),
                     ", ".join(sorted(CLOSE_NOT_EVAL)), nimg, nlane, nc1, nF, nfix, npair,
                     "/".join(USB_THMS), nusb, nc1u, len(USB_CERT_REL_OPEN),
                     "/".join(USBJ_THMS), USB_PICK_LAG, nlag,
                     len([t for t in LB.NK_OF if t not in CLOSE_THMS]),
                     ", ".join(sorted(NK_NOT_EVAL)), "/".join(T_THMS), "/".join(USBJT_THMS),
                     ndp, ndpos, ntimed, nplain_t, hsd_min[0], hsd_min[1], hsd_min[2],
                     hk_min[0], hk_min[1], hk_min[2]))


def _cond_case(BB, I, k, rule, cond):
    """(g, gaps, contend, word): `rule`'s word on _slot_graph with every condition met except
    `cond` (None: all met). A spare-capture rule (BB.SPARE_BASE) is its base rule's case with the
    ARM spare-possible (w3 plain)."""
    dmin = k["p1b2_plain_min_d"]
    if rule == "ft_edge":
        # the FT ARM beyond the lane's primed prefix (offset 3 > slot_depth, Wilson 11-24: an ARM
        # captured at start-up is ft_edge_startup, owed): plain 0 -> 1 -> 2 -> ARM 3 -> PC+1 4
        # (timeout) / PC+2 5 (edge) -> 6 -> 0
        ft = {"op": I.OP_ARM, "mod": I.ARM_MOD_FT, "delay": 40}
        plain = {"op": I.OP_LEVEL, "mod": 0, "delay": 0}
        return ({0: (plain, [1]), 1: (plain, [2]), 2: (plain, [3]), 3: (ft, [4, 5]),
                 4: (plain, [6]), 5: (plain, [6]), 6: (plain, [0])},
                {0: [5], 1: [5], 2: [5], 3: [1], 4: [5], 5: [5], 6: [5]}, 0, 5)
    if rule == "ft_timeout_rr":
        # S3 (Wilson 11-29): the FT ARM past the primed prefix (offset slot_depth), T 40
        gR, wR = _ft_late_case(I, k)
        return gR, {j: ([1] if j == k["slot_depth"] else [5]) for j in gR}, 0, wR
    if rule in ("ft_edge", "ft_timeout"):
        # check 13's FALLTHROUGH case: ARM (FT, T 40) -> PC+1 (timeout, word 1) / PC+2 (edge,
        # word 2). ft_edge (OrderH.ready_ft_edge_head) has no per-image condition; ft_timeout's
        # one (timeout_room) is tested in _run_thm_problems through slot_timeout_drop
        ft = {"op": I.OP_ARM, "mod": I.ARM_MOD_FT, "delay": 40}
        plain = {"op": I.OP_LEVEL, "mod": 0, "delay": 0}
        return ({0: (ft, [1, 2]), 1: (plain, [3]), 2: (plain, [3]), 3: (plain, [0])},
                {0: [1], 1: [5], 2: [5], 3: [5]}, 0, 2 if rule == "ft_edge" else 1)
    spare = rule in BB.SPARE_BASE
    rule = BB.SPARE_BASE.get(rule, rule)
    g, gaps = _slot_graph(I, dmin - 1 if rule == "pc2_arm" else dmin, pc1_arm=rule == "pc2_arm")
    w = 1 if rule == "pc1_plain" else 2
    contend = 0
    if spare:
        g[3] = ({"op": I.OP_LEVEL, "mod": 0, "delay": 0}, g[3][1])
    if cond == "arm_capture_empty":
        g[3] = ({"op": I.OP_LEVEL, "mod": 0, "delay": 0}, g[3][1])
    elif cond == "plain_edge_arm":
        g[0] = (dict(g[0][0], mod=I.ARM_MOD_LEVEL2), g[0][1])
    elif cond == "pc1_plain_edge_arm":
        g[1] = (dict(g[1][0], mod=I.ARM_MOD_LEVEL2), g[1][1])
    elif cond == "pc1_not_npf":
        g[1] = ({"op": I.OP_LOOP, "mod": 0, "delay": 0}, g[1][1])
    elif cond == "d_ge_min":
        gaps[1] = [dmin - 1]
    elif cond == "wait_in_margin":
        contend = max(1, BB.slot_margin(g, I, gaps, 0, w, rule, k) + 1)
    return g, gaps, contend, w


def _ft_late_case(I, k):
    """(g, PC+1): an FT ARM (T 40) at lane offset slot_depth, past the primed prefix: plain 0 ->
    1 -> ARM 2 -> PC+1 3 (timeout) / PC+2 4 (edge) -> 5 -> 0 (S3, Wilson 11-25)"""
    d = k["slot_depth"]
    ft = {"op": I.OP_ARM, "mod": I.ARM_MOD_FT, "delay": 40}
    plain = {"op": I.OP_LEVEL, "mod": 0, "delay": 0}
    g = {j: (plain, [j + 1]) for j in range(d)}
    g[d] = (ft, [d + 1, d + 2])
    g[d + 1] = (plain, [d + 3])
    g[d + 2] = (plain, [d + 3])
    g[d + 3] = (plain, [0])
    return g, d + 1


def _run_thm_problems(BB, PC, I, rules, run):
    """check 13 (step 3, Wilson 11-19): each proved rule names its run-level theorem; the run
    theorem is at the Lean gate and its PREMISES applies-classes equal the rule's conditions,
    both ways; each condition is tested in slot_ready -- with it broken the word is not ready,
    with its COND_OFF switch also set it is (an IMPLIED pair is met by another condition); each
    bridge lemma is at the Lean gate."""
    import gate_lean_build as LB
    k = PC.load()
    probs, n = [], 0
    for rid, r in sorted(rules.items()):
        rt = run.get(rid)
        if r.get("status") == "proved" and rt is None:
            probs.append("%s: proved, no run theorem" % rid)
        if rt is None or rt.get("run_status") != "proved":
            continue
        thm = rt["run_thm"]
        if thm not in LB.KEY or thm not in LB.PREMISES:
            probs.append("%s: run theorem %s not at the Lean gate" % (rid, thm))
            continue
        lean = set(LB.PREMISES[thm]["applies"])
        mine = set(rt["applies"])
        probs += ["%s: %s premise class %s not tested in slot_ready" % (rid, thm, c)
                  for c in sorted(lean - mine)]
        probs += ["%s: condition %s is no premise class of %s" % (rid, c, thm)
                  for c in sorted(mine - lean)]
        saved = set(BB.COND_OFF)
        try:
            g, gaps, cw, w = _cond_case(BB, I, k, rid, None)
            # the word under this rule from its ARM (word 0, or word 3 for ft_edge: beyond the
            # primed prefix, Wilson 11-24)
            if not any(ww == w and rr == rid
                       for _a, ww, rr in BB.slot_ready_tagged(g, I, 2, gaps, k)) or \
                    w not in BB.slot_ready(g, I, 2, gaps, k, contend=cw):
                probs.append("%s: word %d not ready with every condition met" % (rid, w))
            for c in sorted(mine):
                n += 1
                if c == "timeout_room":
                    # the timeout's room is checked in the certificate loop (slot_timeout_drop),
                    # not slot_ready: at T = FILL - 1 (L 0, free port) the word is dropped; with
                    # the condition's switch set it is kept
                    gT, _gp, _cw, wT = _cond_case(BB, I, k, rid, None)
                    gT = dict(gT)
                    gT[0] = (dict(gT[0][0], delay=k["p1b2_fill_scan"] - 1), gT[0][1])
                    broken = wT not in BB.slot_timeout_drop(gT, I, {wT}, {0: 0}, k)
                    BB.COND_OFF = saved | {c}
                    off = wT not in BB.slot_timeout_drop(gT, I, {wT}, {0: 0}, k)
                    BB.COND_OFF = set(saved)
                    if broken or not off:
                        probs.append("%s: condition %s not enforced (broken %s, switch off %s)"
                                     % (rid, c, "KEPT" if broken else "dropped",
                                        "kept" if off else "DROPPED"))
                    continue
                if c == "req_before_wb":
                    # S3 (Wilson 11-25): the FT ARM past the primed prefix (offset slot_depth):
                    # its PC+1 is never under ft_timeout (hq2 / hold2 can fail there: the no-swap
                    # writeback may land before PC+1's request) -- it is ft_timeout_rr's; with the
                    # condition's switch set it falls back under ft_timeout. The all-met case
                    # above (ARM at offset 0) keeps it under ft_timeout
                    gR, wR = _ft_late_case(I, k)
                    gpR = {j: [5] for j in gR}

                    def _under_tmo():
                        return any(ww == wR and r2 == "ft_timeout"
                                   for _a, ww, r2 in BB.slot_ready_tagged(gR, I, 2, gpR, k))
                    broken = _under_tmo()
                    BB.COND_OFF = saved | {c}
                    off = _under_tmo()
                    BB.COND_OFF = set(saved)
                    if broken or not off:
                        probs.append("%s: condition %s not enforced (broken %s, switch off %s)"
                                     % (rid, c, "UNDER ft_timeout" if broken else "split",
                                        "under ft_timeout" if off else "NOT"))
                    continue
                if c == "rr_room":
                    # S3 (Wilson 11-29): T >= Rr + RR_ROOM + B. The planted FT ARM past the
                    # primed prefix (Rr 0, B 0): kept at T 40 and at the bound T = RR_ROOM,
                    # dropped one below; with the condition's switch set it is kept there too
                    gR, wR = _ft_late_case(I, k)
                    aR = k["slot_depth"]

                    def _kept(T):
                        gT = dict(gR)
                        gT[aR] = (dict(gT[aR][0], delay=T), gT[aR][1])
                        return wR not in BB.slot_timeout_drop(gT, I, {wR}, {}, k, rr={aR: 0},
                                                               charge=0)
                    good = _kept(40) and _kept(BB.RR_ROOM)
                    broken = _kept(BB.RR_ROOM - 1)
                    BB.COND_OFF = saved | {c}
                    off = _kept(BB.RR_ROOM - 1)
                    BB.COND_OFF = set(saved)
                    if not good or broken or not off:
                        probs.append("%s: condition %s not enforced (at the bound %s, one below "
                                     "%s, switch off %s)" % (rid, c, "kept" if good else "DROPPED",
                                                             "KEPT" if broken else "dropped",
                                                             "kept" if off else "DROPPED"))
                    continue
                if c == "ft_window":
                    # K6P (12-06): the FT words of lane 0 (this rule's case) beside a lane 1 that
                    # carries a plain ARM (it can be armed plain inside the window): dropped;
                    # beside a lane 1 with no ARM: kept; with the switch set: kept
                    g0, gp0, _cw0, w0 = _cond_case(BB, I, k, rid, None)
                    lvl = {"op": I.OP_LEVEL, "mod": 0, "delay": 0}
                    parm = {"op": I.OP_ARM, "mod": 0, "delay": 0}

                    def _dropped(z1):
                        gw = {0: (g0, None, gp0), 1: (z1, None, {0: [5], 1: [5]})}
                        return w0 in BB.ft_window_drop(gw, I).get(0, set())
                    quiet = not _dropped({0: (lvl, [1]), 1: (lvl, [0])})
                    broken = not _dropped({0: (parm, [1]), 1: (lvl, [0])})
                    # ... the rule's own FT ARM made HALF (POS-4, ready_ft_edge_tagP6H): KEPT;
                    # another lane's HALF FT ARM (its edge rebases inside the window): dropped
                    aH = [a for a in g0 if g0[a][0]["op"] == I.OP_ARM][0]
                    gH = dict(g0)
                    gH[aH] = (dict(g0[aH][0], count=I.ARM_CNT_HALF), g0[aH][1])
                    gwH = {0: (gH, None, gp0), 1: ({0: (lvl, [1]), 1: (lvl, [0])}, None, {})}
                    quiet = quiet and w0 not in BB.ft_window_drop(gwH, I).get(0, set())
                    hft = {"op": I.OP_ARM, "mod": I.ARM_MOD_FT, "delay": 40,
                           "count": I.ARM_CNT_HALF}
                    broken = broken or not _dropped({0: (hft, [1]), 1: (lvl, [0])})
                    BB.COND_OFF = saved | {c}
                    off = (not _dropped({0: (parm, [1]), 1: (lvl, [0])})
                           and not _dropped({0: (hft, [1]), 1: (lvl, [0])}))
                    BB.COND_OFF = set(saved)
                    if not quiet or broken or not off:
                        probs.append("%s: condition %s not enforced (no other ARM %s, a plain "
                                     "ARM beside %s, switch off %s)"
                                     % (rid, c, "kept" if quiet else "DROPPED",
                                        "KEPT" if broken else "dropped",
                                        "kept" if off else "DROPPED"))
                    continue
                if (rid, c) in BB.IMPLIED:
                    if I.OP_ARM in I.BRANCH_OPS:
                        probs.append("%s: %s not implied (OP_ARM is no-prefetch)" % (rid, c))
                    continue
                g, gaps, cw, w = _cond_case(BB, I, k, rid, c)
                # ready UNDER THIS RULE: a spare-possible word may be ready through its
                # spare-capture rule, which is not this rule's condition holding
                def _ready_by(rule_id):
                    return ((0, w, rule_id) in BB.slot_ready_tagged(g, I, 2, gaps, k)
                            and w in BB.slot_ready(g, I, 2, gaps, k, contend=cw))
                broken = _ready_by(rid)
                BB.COND_OFF = saved | {c}
                off = _ready_by(rid)
                BB.COND_OFF = set(saved)
                if broken or not off:
                    probs.append("%s: condition %s not enforced (broken %s, switch off %s)"
                                 % (rid, c, "READY" if broken else "refused",
                                    "ready" if off else "REFUSED"))
        finally:
            BB.COND_OFF = saved
    for c, lem in sorted(BB.BRIDGES.items()):
        if lem not in LB.KEY:
            probs.append("bridge %s -> %s not at the Lean gate" % (c, lem))
    return probs, n


def _ft_slot_image(I, T, d1=80, lead=0):
    """lane 0: ARM(fall, timeout T, FALLTHROUGH) -> REARM (timeout path, PC+1) -> LEVEL 1 (edge
    path, PC+2) -> LEVEL 0 -> REARM; the other lanes idle (run_arm2.ft_race_image's shape at
    spacing d1). The header goes through pe_isa.d_fields, the encoder the real images use
    (Wilson 11-17: a check never tests a packing the images do not have). `lead` LEVEL words
    before the ARM: lead >= slot_depth puts it beyond the primed prefix (the edge-first order,
    Wilson 11-24; at lead 0 the ARM is captured at start-up, ft_edge_startup)"""
    l0 = I.ACT_BASE
    prog = [I.act(I.OP_LEVEL, I.UO0, 0, d1) for _ in range(lead)]
    prog += [I.act_arm(1, 0, T, ft=True), I.act(I.OP_REARM, 0, 1, d1),
            I.act(I.OP_LEVEL, I.UO0, 1, d1), I.act(I.OP_LEVEL, I.UO0, 0, d1),
            I.act(I.OP_REARM, 0, 1, d1)]
    lp = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    headers = [I.hdr(I.UO0, I.UO0, 1, d1, 0, *I.d_fields(d1), l0)]
    for j in range(1, I.N_LANES):
        headers.append(I.hdr(j + 1, j + 1, 0, 500, 0, 200, 240, lp))
    return I.join_image(headers, prog)


#: check 10's end-to-end image (Wilson 11-17): certifies under proved rules only (sweep 11-17:
#: spacing 60 / 80, T >= 35 at B 4 before ft_edge was proved; B 0 after; B 4 again since 11-24:
#: its ARM is word 0, captured at start-up, so its edge word is ft_edge_startup -- owed -- and the
#: refetch is charged; the same image with the ARM beyond the primed prefix (lead 3) is B 0)
TIMEOUT_E2E = (35, 60)


def check_slot_timeout(BB, PC, I):
    """check 10 (Wilson 11-17 ruling, direct readiness): a FALLTHROUGH ARM's timeout word (PC+1)
    is ready only while Buf.p1b2_margin_timeout_scan's premise P1B2_FILL_SCAN + L <= T holds.
    The rule is tested directly, L passed in: for L = 0 and L = 5 the word is in slot_ready and
    the rule drops it at T = FILL + L - 1, keeps it at T = FILL + L (two Ls: the rule reads L,
    not FILL alone). End to end: the image at spacing 60, T 35 certifies and the certificate
    loop called the rule (image_budget's trace, timeout_rule_calls)"""
    import lane_cert as LC
    k = PC.load()
    fill = k["p1b2_fill_scan"]
    prem = LC.premises(k)
    res, bad = {}, []
    for L in (0, 5):
        for T in (fill + L - 1, fill + L):
            g, _p, gaps = LC.build(_ft_slot_image(I, T, d1=60), 0, prem, I)
            fts = LC.ft_paths(g, I)
            if len(fts) != 1:
                bad.append("T %d: %d FALLTHROUGH ARMs (want 1)" % (T, len(fts)))
                continue
            (a, (c1, _c2)), = fts.items()
            # the premise rule as it will apply once ft_timeout is proved (owed let through)
            ready = BB.slot_ready(g, I, 2, gaps, k, statuses=("proved", "owed"))
            if c1 not in ready:
                bad.append("L %d T %d: timeout word %d not in slot_ready before the rule"
                           % (L, T, c1))
                continue
            res[(L, T)] = c1 not in BB.slot_timeout_drop(g, I, ready, {a: L}, k)
            # the certificate's ready set holds it only while ft_timeout is proved (Wilson
            # 11-19: owed until the K6 order theorem)
            cert_ready = BB.slot_ready(g, I, 2, gaps, k)
            if (c1 in cert_ready) != (BB.READY_RULES["ft_timeout"]["status"] == "proved"):
                bad.append("L %d T %d: timeout word %s the certificate's ready set with "
                           "ft_timeout %s" % (L, T, "in" if c1 in cert_ready else "not in",
                                              BB.READY_RULES["ft_timeout"]["status"]))
    saved = BB.SLOT
    BB.SLOT = 2
    try:
        T, d1 = TIMEOUT_E2E
        r = BB.image_budget(_ft_slot_image(I, T, d1=d1))
    finally:
        BB.SLOT = saved
    calls = r.get("timeout_rule_calls", 0)
    ok = (fill == 9 and not bad and not res[(0, fill - 1)] and res[(0, fill)]
          and not res[(5, fill + 4)] and res[(5, fill + 5)]
          and r["B"] is not None and calls > 0)
    if bad:
        return False, "; ".join(bad[:3])
    return ok, ("FALLTHROUGH timeout word (FILL %d): L 0: T %d %s, T %d %s; L 5: T %d %s, T %d %s; "
                "end to end spacing %d T %d: %s, rule called %d time(s)"
                % (fill, fill - 1, "dropped" if not res[(0, fill - 1)] else "READY",
                   fill, "kept" if res[(0, fill)] else "DROPPED",
                   fill + 4, "dropped" if not res[(5, fill + 4)] else "READY",
                   fill + 5, "kept" if res[(5, fill + 5)] else "DROPPED",
                   d1, T, "B %s" % r["B"] if r["B"] is not None else
                   "NO CERTIFICATE (%s)" % r["reason"][:80], calls))


def check_contracts():
    """check 21: the run-level contract list (rtl_contracts, Wilson 11-19): theorem -> contract
    premise -> RTL contract -> must-fire, with no link missing"""
    import gate_lean_build as GL
    import rtl_contracts as RC
    probs = RC.problems(GL.PREMISES) + RC.composition_problems(GL.KEY)
    used, n, present, owed, unused = RC.summary(GL.PREMISES)
    if probs:
        return False, "; ".join(probs[:3])
    comp = ["%s %s (%d/%d steps proved)"
            % (m, v["status"], sum(s["status"] == "proved" for s in v["steps"]), len(v["steps"]))
            for m, v in sorted(RC.COMPOSITION.items())]
    return True, ("%d contract premises (%s) -> %d RTL contracts; must-fires %d present, %d %s%s; "
                  "%s"
                  % (len(used), ", ".join(used), n, present, owed, RC.OWED,
                     ("; used by no listed theorem yet: %s" % ", ".join(unused)) if unused else "",
                     "; ".join(comp)))


def check_budget():
    import gen_branch_budget as GB
    cur = GB.current()
    probs = GB.stale(GB.load(), cur)
    cert = sum(1 for v in cur.values() if v["B"] is not None)
    return not probs, ("%d image(s): %d certified, %d A2-UNCERTIFIED; record %s%s"
                       % (len(cur), cert, len(cur) - cert, "current" if not probs else "STALE",
                          "" if not probs else " (" + "; ".join(probs[:3]) + ")")), cur


# ---- checks 28-30 (DEF-16, agent 1 12-06): the v2 receive and window words, priced ------------
#: the planted images' bus: 500 kbit/s at 60 MHz (d = 120), the ruled envelope (Wilson 12-01:
#: 500 k up to 40 m alone); 25 ns asymmetry and 255 ns transceivers as PRICING sections 1-2
V2_D, V2_SRC = 120, ("datasheet", "PLANTED-BY-GATE")


def _v2_image(I, prog, lane, pin, t):
    """`prog` on `lane` from word 0, every other lane parked on a chaining REARM after it"""
    l0 = I.ACT_BASE
    lp = l0 + len(prog) * I.ACT_BYTES
    prog = list(prog) + [I.act(I.OP_REARM, 0, 0, 500)]
    headers, park = [], 4
    for n in range(I.N_LANES):
        if n == lane:
            headers.append(I.hdr(pin, I.PIN_NONE, 1, t, 0, 24, 36, l0))
        else:
            headers.append(I.hdr(park, park, 0, 500, 0, 200, 240, lp))
            park = park + 1 if park < 7 else 4
    return I.join_image(headers, prog)


def _rec_image(I, d, can=False, lane=2):
    """a recovered (NRZ) receive on REC lane `lane`, or CAN mode on CAN_LANE: SOF ARM + 2 bytes"""
    p = 3
    lane = I.CAN_LANE if can else lane
    rx = I.act_shiftin_can(p, d, 8) if can else I.act_shiftin_rec(p, d, 8)
    return _v2_image(I, [I.act_arm(p, 0, 0, half=True), rx, rx,
                         I.act(I.OP_REARM, 0, 1, 12)], lane, p, d)


def _ack_image(I, d=V2_D, off=None, eps=None):
    """CAN_LANE: SOF ARM, the CRC's 15 bits (8 + 7), BRANCH_BIT CRC15_OK -> the ACK LEVEL
    (dominant for d, then recessive). The branch's W = ceil(d/2) + off; off defaults to ceil(e)
    at `eps` (form A: released e after the slot estimate)."""
    import math
    import lane_cert as LC
    from fractions import Fraction
    p, tx = 3, 2
    if off is None:
        e = (LC.SYNC_MAX - LC.SYNC_MIN) + LC.CAN_ACK_RUN * d * Fraction(eps)
        off = math.ceil(e)
    W = (d - d // 2) + off
    prog = [I.act_arm(p, 0, 0, half=True), I.act_shiftin_can(p, d, 8), I.act_shiftin_can(p, d, 7),
            I.act_branch_bit(I.VPIN_CRC_OK, 1, 5, W), I.act(I.OP_REARM, 0, 1, 12),
            I.act(I.OP_LEVEL, tx, 0, d), I.act(I.OP_LEVEL, tx, 1, d), I.act(I.OP_REARM, 0, 1, 12)]
    return _v2_image(I, prog, I.CAN_LANE, p, d)


def _crc_owner_image(I, before=False, d=V2_D):
    """CAN_LANE as the CRC OWNER (no CAN-mode receive, as pe_isa.crc_problems requires): CRC-8
    configured and STARTed, then a BRANCH_BIT on VPIN 13 -- the unit's CRC_OK, not CRC15 --
    to a LEVEL pair. `before`: the branch placed ahead of the START (it then reads CRC15 on
    the first pass, so the owner rule must not exempt it)."""
    p, tx = 3, 2
    cfg = I.act_crc_config(0x07, 8, False, False, False, 40)
    br = I.act_branch_bit(I.VPIN_CRC_OK, 1, 5, 40)
    head = [br] + cfg if before else cfg + [br]
    prog = head + [I.act(I.OP_REARM, 0, 1, 12), I.act(I.OP_LEVEL, tx, 0, d),
                   I.act(I.OP_LEVEL, tx, 1, d), I.act(I.OP_REARM, 0, 1, 12)]
    return _v2_image(I, prog, I.CAN_LANE, p, d)


def _rx_decl(lane, eps, N=10, asym_ns=25):
    return {"rx": {lane: {"N": N, "asym_ns": asym_ns, "eps": eps, "source": V2_SRC}}}


def check_v2_rx(LC, I):
    """check 28 (DEF-16): the recovered receive (NRZ, REC_LANES) and CAN mode priced per word --
    eps_max = H / (N d) (NRZ), min(SJW, H) / (10 d) (CAN, SJW = min(d/4 ruled, the RTL's
    CAN_SJW)); d >= rec_d_min (reanFloor d >= D*). The formulas reproduce PRICING's tables (the
    ruled numbers), and the clean planted images certify. -> (ok, msg, kills)"""
    from fractions import Fraction as Fr
    probs, kills = [], []
    # the ruled tables (docs/PRICING_CLKREC_CANACK.md section 1), recomputed by the certificate
    tab = {(120, 10): "4.62", (60, 7): "6.07", (480, 5): "9.81"}
    for (d, N), want in tab.items():
        got = "%.2f" % (100 * float(LC.rec_eps_max(d, N, 25)))
        if got != want:
            probs.append("NRZ eps_max d %d N %d = %s %%, PRICING says %s" % (d, N, got, want))
    for d in (480, 120, 60):
        if "%.2f" % (100 * float(LC.can_eps_max(d, d // 4))) != "2.50":
            probs.append("CAN eps_max at SJW d/4, d %d != 2.50 %%" % d)
    if LC.rec_d_min() != 34:
        probs.append("rec_d_min %d, PRICING says 34" % LC.rec_d_min())
    emax_nrz = LC.rec_eps_max(V2_D, 10, 25)
    emax_can = LC.can_eps_max(V2_D, LC.can_sjw(V2_D))
    ok_img = {"NRZ": (_rec_image(I, V2_D), _rx_decl(2, Fr(4, 100))),
              "CAN": (_rec_image(I, V2_D, can=True), _rx_decl(I.CAN_LANE, Fr(5, 1000)))}
    for kind, (img, decl) in ok_img.items():
        r = LC.v2_problems(img, decl)
        if r:
            probs.append("clean %s image refused: %s" % (kind, r))
    kills.append(("M_LC_REC_CLEAN_PASS", not LC.v2_problems(*ok_img["NRZ"]) and
                  not LC.v2_problems(*ok_img["CAN"]),
                  "clean NRZ (eps 4 %% <= %.2f %%) and CAN (0.5 %% <= %.2f %%) images certified"
                  % (100 * float(emax_nrz), 100 * float(emax_can))))
    planted = {
        "M_LC_REC_D33": (_rec_image(I, 33), _rx_decl(2, Fr(1, 1000)), "d = 33 < 34",
                         "REC_DMIN_MUT"),
        "M_LC_REC_EPS_OVER": (_rec_image(I, V2_D), _rx_decl(2, Fr(5, 100)), "NRZ receive "
                              "declares eps", "REC_EPS_MUT"),
        "M_LC_CAN_EPS_OVER": (_rec_image(I, V2_D, can=True),
                              _rx_decl(I.CAN_LANE, emax_can + Fr(1, 10000)), "CAN receive "
                              "declares eps", "REC_EPS_MUT"),
        "M_LC_REC_UNDECLARED": (_rec_image(I, V2_D), {}, "no declared bus premise", None),
    }
    for name, (img, decl, why, mut) in planted.items():
        r = LC.v2_problems(img, decl)
        hit = any(why in x for x in r)
        if mut:                        # the refusal itself is what catches it
            setattr(LC, mut, True)
            try:
                hit = hit and not any(why in x for x in LC.v2_problems(img, decl))
            finally:
                setattr(LC, mut, False)
        kills.append((name, hit, "planted %s refused (%s)" % (name[5:].lower(), why)))
    # d = 34: the boundary is not refused for D*
    kills.append(("M_LC_REC_D34_PASS",
                  not LC.v2_problems(_rec_image(I, 34), _rx_decl(2, Fr(1, 1000))),
                  "d = 34 (reanFloor 20 = D*) certified"))
    # full_report carries the refusal (fail closed in every caller)
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        fr = LC.full_report(_rec_image(I, 33), "planted d33", _rx_decl(2, Fr(1, 1000)))
    if not any(f[0] == "V2" and "d = 33" in f[1] for f in fr):
        probs.append("full_report does not carry the d = 33 refusal")
    ok = not probs
    return ok, ("tables as PRICING, rec_d_min 34; at d %d: NRZ eps_max %.2f %% (N 10), CAN "
                "%.2f %% (SJW %d = min(d/4, RTL CAN_SJW %s))"
                % (V2_D, 100 * float(emax_nrz), 100 * float(emax_can), LC.can_sjw(V2_D),
                   LC._rtl_param("CAN_SJW")) if ok else "; ".join(probs)), kills


def check_v2_ack(LC, I):
    """check 29 (DEF-16): the CAN ACK reflex, form A, on a planted image at the ruled envelope
    (500 k, 40 m, alone): certified; the longest bus form A allows certified at its boundary,
    1 m more refused; a release before slot + e refused. -> (ok, msg, kills)"""
    from fractions import Fraction as Fr
    probs, kills = [], []
    k = LC.PC.load()
    for (L, sp), want in {(14, Fr(3, 4)): 48, (14, Fr(7, 8)): 73, (24, Fr(3, 4)): 32,
                          (24, Fr(7, 8)): 57}.items():
        got = LC.can_ack_max_len(V2_D, Fr(5, 1000), L, sp, 255)
        if got != want:
            probs.append("ACK max bus L %d sp %s = %d m, PRICING says %d" % (L, sp, got, want))
    eps = Fr(5, 1000)
    img = _ack_image(I, eps=eps)

    def decl(m, e=eps):
        return dict(_rx_decl(I.CAN_LANE, e),
                    can_ack={"sp": Fr(3, 4), "t_loop_ns": 255, "len_m": m, "source": V2_SRC})
    r40 = LC.v2_problems(img, decl(40))
    last = LC.can_ack_problems.last[0] if LC.can_ack_problems.last else {}
    mx = last.get("max_len")
    if r40:
        probs.append("the ruled envelope (500 k, 40 m) refused: %s" % r40)
    if last.get("L") != k["R_base"]:
        probs.append("ACK L %s, want R_base %d (no USB co-resident)" % (last.get("L"), k["R_base"]))
    kills.append(("M_LC_CANACK_CLEAN_PASS", not r40, "500 k / 40 m (the ruled envelope) certified"))
    if mx is None or mx < 0:
        probs.append("no bus length certifies")
        mx = 0
    kills.append(("M_LC_CANACK_EDGE_PASS", not LC.v2_problems(img, decl(mx)),
                  "the longest bus form A allows (%d m) certified" % mx))
    rr = LC.v2_problems(img, decl(mx + 1))
    LC.CAN_ACK_MUT = True
    try:
        rm = LC.v2_problems(img, decl(mx + 1))
    finally:
        LC.CAN_ACK_MUT = False
    kills.append(("M_LC_CANACK_LEN_1M", any("misses form A" in x for x in rr) and not rm,
                  "a bus 1 m longer (%d m) refused" % (mx + 1)))
    e = (LC.SYNC_MAX - LC.SYNC_MIN) + LC.CAN_ACK_RUN * V2_D * eps
    early = _ack_image(I, off=int(e))           # one below ceil(e): could drive before the slot
    kills.append(("M_LC_CANACK_EARLY", any("before the slot" in x
                                           for x in LC.v2_problems(early, decl(10))),
                  "an ACK released %d < e %.2f after the slot estimate refused" % (int(e), float(e))))
    kills.append(("M_LC_CANACK_UNDECLARED",
                  any("no declared bus premise" in x
                      for x in LC.v2_problems(img, _rx_decl(I.CAN_LANE, eps))),
                  "a CAN ACK with no declared bus refused"))
    # THE CRC OWNER RULE (Nathan 12-07, lane_cert.crc_owned_words): on a CAN_LANE that owns the
    # CRC unit, a VPIN 13 branch after the START reads the unit's CRC_OK -- not an ACK
    own = _crc_owner_image(I)
    ro = LC.v2_problems(own, {})
    owned = list(LC.can_ack_problems.crc_unit)
    kills.append(("M_LC_CANACK_OWNER_PASS", not ro and 3 in owned,
                  "a VPIN 13 branch after a CAN_LANE CRC START certified as the unit's verdict "
                  "(owned words %s)" % owned))
    LC.CAN_ACK_OWNER_MUT = True
    try:
        rmo = LC.v2_problems(own, {})
    finally:
        LC.CAN_ACK_OWNER_MUT = False
    kills.append(("M_LC_CANACK_OWNER_OFF", any("CRC15_OK branch" in x for x in rmo),
                  "the owner rule off: the same branch read as CRC15 and refused"))
    pre = LC.v2_problems(_crc_owner_image(I, before=True), {})
    kills.append(("M_LC_CANACK_OWNER_PRESTART", any("CRC15_OK branch not directly after" in x
                                                    for x in pre),
                  "a VPIN 13 branch ahead of the START (CRC15 on its first pass) still refused"))
    ok = not probs
    return ok, ("form A at 500 k, eps 0.5 %%, sp 0.75, L %s: e %.2f, release + %s, certifies "
                "<= %d m (PRICING 48); 40 m certified" % (last.get("L"), float(e), last.get("off"),
                                                          mx) if ok else "; ".join(probs)), kills


def check_v2_window(LC, I):
    """check 30 (DEF-16): the window counter's verdict bounds (PRICING section 5). Every B delay
    test/run_window.py simulates (early / inside / late, each prescale, its own images) lands in
    the region the certificate states for it -- the simulated verdicts are the derived ones.
    Planted: a declared accept one cycle wider than the certain hits, an EARLY claim on edges
    before WIN's writeback (A placed before WIN), and a window that can close before its ARM is
    armed -- each refused; the clean and the exact-boundary declarations certify."""
    import run_window as RW
    probs, kills = [], []
    for ps in (1, 16, 256, 4096):
        img = RW.image(ps)
        LC.win_problems(img, {})
        st = list(LC.win_problems.last.values())
        if len(st) != 1:
            probs.append("x%d: %d windowed ARMs priced, want 1" % (ps, len(st)))
            continue
        st = st[0]
        e, n, l_ = RW.DLY[ps]
        if not (st["early"][0] <= e <= st["early"][1] and st["accept"][0] <= n <= st["accept"][1]
                and l_ >= st["late"] and st["ok"]):
            probs.append("x%d: run_window's B delays %s outside the stated regions early %s "
                         "accept %s late >= %d" % (ps, RW.DLY[ps], st["early"], st["accept"],
                                                   st["late"]))
    wf = RW.image(1, win_first=True)            # WIN, A, ARM (the placement that sees [A, ...])
    LC.win_problems(wf, {})
    w, st = next(iter(LC.win_problems.last.items()))
    acc, ear, lat = st["accept"], st["early"], st["late"]

    def d_(a0, a1, e, l_, anchor="A"):
        return {"win": {w: {"anchor": anchor, "accept": (a0, a1), "early_before": e,
                            "late_after": l_}}}
    clean = LC.win_problems(wf, d_(acc[0] + 9, acc[1] - 15, ear[1] - 5, lat + 9))
    kills.append(("M_LC_WIN_CLEAN_PASS", not clean, "a declared window inside the stated bounds "
                  "certified"))
    kills.append(("M_LC_WIN_EDGE_PASS", not LC.win_problems(wf, d_(acc[0], acc[1], ear[1] + 1, lat)),
                  "the exact stated bounds (accept %s, EARLY [0, %d], LATE >= %d) certified"
                  % (acc, ear[1], lat)))
    wide = LC.win_problems(wf, d_(acc[0] - 1, acc[1], 0, lat))
    LC.WIN_MUT = True
    try:
        wide_m = LC.win_problems(wf, d_(acc[0] - 1, acc[1], 0, lat))
    finally:
        LC.WIN_MUT = False
    kills.append(("M_LC_WIN_ACCEPT_WIDE", any("not inside the window's certain hits" in x
                                              for x in wide) and not wide_m,
                  "a declared accept from %d (one below the certain hits) refused" % (acc[0] - 1)))
    af = RW.image(1)                            # A, WIN, ARM: [A, WIN's writeback] unseen
    LC.win_problems(af, {})
    wa = next(iter(LC.win_problems.last))
    una = LC.win_problems(af, {"win": {wa: {"anchor": "A", "accept": (150, 250),
                                            "early_before": 20, "late_after": 400}}})
    kills.append(("M_LC_WIN_EARLY_UNSEEN", any("unseen" in x for x in una),
                  "an EARLY claim on edges before WIN's writeback (A before WIN) refused"))
    short = RW.image(1, win_first=True, win=(1, 2))
    sh = LC.win_problems(short, {"win": {w: {"anchor": "WIN", "accept": (1, 1)}}})
    kills.append(("M_LC_WIN_ARMED_LATE", any("after the window can close" in x for x in sh),
                  "a window (lo 1, hi 2 ticks) that can close before its ARM is armed refused"))
    kills.append(("M_LC_WIN_UNDECLARED", any("no declared window" in x
                                             for x in LC.win_problems(wf, {})),
                  "a windowed ARM with no declared window refused"))
    ok = not probs
    return ok, ("run_window's B delays in the stated regions at x1/x16/x256/x4096; WIN, A, ARM "
                "x1 (lo 100, hi 300): accept %s, EARLY [0, %d], LATE >= %d after A, blind %s"
                % (acc, ear[1], lat, st["blind"]) if ok else "; ".join(probs)), kills


def main():
    img_dir = sys.argv[1] if len(sys.argv) > 1 else None
    LC, PC, V = _setup(img_dir)
    I = LC._isa()
    print("gate_lane_cert: image module %s" % V.__file__)
    ok1, msg1 = check_spacing(PC, I)
    print("  check 1 %s  %s" % ("GREEN" if ok1 else "RED", msg1))
    fails, out = run_cert(LC, V.image())
    print("  check 2 %s  %s" % ("GREEN" if not fails else "RED",
                               "lane_cert PASS" if not fails else "%d failure(s): %s"
                               % (len(fails), sorted({f[1] for f in fails}))))
    ok3, msg3 = check_ft(LC, V, I)
    print("  check 3 %s  %s" % ("GREEN" if ok3 else "RED", msg3))
    ok4, msg4 = check_coresident(PC, V, I)
    print("  check 4 %s  %s" % ("GREEN" if ok4 else "RED", msg4))
    ok5, msg5, cur5 = check_budget()
    print("  check 5 %s  %s" % ("GREEN" if ok5 else "RED", msg5))
    kills = []
    # THE ARMING PREMISE at its boundary (Wilson 11-14 ruling 1)
    _l0, wb0, dl0, sop0 = arming_case(LC, V, I, 0)
    if wb0 is None:
        kills.append(("M_LC_ARM_EDGE_PASS", False, "no handshake arm_sop found"))
    else:
        n0 = dl0 - wb0
        lp, wbp, _d, _s = arming_case(LC, V, I, n0)
        lf, wbf, _d, _s = arming_case(LC, V, I, n0 + 1)
        lh, wbh, _d, _s = arming_case(LC, V, I, 100)
        print("  arming premise at w%d: armed by EOP + %d, deadline %d (generated); +%d -> %d %s; "
              "+%d -> %d %s; +100 -> %d %s" % (sop0, wb0, dl0, n0, wbp, "late" if lp else "ok",
                                              n0 + 1, wbf, "late" if lf else "ok", wbh,
                                              "late" if lh else "ok"))
        kills.append(("M_LC_ARM_EDGE_PASS", (not lp) and wbp == dl0, "armed exactly at the deadline passes"))
        kills.append(("M_LC_ARM_EDGE_FAIL", lf and wbf == dl0 + 1, "one past the deadline is red"))
        kills.append(("M_LC_ARM_100", lh and wbh == wb0 + 100, "armed at EOP + %d is red" % (wb0 + 100)))
    # M_LC_CERT_STALE: a stored usb_other_R one below the certificate
    orig_load = PC.load
    PC.load = lambda path=PC.PATH: dict(orig_load(path), usb_other_R=orig_load(path)["usb_other_R"] - 1)
    try:
        k4, _m = check_coresident(PC, V, I)
    finally:
        PC.load = orig_load
    kills.append(("M_LC_CERT_STALE", not k4, "a stale certified usb_other_R"))
    # M_LC_BUDGET_STALE: one certified image's recorded B four above its certificate
    import gen_branch_budget as GB
    orig_gl = GB.load
    victim = next((n for n, v in sorted(cur5.items()) if v["B"] is not None), None)

    def bad_load():
        r = orig_gl()
        r = dict(r, images=dict(r["images"]))
        if victim:
            r["images"][victim] = dict(r["images"][victim], B=r["images"][victim]["B"] + 4)
        return r
    GB.load = bad_load
    try:
        k5 = GB.stale(GB.load(), cur5)
    finally:
        GB.load = orig_gl
    kills.append(("M_LC_BUDGET_STALE", bool(victim) and bool(k5), "a stale certified branch budget"))
    # M_LC_NOPIN_ALL: the plain-lane split's classifier off -> every image it moves goes stale
    import branch_budget as BB
    import gen_branch_budget as GB
    rec = GB.load()["images"]
    moved = sorted(n for n, v in rec.items() if v.get("B") is not None and any(
        ln.get("max_late_pin") is not None and ln["max_late_pin"] < ln["max_late"]
        for ln in v["lanes"].values()))
    corpus = dict(GB.corpus())
    BB.NOPIN_MUT = True
    try:
        stale = [n for n in moved if [ln.get("max_late_pin") for _k, ln in sorted(rec[n]["lanes"].items())]
                 != [v.get("max_late_pin") for _k, v in sorted(
                     ((str(l), x) for l, x in BB.image_budget(corpus[n])["lanes"].items()))]]
    finally:
        BB.NOPIN_MUT = False
    print("  plain-lane split (NopSplit): %d image(s) with a lane whose pin-word J is below its "
          "whole-lane J: %s" % (len(moved), ", ".join(moved)))
    kills.append(("M_LC_NOPIN_ALL", bool(moved) and stale == moved,
                  "no-pin words counted: %d / %d moved images stale" % (len(stale), len(moved))))
    # M_LC_ARMGATE_OFF / M_LC_UART_FRAME_SHORT: the arming premise on generic lanes (ArmSplit,
    # branch_budget.arm_gate) -- off, or its frame one bit short (the next start edge one bit
    # earlier: the margin goes negative) -> every image whose pin-word J it lowers goes stale
    # images with a generic lane carrying an arming margin (the USB lane has no max_late_pin)
    gated = sorted(n for n, v in rec.items() if v.get("B") is not None and any(
        "arm_margin" in ln and ln.get("max_late_pin") is not None for ln in v["lanes"].values()))
    pinj = lambda n: [ln.get("max_late_pin") for _k, ln in sorted(rec[n]["lanes"].items())]
    nowj = lambda n: [v.get("max_late_pin") for _k, v in sorted(
        (str(l), x) for l, x in BB.image_budget(corpus[n])["lanes"].items())]
    off = [n for n in gated if pinj(n) != nowj(n)]       # unmutated: the record is current
    # 12-10 (POS-1 item 2): with the branch-1 budget per victim no corpus UART lane has a late
    # ARM word, so the gate has nothing to lower in the record. Its teeth are tested where ARMs
    # ARE late: under the conservative image-wide budget (branch_budget.BR1_SELF_MUT, sound,
    # the pre-12-10 one), gate on vs gate off -- the record's currency stays check 5's.
    BB.BR1_SELF_MUT = True
    try:
        base = {n: nowj(n) for n in gated}
    finally:
        BB.BR1_SELF_MUT = False
    for mname, attr, val in (("M_LC_ARMGATE_OFF", "ARMGATE_MUT", True),
                             ("M_LC_UART_FRAME_SHORT", "UART_FRAME_MUT", 1)):
        old = getattr(BB, attr)
        setattr(BB, attr, val)
        BB.BR1_SELF_MUT = True
        try:
            st = [n for n in gated if base[n] != nowj(n)]
        finally:
            setattr(BB, attr, old)
            BB.BR1_SELF_MUT = False
        print("  arming premise (ArmSplit, generic lanes): %s -> %d image(s) stale: %s"
              % (mname, len(st), ", ".join(st)))
        kills.append((mname, bool(st) and not off, "%s: %d image(s) stale" % (attr, len(st))))
    # the UART arming margin is a REFUSAL (11-15): uart_rx_board with its REARM before the ARM
    # 70 cycles longer -- the ARM armed after the next start edge can be seen -- is uncertified,
    # by name; M_LC_ARMMARGIN_OFF lets it through
    def neg_margin_case():
        img = corpus["uart_rx_board.hex"]
        g, p, _gp = LC.build(img, 0, LC.premises(PC.load()), I)
        arm = next(w for w in g if g[w][0]["op"] == I.OP_ARM)
        out = bytearray(img)
        for q in p[arm]:
            a = I.ACT_BASE + q * I.ACT_BYTES
            x = I._unpack(I.ACT_FIELDS, bytes(out[a:a + I.ACT_BYTES]), I.ACT_BYTES)
            out[a:a + I.ACT_BYTES] = I.act(x["op"], x["pin"], x["level"], x["delay"] + 70,
                                           count=x["count"], q=x["q"], pinb=x["pinb"], mod=x["mod"])
        return BB.image_budget(bytes(out))
    r = neg_margin_case()
    ok6 = r["B"] is None and "arming margin" in r["reason"]
    print("  check 6 %s  UART arming margin refused: uart_rx_board, REARM + 70 -> %s"
          % ("GREEN" if ok6 else "RED  ", r["reason"][:80]))
    BB.ARMMARGIN_MUT = True
    try:
        rm = neg_margin_case()
    finally:
        BB.ARMMARGIN_MUT = False
    kills.append(("M_LC_ARMMARGIN_OFF", not (rm["B"] is None and "arming margin" in rm["reason"]),
                  "refusal off: check 6 fails (B %s)" % rm["B"]))
    # check 7: the USB lane report's failures are a refusal (11-15): usbrx_main arms its SOP ARM
    # at EOP + 311 against TIPD 78 -> uncertified by name; M_LC_USBFAIL_OFF ignores the report
    r7 = BB.image_budget(corpus["usbrx_main.hex"])
    ok7 = r7["B"] is None and "USB lane: lane_cert report fails" in r7["reason"]
    print("  check 7 %s  USB report failures refused: usbrx_main -> %s"
          % ("GREEN" if ok7 else "RED  ", r7["reason"][:80]))
    BB.USBFAIL_MUT = True
    try:
        r7m = BB.image_budget(corpus["usbrx_main.hex"])
    finally:
        BB.USBFAIL_MUT = False
    kills.append(("M_LC_USBFAIL_OFF", r7m["B"] is not None,
                  "report failures ignored: check 7 fails (B %s)" % r7m["B"]))
    # check 8: the 1.6a queue check with the certified lateness in J is part of A2's verdict
    # (Nate 11-16, option 1): branch_cmp_lo's window certificate fails it, so that certificate is
    # refused and the next proved scheme is tried; whatever A2 returns passes 1.6a.
    # M_LC_QUEUE_OFF skips the check -> the window certificate comes back and fails 1.6a.
    q_img = corpus["branch_cmp_lo_image.hex"]
    r8 = BB.image_budget(q_img)
    why8 = None if r8["B"] is None else BB.queue_refusal(q_img, r8["B"], r8["lanes"])
    BB.QUEUE_MUT = True
    try:
        r8m = BB.image_budget(q_img)
    finally:
        BB.QUEUE_MUT = False
    why8m = None if r8m["B"] is None else BB.queue_refusal(q_img, r8m["B"], r8m["lanes"])
    ok8 = why8 is None and why8m is not None
    print("  check 8 %s  1.6a (lateness in J) in A2's verdict: branch_cmp_lo -> B %s, %s"
          % ("GREEN" if ok8 else "RED  ", r8["B"], (r8["reason"] or "")[:60]))
    kills.append(("M_LC_QUEUE_OFF", why8m is not None,
                  "1.6a check off: B %s fails it: %s" % (r8m["B"], (why8m or "")[:60])))
    # check 31: the SDA hold, unconditional (Nathan 12-27; branch_budget.HOLD_THMS). ckod lane 0
    # (open-drain, real clock, a clocked SHIFT at d = 40, margin +1 in the record) with its
    # SHIFT's delay lowered by n: n = 1 puts the gap exactly at Rr + 2 + HS (margin 0, the clean
    # twin: certified, hold_margin 0); n = 2 is one cycle short (refused by name). No lane of
    # either is late, so 1.6a's W1 term never runs: the rule alone must catch it. And every
    # record image the rule refuses names it.
    def hold_case(n):
        img = corpus["ckod_image.hex"]
        g, _p, _gp = LC.build(img, 0, LC.premises(PC.load()), I)
        w = next(w for w in sorted(g) if g[w][0]["op"] == I.OP_SHIFT)
        out = bytearray(img)
        a = I.ACT_BASE + w * I.ACT_BYTES
        x = I._unpack(I.ACT_FIELDS, bytes(out[a:a + I.ACT_BYTES]), I.ACT_BYTES)
        out[a:a + I.ACT_BYTES] = I.act(x["op"], x["pin"], x["level"], x["delay"] - n,
                                       count=x["count"], q=x["q"], pinb=x["pinb"], mod=x["mod"])
        return BB.image_budget(bytes(out))
    rt, rs = hold_case(1), hold_case(2)
    twin_ok = (rt["B"] is not None and not any(v.get("max_late") for v in rt["lanes"].values())
               and rt["lanes"][0].get("hold_margin") == 0)
    short_ok = rs["B"] is None and (rs["reason"] or "").startswith(BB.HOLD_FAIL)
    held = sorted(n for n, v in rec.items() if (v.get("reason") or "").startswith(BB.HOLD_FAIL))
    named = held == ["ckhold_over_image.hex", "half_image.hex"] and (
        rec.get("ckdense_image.hex", {}).get("B") is None
        and BB.HOLD_FAIL in (rec["ckdense_image.hex"].get("reason") or ""))
    # a word the RTL refuses (ck_refuse: ckdegen's clocked SHIFTIN with no bits, ckdegen2's
    # clocked SHIFT whose count wraps) halts the engine before it drives: it loads no hold, so
    # those two images keep their certificate; with the refusal ignored they leave it
    degen = ("ckdegen_image.hex", "ckdegen2_image.hex")
    degen_ok = all(rec.get(n, {}).get("B") is not None for n in degen)
    ok31 = twin_ok and short_ok and named and degen_ok
    print("  check 31 %s  SDA hold unconditional (%s): ckod gap at Rr + 2 + HS -> B %s, "
          "hold margin %s; one short -> %s; record images refused by it: %s + ckdense"
          % ("GREEN" if ok31 else "RED  ", ", ".join(BB.HOLD_THMS), rt["B"],
             (rt["lanes"].get(0) or {}).get("hold_margin"), (rs["reason"] or "")[:70],
             ", ".join(held)))
    kills.append(("M_LC_HOLD_TWIN_PASS", twin_ok,
                  "the clean twin (margin 0) certified: B %s" % rt["B"]))
    kills.append(("M_LC_HOLD_SHORT", short_ok,
                  "the gap one cycle short refused: %s" % (rs["reason"] or "")[:50]))
    BB.HOLD_MUT = True
    try:
        rsm = hold_case(2)
    finally:
        BB.HOLD_MUT = False
    kills.append(("M_LC_HOLD_OFF", rsm["B"] is not None,
                  "hold rule off: the short image certifies (B %s): check 31 red" % rsm["B"]))
    BB.HOLD_REFUSED_MUT = True
    try:
        rdm = [n for n in degen if BB.image_budget(corpus[n])["B"] is not None]
    finally:
        BB.HOLD_REFUSED_MUT = False
    kills.append(("M_LC_HOLD_REFUSED_OFF", not rdm,
                  "the RTL's refusal ignored: ckdegen / ckdegen2 refused by the hold rule "
                  "(still certified: %s)" % (", ".join(rdm) or "none")))
    # M_LC_EDF_OFF: the EDF response scheme (Wilson 11-15; its R by K6Edf's span rule since
    # 12-27) never tried -> every image it certifies goes stale (B back to none)
    edf = sorted(n for n, v in rec.items()
                 if (v.get("reason") or "").startswith("certified (EDF response bounds"))
    BB.EDF_MUT = True
    try:
        st = [n for n in edf if BB.image_budget(corpus[n])["B"] != rec[n]["B"]]
    finally:
        BB.EDF_MUT = False
    print("  EDF response bounds (K6Edf.closeA_joint_rel_edf): %d image(s): %s"
          % (len(edf), ", ".join(edf)))
    kills.append(("M_LC_EDF_OFF", bool(edf) and st == edf,
                  "EDF scheme off: %d / %d EDF-certified images stale" % (len(st), len(edf))))
    # check 9: slot_ready names its theorem's premise (Wilson 11-17)
    ok9, msg9 = check_slot_spacing(BB, PC, I)
    print("  check 9 %s  %s" % ("GREEN" if ok9 else "RED  ", msg9))
    BB.SLOT_SPACING_MUT = True
    try:
        k9, _m = check_slot_spacing(BB, PC, I)
    finally:
        BB.SLOT_SPACING_MUT = False
    kills.append(("M_LC_SLOT_SPACING_OFF", not k9, "PC+2 ready below p1b2_plain_min_d: check 9 red"))
    # check 10: the FALLTHROUGH timeout word's premise (Wilson 11-17)
    ok10, msg10 = check_slot_timeout(BB, PC, I)
    print("  check 10 %s  %s" % ("GREEN" if ok10 else "RED  ", msg10))
    BB.SLOT_TIMEOUT_MUT = True
    try:
        k10, _m = check_slot_timeout(BB, PC, I)
    finally:
        BB.SLOT_TIMEOUT_MUT = False
    kills.append(("M_LC_SLOT_TIMEOUT_OFF", not k10,
                  "timeout word ready at T = FILL + L - 1: check 10 red"))
    # check 11: a branch PC+1's taken target is never ready (Wilson 11-17, rule (1))
    ok11, msg11 = check_slot_branch(BB, PC, I)
    print("  check 11 %s  %s" % ("GREEN" if ok11 else "RED  ", msg11))
    BB.SLOT_BRANCH_MUT = True
    try:
        k11, _m = check_slot_branch(BB, PC, I)
    finally:
        BB.SLOT_BRANCH_MUT = False
    kills.append(("M_LC_SLOT_BRANCH_OFF", not k11,
                  "a branch PC+1's taken target ready: check 11 red"))
    BB.SLOT_BRPC1_MUT = True
    try:
        k11b, _m = check_slot_branch(BB, PC, I)
    finally:
        BB.SLOT_BRPC1_MUT = False
    kills.append(("M_LC_SLOT_BRPC1_OFF", not k11b,
                  "PC+2 ready behind a branch PC+1 (a slot fetch past a held branch): "
                  "check 11 red"))
    # check 12: no PC+3 for ARM A behind a FALLTHROUGH ARM at PC+1 (Wilson 11-17, rule (2))
    ok12, msg12 = check_slot_pc3(BB, PC, I)
    print("  check 12 %s  %s" % ("GREEN" if ok12 else "RED  ", msg12))
    BB.SLOT_PC3_MUT = True
    try:
        k12, _m = check_slot_pc3(BB, PC, I)
    finally:
        BB.SLOT_PC3_MUT = False
    kills.append(("M_LC_SLOT_PC3_OFF", not k12,
                  "ARM A's PC+3 ready behind a FALLTHROUGH PC+1: check 12 red"))
    # check 13: the readiness registry (Wilson 11-17)
    ok13, msg13 = check_registry(BB, PC, I)
    print("  check 13 %s  %s" % ("GREEN" if ok13 else "RED  ", msg13))
    reg = BB.READY_RULES
    m_noth = {**reg, "pc2_plain": {**reg["pc2_plain"], "theorems": ()}}
    m_lean = {**reg, "pc2_plain": {**reg["pc2_plain"],
                                   "theorems": ("Buf.p1b2_margin_plain_scan_unbuilt",)}}
    m_unreg = {r: v for r, v in reg.items() if r != "ft_edge"}
    for name, rules, what in (("M_LC_REG_NOTHEOREM", m_noth, "a proved rule with no theorem"),
                              ("M_LC_REG_NOTLEAN", m_lean, "a theorem not at the Lean gate"),
                              ("M_LC_REG_UNREG", m_unreg, "an emitted rule not registered")):
        kr, _m = check_registry(BB, PC, I, rules)
        kills.append((name, not kr, "%s: check 13 red" % what))
    BB.REG_LEAK_MUT = True
    try:
        kr, _m = check_registry(BB, PC, I)
    finally:
        BB.REG_LEAK_MUT = False
    kills.append(("M_LC_REG_LEAK", not kr, "owed / counterfactual words reach ready: check 13 red"))
    m_drop = {**BB.RUN_THM, "pc2_plain": {**BB.RUN_THM["pc2_plain"], "applies": tuple(
        c for c in BB.RUN_THM["pc2_plain"]["applies"] if c != "d_ge_min")}}
    kr, _m = check_registry(BB, PC, I, run=m_drop)
    kills.append(("M_LC_REG_PREMISE_DROP", not kr,
                  "pc2_plain's d_ge_min dropped from its conditions: check 13 red"))
    BB.COND_OFF = {"arm_capture_empty"}
    try:
        kr, _m = check_registry(BB, PC, I)
    finally:
        BB.COND_OFF = set()
    kills.append(("M_LC_SPARE_READY", not kr,
                  "hempty not tested: a spare-possible ARM's words under the hempty rules: "
                  "check 13 red"))
    # S3 (Wilson 11-25, option 1): the narrowing off -> the planted late FT ARM's PC+1 counted
    BB.FT_TMO_NSWAP_MUT = True
    try:
        kr, _m = check_registry(BB, PC, I)
    finally:
        BB.FT_TMO_NSWAP_MUT = False
    kills.append(("M_LC_FT_TMO_NSWAP", not kr,
                  "S3 split off: PC+1 of an FT ARM past the primed prefix under ft_timeout "
                  "(hq2 / hold2 can fail after the no-swap writeback): check 13 red"))
    # S3 lift (Wilson 11-29): ft_timeout_rr's room unchecked -> the plant one below the bound kept
    BB.FT_TMO_RR_MUT = True
    try:
        kr, _m = check_registry(BB, PC, I)
    finally:
        BB.FT_TMO_RR_MUT = False
    kills.append(("M_LC_FT_TMO_RR", not kr,
                  "ft_timeout_rr's room off: the planted FT ARM at T = Rr + 25 + B keeps PC+1: "
                  "check 13 red"))
    # check 13r (step 2c): the closure's premises on lane_cert's own numbers
    ok13r, msg13r = check_close_premises(BB, LC, PC, I)
    print("  check 13r %s  %s" % ("GREEN" if ok13r else "RED  ", msg13r))
    ok13 = ok13 and ok13r
    for mut, what in (("xr_off", "Rr without the FT PC+1's xr: hRrT fails (rr_base)"),
                      ("z_short", "every Z one short: the chain's base fails (head_cert_rel)"),
                      ("rebase_off", "the release gaps not rebased: the planted lane passes"),
                      ("m_one", "m(y, z) = 1 for every pair: hG fails (span_fixpoint)"),
                      ("s_short", "S y one short where positive: hSD fails (disarm_s, _t)"),
                      ("untimed_on", "every ARM timed, nD >= 1 for every lane: hSD fails "
                                     "(disarm_s, _t)"),
                      # 12-27: every shipped-certified program, each under its own certificate
                      ("edf_off", "the EDF scheme not rebuilt: the EDF-certified programs go "
                                  "unevaluated (coverage)"),
                      ("spi_gaps_off", "the SPI master premises' gaps left out: the SPI-target "
                                       "programs' certificates are not the record's"),
                      ("edf_m_one", "m(y, z) = 1 on the EDF images: hGe fails (span_edf)"),
                      ("z_short_edf", "Z one short on the EDF images only: head_cert_rel fails"),
                      ("z_short_spi", "Z one short on the SPI-premise images only: "
                                      "head_cert_rel fails"),
                      ("grid_off", "the grid route (K6Grid) not applied: y0's EDF R leaves its "
                                   "gap short (nonarm_gap)"),
                      ("grid_jitter", "the grid count with independent jitter: K0 too large, "
                                      "y0's gap short"),
                      ("gap_late_off", "the gap not relaxed by the next job's lateness (K6GapL): "
                                       "the SPI-target writebacks short (nonarm_gap)")):
        globals()["CLOSE_MUT"] = mut
        try:
            kr, _m = check_close_premises(BB, LC, PC, I)
        finally:
            globals()["CLOSE_MUT"] = None
        kills.append(("M_LC_CLOSE_" + mut.upper(), not kr, "%s: check 13r red" % what))
    # 12-27: branch_budget's EDF R by the old engine's span rule, not K6Edf's hGe
    BB.EDF_HGE_MUT = True
    try:
        kr, _m = check_close_premises(BB, LC, PC, I)
    finally:
        BB.EDF_HGE_MUT = False
    kills.append(("M_LC_EDF_HGE_OLD", not kr, "the EDF R by RespEdfClose's span rule (2 + L y "
                  "short of K6Edf's hGe): span_edf hK fails, check 13r red"))
    # check 13s (a2/dstar, ruling (b)): hB evaluated with the slot charged
    ok13s, msg13s = check_slot_charge(BB, LC, PC, I)
    print("  check 13s %s  %s" % ("GREEN" if ok13s else "RED  ", msg13s))
    ok13 = ok13 and ok13s
    BB.CHARGE_SLOT = False
    try:
        k13s, _m = check_slot_charge(BB, LC, PC, I)
    finally:
        BB.CHARGE_SLOT = True
    kills.append(("M_LC_SLOT_CHARGE_OFF", not k13s,
                  "the slot's charge off (CHARGE_SLOT = False): hB short, check 13s red"))
    # M_LC_SLOT_PHI_OFF (a2/dstar 12-24): branch_budget's charge without the owed-count term
    # Phi_z(start) (K6SlotCount.slot_issues_le) -> its B falls below the recount, check 13s red
    BB.PHI_MUT = True
    try:
        k13p, _m = check_slot_charge(BB, LC, PC, I)
    finally:
        BB.PHI_MUT = False
    kills.append(("M_LC_SLOT_PHI_OFF", not k13p,
                  "the slot charge without Phi_z(start): hB short against the recount, check 13s red"))
    # check 13p (a2/dstar R3 (g)): K6PlainEmptyP's hLe -- the empty-head plain-edge floor
    ok13p, msg13p = check_empty_floor(BB, LC, PC, I)
    print("  check 13p %s  %s" % ("GREEN" if ok13p else "RED  ", msg13p))
    ok13 = ok13 and ok13p
    LC.EMPTY_FLOOR = False
    try:
        k13f, _m = check_empty_floor(BB, LC, PC, I)
    finally:
        LC.EMPTY_FLOOR = True
    kills.append(("M_LC_EMPTY_FLOOR_OFF", not k13f,
                  "lane_cert's empty-head plain-edge floor off: hLe fails, check 13p red"))
    # check 13e (a2/dstar): the EDF / D* theorems' classes, evaluated and reported
    ok13e, msg13e = check_edf_classes(BB, LC, PC, I)
    print("  check 13e %s  %s" % ("GREEN" if ok13e else "RED  ", msg13e))
    ok13 = ok13 and ok13e
    # check 14: the slot under contention (ContendB, Wilson 11-17)
    ok14, msg14 = check_slot_contend(BB, PC, I)
    print("  check 14 %s  %s" % ("GREEN" if ok14 else "RED  ", msg14))
    BB.CONTEND_MUT = True
    try:
        k14, _m = check_slot_contend(BB, PC, I)
    finally:
        BB.CONTEND_MUT = False
    kills.append(("M_LC_CONTEND_OFF", not k14, "contention ignored (wait 0): check 14 red"))
    # check 15: depth above the buffer's refused; the record / stamp never read the counterfactual
    ok15, msg15 = check_depth(BB, PC, I)
    print("  check 15 %s  %s" % ("GREEN" if ok15 else "RED  ", msg15))
    BB.DEPTH_MUT = True
    try:
        k15, _m = check_depth(BB, PC, I)
    finally:
        BB.DEPTH_MUT = False
    kills.append(("M_LC_DEPTH_GT2", not k15, "slot depth 3 certified: check 15 red"))
    k15b, _m = check_depth(BB, PC, I, texts={"model/cert_stamp.py": "import drain_table as DT\n"})
    kills.append(("M_LC_STAMP_READS_CF", not k15b,
                  "a stamp source importing drain_table: check 15 red"))
    # check 16: the device clock's own error in the host-interval premises
    ok16, msg16 = check_ppm(LC)
    print("  check 16 %s  %s" % ("GREEN" if ok16 else "RED  ", msg16))
    LC.PPM_MUT = True
    try:
        k16, _m = check_ppm(LC)
    finally:
        LC.PPM_MUT = False
    kills.append(("M_LC_PPM_IGNORED", not k16, "SOURCE_PPM left out of tipd_fast: check 16 red"))
    # check 17: an edge-paced lane with no T_ext is refused by name, not a crash
    ok17, msg17 = check_edge_paced(BB)
    print("  check 17 %s  %s" % ("GREEN" if ok17 else "RED  ", msg17))
    BB.EDGEPACED_MUT = True
    try:
        k17, _m = check_edge_paced(BB)
    finally:
        BB.EDGEPACED_MUT = False
    kills.append(("M_LC_EDGEPACED_CRASH", not k17,
                  "queue_refusal lets EdgePacedNoTExt out: check 17 red"))
    # check 18: the FALLTHROUGH disarms are charged in the window bound's S
    ok18, msg18 = check_disarm_s(BB, LC)
    print("  check 18 %s  %s" % ("GREEN" if ok18 else "RED  ", msg18))
    BB.DISARM_S_MUT = True
    try:
        k18, _m = check_disarm_s(BB, LC)
    finally:
        BB.DISARM_S_MUT = False
    kills.append(("M_LC_DISARM_S_OFF", not k18, "the disarms left out of S: check 18 red"))
    # check 19: every generic lane's R names its theorem
    ok19, msg19 = check_r_rules(BB, LC)
    print("  check 19 %s  %s" % ("GREEN" if ok19 else "RED  ", msg19))
    BB.RRULE_MUT = True
    try:
        k19, _m = check_r_rules(BB, LC)
    finally:
        BB.RRULE_MUT = False
    kills.append(("M_LC_RRULE_FLUSH_OFF", not k19,
                  "a flushed lane's R cited as unflushed: check 19 red"))
    # check 20: the restart's start conditions at every certified FALLTHROUGH edge
    ok20, msg20 = check_restart(BB, LC, I)
    print("  check 20 %s  %s" % ("GREEN" if ok20 else "RED  ", msg20))
    for line in check_restart.exempt:
        print("           %s" % line)
    k20, _m = check_restart(BB, LC, I, late_edge=100)
    kills.append(("M_LC_RESTART_LATE_EDGE", not k20,
                  "every FALLTHROUGH edge 100 cycles after its release: check 20 red"))
    # M_LC_RB_BOUND_FAIL (Wilson 12-01): a lifted word whose route (b) bound fails is red -- the
    # exemption cannot excuse it (red for THAT reason, not another)
    k20b, m20b = check_restart(BB, LC, I, rb_mut=True)
    kills.append(("M_LC_RB_BOUND_FAIL", not k20b and "route (b) bound fails" in m20b,
                  "a lifted word's route (b) bound raised past TIPD (D* + margin + 1): check 20 "
                  "red"))
    # check 20p (12-25): the restart's start terms at every certified plain ARM edge
    ok20p, msg20p = check_plain_restart(BB, LC, I)
    print("  check 20p %s  %s" % ("GREEN" if ok20p else "RED  ", msg20p))
    ok20 = ok20 and ok20p
    LC.PLAIN_RESTART_FLOOR = False
    try:
        k20p, m20p = check_plain_restart(BB, LC, I)
    finally:
        LC.PLAIN_RESTART_FLOOR = True
    kills.append(("M_LC_PLAIN_RESTART_OFF", not k20p and "SHORT" in m20p,
                  "lane_cert's plain-edge restart floor off: usbdev's QUAL ARMs short, check 20p "
                  "red"))
    LC.PARK_HDLY_MUT = True
    try:
        k20k, m20k = check_plain_restart(BB, LC, I)
    finally:
        LC.PARK_HDLY_MUT = False
    kills.append(("M_LC_PARK_HDLY_OFF", not k20k and " park w" in m20k,
                  "a park's rebase offset taken as 0: its restart terms short, check 20p red"))
    # (12-26) the retiring-HIGH park: the successor entry and its fill
    global PARK_RET_OFF0_MUT, PARK_FILL_MUT
    PARK_RET_OFF0_MUT = True
    try:
        k20r, m20r = check_plain_restart(BB, LC, I)
    finally:
        PARK_RET_OFF0_MUT = False
    kills.append(("M_LC_PARK_RET_OFF0", not k20r and " park_ret w" in m20r,
                  "a retiring park's successor entry taken at offset 0: its start terms short, "
                  "check 20p red"))
    PARK_FILL_MUT = True
    try:
        k20f, m20f = check_plain_restart(BB, LC, I)
    finally:
        PARK_FILL_MUT = False

    # (12-27) since the SDA hold is unconditional (check 31) no certified image has a clocked
    # open-drain SHIFT below d = Rr + 25 >= 39, so no certified park_fill row can go short under
    # the mutant; its teeth are shown on the rows themselves, on ckdense lane 0 (d = 20, refused
    # only by the hold rule; its lane certificate exists): the clean fill margin >= 0, the
    # one-LOW-phase one < 0
    def fill_rows(mut):
        global PARK_FILL_MUT
        img = dict(GB.corpus())["ckdense_image.hex"]
        k = PC.load()
        g, p, gp = LC.build(img, 0, LC.premises(k), I)
        cert = LC.certificate(g, p, gp, k, 0, 0, rbase=k["R_base"])
        PARK_FILL_MUT = mut
        try:
            return [r[4] for r in park_retire_rows(img, g, gp, k, 0, cert, LC, I)
                    if r[0] == "park_fill"]
        finally:
            PARK_FILL_MUT = False
    fc, fm = fill_rows(False), fill_rows(True)
    rows_teeth = bool(fc) and min(fc) >= 0 and min(fm) < 0
    kills.append(("M_LC_PARK_FILL_ONEPHASE", (not k20f and " park_fill w" in m20f) or rows_teeth,
                  "a retiring park's hold counted as one LOW phase: the d = 20 SHIFT's successor "
                  "fill short (ckdense lane 0 rows: clean %s, mutant %s; certified set: %s)"
                  % (min(fc) if fc else None, min(fm) if fm else None,
                     "red" if not k20f else "no d < 23 SHIFT left")))
    LC.EMPTY_DTERM_FLOOR = False
    try:
        k20e, m20e = check_plain_restart(BB, LC, I)
    finally:
        LC.EMPTY_DTERM_FLOOR = True
    kills.append(("M_LC_EMPTY_DTERM_OFF", not k20e and " empty w" in m20e,
                  "the empty-head d-terms not floored: usbdev's route C edge short, check 20p red"))
    # check 21: the run-level contract list (theorem -> premise -> RTL contract -> must-fire)
    ok21, msg21 = check_contracts()
    print("  check 21 %s  %s" % ("GREEN" if ok21 else "RED  ", msg21))
    import rtl_contracts as RC
    for name, attr, what in (("M_RC_PREMISE_ORPHAN", "ORPHAN_MUT",
                              "a contract premise with no RTL contract: check 21 red"),
                             ("M_RC_CONTRACT_NO_MF", "NO_MF_MUT",
                              "an RTL contract with no must-fire entry: check 21 red"),
                             ("M_RC_COMP_EARLY", "COMP_EARLY_MUT",
                              "slot_on_composition marked proved with steps owed: check 21 red")):
        setattr(RC, attr, True)
        try:
            k21, _m = check_contracts()
        finally:
            setattr(RC, attr, False)
        kills.append((name, not k21, what))
    # check 22: L4 hfree's gap premise (HfreeB.hrel_of_gap) on every window-certified image
    ok22, msg22 = check_hfree(BB, LC, I)
    print("  check 22 %s  %s" % ("GREEN" if ok22 else "RED  ", msg22))
    k22, m22 = check_hfree(BB, LC, I, scheme="edf")
    kills.append(("M_LC_HFREE_EDF", not k22,
                  "the gap check over the EDF-certified images (pair_busy, uart_tx_busy short): "
                  "check 22 red"))
    # check 24: the FALLTHROUGH timeout's carried lag is reset (ArmW, 11-23)
    ok24, msg24 = check_tmo_reset(BB, LC, I)
    print("  check 24 %s  %s" % ("GREEN" if ok24 else "RED  ", msg24))
    k24, _m = check_tmo_reset(BB, LC, I, chain_mut=True)
    kills.append(("M_LC_TMO_CHAIN", not k24,
                  "every no-timeout ARM read as a timed FALLTHROUGH ARM: check 24 red"))
    # check 26: the renaming's premises enforced per image (Wilson 11-24, option 3)
    ok26, msg26, tab26, pl26 = check_ft_premises(BB, LC, I)
    print("  check 26 %s  %s" % ("GREEN" if ok26 else "RED  ", msg26))
    for r in tab26:
        print("           %-22s lane %d w%-3d off %-3d wait %d T %-4s PC+2 op %-3s  hnpf %s  hsrn %s  "
              "hsurv %s  %s" % (r["image"], r["lane"], r["arm"], r["off"], r["cw"], r["T"],
                                r["edge_op"], r["hnpf"], r["hsrn"],
                                "n/a" if r["hsurv"] is None else r["hsurv"],
                                "certified" if r["certified"] else "not certified"))
    for case, (as_exp, why) in sorted(pl26.items()):
        kills.append(("M_LC_FT_%s" % case.upper(), as_exp,
                      ("a planted image reaching the %s case is %s: %s"
                       % (case, "NOT refused for it (retired on K6)" if case in BB.FT_PREM_RETIRED
                          else "refused citing it", (why or "")[:60]))))
    # (on the un-retired set: with every premise retired the refusals have nothing to enforce,
    # and this must-fire would be vacuous -- it keeps the refusal machinery shown live)
    _ok, _m, _t, plm = check_ft_premises(BB, LC, I, mut=True, retire_mut=True)
    kills.append(("M_LC_FT_PREM_OFF", any(not v[0] for v in plm.values()),
                  "the refusals off: an enforced premise's planted image is not refused for it"))
    # 12-06 K6 repoint: the retirement undone re-refuses the retired cases (the planted images
    # still reach them -- the retirement is not vacuous) ...
    _ok, _m, _t, plr = check_ft_premises(BB, LC, I, retire_mut=True)
    kills.append(("M_LC_FT_RETIRE_OFF", all(plr[c][0] for c in BB.FT_PREM_RETIRED),
                  "the retirement undone: the planted %s images are refused citing them again"
                  % " / ".join(sorted(BB.FT_PREM_RETIRED))))
    # ... and a run theorem citing a retired premise turns check 26 red
    okc, _m, _t, _p = check_ft_premises(BB, LC, I, cite=("pc1_heldP6", "hsrn"))
    kills.append(("M_LC_FT_RETIRED_CITED", not okc,
                  "pc1_heldP6 planted citing hsrn: check 26 red"))
    # 12-06 K6P: the window condition unchecked turns check 13 red (each FT rule's ft_window)
    BB.FT_WINDOW_MUT = True
    try:
        okw, msgw = check_registry(BB, PC, I)
    finally:
        BB.FT_WINDOW_MUT = False
    kills.append(("M_LC_FT_WINDOW_OFF", not okw and "ft_window" in msgw,
                  "the K6P window unchecked (branch_budget.FT_WINDOW_MUT): check 13 red"))
    # check 27: no nested FT ARM certified (agent 1 / Wilson 11-24)
    ok27, msg27, pl27 = check_ft_nested(BB, LC, I)
    print("  check 27 %s  %s" % ("GREEN" if ok27 else "RED  ", msg27))
    for gap, (refused, why) in sorted(pl27.items()):
        kills.append(("M_LC_FT_NESTED_PC%d" % gap, refused,
                      "a planted FT ARM at another's PC+%d is refused citing the nesting: %s"
                      % (gap, (why or "")[:70])))
    _ok, _m, pln = check_ft_nested(BB, LC, I, mut=True)
    kills.append(("M_LC_FT_NEST_OFF", any(not v[0] for v in pln.values()),
                  "the nesting refusal off: the planted nested images are not refused for it"))
    # check 25: FT edge readiness only in the edge-first order (Wilson 11-24)
    ok25, msg25 = check_ft_edge_order(BB, LC, I)
    print("  check 25 %s  %s" % ("GREEN" if ok25 else "RED  ", msg25))
    k25, _m = check_ft_edge_order(BB, LC, I, startup_mut=True)
    kills.append(("M_LC_FT_STARTUP_READY", not k25,
                  "an FT ARM captured at start-up given ft_edge readiness: check 25 red"))
    # check 22g: the grid route (MixedClose.wb_close_mixed) for GRID_ROUTE lanes
    ok22g, msg22g, cov22g = check_grid_route(BB, LC, I)
    print("  check 22g %s  %s" % ("GREEN" if ok22g else "RED  ", msg22g))
    k22g, _m, _c = check_grid_route(BB, LC, I, jitter_mut=True)
    kills.append(("M_LC_GRID_JITTER", not k22g,
                  "the window count with independent jitter (no grid): check 22g red"))
    # check 22e: the EDF images at gap >= Rr + 2 (RespEdfLe), short exactly the owed, the grid
    # route's lanes excluded
    ok22e, msg22e = check_hfree(BB, LC, I, scheme="edf", slack=2, owed=EDF_HFREE_OWED,
                                covered=cov22g)
    print("  check 22e %s  %s" % ("GREEN" if ok22e else "RED  ", msg22e))
    k22e, _m = check_hfree(BB, LC, I, scheme="edf", slack=3, owed=EDF_HFREE_OWED,
                           covered=cov22g)
    kills.append(("M_LC_EDF_LE_STRICT", not k22e,
                  "the EDF check at the strict gap (Rr + 3): pair_busy short, not owed: check 22e red"))
    # check 23: one price per word (Wilson 11-22)
    ok23, msg23 = check_pricing(LC, I)
    print("  check 23 %s  %s" % ("GREEN" if ok23 else "RED  ", msg23))
    raw_price = LC._price
    LC._price = lambda x, I: x["delay"]
    try:
        k23, _m = check_pricing(LC, I)
    finally:
        LC._price = raw_price
    kills.append(("M_LC_PRICE_BYPASS", not k23,
                  "lane_cert prices from the raw delay field: check 23 red"))
    planted = ("lane_cert", "planted_by_gate.hex", 0, "OP_LEVEL")
    PRICE_DEBT[planted] = "must-fire: a debt entry nothing disagrees with"
    try:
        k23s, _m = check_pricing(LC, I)
    finally:
        del PRICE_DEBT[planted]
    kills.append(("M_LC_PRICE_DEBT_STALE", not k23s,
                  "a PRICE_DEBT entry no longer seen: check 23 red"))
    # M_LC_SYMDEF_PAYLOAD (Wilson 11-22): SYMDEF's payload read as its delay turns check 22 red
    # on the symbol-generator images. Only on an ISA that has SYMDEF; there, fail-closed (no
    # SYMDEF image in the universe -> the mutant survives -> red)
    if hasattr(I, "OP_SYMDEF"):
        LC.SYMDEF_MUT = True
        try:
            ks, _m = check_hfree(BB, LC, I)
        finally:
            LC.SYMDEF_MUT = False
        kills.append(("M_LC_SYMDEF_PAYLOAD", not ks,
                      "SYMDEF's payload read as its delay: check 22 red"))
    else:
        print("  must-fire M_LC_SYMDEF_PAYLOAD n/a  (this ISA has no OP_SYMDEF)")
    # M_LC_FT_UNSEEN / M_LC_FT_NOFLOOR
    orig_ft = PC.arm_is_ft
    PC.arm_is_ft = lambda x, I=None: False
    try:
        k3, _m = check_ft(LC, V, I)
    finally:
        PC.arm_is_ft = orig_ft
    kills.append(("M_LC_FT_UNSEEN", not k3, "no ARM read as FALLTHROUGH"))
    orig_fl = LC.ft_flush_late
    LC.ft_flush_late = lambda B: 0
    try:
        k3, _m = check_ft(LC, V, I)
    finally:
        LC.ft_flush_late = orig_fl
    kills.append(("M_LC_FT_NOFLOOR", not k3, "no lateness floor after the flush"))
    # M_LC_ARMJ_FLOOR
    orig_prem = LC.premises
    LC.premises = lambda k=None: dict(orig_prem(k), arm_j=orig_prem(k)["arm_floor"])
    f, _o = run_cert(LC, V.image())
    LC.premises = orig_prem
    kills.append(("M_LC_ARMJ_FLOOR", any(x[1].startswith("arm w") and x[1] not in
                                         {y[1] for y in fails} for x in f),
                  "arm_j premise at the floor"))
    # M_LC_LATE_SOP: a 40-cycle nop before the first handshake copy's arm_sop (the word after
    # our EOP's READBIT): its chain from our EOP grows by 40
    p = V.device_program()
    g = LC.lane_graph(V.image(), I.USB_LANE, I)
    target = None
    for w in sorted(g):
        x = g[w][0]
        if x["op"] == I.OP_READBIT and any(LC.arm_kind(g[s][0], I) == "edge" for s in g[w][1]):
            target = w - min(g)
            break
    if target is not None:
        p2 = p[:target + 1] + [I.act(I.OP_LEVEL, I.PIN_NONE, 0, 40)] + p[target + 1:]
        why = ""
        try:
            f, _o = run_cert(LC, V.image(prog=p2))
            hit = any(x[1].startswith("armed late") and x[1] not in {y[1] for y in fails}
                      for x in f)
        except ValueError as ex:
            # the encoder refuses the shifted image (pe_isa: a field / the store does not
            # fit): the must-fire did not run -- recorded in its verdict line, never a pass
            hit, why = False, " (image not built: %s)" % str(ex)[:80]
    else:
        hit, why = False, " (no handshake arm_sop found)"
    kills.append(("M_LC_LATE_SOP", hit, "a 40-cycle nop before a handshake copy's arm_sop" + why))
    # M_LC_SHIFTI_FULL
    orig_sp = PC.spacing_of
    PC.spacing_of = lambda x, I=None: x["delay"]
    ok, _m = check_spacing(PC, I)
    PC.spacing_of = orig_sp
    kills.append(("M_LC_SHIFTI_FULL", not ok, "spacing_of reads the whole field"))
    # M_LC_LAT_IGNORED: zero lateness everywhere -> the known first-sample failures vanish
    orig_cert = LC.certificate

    def no_lat(*a, **kw):
        r = orig_cert(*a, **kw)
        if r is None:
            return r
        lat, Z, Rr = r
        return {w: 0 for w in lat}, Z, Rr
    LC.certificate = no_lat
    try:
        k3, _m = check_ft(LC, V, I)
    finally:
        LC.certificate = orig_cert
    kills.append(("M_LC_LAT_IGNORED", not k3,
                  "lateness zeroed: check 3's control loses the flush floor"))
    # checks 28-30 (DEF-16): the v2 receive, CAN ACK and window words, priced
    ok28, msg28, k28 = check_v2_rx(LC, I)
    print("  check 28 %s  %s" % ("GREEN" if ok28 else "RED  ", msg28))
    ok29, msg29, k29 = check_v2_ack(LC, I)
    print("  check 29 %s  %s" % ("GREEN" if ok29 else "RED  ", msg29))
    ok30, msg30, k30 = check_v2_window(LC, I)
    print("  check 30 %s  %s" % ("GREEN" if ok30 else "RED  ", msg30))
    kills += k28 + k29 + k30
    for name, killed, what in kills:
        ok_txt = ("PASS (as required)" if name.endswith("_PASS") else "RED (killed)")
        print("  must-fire %-18s %s  %s" % (name, ok_txt if killed else "SURVIVED", what))
    teeth = all(k for _n, k, _w in kills)
    green = (ok1 and not fails and ok3 and ok4 and ok5 and ok6 and ok7 and ok8 and ok9 and ok10
             and ok11 and ok12 and ok13 and ok14 and ok15 and ok16 and ok17 and ok18 and ok19
             and ok20 and ok21 and ok22 and ok22e and ok22g and ok23 and ok24 and ok25 and ok26
             and ok27 and ok28 and ok29 and ok30 and ok31)
    verdict = "PASSED" if (green and teeth) else ("FAILED (must-fire survived)" if not teeth
                                                   else "FAILED")
    print("GATE lane-cert: %s" % verdict)
    return 0 if verdict == "PASSED" else 1


if __name__ == "__main__":
    sys.exit(main())
