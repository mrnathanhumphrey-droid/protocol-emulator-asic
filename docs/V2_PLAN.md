# v2 plan

The single plan and to-do list for the v2 chip: what is done, what is left,
who owns it, what was decided and what is still open. Items are referred to by
their ID in reports. `docs/V2_STATUS.md` says what is verified and how;
`docs/V2_DEFECTS.md` and `docs/V1_ERRATA.md` hold the defect records. This file
is checked by `model/gate_v2_plan.py`.

## Read this first (for any agent picking up the work)

1. **This file is the plan. Nothing else is.** Not chat history, not briefs, not memory
   notes, not older docs. If another document disagrees with this file, this file wins
   and the other document is out of date -- say so, don't reconcile silently.
2. **Check it is current before trusting it.** The header names the HEAD it was last
   updated at. Run `git log --oneline <that hash>..HEAD`: any commit listed there may have
   changed the state, and the plan must be updated in the commit that did. A gap means the
   plan is stale -- fix the plan first.
3. **States are literal.** `done` has a commit hash in Evidence; `blocked` names what it waits
   on (another ID, or an OD-n decision and its owner); `in progress` means uncommitted or
   unmerged work exists. "Done" in chat without a hash is not done.
4. **Decisions are binding, newest first wins.** A later dated decision replaces an earlier
   one on the same point (e.g. the 12-18 soft lock replaces the 11-24 12-11 freeze). Don't
   re-argue a recorded decision; raise new evidence as an Open decision.
5. **Open decisions are not yours to make.** Each names its owner (Nathan or Wilson). Build to
   the recorded lean only where the row says so; never merge past an open decision that a row
   is blocked on.
6. **What is NOT in v2 silicon:** the on-chip validator and the handler form (see Decisions).
   Don't build them, don't size them as if they were.
7. **Before running anything,** read Working rules: one heavy local job at a time, never watch
   CI, GitHub push runs only plus one full dispatch at the end, no harden until the RTL is finished.
8. **Ownership:** only agent 1 edits this file. Agent 2's status reaches it through Nathan.

Date: 2026-12-01 · HEAD at last update: cd0fe18 (+ the 12-01 rulings)

Owners: **a1** = agent 1 (RTL, timing, pushes) · **a2** = agent 2 (poset
compiler, Lean, certificates) · **Nathan** · **Wilson** (rulings).
States: `not started` · `in progress` · `blocked` · `done`.

---

## Done

The v2 final batch and the work since mid-November, newest first. Every hash is on
`work/v2-final`.

- `256a0aa` 12-01 -- merge of agent 2's a2/q16a at 0cc9a12 (six poset commits, P14 assemble cache, PST); cert_stamp / rtl_contracts resolved as a union (Nathan go "merge go a2").
- `a0394a6` / `c9378ae` / `5e00ea4` / `47ab165` / `186964b` / `3a8f49d` / `f45f1cc` 12-01 -- the afternoon batch: registries, pyRTA cache, stale declarations + AMENDMENT 21, clock recovery + CAN, V2E2 backstop, monitor gating, part1 markers (rows RTL-4/5/7, DEF-*).
- `0a5df49` 12-01 — the other four scratch-image writers registered in SCRATCH_GENERATORS (uarttx, reload, rxfast, rxbw); with `7bca6dc`, every CI writer green on the push run.
- `7bca6dc` 11-30 — four scratch-image writers the 11-21 provenance rule refused, registered; ln1 writes under probe_ln1 (Wilson 11-30).
- `4974402` 11-30 — PIT b2-i: stage 3's scratch moves off the divider (s3_q / s3_r / s3_d); coverage re-swept; toggle limit 1,827 by Wilson's ruling (lever (b), Wilson 11-27).
- `6057615` 11-30 — gate_coverage a plain cov-shard row in the pre-push set; RED-AT-ORIGIN cleared.
- `3018d61` 11-29 — gate_coverage: each EN_* must-fire needs its own planted problem.
- `6fcc421` 11-29 — b6 slack record tied to the RTL it was measured on (STALE after the acc split); V2E3's reachable trace recorded.
- `46e7a52` 11-29 — PIT acc split by pass group (b1) + V2E3 fix (walk_done pipe cleared on !run).
- `0d12330` 11-29 — model/reanchor.py rewrites both quote styles and refuses a move that wrote nothing.
- `12ece57` 11-27 — EN_PIT: the PIT's fallback rung as a build switch (default 1 = the design as committed).
- `84d1be7` 11-27 — a1 (per-lane input sync copy, `0644c33`) reverted; nothing left of a1 in the RTL (Wilson 11-27 ruling 2).
- `e8ebf33` 11-27 — the last two direct reset branches go through PE_RST_* macros (netlist unchanged).
- `e896622` 11-27 — harden fixes on work/v2-final: J2 240 min, congestion runs stop at GRT, stages keep their evidence, OPENROAD_THREADS=3.
- `42ac5c4` 11-26 — every gate runs under its own time cap in run_gates.sh (a hang is a named red).
- `a574e39` 11-26 — run_fpga_usb and run_within_mf into CI (Nathan 11-26).
- `1084fbe` 11-26 — gate_meta: every suite gate audited.
- `bc96ce4` 11-25 — harden.yml variant inputs: cfg, en (fallback-ladder switches), stop_after j2.
- `81e1088` 11-25 — fallback-ladder switches EN_SLOTBUF / EN_SYMGEN / EN_FLAGS / EN_DS, proven equal at defaults.
- `03b8c4e` 11-25 — V2E2 refused at load (FT ARM at an FT ARM's PC+1 / PC+2); a plain ARM there stays legal (Wilson 11-25).
- `3f18e0e` 11-25 — the push plan (each push runs only its diff's shards) and gate_ci_budget.
- `86ec934` 11-25 — the GitHub hardening pipeline (harden.yml).
- `e72e47f` 11-24 — the step-6 coverage re-sweep record; toggle limits re-recorded with their lists.
- `f04d66b` 11-24 — the slot buffer's coverage points: arms, must-fires, classified.
- `87e5d08` 11-24 — TMOPICK and PARKARM get their own planted mutants.
- `9626e28` 11-24 — the edge tag is cleared at every invalidation.
- `07a1150` 11-24 — V2E1 fixed: no buffer load for the timeout winner in the K6 drop's cycle (recorded `9df5157`).
- `95bddaa` 11-24 — V2E2 recorded in V2_DEFECTS.
- `dc3bbda` 11-23 — v1 erratum E2: a clocked write leaves its park set; a false clock-stretch fault ~35 ms later.
- `8dbad16` 11-23 — the park fix: a clocked park clears FALLTHROUGH / QUAL and ends at its own rise (Wilson 11-23 items 1-2).
- `074e477` 11-22 — slot buffer piece 4: the scheduler contracts K9, K10, K11.
- `e15edaa` 11-22 — slot buffer piece 3: the FALLTHROUGH flush, K1-K6.
- `bf2401a` 11-22 — slot buffer piece 2: the buffered fetch path in pe_engine.
- `f9564f9` 11-21 — provenance reaches the ci-only runners.
- `05cdec9` 11-20 — event flags: the compiler's lag bound (posted - consumed <= 7) proved or refused.
- `af6d1be` 11-20 — DRIVE_SAMPLE (opcode 12).
- `9dd3fa3` 11-19 — OBSERVE (opcode 23).
- `93ddd43` 11-19 — the sticky-bit ruling: v1 erratum E1, one POST per cycle.
- `6206743` 11-19 — a no-op hold no longer discards sticky faults set the same cycle.
- `d644855` 11-19 — inter-lane event flags: POST / WAIT, 8 counted flags.
- `150293b` 11-19 — the symbol generator: SER / SYMDEF / FLAG_SYMGEN (refusals and overrun `08fdf55`).
- `4e3414d` 11-18 — PIT st_done cleared on !run.
- `c23c6de` 11-15 — `within` / `else` in the spec language, lowered onto the existing ISA (agent 2).

---

## To-do

### RTL to build

| ID | Item | Owner | State | Blocked by | Evidence |
|---|---|---|---|---|---|
| RTL-1 | Window counter RTL: WIN (opcode 24) opens a per-lane 10-bit window in prescaled ticks (x1 / x16 / x256 / x4096), lo in the word's {count, q, pinb}; ARM count[2] = windowed, hi in its delay; EARLY or LATE take the ARM's existing timeout path; EN_WIN switch; one shared free-running 12-bit prescaler. pe_isa encoder + refusals. New gate test/run_window.py PASSED (every prescale early / inside / late, FT and plain, no-window refusal = CONFIG_ERR halt, in-window edge timing equal to an unwindowed control, must-fires M_WIN_NO_EARLY / M_WIN_LATE_PASS / M_WIN_PRESCALE_X1 / M_WIN_STALE red) | a1 | done | - | 27691ff -- run_window PASSED; Wilson's OD-1..OD-4 still open (a ruling may change the encoding) |
| RTL-2 | Window counter: pre-push (running), every image of record unchanged, then merge. Pricing does not gate the merge; POS-1 does not block it | a1 | done | - | 27691ff (+ the registries a0394a6); pushed in the 12-01 batch |
| RTL-3 | ISA table rows + outward wording, landing with each block: WIN; recovered receive; CAN mode ("CAN-compatible receive with ACK", no error frames, no error-confinement counters) | a1 | done | RTL-2, RTL-4, RTL-5 | 11be52e: docs/HOST_INTERFACE.md ISA rows -- WIN (24), the windowed ARM (count[2]), ARM count[3] reserved, the recovered receive (lanes 1-4), CAN mode (lane 1, 'CAN-compatible receive with ACK', no error frames, no error-confinement counters); README outward wording already in place (Protocols row, v2 sections) |
| RTL-4 | Clock recovery: recovered receive (NRZ) with a lane mask, re-anchor on every edge; `level` = 1 off USB_LANE; each new meaning leaves pe_isa's refusal set with its must-fire flipped (M_RECV_NO_REANCHOR) BUILT 12-01 (uncommitted, wt_e4): REC_MASK (default lanes 1-4); the USB-class receive off the USB lane is the recovered receive, re-anchored at every edge (17 flops a lane); gate test/run_recv.py PASSED -- 12/12 bytes exact at 0, +-3 %, +-5 %; the CAN-lane-only mask refuses lane 1; M_RECV_NO_REANCHOR red (11/12 bytes wrong). Two-config synthesis comparison rides the one congestion gate (PHY-2). | a1 | done | - | 47ab165 -- run_recv PASSED (12/12 at 0, +-3 %, +-5 %; mask arm; must-fire red) |
| RTL-5 | CAN receive + ACK on one lane: hard sync on SOF from bus idle, then recessive->dominant resync clamped by SJW; destuff after 5, CRC15, ACK slot; CAN_LANE != USB_LANE enforced at load; VPIN 13/14 refused where meaningless; if USB and CAN can run at once, a both-active scenario shown clean. Must-fires M_CAN_STUFF6, M_CAN_CRC_STALE, M_CAN_NOACK_GATE, wrong-lane refusals BUILT 12-01 (uncommitted, wt_e4): CAN mode on CAN_LANE 1 (mod[0] on the recovered receive): destuff after 5, STUFF_ERR on a 6th, CRC15 0x4599, VPIN 13 / 14, SOF restart, re-anchor on recessive->dominant only with a CAN_SJW clamp (15 cycles); EN_CAN switch; new dispatch kind can_rx (n + floor((4+n)/5), progress bounds regenerated). Gate test/run_can.py PASSED -- 8/8 bytes at 0 and +-1.5 %, CRC and stuff verdicts right, M_CAN_STUFF6 / M_CAN_STUFF_NOFLAG / M_CAN_CRC_STALE red. SJW must-fire owed (RTL-17). | a1 | done | - | 47ab165 -- run_can PASSED (8/8 at 0, +-1.5 %; 3 must-fires red); SJW must-fire owed as RTL-17 |
| RTL-6 | Slot buffer piece 5: the RTL replayed against the Lean engine model, cycle by cycle. a2's model side DONE 12-01 as dbb7c37 on a2/q16a (local, unpushed): step_bt6 = Lean stepBT6 on 1000 cases, 0 mismatches; 8 existing differentials green; field map docs/REPLAY_FIELD_MAP.md (8 state columns, input columns, row timing, timestamp-wrap limit). NEXT (a1): copy model/step_b.py, model/replay_k6.py, docs/REPLAY_FIELD_MAP.md from dbb7c37 (file copy, not cherry-pick: this branch has no step_b.py), then add the trace columns. TagProv.ret is unexercised on synthetic traces -- the replay reports it as not exercised, not passed | a1, a2 | in progress | - | - |
| RTL-7 | V2E2 RTL backstop: a nested FT ARM that reaches dispatch halts the lane with CONFIG_ERR (the switched-off-opcode path); must-fire via a test-only bypass; the load refusal stays BUILT 12-01 (uncommitted, wt_e4): each lane keeps its last FT ARM's PC; an FT ARM writing back at that PC + 1 or + 2 halts the lane with config_err. Gate test/run_v2e2_backstop.py PASSED: PC+1 and PC+2 halt, the legal PC+3 control runs; M_V2E2_NO_BACKSTOP red (the misordered lane wedges the simulation; 120 s cap). | a1 | done | - | 186964b -- run_v2e2_backstop PASSED (PC+1 / PC+2 halt, PC+3 runs, must-fire red) |
| RTL-8 | Park flag audit (Wilson 11-23 item 3) | a1 | done | - | 12-03 desk audit, 41 per-lane flags + every cross-action counter. Found: V2E6 (l_loop mid-count on an FT edge exit) -> DEF-23, FIXED b93018e; a LOADER gap of the same shape -- cmp_byte_problems / observe_rx_problems did not walk an FT ARM's edge path (PC+2), so a CMP after a partial byte on the edge path was accepted -- fixed this commit (both walkers follow PC+2 as _lane_cfg does; branch_corpus `ftedge` refusal arm; no tracked image newly refused). N2 (a park's rise runs the USB / CAN start-of-packet writes) verified UNOBSERVABLE: a park needs a real clock pin, every reader needs a lane without one, the clock pin is fixed per program; 12 images set usb_new on lane 0, nothing reads it -- disposition (record closed, or a 2-term `!l_ckpark` guard as hygiene) is Nathan's call. Counters: clean (park/bit/watchdog/window/slot/symgen all reset on every path that ends their use). N2 guard added: 429081f (ruling 12-03; must-fire M_N2_NOGUARD). Closed 12-04: every finding fixed or guarded, counters clean. |
| RTL-9 | ARM count[3]: written by pe_asm on every ARM today; legacy don't-care, or regenerate the images RULED 12-01 (OD-5): reserved and refused at load (pe_isa arm_problems, must-fire run_arm2 count3_reserved); no image regenerates. | a1 | done | - | 5958899: test/pe_isa.py ARM_CNT_RESERVED3 refused in arm_problems; must-fire test/run_arm2.py BAD count3_reserved. Closed 12-04. |
| RTL-10 | Timer audit: the timer list (12 timers: ARM timeout plain and FT, stretch watchdog, SE0 -> QUAL, SE0 -> bus reset, USB response window, USB handshake wait, window counter, symbol generator latency, timestamp wrap, WAIT, untimed ARM) | a1 | done | - | T9 done 79da859: T9 = pe_symgen's start, a load sampled at edge t counts LAT - 1 to 0 and starts at t + LAT, + 1 for the pin register: first edge = the load strobe (SG, tb_pair +SGLD) + LAT + 2; matches its spec, no defect. run_symgen lat1_len1 / lat1_len63 / lat255_len1 / lat255_len63 (one SER of A5): SG + 3 / 3 / 257 / 257 exactly, then the model cycle for cycle (slot 1 and 63, K 1 and 4, the first slot of the first byte 63 cycles). The five aligned configs could not see the latency (green under the mutant). Must-fire M_SG_LAT_LONG red on all four (SG + LAT + 3). T11 done 36a4753: T11 = the flag ENABLE below the V2E4 cap; fl_av is combinational, so a WAIT is consumed at max(its release, the POST's writeback + 1); matches its spec, no defect. run_flags t11 c1 / before / at / c0 (tb_pair +FLMON, FP / FC lines): POST 23 ahead or 1 ahead -> on schedule (FC 166 = r0 + D - 1), POST on the release edge -> 167, blocked ~85 -> FC = FP + 1, next pin FC + 4; main image both POSTs FC = FP + 1, lags 46 / 46 inside 40..52. Must-fire M_FLAG_AV_LATE (fl_av registered) red on before / at / c0. T12 done 46c03a4: T12 = the untimed ARM (notmo): rel_q excludes armed & notmo unconditionally, the edge rebases the stamp; no hidden counter, no defect. run_pair P7: start bit at 300 / 33,132 / 65,900 / 98,668 (ARM at stamp 0: held past 2^15, 2^16, 3 x 2^15) -> 0x5A once, no fault, samples at start + 66 ... 346 identical to the control. Must-fire M_NOTMO_WRAP (a hidden 2^15 timeout) halts the lane at now = 32,768 (K11, declared), red on the three long arms, control green ; ALL 12 TIMERS TESTED 12-02: T1/T2/T5 RTL-19..21 (18b3480; T1 = V2E5), T3 RTL-12, T4 RTL-13, T6 RTL-14, T7 POS-4's A10c/A10d (0d2e886), T8 RTL-15, T9/T11/T12 79da859/36a4753/46c03a4, T10 RTL-11 (V2E4, fixed) |
| RTL-11 | Timer T10, the timestamp wrap: a WAIT whose flag is posted more than 32,768 cycles after its release (the comparator reads a past timestamp as future; up to ~0.55 ms extra stall). First test of the audit | a1 | done | RTL-10 | 91c1ce3: measured, defect confirmed and declared V2E4 (docs/V2_DEFECTS.md); run_flags arms G 32,741 / 32,840 / 40,000 resume 5 / 32,736 / 25,576 cycles after the POST (= 2^16 - G + D past 2^15; worst ~546 us at 60 MHz). FIXED b8f12e1 (Wilson 12-01, option 1: a blocked WAIT's lateness capped at 2^14): arms G 32,741 / 32,841 / 40,001 / 105,001 / 70,001 all resume 5 after the POST; G 16,380 pin trace identical to M_WAIT_NO_CAP (514 EV lines); must-fire M_WAIT_NO_CAP RED on (b) (c) (d) at the old stall |
| RTL-12 | Timer T3: a gate arm that drives a real clock stretch past the watchdog bound (not only the false-halt case) | a1 | done | RTL-10 | 52478a2: T3 = the parked lane's tick count `l_ckwdog >= CK_STRETCH_TO` (129 ticks of CK_STRETCH_PRE; 35.2 ms shipped) -> lane halts, clk_stretch_err + ovr (status bits 7, 3); matches its spec, no defect. run_ckack wd_* arms at CK_PRE 4 (bound 516 cycles of park), fram_i2c stretching a read bit: park 515 / 516 -> read completes, 5B E2 (sigrok == chip); 517 / LATE 5000 -> halt exactly 517 cycles into the park, status 0x89. Must-fire M_CK_WDOG_GT (> for >=) red on wd_p1. False halt stays run_ftflush / M_PARK_STUCK |
| RTL-13 | Timer T4: SE0 runs just under and just over USB_N_J | a1 | done | RTL-10 | 6672fa6: T4 = `usb_qual_ok = usb_se0c >= USB_N_J` (26, clock.usb_se0q_n), read in the J-rise cycle; matches its spec, no defect. run_usbaddr Q3a/b/c, the skipped reply's EOP SE0 at 25 / 26 / 27 cycles: 25 -> the IN after it lost, the lane re-arms on that IN's EOP and NAKs the next; 26, 27 -> both NAKed; no bus reset. Must-fire M_QUAL_GT (> for >=) red in Q3b |
| RTL-14 | Timer T6: USB response window, a no-reply arm past the window | a1 | done | RTL-10 | 5eb1846: T6 = the RTOP FT ARM after a token not for us, deadline = its release + resp_window (305); an edge on the deadline cycle wins the timeout pick. Matches its spec, no defect. run_usbaddr T6a/b/c, the foreign reply's edge at deadline -1 / 0 / +1: armed E + 137, -1 and 0 -> skipped as the reply (FT edge at armed + 302 / 303), +1 -> timeout to TOP; the IN after it NAKed in all three, no bus reset. A legal reply starts by E + 305. No reply at all = A13g (T7's are A10c/A10d). Must-fire M_FT_TMO_LATE (FT deadline + 1) red in T6c |
| RTL-15 | Timer T8: window counter top of range, hi = 1023 at x4096 | a1 | done | RTL-2 | a71c061: T8 = the windowed ARM's LATE, `w_cnt >= w_hi` on a 10-bit count that saturates at 1023 (hi = the ARM's 10-bit delay; the windowed ARM has no timeout of its own); matches its spec, no defect. Derived verdict cycle 4,099 + 1022 x 4096 + 1 = 4,190,212 (first x4096 tick after WIN's writeback; inside the one-tick outward band), measured exactly; T at + 2. run_window top_inside / top_at_hi / top_never (lo 2, hi 1023, x4096): B reaching the ARM at verdict - 1 -> hit; on the verdict cycle or never -> LATE at 4,190,214, one LATE notice, lane halted. Real length, ~10 min of vvp per arm (gate wall 2,688 s). Must-fire M_WIN_HI_GT (> for >=) red on top_never. Top arms in test/run_window_top.py (CI-only, shard trace; 4f96359, GATE window-top PASSED 2,447 s); run_window back to 206 s |
| RTL-16 | Window counter EARLY vs LATE made host-distinguishable IF CHEAP, through an existing readout path and no new status bit (e.g. a reason written on the timeout path the way OBSERVE writes RX, or the cheapest existing route). Report its area and confirm it adds no logic in the PIT's congested block. If there is no cheap route: ship as is, and the ISA table says EARLY and LATE share the timeout path and look the same to the host (Wilson 12-01). BUILT 12-01 as an RX kind-6 notice: every fired window frames {early, 0000, lane} through the serialiser's existing notice path (kind 6 was free; kind 5 is the USB reset notice); one pending + one early flop per lane; no new status bit; nothing in the PIT block (engine outputs + serialiser only). run_window checks side and lane on every fired case and no notice on a hit; must-fire M_WIN_NOTE_SIDE. OWED: its area from synthesis | a1 | done | - | 27691ff -- RX kind-6 notice {early, 0000, lane}; run_window checks side and lane |
| RTL-17 | CAN SJW clamp: its must-fire (a noise / glitch stimulus the clamp must hold against); two unkillable CAN mutants (every-edge resync, no clamp) were removed rather than left unkilled. DONE 12-01: tb_recv takes a glitch (+GBIT/+GOFF/+GLEN); run_can's GLITCH arm (good frame, ERR -15, 4-cycle dominant spike 55 cycles into wire bit 28) passes 8/8, CRC15_OK 1; new mutant M_CAN_NO_SJW (full phase jump) re-anchors to 115 of a 118.2-cycle bit, skips a bit, reads byte 3 0x3c, CRC15_OK 0 -- red. Every-edge resync stays removed: its rise and fall pulls cancel under the clamp, a kill needs an asymmetric-edge stimulus. | a1 | done | - | 6025bb9 -- run_can PASSED (glitch 8/8; M_CAN_NO_SJW red); mutant-arms PASSED |
| RTL-18 | Window counter blind interval (Wilson 12-01): WIN carries B's pin / level, one snapshot flop + one compare per lane, EARLY at the arming; must-fire M_WIN_NO_BLIND; run_window arms blind (EARLY at the arming) and rest (no fire, LATE at hi). PLACEMENT (agent 2's proposal on Wilson's ruling): WIN, A's LEVEL, then the windowed ARM -- pe_isa accepts it (and the adjacent form); arm blind_a: WIN before A, B 5 cycles after A -> EARLY. Agent 2's P1 emits this order; the ISA table then states only the out-and-back toggle as invisible | a1 | done | - | 1741fc1 (blind interval, M_WIN_NO_BLIND), 31fdcc0 (placement); run_window |
| RTL-19 | Timer T1: the plain ARM timeout at deadline - 1 / deadline / + 1 | a1 | done | RTL-10 | 18b3480: T1 = deadline = the ARM's release + delay (the writeback adds it); the first pick naming the still-armed lane halts it (l_timeout, status bit 3). run_arm2 T1a/b/c, lane 1, timeout 200 (armed 122, deadline 319 = armed + 197): -1 -> edge path (out = capture + K 16); ON the deadline the TIMEOUT wins -- halt at 320 though the edge was captured that cycle; +1 -> halt at 320. Differs from FT (edge wins) and from the ST_IDLE comment's premise: declared V2E5 (docs/V2_DEFECTS.md, 3 options, lean 1: edge wins as FT), RTL untouched, fix decision pending. Must-fire M_ARM_TMO_LATE (plain deadline + 1) red on T1b ; V2E5 FIXED 6eec010 (Wilson 12-02, option 1: the edge wins): the plain halt gated on the lane's own arm_hit[winner]; T1b flipped to the edge path (capture 319, out 335 = T1a + 1), T1a / T1c / T2 unchanged; must-fires M_ARM_TIE_TMO (the old halt) red on T1b only, M_ARM_TMO_LATE now red on T1c; images of record: no plain timed ARM (no tie possible); v1 keeps it, V1_ERRATA E3 |
| RTL-20 | Timer T2: the FALLTHROUGH ARM timeout at deadline - 1 / deadline / + 1 off the USB lane | a1 | done | RTL-10 | 18b3480: same deadline as T1; T6 (RTL-14) covers the USB lane's FT ARM, so run_arm2 T2a/b/c add the generic lane-1 boundary: -1 and the deadline -> edge path (PC+2, out = capture + K); +1 -> falls through at 320, the edge lost, lane live. Matches its spec (ArmFT: the edge wins its own cycle), no defect. M_FT_TMO_LATE red on T2c too |
| RTL-21 | Timer T5: SE0 runs of N_RST - 1 / N_RST / N_RST + 1 | a1 | done | RTL-10 | 18b3480: T5 = `usb_se0c == N_RST - 1` on an SE0 cycle -> one usb_brst; N_RST 253 at 60 MHz (4000 ns at the band edge). run_usbrst R4a/b/c, one SE0 at 6000 on a quiet bus: 252 -> no reset, no notice; 253 / 254 -> one reset at SE0 + 256 (N_RST + 3) and its notice 2 later, judged exactly. Matches its spec, no defect. R4's N_RST - 1 SE0 at 3000 overlaps the device's NAK (TX 2390..3150; even N_RST + 10 resets nothing there), so its negative half was vacuous; R4a now carries it. Must-fire M_RST_EARLY (reset one SE0 cycle early) red on R4a |

### Poset

| ID | Item | Owner | State | Blocked by | Evidence |
|---|---|---|---|---|---|
| POS-1 | Window counter lowering: compile.py emits WIN + windowed ARM; POSET_SPEC.md "The lower bound"; M_PC_WITHIN_LO_PASS flips (lo > 0 without a datasheet bound now compiles; the lowering with WIN dropped must be red); +-J = 2 band; bounds rounded outward by one tick UNBLOCKED 12-01: OD-1 / OD-2 settled; agent 2 starts P1. P3 (the band refusal) follows OD-3. | a2 | in progress | - | - |
| POS-2 | FT edge-path refusals (HALF+FT; SHIFT / SHIFTIN / SHIFTI as the FT edge path's first word): KEPT (desk, 12-01) with the narrower reason -- the slot buffer fetches the edge word first, but the flush branch for "edge word absent" is reached in coverage. Write the narrower reason into pe_isa's refusal text | a1 | not started | - | - |
| POS-3 | Lift the POS-2 refusals only with a proven ready-by-edge bound, must-fires flipped (certification) | a1, a2 | blocked | RTL-6, LATER (certification) | - |
| POS-4 | USB token swallow (timer T7): the handshake wait after our DATA is a plain ARM with no window, so the next SETUP can be swallowed. Fix = image change to usbdev_dev and usbdev_fpga (allowed, Wilson 12-01); flip run_usbaddr A10c. BLOCKED: the natural fix (an FT ARM on the host's SOP inside the response window, edge path receiving the ACK) puts a SHIFTIN as the FT edge path's first word -- the refusal kept 12-01 (POS-2). Route is OD-12. Conditions: the two images stay byte-identical to each other; all 19 run_usbaddr scenarios re-run with the host-timing shifts; an FT ARM must not create an FT-at-FT placement (check 27 and the loader would refuse it); the change and its reason recorded in this file. The board witness on real hardware comes later with the FPGA build (HW-3) RULED 12-01 (OD-12): route (b) -- lift the refusal for the USB lane only with the ready-by-edge bound on the slot buffer, a must-fire, all 19 run_usbaddr scenarios; (c) only if the bound cannot be shown. DONE 12-01 (route (b), branch a1/pos4): the handshake wait is an FT HALF ARM on the host SOP (window resp_window = 305 cycles; timeout -> TOP, edge -> the two receives). Reason: the windowless wait swallowed the host next token after a transaction it did not handshake. Bound (cycles after our SE0->J, 60 MHz): FT ARM captured <= 2 + 3 + D* 20 + B 8 + l_refill 4 = 37; edge word <= 37 + slot_wait_base 3 + l_refill 4 = 44 (+16 per other ARM lane); host SOP >= TIPD 78; margin 34. Measured on all 19 run_usbaddr scenarios: edge word lands 51-52 cycles before arming, min 104 before the edge. pe_isa lifts HALF+FT and the SHIFT-class edge word only on USB_LANE alone, with a USB receive at PC+2 and no ARM on another lane (pos4_lift_problem); run_arm2 pos4_* cases keep every other placement refused. lane_cert certifies the lifted PC+2 with floor 0. Must-fires: M_HS_PLAIN (the old wait) red in A10c; M_FT_USB_NORAISE red via the new FTUSB engine check. A10c retimed to the host earliest next token (18 bit times) and flipped (SETUP now ACKed); A10d late ACK added. usbdev_fpga regenerated, byte-identical to usbdev_dev; no FT-at-FT placement. | a1 | done | - | 0d2e886 (POS-4 route (b)); run_usbaddr, run_usbrst, run_arm2; check 20 exemption (Wilson 12-01): word 90 of usbdev_dev / usbdev_fpga exempt by name on route (b) bound 44 vs TIPD 78 (must-fire M_LC_RB_BOUND_FAIL); option 3 is LATER-25 |

### Defects and CI reds

One fix batch, pushed as soon as it passes pre-push, independent of the window counter.

| ID | Item | Owner | State | Blocked by | Evidence |
|---|---|---|---|---|---|
| DEF-1 | Every scratch-image writer registered in SCRATCH_GENERATORS (CI writers green on the push run) | a1 | done | - | 7bca6dc, 0a5df49 |
| DEF-2 | corpus_trace monitor asserts (FLAG1 / SLOTRAISE / TAGSTALE) all fire at time 8000 naming a nonexistent "lane 5" and "24 POSTs": monitors reading unreset / X state, not engine behaviour. Confirming sim pending FIXED 12-01 on a1/defects 9c234c2 (to merge): the cause was monitors reading pre-reset state (Verilator's random start-up); every pe_engine ASSERT gated on reset-seen; 0 asserts on 8 seeds, M_FLAG_POST2 still fires. | a1 | done | - | 3a8f49d -- monitors gated on reset-seen; 0 asserts on 8 seeds |
| DEF-3 | branch_check red, undiagnosed | a1 | not started | - | - |
| DEF-4 | lockstep red, undiagnosed | a1 | not started | - | - |
| DEF-5 | usbaddr red, undiagnosed | a1 | not started | - | - |
| DEF-6 | u_eng.fix unreset bits: "2 unreset bits under fix, expected 1" | a1 | done | - | not red: the messages are the gate's planted cases; GATE reset-audit PASSED in all 6 logs at 0a5df49 |
| DEF-7 | slang_lint: FIRST verify the cause (Nathan 12-01) -- the gate is already declared STALE for WidthTruncate / ConstantConversion in pe_pit_s12, yet CI is red; the suspect is SignCompare x3, a class the declaration does not cover. Then explicit widths / signedness in pe_pit_s12, proven unchanged by formal equivalence CAUSE VERIFIED 12-01: 15 excess warnings OUTSIDE pe_pit_s12 (pe_engine.v, the slot-buffer code of 11-22), which the W1 scope never excused. Sized explicitly; lint 0 errors, nothing outside the excused module, the gate reads STALE-declared. Formal equivalence (model/rtl_equiv.py, width edits only) running. EQUIVALENCE 12-01: model/eqsplit (local, WSL) on the width edits + the guard form vs 72a54a1: PROVEN (16,116 cells, equiv_status -assert); must-fire NOT PROVEN (1 cell). | a1 | done | - | a198b7a (widths; slang pins 0; must-fire re-anchored) |
| DEF-8 | select_copies: diagnose the "nokeep" arm (10 nets reach groups A / B / D) DIAGNOSED 12-01: its only red was b6's STALE record (it reads b6_slack.problems() directly). Now shares b6's declared-stale verdict (b6_slack.declared_stale). The nokeep arm was always ok. | a1 | done | - | 5e00ea4 -- select_copies shares b6's declared-stale verdict |
| DEF-9 | b6_slack: declare DEFERRED in stale_records.DECLARED (owner a1, green by the harden of record) BUILT 12-01: declared in stale_records with its debt owner; b6_slack prints the declared STALE (red under PE_TAG=1); its pre-push debt row became a plain prepush row. | a1 | done | - | 5e00ea4 -- b6_slack declared; STALE normally, red at the tag |
| DEF-10 | ln1_record red: read the reason DIAGNOSED 12-01: five Lean files (Close, DStar, HoldRun, Refine, Replay) moved outside step 2's declared change set, so the stale check FAILs before it can say STALE. Fix = AMENDMENT 21 naming them (drafted, checked in Python). | a1 | done | - | 5e00ea4 -- AMENDMENT 21; GATE ln1_record STALE (declared), rc 0 |
| DEF-11 | part1_param_contract red: read the reason FIXED 12-01 on a1/defects 876abc4 (to merge): 15 / 18 / 23 flagged by the literal scan are an opcode, a shift and field numbers -- count-ok markers; GATE part1-params PASSED. | a1 | done | - | f45f1cc -- count-ok markers; GATE part1-params PASSED |
| DEF-12 | gate_macro_inputs: 1200 s timeout | a1 | in progress | - | Measured 44 s locally (12-03, same oss-cad-suite 2026-09-30) vs >1200 s with no output in CI 46741389478 / 46855738363: not a cap problem, so the cap stays. The gate now line-buffers, times each yosys arm and caps each at 480 s, printing yosys's log tail -- the next CI run names the stalled pass; the fix follows from that. |
| DEF-13 | fpga_loader xsim timeout (seen once): read the queued full dispatch for a repeat FOUND 12-02: a second timeout (CI 46741389478 fpga shard). Probe on 0d982ed with the limit raised: the whole gate 1232 s, all four transcripts identical -- slow, not hung (RTL growth since 11-16's 940 s). | a1 | done | - | 27410fa (IV_RUN_S 3600, measured) |
| DEF-14 | M_PFETCH_NOWAIT is killed for the wrong reason | a1 | done | - | Measured 12-03 at 8937c5e: not reproduced on either of its users. run_mutants: RED of its recorded reason (clocked_conform[M]) in every CI run 12-01 .. 12-02 (46549721117, 46741389478, 46855738363: 'died of a WRONG reason: 0'); LN1 (ci/ln1_replay.py --rows 2000, local): GREEN, 72 arms each at its pinned signature, MF_nowait_m20 included (pst at row 5 -> 6). Not run on the pre-DEF-18 monitor, so DEF-18 is not claimed as the cause. |
| DEF-15 | An "after lock" class in stale_records that PE_TAG=1 lets through, with its own must-fire (pass_token.py reds every STALE at the tag today) | a1 | not started | - | - |
| DEF-16 | Gates that would block a merge over missing pricing (lane-cert): marked deferred, not failed | a1 | not started | - | - |
| DEF-23 | V2E6: a FALLTHROUGH ARM as a LOOP body's last word leaves l_loop mid-count on its edge exit (docs/V2_DEFECTS.md) | a1 | done | - | b93018e (12-03, option 2): the skipping FT edge exit clears l_loop (l_lpw); run_arm2 V2E6 arms ctl / iter1-4 exact, M_V2E6_NOCLEAR red on iter2-4; the temporary guard (2d6f4f3) removed. Step 3 (general break) deferred (Decisions). |
| DEF-18 | tr_mon.v decodes the opcode with 3 bits (v2 opcodes are 5): hkind and oos bit 2 mislabel ops 8 and up; LN1's replay reads hkind (found by a2, 12-01) | a1 | done | - | d282685 (12-03): the opcode / pin widths are read from the engine ($bits of a_op / a_pin), not typed. Wider than ops >= 8: the old decode read op[4:2], so EVERY head was mislabelled. A/B on stress_image (20,000 rows): old hkind 0 everywhere, oos bit 2 on 120 rows; fixed: lanes 0-1 2/3 ordinary + 1/3 looping re-arm (LEVEL, LEVEL, REARM lvl 1), lanes 2-4 chaining re-arm on every row (a lone REARM lvl 0), oos bit 2 on every row -- as the program says. LN1's record re-run (LATER-5) must use it. |
| DEF-19 | pe_asm called git twice per assemble for pyRTA provenance (agent 2): the verdict is now cached once per process in model/a2/pyrta_src.py (the self-test path untouched) | a1 | done | - | c9378ae -- pinned_pyrta verdict cached per process |
| DEF-20 | 27691ff used e_win_fire before declaring it (src/project.v, slang UsedBeforeDeclared, blocked the push): declaration moved up | a1 | done | - | 47ab165 -- e_win_fire / e_win_early declared before use |
| DEF-21 | Registry gates for today's RTL: gate_mutant_arms (10 new mutants), gen_op_reads (7 new field reads), gate_stored_numbers (6 new constant tables) -- the three reds that blocked the 27691ff push | a1 | done | - | a0394a6 -- mutant-arms, op-reads, stored-numbers PASSED |
| DEF-22 | yosys CHECK before any harden (source: harden 46847969781 J1 -- a shared `integer wn_k` in a comb + a clocked block was a two-driver reg, LibreLane quit at Yosys.Synthesis' check; fixed 0d982ed): model/gate_yosys_check.py runs the flow's view (info.yaml sources, config.json + flow defines, -sv, hierarchy -check, proc, check -assert) as a pre-push gate; must-fires: the 12-01 defect re-planted and a synthetic shared integer, both red | a1 | done | - | 5ded6c7 -- GATE yosys-check PASSED, ~11 s; both plants red with the conflicting-driver warning |
| DEF-17 | Push the fix batch (DEF-2 to DEF-16 as they land) once pre-push passes | a1 | not started | - | - |

### Verification once on the final RTL

| ID | Item | Owner | State | Blocked by | Evidence |
|---|---|---|---|---|---|
| VER-1 | v1-era generators ported and registered now (desk): run_param_points, run_csat, run_spl_compare | a1 | not started | - | - |
| VER-2 | Run the VER-1 generators once with the re-sweep; retire run_spl_compare with the reason if it only compares the replaced single / double buffer | a1 | not started | VER-1, VER-3 | - |
| VER-3 | One coverage re-sweep: + the 32-point long-gap arm, + the 46 divider-bit points (a reaching test or a written proof each), + the new blocks' points | a1 | not started | RTL finished (RTL-1 to RTL-15) | - |
| VER-4 | One full dispatch | a1 | not started | VER-3 | - |
| VER-5 | ft_k6 probe, in a gap | a1 | not started | - | - |
| VER-6 | run_i2c and run_recert ported to Verilator when next touched (Wilson 11-12b) | a1 | not started | - | - |

### Physical

| ID | Item | Owner | State | Blocked by | Evidence |
|---|---|---|---|---|---|
| PHY-1 | Congestion gate on the finished RTL; if it fails: density, then a switch-off rung (EN_PIT is Nathan's call, OD-8) | a1 | not started | RTL finished | - |
| PHY-2 | Clock-recovery lanes decided by the ONE congestion gate on the finished RTL (Nathan 12-01: finish the RTL first): two configs (lanes 1-4; CAN lane only) vs the V0 control; default lanes 1-4 if it passes with room for CAN, the window counter and the hot-strip fixes. Window-counter lane mask sized the same way | a1 | not started | PHY-1 | - |
| PHY-3 | PIT placement constraints, only if PHY-1 needs them | a1 | not started | PHY-1 | - |
| PHY-4 | Soft lock of the RTL: 2026-12-18 (Nathan 12-01; replaces the 12-11 freeze in Wilson's 11-24 ruling) | a1 | not started | PHY-1 | - |
| PHY-5 | Harden of record on GitHub harden.yml: coefficient, full route, sign-off (setup / hold all corners, DRC 0, LVS, precheck, gate-level sim) | a1 | not started | PHY-4 | - |
| PHY-6 | Timing re-measured on the harden of record: clears b6_slack and the flow-config / timing records. watch: the V2E4 WAIT lateness cap (ts_n mux -> rel_q / key_q), Wilson 12-01 | a1 | not started | PHY-5 | - |
| PHY-7 | Measured headroom recorded | a1 | not started | PHY-5 | - |
| PHY-8 | Structural checks (CDC-Q, macro inputs) also on the LibreLane netlist; any difference from the generic netlist is a stop-and-report (Wilson 11-12) | a1 | not started | PHY-5 | - |
| PHY-9 | Tiny Tapeout GDS action + submission | a1, Nathan | not started | PHY-6 | - |

### Hardware / bench

| ID | Item | Owner | State | Blocked by | Evidence |
|---|---|---|---|---|---|
| HW-1 | v2 FPGA build | a1 | not started | RTL finished | - |
| HW-2 | Board re-witness on the v2 bitstream: I2C FRAM, 1-Wire (regenerated images) | a1, Nathan | not started | HW-1 | - |
| HW-3 | USB enumeration on a real host | a1, Nathan | not started | HW-1, POS-4 | - |
| HW-4 | TT board clock accuracy for USB (+-1.25 %; the chip's ppm is provisional) | Nathan, a1 | not started | - | - |
| HW-5 | PA100T oscillator accuracy at the bench (the FPGA's ppm is provisional) | Nathan | not started | OD-7 | - |
| HW-6 | Pico SPI rig, if it stays in the v2 bench | Nathan, a1 | not started | OD-11 | - |
| HW-7 | A window bench peer that drives B | a1 | not started | RTL-2 | - |

### Deferred until after the lock

Certificates, Lean, pricing and host tooling. Their gates are DEFERRED at the
lock tag, not failed.

| ID | Item | Owner | State | Blocked by | Evidence |
|---|---|---|---|---|---|
| LATER-1 | A2 re-certified at 60 MHz, incl. USB's data-dependent receive length | a2 | not started | PHY-4 | - |
| LATER-2 | Each image's certified J (incl. the branch-image lift) | a2 | not started | PHY-4 | - |
| LATER-3 | Lean `hold`: the self-timed case | a2 | not started | - | - |
| LATER-4 | portNextB anchors (J proof P3 / P4, Step.lean) | a2 | not started | RTL-6 | - |
| LATER-5 | LN1 record re-run + LN1 replay rework | a1, a2 | not started | PHY-4 | - |
| LATER-6 | W sweep (run_w_sweep --full) | a1 | not started | PHY-4 | - |
| LATER-7 | CE5 re-certified, freeze re-pinned | a1 | not started | PHY-4 | - |
| LATER-8 | Phase coverage re-recorded | a1 | not started | PHY-4 | - |
| LATER-9 | Harden / timing records re-bound | a1 | not started | PHY-5 | - |
| LATER-10 | Pricing for the window counter, clock recovery and CAN (release bounds both fail sides, band, WIN dispatch kind; recovered-receive lane-cert terms; CAN ACK reflex deadline; can_rx dispatch kind) | a2 | not started | RTL-2, RTL-4, RTL-5 | - |
| LATER-24 | Pricing the can_rx dispatch kind (n + floor((4+n)/5)) and the recovered receive's lane-cert terms | a2 | not started | PHY-4 | - |
| LATER-11 | run_jlane (pricing) | a1, a2 | not started | PHY-4 | - |
| LATER-12 | price_j_sweep (pricing) | a2 | not started | PHY-4 | - |
| LATER-13 | run_cktx v1 arm: rebuilt on a v1 builder + bench, or retired to the v1 record | a1 | not started | - | - |
| LATER-14 | Window J cost on D*-spaced lanes + the C10 `continue` re-run | a2 | not started | RTL-6 | - |
| LATER-15 | The validator, host-side, through the golden checker | a2 | not started | - | - |
| LATER-16 | Track 0: the 13 protocols as images on unchanged RTL | Nathan | blocked | OD-6 | - |
| LATER-17 | RPL | a2 | not started | - | - |
| LATER-18 | Host encoder library | a2 | not started | - | - |
| LATER-19 | k-tails | a2 | not started | - | - |
| LATER-20 | sigrok export / host-side protocol ID | a2 | not started | - | - |
| LATER-21 | README / V2_STATUS refresh | a1 | not started | - | - |
| LATER-22 | Jane Street write-up | Nathan | not started | - | - |
| LATER-23 | run_poset_compile: 1800 s watchdog; whether a2/proofs-host has poset work this branch lacks (a2's P15, read-only git, awaiting Nathan's go to a2) | a2 | not started | - | - |
| LATER-25 | Lean restart theorem (RestartB.restart_runBK) extended to POS-4 route (b) lifted words (edge word kept at the flush), then gate_lane_cert check 20's RESTART_EXEMPT removed (Wilson 12-01, option 3) | a1 | not started | POS-4 | - |
| LATER-26 | lane-cert + Lean deadline model: deadline inclusive, matching V2E5's fix (Wilson 12-02) | a2 | not started | - | - |

---

## Decisions

One line each, dated. Newest first.

- 2026-12-04 Wilson (option b): HOLD ITEM CLOSED -- +0.049 ACCEPTED for the record. Confirming harden j4 47438795544: sign-off fast hold +0.049 (+0.011 without the step, j4 47335716415), same fit; the step stays as it ran (hold only, margin 0.10, incremental re-route). Residual loss (local endpoint diagnosis, step output vs routed sign-off): the 0.0136 ns mean parasitic gap chip-wide, plus one launch clock branch that detailed route sped up by ~0.048 ns vs the global-route estimate (_72472_, _69751_, _72471_; skew +0.039..+0.047). Scoped margin REJECTED: clock-tree buffer names do not survive a re-run of CTS. 0.15 step margin REJECTED: ~2,030 endpoints buffered to fix 3. GATE FOR THE HARDEN OF RECORD: sign-off hold positive at every corner passes; fast hold under +0.03 -> stop and report the worst five with the same skew / data / CRPR split; otherwise record it and move on.
- 2026-12-04 Wilson (option a): CONFIRMING HARDEN of the second hold pass = j4 47438795544 (9e16ccd, no cfg override). Every gate passed: J1 54.69 %, J2 55.77 % (GRT usage 56.86 %), J3 55.78 %, DRT 32,674 -> 0, antenna 0, gl_test and precheck pass; sign-off setup fast / slow / typ +10.10 / +3.89 / +8.49, hold +0.049 / +0.270 / +0.180. The step reproduced the local test to 4 decimals on GitHub (fast -0.0058 -> +0.1001, 56 violators, 61 buffers, 0 left, area 673,838 um^2). Sign-off fast hold +0.011 (j4 47335716415, no step) -> +0.049 at the same fit: the step STAYS (the 'default = no step' is off). +0.049 passes the tool's hold check at every corner with the 5 % derate; the +0.05 line is Wilson's comfort margin, not a sign-off gate, and 0.001 under it is accepted for the record. Open: 0.051 ns lost between the end of the step (+0.1001) and sign-off (+0.049), ~4x the measured 0.013 parasitic gap, i.e. at detailed route or after. Endpoint diagnosis on Nathan's go (local sign-off STA, 1 core): same clock-recovery endpoints with clock skew -> the step's OWN hold margin 0.10 -> 0.15 (global margins unchanged), sized in the local replay, riding in the harden of record after the lock; data-path or spread -> stop and report. No post-detailed-route hold repair (an ECO outside the TT flow).
- 2026-12-04 Wilson ("second hold pass is in for the harden of record"): CAUSE -- OpenROAD.ResizerTimingPostGRT repairs setup, then hold, then legalises and re-runs global route; that re-route grows clock skew by ~0.12 ns on a few flop-to-flop paths (10 clock-recovery rr_tq / rean_tq endpoints + 1 u_s0.m_ans) and nothing re-checks hold after it. FIX -- Project.HoldRepairPostGRT (librelane_plugin_hold_postgrt.py + rsz_hold_postgrt.tcl, src/config.json meta.substituting_steps "+OpenROAD.ResizerTimingPostGRT"): a second, hold-only repair after the re-route, same arguments, margin 0.10 and corners as the first pass, no setup repair, then legalisation (dpl) and an INCREMENTAL re-route (global_route -start_incremental before the repair, -end_incremental after dpl; Wilson 12-04 option 1) so only the nets the repair and legalisation touched are re-routed and the clock routes stay as the repair measured them; logs worst hold and setup per corner before, after the repair and after the re-route, plus violator and inserted-cell counts ([HOLD2] lines). It does NOT re-route at its start (only if the database carries no routes, as STA's corner.tcl): a fresh route is a different route -- the first local try started from typ +0.179, not the +0.110 the flow's own STA saw; with the stored routes the start matched replay P3 to 0.0001 ns. LOCAL TEST of the step on j4 47335716415's step-06 database (worst hold fast / typ / slow): before -0.0058 / +0.1103 / +0.3105 (4 violators); after the repair +0.1001 / +0.2023 / +0.3812 (56 violators found, 61 buffers); after dpl + incremental re-route +0.1001 / +0.2023 / +0.3812, 0 violators, slow setup +3.195, area 673,838 um^2; 3,509 of 45,494 nets re-routed + 61 new, 3 of 467 clock nets. A FULL re-route at the end instead gave +0.0773 / +0.1855 / +0.2500 (option 2, the fallback; projected sign-off ~+0.064). Ruled out: a repair/re-route loop (each re-route can move clocks again). 61 vs the replay's 49 buffers: noise, no action. NUMBERS (local replay of j4 47335716415's post-GRT step, which reproduced the run; worst hold fast / typ / slow, slow setup, area um^2): after the first hold repair (P2) +0.100 / +0.203 / +0.381, +2.959, 672,842; after the re-route (P3) -0.006 / +0.110 / +0.311, +3.195, 672,842; after the second pass + dpl + re-route (P4) +0.099 / +0.202 / +0.370, +3.023, 673,838 (56 violators, 49 buffers, +0.15 % area; 0 fast endpoints under +0.05; the 11 endpoints +0.22 to +0.37). Chip-wide P2 -> P3 over 4,447 fast endpoints: 134 lost > 0.05 ns, 78 lost > 0.10 ns, clustered at the SRAM macro corner (100-um cell (0,0): 38) and at x 800-1000 / y 0-200 (23 + 8 + 6). SRAM input pins lost up to 0.36 ns (A_ADDR[7] 0.945 -> 0.587, A_ADDR[3] 0.213, A_DIN bits ~0.157) and keep >= +0.5 ns: noted, no action. Margins UNCHANGED: hold uncertainty 0.10, post-routing hold margin 0.10, post-CTS 0.0, 5 % derate, setup uncertainty 0.25; the scoped-margin fallback is shelved unless a real run disagrees with the replay. CONFIRM: one harden before the 12-18 lock (Nathan's go, GitHub idle, nothing else in flight); pass = fast sign-off hold >= +0.05 (replay estimate ~+0.086) and every other gate as before; under +0.05 or the step breaks the flow -> stop and report, and the default stays (ship without the step, cushion documented).
- 2026-12-04 Wilson (hold analysis of the fit layout, j4 47335716415; local sign-off STA reproduces the run: fast +0.0109, typ +0.1225, slow +0.2672): (1) CORRECTION ON RECORD -- the 0.08 ns 'routing-to-sign-off gap' (11-13) behind the margin rule is REATTRIBUTED: the measured parasitic gap (fresh post-GRT STA vs extracted sign-off) is 0.013 ns mean over 4,016 fast endpoints (median 0.012, range -0.075 .. +0.068); the rule stays (line + measured gap + 0.02) with the corrected gap. (2) The 11 fast endpoints under +0.05 are flop -> flop; 10 of 11 are clock-recovery re-anchor registers (g_rec[1..4].rr_tq, rean_tq), 1 is PIT stage 0 (u_s0.m_ans); no SRAM path; no RTL change. (3) WITHDRAWN (Wilson's own hypothesis, wrong): 'the hold repair sees only the typical corner' -- RSZ_CORNERS = None falls back to STA_CORNERS (fast, slow, typ; librelane steps/openroad.py ResizerStep) and the repair log loads all three. Leading candidate now: the hold repair's -setup_margin 4.0 blocks the fix on paths near the +3.98 ns worst slow setup (setup-margin check go). The post-routing hold margin stays 0.10.
- 2026-12-04 Wilson: FULL v2 FITS -- fallback j4 47335716415 (7d144e0; hold uncertainty 0.10 P&R + sign-off, post-routing margin 0.10, post-CTS 0.0) is ACCEPTED AS THE FIT PROOF and replaces SPL=1 as the configuration expected to carry to the lock (SPL=1 stays on file as the fallback). J1 54.69 %, J2 55.69 %, GRT 56.86 % ovf 94, DRT per pass 32,342 / 17,321 / 16,250 / 649 / 38 / 0 / 703 / 139 (progress gate passed), sign-off setup fast +10.09 / slow +3.98 / typ +8.57 ns, hold fast +0.011 / slow +0.267 / typ +0.123 ns; precheck and gate-level test PASS. Fast hold is under Wilson's +0.05 line (his margin over the tool's pass line): NO fix on this layout (not the layout of record); a local sign-off STA of the J3 design gives the endpoint list and the GRT-to-sign-off gap for one config choice for the harden of record.
- 2026-12-04 Wilson ("fallback go"): the confirming j4 at 0.15 / 0.15 (47247798382, 87b1f3d) failed J3 -- J1 54.72 %, J2 60.0 %, GRT usage 56.8 % overflow 91, DRT per pass 44,670 / 26,874 / 24,980 / 7,606 (pass 3 > 5,000). FALLBACK: hold uncertainty 0.10 (P&R and sign-off, src/hold_signoff.sdc), post-routing hold margin 0.10, post-CTS 0.0; derate, setup uncertainty and the J1 / J3 gates unchanged; the progress gate is NOT relaxed. If DRT fails again: stop and report; the next rung is SPL=1 as the configuration of record -- Nathan's call (it changes the feature set). If DRT passes but sign-off hold misses +0.05: stop and report the endpoint list before any fix. CORRECTION ON RECORD: the 12-03 desk area table under-predicted J2 by ~4 points at 0.15 (56.2 % predicted, 60.0 % measured); read its 0.10 estimate (55.0 %) as 55-57 %.
- 2026-12-03 Wilson (confirming j4 J1 miss, option 1): post-CTS hold margin PL_RESIZER_HOLD_SLACK_MARGIN 0.1 -> 0.0 (within the ruling that post-CTS repair may stop lower). j4 47214126411 (5b1a7dd, hold 0.15) stopped at J1: utilisation 58.29 % > 58 %, area 704,266 um^2 after the post-CTS repair. Unchanged: hold uncertainty 0.15 (P&R and sign-off), 5 % derate, post-GRT hold margin 0.15 (line + measured gap + 0.02), setup uncertainty 0.25; the J1 58 % gate STAYS. If DRT fails, the pre-ruled fallback is 0.10 / +0.10: stop and report before taking it. Coverage sweep per-arm cap 900 -> 2700 s (tb_pit s12_long under concurrent modes), batched with push 5.
- 2026-12-03 Wilson (post-routing hold margin): GRT_RESIZER_HOLD_SLACK_MARGIN = 0.15 (replaces Nathan's "margin .20" earlier today and Wilson's fixed +0.05 guard). P&R and sign-off both use hold uncertainty 0.15 (the same SDC, confirmed), so the margin covers only the routing-to-sign-off parasitic gap plus a cushion. RULE: margin = the sign-off line (+0.05) + the MEASURED gap + 0.02. Not 0.10: by the only measurement (11-13: GRT 0.10 -> +0.021 at sign-off) it fails the line, and a failed j4 costs hours near the lock; not 0.20: more cushion than the gap needs. The confirming j4 RE-MEASURES the gap on the current RTL (fast-corner hold-critical endpoints: post-GRT estimated slack vs sign-off slack). If sign-off lands under +0.05, the next run uses the measured gap + 0.02; if well above +0.10, the margin comes down on the harden of record.
- 2026-12-03 Nathan ("margin .20"): GRT_RESIZER_HOLD_SLACK_MARGIN stays 0.20 under the 0.15 hold setting -- the post-routing repair aims at about +0.10 ns AT SIGN-OFF: the 11-13 calibration (config.json) measured GRT margin 0.10 -> +0.021 at sign-off (under the +0.05 line) and 0.20 -> +0.10, i.e. ~0.08 ns lost between the GRT estimate and sign-off extraction.
- 2026-12-03 Nathan (hold sign-off): HOLD UNCERTAINTY 0.15 ns at sign-off AND in P&R (src/hold_signoff.sdc, named as PNR_SDC_FILE and SIGNOFF_SDC_FILE in src/config.json); setup uncertainty stays 0.25; the 5 % OCV derate (-early 0.95 / -late 1.05) at every corner, the +0.05 ns hold line at every corner and the post-routing guard band of +0.10 stay. WHY: clocks are propagated after CTS (real skew measured, 0.19 ns typ); jitter largely cancels on hold paths; variation is covered by the 5 % derate; the 0.25 is the PDK's unvalidated sky130 placeholder ('FIXME: A bit random ... from sky130', IHP libs.tech/librelane config.tcl; tt-support-tools sets neither). DESK TABLE (pre-repair multi-corner STA of 4faf044's CTS database, sign-off SDC; each endpoint's worst corner; area from the measured ~74k um^2 that reached +0.10 at 0.25, ~0.17k um^2 per ns of deficit): u 0.25 / +0.10: 3,867 endpoints, 428 ns, ~74k um^2, 60.9 % (measured); 0.25 / +0.05: 3,402, 248 ns, ~43k, ~58.3 %; 0.15 / +0.10: 2,359, 102 ns, ~18k, ~56.2 %; 0.15 / +0.05: 371, 19 ns, ~3k, ~55.0 %; 0.10 / +0.10: 371, 19 ns, ~3k, ~55.0 %; 0.10 / +0.05: 94, 10 ns, ~2k, ~54.9 %. Every SRAM hold path stays buffered in every row (70-74 endpoints). NOT 0.10: ~1.2 points more for less margin on a chip that cannot be fixed after fab. CONFIRM: one full-v2 j4 at this setting (pass = hold >= +0.05 every corner, DRC 0, DRT within its gate); if DRT fails, next is 0.10 / +0.10, not a feature cut. The SPL=1 j4 (47185921826) runs on as the measured fallback.
- 2026-12-03 Nathan (N2): ADD the `!l_ckpark` guard to the USB / CAN start-of-packet writes at a park's rise, riding the next RTL change. Reachability (12-03 scan, 45 tracked images + usbdev_dev): 12 images park open-drain on lane 0 (i2c_fram_fpga, ckdegen, ckdegen2, ckdense, ckheavy, ckhold_at/over/under, ckod, ckread, corpus_all5, corpus_i2c) and set usb_new, read by nothing; 3 on lane 1 (ckdense, ckheavy, ckod) rewrite can_serr / can_crc to their reset values; 0 with a USB / CAN receive on a parking lane -- unreachable by decode (a lane's clock pin is fixed per program). The guard removes the dependence on that decode rule.
- 2026-12-03 Nathan: a bigger tile is NOT an option -- the competition caps entries at 8x4 tiles. Area closes inside the design and the flow. Hold sign-off: the guard band (post-GRT hold margin 0.25 at PnR hold uncertainty 0.10, i.e. >= +0.10 ns at the 0.25 sign-off setting) stands until the desk check (OCV derates in sign-off STA; the TT / IHP / PDK hold-uncertainty recommendation; endpoints + hold-buffer area at sign-off hold uncertainty 0.15 and 0.10) comes back; any change to the sign-off line is Nathan's, recorded here with the numbers and the reason. SPL=1 j4 dispatched for the measurement (Wilson).
- 2026-12-03 Nathan (V2E6 step 3): GENERAL LOOP `break` DEFERRED -- recorded as a candidate: `l_lph` (head address, 5 x 8 flops) + one shared range compare on the current lane's writeback, ~3-4k um^2 (~+0.3 % util). Reconsidered only if the finished fit has margin after the j4 result; otherwise it goes to the v3 list. WHY: area is the constrained resource; retry-until-success (an FT ARM's edge exit) is covered by V2E6's fix; it is an ISA change (loader, Lean model, must-fires) with writeback-path timing risk near the lock. The 10-27 break-out refusals for branches stay.
- 2026-12-03 Wilson / Nathan (V2E6 ruling): (1) TEMPORARY GUARD now -- pe_isa.loop_problems refuses a FALLTHROUGH ARM as a LOOP body's last word (its edge path, PC+2, leaves past the LOOP word); it comes OUT when (2) lands. (2) THE FIX: the FT edge exit that skips the LOOP word clears l_loop, with must-fires: an edge exit in any iteration then re-entry gives exactly n passes; the no-edge control unchanged; an edge in the first iteration (before the LOOP word ever ran) covered. (3) Size the general version (any exit from a loop body resets the counter -> full `break`, lifting the 10-27 break-out refusals): size and risk reported, Nathan's call. (4) The guard is removed when (2) lands with its must-fires.
- 2026-12-03 Nathan ("fast-only go"): a push that changes RTL (src/**, info.yaml) plans the `fast` shard only; test / model changes keep their owning shard (ci/push_plan.py; gate_ci_budget B4 enforces it, 300-min budget check kept). WHY: the 11-25 push plan ran every shard on any RTL change -- about 14 h of serial jobs per RTL push (push 4, 4faf044) -- which was not the intended light push. CONDITIONS: before every RTL push the CI-only simulation gates run locally (mutant_kills, batch_equiv, branch_check, usbrx, usbaddr, lockstep: ~19 min) and the push report says they passed; the full suite runs by manual dispatch, once at the end (VER-4) and whenever Nathan calls for one. Replaces the 11-25 "RTL change -> every shard" rule (3f18e0e).
- 2026-12-02 Wilson: model/gate_select_copies.py RETIRED -- it existed only to hold pe_s3_opsel's per-group select copies (the b6 swap path), which efd5f63 removed with piece 3's one-cycle datapath; removed from run_gates.sh, shards.txt, prepush.txt, gate_tokens.txt, gate_meta, runner_registry, stored_numbers and test.yaml's LibreLane setup (used by it alone). b6_slack stays DEFERRED: its record is re-baselined at the harden of record.
- 2026-12-02 Wilson ("store go"): the 11-05 stage-3 SPACE RULE ("every value in a register") is REVERSED for stage 3's WORKING FIELDS ONLY -- a, b, u, v move to the store's spare half (bytes 512 + 32..63, macro rows 136..143), worked by a byte engine. Reason: the 11-05 rule protected store capacity (the golden's GCD capacity rule over 128..511) and message integrity (option (a)), not timing or the port; the engine and the PIT cannot overlap (the engine is halted in SNIFF: eng_run has ~sniff), so no fetch is ever displaced. Bytes 0..511 keep the old rule.
- 2026-12-01 Wilson: an early B in the windowed ARM's BLIND INTERVAL (between the window opening and the ARM being armed) reports EARLY -- WIN names B and snapshots its level; the ARM's writeback fires EARLY only if B moved since AND sits at the edge's target (a B resting at the target never fires). A B that toggles out and back inside the interval stays invisible: documented, its length in the ISA table now and the certificate later.
- 2026-12-01 Wilson (OD-1): window encoding accepted as built -- WIN = opcode 24, ARM count[2] = windowed. Check run 12-01: no tracked image sets count[2] on an ARM (48 images, 180 ARM words); the loader refuses a windowed ARM without its WIN.
- 2026-12-01 Wilson (OD-2): lo checked at the edge -- an early edge is a violation, taken at once, reported as EARLY (the RX kind-6 notice).
- 2026-12-01 Wilson (OD-3): one shared prescaler with outward rounding. The one-tick band is documented in the ISA table, and the compiler refuses windows tighter than the band (P3, agent 2).
- 2026-12-01 Wilson (OD-4): the window counter on all 5 lanes by default; the finished-RTL congestion gate cuts it only if needed, and that cut is Nathan's call.
- 2026-12-01 Wilson (OD-5): ARM count[3] reserved and refused at load. pe_asm already writes 0 there (11-14); the 12-01 scan found it on no ARM word of any tracked image, so nothing regenerates.
- 2026-12-01 Wilson (OD-12): USB handshake wait -- route (b): lift the SHIFTIN-first FT edge-path refusal for the USB lane only, with the ready-by-edge bound shown on the slot buffer, a must-fire, and all 19 run_usbaddr scenarios. (a) rejected (a NAK or STALL would read as success); (c) only if (b)'s bound cannot be shown.
- 2026-12-01 Nathan: pricing no longer gates a merge; a block merges on verified RTL (its tests, equivalence checks, contract must-fires firing). Lean, certificates and pricing come after the lock; a lane-cert gate that would block a merge over missing pricing is marked deferred, not failed.
- 2026-12-01 Nathan: soft lock of the RTL on 2026-12-18. This REPLACES the 12-11 RTL freeze in Wilson's 11-24 scope ruling.
- 2026-12-01 Nathan: finish the RTL first. No recovery-alone synthesis or gate before CAN; clock recovery and CAN are both built, then ONE congestion gate runs on the finished RTL (replaces the order in Wilson's 11-26 ruling; was OD-10).
- 2026-12-01: deferred gates stay deferred at the PE_TAG=1 lock tag (under Nathan's rule above).
- 2026-12-01 Wilson: one numbering, one to-do file (this one); items referred to by ID in reports.
- 2026-12-01 Wilson: V2E2 RTL backstop -- a nested FT ARM that reaches dispatch halts the lane with CONFIG_ERR (the switched-off-opcode path); must-fire via a test-only bypass; the load refusal stays.
- 2026-12-01 Wilson: the on-chip validator and the handler form (`else` to user code) are NOT in v2 silicon; the validator stays host-side via the golden checker; the handler form waits for a real program. Nathan can overturn.
- 2026-12-01 Wilson: v1-era generators ported and registered now, run once with the coverage re-sweep; run_spl_compare retired with its reason if it only compares the replaced single / double buffer. run_jlane and price_j_sweep are pricing: deferred with the certificates.
- 2026-12-01 Wilson: the window's J cost on D*-spaced lanes and the C10 `continue` re-run are certification, after piece 5.
- 2026-12-01 Wilson: b6_slack declared deferred in stale_records.DECLARED (owner a1, green by the harden of record); slang_lint is RTL work; select_copies is diagnosed.
- 2026-12-01 Wilson: an "after lock" class in stale_records that PE_TAG=1 lets through, with its own must-fire.
- 2026-12-01 Wilson: timer audit -- every timer (ARM timeout, stretch watchdog, SE0 counter, handshake wait, window counter) gets a test that runs past its timeout; the timer list first.
- 2026-12-01 Wilson: compile.py split -- a1 does the RTL and pe_isa; a2 does the lowering and POSET_SPEC.md.
- 2026-12-01 Wilson: the fix batch pushes as soon as it passes pre-push, independent of the window counter.
- 2026-12-01 Wilson: window counter EARLY and LATE stay on the ARM's one timeout path; make them host-distinguishable only if cheap, through an existing readout path with no new status bit, area reported and no logic added in the PIT's congested block; otherwise ship as is and say in the ISA table that the host sees them the same (RTL-16).
- 2026-12-01 Wilson: the USB handshake-wait fix may change usbdev_dev and usbdev_fpga, provided they stay byte-identical to each other, all 19 run_usbaddr scenarios are re-run with the host-timing shifts, no FT-at-FT placement is created, and the change and reason are recorded here; the hardware witness comes later with the FPGA build (POS-4).
- 2026-12-01 a1 (POS-4, under OD-12): the FT edge-path refusals lifted for ONE case only -- USB lane alone, a USB receive as the edge word, no other ARM lane -- with the ready-by-edge bound (margin 34 cycles, measured min 104) and the FTUSB check; every other placement stays refused (POS-2).
- 2026-12-01 desk: the FT edge-path refusals stay, with the narrower reason (POS-2); lift only with a proven ready-by-edge bound.
- 2026-11-30 Wilson: toggle limit 1,827 after PIT b2-i; every scratch-image writer registered.
- 2026-11-29 Wilson: b6's slack record is tied to the RTL it was measured on (STALE after the acc split); V2E3 fixed by clearing the walk_done pipe on !run.
- 2026-11-27 Wilson: PIT lever (b) (acc split b1, then b2-i); a1 reverted (ruling 2); EN_PIT as the PIT's fallback rung.
- 2026-11-26 Nathan: finish the RTL before any congestion sweep.
- 2026-11-26 Wilson: clock recovery re-anchors by mode -- recovered receive (NRZ) on every edge; CAN mode hard sync on SOF from idle, then recessive->dominant resync only, clamped by SJW (ISO 11898-1).
- 2026-11-26 Wilson: recovery built with a lane mask; two configs (lanes 1-4, CAN lane only) gated vs the V0 control; CAN destuff / CRC15 on one lane only; CAN on all lanes out.
- 2026-11-26 Wilson: encodings accepted -- each new meaning leaves pe_isa's refusal set with its must-fire flipped and gets its ISA-table row; CAN_LANE != USB_LANE at load.
- 2026-11-26 Wilson: CAN scope is receive, destuffing, CRC15 and the ACK slot; no error frames, no error-confinement counters; outward wording "CAN-compatible receive with ACK".
- 2026-11-25 Wilson: V2E2 refused at load for an FT ARM at an FT ARM's PC+1 / PC+2 only; a plain ARM there stays legal.
- 2026-11-25 Wilson + Nathan: the GitHub hardening pipeline (harden.yml); each push runs only the shards its diff calls for.
- 2026-11-23 Wilson: the park fix (items 1-2) and v1 erratum E2 (item 4); the park flag audit (item 3) stays open (RTL-8).
- 2026-11-22 Wilson: the J-proof and Lean port anchors are excused until piece 5 re-anchors them to portNextB.
- 2026-11-20 Wilson: the slot buffer holds one word per lane; issue at capture.
- 2026-11-19 Wilson: the v2 final batch scope -- slot buffer, symbol generator, event flags, drive + sample, clock recovery, CAN ACK slot, window counter, st_done fix.
- 2026-11-19 Wilson: fractional TX (FRAC_TX, opcode 14) is out of v2; every target rate lands on whole cycles at 60 MHz.
- 2026-11-16 Wilson: the global Metal2 reservation is a rejected lever; the configuration of record is baseline; the spread lock item moves to the final RTL, and a hotspot there gets a local lever.
- 2026-11-16 Wilson: a "fetch two" ARM bit is declined; reopen only if an image fails on charge headroom alone.
- 2026-11-15 Wilson: `within` / `else` are separate keywords; `else` is closed at {abort, continue} on today's ISA.
- 2026-11-12 Wilson: structural checks run on CI's generic yosys netlist, and also on the LibreLane netlist once that job is green.

## Open decisions

| ID | Decision | Owner | Lean / notes |
|---|---|---|---|
| OD-6 | Track 0 (13 protocols as images): a third agent, or after the RTL | Nathan | - |
| OD-7 | PA100T oscillator accuracy: how it is measured at the bench | Nathan | - |
| OD-8 | EN_PIT use (switching the PIT off) | Nathan | last resort only |
| OD-9 | Data-phase option on the self-clocked shifter (a Wilson 11-17 candidate, not built): adopt or drop for v2 | Wilson | not adopted; no RTL work until ruled |
| OD-11 | Pico SPI rig: in the v2 bench or not | Nathan | - |

## Working rules

(Nathan, 2026-12-01)

- One heavy local job at a time.
- Never watch CI: push, then the next local item; check results at a stopping point.
- Batch pushes.
- GitHub: push runs only, plus one full dispatch at the end.
- No harden until the RTL is finished.
- Report at milestones.

## Upkeep

This file is updated in the same commit as the work it records. A ruling is
recorded here before anyone acts on it. Every report starts with this file's
commit hash and the IDs of the items that changed. Only agent 1 edits it.
`model/gate_v2_plan.py` checks it: IDs unique, every `done` row carries a
commit hash, every `blocked` row names what blocks it, and every State is one
of the four.
