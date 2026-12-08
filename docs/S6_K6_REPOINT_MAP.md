# S6 repoint map: the old armed run → K6's armed run

> **STATUS 12-06 (agent 2): every "none" row has a K6 theorem** (below, with its commit). Measured against the RTL by the RTL-6 replay (section at the end). Owed: the **check** rows' one-line confirmations, TagProv.surv and KeepTag on a trace that exercises them, and the registry repoint (decisions with Nathan).

Agent 2, S5a (2026-11-29). Input to S6, Wilson's ruling point. **Nothing here is repointed yet.**
The registry (`model/rtl_contracts.py` COMPOSITION / RTL_CONTRACTS, `gate_lean_build.KEY` /
PREMISES) still names the old run's theorems, and those still build.

## Where things stand after S5a

- **K6 no longer rests on the renaming.** The RTL's step moved, with every name kept, into
  `RtlStep.lean` (`stepBR` and its parts, out of SwapRen). The flush step and the armed-run basics
  moved into `RtlStepK.lean`: rule 1, the tags, `ftk6` and `stepBKKR` from SwapRenK; `ArmNCA`,
  `disp_ne_armed`, `arms_wb` and `baseA_*` from ArmA; `rel_eq` from ArmW.
- **Only K6Quiet still imports the renaming.** It holds S0's quiet lemmas, which go through
  `simK_step` / `simT_step`, and nothing else uses them. No other K6 file imports SwapRen,
  SwapRenK or RtlRun, directly or transitively.
- **The old run, retirement stage 1 (12-08, Nathan's go):** ArmA, ChainBK, CloseBK, CloseBKSpan,
  OrderH and HfreeR deleted (no Lean dependents), with their 51 KEY names, four PREMISES entries
  and the superseded COMPOSITION `slot_on_composition`; 819 theorems at the gate. Contract prose
  repointed to K6 (`K6Close.noDec_pickO`, `K6Tag.TagProv`, `K6Keep.KeepTag`). No listed theorem now
  uses `ft_placement`, `ft_startup_order` or `edge_timing` (K10): K6 runs the RTL's own placement and
  needs no K10.
- **Stage 2 (12-08): the renaming retired.** SwapRen, SwapRenK and RtlRun deleted. Their users took
  what they needed: `ArmP` holds `stepBTR` (Python `step_btr` vs Lean: 100 random cases, 0
  mismatches, `model/diff_step_btr.py`); `FtDrop` imports `RtlStepK`; `K6Quiet`'s quiet lemmas
  rest on `stepBR_none` (with no no-swap the RTL's step IS BufEng's -- `sim_step` at the empty
  renaming, the renaming taken out). 803 theorems. `M_LEAN_SWAP_ALWAYS` is now killed by K6Wf
  (`hf6_step`, `zsel_nowb`, `zsel_cases`). `k5_timeout_survive` step 1 cites FtDrop's three
  theorems (the sims that carried `hsurv` are gone). Kept: ArmP/ArmW, ComposeB, OrderK, FlushHeld,
  HfreeB (live dependents).

## COMPOSITION `slot_on_composition`, step by step

Key: **K6** = a proved K6 counterpart, named; **check** = a likely counterpart, not yet confirmed
to state the same thing; **none** = no K6 counterpart yet (owed before the step can repoint).

| step (old theorems) | K6 | K6 theorems |
|---|---|---|
| trajectory between flushes (`trajY_runBK`, `trajY_runBK_noflush`, `kill_prov_runBK`) | K6 | `K6Traj.k6_stretch_lift`, `K6Rdy.k6_lift` |
| the restart (`restart_runBK`) | K6 | `K6Head.buf_flushT6`, `spare_flushT6`, `head_flushT6`, `held12_of_head` (the restart window at `f + 3`: head valid, buffer empty, held 1 or 2), 4690466 |
| certificate from either start (`head_late_gapT`, `pending_bound_gapT`) | K6 (same theorem) | CONFIRMED 12-06: `K6Head.head_valid_runBT6` applies the same `head_of_cert` (K6Head.lean:216, :302) to K6 trajectories lifted by `k6_liftW` / `k6_stretch_lift`; it states the same thing by construction |
| L1 cut at the last flush (`flush_cut`, `restart_head_runBK`, `stretch_after_flush`) | K6 | `K6StretchRun.stretch_after_flushA` (f040495; TagProv.ret narrowed 7e3c1eb), the cut in `K6Head.head_valid_runBT6` |
| L2 the first stretch (`stretch_first`) | K6 | `K6StretchRun.stretch_firstA` (f040495; 7e3c1eb) |
| L3 `head_valid_runBK` (`head_of_cert`) | K6 | `K6Head.head_valid_runBT6`: head valid OR armed at `t` (4690466) |
| L4 hR on a stretch (`hR_stretch`, `hstart_after_flush`) | K6 | `K6HR.hR_stretchA`, `hR_stretchA_D` (f9c5e46): `CertT.hR` on ANY stretch from the run-wide bound `wb_closeA_D`; no start-release condition, so `hstart_after_flush` has no counterpart |
| L4 hfree, non-ARM writebacks (`hrel_of_gap`, `hR_stretch_gap`, …) | K6 | `K6Free.hfree_runA`, `hrelA_of_gap` (first case) |
| L4 hfree, ARM writebacks (`armed_after_arm`, `arm_no_dec`, `hrel_bridged`) | K6 | `K6Free.hrelA_of_gap` (second case) |
| L4 hM part 2 (`hsep_bridged`) | superseded | the span form below (the certificate's rule) |
| L4 hS, the K11 lemma (`winA_eq_of_K11`, …) | K6 | engine-level, used as is by `K6Close.noDec_pickO` |
| L4 hM / hS closure in span form (`wb_closeBK_span_K11`, `noDec_zero_K11`, …) | K6 | `K6Close.wb_stepA` / `wb_closeA`; `K6Disarm.wb_closeA_D`. One bound `K y + 2` for every word; `hG: K y + K z ≤ G z`; the disarm count discharged through `hspanD` |
| bridge (`runBA_proj`, `flushOk_runBA`) | not needed | CONFIRMED 12-06: K6's theorems are stated on the armed run `runBT6` itself, so no projection. `FlushOk` is a per-cycle premise (`OkA.base.flok`), carried by `K6Arm.invA_run` -- BROADER than the old `ScanOk` (contract K9): it covers timeout flushes too (see K9 row) |
| flush spacing K8 (`flush_spacing_runBA`, `flush_spacing_runBK`) | K6 | `K6Spacing.spacing_runBT6`, `hit_spacing_runBT6`, `no_arms_flush1` (be6301e) |
| hedge on the bridged run (`armed_origin`, `hedge_runBK`, …) | K6 | CONFIRMED 12-06: `K6Close.armed_originA` -- every armed cycle has an arming `t0 < n` with `armE = edge t0` and armed throughout `(t0, n]`, the old statement on the armed run |
| hword: the edge word in time (`slot_cap_index`, `held_persist_runBK`) | K6 | CONFIRMED 12-06: persistence = `K6Edge.inSlot_keepT6` (a held word keeps its slot and index while not flushed and not at its own writeback); the capture's index = `K6Ord.Ord6.o4` / `z_psq` (an in-flight fetch carries `nr + nslots`) |
| fetch order (`ordBK_run`, `hord_runBK`, `ready_ft_edge_K`) | K6 | `K6Ord.inv6_run`, `K6Edge.ready_ft_edge_K6` |
| keep premise (`keep_at_hit`, `keepOk_runBK`, `hkeep_runBK`, …) | K6 | 12-06: `K6Keep.hasEdge_of_keep6` / `hedge_of_keep6` discharge `head_valid_runBT6`'s `hedge` -- at an edge from `KeepTag`, at a timeout from a valid head holding the kept index (measured on quick_b7: all 221 timeouts). A timeout with an empty head (K5's survive) stays a premise; not seen on the chip (agent 1 12-06: 1,056 images, 54,891 FT timeouts, PC+1 in the head at every one). Timeout half PROVED per window (12-06): `K6KeepTmo.tmo_keep_noswapT6` (no swap: S3b refill, given `23 + B < d`, `k6_pc1_first`, `edge_tag`, charges `B`) and `tmo_keep_swapT6` (swap: head held). Wired over the run (12-06): `hT_of_windows6` (each timeout's window from its arming, `armed_originA`) and `hedge_of_windows6` (`hedge` from `KeepTag` + the windows; no head premise at a timeout). **Closed by the short route (12-06):** a timeout is the scheduler's pick (`EngBA.tmo`, ruling 1b) and (b′) names only a lane with a valid head (`BPrimeWin`), so `head_of_tmo_bprime` / `hT_of_bprime6` / `hedge_of_bprime6` give `hedge` from `KeepTag`, `BPrimeWin` and the timeout's keep -- no window, no `23 + B < d`. Measured (RTL-6 quick_b7): PC+1 nowhere at 221 of 222 FT writebacks, the head valid at all 221 timeouts, 112 of them firing on the cycle PC+1 lands (the timeout waits for the head). The window route stays as a second proof. Open, separate: the lateness of a timeout that waits (certificate `rr_room`) |
| hidxA (`hidxA_of_head`, `hidxA_runBA`, `ready_ft_edge_head`) | K6 | `K6Keep.KeepTag`, `ready_ft_edge_tag6`, `ready_ft_edge_tagRun6` (18119df): the kept index names the TAGGED slot word, not "ARM + 1" (on K6 the edge word may be fetched before or after PC+1) |
| contracts hedge-timing / ScanOk (K10, K9) | K10 not needed; K9 BROADER on K6 | 12-06: **K10** (edge >= arming + 1) is not a premise of any K6 theorem: an edge at or before its arming is simply never hit (the lane times out), and the replay would show the mismatch. **K9** (`ScanOk`) covers EDGE flushes only; K6's `FlushOk` (`Ok6B.flok`) asks no issue for a lane in ANY flush cycle, timeouts included. MEASURED 12-06 on quick_b7: 222 flushes (1 edge, 221 timeouts), a fetch issued in 78 of those cycles, none for the flushed lane -- the RTL meets the broader premise; K9's text should widen to timeouts (agent 1's contract) |
| spare-capture readiness (`ready_*_spare_T`) | K6 | `K6Rdy.ready_pc1_spare_K6`, `ready_pc2_plain_spare_K6`, `ready_pc2_arm_spare_K6` |
| `ready_ft_edge_T` | K6 | `K6Edge.ready_ft_edge_K6` |
| `ft_timeout`, the FT ARM at lane offset 0 (`OrderT.ready_ft_timeout_T` / `ft_timeout_captured_T`, on `runBK`) | K6 | `K6Ready.pc1_heldT6` (added 11-29, 4fb4f27): the writeback swapped, PC+1 already the head, held while armed, the head after the timeout's keep (`hkeep`, contract `k6_timeout_keep`) |
| span_min ⇒ hspan, the release chain (`rel_chainBA_ge`, `rel_chainBK_ge`) | K6 | `K6Close.rel_chainA_ge`; `hspan` / `hspanD` stay the certificate's premises |
| hRdy (`ready_*_BK`) | K6 | `K6Rdy.ready_pc1_plain_K6`, `ready_pc2_plain_K6`, `ready_pc2_arm_K6` |
| hZS (`start_rel_runBK`, `hZS0_runBK`, `hHS0_runBK`) | K6 | `K6Restart.start_relT6`, `hZS0_runBT6`, `hHS0_runBT6`, `hlag_hitT6` (f07968e; a timeout restart carries a lag, 0 after an edge) |

The certificate items added on K6, with no old-run step to replace:

| what | K6 theorems |
|---|---|
| the FT timeout's extra response cycle (`xr = 1`) | `K6Tmo.wb_bound_tmoA` |
| PC+1 after the no-swap writeback (S3a / S3b, Wilson 11-25) | `K6Wait.pc1_capturedT6`, `K6Ready.pc1_headT6`, `pc1_readyT6` |
| PC+2 after an edge flush (`ft_flush_late`) | `K6Pc2.pc2_edge_headT6` (`23 + B`, under the floor's `25 + B`) |
| the timeout pick's lateness and the disarm count (`_disarm_S`) | `K6Disarm.pick_boundA`, `pickZ_spaceA`, `disarmA`, `closeA_joint` |

## COMPOSITION `k5_timeout_survive` (status owed)

The owed step is "the spec engine under K5 per path". On K6 the step is the RTL's: `stepBK6` has
K5's survive built in, relabelled (`K6Spec.stepBK6`, `K6Ord.surv_of_ord`). Repointing it to K6
would close the step **without** the `hsurv` premise. That is a status change: Nathan's call.

## RTL_CONTRACTS that exist only because of the renaming

These premises are `SwapRen.sim_step` P2 / P3 and `simK_step` / `simT_step`'s `hsurv`.
`branch_budget` enforces them as option 3: the `ft_premise_rows` refusals. K6's run has no
renaming, so on K6 these premises don't arise.

**Retiring them lifts option 3's refusals, which can change certification verdicts.** The
read-only probe (11-29) ran the 89-image corpus with the option-3 rows on and off
(`branch_budget.FT_PREM_MUT`), image by image:

- **Corpus:** 3 images have an FT ARM (ft_race, offset 0; usbdev_dev / usbdev_fpga, offset 101;
  all with no port wait). 0 are refused by a renaming premise, 0 verdicts flip, 0 figures move.
- **Check 26's planted images:** hnpf, hsrn and hsurv are each refused for their own premise with
  option 3 on. With it off, each certifies at B 4 (lane 0 R 14, max_late 29; lanes 1-4 R 18).
  Check 27's nested-FT-ARM images stay refused both ways (an RTL defect, not the renaming).

**Each refused shape on K6** (the certificate's rule per word, then the K6 theorem behind it):

| premise | shape it refuses | PC+1 | PC+2 | on K6 |
|---|---|---|---|---|
| hnpf | PC+2 a no-prefetch (branch) word | `ft_timeout_rr`: `pc1_capturedT6` / `pc1_headT6` / `pc1_readyT6`, no npf premise (`wantFetch` checks npf only on a valid head, so the refill on the empty head ignores the held edge word's flag: 2b, in the step) | `ft_edge`: `K6Edge.ready_ft_edge_K6`, no npf premise | covered once S6 re-cites `ft_edge` from `ready_ft_edge_head` (through the renaming, carries hnpf) to `ready_ft_edge_K6` |
| hsrn | offset 1; or offset >= 2 with a port wait | offset 1: `ft_timeout_rr`; no swap -> `pc1_readyT6`, swap -> `pc1_heldT6`. Port wait: the edge request after the writeback leaves `ftk6` true, no swap, head empty -> `pc1_readyT6` | offset 1 `ft_edge_startup`, port wait: out of `ft_edge` (margin 0 < wait); both on the 25 + B floor, `K6Pc2.pc2_edge_headT6` (23 + B, no held-edge-word premise) | covered |
| hsurv | T < FILL + 2 * wait + L: PC+1 in flight at the timeout | K6's step lets it land (`survK`); `K6Ord.surv_of_ord` derives `Ok6.surv`, no premise. Past offset 0: `pc1_readyT6`'s room puts PC+1 in the head before the deadline, or it is dropped from ready and charged (`xr`, `K6Tmo.wb_bound_tmoA`). Offset 0 with a port wait, T in [FILL + wait + L, FILL + 2 * wait + L): `ft_timeout`, on K6 `pc1_heldT6` | unchanged | covered; the offset-0 band is not reached by any corpus image (no port wait) |

The probe and the per-shape read are the S6 input for that decision (Nathan). Nothing is deleted
or regenerated before it.

**Certificate repointed (12-06, Nathan "Go 1").** `branch_budget.READY_RULES` cites K6:
`ft_edge` -> `K6Keep.ready_ft_edge_tagRun6` (+ `K6Edge.ready_ft_edge_K6`, `edge_survives6`),
`ft_timeout` -> `K6Ready.pc1_heldT6`; `RUN_THM` names both as the run theorems.
`FT_PREM_RETIRED = {hsrn, hsurv}`: check 26 no longer refuses those shapes, and checks that no
cited run theorem's `PREMISES` contract lists a retired premise (must-fires
`M_LC_FT_RETIRE_OFF`, `M_LC_FT_RETIRED_CITED`). **`hnpf` stays refused** until measured on an RTL
trace with a no-prefetch PC+2 behind an FT ARM. `gate_lean_build.PREMISES` has `pc1_heldT6`
(7 binders) and `ready_ft_edge_tagRun6` (4). Effect on the corpus: no verdict or B moved; 2
uncertified images (`cv2e2_ctrl`, `ftf_quick`) change reason from hsrn to "lane 0: no lateness
certificate at B = 0". The planted hsrn image now certifies. `quick_b7` is refused at the real
lateness certificate (lane 0, B = 0), not at hsrn. Gates: `gate_lane_cert` PASSED,
`gate_lean_build` PASSED (155 s, 2.2 GB).

**hnpf measured, and retired (12-07, item 6).** The case: an FT ARM whose PC+2 is a no-prefetch
(branch) word. Agent 1's `rtl6/hnpf/` traces (fall, dwrace2 and 8 more) do not reach it -- every FT
ARM there has PC+2 op 0 / 1 (`ft_premise_rows`: hnpf holds). Check 26's own planted hnpf image
does (lane 0, FT ARM w3, offset 3, PC+2 op 8). It was traced on agent 1's `tr_arm2.vvp`
(a1/pitarea RTL, tb_arm2 + tr_mon, `+K6COLS`, 4000 rows) with the edge on pin B at 15 phases (1-30),
plus pin A 30, and every trace replayed against the K6 model (`model/replay_k6.py`): **GREEN on
every row of all 16**. Totals over the 15-phase sweep: 15 edges (the edge word kept in its slot),
209 FT timeouts, 225 fetches blocked behind the npf word (`npfblock`), 0 bench asserts. So
K6's argument holds on the chip: the edge word waits in the spare behind an empty head, and the
refill ignores its flag. `FT_PREM_RETIRED = {hnpf, hsrn, hsurv}`; check 26 GREEN, the planted
hnpf image now certifies, no corpus verdict moves; `M_LC_FT_PREM_OFF` now runs on the un-retired
set (with every premise retired it would be vacuous). Not reached by this image: the edge
arriving before the edge word is in a slot (keepbuf / keepcap / keepnone all 0). Evidence
(driver, image, 16 traces, log): `R:\claude_scratch\a2_hnpf\`.

**K6P: the certificate on the RTL-side run (12-06, `ed546f8`, `ab0e926`, `3d6d3e0`).** K6's
armed step flushes at EVERY arming end; the RTL flushes only at a FALLTHROUGH end. Found by the
replay: agent 1's `trace_parkpp` left it at row 316 (a looping plain re-arm's edge, the RTL keeps
the spare), and on usbdev under host traffic 205 of lane 0's 234 armings are plain.

| piece | what it says |
|---|---|
| `K6P.stepBPR6` | ArmP's latches (`ft`, `off`, `nt`, `halt`, park, watchdog) on K6's flush step: the flush set is the FT ends only; a plain edge rebases `ts := now + off`; a plain timeout halts; a no-timeout ARM never times out; an FT edge with an offset (`pe6`) also rebases past the flush |
| `stepBPR6_A_eq`, `runBPR6_A_eq` | on a window where every ARMED lane is FT-latched with a timeout and offset 0, nothing halted, no park and no watchdog (`EngBP.FTWin`), the step IS `stepBT6`, state by state |
| `pc1_heldP6`, `pc1_readyP6`, `ready_ft_edge_tagP6H` | the three cited K6 run theorems on the RTL-side run; RUN_THM for `ft_timeout`, `ft_timeout_rr`, `ft_edge` (`ready_ft_edge_tagP6`, offset 0 only, stays as a corollary) |
| `ft_window` (branch_budget.ft_window_drop) | the FT words are slot-ready only where no OTHER lane carries a plain ARM, a HALF FT ARM or a self-clocked SHIFT / SHIFTIN (the ARM's own HALF is covered by `ready_ft_edge_tagP6H`). Check 13 tests it both ways; must-fire `M_LC_FT_WINDOW_OFF` |

Effect: usbdev certifies at B 8 with the slot off and on; the record is unchanged. (Before the
POS-4 lift below, `ft_window` kept usbdev's words 91, 92 -- the HALF FT ARM at word 90 -- out of
slot-ready; with it, `ft_window` drops nothing in the corpus.)

**POS-4 (Wilson 12-01) is outside every Lean model so far.** A HALF FALLTHROUGH ARM on the USB
lane flushes at its edge and then rebases `ts` to edge + `l_t`/2 (measured: usbdev lane 0, `ts` =
edge + 20, `l_t` 40). K6, ArmFT, ArmP and the first K6P all set `ts := now` at an FT edge; the 8
usbdev traces that diverged were exactly these edges. **Now in Lean (12-06):** K6P models it
(`pe6`); `stepBPR6_A_reb` -- on an FT-armed state the RTL-side step is K6's step then the edge's
rebase, which moves only `ts` and the rebase bit -- and `ready_ft_edge_tagP6H`: head valid, the next
retirement index, `ts` = edge + offset. `ft_edge` cites it; `FTWin` is every armed lane FT, nothing
halted and no edge rebase this cycle, so the HALF FT ARM's timeout path is K6's step and its PC+1
stays under `pc1_readyP6`. The edge word's lead over the host's earliest SOP is still
`usbdev.hs_edge_bound` (measured, 44 cycles against 78).

**The replay (RTL-6, 12-06): 36 of 36 traces GREEN** on `step_b.step_bpr6`, every field of every
row: quick_b7, parkpp, and all 34 usbdev traces (agent 1's tr_mon on tb_usbdev, fb8bd31, image of
record cc83bc61; 33 scenarios + the tb_arm2 control). Lane-0 lateness against the certificate's
25: FT timeouts fire 0 late (11 of 11), PC+1 3 late (11 of 11), the worst lane-0 action 5.

## Owed before S6 can repoint every step

- **The none rows: done (12-06).** The restart, L1–L4, K8, hidxA and hZS each have a K6 theorem
  (table above, with commits). All build (`lake build`, 141 jobs) on Lean's standard axioms only
  (`propext`, `Quot.sound`).
- **The check rows** (certificate from either start, bridge, hedge on the bridged run, hword, keep
  premise, contracts K10 / K9) each still need a one-line confirmation that the K6 theorem states
  what the old step stated.
- **The registry repoint: done (12-06).** `rtl_contracts.COMPOSITION` has
  `slot_on_composition_k6` (27 steps, 62 K6 theorems, all at the Lean gate), marked the run of
  record; the old `slot_on_composition` stays, marked superseded (`of_record: False`). Check 21
  GREEN. `k5_timeout_survive` CLOSED 12-06 (Nathan): on K6 the survivor lands in the step and
  `K6Ord.surv_of_ord` derives `Ok6.surv`, so the run of record has no `hsurv`. Still owed: K6
  entries in `gate_lean_build.PREMISES` (the binder audit, check 6); then, once the K6 milestone
  is merged and CI has run it (Nathan 12-06: "wait on old files until new are up"), retire the
  renaming files and the old milestone together.

## Measured against the RTL (RTL-6, 12-06)

The replay (`model/replay_k6.py`) steps the Lean-mirrored model (`model/step_b.step_bt6` =
`K6Spec.stepBT6`, 1000-case differential) along a real RTL trace and compares every state field
every cycle. Agent 1's `quick_b7` trace (`run_ftflush` on `tb_arm2`, `+K6COLS`, RTL 2f6d552,
20,000 rows): **every field matches on every row** (223 FT writebacks, 223 tagged fetches, 222
flushes: 221 timeouts, 1 edge).

What the chip changed on the Lean side:

- **TagProv.ret** failed at 222 of 223 FT writebacks: at the FT ARM's own writeback the edge
  word's first fetch is in flight, the spare empty, no swap (K6's edge-first window). `ret` now
  asks `ftw y = false` (it was written for the word ahead's retirement); `capW_run` /
  `k6StretchW_run` carry "no FT writeback on the flight cycles", supplied by both stretch callers
  from their existing premises (7e3c1eb). Restricted, `ret` holds at every firing.
- **The kept index** is the tagged word at an edge and the head at a timeout (`keepT`), in fetch
  order: K6Keep (18119df); the replay computes it the same way (c783c5b).
- **TagProv.iss**: held at all 223 tagged issues.

Not yet measured (quick_b7 does not exercise them): **TagProv.surv** (no timeout-survive in the
trace) and **KeepTag** beyond one edge. Owed: a trace with many in-window edges and a
timeout-survive.

### On every push: `model/gate_replay_k6.py` (item 7b, 12-07)

The replay now runs in CI on traces simulated from the commit under test: run_ftflush's 16 images
at five edge phases and check 26's hnpf image at seven (87 runs × 4,000 cycles, 348,000 rows).
Widening it past `quick_b7` found three places where the replay or the Lean had not caught up with
the chip; the RTL is canon, and each was fixed on our side:

- **The tag** (`replay_k6.ImageFacts`): the 12-05 rule read the ARM's place off the head's PC and
  missed a looping lane whose FT ARM sits in the spare behind a head at a higher address (`fall`,
  `loop`, `plain1`, `dwrace2`: head at word 4, ARM at word 0). The replay now tracks the RTL's own
  `ft_ne` / `ft_ea` (set at an FT ARM's capture, cleared at the edge word's capture and at the
  lane's flush; at start-up seeded from the head or spare).
- **The clocked park**: the replay always passed `park = False`, so `parkft` / `parkqual` could
  not match. It now decodes it as `l_ckpark` is set: a self-clocked SHIFT / SHIFTIN writing back
  in its clock's HIGH phase on an open-drain lane with a real clock pin; `hd_w` = the word's delay.
- **`TagProv.iss`** (Lean, K6Tag): the chip issues an FT ARM's edge word in the same cycle the word
  ahead of the ARM retires, the ARM in the spare (`dwrace2` row 3005). `iss` now allows a retiring
  head when the spare is valid and no no-swap writeback; `pbNext_full` shows such an issue is a
  second fetch, and `capW_run` takes the new case (its capture lands in the new spare, as the RTL's
  does). Axioms unchanged ({propext, Quot.sound}).

After them: agent 1's 20 `rtl6/surv` traces and all 87 gate runs replay with every field equal
and TagProv holding. Still owed, unchanged: **a timeout-survive** (0 in all 87 runs; the gate
reports it, does not require it) and KeepTag beyond one edge.
