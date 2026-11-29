# S6 repoint map: the old armed run → K6's armed run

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
- **The renaming files and the old run are intact** (SwapRen, SwapRenK, RtlRun, ArmA, ArmP/ArmW,
  ComposeB, ChainBK, CloseBK(Span), OrderH/K, FlushHeld, HfreeB/R), because the registry names
  them.

## COMPOSITION `slot_on_composition`, step by step

Key: **K6** = a proved K6 counterpart, named; **check** = a likely counterpart, not yet confirmed
to state the same thing; **none** = no K6 counterpart yet (owed before the step can repoint).

| step (old theorems) | K6 | K6 theorems |
|---|---|---|
| trajectory between flushes (`trajY_runBK`, `trajY_runBK_noflush`, `kill_prov_runBK`) | K6 | `K6Traj.k6_stretch_lift`, `K6Rdy.k6_lift` |
| the restart (`restart_runBK`) | none | — |
| certificate from either start (`head_late_gapT`, `pending_bound_gapT`) | check | trajectory-level; reached through `k6_stretch_lift` |
| L1 cut at the last flush (`flush_cut`, `restart_head_runBK`, `stretch_after_flush`) | none | — |
| L2 the first stretch (`stretch_first`) | none | — |
| L3 `head_valid_runBK` (`head_of_cert`) | none | — |
| L4 hR on a stretch (`hR_stretch`, `hstart_after_flush`) | none | — |
| L4 hfree, non-ARM writebacks (`hrel_of_gap`, `hR_stretch_gap`, …) | K6 | `K6Free.hfree_runA`, `hrelA_of_gap` (first case) |
| L4 hfree, ARM writebacks (`armed_after_arm`, `arm_no_dec`, `hrel_bridged`) | K6 | `K6Free.hrelA_of_gap` (second case) |
| L4 hM part 2 (`hsep_bridged`) | superseded | the span form below (the certificate's rule) |
| L4 hS, the K11 lemma (`winA_eq_of_K11`, …) | K6 | engine-level, used as is by `K6Close.noDec_pickO` |
| L4 hM / hS closure in span form (`wb_closeBK_span_K11`, `noDec_zero_K11`, …) | K6 | `K6Close.wb_stepA` / `wb_closeA`; `K6Disarm.wb_closeA_D`. One bound `K y + 2` for every word; `hG: K y + K z ≤ G z`; the disarm count discharged through `hspanD` |
| bridge (`runBA_proj`, `flushOk_runBA`) | check | not needed if K6's run is the run of record; ScanOk is `Ok6.flok`, carried by `K6Arm.invA_run` |
| flush spacing K8 (`flush_spacing_runBA`, `flush_spacing_runBK`) | none | — |
| hedge on the bridged run (`armed_origin`, `hedge_runBK`, …) | check | `K6Close.armed_originA` (the arming behind an edge) |
| hword: the edge word in time (`slot_cap_index`, `held_persist_runBK`) | check | `K6Edge.inSlot_keepT6` |
| fetch order (`ordBK_run`, `hord_runBK`, `ready_ft_edge_K`) | K6 | `K6Ord.inv6_run`, `K6Edge.ready_ft_edge_K6` |
| keep premise (`keep_at_hit`, `keepOk_runBK`, `hkeep_runBK`, …) | check | `K6Edge.ts_at_edgeT6`, `K6Ready.edge_survives6` |
| hidxA (`hidxA_of_head`, `hidxA_runBA`, `ready_ft_edge_head`) | none | — |
| contracts hedge-timing / ScanOk (K10, K9) | check | `Ok6` premises of `K6Arm.invA_run` |
| spare-capture readiness (`ready_*_spare_T`) | K6 | `K6Rdy.ready_pc1_spare_K6`, `ready_pc2_plain_spare_K6`, `ready_pc2_arm_spare_K6` |
| `ready_ft_edge_T` | K6 | `K6Edge.ready_ft_edge_K6` |
| span_min ⇒ hspan, the release chain (`rel_chainBA_ge`, `rel_chainBK_ge`) | K6 | `K6Close.rel_chainA_ge`; `hspan` / `hspanD` stay the certificate's premises |
| hRdy (`ready_*_BK`) | K6 | `K6Rdy.ready_pc1_plain_K6`, `ready_pc2_plain_K6`, `ready_pc2_arm_K6` |
| hZS (`start_rel_runBK`, `hZS0_runBK`, `hHS0_runBK`) | none | — |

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
would close the step **without** the `hsurv` premise. That is a status change, so it goes to
Wilson.

## RTL_CONTRACTS that exist only because of the renaming

These premises are `SwapRen.sim_step` P2 / P3 and `simK_step` / `simT_step`'s `hsurv`.
`branch_budget` enforces them as option 3: the `ft_premise_rows` refusals. K6's run has no
renaming, so on K6 these premises don't arise.

**Retiring them lifts option 3's refusals, which can change certification verdicts.** Before
that: run a read-only probe of the 89-image corpus with the option-3 rows switched off, image by
image. The result goes to Wilson before anything is deleted or regenerated.

## Owed before S6 can repoint every step

The **none** rows: the restart, L1–L4 on a stretch, flush spacing K8, hidxA, hZS. Each needs a K6
statement, or a ruling that K6's run of record makes it unnecessary. The **check** rows each need
a one-line confirmation that the K6 theorem states what the old step stated.
