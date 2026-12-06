# Agent 2 status, keyed to `docs/V2_PLAN.md` (work/v2-final) row IDs

`V2_PLAN.md` lives on agent 1's branch, so agent 2 keeps its rows' state here, on `a2/q16a`, in the
same commit as the work. Nathan carries the row updates over. States follow `gate_v2_plan`: not
started / in progress / blocked / done, and a done row carries its commit.

| ID | Item | State | Evidence / blocker |
|---|---|---|---|
| RTL-6 (a2 side) | Slot buffer piece 5: the RTL replayed against the Lean model | in progress | 12-06: agent 1's quick_b7 (20,000 rows, +K6COLS) replays with every field matching on every row (`c783c5b`, `75bcb76`, `7e3c1eb`): fetch-order kept index, tag from image + paddr, pick mode (pf_q). TagProv iss 223 / ret 1 hold; surv not exercised. Next: a trace with in-window edges + a timeout-survive |
| LATER-23 (P15) | Does `a2/proofs-host` have poset work `work/v2-final` lacks? | done | Read-only git, 12-01: no. It is 1 commit ahead (`cc665b2`, Pico SPI master, fpga/host only). The missing poset work is on `a2/q16a`: 6 commits `69e977b 0e68a77 33ad638 5501c6d 6fb41bb 6a0acf2` (11-20..11-24), none in v2-final; only `33ad638` touches a non-poset file (`model/branch_budget.py`, also changed by a1 in `eeddf14`) |
| LATER-23 (P14) | `run_poset_compile` 1800 s watchdog (318 s before) | done | `e001425` + this commit. Full gate, a2/q16a tip: 751 s, PASSED 16/16. Clean pass: a2/q16a 175 s (301 `image_budget` calls, 15 % of the time, 0.086 s/call) vs v2-final 29 s (68 calls, 0.076 s/call): per-call cost unchanged, the 6x is the poset commits' added work outside the budget. The poset commits also need a2's `lane_cert.certificate(ready_entry=)` (v2-final lacks it). cProfile, clean pass 213 s: `pe_asm.assemble` 1064 calls = 157 s, of which `pyrta_src.provenance` (2 git subprocesses per assemble, 4256 runs) = 101 s; `image_budget` 49 s. Fix in compile.py (a2's lowering): `_assemble` memo keyed by the exact arguments + `pe_asm.MODS_MUT` (same image; refusals never cached) -- the drain search re-assembled the unchanged plain lowering every round. Full gate with it: 132 s (was 751 s), PASSED 16/16, peak 75 MB. Merged tree (v2-final + the 6 poset commits + a2's model/ 3-way merged; lane_cert / branch_budget clean, cert_stamp / rtl_contracts at v2-final's): without the memo 815 s, with it 133 s, both PASSED 16/16. The 1800 s on a1's side is the same per-assemble git cost on a slower / loaded host. Hand-off to a1: the 6 poset commits + their model/ deps + `e001425` (a1's merge, Nathan's go) |
| LATER-10 (part) | Pricing: clock recovery + CAN ACK reflex deadline | blocked | `a0a95d5` docs/PRICING_CLKREC_CANACK.md: priced; window counter not (no design). Wilson ruled 12-01: SJW d/4 (+ glitch must-fire, a1 RTL), ACK form A (a1 RTL), envelope 500 k / 40 m alone (certificate). Coding into lane_cert / Lean: after the lock |
| POS-1 (P1) | Window counter lowering | in progress | Design: docs/P1_WINDOW_LOWERING.md (12-01, from RTL 27691ff; OD-1..4 ruled). Code waits for a1's merge of a2/q16a into v2-final (compiler here, act_win there). Wilson ruled (a) with a snapshot (12-01): fire EARLY at arming only if B's level differs from the snapshot taken at A's event and equals the target; must-fires both ways. a1 BUILT it (a1/next 5a0ea44 + 6c29f3a; must-fires blind / blind_a / rest PASSED). Lowering = WIN(B pin/level), A's LEVEL, windowed ARM. a2/q16a merged (77faf8a). BUILT cadc813: win_ticks + gate C16 (exhaustive vs the counter; M_PC_WIN_INWARD red; poset_compile 17/17). Emission blocked: a1/next 5a0ea44 + 6c29f3a on origin (a1's second push). else continue WIN form refused until LATER-10 prices the windowed FT ARM |
| P2 / P3 | Long windows (prescaler), ±J = 2 band | in progress | cadc813: prescale choice + band refusal built and gated (C16); wired in with POS-1's emission |
| S6 Lean (B3 / B4 / B5) | hR on a stretch, hidxA, S6 map rows + TagProv spec | done | 12-06: B4 `18119df` (K6Keep, kept index = the tagged word), B3 `f9c5e46` (K6HR, hR on any stretch from wb_closeA_D), TagProv.ret narrowed to the chip `7e3c1eb`, B5 the map's rows (every none row has a K6 theorem). Owed: the check rows' confirmations; TagProv.surv / KeepTag on a trace with edges + a survive; the registry repoint (Nathan's go) |

## Wilson's rulings, 12-01 (on a2's questions)

| Ruling | Owner | When |
|---|---|---|
| SJW = d/4 per lane from the word's delay; must-fire: a mid-bit glitch is rejected | a1 | RTL, now |
| ACK deadline form A: never drive dominant before the slot | a1 | RTL, now |
| CAN envelope 500 kbit/s, <= 40 m, alone; 1 Mbit/s out of scope at 255 ns transceivers | a2 | certificate + ISA table wording, after the lock |
| TagProv ruled in as a contract, the replay as its evidence; the `ret` clause gets a bench case once a1 adds the piece-5 trace columns; narrow it only if no case can reach it | a2 (+ a1 bench case) | after the lock, bench case with the trace columns |
| A timeout end stays a restart; price the lag from the pick delay; bring the check-20 figure that moves BEFORE regenerating | a2 | after the lock |
| S6 L3 = head valid OR armed: accepted | a2 | after the lock |
