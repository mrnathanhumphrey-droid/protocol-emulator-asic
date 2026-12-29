# Slot buffer piece 5: the replay's field map (agent 2 → agent 1, 2026-12-01)

**For agent 1.** This is what `model/replay_k6.py` needs from a trace to replay the RTL against
K6's armed step `stepBT6`. It follows Wilson's 12-01 rulings:

1. the target is `stepBT6`;
2. only scheduler choices and pin timing come from the trace;
3. `TagProv` is checked in the replay;
4. hand-off (a);
5. agent 1 adds these columns to `tr_mon.v` when piece 5 comes up.

The model side is built and signed off against Lean:

- `step_b.step_bt6` matches Lean's `stepBT6` (`model/diff_step_bt6.py`: 1000 cases, 0 mismatches,
  both must-fires caught by Lean);
- the driver passes its self-test (`python model/replay_k6.py --self-test`).

**One row = one cycle.** The state columns are the registered values at the start of the cycle.
The input columns are the values that cycle's step consumes. The replay steps the model on row `t`'s
inputs and compares the result with row `t + 1`'s state.

## A. State columns (compared; a missing column is listed as "not compared", not failed)

| column | packing | already in `tr_mon.v` | model field |
|---|---|---|---|
| `now`, `st`, `cur` | int; `st` 0 idle / 1 drive / 2 wb | yes | `now st cur` |
| `pst`, `pl`, `prr`, `pbr1`, `pslot` | int; `pst` 0 scan / 1 req / 2 wait / 3 cap | yes | port |
| `winq_v`, `winq` | valid + lane | yes | `winq` |
| `ts0`..`ts4` | int | yes | `ts` |
| `sel` | bit = lane | yes | `sel` |
| `actv` | bit = 2·lane + slot | yes | `actv` |
| `armed` | bit = lane | yes | `armed` |
| **`buf`** | bit = lane | **add** | `buf` (the slot buffer) |
| **`bnpf`** | bit = lane | **add** | `bnpf` |
| **`pb`** | 0/1 | **add** | `pb` (second fetch in flight) |
| **`npf`** | bit = 2·lane + slot | **add** | `npf` |
| **`pkill`** | 0/1 | **add** | the pending kill (K5) |
| **`pedge`** | 0/1 | **add** | rule 1's tag on the in-flight fetch |
| **`bedge`** | bit = lane | **add** | the buffered word's tag |
| **`sedge`** | bit = 2·lane + slot | **add** | the slots' tags; compared BY EFFECT (12-04): the valid spare's tag per lane, the only tag the model reads (`ftk6`); the head slot's tag is not compared |

If the RTL folds a tag into other state instead of keeping a flop for it, say which. The replay
then drops that column and compares its effect only.

## B. Input columns (required: a trace without them is refused by name)

| column | what | why the trace, not the image |
|---|---|---|
| **`win_raw_v`, `win_raw`** | the scheduler's pick **before** the armed mask (Lean's `win`) | scheduler choice. The timeout is defined on the unmasked pick (ruling 1b). If today's `win` (`E.winner`) is already unmasked, alias it |
| **`sreq_v`, `sreq`** | the slot requester's pick this cycle (`sreq x`) | scheduler choice |
| **`pick_v`, `pick`** | the (b') pick before `pfPick`'s filter, on `P.pick` images | scheduler choice |
| **`usb_rx`** | lane 0's USB receive executes this cycle (K13) | |
| **`hit`** | bit = lane: the ARM's edge strobe as the engine sees it | pin timing. An arming's edge time is the cycle its hit is seen |
| **`ret`** | this writeback retires the word (`st` = wb) | from the trace for now, see D |
| **`xd`** | this writeback's extra delay beyond the lane's minimum (`P.ext`; is it `wb_dly − l_t[cur]`?) | from the trace for now, see D |
| **`fnpf`** | the captured word allows no prefetch (`pst` = cap) | from the trace for now, see D |
| **`pc0`..`pc4`** | each lane's head word, as an **absolute word index** into the action region | the image facts are decoded **at** these addresses |
| **`paddr`** | the in-flight fetch's word index (meaningful when `pst` ≠ scan) | the tag `pet` is decoded from it: the fetch is the FT-armed lane's PC+2 |

Rulings 1–2 assign the following to the model, not the trace:

- `is_arm`, `ftw` (FT ARM writeback) and `pet` (tagged issue) are decoded from the image at `pc` /
  `paddr`;
- the kept index `k` comes from the model's own index at the arming: PC+1 after a timeout or a plain
  ARM's edge, PC+2 after an FT edge.

So a decoder bug in the RTL replays RED. The driver's self-test shows this: an "RTL" that takes an
FT ARM for a plain ARM is RED on 4/4 seeds.

## C. Start and length

- The replay starts at the trace's first row and rebuilds the ghost indices in order (head 0,
  spare 1, buffer 2). A trace from reset (as `tr_mon` starts, at `primed && now_inc`) is right.
- `ts` is an unbounded `Nat` in the model. **A trace must stay below the RTL's `TS_W` wrap**, or the
  wrap is reported as a divergence. Tell me if the benches run longer, and the driver will unwrap.
- The program facts the model fixes per image are `live` and `dly`. `replay_k6.py`'s main reads them
  from the image header (`read_header(img, l)["t"]` as the lane's minimum delay). **Untested on a
  real trace: please confirm that field.**

## D. Still read from the trace, next to move image-side

`ret`, `xd`, `fnpf` are per-dispatch facts of the word: when it retires (its dispatch count;
data-dependent for USB / CAN stuffing), its delay, and its no-prefetch bit. They are taken from the
trace for now. The next step is to decode them at `pc` like `is_arm`, with the data-dependent counts
checked against `pe_isa.dispatch_max` as bounds.

## E. Things I noticed in `tr_mon.v` (not needed by this replay)

- **`hkind` and `oos` bit 2 decode the opcode with 3 bits** (`(hd >> (aw - 3)) & 7`). v2's opcode is
  5 bits (`OP_W = 5`), so these columns read the top 3 bits of the opcode, and ops ≥ 8
  (BRANCH_BIT, CMP_BRANCH, LOOP, …) alias. LN1's replay reads `hkind`. Worth a look on your side.
- **`TagProv.ret` is not exercised** on the driver's synthetic traces. Its premise is a tagged fetch
  of `y` in flight when `y` retires, and an armed lane never retires. If a bench can reach it, a
  piece-5 image that does would be good. Otherwise the replay reports it as "not exercised", never
  as passed.

## F. Running it

    python model/replay_k6.py TRACE.csv IMAGE.hex    # GREEN / RED + the first divergence,
                                                     # TagProv failures, coverage, fields not compared
    python model/replay_k6.py --self-test
    python model/diff_step_bt6.py                    # step_bt6 vs Lean stepBT6 (needs lake build)

Everything is in `model/`, in `step_b.py`, `replay_k6.py` and `diff_step_bt6.py`, plus this doc,
with no Lean or gate inputs changed. Per ruling 4 it reaches `work/v2-final` as one self-contained
cherry-pick.

## Agent 1: column mapping (RTL-6, 2026-12-04)

`test/tr_mon.v` appends these 25 columns after `cappend`, **only under `+K6COLS`**. Without the
plusarg the export stays TR-2/40, unchanged: `lean/JLane/Replay.lean` (LN1) refuses any width
except 22 or 40. On `quick_b7`, the first 40 columns of a `+K6COLS` trace are identical to the
default export. Signal names are `pe_engine`'s.

| column | RTL | note |
|---|---|---|
| `buf` | `l_bufv` | |
| `bnpf` | no-prefetch(`l_buf[l]`) | **no flop**: the buffer word's class is recomputed at its load (`pre_cls(l_buf)`). The monitor computes it from the word, so it is still compared |
| `pb` | `pb` | the model marks a killed fetch by setting its `pb` (a proof device), the RTL does not; compared: the value the last scan wrote (`replay_k6.pb_scan`, 12-29) |
| `npf` | no-prefetch(slot) from `l_cls[s]` / `l_act[s]` | **no flop**: folded into the slot's class (`g_sreq` `h_npf`/`s_npf`). Computed, so compared. Invalid slots carry the class of their last word |
| `pkill` | `pkill` | |
| `pedge` | `pedge && pst != P_SCAN` | the P_CAP step does not clear `pedge`. The next scan does. Every RTL read of `pedge` is gated off P_SCAN, so the masked value is the RTL's effective tag |
| `bedge` | `tg_b` | |
| `sedge` | `tg_s[2·lane + slot]` | same packing as `actv` |
| `win_raw_v`, `win_raw` | `winner_v`, `winner` | already unmasked: the armed mask (`w_armed`) is applied after the argmin |
| `sreq_v`, `sreq` | `sq_v`, `sq_w` | the FCFS requester's pick. The scan uses it only when branch 1 does not go first |
| `pick_v`, `pick` | `pf_v`, `pf_w` | the (b') target before its register (`pf_q`) |
| `usb_rx` | `st == WB && usb_act` | the condition that sets `usb_on` |
| `hit` | `arm_hit` | |
| `ret` | `st == WB && act_retire` | |
| `xd` | `wb_dly − l_t[cur]` at WB, else 0 | signed. See C below |
| `fnpf` | no-prefetch(`cap_word`) at P_CAP, else 0 | |
| `pc0`..`pc4`, `paddr` | `(l_pc[l] − ACT_BASE) / ACT_BYTES`, `(paddr − ACT_BASE) / ACT_BYTES` | the same word index as `pe_isa` `base_word`. `-1` if the value is not a word address |

Here "no-prefetch" means `pre_cls` `C_BR`, or `C_REARM` at level 0 (a chaining re-arm), which is
the RTL's own term. No state column is reported as not compared.

**C, the header field.** `read_header(img, l)["t"]` is **not** the lane's minimum delay. It is the
lane's inner period `l_t`, which only SYMDEF and the HALF phase read. A writeback adds `wb_dly`,
the word's own price (`pe_isa.dispatch_delay`). On `quick_b7`, lanes 1–4 have `t = 40` and
words of 8–11 cycles, and 3,660 of 4,770 writebacks have `xd < 0`. With `xd = wb_dly − t`,
`ts + dly + xd` is exact in the Python replay. It is not a `Nat` like Lean's `P.ext`, though. Use
`dly = 0, xd = wb_dly`, or `dly` = the lane's minimum `dispatch_delay` if a `Nat` is needed.
Other `ts` writers that the model does not have: the HALF/park rebase offset, `win_fire`,
`rean_hit`, `rr_hit` and the V2E4 cap. None of them fires on `quick_b7`.

**First real trace (`quick_b7` of `run_ftflush` on `tb_arm2`, one fall at arming + 30, 20,000
rows): RED at row 1, `pedge` model False, RTL True.** Causes, in the order a replay meets them:

1. **The tag is set before the arming.** Piece 3 raises at the FT ARM's *capture*, so the edge
   word (PC+2) is fetched tagged while the ARM is still in a slot. `facts()` sets `pet` only for
   an armed lane. On this trace, 0 of 223 tagged issues have the lane armed. At 222 of 223 FT
   writebacks the tagged fetch is in flight, and at 1 it is held in the spare.
2. **The fetch order is edge first.** The ghost index `psq = nr + held` numbers words in fetch
   order. That gives the edge word PC+1's index, so `k` picks the wrong word. With `pet` taken
   from the RTL (a scratch driver, not committed), the replay runs to row 39, the edge flush. The
   model keeps the head (PC+1). The RTL keeps the tagged spare (PC+2), and that is what
   K1 / FTKEEP require.
3. **The tags after an edge flush differ.** The model keeps `sedge` on the kept word, while the
   RTL clears every tag of the lane (`tg_s`, `tg_b`). This was seen in the same row-39 diff.
4. **Branch 1 targets `pf_q`.** It never targets `winq`. All 2,317 branch-1 issues on this trace go
   to the registered (b') target and none to `winner_q`. `main()` runs with `pick = False`, so
   `br1` reads `winq` and diverges at the first one. With `pick = True`, the model's `winq` is
   `pf_q`, but the trace's existing `winq` column is `winner_q`. A `pick` run needs its own `winq`
   column.
