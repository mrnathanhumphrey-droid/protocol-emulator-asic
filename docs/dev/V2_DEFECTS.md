# v2 defects

Defects found in v2 RTL that is already in pushed history, recorded before their fix lands
(the order the 11-23 park ruling set for v1 errata). v1 (`v1-lock`) errata live in
`V1_ERRATA.md`; an entry here names whether v1 carries the defect.
Each entry names where it was found, what introduced it, how to see it, and the fix.

## V2E1 — an FT timeout leaves the edge word alive when the buffer loads it that same cycle (found 2026-11-24)

**What.** At a FALLTHROUGH timeout the K6 drop (Wilson 11-22) removes the lane's held
PC+2 word wherever it is: a tagged slot, the buffer, or a fetch in flight. In
`src/pe_engine.v` the drop reads the tags as they stand at the start of the cycle:

```verilog
if (tg_s[hix[winner]]) l_actv[hix[winner]] <= 1'b0;
if (tg_s[six[winner]]) l_actv[six[winner]] <= 1'b0;
if (tg_b[winner]) l_bufv[winner] <= 1'b0;
...
tg_s[hix[winner]] <= 1'b0;
tg_s[six[winner]] <= 1'b0;
tg_b[winner]      <= 1'b0;
```

Earlier in the same sequential block, the buffer load (`loadTo`, slot buffer piece 2)
moves a buffered word into the lane's empty spare (or empty head) and carries its tag
across. When the edge word sits in the buffer and the spare emptied the cycle
before, both fire in one cycle:

- the load writes `l_actv[spare] <= 1`, `tg_s[spare] <= 1`, `l_bufv <= 0`;
- the drop sees `tg_s[spare] = 0` (the old value), so it clears no slot; its
  `l_bufv <= 0` repeats the load's; its `tg_s[spare] <= 0` comes last and wins.

The PC+2 word ends the cycle valid in the spare with no tag. The drop missed it,
and nothing later knows it is the edge word.

**Effect.** The lane falls through to PC+1 still holding its old PC+2 word. The
FTTMO check fires the next cycle ("still holds its PC+2 after its FALLTHROUGH
timeout"). Once the lane's PC moves past that address the stale word reaches the
head, and SLOTORD fires ("the head holds the word of 40, its PC is 44"). Dispatch reads
the head, so the lane is set to issue the word of an address it has already passed.
The pin-level difference against the model has not yet been measured.

**Seen on.** Scratch images only, from the 11-24 targeted probe (Wilson's ruling of
11-24 on the unreached slot-buffer points). The start-up-order family
(`run_ftflush.dw_image(n, ds, wd)`, n 1–4, ds {2,4,6,8}, wd {4,6,8,10}) with timeouts
{2,4,8,16,40} and FT edges swept: 76 of its 320 images, 894 of 9,768 runs, every
one with the edge word in the buffer at the timeout, and no other run. Timeouts of 2
and 4 carry most of them. Smallest witness: `dw_image(1, 2, 8)`, timeout 2, no FT
edge — lane 0 times out at 53,606,000 with the spare empty and the buffer holding
its tagged PC+2; FTTMO at 53,623,000.

Not reached by `run_ftflush`'s 8 images (1,127 runs) or `run_slotbuf`'s 4, which is
why the gate set stayed green. The other images of record have not been measured
for it.

**Introduced in.** e15edaa (slot buffer piece 3, the K6 drop at every timeout), on
top of bf2401a's load. Identical on ab4d2fc: the same 894 runs give the same asserts
with and without the 11-24 stale-tag clears.

**v1.** Not present: `v1-lock` has no slot buffer and no FALLTHROUGH.

**Fix.** 07a1150: `tmo_drop` is the dispatch's own drop condition, term for term, and
`tmo_ldblk` stops both buffer loads for the timeout winner whose buffer is tagged, in
that cycle only. The word stays in the buffer, where the drop's `l_bufv <= 0` removes it.
The 894 runs above give 0 asserts on the fixed RTL. `M_FT_TMO_LOADRACE` removes the
block; `run_ftflush`'s `dwrace` (`dw_image(1, 2, 8)`, timeout 2) kills it, and
`dwrace2` (`dw_image(2, 6, 4)`, timeout 16) is the second witness. Both run clean.
Agent 2's `ft_tmo_drop` (FtDrop.lean, `a2/q16a` aebf1f1, local) is the model side: the drop
wins over the load, as the fixed RTL does; `model/mf_v2e1.py` is its witness. The coverage
record (Wilson 11-24) cites it for the drop's correctness, not for reachability.

## V2E2 — an FT ARM at another FT ARM's PC+1 or PC+2 breaks the lane's word order (found 2026-11-24)

**What.** Slot buffer piece 3 gives a FALLTHROUGH ARM its two words by the slot
requester: the edge word (PC+2) first, carrying the edge tag, then the timeout word
(PC+1). While those words are owed, an ARM captured for the lane does not raise a request
of its own (`src/pe_engine.v`, `cap_isarm`: "an ARM at its PC+1 / PC+2: no nested
raise"). `pe_isa` does not refuse that placement (`arm_lane_problems` checks only that an
FT ARM has a PC+2 and that it is not a SHIFT). So an inner FT ARM at the outer one's PC+1
or PC+2 runs with `ft_ne` / `ft_nt` / `sq_n` all clear and none of its words tagged, while
its writeback still applies K6's placement (`ft_k6 = OP_ARM && mod[1] && !ft_spt`, no test
of whether the ARM raised). Two faults follow:

- **A second copy of the inner ARM's PC+1 (SLOTORD).** The lane's head holds the word of
  the inner ARM's PC+1 after its PC has moved past it, so that word sits in the lane
  twice. Consistent with this path: with no request raised, nothing outranks the round
  robin, so at the inner ARM's no-swap writeback the scan can issue `l_fpc` (PC+1),
  untagged, into the spare (`ft_spt` does not see a fetch issued in that cycle), while the
  head, left empty, is refilled from `l_pc` (PC+1 again). **The cycle-by-cycle path has
  not been traced.**
- **An untagged PC+2 kept past the inner ARM's timeout (FTTMO).** The K6 drop removes only
  tagged words; the inner ARM's PC+2 was never tagged, so it survives the timeout.

**Effect.** SLOTORD fires; the head holds a word the lane's PC has passed, so dispatch is
set to issue an address the program has already executed. FTTMO fires when the inner ARM
times out still holding its PC+2. The pin-level difference against the model has not been
measured.

**Seen on.** Scratch images only, from the 11-24 probe of agent 2's `siss` question (an
untagged word issued into the spare in an FT ARM's no-swap writeback cycle). Lane 0 =
`[A, A', L0, L1, L0, loop]` (inner FT ARM at PC+1, "n1") or `[A, L0, A', L1, L0, loop]` (at
PC+2, "n2"), both ARMs on `run_arm2`'s pin A, timeouts {2, 8, 40}; lanes 1-4 idle or busy
(words of d = b + k, b in {2, 4, 6, 8, 10}); flips -1 and armed-6 .. armed+60, `tb_arm2`
with `run_ftflush`'s arguments. 2,448 runs on f04d66b:

- n1, idle port: SLOTORD in all 68 runs at every timeout, no edge needed. Smallest
  witness: n1, timeout 2, idle, no edge -- "lane 0's head holds the word of 40, its PC is
  44" (words from 32: the inner ARM is at 36, its PC+1 at 40).
- n1, busy port: FTTMO at timeout 40 (3 to 18 runs per image), none at 2 or 8 -- "still
  holds its PC+2 (44)", the inner ARM's PC+2.
- n2: SLOTORD at timeouts 8 and 40 (3 to 38 runs per image; at 40 on the idle port FTTMO
  too, 29 runs), none at 2.

No image of record places an ARM at an FT ARM's PC+1 or PC+2, which is why the gate set
stayed green.

**Introduced in.** e15edaa (slot buffer piece 3). The four strongest witnesses (n1 t2 idle,
n1 t40 b4, n2 t8 idle, n2 t40 idle; 272 runs each) built on the current `tb_arm2`:
bf2401a (piece 2, which has SLOTORD) 0 asserts; e15edaa 68 / 18 / 3 / 38 asserting runs;
f04d66b identical. FTTMO and the K6 drop first exist in e15edaa, so its half cannot be
checked earlier. f07ce27 (before the slot buffer) has neither check and gives 0, which
shows nothing.

**v1.** Not present: `v1-lock` has no slot buffer and no FALLTHROUGH.

**Fix (Wilson 11-25): refused at load, FT-at-FT only.** `pe_isa.arm_lane_problems` refuses a
FALLTHROUGH ARM at another FT ARM's PC+1 or PC+2 ("V2E2"); all 36 witness images behind the
2,448 runs above are refused, for that reason. `run_arm2`'s lane cases `ft_at_ft_pc1` /
`ft_at_ft_pc2` must be refused naming V2E2; `plain_at_ft_pc1` and `ft_edge_arm` (plain at PC+2)
must be accepted.

**A PLAIN ARM at an FT ARM's PC+1 / PC+2 stays legal** (the usbdev_dev = usbdev_fpga and L*_seq
placement). Structural, from `src/pe_engine.v` at 3f18e0e:
- `ft_k6 = (a_op == OP_ARM) && a_mod[1] && !ft_spt` (L3263): K6's no-swap writeback needs `mod[1]`,
  the FALLTHROUGH bit, so a plain ARM always swaps (`if ((SPL > 1) && !ft_k6) l_sel[cur] <= ...`,
  L5162) and never takes the no-swap path that leaves the second copy of PC+1 (SLOTORD);
- `l_armft[cur] <= a_mod[1]` (L4677), and both the fall-through at timeout (L4165) and the K6 drop
  (`tmo_drop`, L3284-3291) need `l_armft`: a plain ARM's timeout halts the lane and keeps no PC+2,
  so the FTTMO half cannot arise;
- what the two kinds share -- an ARM captured while the outer FT ARM owes words raises no request
  (`cap_isarm`, L3251) -- is not enough alone: the fault needs the FT-only writeback or timeout.
Measured (11-25): a plain ARM at PC+1 / PC+2, the same family as above (36 images, timeouts
2/8/40, idle + 5 busy loads, flips -1 and armed-6..+60), **0 / 2,448** asserting runs, with the
control live (the same harness with the inner ARM FT fires SLOTORD at once); usbdev's device image
across all 19 `run_usbaddr` scenarios with the host shifted 0-59 cycles, **0 / 1,140**.
Locked by `run_ftflush`'s `plain1` / `plain2` (+ `_t2`) images, which the clean build must run with
no assert. The plain placement pairs (plain at FT PC+1, plain at FT PC+2) are COVERED by this
probe; they go into the placement-pair audit (Wilson item 7, not yet built) as covered, citing it.

## V2E3 — a one-cycle `run` drop as a walk ends lets stage 0's next P_WAIT exit on the OLD walk's done (found 2026-11-28)

**What.** `pe_pit_s0` pipes the decoder's `walk_done` through `wdone_p1` / `wdone_p2`
(`src/project.v`, the shared pipeline register: `wdone_p1 <= walk_done; wdone_p2 <= wdone_p1;`),
and stage 0 leaves `P_WAIT` on `wdone_p2`. Only reset clears the pipe; `!run` does not. If `run`
drops for exactly one cycle while a walk's done marker is in the pipe, the restarted run's first
walk enters `P_WAIT` with the old marker still one or two cycles from `wdone_p2`, and stage 0 leaves
`P_WAIT` on it, before its own walk has delivered a record.

**Effect.** Stage 0 proceeds past a walk that has not run: the phase after that `P_WAIT` reads per-wire
state the new walk has not yet built. The pin-level difference (which roles, refusal or record it
changes) has not been measured.

**Seen on.** The walker-contract proof (`walk.sby`, 2026-11-28, pe_pit_s0 with pe_pit_s12, free
inputs): the contract holds only with an environment assumption that a `run` low pulse lasts at least
two cycles, and the stale marker is what that assumption excludes. No image or bench of record drops
`run` for one cycle, which is why the gate set stayed green. Whether a host can produce a one-cycle
drop through the mode path is not established; the fix makes the question moot.

**Introduced in.** 76523de (v2 PIT stage 0: pipelined fold, the shared pipeline register).

**v1.** Not present: `v1-lock` has no PIT.

**Fix (Wilson 11-29): clear the pipe on `!run`, in RTL.** A host rule ("hold `run` low for at least
two cycles") would be a trap of the same class as V2E2; the RTL fix is cheap. `wdone_p1` / `wdone_p2`
take 0 while `run` is low. Must-fire: `run` drops for exactly one cycle as a walk ends, and stage 0's
next `P_WAIT` must not exit on the old done (red on the pre-fix RTL, green after). `walk.sby` then
drops its two-cycle assumption. Lands with the acc split and the a1 revert's successor commit, so the
netlist re-rolls once.

**Reachable trace (BMC, 2026-11-29; recorded, Wilson 11-29).** The must-fire as a bounded model check
on `pe_pit_s0` with the gold `pe_pit_s12` inside: from reset, free inputs, the record count held
while a run lasts (`walk.sby`'s environment), and NO assumption on `run`'s pulse width. The property:
every exit from `P_WAIT` (phase 21) follows a decoder `walk_done` seen after that `P_WAIT` was entered.
On the pre-fix stage 0 it fails at step 5:

| step | `rst_n` | `run` | phase | `walk_done` | `wdone_p2` |
|---|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 1 | 1 | 0 | 0 | 0 |
| 2 | 1 | 1 | 21 (`P_WAIT`) | 0 | 0 |
| 3 | 1 | **0** | 21 | **1** | 0 |
| 4 | 1 | 1 | 0 | 0 | 0 |
| 5 | 1 | 1 | 21 (the restart's `P_WAIT`) | 0 | **1**: exits on the old done |

`run` drops for exactly one cycle, on the cycle of the walk's `walk_done`. The restart's first
`P_WAIT` then meets that marker at `wdone_p2`, with no `walk_done` of its own since it entered.

**Fixed in.** 46e7a52: `wdone_p1 <= walk_done & run; wdone_p2 <= wdone_p1 & run;`. The same check
passes to depth 40 on the fixed stage 0. Evidence, kept off-repo with agent 1's proof runs (the
repo ignores `*.vcd`): the counterexample `wd_pre/engine_0/trace.vcd`, the failing run
`wd_pre.run.log` (smtbmc yices, FAIL at step 5, 4 s) and the passing run `wd_fix.run.log` (PASS
to depth 40, 117 s). The coverage re-sweep after the fix measured the same toggle points as before
it.

## V2E4 — a WAIT whose POST comes more than 2^15 cycles after its release stalls to release + 2^16 (found 2026-12-01) — FIXED (option 1, Wilson 12-01)

**What.** A lane's release term in `src/pe_engine.v` is the sign of a 16-bit difference
(`TS_W = 16`):

```verilog
rel_q[i] <= live_n[i] & ~tf_diff(now_n, ts_n[i]) & ~(armed_n[i] & notmo_n[i]);
// tf_diff(a, t) = (a - t)[TS_W-1]
```

That compare is wrap-safe only while `now - l_timestamp < 2^15`. Condition 1.6b keeps it there
by bounding the live-deadline spread plus the response time `r`; it does not bound the time a
lane is held by the flag ENABLE. A head WAIT keeps its timestamp (its release) for as long as
its flag has no count, and nothing rebases it. The untimed ARM, the other indefinite wait, is
rebased to `now` by its edge. Once the wait passes 2^15 cycles, `now - ts` reads negative:
`rel_q` drops to 0, and when the POST lands the lane is not released again until `now` comes
round to `ts + 2^16`. The next word is timed from the same stale stamp (`ts + D`), so it
waits again, to `ts + 2^16 + D`.

**Effect.** The waiter resumes at its release + 2^16 + D instead of a few cycles after the
POST. No fault is raised and no pin takes a wrong value; the lane's next action is late by
`2^16 - G + D` cycles, for a POST `G` cycles after the release with `G mod 2^16` in
[2^15, 2^16). The worst case is G just over 2^15: ~2^15 cycles, **546 us at 60 MHz** (655 us
at the FPGA's 50 MHz).

**Seen on.** `test/run_flags.py`, the V2E4 arms (RTL-11, timer T10): lane 0 WAITs on flag 5,
lane 1 POSTs it `G` cycles after the WAIT's release (`G` measured from the pins).

| arm | G (POST after release) | waiter's next edge after the POST | extra over arm (a) |
|---|---|---|---|
| (a) | 32,741 (< 2^15) | 5 | 0 |
| (b) | 32,840 (>= 2^15) | 32,736 = 2^16 - G + D | 32,731 cycles = 545.5 us |
| (c) | 40,000 | 25,576 = 2^16 - G + D | 25,571 cycles = 426.2 us |

These were the arms as declared (91c1ce3). Since the fix they judge correct behaviour; the
old values are now `M_WAIT_NO_CAP`'s must-fire (below).

**Introduced in.** d644855 (inter-lane event flags: POST / WAIT).

**v1.** Not present: `v1-lock` has no event flags.

**Fix.** b8f12e1 (Wilson 12-01: option 1, cap at 2^14). In `src/pe_engine.v`, `wblk[i]` = a
live, unarmed lane whose valid head is a WAIT with no count on its flag; `wcap[i]` = `run &
wblk[i]` and `now_n - l_timestamp[i]` in [2^14, 2^15). While `wcap` holds, the stamp is held at
`now_n - 2^14` (`WCAP_LATE`): the lowest-priority arm of `ts_n` and a write in the lane block
placed ahead of the dispatch case, so WB / rebase / window / re-anchor / clock-recovery writes
still win, in the same order as `ts_n`, and `rel_q` / `key_q` stay exact. One more source on each
lane's timestamp mux, a 16-bit subtract and a two-bit test. A WAIT never more than 2^14 late
behaves exactly as before; past it, the lane resumes at the pick and its catch-up is capped at
2^14 cycles. Rejected: option 2 (rebase to `now` -- moves every late POST's judged lag) and
option 3 (a program rule -- not provable when the poster waits on an external edge).

**Consumers of a lane's stamp / lateness** (read from `src/pe_engine.v`, 12-01):

| consumer | reads | ordering among waits > 2^14 late matters? |
|---|---|---|
| `rel_q` (release) | `tf_diff(now_n, ts_n)` | no: the defect site; a capped stamp is released |
| `key_q` -> dispatch argmin (`winner`) | `ts_n + ld_n - now_n`, unsigned `<`, ties to the lower lane | see below |
| `key_q` -> prefetch argmin (`pf_w`) | the same keys, released lanes with an EMPTY head | no: a capped lane has a valid head (the WAIT), so it is never a candidate while capped |
| ST_WB `l_timestamp[cur] += wb_dly` | the stamp | the intended change: the words after the WAIT are timed from the capped stamp |
| `rean_cap` / `rean_tq` (USB re-anchor) | `ts_n[USB_LANE]` | no: gated by `u_watch` (head is a USB receive), disjoint from a head WAIT |
| `r_cap` / `r_err` / `r_clamp` (clock recovery) | `l_timestamp` | no: gated by `r_watch` (head is a receive), disjoint |
| K11 assertion, FTREL assertion (sim) | `l_timestamp` of armed / FT lanes | no: the cap excludes armed lanes |
| benches: `branch_check.vh` (bc_samp / bc_ctl), `clocked_conform.vh` (v3_dl, B-GAP), `tb_w.v` (ts_diff), `tr_mon.v`, `tb_usbrx.v` | lateness of the dispatched word | report only; none of their images holds a WAIT 2^14 late |

**Ordering beyond the cap.** The key is `l_timestamp + l_d - now` mod 2^16, compared unsigned, so
an overdue lane sits in the top half and the most overdue goes first. A capped waiter's key is
`2^16 - 2^14 + l_d` (was `2^16 - L + l_d` for lateness L). Its order against another ready lane
x changes only if x is itself overdue by more than `2^14 - l_d(waiter) + l_d(x)`. That is (i)
another capped waiter: all capped waiters' keys differ only by `l_d`, so two waiters released by
one POST are picked by `l_d`, then lane index, not by age; or (ii) a lane whose own lateness
(A2's `r`) is near 2^14. Condition 1.6b bounds only `spread + max r < 2^15`, so (ii) is
not excluded by a check; no gate prices r there (A2's r values are tens of cycles), and a lane
held that long would itself be outside A2's model. **Nothing depends on the lost order:**
the flag lag proof (`pe_isa.flag_lag_bound`) counts POSTs and consumes per flag, with no order
between waiters; the Lean model (lean/JLane) has no flag ENABLE (Nat stamps, `ts` moves only at WB /
rebase, the scheduler `win` an input), so a lane held by a WAIT is outside it; K9 / K10 are port
and edge-timing premises and K11 is armed lanes only; A2 is an EDF response-time bound over
releases, and a WAIT hold is not an A2 arrival. The cap moves the waiter's deadline later, so
it takes priority from other lanes no more than before. Where it does show: the order between
two waiters on one flag, both > 2^14 late, when one POST releases them both (which one consumes
the count is by `l_d` / lane index). No contract or proof names that order.

**Arms** (`test/run_flags.py`, b8f12e1):

| arm | G (POST after release) | waiter after the POST (fixed) | `M_WAIT_NO_CAP` (the old RTL) |
|---|---|---|---|
| (a) | 32,741 | 5 | 5 (G mod 2^16 < 2^15) |
| (b) | 32,841 (32,840 under the mutant) | 5 | 32,736 -- RED |
| (c) | 40,001 (40,000) | 5 | 25,576 -- RED |
| (d) | 105,001 (105,000; G mod 2^16 = 39,464) | 5 | 26,112 -- RED |
| (e) | 70,001 (G mod 2^16 = 4,465) | 5 | 5 (the old RTL's lucky half) |

5 is the pick alone, the same as a prompt POST: the capped stamp is still released, so the waiter
is picked once its count shows. The mutant must give `2^16 - (G mod 2^16) + D` (+- 3) on every
arm and RED on exactly (b) (c) (d). G moves by one cycle on (b) (c) (d) between the builds: past
2^15 the old RTL's waiter is unreleased, which shifts the poster's POST by a cycle; (a), released
in both, is 32,741 in both. **Cycle identity under the cap:** G 16,380 with a 255-pass toggle train
after the WAIT gives 514 EV lines, identical to the `M_WAIT_NO_CAP` build's, event for event;
G 16,400 differs first at EV 258 (+20 cycles), so the cap is live just past 2^14.

**Timing.** The cap adds a source on the readiness path (`ts_n` -> `rel_q` / `key_q`): on the
watch list of the harden of record (docs/V2_PLAN.md PHY-6).

## V2E5 — a plain ARM whose edge is captured on its timeout pick halts with the timeout (found 2026-12-02) — FIXED (option 1, Wilson 12-02)

**What.** An ARM's writeback sets the lane's stamp to its deadline (release + delay). The lane is
ready there, and the first ST_IDLE pick that names it while still armed is the timeout. In that
pick cycle `src/pe_engine.v` does two things for a plain (not FALLTHROUGH) ARM: the ST_IDLE
branch halts the lane (`live_n = 0`, `l_timeout_m` and `sticky_ovr_m` set), and the lane block's
edge capture, which reads the same cycle's `arm_hit`, clears `armed_n` and rebases the stamp to
the edge. The halt is not undone, so an edge captured on the pick cycle is reported as a timeout.

The ST_IDLE comment states the premise as "its deadline passed, and no edge of the requested
polarity ever came". In this cycle an edge did come. The FALLTHROUGH ARM resolves the same tie
the other way: its pick only disarms, the edge's flush runs (`!ft_edge_flush[winner]` keeps the
edge word) and the lane takes PC+2. That is the rule `ArmFT.lean` ("the edge on an armed lane
wins until that decision, including its own cycle") and `ArmT.lean` (`hit_tmo_excl`) prove, and
the rule RTL-14 (T6) measured. The plain ARM is outside that fragment, and no document states
its tie rule.

**Effect.** A peer that answers on the exact pick cycle of a plain ARM reads as silent: the lane
halts, status bit 3 is set, and the program stops. The direction is the safe one (Ruling 2
forbids a timeout read as an edge, and this is the reverse). The window is one cycle, and it
moves with the scheduler: the pick is the first idle cycle at or after the deadline that the
lane wins, so an edge after the deadline but before a late pick still releases the lane
normally. The edge capture's side effects also run on the halting lane: the stamp is rebased,
`l_ckpark` is cleared, and on the USB / CAN lane the packet state restarts. The lane is halted,
so none of these is observable until a reload.

**Seen on.** `test/run_arm2.py`, the T1 arms (RTL-19): A5's `edge` program on lane 1 (plain fall
ARM, timeout 200), alone, so the pick is the deadline cycle. Armed 122, deadline 319 = armed +
197:

| arm | edge captured | disarmed | halted | uo_out[0] (edge path) | l_timeout |
|---|---|---|---|---|---|
| T1a deadline - 1 | 318 | 319 | 555 (the next arming's timeout) | 334 = capture + K (16) | from 555 only |
| **T1b deadline** | **319** | **320** | **320** | **never** | **1** |
| T1c deadline + 1 | not captured | 320 | 320 | never | 1 |
| T2b (the FT twin) deadline | 319 | 320 | never | 335 = capture + K | 0 |

**Introduced in.** The ARM's edge capture and timeout (`SPEC_V4_EDGE_CAPTURE.md`; the ST_IDLE halt's text dates to f028322).
The ST_IDLE halt and the lane block's edge capture have run in this order since then.

**v1.** Present: `v1-lock` has the same ST_IDLE halt (`if (w_armed)`, l.2490) ahead of the lane
block's `if (arm_hit[i])` (l.3442). Kept on v1 and recorded as erratum E3 (`V1_ERRATA.md`): the
one cycle at which a v1 program does not run identically on v2.

**Fix options** (as declared before the ruling; Wilson 12-02 chose option 1, below):
1. **The edge wins its own cycle, as FALLTHROUGH.** Gate the plain halt with the winner's
   `arm_hit` (`w_armed & ~|(winner_oh & arm_hit)`). The pick cycle then dispatches nothing (it
   already cannot: `cur_ld` has `~w_armed`) and the edge releases the lane next cycle (rebase,
   K4's timing). Cost: a 5-way AND-OR into one condition, outside the PIT block. One tie rule for
   both ARM kinds, the one the Lean model already uses. T1b's golden becomes the edge path, and
   a must-fire restoring the halt turns it red. Lean: no change (plain ARMs are outside the
   FALLTHROUGH fragment); A2: none (no release moves earlier than an edge).
2. **Declare the deadline exclusive for a plain ARM.** An edge must be captured before the
   timeout pick. State it in HOST_INTERFACE / the ISA table beside FALLTHROUGH's opposite rule,
   correct the ST_IDLE comment's premise, and say the edge side effects on the halting lane are
   unobservable. No logic change; T1b stays as is.
3. **Option 2 plus the side-effect cleanup.** Also gate the lane block's edge capture off a lane
   halting this cycle, so a halted lane keeps its deadline stamp. A small change for a cosmetic
   gain; listed for completeness.

My lean: option 1. The cost is small, and it gives one rule for both ARM kinds.

**Fix.** 6eec010 (Wilson 12-02: option 1, the edge wins). In `src/pe_engine.v` the ST_IDLE
plain-ARM halt is nested under `if (!arm_hit[winner])` -- the halting lane's OWN capture, never a
reduction over lanes. On the tie the pick sets nothing (no halt, no `l_timeout`, no sticky) and
dispatches nothing (`cur_ld` already has `~w_armed`); the lane block's capture disarms, captures
and rebases the stamp to the edge exactly as at deadline - 1, and the lane's next word is picked
from the rebase. The ST_IDLE comment's premise ("no edge ever came") now holds. The deadline is
inclusive for both ARM kinds. `M_ARM_TIE_TMO` restores the halt (2 preprocessed lines).

**Arms** (`test/run_arm2.py`, 6eec010; armed 122, deadline 319, K 16):

| arm | edge captured | disarmed | halted | uo_out[0] | l_timeout | before the fix |
|---|---|---|---|---|---|---|
| T1a deadline - 1 | 318 | 319 | 555 (next arming) | 334 | 0 | unchanged |
| **T1b deadline** | **319** | **320** | **556 (next arming)** | **335** | **0** | halt 320, no edge path |
| T1c deadline + 1 | not captured | 320 | 320 | never | 1 | unchanged |
| T2a-c (FT) | | | | | | unchanged |

T1b is T1a shifted by exactly one cycle. Must-fires: `M_ARM_TIE_TMO` red on T1b only (1 of 6
arms); `M_ARM_TMO_LATE` (a plain deadline + 1) stays, now red on T1c (its edge one past the
deadline taken; 3 of 6 red) -- with the fix it no longer changes T1b; `M_FT_TMO_LATE` red on T2c.

**Only the tie cycle changed.** The term reads `arm_hit[winner]` on a cycle where the winner is
still armed and picked; any other cycle is untouched (all six T1 / T2 arms but T1b unchanged, and
`M_ARM_TIE_TMO` reds T1b alone). Images of record, scanned (each lane's reachable words,
`pe_isa._lane_cfg`; the list is `model/cert_stamp.IMAGES_OF_RECORD` + `_PENDING` + `fpga/images/`):

| image | plain timed ARMs | tie possible | evidence |
|---|---|---|---|
| `fpga/images/usbdev_fpga.hex` | 0 (lane 0: 21 untimed, 2 FT) | no | no plain timed ARM |
| `usbdev_dev.hex` (pending, `usbdev.image()`) | 0 (lane 0: 21 untimed, 2 FT) | no | no plain timed ARM |
| `fpga/images/uart_rx_board.hex` | 0 (lane 0: 1 untimed) | no | no plain timed ARM |
| `fpga/images/uart_rx_board_nostop.hex` | 0 (lane 0: 1 untimed) | no | no plain timed ARM |
| `fpga/images/i2c_fram_fpga.hex` | 0 (no ARM; its parks are untimed) | no | no plain timed ARM |

No image of record carries a plain timed ARM, so none can see the tie. Outside the record, the
static universe's plain timed ARMs are test images only: `armnone_image` (PIN_NONE, never fires),
`corpus_all5` lane 4 and `corpus_uartrx` lane 0 (timeout 300 each); gate_v2_equiv on the fix: corpus_uartrx
identical to v1; corpus_all5's (non-admissible) difference is the pre-fix one (first at record 73,
cycle 3311, as in CI before the fix), so neither reaches a tie.

**Deferred.** After the lock (certificates): the lane-cert and Lean deadline model must treat the
deadline as inclusive to match (docs/V2_PLAN.md LATER-26, a2).
**Done 12-07 (a2):** the model already treated it as inclusive (`ArmT.EngBA.tmo` has `!hit`); it is now stated
as `ArmP.ph_hit` / `stepBPR_tie_edge`, with the must-fire `model/mf_tie.py` (`step_b.TIE_MUT`).

## V2E6 — a FALLTHROUGH ARM as the last word of a LOOP body leaves the loop counter mid-count when its edge fires (found 2026-12-03) — FIXED (option 2, ruling 12-03)

**What.** `l_loop[lane]` (the LOOP counter) is written only at the LOOP word's writeback
(`src/pe_engine.v` l.5506, `l_loop[cur] <= lp_next`) and at reset (l.205). A LOOP's effective count
is `lp_eff = (l_loop == 0) ? n : l_loop` (l.2944-2949), and the comment at l.2940 promises the body
runs EXACTLY n times with the counter 0 again at the exit ("re-entrant"). A FALLTHROUGH ARM placed
as the LAST word of a LOOP body has PC+1 = the LOOP word: its timeout goes there (fine), but its
edge path goes to PC+2, PAST the LOOP word, so the lane leaves the body without the LOOP writeback
and `l_loop` keeps its mid-count value k. The next entry into a LOOP on that lane starts from k:
its body runs k times, not n.

**Effect.** One loop entry runs short (k passes instead of n) after an edge break-out; later
entries are exact again (the short entry ends at 0). No monitor sees it, the lane does not halt,
no status bit is set. The loader (`test/pe_isa.py` `loop_problems`) refuses the other break-outs
(a BRANCH_BIT / CMP_BRANCH leaving the body, a REARM inside it: "a break-out leaves the counter
mid-count", Wilson 10-27) but not this one, so an image with the shape is accepted.

**Seen on.** Found by the RTL-8 per-lane flag audit (desk, 12-03; 41 flags, this the one new
suspect). Reproduced in simulation (iverilog, `tb_arm2`, wt_e24 at 97b79a6; scratch
`probe_s1loop/s1loop.py`, image `W0 LEVEL UO0 1; W1 LEVEL UO0 0; W2 ARM uio0 fall, timeout 40,
FALLTHROUGH; W3 LOOP n=4 -> W0; W4 LEVEL UO1 1; W5 LEVEL UO1 0; W6 looping REARM`, lanes 1-4 parked;
every `pe_isa` *_problems check returns none; sim_run accepts it):

| run | entry 1 | entry 2 | entries 3-8 | asserts / FAIL lines |
|---|---|---|---|---|
| control, no edge | 4 passes | 4 | 4 each | 0 |
| edge at bench cycle 250 / 260 / 270 (iteration 2's ARM wait) | 2 passes, exits by the edge path with `l_loop` = 3 | **3 passes** (`l_loop` 3, 2, 1 at each arrival) | 4 each | 0 |

Monitor trace, edge at 260: c=3331 pc=44 loop=3 armed=1; c=3351 pc=48 loop=3 (the edge path skips
the LOOP word); c=3377 pc=32 loop=3 (the next entry does not start fresh); c=3648 pc=48 loop=0.
Inferred, not measured: an FT ARM anywhere else in the body has its edge word (PC+2) at or before
the LOOP word, so only the last body word escapes.

**Images of record.** None affected: 75 byte images scanned (the tracked `*.hex` plus the images
named in `test/benchset.py` and `model/a2_of_record.json`) hold 0 LOOP words and 2 FT ARMs, so no
FT ARM sits in a LOOP body. Gate-time generated images (run_flags' train LOOP, branch_corpus) not
scanned; no `ft=True` in those generators (inferred clean).

**Introduced in.** LOOP (opcode 10, v2) with the FALLTHROUGH ARM's PC+2 edge path; both v2.

**v1.** Not present: v1's opcodes are 3 bits (0..7), so v1 has neither LOOP nor a FALLTHROUGH ARM.

**Fix options** (declared before the ruling):
1. **The loader refuses it**, in the existing break-out family: `loop_problems` adds "a
   FALLTHROUGH ARM as a LOOP body's last word -- its edge path leaves the body past the LOOP word"
   (any FT ARM whose PC+2 lies past the body's LOOP word). No RTL change, no harden; a must-fire
   (the V2E6 image) must be refused; the scratch repro becomes the evidence arm. Programs that
   want an edge exit from a loop put the FT ARM earlier, or follow it with the LOOP word's own
   exit target.
2. **RTL: the FT edge exit clears the counter when it skips a LOOP word.** On the edge path, if
   the word at PC+1 is the lane's LOOP word (its class is pre-decoded), clear `l_loop[lane]`.
   Cost: RTL in the FT flush path + an equivalence-style proof that nothing else moves + a
   must-fire; makes "an edge exit from the body's last word" a defined break-out.
3. **Declare it defined behaviour.** A loop left by an edge resumes its remaining count at the
   next entry; state it in the ISA table beside LOOP. No change; contradicts l.2940's "exactly n,
   re-entrant" and the 10-27 rule's reason, so the comment would change too.

My lean: option 1. It is the rule the loader already applies to every other break-out, it needs
no RTL change, and no image of record has the shape.

**Ruling (12-03).** Option 2 is the fix: the FT edge exit that skips the LOOP word clears `l_loop`, with must-fires (an edge exit in any iteration then re-entry gives exactly n passes; the no-edge control unchanged; an edge in the first iteration, before the LOOP word ever ran). Option 1 is in place meanwhile as a TEMPORARY guard (the loader refuses the shape) and comes out when the fix lands. The general version -- any exit from a loop body resets the counter, full `break` support lifting the 10-27 refusals -- is to be sized and offered.

**Fix.** `src/pe_engine.v` gains a per-lane register `l_lpw` (the address of the LOOP word whose
count is running), written at the LOOP word's writeback beside `l_loop` (`l_lpw[cur] <= l_pc[cur]`)
and cleared in the reset macro. At the FT edge exit, where `l_pc` is PC+1 (the timeout path's
word), `if (l_pc[i] == l_lpw[i]) l_loop[i] <= 8'h00;`: an edge that skips the running loop's LOOP
word clears the counter, so the next entry is fresh and runs exactly n. An FT ARM deeper in the body
has PC+1 inside it and keeps the count; before any LOOP has run `l_loop` is already 0. Mutant
`M_V2E6_NOCLEAR` removes the clear (1 preprocessed line). Judged by `test/run_arm2.py` section
"V2E6" (bench `tb_arm2`, new `+LOOPTRACE` print of `uo_out[1:0]` / `l_loop`; a pass = one UO0 fall,
an entry ends at a UO1 fall), the repro image built by `pe_isa` (n = 4, FT ARM timeout 40), one edge
at an absolute run cycle (`+PHA_ABS`) inside iteration i of the first entry; the capture (`fire`)
and entry 1's pass count confirm the iteration. Measured 12-03 (passes per entry, `l_loop` at each
exit; six complete entries per run):

| arm | PHA_ABS | fire | fixed RTL | `M_V2E6_NOCLEAR` |
|---|---|---|---|---|
| control, no edge | -1 | -1 | 4(0) 4(0) 4(0) 4(0) 4(0) 4(0) | the same |
| iteration 1 | 165 | 167 | 1(0) then 4(0) x5 | the same (the counter is 0 at the first ARM) |
| iteration 2 | 265 | 267 | 2(0) then 4(0) x5 | 2(**3**) **3**(0) then 4(0) x4 -- red |
| iteration 3 | 360 | 362 | 3(0) then 4(0) x5 | 3(**2**) **2**(0) then 4(0) x4 -- red |
| iteration 4 | 455 | 457 | 4(0) then 4(0) x5 | 4(**1**) **1**(0) then 4(0) x4 -- red |

Iteration windows (measured by scan): 150 / 165 hit iteration 1 (140 / 190 miss), 246 / 265 hit 2,
343 / 360 hit 3, 435..465 hit 4 (425 / 475 miss). The judge requires every entry after the first to
run 4 with `l_loop` 0 at every exit; the must-fire requires red on iterations 2-4 and the control and
iteration 1 clean under the mutant. The image passes every `pe_isa` *_problems check. The TEMPORARY
guard is OUT (step 4): the `loop_problems` refusal, the `ftlast` arm of `test/branch_corpus.py` and
its expected reason in `test/run_branch_check.py` are removed (those three files equal 2d6f4f3~1).
`test/gate_coverage.py` re-keyed by the git-diff line map (after l.205 +1, after l.1135 +5, after
l.5506 +8, after l.5858 +15). The line numbers cited above (l.205, l.5506, l.2940-2949) are the
pre-fix ones.

## V2E7 — a fetch issued in an FT timeout's own cycle files the edge word after the drop (found 2026-12-28) — RTL fix in the tree, relock owed

**What.** At a FALLTHROUGH timeout the K6 drop removes the lane's edge word (PC+2) from the slots,
the buffer and a fetch in flight. If the edge word has not been fetched yet, none of those holds it.
When the fetch port is at `P_SCAN` in that same cycle, the scan still sees the lane's edge word owed
and can issue it. A fetch issued in the drop's cycle is in no state the drop kills, so the word is
filed after the lane has fallen through to PC+1. The FT edge has had a guard against this since
11-14 (`ft_flush`: the scan never picks a lane its edge flushes that cycle); the timeout had none.

**Effect.** If the word at PC+1 is a looping REARM, the lane's next address is its loop base, but the
filed PC+2 word is taken as its next word: K9TMO fires in the timeout's cycle, then SLOTORD ("lane 0's
head holds the word of 48, its PC is 32"). The lane runs a word the program reaches only on an edge.
It shows on the wire: in the witness below PC+2 drives UO0 low, no edge ever comes, and UO0 falls.
The lane stays live: nothing halts it.

**Seen on.** Scratch images only, from a random search over FT-timeout programs run on `tb_arm2`. The
first hit was shrunk from 28 action words to 20 and is built from constants by
`run_ftflush.tmoscan_image(d)`: lane 0 = two waits, an FT ARM with timeout 2, a REARM looping to the
base with delay `d`, `LEVEL UO0 0`, a looping REARM; four busy lanes, one with an FT ARM of its own,
keep the fetch port contended. d = 1, 2, 4 and 8 all show it. One of the no-edge run's 12 timeouts
(11 at d = 8) comes with the edge word still owed, and that one is hit. No image of record is known
to reach it (the 12-06 count below was 0).

**Introduced in.** e15edaa (slot buffer piece 3, the K6 drop at every timeout), read from the code:
the drop came in without a scan guard. The witness was not run on that commit.

**Which tags carry it.** `v2-lock`, `v2-lock.1`, `v2.1-lock` and `v2.2-lock`: `src/pe_engine.v` is the
same file (blob 6d3426d) in all four, and it is the unfixed engine measured below. **v1.** Not present:
`v1-lock` has no slot buffer and no FALLTHROUGH.

**Why it was missed.** K9 was widened to the timeout (K9TMO) on 12-06, and the clean RTL gave 0 over
1,056 images and 54,891 FT timeouts. That was read as "no scan guard is needed: both FT words are
captured before the ARM arms". The count was over the images at hand, not over every program; a short
timeout under a contended port arms the lane, and times it out, with the edge word still owed. The
must-fire of the time (`M_FT_USB_NORAISE`) showed that the check could fire, not that the clean RTL
could not reach it.

**Fix.** `tmo_flush[l] = tmo_drop && (winner == l)` is ORed into the scan's `ft_flush[l]`, so neither
scan branch issues a fetch for the lane in its drop's cycle. The dropped word is refetched only if the
program reaches it. The must-fire `M_FT_TMO_SCAN` removes that term alone.

**Measured (12-29).** `tb_arm2`, 360 cycles; "swept" = 27 runs, one edge at each cycle from 6 before to
20 after the lane's first arming:

| image | engine | no edge: assertions | no edge: UO0 first moves | swept: red runs |
|---|---|---|---|---|
| `tmoscan` (d = 1) | unfixed (f0e2284d) | K9TMO 1, SLOTORD 3 | cycle 199 | 10 of 27 |
| `tmoscan` | fixed | none | never | 0 of 27 |
| `tmoscan` | fixed + `M_FT_TMO_SCAN` | K9TMO 1, SLOTORD 3 | cycle 199 | 10 of 27 |
| `tmoscan_d8` (d = 8) | unfixed (f0e2284d) | K9TMO 1, SLOTORD 6 | cycle 202 | 10 of 27 |
| `tmoscan_d8` | fixed | none | never | 0 of 27 |
| `tmoscan_d8` | fixed + `M_FT_TMO_SCAN` | K9TMO 1, SLOTORD 6 | cycle 202 | 10 of 27 |

(Since the slot monitors were made independent of the guard, below, the mutant also gives one SLOTNPF in the
no-edge runs.)

On the fixed engine the edge word is still owed at the same one timeout of the no-edge run, so the
clean result is not vacuous. `test/run_ftflush.py` runs both images on every pass, demands K9TMO,
SLOTORD and the UO0 fall from the mutant, and demands no assertion and a still UO0 from the clean build.

**The older must-fire.** `M_FT_USB_NORAISE` reached K9TMO on `fall_t3` through the missing guard. With the
guard, all 157 runs of `fall_t3` are free of assertions under that mutant; with the guard removed as well
it is red again with no edge. K9TMO's must-fire is now `M_FT_TMO_SCAN`; the `M_FT_USB_NORAISE` row and
`fall_t3` are retired from `run_ftflush`, and `test/run_usbaddr.py` remains that mutant's killer.

**The guard is not too wide.** `M_FT_TMO_WIDE` drops the `winner` test, so one lane's timeout blocks every
lane's fetch. The slot monitors now build the flush term they expect from the edge and the timeout
themselves instead of reading `ft_flush`, and SLOTUSB goes red under that mutant on `refetch` (below) with
no edge.

**Proved.** `model/gate_engine_proof.py` proves the discard by induction for every program and pin waveform
in its scope (premises S1 to S3, docs/VERIFICATION.md section 3): from an FT timeout until the lane's next FT
ARM is fetched, no edge word is in a slot (DROPS), in the buffer (DROPB), in flight un-killed (DROPF) or
owed (DROPO), and the scan never picks the lane in the timeout's cycle (K9T). `M_FT_TMO_SCAN` is refuted at
DROPF and K9T. The proof's base is 20 cycles, too short to reach a timeout from reset; that side is the
simulation above.

**Looked at alongside: an FT edge that finds its edge word not fetched.** Until 12-29 the notes said this
never happens (0 over the images at hand, the same reasoning that missed V2E7). It happens: on `tmoscan` it
is reached in 17 of the 27 swept runs. It is not a defect. The lane empties its slots, fetches PC+2 again and
runs it once, never PC+1. Checked on random and targeted images: 4,946 runs, 553,573 executed words, 97 such
edges, 0 wrong words. `run_ftflush`'s `refetch_section` checks it on every pass, on `tmoscan`, `tmoscan_d8`
and `refetch`, with the edge in the scan, capture and buffer-load cycles and with other lanes on the port; `M_FT_NO_PKILL`,
`M_FT_SCAN_RACE` and `M_FT_NOSKIP` are red there by a wrong executed word. The cost is time: the edge word is
dispatched 6 to 12 cycles after the edge on a lightly loaded port, more when other lanes fetch first, against 2
to 6 when it was held. The certificates of record charge this refetch at every FT edge.

**Coverage.** The re-sweep on the fixed RTL (562 arms, each in three reset modes) passed on 12-29.

**Still owed.** The full suite, a harden and the relock on the fixed RTL (docs/V2_PLAN.md DEF-28).

## V2E8 — the V2E2 backstop's PC+2 does not wrap at the store's end (found 2026-12-29) — RTL fix in the tree, relock owed

**What.** The V2E2 backstop halts a lane with config_err when it dispatches a FALLTHROUGH ARM at another
FT ARM's PC+1 or PC+2. The PC+2 address was written `l_ftpc[cur] + 2 * ACT_BYTES[AW-1:0]`. The literal
`2` is 32 bits wide, so the comparison is made at 32 bits and the sum never wraps. The PC is 9 bits. For
an FT ARM at byte 504 the backstop looks for 512, and the lane's real PC+2 is byte 0.

**Effect.** An FT ARM at byte 0, reached as the PC+2 of an FT ARM at byte 504, is not halted. The lane
runs on without config_err, in the shape V2E2 showed breaks its word order; FTTMO ("lane 0 kept its PC+2
word past a timeout") fires in 13 of the 23 runs below.

**Seen on.** Test images only, written past the loader: byte 0 is lane 0's header, so the header itself has
to read as an FT ARM. `pe_isa` refuses the image, because an FT ARM in the store's last two words has no
edge path. No image the loader accepts is known to reach it.

**Introduced in.** 186964b8 (12-01), the backstop itself. **Which tags carry it.** `v2-lock`, `v2-lock.1`,
`v2.1-lock` and `v2.2-lock` (the same file in all four). **v1.** Not present: `v1-lock` has no FALLTHROUGH.

**Why it was missed.** The backstop's own test places the pair in the middle of the store, where the
32-bit and the 9-bit sums agree.

**Fix.** The sum is `l_ftpc[cur] + ACT_BYTES[AW-1:0] + ACT_BYTES[AW-1:0]`, every operand AW bits, so it
wraps as the PC does. The must-fire `M_V2E2_WIDE` is the old sum. The two other places that write
`2 * ACT_BYTES` assign the result to the AW-bit `l_fpc`, which truncates it; they are correct and unchanged.

**Measured (12-29).** `tb_arm2`, 500 cycles, 23 runs per cell: no edge, then one edge at each of cycles 150
to 213 in steps of 3. Every run dispatched both FT ARMs.

| arm | unfixed backstop | fixed | fixed + `M_V2E2_WIDE` |
|---|---|---|---|
| `end_wrap`: FT ARM at 504, the inner one at byte 0 | ran on in 23 | halted, config_err, in 23 | ran on in 23 |
| `end_pc2`: FT ARM at 232, the inner one at its PC+2 (no wrap) | halted in 23 | halted in 23 | halted in 23 |
| `end_legal`: FT ARM at 232, the next one at its PC+3 | live in 23 | live in 23 | live in 23 |

`test/run_v2e2_backstop.py` runs these arms on every pass (`M_V2E2_WIDE` on the first two). The engine proof's
CARMD (a live lane armed by an FT ARM is waiting on the ARM whose PC+1 and PC+2 the engine tracks) is refuted
under `M_V2E2_WIDE` and holds on the fix. The defect was found while that proof was being closed.

**Not covered.** An outer FT ARM at byte 508 (PC+1 is byte 0, PC+2 is byte 4) is not in the test. It
is not this defect: PC+1 is one add at the PC's width and wraps. A separate check (12-29, 22 runs) saw the
inner ARM halted in the 4 runs that time out; in the other 18 the edge comes first, PC+1 is skipped and the
inner ARM is never dispatched. The same pair in the middle of the store gives the same 4 and 18.

**Coverage.** The same re-sweep as V2E7's, passed on 12-29.

**Still owed.** The same as V2E7: the full suite, a harden and the relock (docs/V2_PLAN.md DEF-29).
