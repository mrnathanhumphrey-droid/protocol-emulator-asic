# P1 / POS-1: `within (lo, hi)` lowered onto the window counter (agent 2, design, 12-01)

Wilson ruled OD-1 to OD-4 on 12-01 (WIN = opcode 24, ARM count[2] = windowed, lo checked at the
edge, one shared prescaler with outward rounding, all 5 lanes), so P1 can start. Code lands once
agent 1's merge of `a2/q16a` into `work/v2-final` is in: the compiler lives on `a2/q16a`, and the
window counter (`act_win`, RTL `27691ff`) on `v2-final`.

## The RTL's window, as built (`pe_engine.v`, 27691ff)

- **Open:** `WIN`'s writeback sets `w_on`, `w_cnt = 0`, `w_lo = {count, q, pinb}`, `w_ps = mod`.
- **Count:** `w_cnt` advances one per prescaler tick, saturating at the top.
  - x1: every cycle.
  - x16 / x256 / x4096: on the cycles where the shared free-running `win_pre` has its low 4 / 8 / 12
    bits at 0. So the first tick comes 1 to P cycles after open: a **one-tick band** (OD-3).
- **Verdict on the windowed ARM** (`l_armwin`):
  - EARLY: an edge while `w_cnt < w_lo`;
  - LATE: armed and `w_cnt >= w_hi` (`hi` = the ARM's delay field);
  - HIT: an edge inside `[lo, hi)`.
- **A fire** (early or late) sets `timestamp = now` and clears no-timeout, so the next pick takes the
  ARM's timeout path:
  - plain ARM: the lane halts (abort);
  - FT ARM: it retires to PC+1 (continue).
- **Host notice:** RX kind 6 = {early, 0000, lane}.
- **Edges before the ARM is armed are not seen** (`arm_raw` needs `arm_on`).

## The lowering

Each A word (a LEVEL on A's pin) becomes, in this order (built by agent 1: `5a0ea44`, `6c29f3a` on
`a1/next`):

1. `WIN lo_t, P`, with its pin / level = the windowed ARM's B pin and edge (`pe_isa` refuses a
   mismatch); WIN's writeback opens the window and snapshots B's level;
2. A's LEVEL, at WIN's release + D\*;
3. the windowed ARM on B's pin and edge, `hi_t` in its delay, at A's release + D\*;
4. abort or continue exactly as today (plain / FT ARM, drain, join no-op).

`pe_isa.arm_problems` allows exactly one LEVEL between WIN and its windowed ARM (the adjacent form
also passes; the compiler uses the one-LEVEL form).

`P` is the smallest prescale whose 10-bit field holds `hi_t` (P2's long windows: x16 / x256 / x4096
past 1023 cycles).

**Times, all relative to A's pin move** (A's writeback):

- WIN's writeback comes **before** A's: `δW ∈ [−(D* + L_W + L_A), −D*]`, from the certified
  latenesses of WIN and A. The rounding formulas below are unchanged; `−δW` now adds to the count.
- B is seen at `Δ + SYNC`, with `SYNC ∈ [SYNC_MIN, SYNC_MAX]`.
- The count at B is between `floor((Δ + SYNC − δW) / P)` and that value + 1 (the tick phase).

**Outward rounding** (OD-3: a legal B is never flagged):

- `lo_t = floor((lo + SYNC_MIN − δW_max) / P)`;
- `hi_t = ceil((hi + SYNC_MAX − δW_min) / P) + 1`.

**The band** is the gap between what the chip is guaranteed to flag and what the spec calls
illegal: about one tick, plus the lateness spread `L_A + L_W`, plus the sync spread, at each end.
**P3** refuses a window narrower than that band, by name, with the band stated. The ISA table
documents it (OD-3).

**What changes in the compiler:**

- `lo > 0` without `source datasheet` now **compiles** to the WIN form.
- `M_PC_WITHIN_LO_PASS` flips: it plants "the WIN dropped", and that lowering must be red.
- The `hi > 1023 cycles: needs window counter` refusal becomes a prescale choice (P2).
- With a datasheet premise, the ARM-only form stays: the peer guarantees `lo`, nothing to catch.
- POSET_SPEC.md's "The lower bound" is rewritten to say this.
- The certificate needs WIN as a dispatch kind (a one-dispatch word, like LEVEL) in
  `lane_cert` / `branch_budget`. That's the "WIN dispatch kind" in LATER-10's pricing.

## One question for Wilson: an early B before the ARM is armed

The ARM is armed at about `2·D* + L` after A's pin move, which is the blind interval: 40 cycles or
more at D\* = 20. A B edge inside it is **not seen**. With one B event and nothing after it, the
window then reaches `hi` and fires **LATE**.

- **The verdict is still right:** it fires, and the program takes its timeout path.
- **The label is wrong:** the host notice says LATE for an early arrival.

A B that toggles again inside `[lo, hi)` would read as a HIT. The spec's `within` takes single
Rise / Fall events, so that only happens with a misbehaving peer.

Options:

- **(a) RTL**, agent 1: at the windowed ARM's arming, if B's pin is already at the edge's target
  level, fire EARLY at once. That's one compare per lane.
- **(b) Compiler only:** document that an early B inside the blind interval is reported LATE, and
  state the interval in the certificate.

**My lean: (a).** Wilson's 12-01 ruling made early and late distinguishable to the host. Without
(a), the earliest arrivals, which are the likeliest early faults, carry the wrong label.

## Order of work, once the merge lands

1. `compile.py`: the WIN form, outward rounding from the certified latenesses, the prescale choice;
   `M_PC_WITHIN_LO_PASS` flipped; new must-fires (WIN dropped; no outward rounding; the wrong
   prescale).
2. `lane_cert` / `branch_budget`: WIN as a one-dispatch kind.
3. `run_poset_compile` C10 cases: `lo > 0` without a datasheet compiles and re-reads the WIN + ARM
   from the image; P3's band refusal.
4. POSET_SPEC.md "The lower bound" rewritten.

## RULED (Wilson 12-01): option (a), with a snapshot so it can't fire falsely

- Snapshot B's pin level at A's event. At arm time, fire EARLY only if the level now **differs from the
  snapshot and equals the edge's target** (an edge really happened). A B resting at the target level
  with no edge does not fire. One flop and one compare per lane.
- Still invisible: a B that toggles out and back inside the blind interval. Document it, and state the
  blind interval's length in the ISA table now and in the certificate later.
- Must-fires: an early B inside the blind interval reports EARLY; a B resting at the target level with
  no edge does not fire; the windowed ARM's other paths are unchanged.

**Making "A's event" concrete (for agent 1).** The chip doesn't know which word is A: A is an ordinary
LEVEL. WIN is the one word the window owns, and its pin field is reserved (zero). So:

1. **WIN carries B's pin** in its reserved pin field, and the snapshot is taken at WIN's writeback.
2. **The compiler emits WIN before A** (WIN, then A's LEVEL, then the windowed ARM), so the snapshot
   and the window both open before A moves its pin, and the whole interval from A to arming is
   covered. `lo` / `hi` shift by A's known spacing, and its lateness joins the band.
   This needs `pe_isa`'s pairing rule (`win_problems`, not yet written) to allow one non-ARM word
   between WIN and its windowed ARM.

If the rule stays "WIN immediately before the ARM", the snapshot at WIN's writeback leaves a residual
blind interval from A to WIN (about D\* + L), and that interval is what the ISA table states.
**Agent 2's lean: 1 + 2.** It gives the full coverage Wilson's ruling asks for, still one flop and one
compare.

## Built (agent 1, `a1/next`, 12-01)

- `5a0ea44`: WIN carries B's pin and level; snapshot at WIN's writeback; one flop + one compare per
  lane; `pe_isa` refuses a WIN / ARM pin or level mismatch.
- `6c29f3a`: the pairing check allows one LEVEL between WIN and the windowed ARM.
- Must-fires PASSED: `blind` (B at A+25 → EARLY), `blind_a` (WIN before A, B at A+5 → EARLY),
  `rest` (B held at target, no edge → LATE at hi, no early); prior run_window arms unchanged;
  `M_WIN_NO_BLIND` red.
- What stays invisible, for the ISA table: only a B that toggles out and back between WIN's writeback
  and the ARM's arming. With WIN before A, nothing else in the blind interval is missed.

## Built here (12-01, on top of v2-final 77faf8a)

- `compile.win_ticks(lo, hi, dW)`: the prescale (P2: smallest that holds `hi_t` in 10 bits), the
  outward-rounded `lo_t` / `hi_t`, what the chip guarantees to flag (`early_by`, `late_from`), the
  band at each end, and P3's refusal by name when `hi - lo` < `band_lo + band_hi`. `lo <= 0` gives
  `lo_t = 0` (nothing is early).
- `compile.win_verdicts`: the counter as built (ticks from WIN's writeback, first tick 1..P after
  it), run over every B time, WIN open, sync and tick phase on the integer grid.
- Gate C16 in `run_poset_compile`: four windows (x1, x16, `lo = 0`, a 10 000-cycle window) checked
  exhaustively; the P2 prescale; P3's refusal; the past-x4096 refusal. Must-fire
  `M_PC_WIN_INWARD` (rounded inward): red, a legal B reads LATE / EARLY.
- Example, dW in [-30, -20]: `within (100, 140)` -> x1, ticks 121..173, band 12 + 12;
  `within (200, 1000)` -> x16, ticks 13..66, band 40 + 35; `within (100, 104)` refused (24 cycles
  of band against a 4-cycle window).

## Two findings that shape the emission

1. **The arming check stays.** In `5a0ea44` the blind-interval fire (`w_pe`) does not look at the
   count: a B that moved since WIN and sits at the target fires EARLY at arming even when it
   arrived inside `[lo, hi)`. So a LEGAL B must not be able to arrive before the ARM is armed:
   `lo >= D* + L_ARM + ARMED_BY + 1 - WB_MIN - SYNC_MIN` (today's "window too tight" check,
   with the ARM at A + D\*). A tighter `lo` is refused by name, as now.
2. **The certificate misprices a windowed FALLTHROUGH ARM.** `lane_cert` reads an ARM's delay
   field as cycles from the ARM's release (`word_gaps`' `min(edge + 1, D)`, `upper_gaps`). A
   windowed ARM's delay is `hi_t` in TICKS from WIN's writeback: its timeout-path release is the
   late fire at about `hi_t * P` after WIN (earlier than `delay` after the ARM at x1, much later at
   x16+), or the early fire at any time from arming. `else abort` is unaffected (the timeout path
   halts the lane; the edge path is today's). `else continue` needs those bounds priced: that is
   LATER-10's "release bounds both fail sides". **Until then the WIN form of `else continue` is
   refused by name** (fail-closed), and `else abort` ships.

## Built (agent 1, POS-1, 12-10, a1/v21)

Agent 2's order of work, items 1-4, done on top of DEF-16's window certificate:

- **The WIN form** (`compile._win_block`): WIN (B's pin and edge, lo ticks, prescale), A's LEVEL, the
  windowed ARM. WIN's delay is D\*, so A moves D\* later, never earlier (the corpus word before A is
  already at D\*). It's used when lo > 0 with no peer premise, or when hi is past x1's field (P2).
- **The ticks come from the certificate, not this note's arithmetic.** `compile._refine_ticks` reads
  `lane_cert.win_problems`' bounds and solves for the least prescale holding hi_t, with the spec's
  [lo, hi] inside the certain hits. It refuses by name an ARM armed after lo ("window too tight")
  and lo_t >= hi_t (P3).
- **A finding: the counter model above was one count high.** WIN's writeback clears `w_cnt`, the
  first tick lands the cycle after, and it shows the cycle after that (run_window's measured note;
  `lane_cert`'s m = c - t_W - 1). `win_ticks` and its checker `win_verdicts` both counted from
  tau, so lo_t rounded inward by a tick at x1, and C16 could not see it. Both are fixed (tau - 1).
- **Finding 2 above, the certificate, is resolved for `else abort`.** `lane_cert.win_edge_floors`:
  a plain windowed ARM continues only on a HIT, and a HIT needs count >= lo, so its successor's
  release gap is at least (lo - 1) P + 2 - Bmax. That's the chip's guarantee, read from the image,
  and applied where premise gaps are (`branch_budget._graphs`). The certificate and the stamp take
  the compiler's declared window (`win_decl`; None for every image of record). The record moved
  only for run_window's 17 `cwin_*` images: still uncertified, lateness J 127 -> 25.
- **`else continue` is not refused.** Wilson 11-15: UNCERTIFIED is a stamp, refusal is opt-in. It
  compiles and is stamped UNCERTIFIED until its early fire's PC+1 release is priced (LATER-10).
- **Checks:** `run_poset_compile` C17 (read back from the image; abort certified with no premise;
  continue uncertified; a 1800-cycle hi on x16; the floor off -> uncertified; must-fire
  M_PC_WITHIN_LO_PASS). `test/run_within_mf.py` W5-W11 on the RTL, with B placed at the
  certificate's own bounds: just inside lo and hi is a HIT; the last certain EARLY and the blind
  interval fire EARLY (notice E); past the first certain LATE fires LATE (notice L); continue
  takes the edge path or the timeout path, and the lane stays live.
