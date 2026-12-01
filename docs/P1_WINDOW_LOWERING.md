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

After each A word (a LEVEL on A's pin), the program becomes:

1. `WIN lo_t, P`, at A's release + D\* (the earliest legal spacing);
2. the windowed ARM on B's pin and edge, `hi_t` in its delay, at WIN's release + D\*;
3. abort or continue exactly as today (plain / FT ARM, drain, join no-op).

`P` is the smallest prescale whose 10-bit field holds `hi_t` (P2's long windows: x16 / x256 / x4096
past 1023 cycles).

**Times, all relative to A's pin move** (A's writeback):

- WIN's writeback is at `δW ∈ [D*, D* + L_A + L_W]`, from the certified latenesses of A and WIN.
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
