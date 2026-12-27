import JLane.DStarB0
import JLane.K6SlotCount
/-!
# a2/dstar -- DStarB0's two run premises `hbr1` and `hsq0`, discharged

* **`hbr1_of_pick`** -- `hbr1` (branch 1 targets only a lane released with an empty head the
  cycle before) holds on K6's run under the pick rule `P.pick ≠ none` (the RTL's `pf_q <= pf_w`,
  `Step.winqNext`; this is the rule the v2 RTL uses for branch 1's target, the "batch" of the
  design log): the register is the filtered pick, and `Step.winq_step`'s second case is
  exactly `hbr1`. Under the earlier rule (`P.pick = none`, named "shipped" in `Step.lean`, from
  before (b′)) the register is the dispatch winner
  `win e`, and `winq_step` gives only `win e = some w`, not an empty head: `hbr1` is then NOT a
  consequence of the step (a lane named while its head is valid, the head consumed the same
  cycle, is a branch-1 target with a valid head the cycle before), and stays a premise. Not
  proved here: that a given `P.pick` computes the RTL's `pf_w` (the `now_inc` candidate switch
  included); that is the model's reading of the RTL.
* **`hsq0_of_owe`** -- `hsq0` (no slot request) from the owed-word accounting of `K6SlotCount`:
  if the requester names `u` only while `u`'s owed count is positive (the RTL's `sq_ok`, contract
  `slot_owe`), the count steps as `pot_count`'s (an issue lowers it, only an ARM capture raises
  it, by at most 2), it starts at 0 (reset), and no ARM is ever captured (an ARM-free image),
  then the count stays 0 and the requester never names a lane.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- K6's step registers the branch-1 target by `winqNext` under the mask. -/
theorem winq_runBT6 (n : Nat) :
    (𝓡 (n + 1)).X.x.e.winq = winqNext P (winA win (𝓡 n).armed) (𝓡 n).X.x.e := by
  rw [runBT6_succ]
  have h : (stepBT6 P win usb sreq isArm edge (ftwt (𝓡 n).X.x.e.now) (pett (𝓡 n).X.x.e.now)
      (kt (𝓡 n).X.x.e.now) (𝓡 n)).X.x.e.winq
      = winqNext P (winA win (𝓡 n).armed) (𝓡 n).X.base.e := rfl
  rw [h, base_e]

/-- **`hbr1` under the batch rule** (`P.pick ≠ none`). -/
theorem hbr1_of_pick (hpick : P.pick ≠ none) :
    ∀ n w, br1 P (𝓡 (n + 1)).X.x.e = some w →
      P.live w = true ∧ (𝓡 n).X.x.e.ts w ≤ (𝓡 n).X.x.e.now ∧
        (𝓡 n).X.x.e.headValid w = false := by
  intro n w hb
  have hq := br1_winq P _ w hb
  rw [winq_runBT6] at hq
  rcases winq_step P (winA win (𝓡 n).armed) (𝓡 n).X.x.e w hq with ⟨hp, _⟩ | h
  · exact absurd hp hpick
  · exact h

end

/-- **`hsq0` from the owed-word accounting** (contract `slot_owe`), on any state sequence `x`. -/
theorem hsq0_of_owe (sreq : EngB → Option Lane) (x : Nat → EngB) (Φ : Lane → Nat → Nat)
    (iss arm : Lane → Nat → Bool)
    (hstep : ∀ u n, Φ u (n + 1) + (if iss u n = true then 1 else 0)
      ≤ Φ u n + 2 * (if arm u n = true then 1 else 0))
    (hΦ0 : ∀ u, Φ u 0 = 0) (harm : ∀ u n, arm u n = false)
    (hreq : ∀ n u, sreq (x n) = some u → 0 < Φ u n) :
    ∀ n, sreq (x n) = none := by
  intro n
  have hz : ∀ u, Φ u n = 0 := by
    intro u
    have h := pot_count (iss u) (arm u) (Φ u) (hstep u) n 0
    have hc : cntN (arm u) 0 n = 0 := by
      have : ∀ m a, cntN (arm u) a m = 0 := by
        intro m
        induction m with
        | zero => intro a; rfl
        | succ m ih => intro a; show (if arm u a = true then 1 else 0) + cntN (arm u) (a + 1) m = 0
                       rw [harm u a, ih]; rfl
      exact this n 0
    rw [hc, hΦ0 u, Nat.zero_add] at h
    omega
  cases hs : sreq (x n) with
  | none => rfl
  | some u =>
    have := hreq n u hs
    rw [hz u] at this
    omega

#print axioms hbr1_of_pick
#print axioms hsq0_of_owe

end JLane
