import JLane.DStarK6
/-!
# a2/dstar (12-24, Nate's ruling (b)) -- the slot term of a lane's port budget, the USB lane's included

Every head certificate on the run of record (`CertCR`, the USB lane's `usb_cert_rel` included)
takes the port budget `hB : chargeSumT ≤ B` over every `23 + B` window. `BufEng.chargeB` charges
the victim `y` `L_REFILL` for each scan that issues a fetch for another lane: a slot fetch (an
ARM's next words, `sreq`), unless USB receive's branch 1 goes first (`usbFirst`), or else a
branch-1 refill (`Port.charge`). So the USB lane IS charged by the other lanes' ARM slot fetches
-- its round-robin refills sit behind the slot (`pe_engine.v` 4516, `sq_yield` only lets its
branch 1 past) -- and nothing in K6Prio's response bound reads the port: the slot enters the USB
lane through its certificate's `B`, not through `prio_resp`.

This file prices that charge by counting:
* `chargeB_le_split` -- one scan's charge is at most `L_REFILL` per slot issue for another lane
  plus `L_REFILL` per branch-1 issue for another lane;
* `chargeSumT_le_counts` -- over a window, `L_REFILL · (slot issues + branch-1 issues)`;
* **`hB_of_counts`** -- the budget `hB` of ANY lane's certificate (the USB lane's included) from
  per-window counts: at most `NS` slot issues and `NB` branch-1 issues for other lanes in every
  window of at most `23 + B` cycles, and `L_REFILL · (NS + NB) ≤ B`. With the RTL's slot
  accounting (two fetches per ARM capture, `sq_n <= 2'd2` at the capture, `issue_at_capture`),
  `NS` is `2 ×` the other lanes' ARM captures per window: `branch_budget`'s `slot_charge ×
  fetches-per-ARM × arm_window_count`, which it now charges the USB lane too (CHARGE_SLOT);
* `slotCnt_none`, `hB_of_counts_sat` -- satisfiability: with no slot request the slot count is 0,
  and the arithmetic premise holds at the record's numbers (two fetches, `B = 8`).

Not here (stated): the bound `NS ≤ 2 × ARM captures` on the run rests on the RTL contracts
`issue_at_capture` and `K7`'s fetch accounting (each with a planted fault in
model/rtl_contracts.py; the count itself is contract `slot_owe`'s SLOTCNT monitor);
`BufEng.slot_countB` proves the model side for a window, not yet carried to `runBT6`.
-/
namespace JLane

section
variable (P : Program) (usb : Option Lane) (sreq : EngB → Option Lane)

/-- This scan issues a slot fetch for a lane other than `y` (USB receive's branch 1 not first). -/
def slotIss (y : Lane) (x : EngB) : Bool :=
  decide (x.e.pst = .scan) && !usbFirst P usb x.e &&
    (match sreq x with
     | some w => decide (w ≠ y)
     | none => false)

/-- This scan issues a branch-1 refill for a lane other than `y`. -/
def br1Iss (y : Lane) (x : EngB) : Bool :=
  decide (x.e.pst = .scan) &&
    (match br1 P x.e with
     | some w => decide (w ≠ y)
     | none => false)

theorem charge_le_br1 (y : Lane) (x : EngB) :
    charge P y x.e ≤ L_REFILL * (if br1Iss P y x = true then 1 else 0) := by
  unfold charge br1Iss
  cases hb : br1 P x.e with
  | none => exact Nat.zero_le _
  | some w =>
    dsimp only
    by_cases h : x.e.pst = .scan ∧ w ≠ y
    · rw [if_pos h]
      simp [h.1, h.2]
    · rw [if_neg h]
      exact Nat.zero_le _

/-- **One scan's charge, split**: slot issues and branch-1 issues for other lanes. -/
theorem chargeB_le_split (y : Lane) (x : EngB) :
    chargeB P usb sreq y x ≤ L_REFILL * (if slotIss P usb sreq y x = true then 1 else 0)
      + L_REFILL * (if br1Iss P y x = true then 1 else 0) := by
  have hc := charge_le_br1 P y x
  have hL : L_REFILL = 4 := rfl
  unfold chargeB
  by_cases hs : x.e.pst = .scan ∧ usbFirst P usb x.e = false
  · rw [if_pos hs]
    cases hq : sreq x with
    | none =>
      show charge P y x.e ≤ _
      rw [hL] at hc ⊢
      omega
    | some w =>
      show (if w ≠ y then L_REFILL else 0) ≤ _
      by_cases hw : w ≠ y
      · have h1 : slotIss P usb sreq y x = true := by
          simp [slotIss, hs.1, hs.2, hq, hw]
        rw [if_pos hw, if_pos h1, hL]
        omega
      · rw [if_neg hw]
        exact Nat.zero_le _
  · rw [if_neg hs]
    rw [hL] at hc ⊢
    omega

/-- Slot issues for lanes other than `y` over the `m` cycles of `τ` from `a`. -/
def slotCnt (y : Lane) (τ : Nat → EngB) : Nat → Nat → Nat
  | _, 0 => 0
  | a, m + 1 => (if slotIss P usb sreq y (τ a) = true then 1 else 0) + slotCnt y τ (a + 1) m

/-- Branch-1 issues for lanes other than `y` over the `m` cycles of `τ` from `a`. -/
def br1Cnt (y : Lane) (τ : Nat → EngB) : Nat → Nat → Nat
  | _, 0 => 0
  | a, m + 1 => (if br1Iss P y (τ a) = true then 1 else 0) + br1Cnt y τ (a + 1) m

/-- **The window's charge by counting.** -/
theorem chargeSumT_le_counts (y : Lane) (τ : Nat → EngB) (m : Nat) :
    ∀ a, chargeSumT P usb sreq y τ a m
      ≤ L_REFILL * slotCnt P usb sreq y τ a m + L_REFILL * br1Cnt P y τ a m := by
  induction m with
  | zero => intro a; simp [chargeSumT, slotCnt, br1Cnt]
  | succ m ih =>
    intro a
    show chargeB P usb sreq y (τ a) + chargeSumT P usb sreq y τ (a + 1) m
      ≤ L_REFILL * ((if slotIss P usb sreq y (τ a) = true then 1 else 0)
          + slotCnt P usb sreq y τ (a + 1) m)
        + L_REFILL * ((if br1Iss P y (τ a) = true then 1 else 0) + br1Cnt P y τ (a + 1) m)
    have h1 := chargeB_le_split P usb sreq y (τ a)
    have h2 := ih (a + 1)
    have hL : L_REFILL = 4 := rfl
    rw [Nat.mul_add, Nat.mul_add]
    rw [hL] at h1 h2 ⊢
    omega

/-- **The slot term of the budget** (ruling (b)): any lane's certificate budget `hB` -- the USB
lane's included -- from per-window counts of the other lanes' slot fetches (`NS`) and branch-1
refills (`NB`), with `L_REFILL · (NS + NB) ≤ B`. -/
theorem hB_of_counts (y : Lane) (τ : Nat → EngB) (T B NS NB : Nat)
    (hNS : ∀ a k, a + k ≤ T → k ≤ 23 + B → slotCnt P usb sreq y τ a k ≤ NS)
    (hNB : ∀ a k, a + k ≤ T → k ≤ 23 + B → br1Cnt P y τ a k ≤ NB)
    (hBB : L_REFILL * (NS + NB) ≤ B) :
    ∀ a k, a + k ≤ T → k ≤ 23 + B → chargeSumT P usb sreq y τ a k ≤ B := by
  intro a k hak hk
  have h1 := chargeSumT_le_counts P usb sreq y τ k a
  have h2 := hNS a k hak hk
  have h3 := hNB a k hak hk
  have h4 : L_REFILL = 4 := rfl
  rw [Nat.mul_add] at hBB
  rw [h4] at h1 hBB
  omega

/-- Satisfiability: with no slot request at all, the slot count is 0 on every window. -/
theorem slotCnt_none (y : Lane) (τ : Nat → EngB) (m : Nat) :
    ∀ a, slotCnt P usb (fun _ => none) y τ a m = 0 := by
  induction m with
  | zero => intro a; rfl
  | succ m ih =>
    intro a
    show (if slotIss P usb (fun _ => none) y (τ a) = true then 1 else 0)
      + slotCnt P usb (fun _ => none) y τ (a + 1) m = 0
    rw [ih (a + 1)]
    simp [slotIss]

end

/-- Satisfiability of `hB_of_counts`'s arithmetic at the record's slot numbers: two slot fetches
(one ARM of another lane) and no branch-1 refill per window price `B = 8`; and the zero case. -/
theorem hB_of_counts_sat : L_REFILL * (2 + 0) ≤ 8 ∧ L_REFILL * (0 + 0) ≤ 0 := by decide

#print axioms chargeB_le_split
#print axioms chargeSumT_le_counts
#print axioms hB_of_counts
#print axioms slotCnt_none

end JLane
