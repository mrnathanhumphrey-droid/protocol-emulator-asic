import JLane.K6SlotCharge
/-!
# a2/dstar (12-24, a checker-side ask) -- the slot-fetch count per window, by the RTL's owed-word counter

`BufEng.slot_countB` bounds a lane's slot fetches by its retirements + 2, on `runB`, which never
flushes; its potential argues that only a retirement lowers a lane's held words, which K6's run
(`stepBT6`, a flush at every arming end) breaks. The RTL counts differently and needs no such
argument: the requester names lane `u` only while `sq_n[u] ≠ 0` (`pe_engine.v` 3592, `sq_ok`);
`sq_n[u]` is set to 2 only by the capture of an ARM of `u` (`cap_raise`, 3668 / 4603), loses 1 at
every capture for `u` (4605), and is cleared at a FALLTHROUGH flush (around 6130) and at reset
(248). A flush can only clear the counter, never refill it.

So, with `Φ n` = the owed words not yet in flight (`sq_n[u]` less a fetch of `u` in flight), each
slot issue of `u` lowers `Φ` by one, an ARM capture raises it to at most 2, and nothing else raises
it. **Over any window, lane `u`'s slot fetches ≤ `Φ` at the window's start (≤ 2) + 2 × `u`'s ARM
captures in the window** -- flushes, retirements and the requester's choice among owed lanes do
not enter (the checker's `c` is 0 in this form). The potential's step is the RTL contract `slot_owe`
(the three RTL lines above; must-fire owed); the counting is proved here:

* `cntN`, `pot_count` -- the potential argument on any sequence;
* `slot_issues_le` -- `≤ Φ a + 2 · arms`, and with `Φ a ≤ 2`, `≤ 2 + 2 · arms`;
* `slotCnt_le_sum` -- the victim's slot count (`K6SlotCharge.slotCnt`, other lanes' issues) is
  at most the sum of the other lanes' own issue counts, so `hB_of_counts`'s `NS` is
  `Σ_{u ≠ y} (2 + 2 · ARM captures of u per window)`;
* `pot_count_sat` -- satisfiability: a lane that never arms has `Φ ≡ 0` and no issue.
-/
namespace JLane

/-- How many of the cycles `a, …, a + m - 1` satisfy `f`. -/
def cntN (f : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | a, m + 1 => (if f a = true then 1 else 0) + cntN f (a + 1) m

/-- **The potential argument.** If every step lowers `Φ` by each issue and raises it by at most 2
per ARM capture, then over `m` cycles the issues are at most `Φ` at the start plus 2 per capture. -/
theorem pot_count (iss arm : Nat → Bool) (Φ : Nat → Nat)
    (hstep : ∀ n, Φ (n + 1) + (if iss n = true then 1 else 0) ≤ Φ n + 2 * (if arm n = true then 1 else 0)) :
    ∀ m a, cntN iss a m + Φ (a + m) ≤ Φ a + 2 * cntN arm a m := by
  intro m
  induction m with
  | zero => intro a; simp [cntN]
  | succ m ih =>
    intro a
    have h1 := ih (a + 1)
    have h2 := hstep a
    show (if iss a = true then 1 else 0) + cntN iss (a + 1) m + Φ (a + (m + 1))
      ≤ Φ a + 2 * ((if arm a = true then 1 else 0) + cntN arm (a + 1) m)
    rw [show a + (m + 1) = a + 1 + m by omega]
    omega

/-- **The slot count of one lane**: at most the potential at the window's start plus two per ARM
capture in the window; at most `2 + 2 · captures` when the counter starts at most 2. -/
theorem slot_issues_le (iss arm : Nat → Bool) (Φ : Nat → Nat)
    (hstep : ∀ n, Φ (n + 1) + (if iss n = true then 1 else 0) ≤ Φ n + 2 * (if arm n = true then 1 else 0))
    (a m : Nat) (h2 : Φ a ≤ 2) : cntN iss a m ≤ 2 + 2 * cntN arm a m := by
  have := pot_count iss arm Φ hstep m a
  omega

/-- Satisfiability: a lane that never arms and never issues meets the step with `Φ ≡ 0`. -/
theorem pot_count_sat : ∀ n : Nat,
    (fun _ : Nat => 0) (n + 1) + (if (fun _ : Nat => false) n = true then 1 else 0)
      ≤ (fun _ : Nat => 0) n + 2 * (if (fun _ : Nat => false) n = true then 1 else 0) := by
  intro n; simp

section
variable (P : Program) (usb : Option Lane) (sreq : EngB → Option Lane)

/-- This scan issues a slot fetch for lane `w` (USB receive's branch 1 not first). -/
def slotFor (w : Lane) (x : EngB) : Bool :=
  decide (x.e.pst = .scan) && !usbFirst P usb x.e && decide (sreq x = some w)

/-- The five lanes' terms, summed. -/
def sumL (f : Lane → Nat) : Nat := f L0 + f L1 + f L2 + f L3 + f L4

theorem slotIss_le (y : Lane) (x : EngB) :
    (if slotIss P usb sreq y x = true then 1 else 0)
      ≤ sumL (fun w => if (decide (w ≠ y) && slotFor P usb sreq w x) = true then 1 else 0) := by
  by_cases hc : ∃ w, sreq x = some w ∧ x.e.pst = .scan ∧ usbFirst P usb x.e = false ∧ w ≠ y
  · obtain ⟨w, hq, h1, h2, h3⟩ := hc
    have hw : (if (decide (w ≠ y) && slotFor P usb sreq w x) = true then 1 else 0) = 1 := by
      simp [slotFor, h1, h2, h3, hq]
    rcases lane_cases w with rfl | rfl | rfl | rfl | rfl <;> simp only [sumL] <;> split <;> omega
  · have h0 : slotIss P usb sreq y x = false := by
      unfold slotIss
      cases hq : sreq x with
      | none => simp
      | some w =>
        by_cases h1 : x.e.pst = .scan
        · by_cases h2 : usbFirst P usb x.e = false
          · have h3 : ¬w ≠ y := fun h3 => hc ⟨w, hq, h1, h2, h3⟩
            simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
    rw [h0]
    simp

/-- **The victim's slot count, by lane**: the other lanes' issues, each lane on its own. -/
theorem slotCnt_le_sum (y : Lane) (τ : Nat → EngB) (m : Nat) :
    ∀ a, slotCnt P usb sreq y τ a m
      ≤ sumL (fun w => cntN (fun n => decide (w ≠ y) && slotFor P usb sreq w (τ n)) a m) := by
  induction m with
  | zero => intro a; simp [slotCnt, sumL, cntN]
  | succ m ih =>
    intro a
    have h1 := slotIss_le P usb sreq y (τ a)
    have h2 := ih (a + 1)
    show (if slotIss P usb sreq y (τ a) = true then 1 else 0) + slotCnt P usb sreq y τ (a + 1) m ≤ _
    simp only [sumL, cntN] at h1 h2 ⊢
    omega

end

#print axioms pot_count
#print axioms slot_issues_le
#print axioms slotCnt_le_sum

end JLane
