import JLane.Hold
/-!
# HoldInv — the SDA hold is invisible when no lane is released inside its hold window

`Hold` / `HoldGate` add the per-lane hold counter to the v2 engine and show the gate is open
at every decision when every live lane's delay is at least 39. The certified engines (the
buffered / K6 ones every response bound of `model/branch_budget.py` rests on) carry no hold
counter, so a hold that gates a pick is outside every one of those bounds.

This file is the bridge, for ANY engine: the hold only narrows eligibility (`rdy_rel =
rel_due & hz_q & cap_ok`), so if the engine reads eligibility only at its dispatch decisions
(`hni`) and no lane is released at a decision while its own hold counter runs (`hgap`), the
gated run IS the ungated run, cycle for cycle (`hold_invisible`). Every bound proved of the
ungated run then holds of the chip's run unchanged.

`hgap` is what the certificate checks on every image with an open-drain clocked lane
(`branch_budget.hold_refusal`): a load at the DRIVE `t` (writeback `t + 1`) ends with the
counter's last non-zero cycle `t + HS`; the lane's next release is the loading word's release
plus its release gap `g`, and the writeback is at most `Rr + 2` after that release (GapRun's
`hR`). `gap_rule`: `Rr + 2 + HS ≤ g` puts the next release past `t + HS`.
-/
namespace JLane
namespace HoldInv

/-- One lane's hold counter, one cycle (PORT_SPEC §7E, as `Hold.hcntNext`): a running counter
counts down; an idle counter takes a load. -/
def hnext (HS : Nat) (ld : Bool) : Nat → Nat
  | 0 => if ld then HS else 0
  | c + 1 => c

section
variable {E L : Type} (HS : Nat) (stp : (L → Bool) → E → E) (idle : E → Bool)
  (rel : E → L → Bool) (ld : E → L → Bool)

/-- The eligibility the RTL's `rdy_rel` is: released and the lane's hold counter idle. -/
def mask (e : E) (h : L → Nat) : L → Bool := fun l => rel e l && (h l == 0)

/-- The ungated run: the engine with eligibility = release (no hold term). -/
def urun (e0 : E) : Nat → E
  | 0 => e0
  | n + 1 => stp (rel (urun e0 n)) (urun e0 n)

/-- The hold counters along the ungated run (loads read off the ungated run). -/
def hrun (e0 : E) : Nat → L → Nat
  | 0 => fun _ => 0
  | n + 1 => fun l => hnext HS (ld (urun stp rel e0 n) l) (hrun e0 n l)

/-- The gated run: the engine reads `mask`, and the counters run beside it. -/
def grun (e0 : E) : Nat → E × (L → Nat)
  | 0 => (e0, fun _ => 0)
  | n + 1 =>
    (stp (mask rel (grun e0 n).1 (grun e0 n).2) (grun e0 n).1,
      fun l => hnext HS (ld (grun e0 n).1 l) ((grun e0 n).2 l))

/-- **Where a running counter came from.** A non-zero counter at `n` was loaded at some
`t < n`, and its value plus `n` is at most `t + HS + 1`, so `n ≤ t + HS`. -/
theorem hrun_origin (e0 : E) :
    ∀ n l, hrun HS stp rel ld e0 n l ≠ 0 →
      ∃ t, t < n ∧ ld (urun stp rel e0 t) l = true ∧
        hrun HS stp rel ld e0 n l + n ≤ t + HS + 1
  | 0, l, h => absurd rfl h
  | n + 1, l, h => by
    show ∃ t, t < n + 1 ∧ ld (urun stp rel e0 t) l = true ∧
      hnext HS (ld (urun stp rel e0 n) l) (hrun HS stp rel ld e0 n l) + (n + 1) ≤ t + HS + 1
    have h' : hnext HS (ld (urun stp rel e0 n) l) (hrun HS stp rel ld e0 n l) ≠ 0 := h
    cases hc : hrun HS stp rel ld e0 n l with
    | zero =>
      rw [hc] at h'
      cases hl : ld (urun stp rel e0 n) l with
      | false => rw [hl] at h'; exact absurd rfl h'
      | true =>
        refine ⟨n, Nat.lt_succ_self n, hl, ?_⟩
        show (if true = true then HS else 0) + (n + 1) ≤ n + HS + 1
        simp only [if_true]
        omega
    | succ c =>
      rw [hc] at h'
      have h0 : hrun HS stp rel ld e0 n l ≠ 0 := by rw [hc]; exact Nat.succ_ne_zero c
      obtain ⟨t, ht, hl, hb⟩ := hrun_origin e0 n l h0
      refine ⟨t, by omega, hl, ?_⟩
      show c + (n + 1) ≤ t + HS + 1
      rw [hc] at hb
      omega

/-- **The SDA hold is invisible.** If the engine reads eligibility only at its decisions
(`hni`) and no lane is released at a decision within `HS` cycles after a load on it (`hgap`,
read on the ungated run), the gated run is the ungated run with the counters beside it, at
every cycle. -/
theorem hold_invisible (e0 : E)
    (hni : ∀ e m m', idle e = false → stp m e = stp m' e)
    (hgap : ∀ t l, ld (urun stp rel e0 t) l = true → ∀ n, t < n → n ≤ t + HS →
      idle (urun stp rel e0 n) = true → rel (urun stp rel e0 n) l = false) :
    ∀ n, grun HS stp rel ld e0 n = (urun stp rel e0 n, hrun HS stp rel ld e0 n)
  | 0 => rfl
  | n + 1 => by
    have ih := hold_invisible e0 hni hgap n
    show (stp (mask rel (grun HS stp rel ld e0 n).1 (grun HS stp rel ld e0 n).2)
        (grun HS stp rel ld e0 n).1,
      fun l => hnext HS (ld (grun HS stp rel ld e0 n).1 l) ((grun HS stp rel ld e0 n).2 l)) =
      (stp (rel (urun stp rel e0 n)) (urun stp rel e0 n),
        fun l => hnext HS (ld (urun stp rel e0 n) l) (hrun HS stp rel ld e0 n l))
    rw [ih]
    have hs : stp (mask rel (urun stp rel e0 n) (hrun HS stp rel ld e0 n)) (urun stp rel e0 n) =
        stp (rel (urun stp rel e0 n)) (urun stp rel e0 n) := by
      cases hi : idle (urun stp rel e0 n) with
      | false => exact hni _ _ _ hi
      | true =>
        congr 1
        funext l
        show (rel (urun stp rel e0 n) l && (hrun HS stp rel ld e0 n l == 0)) =
          rel (urun stp rel e0 n) l
        cases hr : rel (urun stp rel e0 n) l with
        | false => rfl
        | true =>
          cases hz : hrun HS stp rel ld e0 n l with
          | zero => rfl
          | succ c =>
            exfalso
            have h0 : hrun HS stp rel ld e0 n l ≠ 0 := by rw [hz]; exact Nat.succ_ne_zero c
            obtain ⟨t, ht, hl, hb⟩ := hrun_origin HS stp rel ld e0 n l h0
            have := hgap t l hl n ht (by omega) hi
            rw [hr] at this
            exact Bool.noConfusion this
    rw [hs]

/-- At every decision of the gated run, every released lane's hold counter is idle: the gate
never closes on a pick. -/
theorem gate_open_gap (e0 : E)
    (hni : ∀ e m m', idle e = false → stp m e = stp m' e)
    (hgap : ∀ t l, ld (urun stp rel e0 t) l = true → ∀ n, t < n → n ≤ t + HS →
      idle (urun stp rel e0 n) = true → rel (urun stp rel e0 n) l = false)
    (n : Nat) (l : L) (hi : idle (grun HS stp rel ld e0 n).1 = true)
    (hr : rel (grun HS stp rel ld e0 n).1 l = true) :
    (grun HS stp rel ld e0 n).2 l = 0 := by
  rw [hold_invisible HS stp idle rel ld e0 hni hgap n] at hi hr ⊢
  show hrun HS stp rel ld e0 n l = 0
  cases hz : hrun HS stp rel ld e0 n l with
  | zero => rfl
  | succ c =>
    exfalso
    have h0 : hrun HS stp rel ld e0 n l ≠ 0 := by rw [hz]; exact Nat.succ_ne_zero c
    obtain ⟨t, ht, hl, hb⟩ := hrun_origin HS stp rel ld e0 n l h0
    have := hgap t l hl n ht (by omega) hi
    rw [hr] at this
    exact Bool.noConfusion this

end

/-- **The certificate's gap rule.** A loading DRIVE at `t` is written back at `wb = t + 1`,
at most `Rr + 2` after the loading word's release `r0` (GapRun's `hR`); the lane's next
release `nxt` is at least `r0 + g`. If `Rr + 2 + HS ≤ g`, the next release is after the
counter's last non-zero cycle `t + HS`: no decision inside the hold window finds the lane
released (`hgap`). -/
theorem gap_rule (HS r0 wb t Rr g nxt : Nat) (hwb : wb ≤ r0 + Rr + 2) (hdrv : wb = t + 1)
    (hg : r0 + g ≤ nxt) (hrule : Rr + 2 + HS ≤ g) : t + HS < nxt := by
  omega

/-- The rule at the chip's clock: `HS = SDA_HS = 23` (19 + 4 at 16,666 ps, `Hold.SDA_HS`). -/
theorem gap_rule_chip (r0 wb t Rr g nxt : Nat) (hwb : wb ≤ r0 + Rr + 2) (hdrv : wb = t + 1)
    (hg : r0 + g ≤ nxt) (hrule : Rr + 25 ≤ g) : t + SDA_HS < nxt := by
  have hS : SDA_HS = 23 := by decide
  rw [hS]
  exact gap_rule 23 r0 wb t Rr g nxt hwb hdrv hg (by omega)

/-- Non-vacuity: the premises hold together with a hold load on every cycle (a lane that is
never released at a decision while loading). -/
example : grun (E := Nat) (L := Unit) 23 (fun _ e => e + 1) (fun _ _ => false)
      (fun _ _ => true) 0 5 =
    (urun (E := Nat) (L := Unit) (fun _ e => e + 1) (fun _ _ => false) 0 5,
      hrun (E := Nat) (L := Unit) 23 (fun _ e => e + 1) (fun _ _ => false) (fun _ _ => true) 0 5) :=
  hold_invisible (E := Nat) (L := Unit) 23 (fun _ e => e + 1) (fun _ => true) (fun _ _ => false)
    (fun _ _ => true) 0 (fun _ _ _ h => Bool.noConfusion h) (fun _ _ _ _ _ _ _ => rfl) 5

#print axioms hrun_origin
#print axioms hold_invisible
#print axioms gate_open_gap
#print axioms gap_rule
#print axioms gap_rule_chip

end HoldInv
end JLane
