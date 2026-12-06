import JLane.K6Ready
import JLane.K6Keep
/-!
# S6 keep premise, timeout half -- the head at an FT timeout, from S3b (12-06)

`K6Keep.hedge_of_keep6` takes, at every timeout of `y`, a valid head holding the kept index
(`hT`). Agent 1's sweep (12-06: 1,056 images, 54,891 FT timeouts) found PC+1 in the head at every
one -- measured, not proven. The proof is already inside S3b: `K6Ready.pc1_readyT6` (no swap: the
head empty after the FT ARM's writeback, refilled within `23 + B`) and `K6Ready.pc1_heldT6` (swap:
the head valid from the start) both show the head valid at the timeout `d` on the way to their
conclusion at `d + 1`. This file exports that step:

* `pc1_head_atT6` / `pc1_head_heldAtT6` -- `y`'s head is valid at `d` (no swap / swap);
* `tmo_keep_noswapT6` / `tmo_keep_swapT6` -- with the timeout's keep (`hkeep`, contract
  `k6_timeout_keep`), `hedge_of_keep6`'s timeout premise at `d`: the head valid, holding the kept
  index.

The no-swap case keeps S3b's window premises (`hpet` k6_pc1_first, `hsp` edge_tag, `hB` the
charges) and its timing `23 + B < d`: the timeout comes after the refill bound. Not here: wiring a
run's every timeout to its window start (the FT writeback before it).
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **No swap: the head is valid at the timeout `d`** (the step inside `pc1_readyT6`). -/
theorem pc1_head_atT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (hy : P.live y = true) (A : EngBA) (B d : Nat) (hd : 23 + B < d)
    (hW : ∀ j, j ≤ d → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X)
    (hnc : ArmNCA A) (harm : A.armed y = true)
    (hfl : ∀ j, j < d → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).ends win y = false)
    (hh : A.X.x.e.headValid y = false)
    (hb0 : A.X.x.buf y = true → A.X.bedge y = false)
    (hpet : ∀ j, j < 23 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.pst = .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.base).pst
        ≠ .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.base).pl = y →
      pett (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.now = false)
    (hsp : ∀ j, j < 23 + B → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.pedge = true →
      Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.spareValid y = false)
    (hB : chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (23 + B) A ≤ B) :
    (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.headValid y = true := by
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  obtain ⟨c, hc, hv⟩ := pc1_headT6 P win usb sreq isArm edge ftwt pett kt y hy A B
    (fun j hj => hW j (by omega)) (fun j hj => hfl j (by omega)) hh hb0 hpet hsp hB
  have harmj : ∀ j, j ≤ d → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).armed y = true := by
    intro j
    induction j with
    | zero => intro _; exact harm
    | succ j ih =>
      intro hj
      rw [hR j]
      exact armed_step6 P win usb sreq isArm edge _ _ _ _ y (ih (by omega)) (hfl j (by omega))
  have hnr : ∀ j, j ≤ d → ¬((runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.st = .wb ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.cur = y) := fun j hj h =>
    armNCA_run6 P win usb sreq isArm edge ftwt pett kt j A hnc y (harmj j hj)
      ⟨by rw [h.1]; decide, h.2⟩
  have hheld : ∀ j, c ≤ j → j ≤ d →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.headValid y = true := by
    intro j hcj hjd
    induction j with
    | zero =>
      have : c = 0 := by omega
      subst this; exact hv
    | succ j ih =>
      rcases Nat.lt_or_ge c (j + 1) with hlt | hge
      · have hj := ih (by omega) (by omega)
        rw [hR j]
        exact head_keepT6 P win usb sreq isArm edge _ _ _ _ (hW j (by omega)) y hj
          (hfl j (by omega)) (hnr j (by omega))
      · have : c = j + 1 := by omega
        subst this; exact hv
  exact hheld d (by omega) (Nat.le_refl d)

/-- **Swap: the head is valid at the timeout `d`** (the step inside `pc1_heldT6`). -/
theorem pc1_head_heldAtT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (A : EngBA) (d : Nat)
    (hW : ∀ j, j ≤ d → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X)
    (hnc : ArmNCA A) (harm : A.armed y = true)
    (hfl : ∀ j, j < d → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).ends win y = false)
    (hv : A.X.x.e.headValid y = true) :
    (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.headValid y = true := by
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  have harmj : ∀ j, j ≤ d → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).armed y = true := by
    intro j
    induction j with
    | zero => intro _; exact harm
    | succ j ih =>
      intro hj
      rw [hR j]
      exact armed_step6 P win usb sreq isArm edge _ _ _ _ y (ih (by omega)) (hfl j (by omega))
  have hnr : ∀ j, j ≤ d → ¬((runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.st = .wb ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.cur = y) := fun j hj h =>
    armNCA_run6 P win usb sreq isArm edge ftwt pett kt j A hnc y (harmj j hj)
      ⟨by rw [h.1]; decide, h.2⟩
  have hheld : ∀ j, j ≤ d →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.headValid y = true := by
    intro j hjd
    induction j with
    | zero => exact hv
    | succ j ih =>
      rw [hR j]
      exact head_keepT6 P win usb sreq isArm edge _ _ _ _ (hW j (by omega)) y (ih (by omega))
        (hfl j (by omega)) (hnr j (by omega))
  exact hheld d (Nat.le_refl d)

/-- **`hedge_of_keep6`'s timeout premise at `d`, no swap**: the head valid at the timeout, holding
the kept index (with the timeout's keep, `hkeep`). -/
theorem tmo_keep_noswapT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (hy : P.live y = true) (A : EngBA) (B d : Nat) (hd : 23 + B < d)
    (hW : ∀ j, j ≤ d → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X)
    (hnc : ArmNCA A) (harm : A.armed y = true)
    (hfl : ∀ j, j < d → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).ends win y = false)
    (hh : A.X.x.e.headValid y = false)
    (hb0 : A.X.x.buf y = true → A.X.bedge y = false)
    (hpet : ∀ j, j < 23 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.pst = .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.base).pst
        ≠ .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.base).pl = y →
      pett (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.now = false)
    (hsp : ∀ j, j < 23 + B → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.pedge = true →
      Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.spareValid y = false)
    (hB : chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (23 + B) A ≤ B)
    (hkeep : (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.headValid y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now y) :
    (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.headValid y = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now y := by
  have hv := pc1_head_atT6 P win usb sreq isArm edge ftwt pett kt y hy A B d hd hW hnc harm hfl
    hh hb0 hpet hsp hB
  exact ⟨hv, hkeep hv⟩

/-- **`hedge_of_keep6`'s timeout premise at `d`, swap.** -/
theorem tmo_keep_swapT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (A : EngBA) (d : Nat)
    (hW : ∀ j, j ≤ d → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X)
    (hnc : ArmNCA A) (harm : A.armed y = true)
    (hfl : ∀ j, j < d → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).ends win y = false)
    (hv : A.X.x.e.headValid y = true)
    (hkeep : (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.headValid y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now y) :
    (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.headValid y = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now y := by
  have hv' := pc1_head_heldAtT6 P win usb sreq isArm edge ftwt pett kt y A d hW hnc harm hfl hv
  exact ⟨hv', hkeep hv'⟩

end

end JLane

#print axioms JLane.pc1_head_atT6
#print axioms JLane.pc1_head_heldAtT6
#print axioms JLane.tmo_keep_noswapT6
#print axioms JLane.tmo_keep_swapT6
