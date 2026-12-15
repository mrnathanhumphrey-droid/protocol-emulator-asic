import JLane.K6Ready
import JLane.K6Keep
import JLane.K6Close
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
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.headValid y = false →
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
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.headValid y = false →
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

/-! ### The run: every timeout's window (12-06)

At a timeout `f` of `y` the lane is armed, so `armed_originA` gives the arming writeback `t0 < f`
behind it, armed on `(t0, f]` -- hence no end of `y` in `[t0 + 1, f)`. The window runs from
`t0 + 1` to `f`. On it, either the writeback swapped (head valid at `t0 + 1`) or it did not and
S3b's window premises hold (`NoSwapWin6`). -/

/-- **S3b's no-swap window** from `A` to the timeout `d` cycles later: the head empty at the
start, a buffered word untagged, `hpet` (k6_pc1_first), `hsp` (edge_tag), the charges within `B`,
and the timing `23 + B < d`. -/
def NoSwapWin6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (A : EngBA) (B d : Nat) : Prop :=
  23 + B < d ∧ A.X.x.e.headValid y = false ∧ (A.X.x.buf y = true → A.X.bedge y = false) ∧
  (∀ j, j < 23 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.headValid y = false →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.pst = .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.base).pst
        ≠ .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.base).pl = y →
      pett (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.now = false) ∧
  (∀ j, j < 23 + B → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.pedge = true →
      Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.spareValid y = false) ∧
  chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (23 + B) A ≤ B

/-- **`hedge_of_keep6`'s timeout premise over a run** (`hT`), from each timeout's window: the
arming behind it swapped (head valid after its writeback) or met S3b's no-swap window, and the
timeout keeps the head (`hkeep`, contract `k6_timeout_keep`). -/
theorem hT_of_windows6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (hy : P.live y = true) (t : Nat)
    (h0a : A0.armed y = false) (hnc : ArmNCA A0)
    (hW : ∀ j, j ≤ t → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A0).X)
    (hkeep : ∀ f, f < t → (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).tmo win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.headValid y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y)
    (hwinw : ∀ t0 f, t0 < f → f < t →
      (runBT6 P win usb sreq isArm edge ftwt pett kt t0 A0).arms P isArm y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).tmo win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y
        (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0) B (f - (t0 + 1))) :
    ∀ f, f < t → (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).tmo win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.headValid y = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.sel y)
        = kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y := by
  intro f hf htmo
  have hsh : ∀ s j, runBT6 P win usb sreq isArm edge ftwt pett kt j
      (runBT6 P win usb sreq isArm edge ftwt pett kt s A0)
      = runBT6 P win usb sreq isArm edge ftwt pett kt (s + j) A0 :=
    fun s j => (runBT6_add P win usb sreq isArm edge ftwt pett kt s j A0).symm
  have he : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).ends win y = true := by
    unfold EngBA.ends; rw [htmo]; simp
  have harmf : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).armed y = true := by
    cases ha : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).armed y
    · rw [(unarmed_ends win _ y ha).2] at he; exact absurd he (by decide)
    · rfl
  obtain ⟨t0, ht0, hm0, -, hp⟩ := armed_originA P win usb sreq isArm edge
    (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)
    (isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0) y h0a f harmf
  have hfe : t0 + 1 + (f - (t0 + 1)) = f := by omega
  have hW' : ∀ j, j ≤ f - (t0 + 1) → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j
      (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0)).X := fun j hj => by
    rw [hsh]; exact hW _ (by omega)
  have hnc' := armNCA_run6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0 hnc
  have harm' : (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0).armed y = true :=
    hp (t0 + 1) (by omega) (by omega)
  have hfl' : ∀ j, j < f - (t0 + 1) → (runBT6 P win usb sreq isArm edge ftwt pett kt j
      (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0)).ends win y = false := by
    intro j hj
    rw [hsh]
    have ha : (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1 + j + 1) A0).armed y = true :=
      hp _ (by omega) (by omega)
    rw [runBT6_succ, armed_stepBT6] at ha
    cases hen : (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1 + j) A0).ends win y
    · rfl
    · rw [hen] at ha; simp at ha
  have hkeep' : (runBT6 P win usb sreq isArm edge ftwt pett kt (f - (t0 + 1))
      (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0)).X.x.e.headValid y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f - (t0 + 1))
        (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0)).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt (f - (t0 + 1))
          (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0)).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt (f - (t0 + 1))
          (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0)).X.x.e.now y := by
    rw [hsh, hfe]; exact hkeep f hf htmo
  rcases hwinw t0 f ht0 hf hm0 htmo with hv | ⟨B, hd, hh, hb0, hpet, hsp, hB⟩
  · have r := tmo_keep_swapT6 P win usb sreq isArm edge ftwt pett kt y _ (f - (t0 + 1))
      hW' hnc' harm' hfl' hv hkeep'
    rw [hsh, hfe] at r; exact r
  · have r := tmo_keep_noswapT6 P win usb sreq isArm edge ftwt pett kt y hy _ B (f - (t0 + 1))
      hd hW' hnc' harm' hfl' hh hb0 hpet hsp hB hkeep'
    rw [hsh, hfe] at r; exact r

/-- **`head_valid_runBT6`'s `hedge` from the keep and the windows**: `KeepTag` at every edge,
`hT_of_windows6` at every timeout -- no head premise at a timeout left. -/
theorem hedge_of_windows6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (hy : P.live y = true) (t : Nat)
    (hK : KeepTag P win usb sreq isArm edge ftwt pett kt A0)
    (h0a : A0.armed y = false) (hnc : ArmNCA A0)
    (hW : ∀ j, j ≤ t → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A0).X)
    (hkeep : ∀ f, f < t → (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).tmo win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.headValid y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y)
    (hwinw : ∀ t0 f, t0 < f → f < t →
      (runBT6 P win usb sreq isArm edge ftwt pett kt t0 A0).arms P isArm y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).tmo win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y
        (runBT6 P win usb sreq isArm edge ftwt pett kt (t0 + 1) A0) B (f - (t0 + 1))) :
    ∀ f, f < t → (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).ends win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.base.hasEdge y
        (kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y) = true :=
  hedge_of_keep6 P win usb sreq isArm edge ftwt pett kt A0 y t hK
    (hT_of_windows6 P win usb sreq isArm edge ftwt pett kt A0 y hy t h0a hnc hW hkeep hwinw)

end

/-! ### The short route: the timeout waits for the head (12-06, measured)

A timeout is the scheduler's pick (`EngBA.tmo`: `win e = some l`, ruling 1b), and the (b′)
scheduler names only a lane with a valid head (`BPrimeWin`, Wilson 11-14). So at a timeout the
head is valid, with no window and no timing condition. Measured on RTL-6 `quick_b7` (12-06):
221 FT timeouts, PC+1 nowhere at 221 of the 222 writebacks, the head valid at all 221
timeouts, and 112 of them fired on the very cycle PC+1 reached the head. -/

/-- **A timeout's head is valid** under the (b′) scheduler. -/
theorem head_of_tmo_bprime (win : Engine → Option Lane) (hb : BPrimeWin win) (A : EngBA)
    (y : Lane) (htmo : A.tmo win y = true) : A.X.x.e.headValid y = true := by
  have hw : win A.X.x.e = some y := by
    unfold EngBA.tmo at htmo
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htmo
    exact htmo.1.2
  exact hb _ _ hw

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **`hedge_of_keep6`'s timeout premise from (b′)** and the timeout's keep (`k6_timeout_keep`). -/
theorem hT_of_bprime6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (t : Nat) (hb : BPrimeWin win)
    (hkeep : ∀ f, f < t → (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).tmo win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.headValid y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y) :
    ∀ f, f < t → (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).tmo win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.headValid y = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.sel y)
        = kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y := by
  intro f hf htmo
  have hv := head_of_tmo_bprime win hb _ y htmo
  exact ⟨hv, hkeep f hf htmo hv⟩

/-- **`head_valid_runBT6`'s `hedge` from `KeepTag`, (b′) and the timeout's keep.** -/
theorem hedge_of_bprime6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (t : Nat)
    (hK : KeepTag P win usb sreq isArm edge ftwt pett kt A0) (hb : BPrimeWin win)
    (hkeep : ∀ f, f < t → (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).tmo win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.headValid y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y) :
    ∀ f, f < t → (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).ends win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.base.hasEdge y
        (kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y) = true :=
  hedge_of_keep6 P win usb sreq isArm edge ftwt pett kt A0 y t hK
    (hT_of_bprime6 P win usb sreq isArm edge ftwt pett kt A0 y t hb hkeep)

end

end JLane

#print axioms JLane.pc1_head_atT6
#print axioms JLane.pc1_head_heldAtT6
#print axioms JLane.tmo_keep_noswapT6
#print axioms JLane.tmo_keep_swapT6
#print axioms JLane.hT_of_windows6
#print axioms JLane.hedge_of_windows6
#print axioms JLane.head_of_tmo_bprime
#print axioms JLane.hT_of_bprime6
#print axioms JLane.hedge_of_bprime6
