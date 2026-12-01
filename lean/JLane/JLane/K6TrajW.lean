import JLane.K6Rdy
/-!
# S6 L1 / L2, step 1 -- the stretch's per-cycle conditions, weakened (11-29)

`K6Traj.QuietY` asks, every cycle of a stretch, that no TAGGED capture or issue touches `y` and no
tagged word of `y` is buffered. That excludes the cycles between an FT ARM's capture and its
arming writeback, where the ARM's edge word is already being fetched (tagged, at the ARM's
capture) while the word ahead of the ARM still retires from `y`'s head. `QuietW` asks only what
`agree_stepBT6`'s proof uses, so those cycles stay inside the trajectory:

* **no `ld`.** Rule 1 moves a tagged buffered word off the head only when `y`'s head is empty
  (`EngBK.tlS` / `tlH`); `bh` (a buffered word only behind a valid head) already excludes that.
* **`cap` weakened**: a tagged, unkilled capture of `y` does not target `y`'s head (`tgtHead`:
  a second fetch into an empty head, or a latched slot that is the head). Only such a capture is
  redirected by rule 1 (`EngBK.tcS` / `tcB`).
* **`iss` weakened**: a tagged issue for `y` latches `!sel y` -- the spare, which is BufEng's own
  latch (`fetchSlot`) behind a valid head, for the round robin and the slot request alike (branch 1
  latches the head, but it never carries an edge word).

`fl`, `kc`, `nw`, `bh`, `ns` are `QuietY`'s. `quietW_of_quietY`: the old conditions give the new.
Every result of the trajectory layer lifts through `k6_stretch_liftW` / `K6StretchW`, as through
`k6_stretch_lift` / `K6Stretch` (kept, unchanged).

What discharges `QuietW` on K6's run (steps 2-3): `fl` / `nw` by the stretch's choice, `bh` / `ns`
from `Wf6` + `ArmB` and `sedge` only on a valid slot, `kc` from the kill's landing, `cap` / `iss`
from the tag's provenance (a tagged fetch of `y` is the edge word of the FT ARM `y` holds, so `y`'s
head is valid and the latch is the spare).
-/
namespace JLane

/-- Rule 1 redirects no capture of `y` unless a tagged, unkilled capture targets `y`'s head. -/
theorem tc_y_false (X : EngBK) (y : Lane)
    (hcap : X.x.e.pst = .cap → X.x.e.pl = y → X.pedge = true → X.pkill = false →
      X.tgtHead = false) :
    (decide (y = X.x.e.pl) && (X.tcS || X.tcB)) = false := by
  cases h : (decide (y = X.x.e.pl) && (X.tcS || X.tcB))
  · rfl
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨hl, ht⟩ := h
    have hpc : X.x.e.pst = .cap ∧ X.pedge = true ∧ X.pkill = false ∧ X.tgtHead = true := by
      rcases ht with ht | ht <;>
      · simp only [EngBK.tcS, EngBK.tcB, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true'] at ht
        exact ⟨ht.1.1.1.1, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩
    have h1 := hcap hpc.1 hl.symm hpc.2.1 hpc.2.2.1
    rw [h1] at hpc
    exact Bool.noConfusion hpc.2.2.2

/-- Rule 1 is quiet for `y` under the weak conditions: a tagged capture of `y` not into its head,
a buffered word of `y` only behind a valid head. -/
theorem rule1_quiet_yW (X : EngBK) (y : Lane)
    (hcap : X.x.e.pst = .cap → X.x.e.pl = y → X.pedge = true → X.pkill = false →
      X.tgtHead = false)
    (hbh : X.x.buf y = true → X.x.e.headValid y = true) :
    (∀ s, X.capR y s = false) ∧ (∀ s, X.capS y s = false) ∧ (∀ s, X.ldR y s = false) ∧
      (∀ s, X.ldS y s = false) ∧ X.tlH y = false := by
  have htc := tc_y_false X y hcap
  have htS : (decide (y = X.x.e.pl) && X.tcS) = false := by
    cases h : (decide (y = X.x.e.pl) && X.tcS)
    · rfl
    · exfalso
      simp only [Bool.and_eq_true] at h
      have : (decide (y = X.x.e.pl) && (X.tcS || X.tcB)) = true := by simp [h.1, h.2]
      rw [htc] at this; exact Bool.noConfusion this
  have htl : X.tlS y = false ∧ X.tlH y = false := by
    cases hb : X.x.buf y
    · simp [EngBK.tlS, EngBK.tlH, hb]
    · simp [EngBK.tlS, EngBK.tlH, hb, hbh hb]
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, htl.2⟩
  · unfold EngBK.capR; rw [htc]; rfl
  · unfold EngBK.capS; rw [htS]; rfl
  · unfold EngBK.ldR; rw [htl.1, htl.2]; rfl
  · unfold EngBK.ldS; rw [htl.1]; rfl

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **One cycle of K6's armed step, as lane `y` sees it, is BufEng's** -- under the weak
conditions (`agree_stepBT6` with `hld` dropped and `hcap` / `hiss` weakened). -/
theorem agree_stepBT6W (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hfl : A.ends win y = false)
    (hkc : ¬(A.X.kc = true ∧ A.X.x.e.pl = y))
    (hcap : A.X.x.e.pst = .cap → A.X.x.e.pl = y → A.X.pedge = true → A.X.pkill = false →
      A.X.tgtHead = false)
    (hiss : pet = true → A.X.x.e.pst = .scan →
      (portNextB P usb sreq A.X.base).pst ≠ .scan → (portNextB P usb sreq A.X.base).pl = y →
      (portNextB P usb sreq A.X.base).pslot = !A.X.x.e.sel y)
    (hnw : ftw y = false)
    (hbh : A.X.x.buf y = true → A.X.x.e.headValid y = true) :
    AgreeY y (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x
      (stepB P (winA win A.armed) usb sreq A.X.base) := by
  obtain ⟨hcR, hcS, hlR, hlS, htH⟩ := rule1_quiet_yW A.X y hcap hbh
  have hbh' : A.X.base.buf y = true → A.X.base.e.headValid y = true := by
    rw [base_buf, base_e]; exact hbh
  have hLd : ∀ s, loadToR A.X.base y s = loadTo A.X.base y s := loadToR_eq A.X.base y hbh'
  have htmo : A.tmo win y = false := by
    cases h : A.tmo win y
    · rfl
    · simp [EngBA.ends, h] at hfl
  have hnr : ¬(A.X.kc && decide (y = A.X.base.e.pl)) = true := by
    rw [base_e]
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact hkc ⟨h.1, h.2.symm⟩
  have hnwK : nwK ftw A.X y = false := by simp [nwK, hnw]
  unfold AgreeY
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- the latched slot, when the port serves `y`: a tagged issue latches the spare, BufEng's
    intro hpl
    have hpl' : (portNextB P usb sreq A.X.base).pl = y := hpl
    show (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.pslot
      = (portNextB P usb sreq A.X.base).pslot
    rw [z_pslot]
    by_cases hc : (decide (A.X.x.e.pst = .scan) &&
        !decide ((portNextB P usb sreq A.X.base).pst = .scan) && pet) = true
    · rw [if_pos hc, hpl']
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        at hc
      exact (hiss hc.2 hc.1.1 hc.1.2 hpl').symm
    · rw [if_neg hc]
  · -- ts: not flushed, not kept
    show (if A.tmo win y = true then A.X.x.e.ts y
        else if A.ends win y = true then A.X.base.e.now
        else (step P (winA win A.armed) A.X.base.e).ts y)
      = (step P (winA win A.armed) A.X.base.e).ts y
    rw [htmo, hfl]
    rfl
  · -- the select: no flush, no no-swap
    show (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.sel y
      = selNext P A.X.base.e y
    rw [z_sel, hfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold selR
    rw [hnwK]
    rfl
  · -- the slots
    intro s
    show (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.actv y s
      = actvB P A.X.base y s
    rw [z_actv, hfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hkc' : ¬(A.X.kc && decide (y = A.X.base.e.pl) && capTo A.X.base y s) = true := by
      intro h
      simp only [Bool.and_eq_true] at h
      exact hnr (by simp [h.1.1, h.1.2])
    rw [if_neg hkc']
    have hf : A.X.fill6 y s = (capTo A.X.base y s || loadTo A.X.base y s) := by
      unfold EngBK.fill6
      rw [hcR, hcS, hlR, hlS, hLd]
      simp
    rw [hf]
    unfold actvB
    rfl
  · -- the no-prefetch flags
    intro s
    show (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.npf y s
      = npfB P A.X.base y s
    rw [z_npf, hcR, hcS, hlR, hlS, hLd]
    unfold npfB
    simp
  · -- the buffer
    show (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.buf y
      = bufB A.X.base y
    rw [z_buf, hfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_neg hnr]
    have htB : (decide (y = A.X.x.e.pl) && A.X.tcB) = false := by
      have h := tc_y_false A.X y hcap
      cases h1 : decide (y = A.X.x.e.pl)
      · rfl
      · rw [h1] at h
        cases h2 : A.X.tcB
        · rfl
        · rw [h2] at h; simp at h
    rw [htB, htH, hLd, hLd]
    have hl : (loadTo A.X.base y true || loadTo A.X.base y false)
        = (A.X.base.buf y && !A.X.base.e.spareValid y) := by
      unfold loadTo Engine.spareValid
      cases hb : A.X.base.buf y <;> cases hs : A.X.base.e.sel y <;>
        cases h1 : A.X.base.e.actv y true <;> cases h0 : A.X.base.e.actv y false <;> simp [h0, h1]
    rw [hl]
    unfold bufB
    simp

/-- The cycle's conditions for `y`, weakened (see the header). -/
structure QuietW (y : Lane) (ftw : Lane → Bool) (pet : Bool) (A : EngBA) : Prop where
  fl  : A.ends win y = false
  kc  : ¬(A.X.kc = true ∧ A.X.x.e.pl = y)
  cap : A.X.x.e.pst = .cap → A.X.x.e.pl = y → A.X.pedge = true → A.X.pkill = false →
    A.X.tgtHead = false
  iss : pet = true → A.X.x.e.pst = .scan →
    (portNextB P usb sreq A.X.base).pst ≠ .scan → (portNextB P usb sreq A.X.base).pl = y →
    (portNextB P usb sreq A.X.base).pslot = !A.X.x.e.sel y
  nw  : ftw y = false
  bh  : A.X.x.buf y = true → A.X.x.e.headValid y = true
  ns  : A.X.x.e.headValid y = false → A.X.sedge y (!A.X.x.e.sel y) = false

/-- The old conditions give the new. -/
theorem quietW_of_quietY (y : Lane) (ftw : Lane → Bool) (pet : Bool) (A : EngBA)
    (h : QuietY P win usb sreq y ftw pet A) : QuietW P win usb sreq y ftw pet A :=
  ⟨h.fl, h.kc, fun hc hl hp _ => by rw [h.cap hc hl] at hp; exact Bool.noConfusion hp,
   fun hp hs hn hl => absurd hl (h.iss hp hs hn), h.nw, h.bh, h.ns⟩

/-- **A stretch of K6's armed run is a trajectory for `y`**, under the weak conditions. -/
theorem trajY_runBT6W (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (s T : Nat)
    (hq : ∀ n, n < T →
      QuietW P win usb sreq y
        (ftwt (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.now)
        (pett (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.now)
        (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0)) :
    TrajY P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)) usb sreq y
      (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T := by
  intro n hn
  have hQ := hq n hn
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt (s + n) A0
  have hnow := runA_now P win usb sreq isArm edge _
    (isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0) (s + n)
  have hw : winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)
      (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base.e
      = winA win (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).armed
          (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base.e := by
    unfold winS6
    rw [base_e, hnow]
    have h0 : (runBT6 P win usb sreq isArm edge ftwt pett kt 0 A0).X.x.e.now = A0.X.x.e.now := rfl
    simp only [h0, Nat.add_sub_cancel_left]
  show AgreeY y (runBT6 P win usb sreq isArm edge ftwt pett kt (s + (n + 1)) A0).X.base
    (stepB P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)) usb sreq
      (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base)
  rw [stepB_win_congr P usb sreq _ _ _ hw, show s + (n + 1) = (s + n) + 1 by omega, hR]
  exact agree_base y _ _ (agree_stepBT6W P win usb sreq isArm edge _ _ _ _ y hQ.fl hQ.kc hQ.cap
    hQ.iss hQ.nw hQ.bh)

/-- **The lift on K6's armed run**, under the weak conditions. -/
theorem k6_stretch_liftW (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (s T : Nat)
    (hq : ∀ n, n < T →
      QuietW P win usb sreq y
        (ftwt (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.now)
        (pett (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.now)
        (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0))
    (hW : ∀ n, n ≤ T → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X)
    (hns : ∀ n, n ≤ T →
      ((runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.headValid y = false →
        (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.sedge y
          (!(runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.sel y) = false) ∧
      ((runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.buf y = true →
        (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.headValid y = true))
    (Rp : (Nat → EngB) → Nat → Prop)
    (hRp : ∀ τ T', TrajY P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0))
      usb sreq y τ T' → (∀ n, n ≤ T' → WfY y (τ n)) → Rp τ T') :
    Rp (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  hRp _ _ (trajY_runBT6W P win usb sreq isArm edge ftwt pett kt A0 y s T hq)
    (fun n hn => wfY_of_wf6 _ (hW n hn) y (hns n hn).1 (hns n hn).2)

/-- The stretch's premises on K6's armed run, under the weak conditions. -/
def K6StretchW (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (s T : Nat) : Prop :=
  (∀ n, n < T →
    QuietW P win usb sreq y
      (ftwt (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.now)
      (pett (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.now)
      (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0)) ∧
  (∀ n, n ≤ T → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X) ∧
  (∀ n, n ≤ T →
    ((runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.headValid y = false →
      (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.sedge y
        (!(runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.sel y) = false) ∧
    ((runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.buf y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.headValid y = true))

variable (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)
  (y : Lane) (s T : Nat)

/-- The old stretch premises give the new. -/
theorem k6StretchW_of (hS : K6Stretch P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    K6StretchW P win usb sreq isArm edge ftwt pett kt A0 y s T :=
  ⟨fun n hn => quietW_of_quietY P win usb sreq y _ _ _ (hS.1 n hn), hS.2.1, hS.2.2⟩

/-- **The lift, bundled**, under the weak conditions. -/
theorem k6_liftW (hS : K6StretchW P win usb sreq isArm edge ftwt pett kt A0 y s T)
    (Rp : (Nat → EngB) → Nat → Prop)
    (hRp : ∀ τ T', TrajY P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0))
      usb sreq y τ T' → (∀ n, n ≤ T' → WfY y (τ n)) → Rp τ T') :
    Rp (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_stretch_liftW P win usb sreq isArm edge ftwt pett kt A0 y s T hS.1 hS.2.1 hS.2.2 Rp hRp

/-- `pc1_plain` on K6's armed run, under the weak conditions. -/
theorem ready_pc1_plain_K6W (hS : K6StretchW P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc1Plain P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)) usb
      sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_liftW P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc1_plain_T P _ usb sreq y τ T' hT hWf)

/-- `pc2_plain` on K6's armed run, under the weak conditions. -/
theorem ready_pc2_plain_K6W (hS : K6StretchW P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc2Plain P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)) usb
      sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_liftW P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc2_plain_T P _ usb sreq y τ T' hT hWf)

/-- `pc2_arm` on K6's armed run, under the weak conditions. -/
theorem ready_pc2_arm_K6W (hS : K6StretchW P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc2Arm P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)) usb
      sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_liftW P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc2_arm_T P _ usb sreq y τ T' hT hWf)

/-- `pc1_spare` on K6's armed run, under the weak conditions. -/
theorem ready_pc1_spare_K6W (hS : K6StretchW P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc1Spare P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)) usb
      sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_liftW P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc1_spare_T P _ usb sreq y τ T' hT hWf)

/-- `pc2_plain_spare` on K6's armed run, under the weak conditions. -/
theorem ready_pc2_plain_spare_K6W (hS : K6StretchW P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc2PlainSpare P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0))
      usb sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_liftW P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc2_plain_spare_T P _ usb sreq y τ T' hT hWf)

/-- `pc2_arm_spare` on K6's armed run, under the weak conditions. -/
theorem ready_pc2_arm_spare_K6W (hS : K6StretchW P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc2ArmSpare P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0))
      usb sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_liftW P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc2_arm_spare_T P _ usb sreq y τ T' hT hWf)

end

#print axioms tc_y_false
#print axioms rule1_quiet_yW
#print axioms agree_stepBT6W
#print axioms quietW_of_quietY
#print axioms trajY_runBT6W
#print axioms k6_stretch_liftW
#print axioms k6StretchW_of
#print axioms k6_liftW
#print axioms ready_pc1_plain_K6W
#print axioms ready_pc2_plain_K6W
#print axioms ready_pc2_arm_K6W
#print axioms ready_pc1_spare_K6W
#print axioms ready_pc2_plain_spare_K6W
#print axioms ready_pc2_arm_spare_K6W

end JLane
