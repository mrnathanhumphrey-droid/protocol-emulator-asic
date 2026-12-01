import JLane.K6Resp
import JLane.WfY
/-!
# Option 2, S4b -- K6's armed run as lane `y`'s trajectory (Nate 11-29, S4 option 1)

S4a restated the trajectory layer (TrajB, SlotReadyB, SpareB, GapRunT -- every readiness rule's
run theorem, through `ReadyBK.stretch_lift`) on lane-local well-formedness `WfY y` and on the port
as `y` reads it (`PortY`). Here K6's armed run (`K6Arm.runBT6`) is shown to be such a trajectory
for a lane `y` on every stretch where `y`'s own step is BufEng's:

* `agree_stepBT6` -- one cycle of K6's armed step, read through `base`, agrees with BufEng's
  `stepB` (the cycle's masked dispatcher) on everything `y` reads, when on that cycle `y` is not
  flushed (its arming does not end), no killed capture lands on `y`, no tagged capture lands on
  `y` and no tagged word sits in `y`'s buffer (rule 1 quiet for `y`), no tagged issue latches
  `y`'s slot, `y` makes no no-swap writeback (`ftw y = false`), and a buffered word of `y` sits
  behind its valid head (the head-first load is BufEng's load there);
* `wfY_of_wf6` -- `Wf6` gives `WfY y` when `y`'s spare is not tagged behind an empty head and its
  buffered word sits behind a valid head: `y` is not in an FT ARM's no-swap window;
* `trajY_runBT6` -- on a run of K6's armed step, a stretch with those conditions at every cycle is
  a `TrajY` trajectory with `WfY y` throughout, for the run's dispatcher as one function of the
  engine (`winS6`, as `ComposeB.winS` for `runBA`). Every theorem of the trajectory layer applies
  to it (`k6_stretch_lift`).
-/
namespace JLane

theorem agree_base (y : Lane) (Z : EngBK) (b : EngB) (h : AgreeY y Z.x b) : AgreeY y Z.base b := by
  unfold AgreeY at h ⊢
  rw [base_e, base_buf]
  exact h

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat)

theorem z_npf (X : EngBK) (l : Lane) (s : Slot) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.npf l s =
      (if (X.capS l s || (capTo X.base l s && !X.capR l s)) = true then P.fnpf X.base.e
       else if (X.ldS l s || (loadToR X.base l s && !X.ldR l s)) = true then X.base.bnpf l
       else X.base.e.npf l s) := rfl

/-- Rule 1 is quiet for `y` this cycle: no tagged capture lands on `y`, no tagged word of `y` is
buffered. -/
theorem rule1_quiet_y (X : EngBK) (y : Lane)
    (hcap : X.x.e.pst = .cap → X.x.e.pl = y → X.pedge = false)
    (hld : X.x.buf y = true → X.bedge y = false) :
    (∀ s, X.capR y s = false) ∧ (∀ s, X.capS y s = false) ∧ (∀ s, X.ldR y s = false) ∧
      (∀ s, X.ldS y s = false) ∧ X.tlH y = false := by
  have htc : (decide (y = X.x.e.pl) && (X.tcS || X.tcB)) = false := by
    cases h : (decide (y = X.x.e.pl) && (X.tcS || X.tcB))
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      obtain ⟨hl, ht⟩ := h
      have hpc : X.x.e.pst = .cap ∧ X.pedge = true := by
        rcases ht with ht | ht <;>
        · simp only [EngBK.tcS, EngBK.tcB, Bool.and_eq_true, decide_eq_true_eq] at ht
          exact ⟨ht.1.1.1.1, ht.1.1.1.2⟩
      rw [hcap hpc.1 hl.symm] at hpc
      exact Bool.noConfusion hpc.2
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
    · simp [EngBK.tlS, EngBK.tlH, hld hb]
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, htl.2⟩
  · unfold EngBK.capR; rw [htc]; rfl
  · unfold EngBK.capS; rw [htS]; rfl
  · unfold EngBK.ldR; rw [htl.1, htl.2]; rfl
  · unfold EngBK.ldS; rw [htl.1]; rfl

/-- With a buffered word only behind a valid head, the head-first load is BufEng's load. -/
theorem loadToR_eq (x : EngB) (y : Lane) (hbh : x.buf y = true → x.e.headValid y = true)
    (s : Slot) : loadToR x y s = loadTo x y s := by
  unfold loadToR loadTo
  cases hb : x.buf y
  · simp
  · rw [hbh hb]
    cases x.e.actv y s <;> simp [Bool.and_comm]

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **One cycle of K6's armed step, as lane `y` sees it, is BufEng's** (S4b). -/
theorem agree_stepBT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hfl : A.ends win y = false)
    (hkc : ¬(A.X.kc = true ∧ A.X.x.e.pl = y))
    (hcap : A.X.x.e.pst = .cap → A.X.x.e.pl = y → A.X.pedge = false)
    (hld : A.X.x.buf y = true → A.X.bedge y = false)
    (hiss : pet = true → A.X.x.e.pst = .scan →
      (portNextB P usb sreq A.X.base).pst ≠ .scan → (portNextB P usb sreq A.X.base).pl ≠ y)
    (hnw : ftw y = false)
    (hbh : A.X.x.buf y = true → A.X.x.e.headValid y = true) :
    AgreeY y (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x
      (stepB P (winA win A.armed) usb sreq A.X.base) := by
  obtain ⟨hcR, hcS, hlR, hlS, htH⟩ := rule1_quiet_y A.X y hcap hld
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
  · -- the latched slot, when the port serves `y`
    intro hpl
    have hpl' : (portNextB P usb sreq A.X.base).pl = y := hpl
    show (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.pslot
      = (portNextB P usb sreq A.X.base).pslot
    rw [z_pslot]
    have hc : ¬(decide (A.X.x.e.pst = .scan) && !decide ((portNextB P usb sreq A.X.base).pst = .scan)
        && pet) = true := by
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        at h
      exact hiss h.2 h.1.1 h.1.2 hpl'
    rw [if_neg hc]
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
      cases h : (decide (y = A.X.x.e.pl) && A.X.tcB)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [EngBK.tcB, Bool.and_eq_true, decide_eq_true_eq] at h
        have := hcap h.2.1.1.1.1 h.1.symm
        rw [this] at h
        exact Bool.noConfusion h.2.1.1.1.2
    rw [htB, htH, hLd, hLd]
    have hl : (loadTo A.X.base y true || loadTo A.X.base y false)
        = (A.X.base.buf y && !A.X.base.e.spareValid y) := by
      unfold loadTo Engine.spareValid
      cases hb : A.X.base.buf y <;> cases hs : A.X.base.e.sel y <;>
        cases h1 : A.X.base.e.actv y true <;> cases h0 : A.X.base.e.actv y false <;> simp [h0, h1]
    rw [hl]
    unfold bufB
    simp

/-! ### Lane-local well-formedness from `Wf6` -/

/-- **`WfY y` from `Wf6`**, outside `y`'s no-swap window: its spare is not tagged behind an empty
head, its buffered word sits behind a valid head. -/
theorem wfY_of_wf6 (X : EngBK) (hW : Wf6 X) (y : Lane)
    (hns : X.x.e.headValid y = false → X.sedge y (!X.x.e.sel y) = false)
    (hbh : X.x.buf y = true → X.x.e.headValid y = true) : WfY y X.base := by
  refine ⟨?_, hW.fe, ?_, ?_, ?_⟩
  · rw [base_e]; exact hW.disp
  · rw [base_e, base_buf]; exact hW.fnb
  · rw [base_e]
    intro hh
    cases hs : X.x.e.spareValid y
    · rfl
    · have := hW.hf y hh hs
      rw [hns hh] at this
      exact Bool.noConfusion this
  · rw [base_e, base_buf]; exact hbh

/-! ### The armed run as a trajectory -/

/-- The run's dispatcher as one function of the engine: `winA win` with the arm registers of the
cycle the engine's clock names (`ComposeB.winS`'s form, for a run of K6's armed step). -/
def winS6 (R : Nat → EngBA) : Engine → Option Lane := fun e =>
  winA win (R (e.now - (R 0).X.x.e.now)).armed e

/-- The cycle's conditions for `y` (`agree_stepBT6`'s, `wfY_of_wf6`'s). -/
structure QuietY (y : Lane) (ftw : Lane → Bool) (pet : Bool) (A : EngBA) : Prop where
  fl  : A.ends win y = false
  kc  : ¬(A.X.kc = true ∧ A.X.x.e.pl = y)
  cap : A.X.x.e.pst = .cap → A.X.x.e.pl = y → A.X.pedge = false
  ld  : A.X.x.buf y = true → A.X.bedge y = false
  iss : pet = true → A.X.x.e.pst = .scan →
    (portNextB P usb sreq A.X.base).pst ≠ .scan → (portNextB P usb sreq A.X.base).pl ≠ y
  nw  : ftw y = false
  bh  : A.X.x.buf y = true → A.X.x.e.headValid y = true
  ns  : A.X.x.e.headValid y = false → A.X.sedge y (!A.X.x.e.sel y) = false

/-- **A stretch of K6's armed run is a trajectory for `y`** (S4b): from cycle `s`, over `T`
cycles each `QuietY` for `y` (with that cycle's inputs), the run read through `base` steps as
`stepB` does for `y` under the run's dispatcher `winS6`, and is `WfY y` throughout given `Wf6`
and `y`'s conditions at its last cycle. -/
theorem trajY_runBT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (s T : Nat)
    (hq : ∀ n, n < T →
      QuietY P win usb sreq y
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
  exact agree_base y _ _ (agree_stepBT6 P win usb sreq isArm edge _ _ _ _ y hQ.fl hQ.kc hQ.cap
    hQ.ld hQ.iss hQ.nw hQ.bh)

/-- **The lift on K6's armed run** (S4b): a property of every `WfY`-well-formed trajectory holds
on a stretch of K6's armed run where `y` is quiet every cycle and `Wf6` holds. -/
theorem k6_stretch_lift (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (s T : Nat)
    (hq : ∀ n, n < T →
      QuietY P win usb sreq y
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
  hRp _ _ (trajY_runBT6 P win usb sreq isArm edge ftwt pett kt A0 y s T hq)
    (fun n hn => wfY_of_wf6 _ (hW n hn) y (hns n hn).1 (hns n hn).2)

end

#print axioms agree_stepBT6
#print axioms wfY_of_wf6
#print axioms trajY_runBT6
#print axioms k6_stretch_lift

end JLane
