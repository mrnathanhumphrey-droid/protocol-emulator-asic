import JLane.K6RunIP
import JLane.K6TrajW
/-!
# a2/dstar re-host, stage R3 step (a) -- the RTL-side step is a trajectory step for a quiet lane

The head layer (GapRunT) reads a lane `y` through a trajectory (`TrajB.TrajY`: each cycle agrees
with BufEng's `stepB` for `y`); K6 lifts its run into one by `K6TrajW.agree_stepBT6W`, given that
`y`'s arming does not end this cycle. **`agree_stepBPR6W`** is the same on the RTL-side step, with
no lane halted (`hnh`, as `runI_of_P`): the step is `stepBK6` under the FALLTHROUGH-only flush
set, then `keepTs` / `rebase`, which touch `y` only at a timeout / edge of `y`. Every other
premise is `agree_stepBT6W`'s.

What is still owed for R3 (SCOPE.md): a plain edge of `y` rebases `ts y`, which `AgreeY` reads,
so the trajectory ends there; the stretch restarts at the edge + 1 with the slots as held
(no flush) -- GapRunT's start forms at that state, and the certificate's start premise there.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- **`agree_stepBT6W` on the RTL-side step** (no lane halted). -/
theorem agree_stepBPR6W (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)
    (y : Lane) (hnh : ∀ l, B.halt l = false)
    (hfl : B.ends win y = false)
    (hkc : ¬(B.A.X.kc = true ∧ B.A.X.x.e.pl = y))
    (hcap : B.A.X.x.e.pst = .cap → B.A.X.x.e.pl = y → B.A.X.pedge = true → B.A.X.pkill = false →
      B.A.X.tgtHead = false)
    (hiss : pet = true → B.A.X.x.e.pst = .scan →
      (portNextB P usb sreq B.A.X.base).pst ≠ .scan → (portNextB P usb sreq B.A.X.base).pl = y →
      (portNextB P usb sreq B.A.X.base).pslot = !B.A.X.x.e.sel y)
    (hnw : ftw y = false)
    (hbh : B.A.X.x.buf y = true → B.A.X.x.e.headValid y = true) :
    AgreeY y (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x
      (stepB P (winA win B.A.armed) usb sreq B.A.X.base) := by
  obtain ⟨hp, ht, hf, _⟩ := noendP B win y hfl
  have hX : (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X
      = EngBK.rebase B.pe6 B.A.X.x.e.now B.off (EngBK.keepTs (B.tmo win) B.A.X
          (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k
            B.A.X)) := rfl
  rw [hX, haltP_none P B.halt hnh, maskP_eq B hnh]
  obtain ⟨hcR, hcS, hlR, hlS, htH⟩ := rule1_quiet_yW B.A.X y hcap hbh
  have hbh' : B.A.X.base.buf y = true → B.A.X.base.e.headValid y = true := by
    rw [base_buf, base_e]; exact hbh
  have hLd : ∀ s, loadToR B.A.X.base y s = loadTo B.A.X.base y s :=
    loadToR_eq B.A.X.base y hbh'
  have hnr : ¬(B.A.X.kc && decide (y = B.A.X.base.e.pl)) = true := by
    rw [base_e]
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact hkc ⟨h.1, h.2.symm⟩
  have hnwK : nwK ftw B.A.X y = false := by simp [nwK, hnw]
  unfold AgreeY
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpl
    have hpl' : (portNextB P usb sreq B.A.X.base).pl = y := hpl
    show (stepBK6 P (winA win B.A.armed) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.e.pslot
      = (portNextB P usb sreq B.A.X.base).pslot
    rw [z_pslot]
    by_cases hc : (decide (B.A.X.x.e.pst = .scan) &&
        !decide ((portNextB P usb sreq B.A.X.base).pst = .scan) && pet) = true
    · rw [if_pos hc, hpl']
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        at hc
      exact (hiss hc.2 hc.1.1 hc.1.2 hpl').symm
    · rw [if_neg hc]
  · show (if B.pe6 y = true then B.A.X.x.e.now + B.off y
        else if B.tmo win y = true then B.A.X.x.e.ts y
        else if B.fl win y = true then B.A.X.base.e.now
        else (step P (winA win B.A.armed) B.A.X.base.e).ts y)
      = (step P (winA win B.A.armed) B.A.X.base.e).ts y
    rw [hp, ht, hf]
    rfl
  · show (stepBK6 P (winA win B.A.armed) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.e.sel y
      = selNext P B.A.X.base.e y
    rw [z_sel, hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold selR
    rw [hnwK]
    rfl
  · intro s
    show (stepBK6 P (winA win B.A.armed) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.e.actv y s
      = actvB P B.A.X.base y s
    rw [z_actv, hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hkc' : ¬(B.A.X.kc && decide (y = B.A.X.base.e.pl) && capTo B.A.X.base y s) = true := by
      intro h
      simp only [Bool.and_eq_true] at h
      exact hnr (by simp [h.1.1, h.1.2])
    rw [if_neg hkc']
    have hf6 : B.A.X.fill6 y s = (capTo B.A.X.base y s || loadTo B.A.X.base y s) := by
      unfold EngBK.fill6
      rw [hcR, hcS, hlR, hlS, hLd]
      simp
    rw [hf6]
    unfold actvB
    rfl
  · intro s
    show (stepBK6 P (winA win B.A.armed) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.e.npf y s
      = npfB P B.A.X.base y s
    rw [z_npf, hcR, hcS, hlR, hlS, hLd]
    unfold npfB
    simp
  · show (stepBK6 P (winA win B.A.armed) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.buf y
      = bufB B.A.X.base y
    rw [z_buf, hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_neg hnr]
    have htB : (decide (y = B.A.X.x.e.pl) && B.A.X.tcB) = false := by
      have h := tc_y_false B.A.X y hcap
      cases h1 : decide (y = B.A.X.x.e.pl)
      · rfl
      · rw [h1] at h
        cases h2 : B.A.X.tcB
        · rfl
        · rw [h2] at h; simp at h
    rw [htB, htH, hLd, hLd]
    have hl : (loadTo B.A.X.base y true || loadTo B.A.X.base y false)
        = (B.A.X.base.buf y && !B.A.X.base.e.spareValid y) := by
      unfold loadTo Engine.spareValid
      cases hb : B.A.X.base.buf y <;> cases hs : B.A.X.base.e.sel y <;>
        cases h1 : B.A.X.base.e.actv y true <;> cases h0 : B.A.X.base.e.actv y false <;>
          simp [h0, h1]
    rw [hl]
    unfold bufB
    simp

/-- **A stretch of the RTL-side run is a trajectory for `y`** (no lane halted, `y`'s arming not
ending on the stretch, `QuietW`'s other conditions on the RTL states): `K6TrajW.trajY_runBT6W`
on `K6P.runBPR6`, with `winS6` read on the run's `A`. -/
theorem trajY_runBPR6W (R : Nat → EngBP) (hR : IsRunBP6 P win usb sreq isArm edge isFT offW ntW isPark hdW R)
    (hnh : ∀ n l, (R n).halt l = false) (y : Lane) (s T : Nat)
    (hq : ∀ n, n < T → ∃ ftw pet, (∃ wd k, R (s + n + 1) =
        stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R (s + n))) ∧
      (R (s + n)).ends win y = false ∧
      ¬((R (s + n)).A.X.kc = true ∧ (R (s + n)).A.X.x.e.pl = y) ∧
      ((R (s + n)).A.X.x.e.pst = .cap → (R (s + n)).A.X.x.e.pl = y → (R (s + n)).A.X.pedge = true →
        (R (s + n)).A.X.pkill = false → (R (s + n)).A.X.tgtHead = false) ∧
      (pet = true → (R (s + n)).A.X.x.e.pst = .scan →
        (portNextB P usb sreq (R (s + n)).A.X.base).pst ≠ .scan →
        (portNextB P usb sreq (R (s + n)).A.X.base).pl = y →
        (portNextB P usb sreq (R (s + n)).A.X.base).pslot = !(R (s + n)).A.X.x.e.sel y) ∧
      ftw y = false ∧
      ((R (s + n)).A.X.x.buf y = true → (R (s + n)).A.X.x.e.headValid y = true)) :
    TrajY P (winS6 win (fun n => (R n).A)) usb sreq y (fun n => (R (s + n)).A.X.base) T := by
  intro n hn
  obtain ⟨ftw, pet, ⟨wd, k, hst⟩, hfl, hkc, hcap, hiss, hnw, hbh⟩ := hq n hn
  have hnow := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW R hR (s + n)
  have hw : winS6 win (fun n => (R n).A) (R (s + n)).A.X.base.e
      = winA win (R (s + n)).A.armed (R (s + n)).A.X.base.e := by
    unfold winS6
    rw [base_e, hnow]
    simp only [Nat.add_sub_cancel_left]
  show AgreeY y (R (s + (n + 1))).A.X.base
    (stepB P (winS6 win (fun n => (R n).A)) usb sreq (R (s + n)).A.X.base)
  rw [stepB_win_congr P usb sreq _ _ _ hw, show s + (n + 1) = (s + n) + 1 by omega, hst]
  exact agree_base y _ _ (agree_stepBPR6W P win usb sreq isArm edge isFT offW ntW isPark hdW
    wd ftw pet k (R (s + n)) y (hnh (s + n)) hfl hkc hcap hiss hnw hbh)

end

#print axioms agree_stepBPR6W
#print axioms trajY_runBPR6W

end JLane
