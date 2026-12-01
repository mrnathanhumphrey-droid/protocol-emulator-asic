import JLane.ArmQ
/-!
# QUAL: a no-timeout QUAL arming off the USB lane stays armed for good (11-24)

`ArmQ.qual_nt_stays_armed` gives one cycle. For every later cycle the lane must also never be
re-armed or parked, and both need a writeback of the lane itself (`st = wb ∧ cur = l`). The
invariant `ArmNC` (an armed lane is not in its own dispatch: `ArmInvB`'s first half, lifted to
`stepBPR`) gives that:
* `armNC_step`, `armNC_runBPR` -- kept by every `stepBPR` cycle (the dispatcher's mask holds the
  armed lane out; an arming or park is at a writeback, after which the FSM is idle); needs only
  `ArmNC` at the start (`armNC_of_unarmed`: nothing armed at the start);
* `no_arm_park` -- under it an armed lane neither arms nor parks;
* `qual_nt_step`, `qual_nt_armed_forever` -- under `QualEdges`, a lane off the USB lane that is
  armed, QUAL and no-timeout at cycle `n` stays armed, QUAL and no-timeout at every cycle after,
  while the watchdog is quiet on it.
-/
namespace JLane

/-- An armed lane is not in its own dispatch (`ArmInvB`'s first half on `EngBP`). -/
def ArmNC (B : EngBP) : Prop :=
  ∀ l, B.A.armed l = true → ¬(B.A.X.x.e.st ≠ .idle ∧ B.A.X.x.e.cur = l)

theorem armNC_of_unarmed (B : EngBP) (h : ∀ l, B.A.armed l = false) : ArmNC B := by
  intro l ha
  rw [h l] at ha
  cases ha

/-- The dispatch after the cycle never names a masked lane not in its own dispatch now. -/
theorem disp_ne_masked (win : Engine → Option Lane) (B : EngBP) (l : Lane)
    (hm : B.mask l = true) (hnc : ¬(B.A.X.x.e.st ≠ .idle ∧ B.A.X.x.e.cur = l))
    (hne : (dispNext (winA win B.mask) B.A.X.x.e).st ≠ .idle) :
    (dispNext (winA win B.mask) B.A.X.x.e).cur ≠ l := by
  revert hne
  unfold dispNext
  cases hs : B.A.X.x.e.st with
  | wb => intro h; exact absurd rfl h
  | drive => intro _ hc; exact hnc ⟨by rw [hs]; decide, hc⟩
  | idle =>
    have hw := winA_mask win B l hm B.A.X.x.e
    cases hv : winA win B.mask B.A.X.x.e with
    | none => intro h; exact absurd rfl h
    | some w =>
      have hwl : w ≠ l := fun h => hw (by rw [hv, h])
      dsimp only
      split
      · intro _ hc; exact hwl hc
      · intro h; exact absurd rfl h

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat) (qualW : EngB → Bool)

/-- Under `ArmNC`, an armed lane neither arms nor parks this cycle. -/
theorem no_arm_park (B : EngBP) (l : Lane)
    (hnc : ¬(B.A.X.x.e.st ≠ .idle ∧ B.A.X.x.e.cur = l)) :
    B.A.arms P isArm l = false ∧ B.parks isPark l = false := by
  by_cases hw : B.A.X.x.e.st = .wb
  · have hc : l ≠ B.A.X.x.e.cur := fun hc => hnc ⟨by rw [hw]; decide, hc.symm⟩
    constructor
    · unfold EngBA.arms; simp [hc]
    · unfold EngBP.parks; simp [hc]
  · exact arms_parks_wb P isArm isPark B l hw

/-- **`ArmNC` is kept by the step.** -/
theorem armNC_step (wd nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP) (hB : ArmNC B) :
    ArmNC (stepBPR P win usb sreq isArm edge isFT offW ntW isPark hdW wd nw pet k B) := by
  intro l ha
  obtain ⟨hst, hcur⟩ := stepBPR_disp P win usb sreq isArm edge isFT offW ntW isPark hdW wd nw pet k B
  rw [hst, hcur]
  have ha' : (if (B.ends win l || wd l) = true then false
      else if (B.A.arms P isArm l || B.parks isPark l) = true then true
      else B.A.armed l) = true := ha
  by_cases hw : B.A.X.x.e.st = .wb
  · rintro ⟨hne, -⟩
    apply hne
    simp [dispNext, hw]
  · obtain ⟨har, hpk⟩ := arms_parks_wb P isArm isPark B l hw
    rw [har, hpk] at ha'
    have hal : B.A.armed l = true := by
      revert ha'
      split
      · intro h; cases h
      · simp
    have hm : B.mask l = true := by unfold EngBP.mask; rw [hal]; simp
    rintro ⟨hne, hc⟩
    exact disp_ne_masked win B l hm (hB l hal) hne hc

theorem armNC_runBPR (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)
    (h0 : ArmNC B0) :
    ∀ n, ArmNC (runBPR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt nwt pett kt n B0)
  | 0 => h0
  | n + 1 => armNC_step P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _
      (armNC_runBPR wdt nwt pett kt B0 h0 n)

/-- **One cycle**: armed, QUAL and no-timeout off the USB lane carry to the next cycle. -/
theorem qual_nt_step (uL : Lane) (se0t : Nat → Bool) (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool)
    (kt : Nat → Lane → Nat) (Q0 : EngBQ)
    (hQ : QualEdges P win usb sreq isArm edge isFT offW ntW isPark hdW qualW uL se0t wdt nwt pett kt Q0)
    (h0 : ArmNC Q0.B) (n : Nat) (l : Lane) (hl : l ≠ uL)
    (ha : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.A.armed
      l = true)
    (hq : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).qual l
      = true)
    (hnt : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.nt l
      = true)
    (hwd : wdt (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n
      Q0).B.A.X.x.e.now l = false) :
    (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt (n + 1)
        Q0).B.A.armed l = true ∧
      (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt (n + 1)
        Q0).qual l = true ∧
      (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt (n + 1)
        Q0).B.nt l = true := by
  have harm := qual_nt_stays_armed P win usb sreq isArm edge isFT offW ntW isPark hdW qualW uL se0t
    wdt nwt pett kt Q0 hQ n l hl hq hnt ha hwd
  have hNC : ArmNC (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n
      Q0).B := by
    rw [runBPQ_B P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt Q0 n]
    exact armNC_runBPR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt nwt pett kt Q0.B h0 n
  obtain ⟨har, hpk⟩ := no_arm_park P isArm isPark _ l (hNC l ha)
  refine ⟨harm, ?_, ?_⟩
  · exact (stepBPQ_qual_keep P win usb sreq isArm edge isFT offW ntW isPark hdW qualW _ _ _ _
      (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0) l
      hpk har).trans hq
  · generalize hB : runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n
      Q0 = Q at har hpk hnt
    have hs : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt (n + 1)
        Q0).B.nt l
        = (if Q.B.parks isPark l = true then true
          else if Q.B.A.arms P isArm l = true then ntW Q.B.A.X.base else Q.B.nt l) := by
      rw [← hB]; rfl
    rw [hs, hpk, har]
    simpa using hnt

/-- **For good**: a lane off the USB lane armed, QUAL and no-timeout at cycle `n` stays armed,
QUAL and no-timeout at every later cycle while the watchdog is quiet on it. `h0`: `ArmNC` at the
start (e.g. `armNC_of_unarmed`). -/
theorem qual_nt_armed_forever (uL : Lane) (se0t : Nat → Bool) (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool)
    (kt : Nat → Lane → Nat) (Q0 : EngBQ)
    (hQ : QualEdges P win usb sreq isArm edge isFT offW ntW isPark hdW qualW uL se0t wdt nwt pett kt Q0)
    (h0 : ArmNC Q0.B) (n : Nat) (l : Lane) (hl : l ≠ uL)
    (ha : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.A.armed
      l = true)
    (hq : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).qual l
      = true)
    (hnt : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.nt l
      = true)
    (hwd : ∀ i, wdt (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt
      (n + i) Q0).B.A.X.x.e.now l = false) :
    ∀ i,
      (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt (n + i)
        Q0).B.A.armed l = true ∧
      (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt (n + i)
        Q0).qual l = true ∧
      (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt (n + i)
        Q0).B.nt l = true := by
  intro i
  induction i with
  | zero => exact ⟨ha, hq, hnt⟩
  | succ i ih =>
    obtain ⟨a, q, t⟩ := ih
    exact qual_nt_step P win usb sreq isArm edge isFT offW ntW isPark hdW qualW uL se0t wdt nwt
      pett kt Q0 hQ h0 (n + i) l hl a q t (hwd i)

end

#print axioms armNC_step
#print axioms armNC_runBPR
#print axioms no_arm_park
#print axioms qual_nt_step
#print axioms qual_nt_armed_forever

end JLane
