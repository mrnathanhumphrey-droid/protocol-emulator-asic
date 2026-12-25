import JLane.K6RunI
/-!
# a2/dstar re-host -- the RTL-side run is a `RunI` run (plain ARMs inside)

`runI_of_P`: read through its `A`, a run of `K6P.stepBPR6` meets `RunI`'s seven step facts
given three premises, each exactly what the step needs:

* `hnh` -- no lane halted (so the mask is `armed`, the program is `P`, and the watchdog is
  quiet: a watchdog fire or a plain timeout would halt a lane the next cycle -- R4's scope:
  the claims below stop at the first halt);
* `hpk` -- no park (a clocked park arms without an ARM's writeback; K6's latch has no park);
* `hnt` -- the no-timeout rule: an armed lane latched no-timeout is not released (`now < ts`;
  the RTL's `l_notmo` gate, `K6Timed.hut`'s form on the `nt` latch). So `EngBP.tmo` is
  `EngBA.tmo` on every state, and the arming ends are K6's.

A plain ARM's edge then rebases `ts := now + off` with no flush (`runP_rel_hit`: the release is
`now + rOff ≥ now + 1`, `RunI.hit`), and an FT ARM's end flushes -- both inside `RunI`.

Satisfiability: `hnt` is vacuous with no no-timeout latch (`nt = false`), `hpk` with `isPark`
false; `hnh` holds on a run with no plain timeout and no watchdog fire (e.g. every arming FT,
or every plain ARM's edge before its deadline -- `ArmRel.EdgeFirst`).
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

theorem tmoP_eq (B : EngBP) (win : Engine → Option Lane)
    (hnt : ∀ l, B.A.armed l = true → B.nt l = true → B.A.X.x.e.now < B.A.X.x.e.ts l) (l : Lane) :
    B.tmo win l = B.A.tmo win l := by
  unfold EngBP.tmo
  cases ht : B.A.tmo win l with
  | false => rfl
  | true =>
    cases hn : B.nt l with
    | false => rfl
    | true =>
      exfalso
      have ht' := ht
      unfold EngBA.tmo at ht'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht'
      have := hnt l ht'.1.1.1.1 hn
      have := ht'.1.1.1.2
      omega

theorem endsP_eq (B : EngBP) (win : Engine → Option Lane)
    (hnt : ∀ l, B.A.armed l = true → B.nt l = true → B.A.X.x.e.now < B.A.X.x.e.ts l) (l : Lane) :
    B.ends win l = B.A.ends win l := by
  unfold EngBP.ends EngBA.ends
  rw [tmoP_eq B win hnt l]

theorem maskP_eq (B : EngBP) (h : ∀ l, B.halt l = false) : B.mask = B.A.armed := by
  funext l; unfold EngBP.mask; rw [h l]; simp

/-- **The RTL-side run is a `RunI` run** (read through `A`): no halt, no park, the no-timeout
rule. Plain ARMs' edges (rebase, slots kept) are inside. -/
theorem runI_of_P (R : Nat → EngBP) (hR : IsRunBP6 P win usb sreq isArm edge isFT offW ntW isPark hdW R)
    (hnh : ∀ n l, (R n).halt l = false)
    (hpk : ∀ n l, (R n).parks isPark l = false)
    (hnt : ∀ n l, (R n).A.armed l = true → (R n).nt l = true →
      (R n).A.X.x.e.now < (R n).A.X.x.e.ts l) :
    RunI P win usb sreq isArm edge (fun n => (R n).A) where
  st := fun n => by
    obtain ⟨s1, c1⟩ := runP_st P win usb sreq isArm edge isFT offW ntW isPark hdW R hR n
    rw [maskP_eq (R n) (hnh n)] at s1 c1
    exact ⟨s1, c1⟩
  now1 := fun n => by
    obtain ⟨wd, ftw, pet, k, h⟩ := hR n
    show (R (n + 1)).A.X.x.e.now = (R n).A.X.x.e.now + 1
    rw [h, stepBPR6_now]
  armed := fun n l => by
    obtain ⟨wd, ftw, pet, k, h⟩ := hR n
    have hh1 := hnh (n + 1) l
    rw [h] at hh1
    have hwd : wd l = false := by
      have : ((R n).halt l || (R n).ph win l || wd l) = false := hh1
      simp only [Bool.or_eq_false_iff] at this
      exact this.2
    show (R (n + 1)).A.armed l = _
    rw [h]
    show (if ((R n).ends win l || wd l) = true then false
      else if ((R n).A.arms P isArm l || (R n).parks isPark l) = true then true
      else (R n).A.armed l) = _
    rw [hwd, hpk n l, endsP_eq (R n) win (hnt n) l]
    simp only [Bool.or_false]
  armE := fun n l => by
    show (R (n + 1)).A.armE l = _
    rw [runP_armE_succ P win usb sreq isArm edge isFT offW ntW isPark hdW R hR l n, hpk n l]
    simp only [Bool.or_false]
  q := fun n y ht he => by
    show (R (n + 1)).A.X.x.e.ts y = _ ∧ (R (n + 1)).A.X.reb y = _
    have heP : (R n).ends win y = false := by rw [endsP_eq (R n) win (hnt n) y]; exact he
    obtain ⟨hp, ht', hf, _⟩ := noendP (R n) win y heP
    obtain ⟨wd, ftw, pet, k, h⟩ := hR n
    rw [h, stepBPR6_ts_gen, stepBPR6_reb_gen]
    simp only [hp, ht', hf, Bool.false_eq_true, ↓reduceIte]
    constructor <;> first | trivial | rfl
  keep := fun n y ht => by
    show (R (n + 1)).A.X.x.e.ts y = _ ∧ (R (n + 1)).A.X.reb y = _
    have htP : (R n).tmo win y = true := by rw [tmoP_eq (R n) win (hnt n) y]; exact ht
    have hp : (R n).pe6 y = false := by
      unfold EngBP.pe6; rw [tmoP_nohit _ win y htP]; rfl
    obtain ⟨wd, ftw, pet, k, h⟩ := hR n
    rw [h, stepBPR6_ts_gen, stepBPR6_reb_gen]
    simp only [hp, htP, Bool.false_eq_true, ↓reduceIte]
    constructor <;> first | trivial | rfl
  hit := fun n y hh => by
    show (R n).A.X.x.e.now + 1 ≤ (R (n + 1)).A.X.rel y ∧
      ((R (n + 1)).A.X.reb y = true → (R (n + 1)).A.X.x.e.ts y ≤ (R n).A.X.x.e.now)
    refine ⟨runP_rel_hit_ge P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y n hh, fun hr => ?_⟩
    have htf : (R n).tmo win y = false := by
      unfold EngBP.tmo; rw [hit_tmo_excl _ win y hh]; rfl
    obtain ⟨wd, ftw, pet, k, h⟩ := hR n
    rw [h, stepBPR6_reb_gen] at hr
    rw [h, stepBPR6_ts_gen]
    by_cases hp : (R n).pe6 y = true
    · rw [if_pos hp] at hr ⊢
      have : (R n).off y = 0 := of_decide_eq_true hr
      omega
    · have hft : (R n).ft y = true := by
        cases hf : (R n).ft y with
        | true => rfl
        | false => exfalso; apply hp; unfold EngBP.pe6; rw [hh, hf]; rfl
      have hfl : (R n).fl win y = true := by
        unfold EngBP.fl EngBP.ends; rw [hh, hft]; rfl
      simp only [if_neg hp, htf, hfl, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_refl _

end

#print axioms runI_of_P

end JLane
