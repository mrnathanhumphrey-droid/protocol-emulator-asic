import JLane.K6HeadP
/-!
# a2/dstar re-host, stage R4 (timing part) -- the RTL-side run is a `RunI` run with lanes halting

`runI_of_P` asks `hnh`: no lane ever halted. On the RTL a lane halts at a plain ARM's timeout
(`ph`) or a watchdog fire (`wd`), and is then out of the dispatcher (`mask = armed || halt`) and
out of the port's live set (`P.haltP`). `RunI` (the timing layer's seven step facts) reads neither
the live set nor the slots, so halts are harmless to it given two facts about the RTL:

* `hwinH` -- **the scheduler never names a halted lane** (the RTL gates `rdy_rel` with the lane's
  live bit). Then the RTL dispatcher's `winA win mask` is `winA win armed` at every state;
* `hwd` -- **a watchdog fire hits a lane neither armed nor arming that cycle**. Then the armed
  latch follows `RunI.armed` (a plain timeout is an end there already: it disarms).

`runI_of_PH` is `runI_of_P` with `hnh` replaced by these; `closeA_joint_rel_t_PR4` is
`closeA_joint_rel_t_P` without `hnh` (the head step still premised: `hhead`).

**Not here (R4, head side):** `hhead_P` and the trajectory lift (`agree_stepBPR6W`) still need
`hnh`: BufEng's port round-robin reads `P.live` (`BufEng.lean:71`), so once a lane halts the RTL
step is `stepBK6 (P.haltP halt)` and its port can differ from `stepB P` (a halted lane that still
wants a refill is skipped by the RTL, served by the model) -- the trajectory layer (`TrajB`,
`GapRunT`) is stated for one fixed program. **Done in `K6HaltHeadP`** (12-24): the trajectory is read
through a mask that makes halted lanes' buffers look full at a scan (`maskB`), the step and run
lemmas take no `hnh` (port terms on `P.haltP halt`), and `closeA_joint_rel_t_PSH` closes with no
`hnh` at all.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- The dispatcher's mask agrees with `armed` where the scheduler never names a halted lane. -/
theorem winA_mask_eq (B : EngBP) (hwh : ∀ l, B.halt l = true → win B.A.X.x.e ≠ some l) :
    winA win B.mask B.A.X.x.e = winA win B.A.armed B.A.X.x.e := by
  unfold winA
  cases hv : win B.A.X.x.e with
  | none => rfl
  | some v =>
    have hh : B.halt v = false := by
      cases h : B.halt v
      · rfl
      · exact absurd hv (hwh v h)
    simp [EngBP.mask, hh]

variable (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)

local notation "𝓟" j:max =>
  runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B0

/-- **The RTL-side run is a `RunI` run with lanes halting** (`runI_of_P` without `hnh`): the
scheduler never names a halted lane, the watchdog never fires on an armed or arming lane, no
park, the no-timeout rule. -/
theorem runI_of_PH
    (hwinH : ∀ n l, (𝓟 n).halt l = true → win (𝓟 n).A.X.x.e ≠ some l)
    (hwd : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = true →
      (𝓟 n).A.armed l = false ∧ (𝓟 n).A.arms P isArm l = false)
    (hpk : ∀ n l, (𝓟 n).parks isPark l = false)
    (hnt : ∀ n l, (𝓟 n).A.armed l = true → (𝓟 n).nt l = true →
      (𝓟 n).A.X.x.e.now < (𝓟 n).A.X.x.e.ts l) :
    RunI P win usb sreq isArm edge (fun n => (𝓟 n).A) where
  st := fun n => by
    have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
    obtain ⟨s1, c1⟩ := runP_st P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun n
    have hw := winA_mask_eq win (𝓟 n) (hwinH n)
    show (𝓟 (n + 1)).A.X.x.e.st = (step P (winA win (𝓟 n).A.armed) (𝓟 n).A.X.x.e).st ∧
      (𝓟 (n + 1)).A.X.x.e.cur = (step P (winA win (𝓟 n).A.armed) (𝓟 n).A.X.x.e).cur
    rw [step_win_eq P (winA win (𝓟 n).A.armed) (winA win (𝓟 n).mask) (𝓟 n).A.X.x.e hw.symm]
    exact ⟨s1, c1⟩
  now1 := fun n => by
    show (𝓟 (n + 1)).A.X.x.e.now = (𝓟 n).A.X.x.e.now + 1
    rw [runBPR6_succ, stepBPR6_now]
  armed := fun n l => by
    show (𝓟 (n + 1)).A.armed l = _
    rw [runBPR6_succ]
    show (if ((𝓟 n).ends win l || wdt (𝓟 n).A.X.x.e.now l) = true then false
      else if ((𝓟 n).A.arms P isArm l || (𝓟 n).parks isPark l) = true then true
      else (𝓟 n).A.armed l) = _
    rw [hpk n l, endsP_eq (𝓟 n) win (hnt n) l]
    cases hw : wdt (𝓟 n).A.X.x.e.now l
    · simp
    · obtain ⟨ha, hm⟩ := hwd n l hw
      simp [ha, hm]
  armE := fun n l => by
    have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
    show (𝓟 (n + 1)).A.armE l = _
    rw [runP_armE_succ P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun l n, hpk n l]
    simp only [Bool.or_false]
  q := fun n y ht he => by
    show (𝓟 (n + 1)).A.X.x.e.ts y = _ ∧ (𝓟 (n + 1)).A.X.reb y = _
    have heP : (𝓟 n).ends win y = false := by rw [endsP_eq (𝓟 n) win (hnt n) y]; exact he
    obtain ⟨hp, ht', hf, _⟩ := noendP (𝓟 n) win y heP
    rw [runBPR6_succ, stepBPR6_ts_gen, stepBPR6_reb_gen]
    simp only [hp, ht', hf, Bool.false_eq_true, ↓reduceIte]
    constructor <;> first | trivial | rfl
  keep := fun n y ht => by
    show (𝓟 (n + 1)).A.X.x.e.ts y = _ ∧ (𝓟 (n + 1)).A.X.reb y = _
    have htP : (𝓟 n).tmo win y = true := by rw [tmoP_eq (𝓟 n) win (hnt n) y]; exact ht
    have hp : (𝓟 n).pe6 y = false := by
      unfold EngBP.pe6; rw [tmoP_nohit _ win y htP]; rfl
    rw [runBPR6_succ, stepBPR6_ts_gen, stepBPR6_reb_gen]
    simp only [hp, htP, Bool.false_eq_true, ↓reduceIte]
    constructor <;> first | trivial | rfl
  hit := fun n y hh => by
    have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
    show (𝓟 n).A.X.x.e.now + 1 ≤ (𝓟 (n + 1)).A.X.rel y ∧
      ((𝓟 (n + 1)).A.X.reb y = true → (𝓟 (n + 1)).A.X.x.e.ts y ≤ (𝓟 n).A.X.x.e.now)
    refine ⟨runP_rel_hit_ge P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y n hh,
      fun hr => ?_⟩
    have htf : (𝓟 n).tmo win y = false := by
      unfold EngBP.tmo; rw [hit_tmo_excl _ win y hh]; rfl
    rw [runBPR6_succ, stepBPR6_reb_gen] at hr
    rw [runBPR6_succ, stepBPR6_ts_gen]
    by_cases hp : (𝓟 n).pe6 y = true
    · rw [if_pos hp] at hr ⊢
      have : (𝓟 n).off y = 0 := of_decide_eq_true hr
      omega
    · have hft : (𝓟 n).ft y = true := by
        cases hf : (𝓟 n).ft y with
        | true => rfl
        | false => exfalso; apply hp; unfold EngBP.pe6; rw [hh, hf]; rfl
      have hfl : (𝓟 n).fl win y = true := by
        unfold EngBP.fl EngBP.ends; rw [hh, hft]; rfl
      simp only [if_neg hp, htf, hfl, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_refl _

/-- **`closeA_joint_rel_t_P` with lanes halting** (R4, timing part): `hnh` replaced by `hwinH`
and `hwd`; every other premise `closeA_joint_rel_t_P`'s, the head step still `hhead`. -/
theorem closeA_joint_rel_t_PR4
    (hwinH : ∀ n l, (𝓟 n).halt l = true → win (𝓟 n).A.X.x.e ≠ some l)
    (hwd : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = true →
      (𝓟 n).A.armed l = false ∧ (𝓟 n).A.arms P isArm l = false)
    (hpk : ∀ n l, (𝓟 n).parks isPark l = false)
    (hnt : ∀ n l, (𝓟 n).A.armed l = true → (𝓟 n).nt l = true →
      (𝓟 n).A.X.x.e.now < (𝓟 n).A.X.x.e.ts l)
    (h0 : (𝓟 0).A.X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓟 0).A.X.x.e.now ≤ (𝓟 0).A.X.rel l) (h0a : ∀ l, (𝓟 0).A.armed l = false)
    (h0reb : ∀ l, (𝓟 0).A.X.reb l = true → (𝓟 0).A.X.x.e.ts l < (𝓟 0).A.X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, ¬IsRet P y (𝓟 n).A.X.base.e → (𝓟 n).A.hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (𝓟 t).A.X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓟 f).A.tmo win y = true → f < t → IsWB y (𝓟 t).A.X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓟 j).A.X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓟 x).A.X.x.e →
      Rr y x + 3 + (if (𝓟 x).A.X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓟 x).A.X.x.e.now y ∨
      ((𝓟 x).A.arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓟 i).A.hit y = false) → (𝓟 j).A.tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (𝓟 x1).A.X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => (𝓟 n).A) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓟 x).A.X.x.e →
        (𝓟 x).A.X.x.e.now ≤ (𝓟 x).A.X.rel z + Rr z x + 2) →
      (𝓟 x1).A.X.rel z + G y z ≤ (𝓟 (x1 + n)).A.X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (𝓟 n).A.X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (𝓟 n).A.armed z = true → notmo (𝓟 n).A z = true →
      (𝓟 n).A.X.x.e.now < (𝓟 n).A.X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (𝓟 p1).A.endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => (𝓟 n).A) p1 n →
      (𝓟 (p1 + n)).A.endsT win notmo z = true →
      (𝓟 (p1 + 1)).A.X.rel z + GD y z ≤ (𝓟 (p1 + n)).A.X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
    (hhead : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 t).A.X.x.e.st = .idle → WaitE win y (𝓟 t).A →
      ((𝓟 t).A.armed y = true ∨ (𝓟 t).A.X.rel y + lat y t ≤ (𝓟 t).A.X.x.e.now) →
      (𝓟 t).A.X.x.e.headValid y = true) :
    (∀ t y, P.live y = true → IsWB y (𝓟 t).A.X.x.e →
      (𝓟 t).A.X.x.e.now ≤ (𝓟 t).A.X.rel y + Rr y t + 2) ∧
    (∀ p z, (𝓟 p).A.tmo win z = true → (𝓟 p).A.X.x.e.now + 1 ≤ (𝓟 p).A.X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A →
      ((𝓟 n).A.armed y = true ∨ (𝓟 n).A.X.rel y + lat y n ≤ (𝓟 n).A.X.x.e.now) →
      (𝓟 n).A.X.x.e.headValid y = true) :=
  closeA_joint_rel_t_i P win usb sreq isArm edge (fun n => (𝓟 n).A)
    (runI_of_PH P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwinH hwd hpk
      hnt)
    h0 h0rel h0a h0reb hwin hb hws K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK notmo hut nD
    GD hspanD hGD hSD hhead

end

#print axioms winA_mask_eq
#print axioms runI_of_PH
#print axioms closeA_joint_rel_t_PR4

end JLane
