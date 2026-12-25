import JLane.K6ArmP
import JLane.K6Timed
/-!
# a2/dstar re-host, stages R2c-R2f -- the run interface `RunI` and the timing layer over it

K6's timing layer (`K6Resp` … `K6Timed`: the window bounds with lateness, the decision counts,
the undecided cycles, the per-writeback and per-pick steps) reads its run (`IsRunBT6`) only
through seven step facts. `RunI` bundles exactly those, with the edge's release as a LOWER bound
(`now + 1 ≤ rel`) -- every use in the layer is that direction (checked: all 18 uses of
`runA_rel_hit` close by `omega` from `≤`). So:

* `runI_of_K6` -- every K6 run is a `RunI` run (the layer below is K6's, generalized);
* `runI_of_P` (`K6RunIP`) -- the RTL-side run (`K6P.runBPR6`) is a `RunI` run, read through its
  `A`, given no lane halted, no park, and the no-timeout rule (`hnt`) -- **a plain ARM's edge
  rebases to `now + off` with the spare slot kept, no flush, and is inside `RunI`**;
* the `_i` lemmas -- K6's timing layer (30 lemmas, `K6Resp` … `K6Timed`, the dependency closure
  of `wb_stepAU`, `pick_boundAU`, `wb_stepAR_nk`, `pick_boundAR_nk`, `pickZ_spaceA_t`,
  `disarmAU_t`) restated over `RunI`, proofs K6's own, mechanically ported
  (`scratchpad/dstar/port/xform.py`): renamed `_i`; the three inline step openings
  (`stepBT6_rel_wb`, `stepBT6_ts_reb_q`, `armed_stepBT6`) replaced by `runI_rel_wb`,
  `runI_ts_reb_q`, `runA_armed_succ_i`. No statement changed but `IsRunBT6` → `RunI`.
-/
namespace JLane

/-- **The run interface**: the seven step facts K6's timing layer reads. `usb`, `sreq` are
carried so the layer's signatures match K6's. -/
structure RunI (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
    (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
    (R : Nat → EngBA) : Prop where
  st : ∀ n, (R (n + 1)).X.x.e.st = (step P (winA win (R n).armed) (R n).X.x.e).st ∧
      (R (n + 1)).X.x.e.cur = (step P (winA win (R n).armed) (R n).X.x.e).cur
  now1 : ∀ n, (R (n + 1)).X.x.e.now = (R n).X.x.e.now + 1
  armed : ∀ n l, (R (n + 1)).armed l = if (R n).ends win l = true then false
      else if (R n).arms P isArm l = true then true else (R n).armed l
  armE : ∀ n l, (R (n + 1)).armE l = if (R n).arms P isArm l = true
      then edge (R n).X.x.e.now l else (R n).armE l
  q : ∀ n y, (R n).tmo win y = false → (R n).ends win y = false →
      (R (n + 1)).X.x.e.ts y = tsNext P (R n).X.x.e y ∧
      (R (n + 1)).X.reb y = (if (R n).X.x.e.st = .wb ∧ y = (R n).X.x.e.cur ∧
          0 < P.dly y + P.ext (R n).X.x.e.now y then false else (R n).X.reb y)
  keep : ∀ n y, (R n).tmo win y = true →
      (R (n + 1)).X.x.e.ts y = (R n).X.x.e.ts y ∧ (R (n + 1)).X.reb y = (R n).X.reb y
  hit : ∀ n y, (R n).hit y = true →
      (R n).X.x.e.now + 1 ≤ (R (n + 1)).X.rel y ∧
      ((R (n + 1)).X.reb y = true → (R (n + 1)).X.x.e.ts y ≤ (R n).X.x.e.now)

/-- **`K6Usb.noDec_pickOU` with the scheduler premise taken at this state only** (FLAG_WAIT, 12-24):
`hne` -- the scheduler names a lane at this idle cycle -- replaces the global `NamesReadyValid`.
On the RTL the global form fails for a lane held by its head WAIT (`ready = ready_hd & fl_ok`,
pe_engine.v:2034); the local form is what the flag gate lemma supplies. -/
theorem noDec_pickOUL (win : Engine → Option Lane) (y : Lane) (A : EngBA) (hwt : WaitE win y A)
    (hne : A.X.x.e.st = .idle → win A.X.x.e ≠ none)
    (hb : BPrimeWin win)
    (hq : (noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) = true) :
    pickOU win y A = true := by
  obtain ⟨hrel, _, hnh⟩ := hwt
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
  obtain ⟨hnd, hnt⟩ := hq
  have hst : A.X.x.e.st = .idle := by
    have h' := hnd
    unfold noDecB at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1
  have hts : A.X.x.e.ts y ≤ A.X.x.e.now := Nat.le_trans (EngBK.ts_le_rel A.X y) hrel
  have hne := hne hst
  cases hw : win A.X.x.e with
  | none => exact absurd hw hne
  | some v =>
    have hva : A.armed v = true := by
      cases ha : A.armed v with
      | true => rfl
      | false =>
        exfalso
        have hwA : winA win A.armed A.X.x.e = some v := by
          simp [winA, hw, ha]
        have hv := hb A.X.x.e v hw
        unfold noDecB at hnd
        simp [hwA, hv] at hnd
    have hvy : v ≠ y := by
      intro hv
      rw [hv] at hva hw
      have : A.tmo win y = true := by
        unfold EngBA.tmo
        simp [hva, hts, hst, hw, hnh]
      rw [this] at hnt
      cases hnt
    unfold pickOU
    simp [hst, hw, hvy, hva]

/-- The global `NamesReadyValid` gives the local premise at any waiting state. -/
theorem namesReady_at (P : Program) (win : Engine → Option Lane) (y : Lane) (A : EngBA)
    (hy : P.live y = true) (hws : NamesReadyValid P win) (hwt : WaitE win y A)
    (hst : A.X.x.e.st = .idle) (hv : A.X.x.e.headValid y = true) : win A.X.x.e ≠ none :=
  hws y A.X.x.e hst ⟨hy, Nat.le_trans (EngBK.ts_le_rel A.X y) hwt.1⟩ hv

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **Every K6 run is a `RunI` run.** -/
theorem runI_of_K6 (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R) :
    RunI P win usb sreq isArm edge R where
  st := runA_st P win usb sreq isArm edge R hR
  now1 := fun n => by
    obtain ⟨ftw, pet, k, h⟩ := hR n
    rw [h, stepBT6_now]
  armed := fun n l => runA_armed_succ P win usb sreq isArm edge R hR l n
  armE := fun n l => runA_armE_succ P win usb sreq isArm edge R hR l n
  q := fun n y ht he => by
    obtain ⟨ftw, pet, k, h⟩ := hR n
    rw [h]
    exact stepBT6_ts_reb_q P win usb sreq isArm edge ftw pet k (R n) y ht he
  keep := fun n y ht => by
    obtain ⟨ftw, pet, k, h⟩ := hR n
    rw [h]
    have h1 : (stepBT6 P win usb sreq isArm edge ftw pet k (R n)).X.x.e.ts y
        = (if (R n).tmo win y = true then (R n).X.x.e.ts y
           else if (R n).ends win y = true then (R n).X.base.e.now
           else tsNext P (R n).X.base.e y) := rfl
    have h2 : (stepBT6 P win usb sreq isArm edge ftw pet k (R n)).X.reb y
        = (if (R n).tmo win y = true then (R n).X.reb y
           else if (R n).ends win y = true then true
           else if (R n).X.x.e.st = .wb ∧ y = (R n).X.x.e.cur ∧
               0 < P.dly y + P.ext (R n).X.x.e.now y then false
           else (R n).X.reb y) := rfl
    rw [h1, h2, if_pos ht, if_pos ht]
    exact ⟨rfl, rfl⟩
  hit := fun n y hh => by
    obtain ⟨ftw, pet, k, h⟩ := hR n
    rw [h, stepBT6_rel_hit P win usb sreq isArm edge ftw pet k (R n) y hh,
      stepBT6_ts_hit P win usb sreq isArm edge ftw pet k (R n) y hh]
    exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- A shift of a `RunI` run is a `RunI` run. -/
theorem isRunA_shift_i (R : Nat → EngBA) (hR : RunI P win usb sreq isArm edge R) (s : Nat) :
    RunI P win usb sreq isArm edge (fun n => R (s + n)) where
  st := fun n => hR.st (s + n)
  now1 := fun n => hR.now1 (s + n)
  armed := fun n => hR.armed (s + n)
  armE := fun n => hR.armE (s + n)
  q := fun n => hR.q (s + n)
  keep := fun n => hR.keep (s + n)
  hit := fun n => hR.hit (s + n)

section run
variable (R : Nat → EngBA) (hR : RunI P win usb sreq isArm edge R)
include hR

theorem runA_st_i (n : Nat) :
    (R (n + 1)).X.x.e.st = (step P (winA win (R n).armed) (R n).X.x.e).st ∧
      (R (n + 1)).X.x.e.cur = (step P (winA win (R n).armed) (R n).X.x.e).cur := hR.st n

theorem runA_now_i : ∀ n, (R n).X.x.e.now = (R 0).X.x.e.now + n
  | 0 => rfl
  | n + 1 => by rw [hR.now1 n, runA_now_i n]; omega

theorem runA_armed_succ_i (l : Lane) (n : Nat) :
    (R (n + 1)).armed l = if (R n).ends win l = true then false
      else if (R n).arms P isArm l = true then true else (R n).armed l := hR.armed n l

theorem runA_armE_succ_i (l : Lane) (n : Nat) :
    (R (n + 1)).armE l = if (R n).arms P isArm l = true then edge (R n).X.x.e.now l
      else (R n).armE l := hR.armE n l

theorem runI_ts_reb_q (n : Nat) (y : Lane) (ht : (R n).tmo win y = false)
    (he : (R n).ends win y = false) :
    (R (n + 1)).X.x.e.ts y = tsNext P (R n).X.x.e y ∧
      (R (n + 1)).X.reb y = (if (R n).X.x.e.st = .wb ∧ y = (R n).X.x.e.cur ∧
          0 < P.dly y + P.ext (R n).X.x.e.now y then false else (R n).X.reb y) :=
  hR.q n y ht he

/-- A writeback of `y` whose arming does not end this cycle opens `ts + dly + ext` (at least). -/
theorem runI_rel_wb (n : Nat) (y : Lane) (hw : IsWB y (R n).X.x.e)
    (ht : (R n).tmo win y = false) (he : (R n).ends win y = false) :
    (R n).X.x.e.ts y + P.dly y + P.ext (R n).X.x.e.now y ≤ (R (n + 1)).X.rel y := by
  obtain ⟨hts, _⟩ := hR.q n y ht he
  unfold tsNext at hts
  rw [if_pos ⟨hw.1, hw.2.symm⟩] at hts
  rw [rel_eq, hts]
  omega

theorem runA_rel_step_q_i (y : Lane) (n : Nat) (ht : (R n).tmo win y = false)
    (he : (R n).ends win y = false) :
    (R n).X.rel y ≤ (R (n + 1)).X.rel y ∧
      (¬IsWB y (R n).X.x.e → (R (n + 1)).X.rel y = (R n).X.rel y) := by
  obtain ⟨hts, hrb⟩ := hR.q n y ht he
  unfold tsNext at hts
  have hr0 := rel_eq (R n).X y
  have hr1 := rel_eq (R (n + 1)).X y
  by_cases hw : (R n).X.x.e.st = .wb ∧ y = (R n).X.x.e.cur
  · have hw' : IsWB y (R n).X.x.e := ⟨hw.1, hw.2.symm⟩
    have hts' : (R (n + 1)).X.x.e.ts y = (R n).X.x.e.ts y + P.dly y + P.ext (R n).X.x.e.now y := by
      rw [hts, if_pos hw]
    by_cases hd : 0 < P.dly y + P.ext (R n).X.x.e.now y
    · have hrb' : (R (n + 1)).X.reb y = false := by rw [hrb, if_pos ⟨hw.1, hw.2, hd⟩]
      rw [hrb'] at hr1
      have hb := rbit_le ((R n).X.reb y)
      refine ⟨?_, fun h' => absurd hw' h'⟩
      simp only [Bool.false_eq_true, if_false] at hr1; omega
    · have hrb' : (R (n + 1)).X.reb y = (R n).X.reb y := by
        rw [hrb, if_neg (fun h' => hd h'.2.2)]
      rw [hrb'] at hr1
      exact ⟨by omega, fun h' => absurd hw' h'⟩
  · have hts' : (R (n + 1)).X.x.e.ts y = (R n).X.x.e.ts y := by rw [hts, if_neg hw]
    have hrb' : (R (n + 1)).X.reb y = (R n).X.reb y := by
      rw [hrb, if_neg (fun h' => hw ⟨h'.1, h'.2.1⟩)]
    rw [hrb'] at hr1
    exact ⟨by omega, fun _ => by omega⟩

theorem runA_rel_step_i (y : Lane) (n : Nat) (ha : (R n).armed y = false) :
    (R n).X.rel y ≤ (R (n + 1)).X.rel y ∧
      (¬IsWB y (R n).X.x.e → (R (n + 1)).X.rel y = (R n).X.rel y) :=
  runA_rel_step_q_i P win usb sreq isArm edge R hR y n (unarmed_ends win (R n) y ha).1
    (unarmed_ends win (R n) y ha).2

theorem runA_rel_tmo_i (y : Lane) (n : Nat) (ht : (R n).tmo win y = true) :
    (R (n + 1)).X.rel y = (R n).X.rel y := by
  rw [rel_eq, rel_eq, (hR.keep n y ht).1, (hR.keep n y ht).2]

/-- **The edge's release, as a lower bound**: `now + 1` at least (K6: exactly; the RTL's plain
edge: `now + off`). -/
theorem runA_rel_hit_i (y : Lane) (n : Nat) (hh : (R n).hit y = true) :
    (R n).X.x.e.now + 1 ≤ (R (n + 1)).X.rel y := (hR.hit n y hh).1

theorem runA_reb_lt_i (h0 : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now) :
    ∀ n l, (R n).X.reb l = true → (R n).X.x.e.ts l < (R n).X.x.e.now
  | 0 => h0
  | n + 1 => by
    intro l hr
    have ih := runA_reb_lt_i h0 n l
    rw [hR.now1 n]
    by_cases ht : (R n).tmo win l = true
    · rw [(hR.keep n l ht).2] at hr
      rw [(hR.keep n l ht).1]
      have := ih hr
      omega
    · have ht' : (R n).tmo win l = false := by simpa using ht
      by_cases hh : (R n).hit l = true
      · have := (hR.hit n l hh).2 hr
        omega
      · have hh' : (R n).hit l = false := by simpa using hh
        have he : (R n).ends win l = false := by unfold EngBA.ends; rw [hh', ht']; rfl
        obtain ⟨hts, hrb⟩ := hR.q n l ht' he
        rw [hrb] at hr
        rw [hts]
        unfold tsNext
        by_cases hc : (R n).X.x.e.st = .wb ∧ l = (R n).X.x.e.cur ∧
            0 < P.dly l + P.ext (R n).X.x.e.now l
        · rw [if_pos hc] at hr
          cases hr
        · rw [if_neg hc] at hr
          have := ih hr
          by_cases hw : (R n).X.x.e.st = .wb ∧ l = (R n).X.x.e.cur
          · rw [if_pos hw]
            have hd : P.dly l + P.ext (R n).X.x.e.now l = 0 := by
              rcases Nat.eq_zero_or_pos (P.dly l + P.ext (R n).X.x.e.now l) with h0' | hp'
              · exact h0'
              · exact absurd ⟨hw.1, hw.2, hp'⟩ hc
            omega
          · rw [if_neg hw]
            omega

/-! ### K6's timing layer over `RunI` (ported) -/

theorem runA_rel_mono2_i (y : Lane) (a : Nat) :
    ∀ j, (∀ n, n < j → (R (a + n)).armed y = false) → (R a).X.rel y ≤ (R (a + j)).X.rel y
  | 0, _ => Nat.le_refl _
  | j + 1, ha => Nat.le_trans (runA_rel_mono2_i y a j (fun n hn => ha n (by omega)))
      (runA_rel_step_i P win usb sreq isArm edge R hR y (a + j) (ha j (by omega))).1

theorem runA_dec_wb_i (y : Lane) (a : Nat) (h : DecA win y (R a)) :
    (R (a + 1)).X.x.e.st = .drive ∧ IsWB y (R (a + 2)).X.x.e := by
  obtain ⟨h1, h2⟩ := step_of_dec P (winA win (R a).armed) (R a).X.x.e y h
  obtain ⟨s1, c1⟩ := runA_st_i P win usb sreq isArm edge R hR a
  have hd : (R (a + 1)).X.x.e.st = .drive := s1.trans h1
  obtain ⟨h3, h4⟩ := step_drive P (winA win (R (a + 1)).armed) (R (a + 1)).X.x.e hd
  obtain ⟨s2, c2⟩ := runA_st_i P win usb sreq isArm edge R hR (a + 1)
  exact ⟨hd, s2.trans h3, (c2.trans h4).trans (c1.trans h2)⟩

theorem runA_wb_prev_i (y : Lane) (a : Nat) (hw : IsWB y (R (a + 1)).X.x.e) :
    (R a).X.x.e.st = .drive ∧ (R a).X.x.e.cur = y := by
  obtain ⟨s1, c1⟩ := runA_st_i P win usb sreq isArm edge R hR a
  obtain ⟨hst, hcur⟩ := hw
  rw [s1] at hst
  obtain ⟨hd, hc⟩ := back_wb P _ _ hst
  exact ⟨hd, hc.symm.trans (c1.symm.trans hcur)⟩

theorem runA_wb_dec_i (y : Lane) (a : Nat) (hw : IsWB y (R (a + 2)).X.x.e) : DecA win y (R a) := by
  obtain ⟨hd, hc⟩ := runA_wb_prev_i P win usb sreq isArm edge R hR y (a + 1) hw
  obtain ⟨s1, c1⟩ := runA_st_i P win usb sreq isArm edge R hR a
  rw [s1] at hd
  have hdec := back_drive P _ _ hd
  unfold DecA
  rw [← hc, c1]
  exact hdec

theorem runA_wb_back2_i (y : Lane) (h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y))
    (t : Nat) (hwb : IsWB y (R t).X.x.e) : ∃ s, t = s + 2 ∧ DecA win y (R s) := by
  match t, hwb with
  | 0, hwb => exact absurd ⟨by rw [hwb.1]; decide, hwb.2⟩ h0m
  | 1, hwb =>
    obtain ⟨hd, hc⟩ := runA_wb_prev_i P win usb sreq isArm edge R hR y 0 hwb
    exact absurd ⟨by rw [hd]; decide, hc⟩ h0m
  | s + 2, hwb => exact ⟨s, rfl, runA_wb_dec_i P win usb sreq isArm edge R hR y s hwb⟩

theorem runA_lemA_i (y : Lane) (c : Nat) :
    ∀ n, (∀ s, s < n → ¬DecA win y (R (c + s))) →
      3 * cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c n
        + cntA (fun A => noDecB (winA win A.armed) A.X.x.e) R c n + ph (R c).X.x.e.st
        = n + ph (R (c + n)).X.x.e.st
  | 0, _ => by simp [cntA]
  | n + 1, hnd => by
    have ih := runA_lemA_i y c n (fun s hs => hnd s (by omega))
    have h1 := lemA_step_n P (winA win (R (c + n)).armed) y (R (c + n)).X.x.e (hnd n (by omega))
    rw [← (runA_st_i P win usb sreq isArm edge R hR (c + n)).1] at h1
    show 3 * (cntA _ R c n + (if decOther (winA win (R (c + n)).armed) y (R (c + n)).X.x.e = true
        then 1 else 0))
      + (cntA _ R c n + (if noDecB (winA win (R (c + n)).armed) (R (c + n)).X.x.e = true
        then 1 else 0)) + ph (R c).X.x.e.st = n + 1 + ph (R (c + n + 1)).X.x.e.st
    omega

theorem runA_rel_nohit_i (y : Lane) (n : Nat) (hh : (R n).hit y = false) :
    (R n).X.rel y ≤ (R (n + 1)).X.rel y := by
  cases ht : (R n).tmo win y with
  | true => exact Nat.le_of_eq (runA_rel_tmo_i P win usb sreq isArm edge R hR y n ht).symm
  | false =>
    have he : (R n).ends win y = false := by unfold EngBA.ends; rw [hh, ht]; rfl
    exact (runA_rel_step_q_i P win usb sreq isArm edge R hR y n ht he).1

theorem runA_rel_mono_nohit_i (y : Lane) (a : Nat) :
    ∀ j, (∀ i, i < j → (R (a + i)).hit y = false) → (R a).X.rel y ≤ (R (a + j)).X.rel y
  | 0, _ => Nat.le_refl _
  | j + 1, h => Nat.le_trans (runA_rel_mono_nohit_i y a j (fun i hi => h i (by omega)))
      (runA_rel_nohit_i P win usb sreq isArm edge R hR y (a + j) (h j (by omega)))

theorem hit_or_clearA_i (y : Lane) (w : Nat) : ∀ d,
    (∀ j, w ≤ j → j < w + d → (R j).hit y = false) ∨
      (R w).X.x.e.now + 1 ≤ (R (w + d)).X.rel y
  | 0 => Or.inl (fun j h1 h2 => absurd h2 (by omega))
  | d + 1 => by
    have hnw := runA_now_i P win usb sreq isArm edge R hR w
    have hnd := runA_now_i P win usb sreq isArm edge R hR (w + d)
    rw [show w + (d + 1) = w + d + 1 by omega]
    rcases hit_or_clearA_i y w d with hc | hp
    · cases hf : (R (w + d)).hit y with
      | false =>
        left
        intro j h1 h2
        rcases Nat.lt_or_ge j (w + d) with hlt | hge
        · exact hc j h1 hlt
        · rw [show j = w + d by omega]; exact hf
      | true =>
        right
        have := runA_rel_hit_i P win usb sreq isArm edge R hR y (w + d) hf
        omega
    · right
      cases hf : (R (w + d)).hit y with
      | false => exact Nat.le_trans hp (runA_rel_nohit_i P win usb sreq isArm edge R hR y _ hf)
      | true =>
        have := runA_rel_hit_i P win usb sreq isArm edge R hR y (w + d) hf
        omega

theorem runA_armed_succ_false_i (l : Lane) (n : Nat) (ha : (R n).armed l = false)
    (hm : (R n).arms P isArm l = false) : (R (n + 1)).armed l = false := by
  rw [runA_armed_succ_i P win usb sreq isArm edge R hR, hm, ha]
  split <;> simp

theorem runA_ends_false_i (l : Lane) (n : Nat) (h : (R (n + 1)).armed l = true) :
    (R n).hit l = false ∧ (R n).tmo win l = false := by
  rw [runA_armed_succ_i P win usb sreq isArm edge R hR] at h
  cases he : (R n).ends win l with
  | true => rw [he] at h; simp at h
  | false =>
    unfold EngBA.ends at he
    simp only [Bool.or_eq_false_iff] at he
    exact he

theorem runA_rel_le_dec_i (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (z : Lane) (n : Nat) (hd : DecA win z (R n)) : (R n).X.rel z ≤ (R n).X.x.e.now :=
  rel_le_now _ z (runA_reb_lt_i P win usb sreq isArm edge R hR h0reb n z)
    (hwin _ z (winA_some win _ _ z hd.2.1)).2

theorem runA_dec_sep_i (z : Lane) (a b : Nat) (hab : a < b) (ha : DecA win z (R a))
    (hb : DecA win z (R b)) : a + 3 ≤ b := by
  obtain ⟨hd1, hw2⟩ := runA_dec_wb_i P win usb sreq isArm edge R hR z a ha
  have hbi : (R b).X.x.e.st = .idle := hb.1
  rcases Nat.lt_or_ge b (a + 3) with hlt | hge
  · exfalso
    rcases (show b = a + 1 ∨ b = a + 2 by omega) with rfl | rfl
    · rw [hd1] at hbi; cases hbi
    · rw [hw2.1] at hbi; cases hbi
  · exact hge

theorem cntA_wb_shiftA_i (z : Lane) : ∀ n a,
    cntA (fun A => decide (IsWB z A.X.x.e)) R (a + 2) n
      = cntA (fun A => decide (DecA win z A)) R a n
  | 0, _ => rfl
  | n + 1, a => by
    rw [cntA_succ, cntA_succ, cntA_wb_shiftA_i z n a]
    by_cases h : DecA win z (R (a + n))
    · have hw : IsWB z (R (a + 2 + n)).X.x.e := by
        rw [show a + 2 + n = a + n + 2 by omega]
        exact (runA_dec_wb_i P win usb sreq isArm edge R hR z (a + n) h).2
      simp [hw, h]
    · have hw : ¬IsWB z (R (a + 2 + n)).X.x.e := fun hw => h
        (runA_wb_dec_i P win usb sreq isArm edge R hR z (a + n)
          (by rw [show a + n + 2 = a + 2 + n by omega]; exact hw))
      simp [hw, h]

theorem runA_armed_wb_i (h0 : (R 0).X.x.e.st = .idle) (y : Lane) (x : Nat)
    (hw : IsWB y (R x).X.x.e) : (R x).armed y = false := by
  obtain ⟨D, rfl, hdec⟩ := runA_wb_back2_i P win usb sreq isArm edge R hR y
    (fun h => h.1 h0) x hw
  have haD : (R D).armed y = false := winA_unarmed win _ _ y hdec.2.1
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have hdrive := (runA_dec_wb_i P win usb sreq isArm edge R hR y D hdec).1
  have h1 := runA_armed_succ_false_i P win usb sreq isArm edge R hR y D haD
    (arms_false_of_st P isArm _ y (by rw [hidle]; decide))
  exact runA_armed_succ_false_i P win usb sreq isArm edge R hR y (D + 1) h1
    (arms_false_of_st P isArm _ y (by rw [hdrive]; decide))

theorem runA_notmid_i (h0 : (R 0).X.x.e.st = .idle) (y : Lane) (a : Nat)
    (ha : (R a).armed y = true) :
    ¬((R (a + 1)).X.x.e.st ≠ .idle ∧ (R (a + 1)).X.x.e.cur = y) := by
  rintro ⟨hne, hcur⟩
  cases hs : (R (a + 1)).X.x.e.st with
  | idle => exact hne hs
  | drive =>
    obtain ⟨s1, c1⟩ := runA_st_i P win usb sreq isArm edge R hR a
    rw [hs] at s1
    have hd := back_drive P _ _ s1.symm
    rw [← c1, hcur] at hd
    have := winA_unarmed win _ _ y hd.2.1
    rw [ha] at this
    cases this
  | wb =>
    obtain ⟨hd, hc⟩ := runA_wb_prev_i P win usb sreq isArm edge R hR y a ⟨hs, hcur⟩
    cases a with
    | zero => rw [h0] at hd; cases hd
    | succ a' =>
      obtain ⟨s1, c1⟩ := runA_st_i P win usb sreq isArm edge R hR a'
      rw [hd] at s1
      have hdec := back_drive P _ _ s1.symm
      rw [← c1, hc] at hdec
      have hua := winA_unarmed win _ _ y hdec.2.1
      have hidle : (R a').X.x.e.st = .idle := hdec.1
      have := runA_armed_succ_false_i P win usb sreq isArm edge R hR y a' hua
        (arms_false_of_st P isArm _ y (by rw [hidle]; decide))
      rw [ha] at this
      cases this

theorem armed_originA_i (y : Lane) (h0a : (R 0).armed y = false) : ∀ n, (R n).armed y = true →
    ∃ t0, t0 < n ∧ (R t0).arms P isArm y = true ∧ (R n).armE y = edge (R t0).X.x.e.now y ∧
      ∀ j, t0 < j → j ≤ n → (R j).armed y = true
  | 0, h => by rw [h0a] at h; cases h
  | n + 1, h => by
    have hs := runA_armed_succ_i P win usb sreq isArm edge R hR y n
    have hE := runA_armE_succ_i P win usb sreq isArm edge R hR y n
    rw [h] at hs
    cases he : (R n).ends win y with
    | true => rw [he] at hs; simp at hs
    | false =>
      cases hm : (R n).arms P isArm y with
      | true =>
        refine ⟨n, by omega, hm, ?_, fun j h1 h2 => by rw [show j = n + 1 by omega]; exact h⟩
        rw [hE, hm]
        rfl
      | false =>
        have ha : (R n).armed y = true := by
          rw [he, hm] at hs
          exact hs.symm
        obtain ⟨t0, ht0, hm0, hE0, hp⟩ := armed_originA_i y h0a n ha
        refine ⟨t0, by omega, hm0, ?_, fun j h1 h2 => ?_⟩
        · rw [hE, hm]
          exact hE0
        · rcases Nat.lt_or_ge j (n + 1) with hj | hj
          · exact hp j h1 (by omega)
          · rw [show j = n + 1 by omega]; exact h

theorem runA_ts_armed_i (h0 : (R 0).X.x.e.st = .idle) (z : Lane) (x p : Nat) (hxp : x < p)
    (harm : ∀ j, x < j → j ≤ p → (R j).armed z = true)
    (hend : ∀ n, x < n → n < p → (R n).ends win z = false) :
    ∀ j, x + 1 + j ≤ p → (R (x + 1 + j)).X.x.e.ts z = (R (x + 1)).X.x.e.ts z
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := runA_ts_armed_i h0 z x p hxp harm hend j (by omega)
    have ha := harm (x + 1 + j) (by omega) (by omega)
    have hnw : ¬IsWB z (R (x + 1 + j)).X.x.e := fun hw => by
      rw [runA_armed_wb_i P win usb sreq isArm edge R hR h0 z (x + 1 + j) hw] at ha
      cases ha
    have he := hend (x + 1 + j) (by omega) (by omega)
    have ht : (R (x + 1 + j)).tmo win z = false := by
      have he' := he
      unfold EngBA.ends at he'
      simp only [Bool.or_eq_false_iff] at he'
      exact he'.2
    have hts := (runI_ts_reb_q P win usb sreq isArm edge R hR (x + 1 + j) z ht he).1
    unfold tsNext at hts
    rw [if_neg (fun h' => hnw ⟨h'.1, h'.2.symm⟩)] at hts
    show (R (x + 1 + j + 1)).X.x.e.ts z = _
    rw [hts, ih]

theorem hfree_runAL_i (y : Lane) (Kf : Nat → Nat) (t : Nat) (hwb : IsWB y (R t).X.x.e)
    (hrel : HrelAL R y Kf)
    (hb : ∀ w, w < t → IsWB y (R w).X.x.e → (R w).X.x.e.now ≤ (R w).X.rel y + Kf w) :
    ∀ w, w + 2 < t → IsWB y (R w).X.x.e → (R w).X.x.e.now < (R t).X.rel y := by
  intro w hw hwbw
  rcases hit_or_clearA_i P win usb sreq isArm edge R hR y w (t - w) with hnf | hpast
  · have hnf' : ∀ j, w ≤ j → j < t → (R j).hit y = false := fun j h1 h2 => hnf j h1 (by omega)
    have h1 := hrel w t (by omega) hwbw hwb hnf' (hb w (by omega) hwbw)
    have h2 := runA_rel_mono_nohit_i P win usb sreq isArm edge R hR y (w + 1) (t - (w + 1))
      (fun i hi => hnf' (w + 1 + i) (by omega) (by omega))
    rw [show w + 1 + (t - (w + 1)) = t by omega] at h2
    omega
  · rw [show w + (t - w) = t by omega] at hpast
    omega

theorem hrelAL_of_gap_i (y : Lane) (Kf : Nat → Nat)
    (hgap : ∀ x, IsWB y (R x).X.x.e →
      Kf x + 1 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false)) :
    HrelAL R y Kf := by
  intro x x2 hxx hwb hwb2 hnh hb
  have ht0 := tmo_of_wb win (R x) y hwb.1
  have he0 : (R x).ends win y = false := by
    unfold EngBA.ends; rw [hnh x (Nat.le_refl x) hxx, ht0]; rfl
  rcases hgap x hwb with hg | ⟨harm, hnt⟩
  · have hw := runI_rel_wb P win usb sreq isArm edge R hR x y hwb ht0 he0
    have hr := rel_eq (R x).X y
    omega
  · exfalso
    have hx2 : 2 ≤ x2 := by
      rcases (show x2 = 1 ∨ 2 ≤ x2 by omega) with h | h
      · exfalso
        rw [h] at hwb2
        have hd := (runA_wb_prev_i P win usb sreq isArm edge R hR y 0 hwb2).1
        have hx0 : x = 0 := by omega
        rw [hx0] at hwb
        rw [hwb.1] at hd
        cases hd
      · exact h
    obtain ⟨D, rfl⟩ : ∃ D, x2 = D + 2 := ⟨x2 - 2, by omega⟩
    have hdec := runA_wb_dec_i P win usb sreq isArm edge R hR y D hwb2
    have hD1 : x + 1 ≤ D := by
      rcases Nat.lt_or_ge D (x + 1) with hlt | hge
      · exfalso
        rcases (show D = x ∨ D + 1 = x by omega) with hE | hE
        · have h1 : (R D).X.x.e.st = .idle := hdec.1
          rw [hE, hwb.1] at h1
          cases h1
        · have hdr := (runA_dec_wb_i P win usb sreq isArm edge R hR y D hdec).1
          rw [hE, hwb.1] at hdr
          cases hdr
      · exact hge
    -- armed from x + 1 to D
    have hpers : ∀ j, x + 1 + j ≤ D → (R (x + 1 + j)).armed y = true := by
      intro j
      induction j with
      | zero =>
        intro _
        show (R (x + 1)).armed y = true
        rw [runA_armed_succ_i P win usb sreq isArm edge R hR, he0, harm]
        rfl
      | succ j ih =>
        intro hj
        have ha := ih (by omega)
        have hhm := hnh (x + 1 + j) (by omega) (by omega)
        have htm := hnt (x + 1 + j) (by omega) (fun i h1 h2 => hnh i h1 (by omega))
        have hem : (R (x + 1 + j)).ends win y = false := by
          unfold EngBA.ends; rw [hhm, htm]; rfl
        show (R (x + 1 + j + 1)).armed y = true
        rw [runA_armed_succ_i P win usb sreq isArm edge R hR, hem, if_neg Bool.false_ne_true, ha]
        split <;> rfl
    have ha := hpers (D - (x + 1)) (by omega)
    rw [show x + 1 + (D - (x + 1)) = D by omega] at ha
    have h1 := winA_unarmed win (R D).armed (R D).X.x.e y hdec.2.1
    rw [ha] at h1
    cases h1

theorem wb_bound_relAL_i (y : Lane) (h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y))
    (h0rel : (R 0).X.x.e.now ≤ (R 0).X.rel y)
    (M S K : Nat) (hK : 3 * M + S + 3 ≤ K) (Lf : Nat → Nat)
    (t : Nat) (hwb : IsWB y (R t).X.x.e)
    (hun : ∀ n, n < t → (R n).armed y = false)
    (hLf : ∀ n, n < t → ¬IsWB y (R n).X.x.e → Lf (n + 1) = Lf n)
    (hfree : ∀ w, w + 2 < t → IsWB y (R w).X.x.e → (R w).X.x.e.now < (R t).X.rel y)
    (hM : ∀ c, c + K + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c K ≤ M)
    (hS : ∀ c, c + K + 2 ≤ t →
      (∀ i, i < K → WaitA win y (R (c + i)) ∧
        (R (c + i)).X.rel y + Lf (c + i) ≤ (R (c + i)).X.x.e.now) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e) R c K ≤ S) :
    (R t).X.x.e.now ≤ (R t).X.rel y + Lf t + K + 1 := by
  obtain ⟨D, rfl, hdec⟩ := runA_wb_back2_i P win usb sreq isArm edge R hR y h0m t hwb
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have hdrive := (runA_dec_wb_i P win usb sreq isArm edge R hR y D hdec).1
  have t1 := (runA_rel_step_i P win usb sreq isArm edge R hR y D (hun D (by omega))).2
    (not_wb_of_st y _ (by rw [hidle]; decide))
  have t2 := (runA_rel_step_i P win usb sreq isArm edge R hR y (D + 1) (hun (D + 1) (by omega))).2
    (not_wb_of_st y _ (by rw [hdrive]; decide))
  have hrel2 : (R (D + 2)).X.rel y = (R D).X.rel y := t2.trans t1
  have hL2 : Lf (D + 2) = Lf D := by
    rw [hLf (D + 1) (by omega) (not_wb_of_st y _ (by rw [hdrive]; decide)),
      hLf D (by omega) (not_wb_of_st y _ (by rw [hidle]; decide))]
  have hnow := runA_now_i P win usb sreq isArm edge R hR
  rw [hrel2, hnow (D + 2), hL2]
  rw [hrel2] at hfree
  by_cases hfit : (R 0).X.x.e.now + D + 1 ≤ (R D).X.rel y + Lf D + K
  · omega
  · exfalso
    have hr0 := runA_rel_mono2_i P win usb sreq isArm edge R hR y 0 D (fun n hn => hun _ (by omega))
    rw [Nat.zero_add] at hr0
    obtain ⟨c, rfl⟩ : ∃ c, D = c + K := ⟨D - K, by omega⟩
    have noWB : ∀ w, c ≤ w → w < c + K → ¬IsWB y (R w).X.x.e := by
      intro w hcw hwD hw
      have h1 := hfree w (by omega) hw
      have h2 := hnow w
      omega
    have hnd : ∀ s, s < K → ¬DecA win y (R (c + s)) := by
      intro s hs hds
      obtain ⟨hd1, hw2⟩ := runA_dec_wb_i P win usb sreq isArm edge R hR y (c + s) hds
      rcases Nat.lt_or_ge (c + s + 2) (c + K) with hlt | hge
      · exact noWB (c + s + 2) (by omega) hlt hw2
      · have : c + K = c + s + 1 ∨ c + K = c + s + 2 := by omega
        rcases this with h | h
        · rw [h, hd1] at hidle; cases hidle
        · rw [h, hw2.1] at hidle; cases hidle
    have hA := runA_lemA_i P win usb sreq isArm edge R hR y c K hnd
    have hm := hM c (by omega)
    have hs := hS c (by omega) (fun i hi => by
      have hmo := runA_rel_mono2_i P win usb sreq isArm edge R hR y (c + i) (K - i)
        (fun n hn => hun _ (by omega))
      have e : c + i + (K - i) = c + K := by omega
      rw [e] at hmo
      have hLc := lam_const Lf (c + i) (K - i)
        (fun j hj => hLf (c + i + j) (by omega) (noWB (c + i + j) (by omega) (by omega)))
      rw [e] at hLc
      have := hnow (c + i)
      exact ⟨⟨hun _ (by omega), by omega, hnd i hi⟩, by omega⟩)
    have h2 := ph_le (R c).X.x.e.st
    omega

theorem wb_bound_tmoAL_i (y : Lane) (h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y))
    (h0rel : (R 0).X.x.e.now ≤ (R 0).X.rel y)
    (M S K : Nat) (hK : 3 * M + S + 3 ≤ K) (Lf : Nat → Nat)
    (f t : Nat) (hwb : IsWB y (R t).X.x.e)
    (harm : ∀ n, n ≤ f → (R n).armed y = true)
    (hq : ∀ n, n < f → (R n).hit y = false ∧ (R n).tmo win y = false)
    (htm : (R f).tmo win y = true)
    (hun : ∀ n, f < n → n < t → (R n).armed y = false)
    (hLf : ∀ n, n < t → (R n).hit y = false → ¬IsWB y (R n).X.x.e → Lf (n + 1) = Lf n)
    (hfree : ∀ w, w + 2 < t → IsWB y (R w).X.x.e → (R w).X.x.e.now < (R t).X.rel y)
    (hM : ∀ c, c + K + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c K ≤ M)
    (hS : ∀ c, c + K + 2 ≤ t →
      (∀ i, i < K → WaitE win y (R (c + i)) ∧
        (R (c + i)).X.rel y + Lf (c + i) ≤ (R (c + i)).X.x.e.now) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c K ≤ S) :
    (R t).X.x.e.now ≤ (R t).X.rel y + Lf t + K + 2 := by
  have hnow := runA_now_i P win usb sreq isArm edge R hR
  -- no edge of y on [0, t); the pick is its only timeout there
  have hhit : ∀ m, m < t → (R m).hit y = false := by
    intro m hm
    rcases Nat.lt_trichotomy m f with h | h | h
    · exact (hq m h).1
    · rw [h]
      have hA := htm
      unfold EngBA.tmo at hA
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hA
      exact hA.2
    · simp [EngBA.hit, hun m h hm]
  have htmo_only : ∀ m, m < t → (R m).tmo win y = true → m = f := by
    intro m hm ht
    rcases Nat.lt_trichotomy m f with h | h | h
    · rw [(hq m h).2] at ht; cases ht
    · exact h
    · rw [(unarmed_ends win (R m) y (hun m h hm)).1] at ht; cases ht
  have hends : ∀ m, m < t → m ≠ f → (R m).tmo win y = false ∧ (R m).ends win y = false := by
    intro m hm hmf
    have ht : (R m).tmo win y = false := by
      cases h : (R m).tmo win y with
      | false => rfl
      | true => exact absurd (htmo_only m hm h) hmf
    refine ⟨ht, ?_⟩
    unfold EngBA.ends
    rw [hhit m hm, ht]
    rfl
  -- the release: flat through the armed stretch and the pick, monotone after
  have hstep : ∀ m, m < t → (R m).X.rel y ≤ (R (m + 1)).X.rel y ∧
      (¬IsWB y (R m).X.x.e → (R (m + 1)).X.rel y = (R m).X.rel y) := by
    intro m hm
    by_cases hmf : m = f
    · rw [hmf]
      have := runA_rel_tmo_i P win usb sreq isArm edge R hR y f htm
      exact ⟨by omega, fun _ => this⟩
    · obtain ⟨a, b⟩ := hends m hm hmf
      exact runA_rel_step_q_i P win usb sreq isArm edge R hR y m a b
  have hmono : ∀ a j, a + j ≤ t → (R a).X.rel y ≤ (R (a + j)).X.rel y := by
    intro a j
    induction j with
    | zero => intro _; exact Nat.le_refl _
    | succ j ih =>
      intro hj
      exact Nat.le_trans (ih (by omega)) (hstep (a + j) (by omega)).1
  -- the decision two cycles back, after the pick
  obtain ⟨D, rfl, hdec⟩ := runA_wb_back2_i P win usb sreq isArm edge R hR y h0m t hwb
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have hdrive := (runA_dec_wb_i P win usb sreq isArm edge R hR y D hdec).1
  have hDf : f < D := by
    rcases Nat.lt_or_ge f D with h | h
    · exact h
    · exfalso
      have h1 := winA_unarmed win (R D).armed (R D).X.x.e y hdec.2.1
      rw [harm D h] at h1
      cases h1
  have t1 := (runA_rel_step_i P win usb sreq isArm edge R hR y D (hun D hDf (by omega))).2
    (not_wb_of_st y _ (by rw [hidle]; decide))
  have t2 := (runA_rel_step_i P win usb sreq isArm edge R hR y (D + 1) (hun (D + 1) (by omega)
    (by omega))).2 (not_wb_of_st y _ (by rw [hdrive]; decide))
  have hrel2 : (R (D + 2)).X.rel y = (R D).X.rel y := t2.trans t1
  have hL2 : Lf (D + 2) = Lf D := by
    rw [hLf (D + 1) (by omega) (hhit (D + 1) (by omega))
        (not_wb_of_st y _ (by rw [hdrive]; decide)),
      hLf D (by omega) (hhit D (by omega)) (not_wb_of_st y _ (by rw [hidle]; decide))]
  rw [hrel2, hnow (D + 2), hL2]
  rw [hrel2] at hfree
  by_cases hfit : (R 0).X.x.e.now + D ≤ (R D).X.rel y + Lf D + K
  · omega
  · exfalso
    have hr0 := hmono 0 D (by omega)
    rw [Nat.zero_add] at hr0
    obtain ⟨c, rfl⟩ : ∃ c, D = c + K + 1 := ⟨D - K - 1, by omega⟩
    have noWB : ∀ w, c ≤ w → w < c + K + 1 → ¬IsWB y (R w).X.x.e := by
      intro w h1 h2 hw
      have := hfree w (by omega) hw
      have := hnow w
      omega
    have hnd : ∀ s, s < K + 1 → ¬DecA win y (R (c + s)) := by
      intro s hs hds
      obtain ⟨hd1, hw2⟩ := runA_dec_wb_i P win usb sreq isArm edge R hR y (c + s) hds
      rcases Nat.lt_or_ge (c + s + 2) (c + K + 1) with hlt | hge
      · exact noWB (c + s + 2) (by omega) hlt hw2
      · rcases (show c + K + 1 = c + s + 1 ∨ c + K + 1 = c + s + 2 by omega) with h | h
        · rw [h, hd1] at hidle; cases hidle
        · rw [h, hw2.1] at hidle; cases hidle
    have hwait : ∀ i, i < K + 1 → WaitE win y (R (c + i)) ∧
        (R (c + i)).X.rel y + Lf (c + i) ≤ (R (c + i)).X.x.e.now := by
      intro i hi
      have hm := hmono (c + i) (K + 1 - i) (by omega)
      rw [show c + i + (K + 1 - i) = c + K + 1 by omega] at hm
      have hLc := lam_const Lf (c + i) (K + 1 - i)
        (fun j hj => hLf (c + i + j) (by omega) (hhit (c + i + j) (by omega))
          (noWB (c + i + j) (by omega) (by omega)))
      rw [show c + i + (K + 1 - i) = c + K + 1 by omega] at hLc
      have := hnow (c + i)
      exact ⟨⟨by omega, hnd i hi, hhit (c + i) (by omega)⟩, by omega⟩
    -- at most one pick in a window, so at most S + 1 undecided idle cycles
    have hnD : ∀ c', c' + K + 2 ≤ c + K + 1 + 2 →
        (∀ i, i < K → WaitE win y (R (c' + i)) ∧
          (R (c' + i)).X.rel y + Lf (c' + i) ≤ (R (c' + i)).X.x.e.now) →
        cntA (fun A => noDecB (winA win A.armed) A.X.x.e) R c' K ≤ S + 1 := by
      intro c' hc' hw
      have hor := cntA_or_le (fun A => noDecB (winA win A.armed) A.X.x.e)
        (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) (fun A => A.tmo win y) R c'
        (fun s hs => by
          dsimp only at hs ⊢
          cases ht : (R (c' + s)).tmo win y with
          | false => left; rw [hs]; rfl
          | true => right; rfl) K
      have hp := cntA_le_one_sep (fun A => A.tmo win y) R c' K K (Nat.le_refl K)
        (fun i j hij hj hi hj' => by
          have e1 := htmo_only (c' + i) (by omega) hi
          have e2 := htmo_only (c' + j) (by omega) hj'
          omega)
      have hs := hS c' hc' hw
      omega
    have hph0 : ph DState.idle = 0 := rfl
    have hph1 : ph DState.wb = 1 := rfl
    cases hst : (R (c + 1)).X.x.e.st with
    | drive =>
      -- the window [c, c + K): it starts at the idle decision that began this DRIVE
      have hc0 : (R c).X.x.e.st = .idle := by
        obtain ⟨s1, _⟩ := runA_st_i P win usb sreq isArm edge R hR c
        rw [hst] at s1
        exact (back_drive P _ _ s1.symm).1
      have hA := runA_lemA_i P win usb sreq isArm edge R hR y c K (fun s hs => hnd s (by omega))
      rw [hc0] at hA
      have hm := hM c (by omega)
      have hs := hnD c (by omega) (fun i hi => hwait i (by omega))
      omega
    | idle =>
      have hA := runA_lemA_i P win usb sreq isArm edge R hR y (c + 1) K (fun s hs => by
        have := hnd (s + 1) (by omega)
        rwa [show c + (s + 1) = c + 1 + s by omega] at this)
      rw [hst] at hA
      have hm := hM (c + 1) (by omega)
      have hs := hnD (c + 1) (by omega) (fun i hi => by
        have := hwait (i + 1) (by omega)
        rwa [show c + (i + 1) = c + 1 + i by omega] at this)
      omega
    | wb =>
      have hA := runA_lemA_i P win usb sreq isArm edge R hR y (c + 1) K (fun s hs => by
        have := hnd (s + 1) (by omega)
        rwa [show c + (s + 1) = c + 1 + s by omega] at this)
      rw [hst] at hA
      have hm := hM (c + 1) (by omega)
      have hs := hnD (c + 1) (by omega) (fun i hi => by
        have := hwait (i + 1) (by omega)
        rwa [show c + (i + 1) = c + 1 + i by omega] at this)
      omega

theorem dec_spanAR_i (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (K m G : Lane → Nat) (Rr : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (y z : Lane) (hG : ∀ n, IsWB z (R n).X.x.e → K y + Rr z n ≤ G z) (c t : Nat)
    (hct : c + K y ≤ t)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2) :
    cntA (fun A => decide (DecA win z A)) R c (K y) ≤ m z := by
  rcases Nat.lt_or_ge (cntA (fun A => decide (DecA win z A)) R c (K y)) (m z + 1) with hlt | hge
  · omega
  · exfalso
    obtain ⟨i, hi, hci, hdi⟩ := cntA_reach (fun A => decide (DecA win z A)) R c (K y) 0 (by omega)
    obtain ⟨j, hj, hcj, hdj⟩ :=
      cntA_reach (fun A => decide (DecA win z A)) R c (K y) (m z) (by omega)
    have hdi' : DecA win z (R (c + i)) := of_decide_eq_true hdi
    have hdj' : DecA win z (R (c + j)) := of_decide_eq_true hdj
    have hm := hm1 z
    have hij : i < j := by
      rcases Nat.lt_or_ge i j with h' | h'
      · exact h'
      · have := cntA_mono (fun A => decide (DecA win z A)) R c j i h'
        omega
    have h3 := runA_dec_sep_i P win usb sreq isArm edge R hR z (c + i) (c + j) (by omega) hdi' hdj'
    have hsplit := cntA_add (fun A => decide (DecA win z A)) R c i (j - i)
    rw [show i + (j - i) = j by omega] at hsplit
    have hsplit2 := cntA_add (fun A => decide (DecA win z A)) R (c + i) (j - i - 2) 2
    rw [show j - i - 2 + 2 = j - i by omega] at hsplit2
    have hlast : cntA (fun A => decide (DecA win z A)) R (c + i + (j - i - 2)) 2 = 0 :=
      cntA_zero_of (fun A => decide (DecA win z A)) R _ 2 (fun s hs => by
        cases hq : decide (DecA win z (R (c + i + (j - i - 2) + s))) with
        | false => exact hq
        | true =>
          exfalso
          have := runA_dec_sep_i P win usb sreq isArm edge R hR z (c + i + (j - i - 2) + s) (c + j)
            (by omega) (of_decide_eq_true hq) hdj'
          omega)
    have hshift := cntA_wb_shiftA_i P win usb sreq isArm edge R hR z (j - i - 2) (c + i)
    have hlz := (hwin _ z (winA_some win _ _ z hdi'.2.1)).1
    have hwbi := (runA_dec_wb_i P win usb sreq isArm edge R hR z (c + i) hdi').2
    have hsp := hspan z (c + i + 2) (j - i - 2) hwbi (by omega)
      (fun x hx1 hx2 hxw => IH x (by omega) z hlz hxw)
    rw [show c + i + 2 + (j - i - 2) = c + j by omega] at hsp
    have hr := IH (c + i + 2) (by omega) z hlz hwbi
    have hg := hG (c + i + 2) hwbi
    have hrdy := runA_rel_le_dec_i P win usb sreq isArm edge R hR hwin h0reb z (c + j) hdj'
    have hni := runA_now_i P win usb sreq isArm edge R hR (c + i + 2)
    have hnj := runA_now_i P win usb sreq isArm edge R hR (c + j)
    omega

theorem decOther_spanAR_i (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (K m G : Lane → Nat) (Rr : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (y : Lane) (hG : ∀ z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G z) (c t : Nat)
    (hct : c + K y ≤ t)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2) :
    cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y)
      ≤ m L0 + m L1 + m L2 + m L3 + m L4 - m y := by
  have hz : ∀ z, z ≠ y → cntA (fun A => decide (DecA win z A)) R c (K y) ≤ m z :=
    fun z hzy => dec_spanAR_i P win usb sreq isArm edge R hR hwin h0reb K m G Rr hm1 hspan y z
      (fun n hn => hG z n hzy hn) c t hct IH
  have hs := cntA_decOther_split win R y c (K y)
  have ha := cntA_decAny_split win R c (K y)
  rcases lane_cases y with rfl | rfl | rfl | rfl | rfl
  · have a := hz L1 (by decide); have b := hz L2 (by decide)
    have c' := hz L3 (by decide); have d := hz L4 (by decide); omega
  · have a := hz L0 (by decide); have b := hz L2 (by decide)
    have c' := hz L3 (by decide); have d := hz L4 (by decide); omega
  · have a := hz L0 (by decide); have b := hz L1 (by decide)
    have c' := hz L3 (by decide); have d := hz L4 (by decide); omega
  · have a := hz L0 (by decide); have b := hz L1 (by decide)
    have c' := hz L2 (by decide); have d := hz L4 (by decide); omega
  · have a := hz L0 (by decide); have b := hz L1 (by decide)
    have c' := hz L2 (by decide); have d := hz L3 (by decide); omega

theorem wb_stepAU_iL (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (y : Lane) (hy : P.live y = true)
    (hm1 : ∀ z, 1 ≤ m y z)
    (hlat : ∀ n, (R n).hit y = false → ¬IsWB y (R n).X.x.e → lat y (n + 1) = lat y n)
    (hRr : ∀ t, IsWB y (R t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ f t, (R f).tmo win y = true → f < t → IsWB y (R t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (R j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hheadL : ∀ n, n < t → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (hwsL : ∀ n, n < t → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true → win (R n).X.x.e ≠ none)
    (hwb : IsWB y (R t).X.x.e)
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickOU win y) R c (K y) ≤ S y) :
    (R t).X.x.e.now ≤ (R t).X.rel y + Rr y t + 2 := by
  have h0m : ∀ y, ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y) := fun _ h => h.1 h0
  have hKt := hRr t hwb
  -- hfree (1c), from the release-after-writeback of each earlier writeback
  have hrelG := hrelAL_of_gap_i P win usb sreq isArm edge R hR y (fun w => Rr y w + 2) (fun x hx => by
      rcases hgap x hx with h | h
      · left; dsimp only; omega
      · right; exact h)
  have hfreeG := hfree_runAL_i P win usb sreq isArm edge R hR y (fun w => Rr y w + 2) t hwb hrelG
    (fun w hw hwbw => by have := IH w hw y hy hwbw; dsimp only; omega)
  -- hM by the span rule
  have hMG : ∀ c, c + K y + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y)
        ≤ m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y := fun c hc =>
    decOther_spanAR_i P win usb sreq isArm edge R hR hwin h0reb K (m y) (G y) Rr hm1 hspan
      y hG c t (by omega) IH
  -- hS: other lanes' picks while y is armed (hD); none while y is unarmed
  have hSG : ∀ c, c + K y + 2 ≤ t →
      (∀ i, i < K y → WaitE win y (R (c + i)) ∧
        (R (c + i)).X.rel y + lat y (c + i) ≤ (R (c + i)).X.x.e.now) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c (K y) ≤ S y := by
    intro c hc hw
    have h1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y)
      (pickOU win y) R c (K y)
      (fun s hs hq => noDec_pickOUL win y (R (c + s)) (hw s hs).1
        (fun hst => hwsL (c + s) (by omega) hst (hw s hs).1
          (hheadL (c + s) (by omega) hst (hw s hs).1 (Or.inr (hw s hs).2))) hb hq)
    have h2 := hDt c hc
    omega
  have hSA : ∀ c, c + K y + 2 ≤ t →
      (∀ i, i < K y → WaitA win y (R (c + i)) ∧
        (R (c + i)).X.rel y + lat y (c + i) ≤ (R (c + i)).X.x.e.now) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e) R c (K y) ≤ S y := by
    intro c hc hw
    have hwe : ∀ i, i < K y → WaitE win y (R (c + i)) ∧
        (R (c + i)).X.rel y + lat y (c + i) ≤ (R (c + i)).X.x.e.now := by
      intro i hi
      obtain ⟨⟨ha, hr, hd⟩, hl⟩ := hw i hi
      exact ⟨⟨hr, hd, by simp [EngBA.hit, ha]⟩, hl⟩
    have h1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e)
      (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c (K y)
      (fun s hs hq => by
        have ht := (unarmed_ends win (R (c + s)) y (hw s hs).1.1).1
        show (noDecB (winA win (R (c + s)).armed) (R (c + s)).X.x.e
          && !(R (c + s)).tmo win y) = true
        rw [ht]
        simpa using hq)
    have h2 := hSG c hc hwe
    omega
  -- the window path from a restart `a + 1` (unarmed from there to `t`, released at its start)
  have hwin_from : ∀ a, a < t → ¬((R (a + 1)).X.x.e.st ≠ .idle ∧ (R (a + 1)).X.x.e.cur = y) →
      (R (a + 1)).X.x.e.now ≤ (R (a + 1)).X.rel y →
      (∀ n, a < n → n < t → (R n).armed y = false) →
      (R t).X.x.e.now ≤ (R t).X.rel y + lat y t + K y + 1 := by
    intro a hat hst h0r hafter
    obtain ⟨t', rfl⟩ : ∃ t', t = a + 1 + t' := ⟨t - (a + 1), by omega⟩
    have hbd := wb_bound_relAL_i P win usb sreq isArm edge (fun n => R (a + 1 + n))
      (isRunA_shift_i P win usb sreq isArm edge R hR (a + 1)) y
      hst h0r
      (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) (S y) (K y) hK
      (fun n => lat y (a + 1 + n)) t' hwb
      (fun n hn => hafter (a + 1 + n) (by omega) (by omega))
      (fun n hn hw => by
        show lat y (a + 1 + (n + 1)) = lat y (a + 1 + n)
        rw [show a + 1 + (n + 1) = a + 1 + n + 1 by omega]
        exact hlat _ (by simp [EngBA.hit, hafter (a + 1 + n) (by omega) (by omega)]) hw)
      (fun w hw hx => hfreeG (a + 1 + w) (by omega) hx)
      (fun c hc => by
        rw [cntA_shift _ R (a + 1) c (K y)]
        exact hMG (a + 1 + c) (by omega))
      (fun c hc hw => by
        rw [cntA_shift _ R (a + 1) c (K y)]
        exact hSA (a + 1 + c) (by omega) (fun i hi => by
          have e : a + 1 + c + i = a + 1 + (c + i) := by omega
          rw [e]
          exact hw i hi))
    try dsimp only at hbd
    exact hbd
  -- the decision two cycles back
  obtain ⟨D, hD2, hdec⟩ := runA_wb_back2_i P win usb sreq isArm edge R hR y (h0m y) t hwb
  have haD : (R D).armed y = false := winA_unarmed win _ _ y hdec.2.1
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have haD1 : (R (D + 1)).armed y = false :=
    runA_armed_succ_false_i P win usb sreq isArm edge R hR y D haD
      (arms_false_of_st P isArm _ y (by rw [hidle]; decide))
  rcases last_armedA R y t with hnone | ⟨a, hat, haa, hafter⟩
  · -- no arming before t: from the start
    have hbd := wb_bound_relAL_i P win usb sreq isArm edge R hR y (h0m y) (h0rel y)
      (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) (S y) (K y) hK (lat y) t hwb hnone
      (fun n hn hw => hlat n (by simp [EngBA.hit, hnone n hn]) hw) hfreeG
      hMG hSA
    omega
  · have haD' : a < D := by
      rcases Nat.lt_or_ge a D with h | h
      · exact h
      · exfalso
        rcases (show a = D ∨ a = D + 1 by omega) with rfl | rfl
        · rw [haD] at haa; cases haa
        · rw [haD1] at haa; cases haa
    have ha1 : (R (a + 1)).armed y = false := hafter (a + 1) (by omega) (by omega)
    have hend : (R a).ends win y = true := by
      cases he : (R a).ends win y with
      | true => rfl
      | false =>
        exfalso
        have h1 := ha1
        rw [runA_armed_succ_i P win usb sreq isArm edge R hR, he, haa] at h1
        cases hm : (R a).arms P isArm y <;> simp [hm] at h1
    cases hh : (R a).hit y with
    | true =>
      -- the edge: released at now + 1, unarmed after
      have h0r : (R (a + 1)).X.x.e.now ≤ (R (a + 1)).X.rel y := by
        have := runA_rel_hit_i P win usb sreq isArm edge R hR y a hh
        have := runA_now_i P win usb sreq isArm edge R hR (a + 1)
        have := runA_now_i P win usb sreq isArm edge R hR a
        omega
      have hbd := hwin_from a (by omega) (runA_notmid_i P win usb sreq isArm edge R hR h0 y a haa) h0r (fun n h1 h2 => hafter n h1 h2)
      omega
    | false =>
      have htm : (R a).tmo win y = true := by
        unfold EngBA.ends at hend
        rw [hh] at hend
        simpa using hend
      rcases Nat.eq_zero_or_pos
          (cntA (fun A => decide (IsWB y A.X.x.e)) R (a + 1) (t - (a + 1))) with hz | hpos
      rotate_left
      · -- a writeback since the timeout: the window path restarts after it
        obtain ⟨s, hs, _, hqs⟩ := cntA_reach (fun A => decide (IsWB y A.X.x.e)) R (a + 1)
          (t - (a + 1)) 0 hpos
        have hww : IsWB y (R (a + 1 + s)).X.x.e := of_decide_eq_true hqs
        generalize hw : a + 1 + s = w at hww
        have haw : a < w := by omega
        have hwt : w < t := by omega
        have hst : (R (w + 1)).X.x.e.st = .idle :=
          (runA_st_i P win usb sreq isArm edge R hR w).1.trans (stA_wb_idle P _ _ hww.1)
        have h0r : (R (w + 1)).X.x.e.now ≤ (R (w + 1)).X.rel y := by
          have h1 := hrelG w t hwt hww hwb
            (fun j h1 h2 => by simp [EngBA.hit, hafter j (by omega) h2])
            (by have := IH w hwt y hy hww; dsimp only; omega)
          have := runA_now_i P win usb sreq isArm edge R hR (w + 1)
          have := runA_now_i P win usb sreq isArm edge R hR w
          omega
        have hbd := hwin_from w hwt (fun h => h.1 hst) h0r (fun n h1 h2 => hafter n (by omega) h2)
        omega
      · -- the first writeback after the timeout: from the cycle after the arming writeback
        have hnoW : ∀ j, a < j → j < t → ¬IsWB y (R j).X.x.e := fun j h1 h2 hj => by
          have := cntA_pos_at (fun A => decide (IsWB y A.X.x.e)) R (a + 1) (j - (a + 1))
            (t - (a + 1)) (by omega) (by
              rw [show a + 1 + (j - (a + 1)) = j by omega]
              exact decide_eq_true hj)
          omega
        have hT := hRrT a t htm hat hwb hnoW
        obtain ⟨b, hba, hbu, hbarm⟩ := last_unarmedA R y (h0a y) a haa
        have hab : (R b).arms P isArm y = true := by
          have h1 := hbarm (b + 1) (by omega) (by omega)
          rw [runA_armed_succ_i P win usb sreq isArm edge R hR, hbu] at h1
          cases hm : (R b).arms P isArm y with
          | true => rfl
          | false =>
            exfalso
            rw [hm] at h1
            cases he : (R b).ends win y <;> simp [he] at h1
        have hwbb : IsWB y (R b).X.x.e := arms_wbA P isArm _ y hab
        obtain ⟨f, rfl⟩ : ∃ f, a = b + 1 + f := ⟨a - (b + 1), by omega⟩
        obtain ⟨t', rfl⟩ : ∃ t', t = b + 1 + t' := ⟨t - (b + 1), by omega⟩
        have hq' : ∀ n, n < f → (R (b + 1 + n)).hit y = false ∧
            (R (b + 1 + n)).tmo win y = false := fun n hn =>
          runA_ends_false_i P win usb sreq isArm edge R hR y (b + 1 + n)
            (hbarm (b + 1 + n + 1) (by omega) (by omega))
        have h0s : (R (b + 1)).X.x.e.st = .idle :=
          (runA_st_i P win usb sreq isArm edge R hR b).1.trans (stA_wb_idle P _ _ hwbb.1)
        -- released no earlier than b + 1: the ARM timed out, so its gap is the first case
        have h0r : (R (b + 1)).X.x.e.now ≤ (R (b + 1)).X.rel y := by
          have hIb := IH b (by omega) y hy hwbb
          have ht0 := tmo_of_wb win (R b) y hwbb.1
          have he0 := (unarmed_ends win (R b) y hbu).2
          have hw := runI_rel_wb P win usb sreq isArm edge R hR b y hwbb ht0 he0
          have hr := rel_eq (R b).X y
          have hn1 := runA_now_i P win usb sreq isArm edge R hR (b + 1)
          have hn0 := runA_now_i P win usb sreq isArm edge R hR b
          rcases hgap b hwbb with hg | ⟨_, hnt⟩
          · omega
          · exfalso
            have hx := hnt (b + 1 + f) (by omega) (fun i h1 h2 => by
              rcases Nat.lt_or_ge b i with hbi | hbi
              · rcases Nat.lt_or_ge i (b + 1 + f) with hif | hif
                · obtain ⟨n, rfl⟩ : ∃ n, i = b + 1 + n := ⟨i - (b + 1), by omega⟩
                  exact (hq' n (by omega)).1
                · rw [show i = b + 1 + f by omega]; exact hh
              · rw [show i = b by omega]
                simp [EngBA.hit, hbu])
            rw [htm] at hx
            cases hx
        have hbd := wb_bound_tmoAL_i P win usb sreq isArm edge (fun n => R (b + 1 + n))
          (isRunA_shift_i P win usb sreq isArm edge R hR (b + 1)) y
          (fun h => h.1 h0s) h0r
          (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) (S y) (K y) hK
          (fun n => lat y (b + 1 + n))
          f t' hwb
          (fun n hn => hbarm (b + 1 + n) (by omega) (by omega))
          hq' htm
          (fun n h1 h2 => hafter (b + 1 + n) (by omega) (by omega))
          (fun n hn hh' hw => by
            show lat y (b + 1 + (n + 1)) = lat y (b + 1 + n)
            rw [show b + 1 + (n + 1) = b + 1 + n + 1 by omega]
            exact hlat _ hh' hw)
          (fun w hw hx => hfreeG (b + 1 + w) (by omega) hx)
          (fun c hc => by
            rw [cntA_shift _ R (b + 1) c (K y)]
            exact hMG (b + 1 + c) (by omega))
          (fun c hc hw => by
            rw [cntA_shift _ R (b + 1) c (K y)]
            exact hSG (b + 1 + c) (by omega) (fun i hi => by
              have e : b + 1 + c + i = b + 1 + (c + i) := by omega
              rw [e]
              exact hw i hi))
        try dsimp only at hbd
        omega

/-- **PROGRESS, the counting core (12-25, for FLAG_WAIT's acks).** `y` unarmed and late
(`rel + Lf ≤ now`) on the `K` cycles from `c`, with the other lanes' decisions (`hM`) and the
no-decision cycles while `y` waits (`hS`) inside the budget `3 M + S + 3 ≤ K`: `y` is decided on
one of those cycles. The closure (`wb_stepAU_iL`) bounds writebacks that happen; this says one
happens. Same counting (`runA_lemA_i`) as `wb_bound_relAL_i`'s contradiction. -/
theorem dec_within_KAL_i (y : Lane) (M S K : Nat) (hK : 3 * M + S + 3 ≤ K) (Lf : Nat → Nat)
    (c : Nat)
    (hun : ∀ i, i < K → (R (c + i)).armed y = false)
    (hlate : ∀ i, i < K → (R (c + i)).X.rel y + Lf (c + i) ≤ (R (c + i)).X.x.e.now)
    (hM : cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c K ≤ M)
    (hS : (∀ i, i < K → WaitA win y (R (c + i)) ∧
        (R (c + i)).X.rel y + Lf (c + i) ≤ (R (c + i)).X.x.e.now) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e) R c K ≤ S) :
    ∃ s, s < K ∧ DecA win y (R (c + s)) := by
  rcases bounded_dec (fun s => DecA win y (R (c + s))) (K - 1) with ⟨s, hs, hd⟩ | hno
  · exact ⟨s, by omega, hd⟩
  · exfalso
    have hnd : ∀ s, s < K → ¬DecA win y (R (c + s)) := fun s hs => hno s (by omega)
    have hA := runA_lemA_i P win usb sreq isArm edge R hR y c K hnd
    have hs := hS (fun i hi => ⟨⟨hun i hi, by have := hlate i hi; omega, hnd i hi⟩, hlate i hi⟩)
    have h2 := ph_le (R c).X.x.e.st
    omega

/-- **PROGRESS: the writeback lands within `K + 2`** (`dec_within_KAL_i`, the decision's writeback
two cycles on). -/
theorem wb_within_KAL_i (y : Lane) (M S K : Nat) (hK : 3 * M + S + 3 ≤ K) (Lf : Nat → Nat)
    (c : Nat)
    (hun : ∀ i, i < K → (R (c + i)).armed y = false)
    (hlate : ∀ i, i < K → (R (c + i)).X.rel y + Lf (c + i) ≤ (R (c + i)).X.x.e.now)
    (hM : cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c K ≤ M)
    (hS : (∀ i, i < K → WaitA win y (R (c + i)) ∧
        (R (c + i)).X.rel y + Lf (c + i) ≤ (R (c + i)).X.x.e.now) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e) R c K ≤ S) :
    ∃ s, s < K ∧ IsWB y (R (c + s + 2)).X.x.e := by
  obtain ⟨s, hs, hd⟩ := dec_within_KAL_i P win usb sreq isArm edge R hR y M S K hK Lf c hun hlate
    hM hS
  exact ⟨s, hs, (runA_dec_wb_i P win usb sreq isArm edge R hR y (c + s) hd).2⟩

/-- **PROGRESS IN THE CLOSURE'S TERMS** (12-25): a live lane `y`, unarmed and late on the `K y`
cycles from `c`, with a valid head whenever it waits late (`hheadL`) and a scheduler that names a
lane whenever `y` waits ready (`hwsL`: on the RTL, `ready` includes `fl_ok` -- "unblocked"), is
written back at some `c + s + 2`, `s < K y`. Premises as `wb_stepAU_iL`'s, read before `t` only
(`c + K y + 2 ≤ t`): the other lanes' decisions by the span rule under the prefix bounds `IH`, the
picks while `y` waits by `hDt`. -/
theorem wb_progress_iL (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hb : BPrimeWin win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (y : Lane) (hm1 : ∀ z, 1 ≤ m y z)
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hheadL : ∀ n, n < t → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (hwsL : ∀ n, n < t → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true → win (R n).X.x.e ≠ none)
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickOU win y) R c (K y) ≤ S y)
    (c : Nat) (hct : c + K y + 2 ≤ t)
    (hun : ∀ i, i < K y → (R (c + i)).armed y = false)
    (hlate : ∀ i, i < K y → (R (c + i)).X.rel y + lat y (c + i) ≤ (R (c + i)).X.x.e.now) :
    ∃ s, s < K y ∧ IsWB y (R (c + s + 2)).X.x.e := by
  refine wb_within_KAL_i P win usb sreq isArm edge R hR y
    (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) (S y) (K y) hK (lat y) c hun hlate
    (decOther_spanAR_i P win usb sreq isArm edge R hR hwin h0reb K (m y) (G y) Rr hm1 hspan y hG c
      t (by omega) IH) (fun hw => ?_)
  have hwe : ∀ i, i < K y → WaitE win y (R (c + i)) ∧
      (R (c + i)).X.rel y + lat y (c + i) ≤ (R (c + i)).X.x.e.now := by
    intro i hi
    obtain ⟨⟨ha, hr, hd⟩, hl⟩ := hw i hi
    exact ⟨⟨hr, hd, by simp [EngBA.hit, ha]⟩, hl⟩
  have h1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e)
    (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c (K y)
    (fun s hs hq => by
      have ht := (unarmed_ends win (R (c + s)) y (hw s hs).1.1).1
      show (noDecB (winA win (R (c + s)).armed) (R (c + s)).X.x.e
        && !(R (c + s)).tmo win y) = true
      rw [ht]
      simpa using hq)
  have h2 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y)
    (pickOU win y) R c (K y)
    (fun s hs hq => noDec_pickOUL win y (R (c + s)) (hwe s hs).1
      (fun hst => hwsL (c + s) (by omega) hst (hwe s hs).1
        (hheadL (c + s) (by omega) hst (hwe s hs).1 (Or.inr (hwe s hs).2))) hb hq)
  have h3 := hDt c hct
  omega

theorem wb_stepAU_i (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (y : Lane) (hy : P.live y = true)
    (hm1 : ∀ z, 1 ≤ m y z)
    (hlat : ∀ n, (R n).hit y = false → ¬IsWB y (R n).X.x.e → lat y (n + 1) = lat y n)
    (hRr : ∀ t, IsWB y (R t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ f t, (R f).tmo win y = true → f < t → IsWB y (R t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (R j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hheadL : ∀ n, n < t → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (hwb : IsWB y (R t).X.x.e)
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickOU win y) R c (K y) ≤ S y) :
    (R t).X.x.e.now ≤ (R t).X.rel y + Rr y t + 2 :=
  wb_stepAU_iL P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb K S m G lat Rr y hy hm1 hlat
    hRr hRrT hgap hspan hG hK t IH hheadL
    (fun n _ hst hwt hv => namesReady_at P win y (R n) hy hws hwt hst hv) hwb hDt

theorem pick_boundAU_iL (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (z : Lane) (hm1 : ∀ l, 1 ≤ m z l)
    (hgap : ∀ x, IsWB z (R x).X.x.e →
      Rr z x + 3 + (if (R x).X.reb z = true then 1 else 0) ≤ P.dly z + P.ext (R x).X.x.e.now z ∨
      ((R x).arms P isArm z = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit z = false) → (R j).tmo win z = false))
    (hspan : ∀ l x1 n, IsWB l (R x1).X.x.e →
      cntA (fun A => decide (IsWB l A.X.x.e)) R x1 n = m z l →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB l (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel l + Rr l x + 2) →
      (R x1).X.rel l + G z l ≤ (R (x1 + n)).X.rel l)
    (hG : ∀ l n, l ≠ z → IsWB l (R n).X.x.e → K z + Rr l n ≤ G z l)
    (hK : 3 * (m z L0 + m z L1 + m z L2 + m z L3 + m z L4 - m z z) + S z + 3 ≤ K z)
    (p : Nat)
    (IH : ∀ t', t' < p → ∀ l, P.live l = true → IsWB l (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel l + Rr l t' + 2)
    (hheadL : ∀ n, n < p → (R n).X.x.e.st = .idle → WaitE win z (R n) →
      ((R n).armed z = true ∨ (R n).X.rel z + lat z n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid z = true)
    (hwsL : ∀ n, n < p → P.live z = true → (R n).X.x.e.st = .idle → WaitE win z (R n) →
      (R n).X.x.e.headValid z = true → win (R n).X.x.e ≠ none)
    (hDp : ∀ c, c + K z ≤ p → cntA (pickOU win z) R c (K z) ≤ S z)
    (htm : (R p).tmo win z = true) : (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z := by
  have htm' := htm
  unfold EngBA.tmo at htm'
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htm'
  obtain ⟨⟨⟨⟨harm, _⟩, hst⟩, hw⟩, hnh⟩ := htm'
  have hlz := (hwin _ z hw).1
  rcases Nat.lt_or_ge ((R p).X.x.e.now + 1) ((R p).X.x.e.ts z + K z + 1) with hlt | hge
  · omega
  exfalso
  obtain ⟨x, hxp, harms, -, hpers⟩ :=
    armed_originA_i P win usb sreq isArm edge R hR z (h0a z) p harm
  have hwbx : IsWB z (R x).X.x.e := arms_wbA P isArm _ z harms
  have hux : (R x).armed z = false := runA_armed_wb_i P win usb sreq isArm edge R hR h0 z x hwbx
  have hend : ∀ n, x < n → n < p → (R n).ends win z = false := fun n h1 h2 => by
    have := runA_ends_false_i P win usb sreq isArm edge R hR z n (hpers (n + 1) (by omega) (by omega))
    unfold EngBA.ends
    rw [this.1, this.2]
    rfl
  have hconst := runA_ts_armed_i P win usb sreq isArm edge R hR h0 z x p hxp hpers hend
    (p - (x + 1)) (by omega)
  rw [show x + 1 + (p - (x + 1)) = p by omega] at hconst
  have ht0 := tmo_of_wb win (R x) z hwbx.1
  have he0 := (unarmed_ends win (R x) z hux).2
  have hts1 := (runI_ts_reb_q P win usb sreq isArm edge R hR x z ht0 he0).1
  unfold tsNext at hts1
  rw [if_pos ⟨hwbx.1, hwbx.2.symm⟩] at hts1
  have hIx := IH x hxp z hlz hwbx
  have hr := rel_eq (R x).X z
  have hnx := runA_now_i P win usb sreq isArm edge R hR x
  have hnp := runA_now_i P win usb sreq isArm edge R hR p
  rcases hgap x hwbx with hg | ⟨_, hnt⟩
  · -- the window [c, p): z released, armed, masked throughout
    obtain ⟨c, rfl⟩ : ∃ c, p = c + K z := ⟨p - K z, by omega⟩
    have hcx : x + 1 ≤ c := by omega
    have hnd : ∀ s, s < K z → ¬DecA win z (R (c + s)) := fun s hs hd => by
      have := winA_unarmed win _ _ z hd.2.1
      rw [hpers (c + s) (by omega) (by omega)] at this
      cases this
    have hA := runA_lemA_i P win usb sreq isArm edge R hR z c (K z) hnd
    rw [hst] at hA
    have hph0 : ph DState.idle = 0 := rfl
    have hM := decOther_spanAR_i P win usb sreq isArm edge R hR hwin h0reb K (m z) (G z) Rr hm1
      hspan z hG c (c + K z) (Nat.le_refl _) IH
    have hS1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e) (pickOU win z) R c (K z)
      (fun s hs hq => by
        have hn := hend (c + s) (by omega) (by omega)
        have hn' := hn
        unfold EngBA.ends at hn'
        simp only [Bool.or_eq_false_iff] at hn'
        have hts_s : (R (c + s)).X.x.e.ts z ≤ (R (c + s)).X.x.e.now := by
          have e1 := runA_ts_armed_i P win usb sreq isArm edge R hR h0 z x (c + K z) hxp hpers hend
            (c + s - (x + 1)) (by omega)
          rw [show x + 1 + (c + s - (x + 1)) = c + s by omega] at e1
          have e2 := runA_now_i P win usb sreq isArm edge R hR (c + s)
          omega
        have hwt : WaitE win z (R (c + s)) :=
          ⟨rel_le_now _ z (runA_reb_lt_i P win usb sreq isArm edge R hR h0reb (c + s) z) hts_s,
            hnd s hs, hn'.1⟩
        refine noDec_pickOUL win z (R (c + s)) hwt
          (fun hst => hwsL (c + s) (by omega) hlz hst hwt (hheadL (c + s) (by omega) hst hwt
            (Or.inl (hpers (c + s) (by omega) (by omega))))) hb ?_
        · show (noDecB (winA win (R (c + s)).armed) (R (c + s)).X.x.e
            && !(R (c + s)).tmo win z) = true
          rw [hn'.2]
          simpa using hq)
    have hS2 := hDp c (Nat.le_refl _)
    have h2 := ph_le (R c).X.x.e.st
    have hk := hK
    omega
  · have hx := hnt p hxp (fun i h1 h2 => by
      rcases Nat.lt_or_ge x i with hxi | hxi
      · rcases Nat.lt_or_ge i p with hip | hip
        · have := hend i hxi hip
          unfold EngBA.ends at this
          simp only [Bool.or_eq_false_iff] at this
          exact this.1
        · rw [show i = p by omega]; exact hnh
      · rw [show i = x by omega]
        simp [EngBA.hit, hux])
    rw [htm] at hx
    cases hx

theorem pick_boundAU_i (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (z : Lane) (hm1 : ∀ l, 1 ≤ m z l)
    (hgap : ∀ x, IsWB z (R x).X.x.e →
      Rr z x + 3 + (if (R x).X.reb z = true then 1 else 0) ≤ P.dly z + P.ext (R x).X.x.e.now z ∨
      ((R x).arms P isArm z = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit z = false) → (R j).tmo win z = false))
    (hspan : ∀ l x1 n, IsWB l (R x1).X.x.e →
      cntA (fun A => decide (IsWB l A.X.x.e)) R x1 n = m z l →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB l (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel l + Rr l x + 2) →
      (R x1).X.rel l + G z l ≤ (R (x1 + n)).X.rel l)
    (hG : ∀ l n, l ≠ z → IsWB l (R n).X.x.e → K z + Rr l n ≤ G z l)
    (hK : 3 * (m z L0 + m z L1 + m z L2 + m z L3 + m z L4 - m z z) + S z + 3 ≤ K z)
    (p : Nat)
    (IH : ∀ t', t' < p → ∀ l, P.live l = true → IsWB l (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel l + Rr l t' + 2)
    (hheadL : ∀ n, n < p → (R n).X.x.e.st = .idle → WaitE win z (R n) →
      ((R n).armed z = true ∨ (R n).X.rel z + lat z n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid z = true)
    (hDp : ∀ c, c + K z ≤ p → cntA (pickOU win z) R c (K z) ≤ S z)
    (htm : (R p).tmo win z = true) : (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z :=
  pick_boundAU_iL P win usb sreq isArm edge R hR h0 h0a h0reb hwin hb K S m G lat Rr z hm1 hgap hspan
    hG hK p IH hheadL (fun n _ hy hst hwt hv => namesReady_at P win z (R n) hy hws hwt hst hv) hDp htm

theorem wb_stepAR_nk_i (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, (R n).hit y = false → ¬IsWB y (R n).X.x.e → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (R t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (R f).tmo win y = true → f < t → IsWB y (R t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (R j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hheadL : ∀ y n, n < t → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (y : Lane) (hy : P.live y = true) (hwb : IsWB y (R t).X.x.e)
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickOU win y) R c (K y) ≤ S y) :
    (R t).X.x.e.now ≤ (R t).X.rel y + Rr y t + 2 :=
  wb_stepAU_i P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb hws K S m G lat Rr y hy (hm1 y)
    (hlat y) (hRr y) (hRrT y) (hgap y) (hspan y) (hG y) (hK y) t IH
    (fun n hn => hheadL y n hn hy) hwb hDt

theorem wb_stepAR_nk_iL (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, (R n).hit y = false → ¬IsWB y (R n).X.x.e → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (R t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (R f).tmo win y = true → f < t → IsWB y (R t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (R j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hheadL : ∀ y n, n < t → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (y : Lane) (hy : P.live y = true) (hwb : IsWB y (R t).X.x.e)
    (hwsL : ∀ y n, n < t → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true → win (R n).X.x.e ≠ none)
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickOU win y) R c (K y) ≤ S y) :
    (R t).X.x.e.now ≤ (R t).X.rel y + Rr y t + 2 :=
  wb_stepAU_iL P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb K S m G lat Rr y hy (hm1 y)
    (hlat y) (hRr y) (hRrT y) (hgap y) (hspan y) (hG y) (hK y) t IH
    (fun n hn => hheadL y n hn hy) (fun n hn => hwsL y n hn hy) hwb hDt

theorem pick_boundAR_nk_i (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (z : Lane) (p : Nat)
    (IH : ∀ t', t' < p → ∀ l, P.live l = true → IsWB l (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel l + Rr l t' + 2)
    (hheadL : ∀ y n, n < p → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (hDp : ∀ c, c + K z ≤ p → cntA (pickOU win z) R c (K z) ≤ S z)
    (htm : (R p).tmo win z = true) : (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z := by
  have htm' := htm
  unfold EngBA.tmo at htm'
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htm'
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hwz⟩, _⟩ := htm'
  have hlz := (hwin _ z hwz).1
  exact pick_boundAU_i P win usb sreq isArm edge R hR h0 h0a h0reb hwin hb hws K S m G lat Rr z (hm1 z)
    (hgap z) (hspan z) (hG z) (hK z) p IH (fun n hn => hheadL z n hn hlz) hDp htm

theorem pick_boundAR_nk_iL (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (z : Lane) (p : Nat)
    (IH : ∀ t', t' < p → ∀ l, P.live l = true → IsWB l (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel l + Rr l t' + 2)
    (hheadL : ∀ y n, n < p → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (hDp : ∀ c, c + K z ≤ p → cntA (pickOU win z) R c (K z) ≤ S z)
    (hwsL : ∀ y n, n < p → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true → win (R n).X.x.e ≠ none)
    (htm : (R p).tmo win z = true) : (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z := by
  have htm' := htm
  unfold EngBA.tmo at htm'
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htm'
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hwz⟩, _⟩ := htm'
  have hlz := (hwin _ z hwz).1
  exact pick_boundAU_iL P win usb sreq isArm edge R hR h0 h0a h0reb hwin hb K S m G lat Rr z (hm1 z)
    (hgap z) (hspan z) (hG z) (hK z) p IH (fun n hn => hheadL z n hn hlz) (fun n hn => hwsL z n hn) hDp htm

theorem pickZ_spaceA_t_i (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (R n).armed z = true → notmo (R n) z = true →
      (R n).X.x.e.now < (R n).X.x.e.ts z)
    (K nD GD : Lane → Nat)
    (hspanD : ∀ z p1 n, (R p1).endsT win notmo z = true →
      nD z ≤ cntA (fun A => A.endsT win notmo z) R p1 n →
      (R (p1 + n)).endsT win notmo z = true →
      (R (p1 + 1)).X.rel z + GD z ≤ (R (p1 + n)).X.x.e.ts z)
    (z : Lane) (W c : Nat) (hGD : W + K z ≤ GD z + 1)
    (IHp : ∀ p, p < c + W → (R p).tmo win z = true →
      (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z) :
    cntA (pickZ win z) R c W ≤ nD z := by
  have hT : ∀ s, pickZ win z (R s) = true → (R s).endsT win notmo z = true := fun s hs =>
    pickZ_endsT P win hwin notmo z (R s) (hut s z) hs
  rcases Nat.lt_or_ge (cntA (pickZ win z) R c W) (nD z + 1) with hlt | hge
  · omega
  · exfalso
    obtain ⟨i, hi, hci, hpi⟩ := cntA_reach (pickZ win z) R c W 0 (by omega)
    obtain ⟨j, hj, hcj, hpj⟩ := cntA_reach (pickZ win z) R c W (nD z) (by omega)
    have hij : i ≤ j := by
      rcases Nat.lt_or_ge j i with h' | h'
      · have h1 := cntA_mono (pickZ win z) R c (j + 1) i h'
        have h2 := cntA_succ (pickZ win z) R c j
        rw [if_pos hpj] at h2
        omega
      · exact h'
    have hsplit := cntA_add (pickZ win z) R c i (j - i)
    rw [show i + (j - i) = j by omega] at hsplit
    have hle := cntA_le_of (pickZ win z) R (fun A => A.endsT win notmo z) (c + i)
      (fun s hs => hT (c + i + s) hs) (j - i)
    have he1 := hT (c + i) hpi
    have hts2 : (R (c + j)).X.x.e.ts z ≤ (R (c + j)).X.x.e.now := by
      have hpj' := hpj
      unfold pickZ at hpj'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpj'
      exact (hwin _ z hpj'.1.2).2
    have he2 := hT (c + j) hpj
    rw [show c + j = c + i + (j - i) by omega] at he2 hts2
    have hsp := hspanD z (c + i) (j - i) he1 (by omega) he2
    have hrel1 : (R (c + i)).X.x.e.now + 1 ≤ (R (c + i + 1)).X.rel z + K z := by
      cases hh : (R (c + i)).hit z with
      | true =>
        have := runA_rel_hit_i P win usb sreq isArm edge R hR z (c + i) hh
        omega
      | false =>
        have ht : (R (c + i)).tmo win z = true := by
          have he1' := pickZ_ends P win hwin z _ hpi
          unfold EngBA.ends at he1'
          rw [hh] at he1'
          simpa using he1'
        have h1 := runA_rel_tmo_i P win usb sreq isArm edge R hR z (c + i) ht
        have h2 := IHp (c + i) (by omega) ht
        have h3 := EngBK.ts_le_rel (R (c + i)).X z
        omega
    have hn1' := runA_now_i P win usb sreq isArm edge R hR (c + i)
    have hn2 := runA_now_i P win usb sreq isArm edge R hR (c + i + (j - i))
    omega

theorem disarmAU_t_i (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (R n).armed z = true → notmo (R n) z = true →
      (R n).X.x.e.now < (R n).X.x.e.ts z)
    (K nD GD : Lane → Nat)
    (hspanD : ∀ z p1 n, (R p1).endsT win notmo z = true →
      nD z ≤ cntA (fun A => A.endsT win notmo z) R p1 n →
      (R (p1 + n)).endsT win notmo z = true →
      (R (p1 + 1)).X.rel z + GD z ≤ (R (p1 + n)).X.x.e.ts z)
    (y : Lane) (W c : Nat) (hGD : ∀ z, z ≠ y → W + K z ≤ GD z + 1)
    (IHp : ∀ p, p < c + W → ∀ z, (R p).tmo win z = true →
      (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z) :
    cntA (pickOU win y) R c W ≤ nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y := by
  have hz : ∀ z, z ≠ y → cntA (pickZ win z) R c W ≤ nD z := fun z hzy =>
    pickZ_spaceA_t_i P win usb sreq isArm edge R hR hwin notmo hut K nD GD hspanD z W c (hGD z hzy)
      (fun p hp ht => IHp p hp z ht)
  have hs := cntA_pickOU_le win R y c W
  rcases lane_cases y with rfl | rfl | rfl | rfl | rfl
  · have a := hz L1 (by decide); have b := hz L2 (by decide)
    have c' := hz L3 (by decide); have d := hz L4 (by decide); omega
  · have a := hz L0 (by decide); have b := hz L2 (by decide)
    have c' := hz L3 (by decide); have d := hz L4 (by decide); omega
  · have a := hz L0 (by decide); have b := hz L1 (by decide)
    have c' := hz L3 (by decide); have d := hz L4 (by decide); omega
  · have a := hz L0 (by decide); have b := hz L1 (by decide)
    have c' := hz L2 (by decide); have d := hz L4 (by decide); omega
  · have a := hz L0 (by decide); have b := hz L1 (by decide)
    have c' := hz L2 (by decide); have d := hz L3 (by decide); omega

end run

end

#print axioms runI_of_K6
#print axioms runA_reb_lt_i
#print axioms noDec_pickOUL
#print axioms namesReady_at
#print axioms wb_stepAU_iL
#print axioms dec_within_KAL_i
#print axioms wb_within_KAL_i
#print axioms wb_progress_iL
#print axioms wb_stepAU_i
#print axioms pick_boundAU_iL
#print axioms wb_stepAR_nk_iL
#print axioms pick_boundAR_nk_iL
#print axioms pick_boundAU_i
#print axioms wb_stepAR_nk_i
#print axioms pick_boundAR_nk_i
#print axioms disarmAU_t_i

end JLane
