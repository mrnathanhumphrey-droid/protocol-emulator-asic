import JLane.K6WinP
/-!
# a2/dstar re-host, stage R2b -- the armed-lane facts on the RTL-side run

The K6 closures read an arming through a small set of run facts (`K6Close`, `K6Disarm`, `K6Free`,
`K6Tmo`): the latch, the edge's release, the timeout's release, `ts` flat while armed, the rebase
bit's invariant, decisions released and three cycles apart. Here they are on `K6P.stepBPR6`
(`IsRunBP6`), each in its RTL-true form:

* `stepBPR6_ts_gen` / `stepBPR6_reb_gen` -- one cycle's `ts` / rebase bit: the edge's rebase
  (`pe6`), else the timeout's keep, else the FALLTHROUGH flush, else `step`'s;
* `runP_armed_succ_false`, `runP_ends_false`, `runP_armE_succ`, `armed_originP` -- the latch: set
  by an ARM's writeback **or a park** (`EngBP.parks`), cleared by an end or the watchdog;
* **`runP_rel_hit`** -- at an edge the release is `now + rOff`, `rOff = off` if `off > 0` else `1`
  (`EngBP.rOff`): a plain edge rebases `ts := now + off` with no flush (K6's `runA_rel_hit` is
  the `off = 0` case, `now + 1`); `runP_rel_hit_ge` -- at least `now + 1` either way;
* `runP_rel_tmo` -- at a timeout (FT or plain) the release is kept; `runP_halt_ph`,
  `runP_halt_mono` -- a plain timeout halts the lane, and a halt is permanent;
* `runP_rel_step_q` -- off an end the release never drops and is flat off the lane's writeback;
* `runP_reb_lt`, `runP_rel_le_dec`, `runP_dec_sep`, `cntA_wb_shiftP` -- the rebase bit's
  invariant (a plain edge at offset 0 sets it at `ts = now`), a decided lane is released, two
  decisions are three cycles apart, writebacks counted from `a + 2` are decisions from `a`
  (on the view `viewA`);
* `runP_armed_wb`, `runP_notmid`, `runP_ts_armed` -- a lane is unarmed at its own writeback, an
  armed lane is not mid-dispatch the cycle after, and `ts` is flat while armed with no end.

No new premise class: every lemma takes only the run (`IsRunBP6`) and the start facts K6's own
versions take (`h0`, `h0a`, `h0reb`, `hwin`).
-/
namespace JLane

/-- **The release offset past an edge**: `off`, or `1` at offset `0` (the flush's `ts := now`
with the rebase bit set, or the plain edge's `ts := now` with the bit set). -/
def EngBP.rOff (B : EngBP) (l : Lane) : Nat := if B.off l = 0 then 1 else B.off l

theorem one_le_rOff (B : EngBP) (l : Lane) : 1 ≤ B.rOff l := by
  unfold EngBP.rOff; split <;> omega

theorem pe6_hit (B : EngBP) (l : Lane) (h : B.pe6 l = true) : B.A.hit l = true := by
  unfold EngBP.pe6 at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem tmoP_nohit (B : EngBP) (win : Engine → Option Lane) (l : Lane)
    (h : B.tmo win l = true) : B.A.hit l = false := by
  cases hh : B.A.hit l with
  | false => rfl
  | true =>
    have := hit_tmo_excl B.A win l hh
    unfold EngBP.tmo at h
    rw [this] at h
    simp at h

/-- No end this cycle: no rebase, no timeout, no flush, no edge. -/
theorem noendP (B : EngBP) (win : Engine → Option Lane) (l : Lane) (h : B.ends win l = false) :
    B.pe6 l = false ∧ B.tmo win l = false ∧ B.fl win l = false ∧ B.A.hit l = false := by
  unfold EngBP.ends at h
  simp only [Bool.or_eq_false_iff] at h
  refine ⟨?_, h.2, ?_, h.1⟩
  · unfold EngBP.pe6; rw [h.1]; rfl
  · unfold EngBP.fl EngBP.ends; rw [h.1, h.2]; rfl

theorem parks_false_of_st (B : EngBP) (isPark : EngB → Bool) (l : Lane)
    (h : B.A.X.x.e.st ≠ .wb) : B.parks isPark l = false := by
  unfold EngBP.parks
  simp [h]

/-- An unmasked lane is unarmed and not halted. -/
theorem mask_false (B : EngBP) (l : Lane) (h : B.mask l = false) :
    B.A.armed l = false ∧ B.halt l = false := by
  unfold EngBP.mask at h
  simpa only [Bool.or_eq_false_iff] using h

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- **One cycle's `ts`** on the RTL-side step. -/
theorem stepBPR6_ts_gen (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)
    (y : Lane) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.ts y
      = (if B.pe6 y = true then B.A.X.x.e.now + B.off y
         else if B.tmo win y = true then B.A.X.x.e.ts y
         else if B.fl win y = true then B.A.X.x.e.now
         else tsNext P B.A.X.x.e y) := by
  have h1 : (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.ts y
      = (if B.pe6 y = true then B.A.X.x.e.now + B.off y
         else if B.tmo win y = true then B.A.X.x.e.ts y
         else if B.fl win y = true then B.A.X.base.e.now
         else tsNext (P.haltP B.halt) B.A.X.base.e y) := rfl
  rw [h1, base_e, tsNext_haltP]

/-- **One cycle's rebase bit** on the RTL-side step. -/
theorem stepBPR6_reb_gen (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)
    (y : Lane) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.reb y
      = (if B.pe6 y = true then decide (B.off y = 0)
         else if B.tmo win y = true then B.A.X.reb y
         else if B.fl win y = true then true
         else if B.A.X.x.e.st = .wb ∧ y = B.A.X.x.e.cur ∧
             0 < P.dly y + P.ext B.A.X.x.e.now y then false
         else B.A.X.reb y) := rfl

section run
variable (R : Nat → EngBP) (hR : IsRunBP6 P win usb sreq isArm edge isFT offW ntW isPark hdW R)
include hR

theorem runP_armed_succ_false (l : Lane) (n : Nat) (ha : (R n).A.armed l = false)
    (hm : (R n).A.arms P isArm l = false) (hp : (R n).parks isPark l = false) :
    (R (n + 1)).A.armed l = false := by
  obtain ⟨wd, h⟩ := runP_armed_succ P win usb sreq isArm edge isFT offW ntW isPark hdW R hR l n
  rw [h, hm, hp, ha]
  split <;> simp

/-- Armed at `n + 1`: the arming did not end at `n`. -/
theorem runP_ends_false (l : Lane) (n : Nat) (h : (R (n + 1)).A.armed l = true) :
    (R n).A.hit l = false ∧ (R n).tmo win l = false := by
  obtain ⟨wd, hs⟩ := runP_armed_succ P win usb sreq isArm edge isFT offW ntW isPark hdW R hR l n
  rw [hs] at h
  cases he : (R n).ends win l with
  | true => rw [he] at h; simp at h
  | false =>
    unfold EngBP.ends at he
    simp only [Bool.or_eq_false_iff] at he
    exact he

theorem runP_armE_succ (l : Lane) (n : Nat) :
    (R (n + 1)).A.armE l =
      if ((R n).A.arms P isArm l || (R n).parks isPark l) = true then edge (R n).A.X.x.e.now l
      else (R n).A.armE l := by
  obtain ⟨wd, ftw, pet, k, h⟩ := hR n
  rw [h]
  rfl

/-- **A plain timeout halts the lane.** -/
theorem runP_halt_ph (l : Lane) (n : Nat) (h : (R n).ph win l = true) :
    (R (n + 1)).halt l = true := by
  obtain ⟨wd, ftw, pet, k, hs⟩ := hR n
  rw [hs]
  show ((R n).halt l || (R n).ph win l || wd l) = true
  rw [h]
  simp

/-- **A halt is permanent.** -/
theorem runP_halt_mono (l : Lane) (n : Nat) (h : (R n).halt l = true) :
    (R (n + 1)).halt l = true := by
  obtain ⟨wd, ftw, pet, k, hs⟩ := hR n
  rw [hs]
  show ((R n).halt l || (R n).ph win l || wd l) = true
  rw [h]
  simp

/-- **The rebase bit's ghost invariant** on the RTL-side run: a set bit means `ts` is past. -/
theorem runP_reb_lt (h0 : ∀ l, (R 0).A.X.reb l = true → (R 0).A.X.x.e.ts l < (R 0).A.X.x.e.now) :
    ∀ n l, (R n).A.X.reb l = true → (R n).A.X.x.e.ts l < (R n).A.X.x.e.now
  | 0 => h0
  | n + 1 => by
    intro l hr
    have ih := runP_reb_lt h0 n l
    obtain ⟨wd, ftw, pet, k, h⟩ := hR n
    rw [h] at hr ⊢
    rw [stepBPR6_now, stepBPR6_ts_gen]
    rw [stepBPR6_reb_gen] at hr
    by_cases hp : (R n).pe6 l = true
    · rw [if_pos hp] at hr ⊢
      have : (R n).off l = 0 := of_decide_eq_true hr
      omega
    · rw [if_neg hp] at hr ⊢
      by_cases ht : (R n).tmo win l = true
      · rw [if_pos ht] at hr ⊢
        have := ih hr
        omega
      · rw [if_neg ht] at hr ⊢
        by_cases he : (R n).fl win l = true
        · rw [if_pos he]
          omega
        · rw [if_neg he] at hr ⊢
          unfold tsNext
          by_cases hc : (R n).A.X.x.e.st = .wb ∧ l = (R n).A.X.x.e.cur ∧
              0 < P.dly l + P.ext (R n).A.X.x.e.now l
          · rw [if_pos hc] at hr
            cases hr
          · rw [if_neg hc] at hr
            have := ih hr
            by_cases hw : (R n).A.X.x.e.st = .wb ∧ l = (R n).A.X.x.e.cur
            · rw [if_pos hw]
              have hd : P.dly l + P.ext (R n).A.X.x.e.now l = 0 := by
                rcases Nat.eq_zero_or_pos (P.dly l + P.ext (R n).A.X.x.e.now l) with h0' | hp'
                · exact h0'
                · exact absurd ⟨hw.1, hw.2, hp'⟩ hc
              omega
            · rw [if_neg hw]
              omega

/-- **The release at an edge** on the RTL-side run: `now + rOff`. A plain edge rebases to
`now + off` with no flush; an FT edge at offset `0` flushes to `now` with the rebase bit
(`now + 1`); POS-4's HALF FT edge rebases past the flush to `now + off`. -/
theorem runP_rel_hit (y : Lane) (n : Nat) (hh : (R n).A.hit y = true) :
    (R (n + 1)).A.X.rel y = (R n).A.X.x.e.now + (R n).rOff y := by
  obtain ⟨wd, ftw, pet, k, h⟩ := hR n
  have htf : (R n).tmo win y = false := by
    unfold EngBP.tmo; rw [hit_tmo_excl _ win y hh]; rfl
  rw [h, rel_eq, stepBPR6_ts_gen, stepBPR6_reb_gen]
  by_cases hp : (R n).pe6 y = true
  · simp only [if_pos hp]
    unfold EngBP.rOff
    by_cases ho : (R n).off y = 0 <;> simp [ho]
  · have hft : (R n).ft y = true := by
      cases hf : (R n).ft y with
      | true => rfl
      | false => exfalso; apply hp; unfold EngBP.pe6; rw [hh, hf]; rfl
    have hoff : (R n).off y = 0 := by
      cases ho : decide ((R n).off y ≠ 0) with
      | false => simpa using ho
      | true => exfalso; apply hp; unfold EngBP.pe6; rw [hh, hft, ho]; rfl
    have hfl : (R n).fl win y = true := by
      unfold EngBP.fl EngBP.ends; rw [hh, hft]; rfl
    simp only [if_neg hp, htf, hfl, Bool.false_eq_true, ↓reduceIte]
    unfold EngBP.rOff
    simp [hoff]

theorem runP_rel_hit_ge (y : Lane) (n : Nat) (hh : (R n).A.hit y = true) :
    (R n).A.X.x.e.now + 1 ≤ (R (n + 1)).A.X.rel y := by
  rw [runP_rel_hit P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y n hh]
  have := one_le_rOff (R n) y
  omega

/-- **The release at a timeout** (FT or plain) on the RTL-side run: kept. -/
theorem runP_rel_tmo (y : Lane) (n : Nat) (ht : (R n).tmo win y = true) :
    (R (n + 1)).A.X.rel y = (R n).A.X.rel y := by
  obtain ⟨wd, ftw, pet, k, h⟩ := hR n
  have hp : (R n).pe6 y = false := by
    unfold EngBP.pe6; rw [tmoP_nohit _ win y ht]; rfl
  rw [h, rel_eq, rel_eq, stepBPR6_ts_gen, stepBPR6_reb_gen]
  simp only [hp, ht, Bool.false_eq_true, ↓reduceIte]

/-- **Off an end** the release never drops, and is flat off the lane's writeback. -/
theorem runP_rel_step_q (y : Lane) (n : Nat) (he : (R n).ends win y = false) :
    (R n).A.X.rel y ≤ (R (n + 1)).A.X.rel y ∧
      (¬IsWB y (R n).A.X.x.e → (R (n + 1)).A.X.rel y = (R n).A.X.rel y) := by
  obtain ⟨wd, ftw, pet, k, h⟩ := hR n
  obtain ⟨hp, ht, hf, _⟩ := noendP (R n) win y he
  have hts := stepBPR6_ts_gen P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R n) y
  have hrb := stepBPR6_reb_gen P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R n) y
  simp only [hp, ht, hf, Bool.false_eq_true, ↓reduceIte] at hts hrb
  rw [h]
  unfold tsNext at hts
  generalize (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R n)).A = A' at hts hrb ⊢
  have hr0 := rel_eq (R n).A.X y
  have hr1 := rel_eq A'.X y
  by_cases hw : (R n).A.X.x.e.st = .wb ∧ y = (R n).A.X.x.e.cur
  · have hw' : IsWB y (R n).A.X.x.e := ⟨hw.1, hw.2.symm⟩
    have hts' : A'.X.x.e.ts y = (R n).A.X.x.e.ts y + P.dly y + P.ext (R n).A.X.x.e.now y := by
      rw [hts, if_pos hw]
    by_cases hd : 0 < P.dly y + P.ext (R n).A.X.x.e.now y
    · have hrb' : A'.X.reb y = false := by rw [hrb, if_pos ⟨hw.1, hw.2, hd⟩]
      rw [hrb'] at hr1
      have hb := rbit_le ((R n).A.X.reb y)
      refine ⟨?_, fun h' => absurd hw' h'⟩
      simp only [Bool.false_eq_true, if_false] at hr1; omega
    · have hrb' : A'.X.reb y = (R n).A.X.reb y := by
        rw [hrb, if_neg (fun h' => hd h'.2.2)]
      rw [hrb'] at hr1
      exact ⟨by omega, fun h' => absurd hw' h'⟩
  · have hts' : A'.X.x.e.ts y = (R n).A.X.x.e.ts y := by rw [hts, if_neg hw]
    have hrb' : A'.X.reb y = (R n).A.X.reb y := by
      rw [hrb, if_neg (fun h' => hw ⟨h'.1, h'.2.1⟩)]
    rw [hrb'] at hr1
    exact ⟨by omega, fun _ => by omega⟩

/-- A decided lane is released (`hwin` through the mask, the rebase invariant). -/
theorem runP_rel_le_dec (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).A.X.reb l = true → (R 0).A.X.x.e.ts l < (R 0).A.X.x.e.now)
    (z : Lane) (n : Nat) (hd : DecBP win z (R n)) : (R n).A.X.rel z ≤ (R n).A.X.x.e.now :=
  rel_le_now _ z (runP_reb_lt P win usb sreq isArm edge isFT offW ntW isPark hdW R hR h0reb n z)
    (hwin _ z (winA_some win _ _ z hd.2.1)).2

/-- Two decisions of a lane are a dispatch apart. -/
theorem runP_dec_sep (z : Lane) (a b : Nat) (hab : a < b) (ha : DecBP win z (R a))
    (hb : DecBP win z (R b)) : a + 3 ≤ b := by
  obtain ⟨hd1, hw2⟩ := runP_dec_wb P win usb sreq isArm edge isFT offW ntW isPark hdW R hR z a ha
  have hbi : (R b).A.X.x.e.st = .idle := hb.1
  rcases Nat.lt_or_ge b (a + 3) with hlt | hge
  · exfalso
    rcases (show b = a + 1 ∨ b = a + 2 by omega) with rfl | rfl
    · rw [hd1] at hbi; cases hbi
    · rw [hw2.1] at hbi; cases hbi
  · exact hge

/-- Writebacks counted from `a + 2` are the decisions counted from `a` (on the view). -/
theorem cntA_wb_shiftP (z : Lane) : ∀ n a,
    cntA (fun A => decide (IsWB z A.X.x.e)) (fun m => viewA (R m)) (a + 2) n
      = cntA (fun A => decide (DecA win z A)) (fun m => viewA (R m)) a n
  | 0, _ => rfl
  | n + 1, a => by
    rw [cntA_succ, cntA_succ, cntA_wb_shiftP z n a]
    by_cases h : DecA win z (viewA (R (a + n)))
    · have hw : IsWB z (viewA (R (a + 2 + n))).X.x.e := by
        rw [show a + 2 + n = a + n + 2 by omega]
        exact (runP_dec_wb P win usb sreq isArm edge isFT offW ntW isPark hdW R hR z (a + n) h).2
      have h' : DecA win z (viewA (R (a + n))) := h
      rw [if_pos (decide_eq_true hw), if_pos (decide_eq_true h')]
    · have hw : ¬IsWB z (viewA (R (a + 2 + n))).X.x.e := fun hw => h
        (runP_wb_dec P win usb sreq isArm edge isFT offW ntW isPark hdW R hR z (a + n)
          (by rw [show a + n + 2 = a + 2 + n by omega]; exact hw))
      have h' : ¬DecA win z (viewA (R (a + n))) := h
      rw [if_neg (fun hc => hw (of_decide_eq_true hc)), if_neg (fun hc => h' (of_decide_eq_true hc))]

/-- A lane is unarmed at its own writeback (from an idle start). -/
theorem runP_armed_wb (h0 : (R 0).A.X.x.e.st = .idle) (y : Lane) (x : Nat)
    (hw : IsWB y (R x).A.X.x.e) : (R x).A.armed y = false := by
  obtain ⟨D, rfl, hdec⟩ := runP_wb_back2 P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y (fun h => h.1 h0) x hw
  have haD : (R D).A.armed y = false := (mask_false _ y (winA_unarmed win _ _ y hdec.2.1)).1
  have hidle : (R D).A.X.x.e.st = .idle := hdec.1
  have hdrive := (runP_dec_wb P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y D hdec).1
  have h1 := runP_armed_succ_false P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y D haD
    (arms_false_of_st P isArm _ y (by rw [hidle]; decide))
    (parks_false_of_st _ isPark y (by rw [hidle]; decide))
  exact runP_armed_succ_false P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y (D + 1) h1
    (arms_false_of_st P isArm _ y (by rw [hdrive]; decide))
    (parks_false_of_st _ isPark y (by rw [hdrive]; decide))

/-- **An armed lane is not in its own dispatch the cycle after.** -/
theorem runP_notmid (h0 : (R 0).A.X.x.e.st = .idle) (y : Lane) (a : Nat)
    (ha : (R a).A.armed y = true) :
    ¬((R (a + 1)).A.X.x.e.st ≠ .idle ∧ (R (a + 1)).A.X.x.e.cur = y) := by
  rintro ⟨hne, hcur⟩
  cases hs : (R (a + 1)).A.X.x.e.st with
  | idle => exact hne hs
  | drive =>
    obtain ⟨s1, c1⟩ := runP_st P win usb sreq isArm edge isFT offW ntW isPark hdW R hR a
    rw [hs] at s1
    have hd := back_drive P _ _ s1.symm
    have hd2 : Dec (winA win (R a).mask) (R (a + 1)).A.X.x.e.cur (R a).A.X.x.e := by
      rw [c1]; exact hd
    rw [hcur] at hd2
    have := (mask_false _ y (winA_unarmed win _ _ y hd2.2.1)).1
    rw [ha] at this
    cases this
  | wb =>
    obtain ⟨hd, hc⟩ := runP_wb_prev P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y a ⟨hs, hcur⟩
    cases a with
    | zero => rw [h0] at hd; cases hd
    | succ a' =>
      obtain ⟨s1, c1⟩ := runP_st P win usb sreq isArm edge isFT offW ntW isPark hdW R hR a'
      rw [hd] at s1
      have hdec := back_drive P _ _ s1.symm
      have hdec2 : Dec (winA win (R a').mask) (R (a' + 1)).A.X.x.e.cur (R a').A.X.x.e := by
        rw [c1]; exact hdec
      rw [hc] at hdec2
      have hua := (mask_false _ y (winA_unarmed win _ _ y hdec2.2.1)).1
      have hidle : (R a').A.X.x.e.st = .idle := hdec2.1
      have := runP_armed_succ_false P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y a' hua
        (arms_false_of_st P isArm _ y (by rw [hidle]; decide))
        (parks_false_of_st _ isPark y (by rw [hidle]; decide))
      rw [ha] at this
      cases this

/-- **`ts` is flat while armed with no end** on the RTL-side run. -/
theorem runP_ts_armed (h0 : (R 0).A.X.x.e.st = .idle) (z : Lane) (x p : Nat) (hxp : x < p)
    (harm : ∀ j, x < j → j ≤ p → (R j).A.armed z = true)
    (hend : ∀ n, x < n → n < p → (R n).ends win z = false) :
    ∀ j, x + 1 + j ≤ p → (R (x + 1 + j)).A.X.x.e.ts z = (R (x + 1)).A.X.x.e.ts z
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := runP_ts_armed h0 z x p hxp harm hend j (by omega)
    have ha := harm (x + 1 + j) (by omega) (by omega)
    have hnw : ¬IsWB z (R (x + 1 + j)).A.X.x.e := fun hw => by
      rw [runP_armed_wb P win usb sreq isArm edge isFT offW ntW isPark hdW R hR h0 z (x + 1 + j) hw] at ha
      cases ha
    have he := hend (x + 1 + j) (by omega) (by omega)
    obtain ⟨hp, ht, hf, _⟩ := noendP (R (x + 1 + j)) win z he
    obtain ⟨wd, ftw, pet, k, h⟩ := hR (x + 1 + j)
    rw [show x + 1 + (j + 1) = x + 1 + j + 1 by omega, h, stepBPR6_ts_gen]
    simp only [hp, ht, hf, Bool.false_eq_true, ↓reduceIte]
    unfold tsNext
    rw [if_neg (fun hc => hnw ⟨hc.1, hc.2.symm⟩)]
    exact ih

/-- **The arming behind an armed cycle** on the RTL-side run: an ARM's writeback or a park at
`t0`, the edge it set, armed since. -/
theorem armed_originP (y : Lane) (h0a : (R 0).A.armed y = false) : ∀ n, (R n).A.armed y = true →
    ∃ t0, t0 < n ∧ ((R t0).A.arms P isArm y || (R t0).parks isPark y) = true ∧
      (R n).A.armE y = edge (R t0).A.X.x.e.now y ∧
      ∀ j, t0 < j → j ≤ n → (R j).A.armed y = true
  | 0, h => by rw [h0a] at h; cases h
  | n + 1, h => by
    obtain ⟨wd, hs⟩ := runP_armed_succ P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y n
    have hE := runP_armE_succ P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y n
    rw [h] at hs
    cases he : ((R n).ends win y || wd y) with
    | true => rw [he] at hs; simp at hs
    | false =>
      cases hm : ((R n).A.arms P isArm y || (R n).parks isPark y) with
      | true =>
        refine ⟨n, by omega, hm, ?_, fun j h1 h2 => by rw [show j = n + 1 by omega]; exact h⟩
        rw [hE, hm]
        rfl
      | false =>
        have ha : (R n).A.armed y = true := by
          rw [he, hm] at hs
          exact hs.symm
        obtain ⟨t0, ht0, hm0, hE0, hp⟩ := armed_originP y h0a n ha
        refine ⟨t0, by omega, hm0, ?_, fun j h1 h2 => ?_⟩
        · rw [hE, hm]
          exact hE0
        · rcases Nat.lt_or_ge j (n + 1) with hj | hj
          · exact hp j h1 (by omega)
          · rw [show j = n + 1 by omega]; exact h

end run

end

#print axioms runP_rel_hit
#print axioms runP_rel_tmo
#print axioms runP_rel_step_q
#print axioms runP_reb_lt
#print axioms runP_ts_armed
#print axioms armed_originP
#print axioms cntA_wb_shiftP
#print axioms runP_notmid

end JLane
