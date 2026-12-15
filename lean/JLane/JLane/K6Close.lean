import JLane.K6Free
import JLane.SchedSat
/-!
# Option 2, S4c item 3, piece 1d -- the per-lane bounds closed on K6's armed run, span form

`CloseBKSpan.wb_closeBK_span_K11` closes the per-lane response bounds on the bridged run. This is
the same closure on any run of K6's armed step (`IsRunBT6`), with the two ways an arming ends:

* **every writeback of a live lane `y` lands within `K y + 2` of its release** (`wb_closeA`):
  after an edge, or with no arming before it, `K6Resp.wb_bound_relA` (`K y + 1`); after its own
  FT timeout, `K6Tmo.wb_bound_tmoA` (`K y + 2`, the certificate's `xr = 1`). One bound for every
  word, `K y + 2` -- 1c's `K'`. The strong induction over time supplies, at writeback `t`:
  - `hfree` from `K6Free.hfree_runA` / `hrelA_of_gap` (`hgap`: check 22 / S3's `rr_room`);
  - `hM` by the span rule (`dec_spanA`): another lane `z` is decided at most `m z` times in `y`'s
    `K y`-window, since its first and `(m z + 1)`-th decisions would be `G z` apart in release
    (`hspan`, anchored at a writeback of `z`), the first written back within `K z + 2` and the last
    released (`runA_rel_le_dec`); `hG : K y + K z ≤ G z` -- the certificate's
    `span_min(m) ≥ K + 1 + rmax` with `K = R y + 1`, `rmax ≥ R z` (no figure moves: the old
    `R y + 1 + R z ≤ G z` was one under the certificate's rule; the timeout's `+1` takes it);
  - `hS`: an undecided idle cycle in a window where `y` waits, other than `y`'s own pick, is
    **another armed lane's pick while `y` is armed** (`noDec_pickO`: `y` is ready from its release,
    so `hws` names a winner, (b′) makes the mask the only drop, the pick of `y` itself is `y`'s
    timeout, and K11 excludes an armed pick while `y` is unarmed and ready). Where `y` is unarmed
    (`wb_bound_relA`'s windows) that is none: `S = 0` there. The armed stretch's count is the
    named premise **`hD`** -- `branch_budget._disarm_S`'s charge, given the closure's bounds on the
    writebacks before the window (the pick-anchored form is the discharge's: piece 1d′);
* **the release chain** (`rel_chainA_ge`, `ChainBK.rel_chainBA_ge` on K6): from a writeback of
  `y`, the release after `n` cycles is at least the release then plus each writeback's
  contribution, an ARM's counted as its span gap `gA`. The edge path releases at `edge + 1 ≥
  release + gA` (`hge`); the timeout path keeps the release the ARM's writeback opened
  (`dly + ext ≥ gA`, `hgw`) -- the pick moves nothing.

The case split at writeback `t` (`y` decided at `D = t - 2`, unarmed there): the last cycle `a < D`
where `y` is armed (`last_armedA`) ended its arming (`ends`). An edge: `wb_bound_relA` from
`a + 1` (released at `now + 1`, `rel_after_hitA`). A timeout: `wb_bound_tmoA` from the cycle after
the arming writeback `b` (`last_unarmedA`), released no earlier than then by `hgap` at `b` -- the
ARM did time out, so its gap is the first case. No arming: `wb_bound_relA` from the start.
-/
namespace JLane

/-- A writeback FSM goes idle. -/
theorem stA_wb_idle (P : Program) (win : Engine → Option Lane) (e : Engine) (h : e.st = .wb) :
    (step P win e).st = .idle := by
  show (dispNext win e).st = .idle
  simp [dispNext, h]

/-- An arming is at a writeback of the lane. -/
theorem arms_wbA (P : Program) (isArm : EngB → Bool) (A : EngBA) (l : Lane)
    (h : A.arms P isArm l = true) : IsWB l A.X.x.e := by
  unfold EngBA.arms at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2.symm⟩

theorem arms_false_of_st (P : Program) (isArm : EngB → Bool) (A : EngBA) (l : Lane)
    (h : A.X.x.e.st ≠ .wb) : A.arms P isArm l = false := by
  unfold EngBA.arms
  simp [h]

/-- **Another armed lane's pick while `y` is armed**: `y` armed, the FSM idle, `win` naming an
armed lane other than `y` (masked to no decision). -/
def pickO (win : Engine → Option Lane) (y : Lane) (A : EngBA) : Bool :=
  A.armed y && decide (A.X.x.e.st = .idle) &&
    (match win A.X.x.e with
     | some v => decide (v ≠ y) && A.armed v
     | none => false)

/-- A weaker predicate counts no more, over the window only. -/
theorem cntA_le_of_lt (Q Q2 : EngBA → Bool) (R : Nat → EngBA) (c : Nat) :
    ∀ n, (∀ s, s < n → Q (R (c + s)) = true → Q2 (R (c + s)) = true) →
      cntA Q R c n ≤ cntA Q2 R c n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    have ih := cntA_le_of_lt Q Q2 R c n (fun s hs => h s (by omega))
    rw [cntA_succ, cntA_succ]
    by_cases h1 : Q (R (c + n)) = true
    · rw [if_pos h1, if_pos (h n (by omega) h1)]; omega
    · rw [if_neg h1]
      by_cases h2 : Q2 (R (c + n)) = true
      · rw [if_pos h2]; omega
      · rw [if_neg h2]; omega

section
variable (P : Program) (win : Engine → Option Lane)

/-- **An undecided idle cycle where `y` waits is another armed lane's pick while `y` is armed**
(or `y`'s own pick). `y` is ready from its release with its head valid (`hvy`), so `hws` names a winner; (b′) makes the mask the
only drop, so the winner is armed; the winner `y` would be `y`'s timeout; K11 excludes an armed
winner while `y` is unarmed and ready. -/
theorem noDec_pickO (y : Lane) (A : EngBA) (hy : P.live y = true) (hwt : WaitE win y A)
    (hK : K11At P win A.armed A.X.x.e)
    (hws : NamesReadyValid P win) (hvy : A.X.x.e.st = .idle → A.X.x.e.headValid y = true)
    (hb : BPrimeWin win)
    (hq : (noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) = true) : pickO win y A = true := by
  obtain ⟨hrel, _, hnh⟩ := hwt
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
  obtain ⟨hnd, hnt⟩ := hq
  have hst : A.X.x.e.st = .idle := by
    have h' := hnd
    unfold noDecB at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1
  have hts : A.X.x.e.ts y ≤ A.X.x.e.now := Nat.le_trans (EngBK.ts_le_rel A.X y) hrel
  have hrdy : Ready P y A.X.x.e := ⟨hy, hts⟩
  have hne := hws y A.X.x.e hst hrdy (hvy hst)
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
    have hya : A.armed y = true := by
      cases ha : A.armed y with
      | true => rfl
      | false => exact absurd hrdy (hK v hw hva y ha)
    unfold pickO
    simp [hya, hst, hw, hvy, hva]

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- A shift of a K6 run is a K6 run. -/
theorem isRunA_shift (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R) (s : Nat) :
    IsRunBT6 P win usb sreq isArm edge (fun n => R (s + n)) := fun n => by
  obtain ⟨ftw, pet, k, h⟩ := hR (s + n)
  exact ⟨ftw, pet, k, h⟩

/-- The last armed cycle before `n`, if any. -/
theorem last_armedA (R : Nat → EngBA) (y : Lane) : ∀ n,
    (∀ m, m < n → (R m).armed y = false) ∨
      ∃ a, a < n ∧ (R a).armed y = true ∧ ∀ m, a < m → m < n → (R m).armed y = false
  | 0 => Or.inl (fun m h => absurd h (Nat.not_lt_zero m))
  | n + 1 => by
    cases h : (R n).armed y with
    | true => exact Or.inr ⟨n, by omega, h, fun m h1 h2 => absurd h2 (by omega)⟩
    | false =>
      rcases last_armedA R y n with h' | ⟨a, ha, haa, hm⟩
      · left
        intro m hm
        rcases Nat.lt_or_ge m n with hlt | hge
        · exact h' m hlt
        · rw [show m = n by omega]; exact h
      · right
        refine ⟨a, by omega, haa, fun m h1 h2 => ?_⟩
        rcases Nat.lt_or_ge m n with hlt | hge
        · exact hm m h1 hlt
        · rw [show m = n by omega]; exact h

/-- The start of the armed stretch through `a`: the last unarmed cycle before it. -/
theorem last_unarmedA (R : Nat → EngBA) (y : Lane) (h0a : (R 0).armed y = false) : ∀ a,
    (R a).armed y = true →
      ∃ b, b < a ∧ (R b).armed y = false ∧ ∀ m, b < m → m ≤ a → (R m).armed y = true
  | 0, h => by rw [h0a] at h; cases h
  | a + 1, h => by
    cases hb : (R a).armed y with
    | false => exact ⟨a, by omega, hb, fun m h1 h2 => by rw [show m = a + 1 by omega]; exact h⟩
    | true =>
      obtain ⟨b, hb1, hb2, hb3⟩ := last_unarmedA R y h0a a hb
      refine ⟨b, by omega, hb2, fun m h1 h2 => ?_⟩
      rcases Nat.lt_or_ge a m with hlt | hge
      · rw [show m = a + 1 by omega]; exact h
      · exact hb3 m h1 hge

/-! ### The release chain on K6 -/

/-- What lane `y`'s writeback at `x` contributes to the chain (`ChainBK.cBA` on `R`). -/
def cA (R : Nat → EngBA) (y : Lane) (gA : Nat → Nat) (x : Nat) : Nat :=
  if IsWB y (R x).X.x.e then
    (if (R x).arms P isArm y = true then gA x
     else P.dly y + P.ext (R x).X.x.e.now y - (if (R x).X.reb y = true then 1 else 0))
  else 0

/-- The contributions over `[a, a + n)`. -/
def gsumA (R : Nat → EngBA) (y : Lane) (gA : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => gsumA R y gA a n + cA P isArm R y gA (a + n)

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

theorem runA_armed_succ (l : Lane) (n : Nat) :
    (R (n + 1)).armed l = if (R n).ends win l = true then false
      else if (R n).arms P isArm l = true then true else (R n).armed l := by
  obtain ⟨ftw, pet, k, h⟩ := hR n
  rw [h]
  rfl

theorem runA_armE_succ (l : Lane) (n : Nat) :
    (R (n + 1)).armE l = if (R n).arms P isArm l = true then edge (R n).X.x.e.now l
      else (R n).armE l := by
  obtain ⟨ftw, pet, k, h⟩ := hR n
  rw [h]
  rfl

theorem runA_armed_succ_false (l : Lane) (n : Nat) (ha : (R n).armed l = false)
    (hm : (R n).arms P isArm l = false) : (R (n + 1)).armed l = false := by
  rw [runA_armed_succ P win usb sreq isArm edge R hR, hm, ha]
  split <;> simp

/-- Armed at `n + 1`: the arming did not end at `n`. -/
theorem runA_ends_false (l : Lane) (n : Nat) (h : (R (n + 1)).armed l = true) :
    (R n).hit l = false ∧ (R n).tmo win l = false := by
  rw [runA_armed_succ P win usb sreq isArm edge R hR] at h
  cases he : (R n).ends win l with
  | true => rw [he] at h; simp at h
  | false =>
    unfold EngBA.ends at he
    simp only [Bool.or_eq_false_iff] at he
    exact he

/-- **The rebase bit's ghost invariant** on K6's run: a set bit means `ts` is in the past. -/
theorem runA_reb_lt (h0 : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now) :
    ∀ n l, (R n).X.reb l = true → (R n).X.x.e.ts l < (R n).X.x.e.now
  | 0 => h0
  | n + 1 => by
    intro l hr
    have ih := runA_reb_lt h0 n l
    obtain ⟨ftw, pet, k, h⟩ := hR n
    rw [h] at hr ⊢
    rw [stepBT6_now]
    have h1 : (stepBT6 P win usb sreq isArm edge ftw pet k (R n)).X.x.e.ts l
        = (if (R n).tmo win l = true then (R n).X.x.e.ts l
           else if (R n).ends win l = true then (R n).X.base.e.now
           else tsNext P (R n).X.base.e l) := rfl
    have h2 : (stepBT6 P win usb sreq isArm edge ftw pet k (R n)).X.reb l
        = (if (R n).tmo win l = true then (R n).X.reb l
           else if (R n).ends win l = true then true
           else if (R n).X.x.e.st = .wb ∧ l = (R n).X.x.e.cur ∧
               0 < P.dly l + P.ext (R n).X.x.e.now l then false
           else (R n).X.reb l) := rfl
    rw [h1]
    rw [h2] at hr
    rw [base_e]
    by_cases ht : (R n).tmo win l = true
    · rw [if_pos ht] at hr ⊢
      have := ih hr
      omega
    · rw [if_neg ht] at hr ⊢
      by_cases he : (R n).ends win l = true
      · rw [if_pos he]
        omega
      · rw [if_neg he] at hr ⊢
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
              rcases Nat.eq_zero_or_pos (P.dly l + P.ext (R n).X.x.e.now l) with h0' | hp
              · exact h0'
              · exact absurd ⟨hw.1, hw.2, hp⟩ hc
            omega
          · rw [if_neg hw]
            omega

/-- A decided lane is released (`hwin` through the mask, the rebase invariant). -/
theorem runA_rel_le_dec (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (z : Lane) (n : Nat) (hd : DecA win z (R n)) : (R n).X.rel z ≤ (R n).X.x.e.now :=
  rel_le_now _ z (runA_reb_lt P win usb sreq isArm edge R hR h0reb n z)
    (hwin _ z (winA_some win _ _ z hd.2.1)).2

/-- Two decisions of a lane are a dispatch apart. -/
theorem runA_dec_sep (z : Lane) (a b : Nat) (hab : a < b) (ha : DecA win z (R a))
    (hb : DecA win z (R b)) : a + 3 ≤ b := by
  obtain ⟨hd1, hw2⟩ := runA_dec_wb P win usb sreq isArm edge R hR z a ha
  have hbi : (R b).X.x.e.st = .idle := hb.1
  rcases Nat.lt_or_ge b (a + 3) with hlt | hge
  · exfalso
    rcases (show b = a + 1 ∨ b = a + 2 by omega) with rfl | rfl
    · rw [hd1] at hbi; cases hbi
    · rw [hw2.1] at hbi; cases hbi
  · exact hge

/-- Writebacks counted from `a + 2` are the decisions counted from `a`. -/
theorem cntA_wb_shiftA (z : Lane) : ∀ n a,
    cntA (fun A => decide (IsWB z A.X.x.e)) R (a + 2) n
      = cntA (fun A => decide (DecA win z A)) R a n
  | 0, _ => rfl
  | n + 1, a => by
    rw [cntA_succ, cntA_succ, cntA_wb_shiftA z n a]
    by_cases h : DecA win z (R (a + n))
    · have hw : IsWB z (R (a + 2 + n)).X.x.e := by
        rw [show a + 2 + n = a + n + 2 by omega]
        exact (runA_dec_wb P win usb sreq isArm edge R hR z (a + n) h).2
      simp [hw, h]
    · have hw : ¬IsWB z (R (a + 2 + n)).X.x.e := fun hw => h
        (runA_wb_dec P win usb sreq isArm edge R hR z (a + n)
          (by rw [show a + n + 2 = a + 2 + n by omega]; exact hw))
      simp [hw, h]

/-- A lane is unarmed at its own writeback (from an idle start). -/
theorem runA_armed_wb (h0 : (R 0).X.x.e.st = .idle) (y : Lane) (x : Nat)
    (hw : IsWB y (R x).X.x.e) : (R x).armed y = false := by
  obtain ⟨D, rfl, hdec⟩ := runA_wb_back2 P win usb sreq isArm edge R hR y
    (fun h => h.1 h0) x hw
  have haD : (R D).armed y = false := winA_unarmed win _ _ y hdec.2.1
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have hdrive := (runA_dec_wb P win usb sreq isArm edge R hR y D hdec).1
  have h1 := runA_armed_succ_false P win usb sreq isArm edge R hR y D haD
    (arms_false_of_st P isArm _ y (by rw [hidle]; decide))
  exact runA_armed_succ_false P win usb sreq isArm edge R hR y (D + 1) h1
    (arms_false_of_st P isArm _ y (by rw [hdrive]; decide))

/-- **An armed lane is not in its own dispatch the cycle after.** -/
theorem runA_notmid (h0 : (R 0).X.x.e.st = .idle) (y : Lane) (a : Nat)
    (ha : (R a).armed y = true) :
    ¬((R (a + 1)).X.x.e.st ≠ .idle ∧ (R (a + 1)).X.x.e.cur = y) := by
  rintro ⟨hne, hcur⟩
  cases hs : (R (a + 1)).X.x.e.st with
  | idle => exact hne hs
  | drive =>
    obtain ⟨s1, c1⟩ := runA_st P win usb sreq isArm edge R hR a
    rw [hs] at s1
    have hd := back_drive P _ _ s1.symm
    rw [← c1, hcur] at hd
    have := winA_unarmed win _ _ y hd.2.1
    rw [ha] at this
    cases this
  | wb =>
    obtain ⟨hd, hc⟩ := runA_wb_prev P win usb sreq isArm edge R hR y a ⟨hs, hcur⟩
    cases a with
    | zero => rw [h0] at hd; cases hd
    | succ a' =>
      obtain ⟨s1, c1⟩ := runA_st P win usb sreq isArm edge R hR a'
      rw [hd] at s1
      have hdec := back_drive P _ _ s1.symm
      rw [← c1, hc] at hdec
      have hua := winA_unarmed win _ _ y hdec.2.1
      have hidle : (R a').X.x.e.st = .idle := hdec.1
      have := runA_armed_succ_false P win usb sreq isArm edge R hR y a' hua
        (arms_false_of_st P isArm _ y (by rw [hidle]; decide))
      rw [ha] at this
      cases this

/-- **The arming behind an armed cycle**: its writeback `t0`, the edge it set, armed since. -/
theorem armed_originA (y : Lane) (h0a : (R 0).armed y = false) : ∀ n, (R n).armed y = true →
    ∃ t0, t0 < n ∧ (R t0).arms P isArm y = true ∧ (R n).armE y = edge (R t0).X.x.e.now y ∧
      ∀ j, t0 < j → j ≤ n → (R j).armed y = true
  | 0, h => by rw [h0a] at h; cases h
  | n + 1, h => by
    have hs := runA_armed_succ P win usb sreq isArm edge R hR y n
    have hE := runA_armE_succ P win usb sreq isArm edge R hR y n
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
        obtain ⟨t0, ht0, hm0, hE0, hp⟩ := armed_originA y h0a n ha
        refine ⟨t0, by omega, hm0, ?_, fun j h1 h2 => ?_⟩
        · rw [hE, hm]
          exact hE0
        · rcases Nat.lt_or_ge j (n + 1) with hj | hj
          · exact hp j h1 (by omega)
          · rw [show j = n + 1 by omega]; exact h

/-- **The span rule on K6**: another lane `z` is decided at most `m z` times in a `K y`-window
ending two cycles before `t`, given the closure's bounds before `t`. -/
theorem dec_spanA (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (K m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (y z : Lane) (hG : K y + K z ≤ G z) (c t : Nat) (hct : c + K y ≤ t)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + K z + 2) :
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
    have h3 := runA_dec_sep P win usb sreq isArm edge R hR z (c + i) (c + j) (by omega) hdi' hdj'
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
          have := runA_dec_sep P win usb sreq isArm edge R hR z (c + i + (j - i - 2) + s) (c + j)
            (by omega) (of_decide_eq_true hq) hdj'
          omega)
    have hshift := cntA_wb_shiftA P win usb sreq isArm edge R hR z (j - i - 2) (c + i)
    have hlz := (hwin _ z (winA_some win _ _ z hdi'.2.1)).1
    have hwbi := (runA_dec_wb P win usb sreq isArm edge R hR z (c + i) hdi').2
    have hsp := hspan z (c + i + 2) (j - i - 2) hwbi (by omega)
      (fun x hx1 hx2 hxw => IH x (by omega) z hlz hxw)
    rw [show c + i + 2 + (j - i - 2) = c + j by omega] at hsp
    have hr := IH (c + i + 2) (by omega) z hlz hwbi
    have hrdy := runA_rel_le_dec P win usb sreq isArm edge R hR hwin h0reb z (c + j) hdj'
    have hni := runA_now P win usb sreq isArm edge R hR (c + i + 2)
    have hnj := runA_now P win usb sreq isArm edge R hR (c + j)
    omega

/-- **The closure's induction step** (piece 1d, split out for 1d′): the bound at writeback `t`
from the bounds on every earlier writeback (`IH`) and the disarm count in every `K y`-window
ending two cycles before `t` (`hDt`). -/
theorem wb_stepA (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (R n).armed (R n).X.x.e)
    (K S m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      K y + 2 + 1 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z, z ≠ y → K y + K z ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + K z + 2)
    (hhead : ∀ y n, n < t → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true)
    (y : Lane) (hy : P.live y = true) (hwb : IsWB y (R t).X.x.e)
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickO win y) R c (K y) ≤ S y) :
    (R t).X.x.e.now ≤ (R t).X.rel y + K y + 2 := by
  have h0m : ∀ y, ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y) := fun _ h => h.1 h0
  -- hfree (1c)
  have hfreeG := hfree_runA P win usb sreq isArm edge R hR y (K y + 2) t hwb
    (hrelA_of_gap P win usb sreq isArm edge R hR y (K y + 2) (hgap y))
    (fun w hw hwbw => IH w hw y hy hwbw)
  -- hM by the span rule
  have hMG : ∀ c, c + K y + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y)
        ≤ m L0 + m L1 + m L2 + m L3 + m L4 - m y := by
    intro c hc
    have hz : ∀ z, z ≠ y → cntA (fun A => decide (DecA win z A)) R c (K y) ≤ m z :=
      fun z hzy => dec_spanA P win usb sreq isArm edge R hR hwin h0reb K m G hm1 hspan y z
        (hG y z hzy) c t (by omega) IH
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
  -- hS: other lanes' picks while y is armed (hD); none while y is unarmed
  have hSG : ∀ c, c + K y + 2 ≤ t → (∀ i, i < K y → WaitE win y (R (c + i))) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c (K y) ≤ S y := by
    intro c hc hw
    have h1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y)
      (pickO win y) R c (K y)
      (fun s hs hq => noDec_pickO P win y (R (c + s)) hy (hw s hs) (hK11 _) hws
        (fun hst => hhead y (c + s) (by omega) hy hst (hw s hs)) hb hq)
    have h2 := hDt c hc
    omega
  have hSA : ∀ c, c + K y + 2 ≤ t → (∀ i, i < K y → WaitA win y (R (c + i))) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e) R c (K y) ≤ S y := by
    intro c hc hw
    have hwe : ∀ i, i < K y → WaitE win y (R (c + i)) := by
      intro i hi
      obtain ⟨ha, hr, hd⟩ := hw i hi
      exact ⟨hr, hd, by simp [EngBA.hit, ha]⟩
    have h1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e)
      (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c (K y)
      (fun s hs hq => by
        have ht := (unarmed_ends win (R (c + s)) y (hw s hs).1).1
        show (noDecB (winA win (R (c + s)).armed) (R (c + s)).X.x.e
          && !(R (c + s)).tmo win y) = true
        rw [ht]
        simpa using hq)
    have h2 := hSG c hc hwe
    omega
  -- the decision two cycles back
  obtain ⟨D, hD2, hdec⟩ := runA_wb_back2 P win usb sreq isArm edge R hR y (h0m y) t hwb
  have haD : (R D).armed y = false := winA_unarmed win _ _ y hdec.2.1
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have haD1 : (R (D + 1)).armed y = false :=
    runA_armed_succ_false P win usb sreq isArm edge R hR y D haD
      (arms_false_of_st P isArm _ y (by rw [hidle]; decide))
  rcases last_armedA R y t with hnone | ⟨a, hat, haa, hafter⟩
  · -- no arming before t: from the start
    have hbd := wb_bound_relA P win usb sreq isArm edge R hR y (h0m y) (h0rel y)
      (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) t hwb hnone hfreeG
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
        rw [runA_armed_succ P win usb sreq isArm edge R hR, he, haa] at h1
        cases hm : (R a).arms P isArm y <;> simp [hm] at h1
    cases hh : (R a).hit y with
    | true =>
      -- the edge: released at now + 1, unarmed after
      obtain ⟨t', rfl⟩ : ∃ t', t = a + 1 + t' := ⟨t - (a + 1), by omega⟩
      have h0r : (R (a + 1)).X.x.e.now ≤ (R (a + 1)).X.rel y := by
        have := runA_rel_hit P win usb sreq isArm edge R hR y a hh
        have := runA_now P win usb sreq isArm edge R hR (a + 1)
        have := runA_now P win usb sreq isArm edge R hR a
        omega
      have hbd := wb_bound_relA P win usb sreq isArm edge (fun n => R (a + 1 + n))
        (isRunA_shift P win usb sreq isArm edge R hR (a + 1)) y
        (runA_notmid P win usb sreq isArm edge R hR h0 y a haa) h0r
        (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) t' hwb
        (fun n hn => hafter (a + 1 + n) (by omega) (by omega))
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
      omega
    | false =>
      -- the timeout: from the cycle after the arming writeback
      have htm : (R a).tmo win y = true := by
        unfold EngBA.ends at hend
        rw [hh] at hend
        simpa using hend
      obtain ⟨b, hba, hbu, hbarm⟩ := last_unarmedA R y (h0a y) a haa
      have hab : (R b).arms P isArm y = true := by
        have h1 := hbarm (b + 1) (by omega) (by omega)
        rw [runA_armed_succ P win usb sreq isArm edge R hR, hbu] at h1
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
        runA_ends_false P win usb sreq isArm edge R hR y (b + 1 + n)
          (hbarm (b + 1 + n + 1) (by omega) (by omega))
      have h0s : (R (b + 1)).X.x.e.st = .idle :=
        (runA_st P win usb sreq isArm edge R hR b).1.trans (stA_wb_idle P _ _ hwbb.1)
      -- released no earlier than b + 1: the ARM timed out, so its gap is the first case
      have h0r : (R (b + 1)).X.x.e.now ≤ (R (b + 1)).X.rel y := by
        have hIb := IH b (by omega) y hy hwbb
        have ht0 := tmo_of_wb win (R b) y hwbb.1
        have he0 := (unarmed_ends win (R b) y hbu).2
        obtain ⟨ftw, pet, k, h⟩ := hR b
        have hw := stepBT6_rel_wb P win usb sreq isArm edge ftw pet k (R b) y hwbb ht0 he0
        rw [← h] at hw
        have hr := rel_eq (R b).X y
        have hn1 := runA_now P win usb sreq isArm edge R hR (b + 1)
        have hn0 := runA_now P win usb sreq isArm edge R hR b
        rcases hgap y b hwbb with hg | ⟨_, hnt⟩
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
      have hbd := wb_bound_tmoA P win usb sreq isArm edge (fun n => R (b + 1 + n))
        (isRunA_shift P win usb sreq isArm edge R hR (b + 1)) y
        (fun h => h.1 h0s) h0r
        (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) f t' hwb
        (fun n hn => hbarm (b + 1 + n) (by omega) (by omega))
        hq' htm
        (fun n h1 h2 => hafter (b + 1 + n) (by omega) (by omega))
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

/-- **The per-lane bounds closed on K6's armed run, in span form** (piece 1d). Every writeback of a
live lane `y` lands within `K y + 2` of its release, given: an idle, released, unarmed start; the
scheduler's rules (`hwin`, (b′), `hws`, K11); each writeback's gap (`hgap`, 1c's form at
`K' = K y + 2`); the certificate's span (`hspan`, `hG`, `hK`); and the disarm count `hD` -- the
other lanes' picks while `y` is armed, `branch_budget._disarm_S`'s charge, in every `K y`-window
given the bounds on the writebacks before it. -/
theorem wb_closeA (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hhead : ∀ y n, P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true)
    (hK11 : ∀ n, K11At P win (R n).armed (R n).X.x.e)
    (K S m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      K y + 2 + 1 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hD : ∀ y c, (∀ x z, x < c + K y → P.live z = true → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + K z + 2) →
      cntA (pickO win y) R c (K y) ≤ S y)
    (hG : ∀ y z, z ≠ y → K y + K z ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y) :
    ∀ t y, P.live y = true → IsWB y (R t).X.x.e →
      (R t).X.x.e.now ≤ (R t).X.rel y + K y + 2 := by
  have key : ∀ N t, t < N → ∀ y, P.live y = true → IsWB y (R t).X.x.e →
      (R t).X.x.e.now ≤ (R t).X.rel y + K y + 2 := by
    intro N
    induction N with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
    | succ N ih =>
      intro t ht y hy hwb
      rcases Nat.lt_or_ge t N with htn | htn
      · exact ih t htn y hy hwb
      exact wb_stepA P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb hws hK11 K S m G
        hm1 hgap hspan hG hK t (fun t' h' => ih t' (by omega)) (fun y n _ => hhead y n) y hy hwb
        (fun c hc => hD y c (fun x z hx hz hxw => ih x (by omega) z hz hxw))
  intro t y hy hwb
  exact key (t + 1) t (Nat.lt_succ_self t) y hy hwb

omit hR in
theorem gsumA_skip (y : Lane) (gA : Nat → Nat) (a m : Nat) :
    ∀ d, (∀ i, i < d → cA P isArm R y gA (a + m + i) = 0) →
      gsumA P isArm R y gA a (m + d) = gsumA P isArm R y gA a m
  | 0, _ => rfl
  | d + 1, h => by
    have ih := gsumA_skip y gA a m d (fun i hi => h i (by omega))
    show gsumA P isArm R y gA a (m + d) + cA P isArm R y gA (a + (m + d)) = _
    rw [ih, show a + (m + d) = a + m + d by omega, h d (by omega), Nat.add_zero]

/-- A writeback of `y` whose arming does not end: the release moves by the gap, less the rebase's
cycle. -/
theorem runA_rel_wb2 (y : Lane) (n : Nat) (hw : IsWB y (R n).X.x.e)
    (ht : (R n).tmo win y = false) (he : (R n).ends win y = false) :
    (R n).X.rel y + (P.dly y + P.ext (R n).X.x.e.now y)
      ≤ (R (n + 1)).X.rel y + (if (R n).X.reb y = true then 1 else 0) := by
  obtain ⟨ftw, pet, k, h⟩ := hR n
  rw [h]
  obtain ⟨hts, hrb⟩ := stepBT6_ts_reb_q P win usb sreq isArm edge ftw pet k (R n) y ht he
  unfold tsNext at hts
  rw [if_pos ⟨hw.1, hw.2.symm⟩] at hts
  generalize stepBT6 P win usb sreq isArm edge ftw pet k (R n) = A' at hts hrb ⊢
  have hr0 := rel_eq (R n).X y
  have hr1 := rel_eq A'.X y
  have hb := rbit_le ((R n).X.reb y)
  by_cases hd : 0 < P.dly y + P.ext (R n).X.x.e.now y
  · rw [if_pos ⟨hw.1, hw.2.symm, hd⟩] at hrb
    rw [hrb] at hr1
    simp only [Bool.false_eq_true, if_false] at hr1
    omega
  · rw [if_neg (fun h' => hd h'.2.2)] at hrb
    rw [hrb] at hr1
    omega

/-- **The release chain on K6's armed run**: from a writeback of `y`, the release after `n` cycles
is at least the release then plus each writeback's contribution, an ARM's counted as its span gap
`gA` -- given `gA` within the writeback's own opening less the rebase's cycle (`hgw`: the timeout
path, whose pick keeps that release), and its edge no earlier than `gA` past its release, less one
(`hge`: the edge path). -/
theorem rel_chainA_ge (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (y : Lane) (gA : Nat → Nat) (a : Nat) (hwa : IsWB y (R a).X.x.e)
    (hgw : ∀ x, IsWB y (R x).X.x.e → (R x).arms P isArm y = true →
      gA x + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y)
    (hge : ∀ x, (R x).arms P isArm y = true →
      (R x).X.rel y + gA x ≤ edge (R x).X.x.e.now y + 1) :
    ∀ n, (R a).X.rel y + gsumA P isArm R y gA a n ≤ (R (a + n)).X.rel y := by
  have noWBa : ∀ i, (R i).armed y = true → ¬IsWB y (R i).X.x.e := fun i ha hw => by
    rw [runA_armed_wb P win usb sreq isArm edge R hR h0 y i hw] at ha
    cases ha
  have key : ∀ N, ∀ n, n < N →
      (R a).X.rel y + gsumA P isArm R y gA a n ≤ (R (a + n)).X.rel y := by
    intro N
    induction N with
    | zero => intro n hn; exact absurd hn (Nat.not_lt_zero n)
    | succ N ih =>
      intro n hn
      rcases Nat.lt_or_ge n N with hlt | hge'
      · exact ih n hlt
      · cases n with
        | zero => simp [gsumA]
        | succ k =>
          show _ ≤ (R (a + k + 1)).X.rel y
          have hstep : gsumA P isArm R y gA a (k + 1)
              = gsumA P isArm R y gA a k + cA P isArm R y gA (a + k) := rfl
          cases hh : (R (a + k)).hit y with
          | true =>
            have hh' := hh
            unfold EngBA.hit at hh'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hh'
            obtain ⟨ha, hnow⟩ := hh'
            obtain ⟨t0, ht0, harm0, hE0, hpers⟩ :=
              armed_originA P win usb sreq isArm edge R hR y (h0a y) (a + k) ha
            have ht0a : a ≤ t0 := by
              rcases Nat.lt_or_ge t0 a with hlt' | hge''
              · exact absurd hwa (noWBa a (hpers a hlt' (by omega)))
              · exact hge''
            have hwb0 : IsWB y (R t0).X.x.e := arms_wbA P isArm _ y harm0
            have hc0 : cA P isArm R y gA t0 = gA t0 := by
              unfold cA
              rw [if_pos hwb0, if_pos harm0]
            have hskip := gsumA_skip P isArm R y gA a (t0 - a + 1)
              (a + k + 1 - (t0 + 1)) (fun i hi => by
                unfold cA
                rw [if_neg (noWBa _ (hpers (a + (t0 - a + 1) + i) (by omega) (by omega)))])
            rw [show t0 - a + 1 + (a + k + 1 - (t0 + 1)) = k + 1 by omega] at hskip
            have hst0 : gsumA P isArm R y gA a (t0 - a + 1)
                = gsumA P isArm R y gA a (t0 - a) + cA P isArm R y gA (a + (t0 - a)) := rfl
            rw [show a + (t0 - a) = t0 by omega, hc0] at hst0
            have hih := ih (t0 - a) (by omega)
            rw [show a + (t0 - a) = t0 by omega] at hih
            have hg := hge t0 harm0
            have hts := runA_rel_hit P win usb sreq isArm edge R hR y (a + k) hh
            omega
          | false =>
            have hik := ih k (by omega)
            have hmono := runA_rel_nohit P win usb sreq isArm edge R hR y (a + k) hh
            by_cases hw : IsWB y (R (a + k)).X.x.e
            · have ht := tmo_of_wb win (R (a + k)) y hw.1
              have he : (R (a + k)).ends win y = false := by
                unfold EngBA.ends; rw [hh, ht]; rfl
              have hc : cA P isArm R y gA (a + k)
                  ≤ P.dly y + P.ext (R (a + k)).X.x.e.now y
                    - (if (R (a + k)).X.reb y = true then 1 else 0) := by
                unfold cA
                rw [if_pos hw]
                split
                · rename_i harm
                  have := hgw (a + k) hw harm
                  omega
                · exact Nat.le_refl _
              have h1 := runA_rel_wb2 P win usb sreq isArm edge R hR y (a + k) hw ht he
              omega
            · have hc : cA P isArm R y gA (a + k) = 0 := by
                unfold cA
                rw [if_neg hw]
              omega
  intro n
  exact key (n + 1) n (by omega)

end run

end

#print axioms noDec_pickO
#print axioms runA_reb_lt
#print axioms runA_notmid
#print axioms armed_originA
#print axioms dec_spanA
#print axioms wb_stepA
#print axioms wb_closeA
#print axioms rel_chainA_ge

end JLane
