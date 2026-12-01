import JLane.K6Tmo
/-!
# Option 2, S4c item 3, piece 1c -- `hnf` and `hfree` on K6's armed run (two kinds of flush)

On K6's armed run a lane's arming ends at its edge (`hit`) or at its timeout's pick (`tmo`); both
flush it (`stepBK6`'s `fl := A.ends`), but they move the release differently:

* **the edge** sets `ts` to the edge cycle with the rebase bit: the release is `now + 1`
  (`stepBT6_rel_hit`, as `HfreeR.rel_flush_runBK` on `runBK`);
* **the timeout** keeps `ts` and the bit (`keepTs`): the release is unchanged
  (`K6Tmo.stepBT6_rel_tmo`) -- it does not move past the pick;
* otherwise the release never decreases (`K6Tmo.runA_rel_step_q`).

So a cycle without an edge of `y` never lowers `y`'s release (`runA_rel_nohit`), and after an edge
the release stays past it (`rel_after_hitA`). The old engine's two facts carry over with the
flush read as **the edge**:

* `hnf_runA` -- no edge of `y` before `t` at or past `t`'s release (`HfreeR.hnf_runBK`'s form; a
  timeout there is not excluded, and none is needed: it does not move the release);
* `hfree_runA` -- every writeback `w + 2 < t` of `y` came before `t`'s release, from the closure's
  induction bound on `w` and `HrelA` (`HfreeR.hfree_runBK`'s form, `HrelR` with "no edge between"
  for "no flush between": the timeout's flush keeps the release `w` opened, so it needs no case).

`hrelA_of_gap` discharges `HrelA` per writeback: by its gap (`K' + 1 + reb ≤ dly + ext`, `K'` the
writeback's response bound -- lane-cert check 22's `gap ≥ Rr + 3` for a non-ARM word, S3's
`rr_room` for an FT ARM's `T`), or vacuously for an ARM not timed out before its next edge: armed
from the cycle after its writeback until then, and an armed lane is never decided.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- No lane times out during a writeback (a timeout is an idle cycle's pick). -/
theorem tmo_of_wb (A : EngBA) (l : Lane) (hw : A.X.x.e.st = .wb) : A.tmo win l = false := by
  unfold EngBA.tmo
  rw [hw]
  simp

/-- The arm register after one K6 cycle. -/
theorem armed_stepBT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (l : Lane) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).armed l
      = if A.ends win l = true then false else if A.arms P isArm l = true then true
        else A.armed l := rfl

/-- **The edge releases the lane the cycle after** (K4: `ts` the edge cycle, the bit set). -/
theorem stepBT6_rel_hit (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hh : A.hit y = true) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.rel y = A.X.x.e.now + 1 := by
  have h1 : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.ts y
      = (if A.tmo win y = true then A.X.x.e.ts y
         else if A.ends win y = true then A.X.base.e.now else tsNext P A.X.base.e y) := rfl
  have h2 : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.reb y
      = (if A.tmo win y = true then A.X.reb y
         else if A.ends win y = true then true
         else if A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ 0 < P.dly y + P.ext A.X.x.e.now y then false
         else A.X.reb y) := rfl
  have ht := hit_tmo_excl A win y hh
  have he : A.ends win y = true := by unfold EngBA.ends; rw [hh]; rfl
  rw [rel_eq, h1, h2, ht, he, base_e]
  rfl

/-- A writeback of `y` whose arming does not end this cycle opens `ts + dly + ext` (at least). -/
theorem stepBT6_rel_wb (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hw : IsWB y A.X.x.e) (ht : A.tmo win y = false) (he : A.ends win y = false) :
    A.X.x.e.ts y + P.dly y + P.ext A.X.x.e.now y
      ≤ (stepBT6 P win usb sreq isArm edge ftw pet k A).X.rel y := by
  obtain ⟨hts, _⟩ := stepBT6_ts_reb_q P win usb sreq isArm edge ftw pet k A y ht he
  unfold tsNext at hts
  rw [if_pos ⟨hw.1, hw.2.symm⟩] at hts
  rw [rel_eq, hts]
  omega

/-- **`hrel` in run coordinates on K6** (`HfreeR.HrelR` with "no edge of `y` between" for "no
flush between"): a writeback of `y` within its bound `K'`, with a later writeback of `y` and no
edge of `y` between, lands before the release it opens. -/
def HrelA (R : Nat → EngBA) (y : Lane) (K' : Nat) : Prop :=
  ∀ x x2, x < x2 → IsWB y (R x).X.x.e → IsWB y (R x2).X.x.e →
    (∀ j, x ≤ j → j < x2 → (R j).hit y = false) →
    (R x).X.x.e.now ≤ (R x).X.rel y + K' → (R x).X.x.e.now < (R (x + 1)).X.rel y

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

theorem runA_rel_hit (y : Lane) (n : Nat) (hh : (R n).hit y = true) :
    (R (n + 1)).X.rel y = (R n).X.x.e.now + 1 := by
  obtain ⟨ftw, pet, k, h⟩ := hR n
  rw [h]
  exact stepBT6_rel_hit P win usb sreq isArm edge ftw pet k (R n) y hh

/-- **Without an edge of `y` the release never decreases** (the timeout keeps it). -/
theorem runA_rel_nohit (y : Lane) (n : Nat) (hh : (R n).hit y = false) :
    (R n).X.rel y ≤ (R (n + 1)).X.rel y := by
  cases ht : (R n).tmo win y with
  | true => exact Nat.le_of_eq (runA_rel_tmo P win usb sreq isArm edge R hR y n ht).symm
  | false =>
    have he : (R n).ends win y = false := by unfold EngBA.ends; rw [hh, ht]; rfl
    exact (runA_rel_step_q P win usb sreq isArm edge R hR y n ht he).1

theorem runA_rel_mono_nohit (y : Lane) (a : Nat) :
    ∀ j, (∀ i, i < j → (R (a + i)).hit y = false) → (R a).X.rel y ≤ (R (a + j)).X.rel y
  | 0, _ => Nat.le_refl _
  | j + 1, h => Nat.le_trans (runA_rel_mono_nohit y a j (fun i hi => h i (by omega)))
      (runA_rel_nohit P win usb sreq isArm edge R hR y (a + j) (h j (by omega)))

/-- **After an edge, the release stays past it**, whatever follows. -/
theorem rel_after_hitA (y : Lane) (n : Nat) (hh : (R n).hit y = true) :
    ∀ d, (R n).X.x.e.now + 1 ≤ (R (n + 1 + d)).X.rel y
  | 0 => by
    have := runA_rel_hit P win usb sreq isArm edge R hR y n hh
    show _ ≤ (R (n + 1)).X.rel y
    omega
  | d + 1 => by
    have ih := rel_after_hitA y n hh d
    have hn := runA_now P win usb sreq isArm edge R hR n
    have hn2 := runA_now P win usb sreq isArm edge R hR (n + 1 + d)
    rw [show n + 1 + (d + 1) = n + 1 + d + 1 by omega]
    cases hh2 : (R (n + 1 + d)).hit y with
    | false => exact Nat.le_trans ih (runA_rel_nohit P win usb sreq isArm edge R hR y _ hh2)
    | true =>
      have := runA_rel_hit P win usb sreq isArm edge R hR y _ hh2
      omega

/-- **`hnf` on K6's armed run**: no edge of `y` before `t` at or past `t`'s release. -/
theorem hnf_runA (y : Lane) (t : Nat) :
    ∀ n, n < t → (R t).X.rel y ≤ (R n).X.x.e.now → (R n).hit y = false := by
  intro n hn hle
  cases hf : (R n).hit y with
  | false => rfl
  | true =>
    exfalso
    have := rel_after_hitA P win usb sreq isArm edge R hR y n hf (t - n - 1)
    rw [show n + 1 + (t - n - 1) = t by omega] at this
    omega

/-- Over a span from `w`: no edge of `y` throughout, or the release at the end is past `now w`. -/
theorem hit_or_clearA (y : Lane) (w : Nat) : ∀ d,
    (∀ j, w ≤ j → j < w + d → (R j).hit y = false) ∨
      (R w).X.x.e.now + 1 ≤ (R (w + d)).X.rel y
  | 0 => Or.inl (fun j h1 h2 => absurd h2 (by omega))
  | d + 1 => by
    have hnw := runA_now P win usb sreq isArm edge R hR w
    have hnd := runA_now P win usb sreq isArm edge R hR (w + d)
    rw [show w + (d + 1) = w + d + 1 by omega]
    rcases hit_or_clearA y w d with hc | hp
    · cases hf : (R (w + d)).hit y with
      | false =>
        left
        intro j h1 h2
        rcases Nat.lt_or_ge j (w + d) with hlt | hge
        · exact hc j h1 hlt
        · rw [show j = w + d by omega]; exact hf
      | true =>
        right
        have := runA_rel_hit P win usb sreq isArm edge R hR y (w + d) hf
        omega
    · right
      cases hf : (R (w + d)).hit y with
      | false => exact Nat.le_trans hp (runA_rel_nohit P win usb sreq isArm edge R hR y _ hf)
      | true =>
        have := runA_rel_hit P win usb sreq isArm edge R hR y (w + d) hf
        omega

/-- **`hfree` on K6's armed run**: given the bound `K'` on every earlier writeback of `y` (the
closure's induction) and `HrelA`, every writeback of `y` two or more cycles before writeback `t`
came before `t`'s release. -/
theorem hfree_runA (y : Lane) (K' t : Nat) (hwb : IsWB y (R t).X.x.e) (hrel : HrelA R y K')
    (hb : ∀ w, w < t → IsWB y (R w).X.x.e → (R w).X.x.e.now ≤ (R w).X.rel y + K') :
    ∀ w, w + 2 < t → IsWB y (R w).X.x.e → (R w).X.x.e.now < (R t).X.rel y := by
  intro w hw hwbw
  rcases hit_or_clearA P win usb sreq isArm edge R hR y w (t - w) with hnf | hpast
  · have hnf' : ∀ j, w ≤ j → j < t → (R j).hit y = false := fun j h1 h2 => hnf j h1 (by omega)
    have h1 := hrel w t (by omega) hwbw hwb hnf' (hb w (by omega) hwbw)
    have h2 := runA_rel_mono_nohit P win usb sreq isArm edge R hR y (w + 1) (t - (w + 1))
      (fun i hi => hnf' (w + 1 + i) (by omega) (by omega))
    rw [show w + 1 + (t - (w + 1)) = t by omega] at h2
    omega
  · rw [show w + (t - w) = t by omega] at hpast
    omega

/-- **`HrelA` from the words.** Each writeback of `y` meets its gap (`K' + 1` plus the rebase
bit, at most `dly + ext`), or arms `y` and is not timed out before its next edge -- then `y` is
armed until a later writeback's decision would be due, and an armed lane is never decided. -/
theorem hrelA_of_gap (y : Lane) (K' : Nat)
    (hgap : ∀ x, IsWB y (R x).X.x.e →
      K' + 1 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false)) :
    HrelA R y K' := by
  intro x x2 hxx hwb hwb2 hnh hb
  have ht0 := tmo_of_wb win (R x) y hwb.1
  have he0 : (R x).ends win y = false := by
    unfold EngBA.ends; rw [hnh x (Nat.le_refl x) hxx, ht0]; rfl
  rcases hgap x hwb with hg | ⟨harm, hnt⟩
  · obtain ⟨ftw, pet, k, h⟩ := hR x
    have hw := stepBT6_rel_wb P win usb sreq isArm edge ftw pet k (R x) y hwb ht0 he0
    rw [← h] at hw
    have hr := rel_eq (R x).X y
    omega
  · exfalso
    have hx2 : 2 ≤ x2 := by
      rcases (show x2 = 1 ∨ 2 ≤ x2 by omega) with h | h
      · exfalso
        rw [h] at hwb2
        have hd := (runA_wb_prev P win usb sreq isArm edge R hR y 0 hwb2).1
        have hx0 : x = 0 := by omega
        rw [hx0] at hwb
        rw [hwb.1] at hd
        cases hd
      · exact h
    obtain ⟨D, rfl⟩ : ∃ D, x2 = D + 2 := ⟨x2 - 2, by omega⟩
    have hdec := runA_wb_dec P win usb sreq isArm edge R hR y D hwb2
    have hD1 : x + 1 ≤ D := by
      rcases Nat.lt_or_ge D (x + 1) with hlt | hge
      · exfalso
        rcases (show D = x ∨ D + 1 = x by omega) with hE | hE
        · have h1 : (R D).X.x.e.st = .idle := hdec.1
          rw [hE, hwb.1] at h1
          cases h1
        · have hdr := (runA_dec_wb P win usb sreq isArm edge R hR y D hdec).1
          rw [hE, hwb.1] at hdr
          cases hdr
      · exact hge
    -- armed from x + 1 to D
    have hpers : ∀ j, x + 1 + j ≤ D → (R (x + 1 + j)).armed y = true := by
      intro j
      induction j with
      | zero =>
        intro _
        obtain ⟨ftw, pet, k, h⟩ := hR x
        show (R (x + 1)).armed y = true
        rw [h, armed_stepBT6, he0, harm]
        rfl
      | succ j ih =>
        intro hj
        have ha := ih (by omega)
        have hhm := hnh (x + 1 + j) (by omega) (by omega)
        have htm := hnt (x + 1 + j) (by omega) (fun i h1 h2 => hnh i h1 (by omega))
        have hem : (R (x + 1 + j)).ends win y = false := by
          unfold EngBA.ends; rw [hhm, htm]; rfl
        obtain ⟨ftw, pet, k, h⟩ := hR (x + 1 + j)
        show (R (x + 1 + j + 1)).armed y = true
        rw [h, armed_stepBT6, hem, if_neg Bool.false_ne_true, ha]
        split <;> rfl
    have ha := hpers (D - (x + 1)) (by omega)
    rw [show x + 1 + (D - (x + 1)) = D by omega] at ha
    have h1 := winA_unarmed win (R D).armed (R D).X.x.e y hdec.2.1
    rw [ha] at h1
    cases h1

end run

end

#print axioms stepBT6_rel_hit
#print axioms runA_rel_nohit
#print axioms rel_after_hitA
#print axioms hnf_runA
#print axioms hfree_runA
#print axioms hrelA_of_gap

end JLane
