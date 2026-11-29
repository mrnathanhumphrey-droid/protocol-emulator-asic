import JLane.K6Ready
import JLane.ArmW
/-!
# Option 2, S3 anchor -- the response bound on K6's armed run (Wilson 11-29, ruling 1)

The S3 lift prices an FT ARM's timeout from the ARM's writeback: the deadline is the ARM's
release plus its delay `T`, and the window `pc1_readyT6` needs (`23 + B < d`) starts the cycle
after the writeback. Wilson 11-29: the writeback's lateness must be a theorem on the run the
readiness proof lives on, not an assumption. This file carries the response bound of the armed
RTL-side run (`ArmW.wb_bound_rel`) to K6's armed run (`K6Arm.runBT6`): **every writeback of a
lane unarmed since the start lands within `K + 1` of its release**, given the window budget
counted along the run (`M` other-lane decisions, `S` idle cycles with no decision, in every
`K ≥ 3M + S + 3` window), each cycle with its own masked winner -- the same budget the
certificate prices (`branch_budget._decisions`, the lane's window bound `R`).

The step facts it needs are the dispatch view of K6's step -- the dispatch FSM is `step`'s with
the masked winner, the clock advances by one, and an unarmed lane's timestamp and rebase bit move
as `step`'s (an unarmed lane is neither hit nor timed out, so it is not flushed and its `ts` is
not kept). Everything else is the engine-level Lemma A (`LemmaAN.lemA_step_n`) and the dispatch
FSM's shape (`step_of_dec`, `step_drive`, `back_wb`, `back_drive`), as on `ArmW`.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- `R` is a run of K6's armed step, each cycle with its own inputs. -/
def IsRunBT6 (R : Nat → EngBA) : Prop :=
  ∀ n, ∃ ftw pet k, R (n + 1) = stepBT6 P win usb sreq isArm edge ftw pet k (R n)

theorem isRun_runBT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) :
    IsRunBT6 P win usb sreq isArm edge (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0) :=
  fun n => ⟨_, _, _, runBT6_succ P win usb sreq isArm edge ftwt pett kt n A0⟩

/-- `y` is decided this cycle, by the cycle's masked winner. -/
def DecA (y : Lane) (A : EngBA) : Prop := Dec (winA win A.armed) y A.X.x.e

instance (y : Lane) (A : EngBA) : Decidable (DecA win y A) :=
  inferInstanceAs (Decidable (Dec (winA win A.armed) y A.X.x.e))

/-- `y` waits this cycle: unarmed, released, not decided. -/
def WaitA (y : Lane) (A : EngBA) : Prop :=
  A.armed y = false ∧ A.X.rel y ≤ A.X.x.e.now ∧ ¬DecA win y A

/-- The count of cycles `c, …, c + n - 1` of `R` satisfying `Q`. -/
def cntA (Q : EngBA → Bool) (R : Nat → EngBA) (c : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cntA Q R c n + (if Q (R (c + n)) = true then 1 else 0)

/-! ### The dispatch view of one cycle -/

theorem stepBT6_st_step (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.st
        = (step P (winA win A.armed) A.X.x.e).st ∧
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.cur
        = (step P (winA win A.armed) A.X.x.e).cur :=
  stepBT6_disp P win usb sreq isArm edge ftw pet k A

theorem stepBT6_now (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.now = A.X.x.e.now + 1 := by
  have h : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.now = A.X.base.e.now + 1 := rfl
  rw [h, base_e]

theorem unarmed_ends (A : EngBA) (y : Lane) (ha : A.armed y = false) :
    A.tmo win y = false ∧ A.ends win y = false := by
  have hh : A.hit y = false := by simp [EngBA.hit, ha]
  have ht : A.tmo win y = false := by simp [EngBA.tmo, ha]
  exact ⟨ht, by simp [EngBA.ends, hh, ht]⟩

/-- An unarmed lane's timestamp and rebase bit move as `step`'s: it is not flushed (neither hit
nor timed out) and its `ts` is not kept. -/
theorem stepBT6_ts_reb (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (ha : A.armed y = false) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.ts y = tsNext P A.X.x.e y ∧
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.reb y
        = (if A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ 0 < P.dly y + P.ext A.X.x.e.now y then false
           else A.X.reb y) := by
  obtain ⟨ht, he⟩ := unarmed_ends win A y ha
  have h1 : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.ts y
      = (if A.tmo win y = true then A.X.x.e.ts y
         else if A.ends win y = true then A.X.base.e.now else tsNext P A.X.base.e y) := rfl
  have h2 : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.reb y
      = (if A.tmo win y = true then A.X.reb y
         else if A.ends win y = true then true
         else if A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ 0 < P.dly y + P.ext A.X.x.e.now y then false
         else A.X.reb y) := rfl
  rw [h1, h2, ht, he, base_e]
  simp only [Bool.false_eq_true, ↓reduceIte, and_self]

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

theorem runA_st (n : Nat) :
    (R (n + 1)).X.x.e.st = (step P (winA win (R n).armed) (R n).X.x.e).st ∧
      (R (n + 1)).X.x.e.cur = (step P (winA win (R n).armed) (R n).X.x.e).cur := by
  obtain ⟨ftw, pet, k, h⟩ := hR n
  rw [h]
  exact stepBT6_st_step P win usb sreq isArm edge ftw pet k (R n)

theorem runA_now : ∀ n, (R n).X.x.e.now = (R 0).X.x.e.now + n
  | 0 => rfl
  | n + 1 => by
    obtain ⟨ftw, pet, k, h⟩ := hR n
    rw [h, stepBT6_now, runA_now n]
    omega

/-- An unarmed lane's release: never decreases, flat off its writeback. -/
theorem runA_rel_step (y : Lane) (n : Nat) (ha : (R n).armed y = false) :
    (R n).X.rel y ≤ (R (n + 1)).X.rel y ∧
      (¬IsWB y (R n).X.x.e → (R (n + 1)).X.rel y = (R n).X.rel y) := by
  obtain ⟨ftw, pet, k, h⟩ := hR n
  rw [h]
  obtain ⟨hts, hrb⟩ := stepBT6_ts_reb P win usb sreq isArm edge ftw pet k (R n) y ha
  unfold tsNext at hts
  generalize stepBT6 P win usb sreq isArm edge ftw pet k (R n) = A' at hts hrb ⊢
  have hr0 := rel_eq (R n).X y
  have hr1 := rel_eq A'.X y
  by_cases hw : (R n).X.x.e.st = .wb ∧ y = (R n).X.x.e.cur
  · have hw' : IsWB y (R n).X.x.e := ⟨hw.1, hw.2.symm⟩
    have hts' : A'.X.x.e.ts y = (R n).X.x.e.ts y + P.dly y + P.ext (R n).X.x.e.now y := by
      rw [hts, if_pos hw]
    by_cases hd : 0 < P.dly y + P.ext (R n).X.x.e.now y
    · have hrb' : A'.X.reb y = false := by rw [hrb, if_pos ⟨hw.1, hw.2, hd⟩]
      rw [hrb'] at hr1
      have hb := rbit_le ((R n).X.reb y)
      refine ⟨?_, fun h' => absurd hw' h'⟩
      simp only [Bool.false_eq_true, if_false] at hr1; omega
    · have hrb' : A'.X.reb y = (R n).X.reb y := by
        rw [hrb, if_neg (fun h' => hd h'.2.2)]
      rw [hrb'] at hr1
      exact ⟨by omega, fun h' => absurd hw' h'⟩
  · have hts' : A'.X.x.e.ts y = (R n).X.x.e.ts y := by rw [hts, if_neg hw]
    have hrb' : A'.X.reb y = (R n).X.reb y := by
      rw [hrb, if_neg (fun h' => hw ⟨h'.1, h'.2.1⟩)]
    rw [hrb'] at hr1
    exact ⟨by omega, fun _ => by omega⟩

theorem runA_rel_mono2 (y : Lane) (a : Nat) :
    ∀ j, (∀ n, n < j → (R (a + n)).armed y = false) → (R a).X.rel y ≤ (R (a + j)).X.rel y
  | 0, _ => Nat.le_refl _
  | j + 1, ha => Nat.le_trans (runA_rel_mono2 y a j (fun n hn => ha n (by omega)))
      (runA_rel_step P win usb sreq isArm edge R hR y (a + j) (ha j (by omega))).1

theorem runA_dec_wb (y : Lane) (a : Nat) (h : DecA win y (R a)) :
    (R (a + 1)).X.x.e.st = .drive ∧ IsWB y (R (a + 2)).X.x.e := by
  obtain ⟨h1, h2⟩ := step_of_dec P (winA win (R a).armed) (R a).X.x.e y h
  obtain ⟨s1, c1⟩ := runA_st P win usb sreq isArm edge R hR a
  have hd : (R (a + 1)).X.x.e.st = .drive := s1.trans h1
  obtain ⟨h3, h4⟩ := step_drive P (winA win (R (a + 1)).armed) (R (a + 1)).X.x.e hd
  obtain ⟨s2, c2⟩ := runA_st P win usb sreq isArm edge R hR (a + 1)
  exact ⟨hd, s2.trans h3, (c2.trans h4).trans (c1.trans h2)⟩

theorem runA_wb_prev (y : Lane) (a : Nat) (hw : IsWB y (R (a + 1)).X.x.e) :
    (R a).X.x.e.st = .drive ∧ (R a).X.x.e.cur = y := by
  obtain ⟨s1, c1⟩ := runA_st P win usb sreq isArm edge R hR a
  obtain ⟨hst, hcur⟩ := hw
  rw [s1] at hst
  obtain ⟨hd, hc⟩ := back_wb P _ _ hst
  exact ⟨hd, hc.symm.trans (c1.symm.trans hcur)⟩

theorem runA_wb_dec (y : Lane) (a : Nat) (hw : IsWB y (R (a + 2)).X.x.e) : DecA win y (R a) := by
  obtain ⟨hd, hc⟩ := runA_wb_prev P win usb sreq isArm edge R hR y (a + 1) hw
  obtain ⟨s1, c1⟩ := runA_st P win usb sreq isArm edge R hR a
  rw [s1] at hd
  have hdec := back_drive P _ _ hd
  unfold DecA
  rw [← hc, c1]
  exact hdec

/-- A writeback of `y`, from a start where `y` is not in its own dispatch, is two cycles after
`y`'s decision. -/
theorem runA_wb_back2 (y : Lane) (h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y))
    (t : Nat) (hwb : IsWB y (R t).X.x.e) : ∃ s, t = s + 2 ∧ DecA win y (R s) := by
  match t, hwb with
  | 0, hwb => exact absurd ⟨by rw [hwb.1]; decide, hwb.2⟩ h0m
  | 1, hwb =>
    obtain ⟨hd, hc⟩ := runA_wb_prev P win usb sreq isArm edge R hR y 0 hwb
    exact absurd ⟨by rw [hd]; decide, hc⟩ h0m
  | s + 2, hwb => exact ⟨s, rfl, runA_wb_dec P win usb sreq isArm edge R hR y s hwb⟩

/-- **Lemma A along `R`**, each cycle with its own masked winner. -/
theorem runA_lemA (y : Lane) (c : Nat) :
    ∀ n, (∀ s, s < n → ¬DecA win y (R (c + s))) →
      3 * cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c n
        + cntA (fun A => noDecB (winA win A.armed) A.X.x.e) R c n + ph (R c).X.x.e.st
        = n + ph (R (c + n)).X.x.e.st
  | 0, _ => by simp [cntA]
  | n + 1, hnd => by
    have ih := runA_lemA y c n (fun s hs => hnd s (by omega))
    have h1 := lemA_step_n P (winA win (R (c + n)).armed) y (R (c + n)).X.x.e (hnd n (by omega))
    rw [← (runA_st P win usb sreq isArm edge R hR (c + n)).1] at h1
    show 3 * (cntA _ R c n + (if decOther (winA win (R (c + n)).armed) y (R (c + n)).X.x.e = true
        then 1 else 0))
      + (cntA _ R c n + (if noDecB (winA win (R (c + n)).armed) (R (c + n)).X.x.e = true
        then 1 else 0)) + ph (R c).X.x.e.st = n + 1 + ph (R (c + n + 1)).X.x.e.st
    omega

/-- **The response bound on K6's armed run, anchored at the release** (S3's pricing anchor):
every writeback of a lane unarmed since a start where it is not in its own dispatch and released
no earlier than `now` lands within `K + 1` of its release, given the window budget. -/
theorem wb_bound_relA (y : Lane) (h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y))
    (h0rel : (R 0).X.x.e.now ≤ (R 0).X.rel y)
    (M S K : Nat) (hK : 3 * M + S + 3 ≤ K)
    (t : Nat) (hwb : IsWB y (R t).X.x.e)
    (hun : ∀ n, n < t → (R n).armed y = false)
    (hfree : ∀ w, w + 2 < t → IsWB y (R w).X.x.e → (R w).X.x.e.now < (R t).X.rel y)
    (hM : ∀ c, c + K + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c K ≤ M)
    (hS : ∀ c, c + K + 2 ≤ t → (∀ i, i < K → WaitA win y (R (c + i))) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e) R c K ≤ S) :
    (R t).X.x.e.now ≤ (R t).X.rel y + K + 1 := by
  obtain ⟨D, rfl, hdec⟩ := runA_wb_back2 P win usb sreq isArm edge R hR y h0m t hwb
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have hdrive := (runA_dec_wb P win usb sreq isArm edge R hR y D hdec).1
  have t1 := (runA_rel_step P win usb sreq isArm edge R hR y D (hun D (by omega))).2
    (not_wb_of_st y _ (by rw [hidle]; decide))
  have t2 := (runA_rel_step P win usb sreq isArm edge R hR y (D + 1) (hun (D + 1) (by omega))).2
    (not_wb_of_st y _ (by rw [hdrive]; decide))
  have hrel2 : (R (D + 2)).X.rel y = (R D).X.rel y := t2.trans t1
  have hnow := runA_now P win usb sreq isArm edge R hR
  rw [hrel2, hnow (D + 2)]
  rw [hrel2] at hfree
  by_cases hfit : (R 0).X.x.e.now + D + 1 ≤ (R D).X.rel y + K
  · omega
  · exfalso
    have hr0 := runA_rel_mono2 P win usb sreq isArm edge R hR y 0 D (fun n hn => hun _ (by omega))
    rw [Nat.zero_add] at hr0
    obtain ⟨c, rfl⟩ : ∃ c, D = c + K := ⟨D - K, by omega⟩
    have noWB : ∀ w, c ≤ w → w < c + K → ¬IsWB y (R w).X.x.e := by
      intro w hcw hwD hw
      have h1 := hfree w (by omega) hw
      have h2 := hnow w
      omega
    have hnd : ∀ s, s < K → ¬DecA win y (R (c + s)) := by
      intro s hs hds
      obtain ⟨hd1, hw2⟩ := runA_dec_wb P win usb sreq isArm edge R hR y (c + s) hds
      rcases Nat.lt_or_ge (c + s + 2) (c + K) with hlt | hge
      · exact noWB (c + s + 2) (by omega) hlt hw2
      · have : c + K = c + s + 1 ∨ c + K = c + s + 2 := by omega
        rcases this with h | h
        · rw [h, hd1] at hidle; cases hidle
        · rw [h, hw2.1] at hidle; cases hidle
    have hA := runA_lemA P win usb sreq isArm edge R hR y c K hnd
    have hm := hM c (by omega)
    have hs := hS c (by omega) (fun i hi => by
      refine ⟨hun _ (by omega), ?_, hnd i hi⟩
      have hmo := runA_rel_mono2 P win usb sreq isArm edge R hR y (c + i) (K - i)
        (fun n hn => hun _ (by omega))
      have e : c + i + (K - i) = c + K := by omega
      rw [e] at hmo
      have := hnow (c + i)
      omega)
    have h2 := ph_le (R c).X.x.e.st
    omega

end run

/-! ### The anchor in the lift's form -/

/-- **The FT ARM's writeback against its deadline** (S3's margin). On a run of K6's armed step,
at the ARM's arming writeback `t` of `y` (its release `rel`, the delay `dly + ext` it adds to `y`'s
timestamp at that writeback): with the writeback within `Rr` of the release (`wb_bound_relA`, `Rr =
K + 1`), the cycle after the writeback is at most `rel + Rr + 1` and the new timestamp -- the
timeout's earliest deadline -- is `ts + dly + ext ≥ rel - 1 + dly + ext`. So the window from the
cycle after the writeback to the deadline has `d ≥ (dly + ext) - Rr - 2` cycles: the `- 2` is the
rebase bit (`rel ≤ ts + 1`) and the window's start one cycle past the writeback. -/
theorem ft_window_margin (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
    (y : Lane) (t Rr : Nat) (hwb : IsWB y (R t).X.x.e) (ha : (R t).armed y = false)
    (hRr : (R t).X.x.e.now ≤ (R t).X.rel y + Rr) :
    (R (t + 1)).X.x.e.ts y + Rr + 2
      ≥ (R (t + 1)).X.x.e.now + (P.dly y + P.ext (R t).X.x.e.now y) := by
  obtain ⟨ftw, pet, k, h⟩ := hR t
  have hnow : (R (t + 1)).X.x.e.now = (R t).X.x.e.now + 1 := by
    rw [h, stepBT6_now]
  have hts : (R (t + 1)).X.x.e.ts y = (R t).X.x.e.ts y + P.dly y + P.ext (R t).X.x.e.now y := by
    rw [h, (stepBT6_ts_reb P win usb sreq isArm edge ftw pet k (R t) y ha).1]
    unfold tsNext
    rw [if_pos ⟨hwb.1, hwb.2.symm⟩]
  have hr := rel_eq (R t).X y
  have hb := rbit_le ((R t).X.reb y)
  omega

end

#print axioms stepBT6_ts_reb
#print axioms runA_rel_step
#print axioms runA_lemA
#print axioms wb_bound_relA
#print axioms ft_window_margin

end JLane
