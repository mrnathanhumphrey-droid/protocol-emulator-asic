import JLane.K6Count
import JLane.SchedK11
/-!
# Option 2, S4c item 3, piece 1b -- the response bound across an FT timeout (the disarm cycle)

On K6's armed run a FALLTHROUGH ARM's timeout fires at the scheduler's **pick** (`EngBA.tmo`: armed,
released, idle, `win` names it, no edge). The pick keeps the lane's release (`keepTs`: `ts` and the
rebase bit), and the mask drops the pick (`winA`), so the cycle is idle with no decision. The
certificate charges it as one extra response cycle on PC+1 (`lane_cert.certificate`'s `xr = 1`,
`branch_budget`: "the timeout's decision only disarms, so PC+1 waits one more decision").

`wb_bound_tmoA` is that charge on any run of K6's armed step: the lane armed from the start of
the run, quiet (no edge, no timeout) before the pick `f`, unarmed after it; then its next writeback
`t` lands within **`K + 2`** of its (kept) release -- one past `wb_bound_relA`'s `K + 1` -- under
the **same** window budget: `M` other-lane decisions and `S` undecided idle cycles other than the
pick in every `K`-cycle window where `y` waits (`WaitE`: released, undecided, no edge), `K ≥ 3M +
S + 3`. No window is widened.

The proof: if `t` were later, `y` waits released and undecided through the `K + 1` cycles before
its decision `D` (armed and masked to `f`, unarmed after). The pick is the only timeout there
(`tmo` needs `y` armed), so a `K`-window holds at most `S + 1` undecided cycles. Lemma A
(`runA_lemA`) on the window `[D - K, D)` gives a contradiction unless it starts in another lane's
DRIVE (phase 2); then the window `[D - K - 1, D - 1)` starts at that lane's idle decision
(phase 0) and gives it. The release is flat through the armed stretch and the pick
(`runA_rel_step_q`, `runA_rel_tmo`), and monotone after.
-/
namespace JLane

/-- **Two predicates covering a third count at least as much.** -/
theorem cntA_or_le (Q Q1 Q2 : EngBA → Bool) (R : Nat → EngBA) (c : Nat)
    (h : ∀ s, Q (R (c + s)) = true → Q1 (R (c + s)) = true ∨ Q2 (R (c + s)) = true) :
    ∀ n, cntA Q R c n ≤ cntA Q1 R c n + cntA Q2 R c n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := cntA_or_le Q Q1 Q2 R c h n
    rw [cntA_succ, cntA_succ, cntA_succ]
    by_cases h0 : Q (R (c + n)) = true
    · rw [if_pos h0]
      rcases h n h0 with h1 | h2
      · rw [if_pos h1]; split <;> omega
      · rw [if_pos h2]; split <;> omega
    · rw [if_neg h0]; split <;> split <;> omega

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- `y` waits this cycle, armed or not: released, undecided, no edge. -/
def WaitE (y : Lane) (A : EngBA) : Prop :=
  A.X.rel y ≤ A.X.x.e.now ∧ ¬DecA win y A ∧ A.hit y = false

/-- `y`'s timestamp and rebase bit when its arming does not end this cycle (unarmed, or armed
with no edge and no timeout): as `step`'s. -/
theorem stepBT6_ts_reb_q (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (ht : A.tmo win y = false) (he : A.ends win y = false) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.ts y = tsNext P A.X.x.e y ∧
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.reb y
        = (if A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ 0 < P.dly y + P.ext A.X.x.e.now y then false
           else A.X.reb y) := by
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

/-- **The pick keeps the release** (`keepTs`: `ts` and the rebase bit). -/
theorem stepBT6_rel_tmo (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (ht : A.tmo win y = true) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.rel y = A.X.rel y := by
  have h1 : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.ts y
      = (if A.tmo win y = true then A.X.x.e.ts y
         else if A.ends win y = true then A.X.base.e.now else tsNext P A.X.base.e y) := rfl
  have h2 : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.reb y
      = (if A.tmo win y = true then A.X.reb y
         else if A.ends win y = true then true
         else if A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ 0 < P.dly y + P.ext A.X.x.e.now y then false
         else A.X.reb y) := rfl
  rw [rel_eq, rel_eq, h1, h2, ht, if_pos rfl, if_pos rfl]

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

/-- The release of a lane whose arming does not end this cycle: never decreases, flat off its
writeback. -/
theorem runA_rel_step_q (y : Lane) (n : Nat) (ht : (R n).tmo win y = false)
    (he : (R n).ends win y = false) :
    (R n).X.rel y ≤ (R (n + 1)).X.rel y ∧
      (¬IsWB y (R n).X.x.e → (R (n + 1)).X.rel y = (R n).X.rel y) := by
  obtain ⟨ftw, pet, k, h⟩ := hR n
  rw [h]
  obtain ⟨hts, hrb⟩ := stepBT6_ts_reb_q P win usb sreq isArm edge ftw pet k (R n) y ht he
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

/-- The pick keeps the release, along `R`. -/
theorem runA_rel_tmo (y : Lane) (n : Nat) (ht : (R n).tmo win y = true) :
    (R (n + 1)).X.rel y = (R n).X.rel y := by
  obtain ⟨ftw, pet, k, h⟩ := hR n
  rw [h]
  exact stepBT6_rel_tmo P win usb sreq isArm edge ftw pet k (R n) y ht

/-- **The response bound across an FT timeout** (piece 1b; the certificate's `xr = 1`). `y` is
armed from the run's start through the pick `f` (no edge, no timeout before it), times out at `f`,
and is unarmed after; its writeback `t` lands within `K + 2` of its release, given the window
budget with the pick left out of `S`. -/
theorem wb_bound_tmoA (y : Lane) (h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y))
    (h0rel : (R 0).X.x.e.now ≤ (R 0).X.rel y)
    (M S K : Nat) (hK : 3 * M + S + 3 ≤ K)
    (f t : Nat) (hwb : IsWB y (R t).X.x.e)
    (harm : ∀ n, n ≤ f → (R n).armed y = true)
    (hq : ∀ n, n < f → (R n).hit y = false ∧ (R n).tmo win y = false)
    (htm : (R f).tmo win y = true)
    (hun : ∀ n, f < n → n < t → (R n).armed y = false)
    (hfree : ∀ w, w + 2 < t → IsWB y (R w).X.x.e → (R w).X.x.e.now < (R t).X.rel y)
    (hM : ∀ c, c + K + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c K ≤ M)
    (hS : ∀ c, c + K + 2 ≤ t → (∀ i, i < K → WaitE win y (R (c + i))) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c K ≤ S) :
    (R t).X.x.e.now ≤ (R t).X.rel y + K + 2 := by
  have hnow := runA_now P win usb sreq isArm edge R hR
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
      have := runA_rel_tmo P win usb sreq isArm edge R hR y f htm
      exact ⟨by omega, fun _ => this⟩
    · obtain ⟨a, b⟩ := hends m hm hmf
      exact runA_rel_step_q P win usb sreq isArm edge R hR y m a b
  have hmono : ∀ a j, a + j ≤ t → (R a).X.rel y ≤ (R (a + j)).X.rel y := by
    intro a j
    induction j with
    | zero => intro _; exact Nat.le_refl _
    | succ j ih =>
      intro hj
      exact Nat.le_trans (ih (by omega)) (hstep (a + j) (by omega)).1
  -- the decision two cycles back, after the pick
  obtain ⟨D, rfl, hdec⟩ := runA_wb_back2 P win usb sreq isArm edge R hR y h0m t hwb
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have hdrive := (runA_dec_wb P win usb sreq isArm edge R hR y D hdec).1
  have hDf : f < D := by
    rcases Nat.lt_or_ge f D with h | h
    · exact h
    · exfalso
      have h1 := winA_unarmed win (R D).armed (R D).X.x.e y hdec.2.1
      rw [harm D h] at h1
      cases h1
  have t1 := (runA_rel_step P win usb sreq isArm edge R hR y D (hun D hDf (by omega))).2
    (not_wb_of_st y _ (by rw [hidle]; decide))
  have t2 := (runA_rel_step P win usb sreq isArm edge R hR y (D + 1) (hun (D + 1) (by omega)
    (by omega))).2 (not_wb_of_st y _ (by rw [hdrive]; decide))
  have hrel2 : (R (D + 2)).X.rel y = (R D).X.rel y := t2.trans t1
  rw [hrel2, hnow (D + 2)]
  rw [hrel2] at hfree
  by_cases hfit : (R 0).X.x.e.now + D ≤ (R D).X.rel y + K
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
      obtain ⟨hd1, hw2⟩ := runA_dec_wb P win usb sreq isArm edge R hR y (c + s) hds
      rcases Nat.lt_or_ge (c + s + 2) (c + K + 1) with hlt | hge
      · exact noWB (c + s + 2) (by omega) hlt hw2
      · rcases (show c + K + 1 = c + s + 1 ∨ c + K + 1 = c + s + 2 by omega) with h | h
        · rw [h, hd1] at hidle; cases hidle
        · rw [h, hw2.1] at hidle; cases hidle
    have hwait : ∀ i, i < K + 1 → WaitE win y (R (c + i)) := by
      intro i hi
      refine ⟨?_, hnd i hi, hhit (c + i) (by omega)⟩
      have hm := hmono (c + i) (K + 1 - i) (by omega)
      rw [show c + i + (K + 1 - i) = c + K + 1 by omega] at hm
      have := hnow (c + i)
      omega
    -- at most one pick in a window, so at most S + 1 undecided idle cycles
    have hnD : ∀ c', c' + K + 2 ≤ c + K + 1 + 2 → (∀ i, i < K → WaitE win y (R (c' + i))) →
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
        obtain ⟨s1, _⟩ := runA_st P win usb sreq isArm edge R hR c
        rw [hst] at s1
        exact (back_drive P _ _ s1.symm).1
      have hA := runA_lemA P win usb sreq isArm edge R hR y c K (fun s hs => hnd s (by omega))
      rw [hc0] at hA
      have hm := hM c (by omega)
      have hs := hnD c (by omega) (fun i hi => hwait i (by omega))
      omega
    | idle =>
      have hA := runA_lemA P win usb sreq isArm edge R hR y (c + 1) K (fun s hs => by
        have := hnd (s + 1) (by omega)
        rwa [show c + (s + 1) = c + 1 + s by omega] at this)
      rw [hst] at hA
      have hm := hM (c + 1) (by omega)
      have hs := hnD (c + 1) (by omega) (fun i hi => by
        have := hwait (i + 1) (by omega)
        rwa [show c + (i + 1) = c + 1 + i by omega] at this)
      omega
    | wb =>
      have hA := runA_lemA P win usb sreq isArm edge R hR y (c + 1) K (fun s hs => by
        have := hnd (s + 1) (by omega)
        rwa [show c + (s + 1) = c + 1 + s by omega] at this)
      rw [hst] at hA
      have hm := hM (c + 1) (by omega)
      have hs := hnD (c + 1) (by omega) (fun i hi => by
        have := hwait (i + 1) (by omega)
        rwa [show c + (i + 1) = c + 1 + i by omega] at this)
      omega

end run

end

#print axioms cntA_or_le
#print axioms stepBT6_rel_tmo
#print axioms runA_rel_step_q
#print axioms wb_bound_tmoA

end JLane
