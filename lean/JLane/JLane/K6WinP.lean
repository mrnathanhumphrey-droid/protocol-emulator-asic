import JLane.K6InvP
/-!
# a2/dstar re-host, stage R2a -- Lemma A and the window bound on the RTL-side run

The counting layer of K6's closures (`cntA`, Lemma A, the decision counts) reads a state through
its masked winner `winA win A.armed`. On the RTL-side run the mask is `armed || halt`
(`EngBP.mask`). `viewA` is the RTL-side state seen as an `EngBA` whose `armed` is that mask, so
every count, decision (`DecA` on the view is `DecBP`) and wait (`WaitA`) of the K6 layer reads the
RTL-side dispatcher exactly, and `K6Count`'s lemmas apply unchanged to `fun n => viewA (R n)`.

* `viewA`, `decA_viewA` -- the view, and its decisions are the RTL-side run's;
* `runP_wb_back2`, `runP_lemA` -- a writeback two cycles after its decision; Lemma A along the
  RTL-side run, each cycle with its own mask;
* **`wb_bound_relP`** -- `K6Resp.wb_bound_relA` on the RTL-side run: a writeback of a lane neither
  armed nor halted since the start lands within `K + 1` of its release, given the window budget
  (`hM`, `hS`) counted on the view.
-/
namespace JLane

/-- The RTL-side state as an `EngBA` whose `armed` is the dispatcher's mask (armed or halted). -/
def viewA (B : EngBP) : EngBA := { B.A with armed := B.mask }

theorem viewA_X (B : EngBP) : (viewA B).X = B.A.X := rfl

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

theorem decA_viewA (y : Lane) (B : EngBP) : DecA win y (viewA B) ↔ DecBP win y B := Iff.rfl

section run
variable (R : Nat → EngBP) (hR : IsRunBP6 P win usb sreq isArm edge isFT offW ntW isPark hdW R)
include hR

theorem runP_wb_back2 (y : Lane) (h0m : ¬((R 0).A.X.x.e.st ≠ .idle ∧ (R 0).A.X.x.e.cur = y))
    (t : Nat) (hwb : IsWB y (R t).A.X.x.e) : ∃ s, t = s + 2 ∧ DecBP win y (R s) := by
  match t, hwb with
  | 0, hwb => exact absurd ⟨by rw [hwb.1]; decide, hwb.2⟩ h0m
  | 1, hwb =>
    obtain ⟨hd, hc⟩ := runP_wb_prev P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y 0 hwb
    exact absurd ⟨by rw [hd]; decide, hc⟩ h0m
  | s + 2, hwb => exact ⟨s, rfl, runP_wb_dec P win usb sreq isArm edge isFT offW ntW isPark hdW
      R hR y s hwb⟩

/-- **Lemma A along the RTL-side run**, each cycle with its own mask (counted on the view). -/
theorem runP_lemA (y : Lane) (c : Nat) :
    ∀ n, (∀ s, s < n → ¬DecBP win y (R (c + s))) →
      3 * cntA (fun A => decOther (winA win A.armed) y A.X.x.e) (fun m => viewA (R m)) c n
        + cntA (fun A => noDecB (winA win A.armed) A.X.x.e) (fun m => viewA (R m)) c n
        + ph (R c).A.X.x.e.st
        = n + ph (R (c + n)).A.X.x.e.st
  | 0, _ => by simp [cntA]
  | n + 1, hnd => by
    have ih := runP_lemA y c n (fun s hs => hnd s (by omega))
    have h1 := lemA_step_n P (winA win (R (c + n)).mask) y (R (c + n)).A.X.x.e (hnd n (by omega))
    have h1' : 3 * (if decOther (winA win (R (c + n)).mask) y (R (c + n)).A.X.x.e = true then 1 else 0)
        + (if noDecB (winA win (R (c + n)).mask) (R (c + n)).A.X.x.e = true then 1 else 0)
        + ph (R (c + n)).A.X.x.e.st = 1 + ph (R (c + n + 1)).A.X.x.e.st := by
      rw [(runP_st P win usb sreq isArm edge isFT offW ntW isPark hdW R hR (c + n)).1]
      exact h1
    show 3 * (cntA _ (fun m => viewA (R m)) c n
        + (if decOther (winA win (R (c + n)).mask) y (R (c + n)).A.X.x.e = true then 1 else 0))
      + (cntA _ (fun m => viewA (R m)) c n
        + (if noDecB (winA win (R (c + n)).mask) (R (c + n)).A.X.x.e = true then 1 else 0))
      + ph (R c).A.X.x.e.st = n + 1 + ph (R (c + n + 1)).A.X.x.e.st
    omega

/-- **`K6Resp.wb_bound_relA` on the RTL-side run.** -/
theorem wb_bound_relP (y : Lane) (h0m : ¬((R 0).A.X.x.e.st ≠ .idle ∧ (R 0).A.X.x.e.cur = y))
    (h0rel : (R 0).A.X.x.e.now ≤ (R 0).A.X.rel y)
    (M S K : Nat) (hK : 3 * M + S + 3 ≤ K)
    (t : Nat) (hwb : IsWB y (R t).A.X.x.e)
    (hun : ∀ n, n < t → (R n).A.armed y = false) (hnh : ∀ n, n < t → (R n).halt y = false)
    (hfree : ∀ w, w + 2 < t → IsWB y (R w).A.X.x.e → (R w).A.X.x.e.now < (R t).A.X.rel y)
    (hM : ∀ c, c + K + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) (fun m => viewA (R m)) c K ≤ M)
    (hS : ∀ c, c + K + 2 ≤ t → (∀ i, i < K → WaitA win y (viewA (R (c + i)))) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e) (fun m => viewA (R m)) c K ≤ S) :
    (R t).A.X.x.e.now ≤ (R t).A.X.rel y + K + 1 := by
  obtain ⟨D, rfl, hdec⟩ := runP_wb_back2 P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y
    h0m t hwb
  have hidle : (R D).A.X.x.e.st = .idle := hdec.1
  have hdrive := (runP_dec_wb P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y D hdec).1
  have t1 := (runP_rel_step P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y D
    (hun D (by omega))).2 (not_wb_of_st y _ (by rw [hidle]; decide))
  have t2 := (runP_rel_step P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y (D + 1)
    (hun (D + 1) (by omega))).2 (not_wb_of_st y _ (by rw [hdrive]; decide))
  have hrel2 : (R (D + 2)).A.X.rel y = (R D).A.X.rel y := t2.trans t1
  have hnow := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW R hR
  rw [hrel2, hnow (D + 2)]
  rw [hrel2] at hfree
  by_cases hfit : (R 0).A.X.x.e.now + D + 1 ≤ (R D).A.X.rel y + K
  · omega
  · exfalso
    have hr0 := runP_rel_mono2 P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y 0 D
      (fun n hn => hun _ (by omega))
    rw [Nat.zero_add] at hr0
    obtain ⟨c, rfl⟩ : ∃ c, D = c + K := ⟨D - K, by omega⟩
    have noWB : ∀ w, c ≤ w → w < c + K → ¬IsWB y (R w).A.X.x.e := by
      intro w hcw hwD hw
      have h1 := hfree w (by omega) hw
      have h2 := hnow w
      omega
    have hnd : ∀ s, s < K → ¬DecBP win y (R (c + s)) := by
      intro s hs hds
      obtain ⟨hd1, hw2⟩ := runP_dec_wb P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y
        (c + s) hds
      rcases Nat.lt_or_ge (c + s + 2) (c + K) with hlt | hge
      · exact noWB (c + s + 2) (by omega) hlt hw2
      · have : c + K = c + s + 1 ∨ c + K = c + s + 2 := by omega
        rcases this with h | h
        · rw [h, hd1] at hidle; cases hidle
        · rw [h, hw2.1] at hidle; cases hidle
    have hA := runP_lemA P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y c K hnd
    have hm := hM c (by omega)
    have hs := hS c (by omega) (fun i hi => by
      refine ⟨?_, ?_, hnd i hi⟩
      · show (R (c + i)).mask y = false
        unfold EngBP.mask
        rw [hun _ (by omega), hnh _ (by omega)]
        rfl
      · have hmo := runP_rel_mono2 P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y
          (c + i) (K - i) (fun n hn => hun _ (by omega))
        have e : c + i + (K - i) = c + K := by omega
        rw [e] at hmo
        have := hnow (c + i)
        show (R (c + i)).A.X.rel y ≤ (R (c + i)).A.X.x.e.now
        omega)
    have h2 := ph_le (R c).A.X.x.e.st
    omega

end run

end

#print axioms runP_lemA
#print axioms wb_bound_relP

end JLane
