import JLane.K6HeadClose
/-!
# Step 2b (12-15, Lean audit) -- late words: the closure and the head with lateness

`K6HeadClose` proves the head at release (`hhead`) and the closure without it for a lane whose
certificate has lateness 0. `lane_cert.certificate` makes some words LATE (`lat[w] > 0`): released
before their refill lands, so the lane waits released with an empty head -- `hhead` is false there.
This file closes the same joint induction with lateness.

**The lateness.** `lat y n` is the lateness of `y`'s word at cycle `n`: a function the program
supplies (lane_cert's `lat[w]` of the word at `y`'s head), constant off `y`'s retirements and edges
(`hlat`). Lateness is charged to the word's OWN response by moving the start of its wait, not by
widening the window:

* **the bound** (`wb_closeA_D_late`): every writeback of a live lane `y` at `t` lands within
  `release + lat y t + K y + 2` (`wb_closeA_D_head`'s `K y + 2`, plus the lateness) -- lane_cert's
  `Rr = lat + rbase`;
* **the window argument** (`wb_bound_relAL`, `wb_bound_tmoAL`): if the writeback were later, the
  last `K`-window before the decision starts at or past `release + lat`, where `y` is ready AND
  its head has landed, so the window budget `hK` (`3 M + S + 3 ≤ K`) is unchanged;
* **the head** (`head_late_K6`): a waiting lane's head is valid once it is armed (S3b's window,
  `head_armed_wait6`, unchanged) or `lat` past its release (`head_wait_certL`: L3 with the
  certificate's response `Rr x = K + 1 + lat x` and lateness `L x = lat (x + 1)`, the word after
  the retirement at `x`; `CertT.hlate` from `release + lat ≤ now`);
* **the other lanes**: `z`'s writebacks land up to `lat z` later, so the span rule needs
  `K y + K z + lat z ≤ G z` (`hG`, `branch_budget._decisions`' `span_min(m) ≥ K + 1 + rmax z` with
  `rmax` lateness included), and `hspan` / `hgap` take the late bound.

With `lat = 0` every premise is `wb_closeA_D_head`'s. The window lemmas are `K6Resp` / `K6Tmo` /
`K6Free` / `K6Close` / `K6Disarm`'s with the lateness carried (suffix `L`); nothing existing moves.
-/
namespace JLane

/-- **`HrelA` with a per-writeback bound** (`K6Free.HrelA` at `Kf x` for the writeback at `x`). -/
def HrelAL (R : Nat → EngBA) (y : Lane) (Kf : Nat → Nat) : Prop :=
  ∀ x x2, x < x2 → IsWB y (R x).X.x.e → IsWB y (R x2).X.x.e →
    (∀ j, x ≤ j → j < x2 → (R j).hit y = false) →
    (R x).X.x.e.now ≤ (R x).X.rel y + Kf x → (R x).X.x.e.now < (R (x + 1)).X.rel y

/-- A function with no step over a stretch is constant across it. -/
theorem lam_const (lat : Nat → Nat) (a : Nat) :
    ∀ k, (∀ j, j < k → lat (a + j + 1) = lat (a + j)) → lat (a + k) = lat a
  | 0, _ => rfl
  | k + 1, h => by
    rw [show a + (k + 1) = a + k + 1 by omega, h k (by omega)]
    exact lam_const lat a k (fun j hj => h j (by omega))

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

/-- **`hfree_runA` with a per-writeback bound** `Kf w` (the late closure's `K y + lat y w + 2`). -/
theorem hfree_runAL (y : Lane) (Kf : Nat → Nat) (t : Nat) (hwb : IsWB y (R t).X.x.e)
    (hrel : HrelAL R y Kf)
    (hb : ∀ w, w < t → IsWB y (R w).X.x.e → (R w).X.x.e.now ≤ (R w).X.rel y + Kf w) :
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

/-- **`hrelA_of_gap` with a per-writeback bound**: each writeback `x` of `y` meets its gap
(`Kf x + 1` plus the rebase bit, at most `dly + ext`), or arms `y` and is not timed out before its
next edge. -/
theorem hrelAL_of_gap (y : Lane) (Kf : Nat → Nat)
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

/-- **`wb_bound_relA` with a late head**: the lane's lateness `Lf` (constant off its writebacks)
moves the bound to `release + Lf + K + 1`. The last `K`-window before the decision then starts at
or past `release + Lf`, so the window budget `hS` is asked only of windows where `y` waits that
late -- where its head has landed. -/
theorem wb_bound_relAL (y : Lane) (h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y))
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
  obtain ⟨D, rfl, hdec⟩ := runA_wb_back2 P win usb sreq isArm edge R hR y h0m t hwb
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have hdrive := (runA_dec_wb P win usb sreq isArm edge R hR y D hdec).1
  have t1 := (runA_rel_step P win usb sreq isArm edge R hR y D (hun D (by omega))).2
    (not_wb_of_st y _ (by rw [hidle]; decide))
  have t2 := (runA_rel_step P win usb sreq isArm edge R hR y (D + 1) (hun (D + 1) (by omega))).2
    (not_wb_of_st y _ (by rw [hdrive]; decide))
  have hrel2 : (R (D + 2)).X.rel y = (R D).X.rel y := t2.trans t1
  have hL2 : Lf (D + 2) = Lf D := by
    rw [hLf (D + 1) (by omega) (not_wb_of_st y _ (by rw [hdrive]; decide)),
      hLf D (by omega) (not_wb_of_st y _ (by rw [hidle]; decide))]
  have hnow := runA_now P win usb sreq isArm edge R hR
  rw [hrel2, hnow (D + 2), hL2]
  rw [hrel2] at hfree
  by_cases hfit : (R 0).X.x.e.now + D + 1 ≤ (R D).X.rel y + Lf D + K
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
      have hmo := runA_rel_mono2 P win usb sreq isArm edge R hR y (c + i) (K - i)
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

/-- **`wb_bound_tmoA` with a late head**: as `wb_bound_relAL`, the lateness `Lf` (constant off
`y`'s writebacks and edges) moves the bound to `release + Lf + K + 2`; the window budget is asked
only of windows where `y` waits at least `Lf` past its release. -/
theorem wb_bound_tmoAL (y : Lane) (h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y))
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
      obtain ⟨hd1, hw2⟩ := runA_dec_wb P win usb sreq isArm edge R hR y (c + s) hds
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

/-- **`dec_spanA` with lateness**: `z`'s writebacks land within `release + lat z + K z + 2`, so the
span rule needs `K y + K z + lat z ≤ G z` (a late `z` runs behind its release and can catch up
with closer decisions: `branch_budget._decisions` prices it with `rmax z`, lateness included). -/
theorem dec_spanAL (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (K m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + lat z x + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (y z : Lane) (hG : ∀ n, K y + K z + lat z n ≤ G z) (c t : Nat) (hct : c + K y ≤ t)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + lat z t' + K z + 2) :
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
    have hg := hG (c + i + 2)
    have hrdy := runA_rel_le_dec P win usb sreq isArm edge R hR hwin h0reb z (c + j) hdj'
    have hni := runA_now P win usb sreq isArm edge R hR (c + i + 2)
    have hnj := runA_now P win usb sreq isArm edge R hR (c + j)
    omega

/-- **`wb_stepA` with lateness**: the bound at writeback `t` is `release + lat y t + K y + 2`, from
the (late) bounds on every earlier writeback (`IH`), the disarm count (`hDt`), and the head of a
waiting lane valid once it is armed or `lat` past its release (`hheadL`, before `t`). `lat y` is `y`'s
lateness, constant off its writebacks and edges (`hlat`). -/
theorem wb_stepAL (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (R n).armed (R n).X.x.e)
    (K S m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hlat : ∀ y n, (R n).hit y = false → ¬IsWB y (R n).X.x.e → lat y (n + 1) = lat y n)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      K y + lat y x + 2 + 1 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + lat z x + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → K y + K z + lat z n ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + lat z t' + K z + 2)
    (hheadL : ∀ y n, n < t → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (y : Lane) (hy : P.live y = true) (hwb : IsWB y (R t).X.x.e)
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickO win y) R c (K y) ≤ S y) :
    (R t).X.x.e.now ≤ (R t).X.rel y + lat y t + K y + 2 := by
  have h0m : ∀ y, ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y) := fun _ h => h.1 h0
  -- hfree (1c)
  have hfreeG := hfree_runAL P win usb sreq isArm edge R hR y (fun w => K y + lat y w + 2) t hwb
    (hrelAL_of_gap P win usb sreq isArm edge R hR y (fun w => K y + lat y w + 2) (fun x hx => by
      rcases hgap y x hx with h | h
      · left; omega
      · right; exact h))
    (fun w hw hwbw => by have := IH w hw y hy hwbw; dsimp only; omega)
  -- hM by the span rule
  have hMG : ∀ c, c + K y + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y)
        ≤ m L0 + m L1 + m L2 + m L3 + m L4 - m y := by
    intro c hc
    have hz : ∀ z, z ≠ y → cntA (fun A => decide (DecA win z A)) R c (K y) ≤ m z :=
      fun z hzy => dec_spanAL P win usb sreq isArm edge R hR hwin h0reb K m G lat hm1 hspan y z
        (fun n => hG y z n hzy) c t (by omega) IH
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
  have hSG : ∀ c, c + K y + 2 ≤ t →
      (∀ i, i < K y → WaitE win y (R (c + i)) ∧
        (R (c + i)).X.rel y + lat y (c + i) ≤ (R (c + i)).X.x.e.now) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c (K y) ≤ S y := by
    intro c hc hw
    have h1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y)
      (pickO win y) R c (K y)
      (fun s hs hq => noDec_pickO P win y (R (c + s)) hy (hw s hs).1 (hK11 _) hws
        (fun hst => hheadL y (c + s) (by omega) hy hst (hw s hs).1 (Or.inr (hw s hs).2)) hb hq)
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
  -- the decision two cycles back
  obtain ⟨D, hD2, hdec⟩ := runA_wb_back2 P win usb sreq isArm edge R hR y (h0m y) t hwb
  have haD : (R D).armed y = false := winA_unarmed win _ _ y hdec.2.1
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have haD1 : (R (D + 1)).armed y = false :=
    runA_armed_succ_false P win usb sreq isArm edge R hR y D haD
      (arms_false_of_st P isArm _ y (by rw [hidle]; decide))
  rcases last_armedA R y t with hnone | ⟨a, hat, haa, hafter⟩
  · -- no arming before t: from the start
    have hbd := wb_bound_relAL P win usb sreq isArm edge R hR y (h0m y) (h0rel y)
      (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) (lat y) t hwb hnone
      (fun n hn hw => hlat y n (by simp [EngBA.hit, hnone n hn]) hw) hfreeG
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
      have hbd := wb_bound_relAL P win usb sreq isArm edge (fun n => R (a + 1 + n))
        (isRunA_shift P win usb sreq isArm edge R hR (a + 1)) y
        (runA_notmid P win usb sreq isArm edge R hR h0 y a haa) h0r
        (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) (fun n => lat y (a + 1 + n))
        t' hwb
        (fun n hn => hafter (a + 1 + n) (by omega) (by omega))
        (fun n hn hw => by
          show lat y (a + 1 + (n + 1)) = lat y (a + 1 + n)
          rw [show a + 1 + (n + 1) = a + 1 + n + 1 by omega]
          exact hlat y _ (by simp [EngBA.hit, hafter (a + 1 + n) (by omega) (by omega)]) hw)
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
      have hbd := wb_bound_tmoAL P win usb sreq isArm edge (fun n => R (b + 1 + n))
        (isRunA_shift P win usb sreq isArm edge R hR (b + 1)) y
        (fun h => h.1 h0s) h0r
        (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) (fun n => lat y (b + 1 + n))
        f t' hwb
        (fun n hn => hbarm (b + 1 + n) (by omega) (by omega))
        hq' htm
        (fun n h1 h2 => hafter (b + 1 + n) (by omega) (by omega))
        (fun n hn hh' hw => by
          show lat y (b + 1 + (n + 1)) = lat y (b + 1 + n)
          rw [show b + 1 + (n + 1) = b + 1 + n + 1 by omega]
          exact hlat y _ hh' hw)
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

/-- **`decOther_spanA` with lateness** (`dec_spanAL` for each other lane). -/
theorem decOther_spanAL (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (K m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + lat z x + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → K y + K z + lat z n ≤ G z) (y : Lane) (c t : Nat) (hct : c + K y ≤ t)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + lat z t' + K z + 2) :
    cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y)
      ≤ m L0 + m L1 + m L2 + m L3 + m L4 - m y := by
  have hz : ∀ z, z ≠ y → cntA (fun A => decide (DecA win z A)) R c (K y) ≤ m z :=
    fun z hzy => dec_spanAL P win usb sreq isArm edge R hR hwin h0reb K m G lat hm1 hspan y z
      (fun n => hG y z n hzy) c t hct IH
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

/-- **`pick_boundA` with lateness**: a timeout pick comes at most `K z - 1` past its deadline,
from the late writeback bounds before it, the disarm count, and the head of an armed waiting lane
(`hheadL`'s first case: no lateness while armed). -/
theorem pick_boundAL (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (R n).armed (R n).X.x.e)
    (K S m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      K y + lat y x + 2 + 1 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + lat z x + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → K y + K z + lat z n ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (z : Lane) (p : Nat)
    (IH : ∀ t', t' < p → ∀ l, P.live l = true → IsWB l (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel l + lat l t' + K l + 2)
    (hheadL : ∀ y n, n < p → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (hDp : ∀ c, c + K z ≤ p → cntA (pickO win z) R c (K z) ≤ S z)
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
    armed_originA P win usb sreq isArm edge R hR z (h0a z) p harm
  have hwbx : IsWB z (R x).X.x.e := arms_wbA P isArm _ z harms
  have hux : (R x).armed z = false := runA_armed_wb P win usb sreq isArm edge R hR h0 z x hwbx
  have hend : ∀ n, x < n → n < p → (R n).ends win z = false := fun n h1 h2 => by
    have := runA_ends_false P win usb sreq isArm edge R hR z n (hpers (n + 1) (by omega) (by omega))
    unfold EngBA.ends
    rw [this.1, this.2]
    rfl
  have hconst := runA_ts_armed P win usb sreq isArm edge R hR h0 z x p hxp hpers hend
    (p - (x + 1)) (by omega)
  rw [show x + 1 + (p - (x + 1)) = p by omega] at hconst
  have ht0 := tmo_of_wb win (R x) z hwbx.1
  have he0 := (unarmed_ends win (R x) z hux).2
  obtain ⟨ftw, pet, k, h⟩ := hR x
  have hts1 := (stepBT6_ts_reb_q P win usb sreq isArm edge ftw pet k (R x) z ht0 he0).1
  rw [← h] at hts1
  unfold tsNext at hts1
  rw [if_pos ⟨hwbx.1, hwbx.2.symm⟩] at hts1
  have hIx := IH x hxp z hlz hwbx
  have hr := rel_eq (R x).X z
  have hnx := runA_now P win usb sreq isArm edge R hR x
  have hnp := runA_now P win usb sreq isArm edge R hR p
  rcases hgap z x hwbx with hg | ⟨_, hnt⟩
  · -- the window [c, p): z released, armed, masked throughout
    obtain ⟨c, rfl⟩ : ∃ c, p = c + K z := ⟨p - K z, by omega⟩
    have hcx : x + 1 ≤ c := by omega
    have hnd : ∀ s, s < K z → ¬DecA win z (R (c + s)) := fun s hs hd => by
      have := winA_unarmed win _ _ z hd.2.1
      rw [hpers (c + s) (by omega) (by omega)] at this
      cases this
    have hA := runA_lemA P win usb sreq isArm edge R hR z c (K z) hnd
    rw [hst] at hA
    have hph0 : ph DState.idle = 0 := rfl
    have hM := decOther_spanAL P win usb sreq isArm edge R hR hwin h0reb K m G lat hm1 hspan hG z c
      (c + K z) (Nat.le_refl _) IH
    have hS1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e) (pickO win z) R c (K z)
      (fun s hs hq => by
        have hn := hend (c + s) (by omega) (by omega)
        have hn' := hn
        unfold EngBA.ends at hn'
        simp only [Bool.or_eq_false_iff] at hn'
        have hts_s : (R (c + s)).X.x.e.ts z ≤ (R (c + s)).X.x.e.now := by
          have e1 := runA_ts_armed P win usb sreq isArm edge R hR h0 z x (c + K z) hxp hpers hend
            (c + s - (x + 1)) (by omega)
          rw [show x + 1 + (c + s - (x + 1)) = c + s by omega] at e1
          have e2 := runA_now P win usb sreq isArm edge R hR (c + s)
          omega
        have hwt : WaitE win z (R (c + s)) :=
          ⟨rel_le_now _ z (runA_reb_lt P win usb sreq isArm edge R hR h0reb (c + s) z) hts_s,
            hnd s hs, hn'.1⟩
        refine noDec_pickO P win z (R (c + s)) hlz hwt (hK11 _) hws
          (fun hst => hheadL z (c + s) (by omega) hlz hst hwt
            (Or.inl (hpers (c + s) (by omega) (by omega)))) hb ?_
        · show (noDecB (winA win (R (c + s)).armed) (R (c + s)).X.x.e
            && !(R (c + s)).tmo win z) = true
          rw [hn'.2]
          simpa using hq)
    have hS2 := hDp c (Nat.le_refl _)
    have h2 := ph_le (R c).X.x.e.st
    have hk := hK z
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


end run

end


/-- An arming that does not end has no edge. -/
theorem hit_false_of_ends (win : Engine → Option Lane) (A : EngBA) (y : Lane)
    (h : A.ends win y = false) : A.hit y = false := by
  unfold EngBA.ends at h
  simp only [Bool.or_eq_false_iff] at h
  exact h.1

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **The head of an unarmed, waiting, late lane** (L3 with lateness). At a cycle `t` where `y` is
unarmed, released and waits at least `lat t` past its release, its head is valid -- given the
certificate on the stretch holding `t` with response `Rr x = K + 1 + lat x` and lateness
`L x = lat (x + 1)` (the lateness of the word after the retirement at `x`), `lat` constant off `y`'s
retirements and edges (`hlat`), and the late bounds at `y`'s writebacks before `t` (`IHw`). -/
theorem head_wait_certL (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan)
    (hk0 : A0.X.pkill = false) (h0a : ∀ l, (𝓡 0).armed l = false)
    (hW : ∀ j, Wf6 (𝓡 j).X) (y : Lane) (hy : P.live y = true) (K B : Nat) (Z lat : Nat → Nat)
    (hlat : ∀ n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat (n + 1) = lat n)
    (hT : ∀ j, TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
      (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ j, ftwt (𝓡 j).X.x.e.now y = true → (𝓡 j).arms P isArm y = true)
    (hedge : ∀ f, (𝓡 f).ends win y = true →
      (𝓡 f).X.base.hasEdge y (kt (𝓡 f).X.x.e.now y) = true)
    (hn0 : A0.X.x.e.headValid y = false → A0.X.sedge y (!A0.X.x.e.sel y) = false)
    (hH0 : A0.X.base.held y = 1 ∨ A0.X.base.held y = 2)
    (hC0 : ∀ t, (∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t B
        (fun n => K + 1 + lat n) Z (fun n => lat (n + 1)))
    (hCf : ∀ t f, f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) B (fun n => K + 1 + lat (f + 3 + n)) (fun n => Z (f + 3 + n))
        (fun n => lat (f + 3 + n + 1)))
    (t : Nat) (IHw : ∀ t', t' < t → IsWB y (𝓡 t').X.x.e →
      (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel y + lat t' + K + 2)
    (hun : (𝓡 t).armed y = false)
    (hlate : (𝓡 t).X.rel y + lat t ≤ (𝓡 t).X.x.e.now) :
    (𝓡 t).X.x.e.headValid y = true := by
  have hnc0 : ArmNCA A0 := armNCA_of_unarmed A0 h0a
  have hlt : (𝓡 t).X.x.e.ts y + lat t ≤ (𝓡 t).X.x.e.now := by
    have := EngBK.ts_le_rel (𝓡 t).X y
    omega
  -- `CertT.hR` on a stretch ending at `t`: the late bound, `rel ≤ ts + 1`
  have hRs : ∀ s T, s + T = t → ∀ x, x < T → IsRet P y ((𝓡 (s + x)).X.base).e →
      ((𝓡 (s + x)).X.base).e.now ≤ ((𝓡 (s + x)).X.base).e.ts y + (K + 1 + lat (s + x)) + 2 := by
    intro s T hsT x hx hret
    simp only [base_e] at hret ⊢
    have h := IHw (s + x) (by omega) (isWB_of_ret P y _ hret)
    rw [rel_eq] at h
    split at h <;> omega
  -- `CertT.hlate`: the lateness after the stretch's last retirement is `lat t`
  have hLs : ∀ s T, s + T = t → (∀ j, s ≤ j → j < t → (𝓡 j).hit y = false) →
      ∀ x, x < T →
      cntT (fun n => (𝓡 (s + n)).X.base) (fun z => IsRet P y z.e) (x + 1) =
        cntT (fun n => (𝓡 (s + n)).X.base) (fun z => IsRet P y z.e) T →
      lat (s + x + 1) = lat t := by
    intro s T hsT hh x hx hc
    have h := lam_const lat (s + x + 1) (T - (x + 1)) (fun j hj => hlat _ (by
        have hn := no_event_betweenT (fun n => (𝓡 (s + n)).X.base) (fun z => IsRet P y z.e)
          (x + 1) T (x + 1 + j) (by omega) (by omega) hc
        dsimp only at hn
        rwa [show s + (x + 1 + j) = s + x + 1 + j by omega] at hn)
      (hh _ (by omega) (by omega)))
    rw [show s + x + 1 + (T - (x + 1)) = t by omega] at h
    exact h.symm
  rcases head_valid_runBT6 P win usb sreq isArm edge ftwt pett kt A0 hok h0p hk0 hnc0 y hy t B
      (fun n => K + 1 + lat n) Z (fun n => lat (n + 1)) (fun j _ => hW j) (fun j _ => hT j)
      (fun j _ => hft j) (fun f _ => hedge f) hn0 hH0
      (fun hq => (hC0 t hq).toCertT
        (fun x hx hret => by
          have h := hRs 0 t (Nat.zero_add t) x hx hret
          simp only [Nat.zero_add] at h ⊢
          exact h)
        (fun x hx _ hc => by
          have hL := hLs 0 t (Nat.zero_add t)
            (fun j _ hj => hit_false_of_ends win _ y (hq j hj).1) x hx hc
          show (𝓡 (0 + t)).X.base.e.ts y + lat (x + 1) ≤ (𝓡 (0 + t)).X.base.e.now
          rw [base_e, Nat.zero_add]
          rw [Nat.zero_add] at hL
          omega))
      (fun f hf he hq => (hCf t f hf he hq).toCertT
        (fun x hx hret => hRs (f + 3) (t - (f + 3)) (by omega) x hx hret)
        (fun x hx _ hc => by
          have hL := hLs (f + 3) (t - (f + 3)) (by omega)
            (fun j h1 h2 => hit_false_of_ends win _ y (hq j (by omega) h2).1) x hx hc
          show (𝓡 (f + 3 + (t - (f + 3)))).X.base.e.ts y + lat (f + 3 + x + 1) ≤
            (𝓡 (f + 3 + (t - (f + 3)))).X.base.e.now
          rw [base_e, show f + 3 + (t - (f + 3)) = t by omega]
          omega)) with h | h
  · exact h
  · rw [hun] at h; cases h

/-- **The joint closure with late words** (step 2b): every writeback of a live lane `y` within
`release + lat y + K y + 2`, every timeout pick within `K z - 1` of its deadline, and every live lane
waiting in an idle cycle -- armed, or at least `lat y` past its release -- holding a valid head, in
one strong induction over time. `closeA_joint_head` with lateness `lat` (constant off a lane's
retirements and edges, `hlat`): the certificate's response `K y + 1 + lat y` and lateness
`lat y (· + 1)` (`hC0`, `hCf`), `lat` in the gap (`hgap`), the span's bound (`hspan`) and the span
rule (`hG`). `hK` is unchanged: lateness moves the start of the wait, not its length. -/
theorem closeA_joint_late (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (𝓡 n).armed (𝓡 n).X.x.e)
    (K S m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      K y + lat y x + 2 + 1 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + lat z x + K z + 2) →
      (𝓡 x1).X.rel z + G z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → K y + K z + lat z n ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
    (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan) (hk0 : A0.X.pkill = false)
    (hW : ∀ j, Wf6 (𝓡 j).X)
    (hT : ∀ y j, P.live y = true →
      TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
        (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ y j, P.live y = true → ftwt (𝓡 j).X.x.e.now y = true → (𝓡 j).arms P isArm y = true)
    (hedge : ∀ y f, P.live y = true → (𝓡 f).ends win y = true →
      (𝓡 f).X.base.hasEdge y (kt (𝓡 f).X.x.e.now y) = true)
    (hn0 : ∀ y, P.live y = true →
      A0.X.x.e.headValid y = false → A0.X.sedge y (!A0.X.x.e.sel y) = false)
    (hH0 : ∀ y, P.live y = true → A0.X.base.held y = 1 ∨ A0.X.base.held y = 2)
    (Bc : Lane → Nat) (Zc : Lane → Nat → Nat)
    (hC0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (fun n => K y + 1 + lat y n) (Zc y) (fun n => lat y (n + 1)))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => K y + 1 + lat y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    (∀ t y, P.live y = true → IsWB y (𝓡 t).X.x.e →
      (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + lat y t + K y + 2) ∧
    (∀ p z, (𝓡 p).tmo win z = true → (𝓡 p).X.x.e.now + 1 ≤ (𝓡 p).X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
      ((𝓡 n).armed y = true ∨ (𝓡 n).X.rel y + lat y n ≤ (𝓡 n).X.x.e.now) →
      (𝓡 n).X.x.e.headValid y = true) := by
  have hRR : IsRunBT6 P win usb sreq isArm edge (fun n => 𝓡 n) :=
    isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0
  have hlatw : ∀ y n, (𝓡 n).hit y = false → ¬IsWB y (𝓡 n).X.x.e → lat y (n + 1) = lat y n :=
    fun y n hh hw => hlat y n (fun hr => hw (by
      have h := isWB_of_ret P y _ hr
      rwa [base_e] at h)) hh
  have key : ∀ N t, t < N →
      (∀ y, P.live y = true → IsWB y (𝓡 t).X.x.e →
        (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + lat y t + K y + 2) ∧
      (∀ z, (𝓡 t).tmo win z = true → (𝓡 t).X.x.e.now + 1 ≤ (𝓡 t).X.x.e.ts z + K z) ∧
      (∀ y, P.live y = true → (𝓡 t).X.x.e.st = .idle → WaitE win y (𝓡 t) →
        ((𝓡 t).armed y = true ∨ (𝓡 t).X.rel y + lat y t ≤ (𝓡 t).X.x.e.now) →
        (𝓡 t).X.x.e.headValid y = true) := by
    intro N
    induction N with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
    | succ N ih =>
      intro t ht
      rcases Nat.lt_or_ge t N with htn | htn
      · exact ih t htn
      have IHw : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓡 t').X.x.e →
          (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel z + lat z t' + K z + 2 :=
        fun t' h' => (ih t' (by omega)).1
      have IHp : ∀ p, p < t → ∀ z, (𝓡 p).tmo win z = true →
          (𝓡 p).X.x.e.now + 1 ≤ (𝓡 p).X.x.e.ts z + K z := fun p h' => (ih p (by omega)).2.1
      have IHh : ∀ y n, n < t → P.live y = true → (𝓡 n).X.x.e.st = .idle →
          WaitE win y (𝓡 n) →
          ((𝓡 n).armed y = true ∨ (𝓡 n).X.rel y + lat y n ≤ (𝓡 n).X.x.e.now) →
          (𝓡 n).X.x.e.headValid y = true :=
        fun y n hn => (ih n (by omega)).2.2 y
      refine ⟨fun y hy hwb => ?_, fun z htm => ?_, fun y hy _ hwt hl => ?_⟩
      · exact wb_stepAL P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0rel h0a h0reb hwin hb
          hws hK11 K S m G lat hm1 hlatw hgap hspan hG hK t IHw IHh y hy hwb (fun c hc => by
            have h1 := disarmA P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K nD GD hnD1
              hspanD y (K y) c (fun z hzy => hGD y z hzy) (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · exact pick_boundAL P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0a h0reb hwin hb hws
          hK11 K S m G lat hm1 hgap hspan hG hK z t IHw IHh (fun c hc => by
            have h1 := disarmA P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K nD GD hnD1
              hspanD z (K z) c (fun l hl => hGD z l hl) (fun p hp l ht => IHp p (by omega) l ht)
            have h2 := hSD z
            omega) htm
      · cases ha : (𝓡 t).armed y with
        | true =>
          exact head_armed_wait6 P win usb sreq isArm edge ftwt pett kt A0 hb h0a hW y hy
            (fun x t' hx hm hp hr => hwinA y x t' hy hx hm hp hr) t ha hwt
        | false =>
          have hlate : (𝓡 t).X.rel y + lat y t ≤ (𝓡 t).X.x.e.now := by
            rcases hl with h | h
            · rw [ha] at h; cases h
            · exact h
          exact head_wait_certL P win usb sreq isArm edge ftwt pett kt A0 hok h0p hk0 h0a hW y hy
            (K y) (Bc y) (Zc y) (lat y) (hlat y) (fun j => hT y j hy) (fun j => hft y j hy)
            (fun f => hedge y f hy) (hn0 y hy) (hH0 y hy) (fun t' hq => hC0 y t' hy hq)
            (fun t' f hf he hq => hCf y t' f hy hf he hq) t
            (fun t' h' hwb => IHw t' h' y hy hwb) ha hlate
  exact ⟨fun t y hy hwb => (key (t + 1) t (by omega)).1 y hy hwb,
    fun p z htm => (key (p + 1) p (by omega)).2.1 z htm,
    fun y n hy hst hwt hl => (key (n + 1) n (by omega)).2.2 y hy hst hwt hl⟩

/-- **The head of a late word, on K6's armed run** (`hhead` with lateness): in an idle cycle where
a live lane waits -- released, undecided, no edge -- and is armed or at least `lat y` past its
release, its head is valid. A late word's lane may wait with an empty head only in the `lat y`
cycles after its release. Premises: `closeA_joint_late`'s. -/
theorem head_late_K6 (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (𝓡 n).armed (𝓡 n).X.x.e)
    (K S m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      K y + lat y x + 2 + 1 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + lat z x + K z + 2) →
      (𝓡 x1).X.rel z + G z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → K y + K z + lat z n ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
    (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan) (hk0 : A0.X.pkill = false)
    (hW : ∀ j, Wf6 (𝓡 j).X)
    (hT : ∀ y j, P.live y = true →
      TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
        (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ y j, P.live y = true → ftwt (𝓡 j).X.x.e.now y = true → (𝓡 j).arms P isArm y = true)
    (hedge : ∀ y f, P.live y = true → (𝓡 f).ends win y = true →
      (𝓡 f).X.base.hasEdge y (kt (𝓡 f).X.x.e.now y) = true)
    (hn0 : ∀ y, P.live y = true →
      A0.X.x.e.headValid y = false → A0.X.sedge y (!A0.X.x.e.sel y) = false)
    (hH0 : ∀ y, P.live y = true → A0.X.base.held y = 1 ∨ A0.X.base.held y = 2)
    (Bc : Lane → Nat) (Zc : Lane → Nat → Nat)
    (hC0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (fun n => K y + 1 + lat y n) (Zc y) (fun n => lat y (n + 1)))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => K y + 1 + lat y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ y n, P.live y = true → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
      ((𝓡 n).armed y = true ∨ (𝓡 n).X.rel y + lat y n ≤ (𝓡 n).X.x.e.now) →
      (𝓡 n).X.x.e.headValid y = true :=
  (closeA_joint_late P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws hK11
      K S m G lat hm1 hlat hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0
      hH0 Bc Zc hC0 hCf hwinA).2.2

/-- **`wb_closeA_D_head` for late words** (step 2b): every writeback of a live lane on K6's armed
run lands within `release + lat y + K y + 2` -- the word's lateness, charged to its own response
(lane_cert's `Rr = lat + rbase`), then the window bound. No `hhead`: the head is proved alongside
(`closeA_joint_late`). With `lat = 0` this is `wb_closeA_D_head`'s bound. -/
theorem wb_closeA_D_late (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (𝓡 n).armed (𝓡 n).X.x.e)
    (K S m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      K y + lat y x + 2 + 1 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + lat z x + K z + 2) →
      (𝓡 x1).X.rel z + G z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → K y + K z + lat z n ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
    (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan) (hk0 : A0.X.pkill = false)
    (hW : ∀ j, Wf6 (𝓡 j).X)
    (hT : ∀ y j, P.live y = true →
      TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
        (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ y j, P.live y = true → ftwt (𝓡 j).X.x.e.now y = true → (𝓡 j).arms P isArm y = true)
    (hedge : ∀ y f, P.live y = true → (𝓡 f).ends win y = true →
      (𝓡 f).X.base.hasEdge y (kt (𝓡 f).X.x.e.now y) = true)
    (hn0 : ∀ y, P.live y = true →
      A0.X.x.e.headValid y = false → A0.X.sedge y (!A0.X.x.e.sel y) = false)
    (hH0 : ∀ y, P.live y = true → A0.X.base.held y = 1 ∨ A0.X.base.held y = 2)
    (Bc : Lane → Nat) (Zc : Lane → Nat → Nat)
    (hC0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (fun n => K y + 1 + lat y n) (Zc y) (fun n => lat y (n + 1)))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => K y + 1 + lat y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ t y, P.live y = true → IsWB y (𝓡 t).X.x.e →
      (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + lat y t + K y + 2 :=
  (closeA_joint_late P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws hK11
      K S m G lat hm1 hlat hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0
      hH0 Bc Zc hC0 hCf hwinA).1

end

#print axioms lam_const
#print axioms hfree_runAL
#print axioms hrelAL_of_gap
#print axioms wb_bound_relAL
#print axioms wb_bound_tmoAL
#print axioms dec_spanAL
#print axioms wb_stepAL
#print axioms decOther_spanAL
#print axioms pick_boundAL
#print axioms head_wait_certL
#print axioms closeA_joint_late
#print axioms head_late_K6
#print axioms wb_closeA_D_late

end JLane
