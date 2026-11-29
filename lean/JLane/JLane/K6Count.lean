import JLane.K6Resp
/-!
# Option 2, S4c item 3, piece 1a -- the counting lemmas along K6's armed run

The closure layer (`CloseBK`, `CloseBKSpan`) closes the per-lane bounds with the counter along
`runBK` (`CountBK`: `cntBK_add`, `_mono`, `_reach`, `_sparse_g`, `_decOther_split`,
`_decAny_split`, `_zero_of`). On K6's armed run the window budget is counted with `cntA`
(`K6Resp`: the count of cycles `c, …, c + n - 1` of a run `R` meeting `Q`, each cycle with its own
masked winner `winA win (R n).armed`). These are the same lemmas for `cntA`. They are pure
counting -- no step fact of the run is used -- so they hold on any `R : Nat → EngBA`, the armed
run and its shifts (`cntA_shift`) alike.
-/
namespace JLane

section
variable (Q : EngBA → Bool) (R : Nat → EngBA)

theorem cntA_succ (c n : Nat) :
    cntA Q R c (n + 1) = cntA Q R c n + (if Q (R (c + n)) = true then 1 else 0) := rfl

/-- **The count along a shifted run.** -/
theorem cntA_shift (a c : Nat) : ∀ n, cntA Q (fun m => R (a + m)) c n = cntA Q R (a + c) n
  | 0 => rfl
  | n + 1 => by
    rw [cntA_succ, cntA_succ, cntA_shift a c n, Nat.add_assoc]

/-- **Counters add.** -/
theorem cntA_add (c a : Nat) : ∀ b, cntA Q R c (a + b) = cntA Q R c a + cntA Q R (c + a) b
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc, cntA_succ, cntA_succ, cntA_add c a b, Nat.add_assoc c a b]
    omega

/-- **Counters are monotone in the horizon.** -/
theorem cntA_mono (c a b : Nat) (hab : a ≤ b) : cntA Q R c a ≤ cntA Q R c b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [cntA_add]
  omega

/-- At most one event per cycle. -/
theorem cntA_le (c : Nat) : ∀ n, cntA Q R c n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := cntA_le c n
    rw [cntA_succ]
    by_cases hq : Q (R (c + n)) = true
    · rw [if_pos hq]; omega
    · rw [if_neg hq]; omega

/-- **Event extraction.** If the counter has passed `j`, the `j`-th event happened at some cycle
`c + t`, with exactly `j` events before it. -/
theorem cntA_reach (c : Nat) : ∀ n j, j < cntA Q R c n →
    ∃ t, t < n ∧ cntA Q R c t = j ∧ Q (R (c + t)) = true
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h => by
    rw [cntA_succ] at h
    rcases Nat.lt_or_ge j (cntA Q R c n) with hj | hj
    · obtain ⟨t, ht, hc, hq⟩ := cntA_reach c n j hj
      exact ⟨t, by omega, hc, hq⟩
    · by_cases hq : Q (R (c + n)) = true
      · rw [if_pos hq] at h
        exact ⟨n, by omega, by omega, hq⟩
      · rw [if_neg hq] at h
        omega

/-- No event in the window: the counter is 0. -/
theorem cntA_zero_of (c t : Nat) (h : ∀ s, s < t → Q (R (c + s)) = false) : cntA Q R c t = 0 := by
  rcases Nat.eq_zero_or_pos (cntA Q R c t) with h0 | hpos
  · exact h0
  · obtain ⟨s, hs, _, hq⟩ := cntA_reach Q R c t 0 hpos
    rw [h s hs] at hq
    cases hq

/-- **A weaker predicate counts no more.** -/
theorem cntA_le_of (Q2 : EngBA → Bool) (c : Nat)
    (h : ∀ s, Q (R (c + s)) = true → Q2 (R (c + s)) = true) :
    ∀ n, cntA Q R c n ≤ cntA Q2 R c n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := cntA_le_of Q2 c h n
    rw [cntA_succ, cntA_succ]
    by_cases h1 : Q (R (c + n)) = true
    · rw [if_pos h1, if_pos (h n h1)]; omega
    · rw [if_neg h1]
      by_cases h2 : Q2 (R (c + n)) = true
      · rw [if_pos h2]; omega
      · rw [if_neg h2]; omega

/-- Events at least `σ` apart: at most one in `σ` cycles. -/
theorem cntA_le_one_sep (c σ n : Nat) (hn : n ≤ σ)
    (hsep : ∀ i j, i < j → j < n → Q (R (c + i)) = true → Q (R (c + j)) = true → i + σ ≤ j) :
    cntA Q R c n ≤ 1 := by
  rcases Nat.lt_or_ge (cntA Q R c n) 2 with h | h
  · omega
  · exfalso
    obtain ⟨t0, ht0, hc0, hq0⟩ := cntA_reach Q R c n 0 (by omega)
    obtain ⟨t1, ht1, hc1, hq1⟩ := cntA_reach Q R c n 1 (by omega)
    have hlt : t0 < t1 := by
      rcases Nat.lt_or_ge t0 t1 with h' | h'
      · exact h'
      · have := cntA_mono Q R c t1 t0 h'
        omega
    have := hsep t0 t1 hlt ht1 hq0 hq1
    omega

/-- **Sparse events.** Events at least `σ ≥ 1` apart number at most `m` in `n ≤ σ·m` cycles. -/
theorem cntA_sparse_g (c σ : Nat) (hσ : 1 ≤ σ) : ∀ m n, n ≤ σ * m →
    (∀ i j, i < j → j < n → Q (R (c + i)) = true → Q (R (c + j)) = true → i + σ ≤ j) →
    cntA Q R c n ≤ m
  | 0, n, hn, _ => by
    have : n = 0 := by rw [Nat.mul_zero] at hn; omega
    subst this
    exact Nat.le_refl 0
  | m + 1, n, hn, hsep => by
    rw [Nat.mul_succ] at hn
    rcases Nat.lt_or_ge σ n with hbig | hsmall
    · have hsplit := cntA_add Q R c (n - σ) σ
      rw [show n - σ + σ = n by omega] at hsplit
      have h1 := cntA_sparse_g c σ hσ m (n - σ) (by omega)
        (fun i j hij hj => hsep i j hij (by omega))
      have h2 := cntA_le_one_sep Q R (c + (n - σ)) σ σ (Nat.le_refl σ)
        (fun i j hij hj hqi hqj => by
          rw [Nat.add_assoc] at hqi hqj
          have := hsep (n - σ + i) (n - σ + j) (by omega) (by omega) hqi hqj
          omega)
      omega
    · have := cntA_le_one_sep Q R c σ n hsmall hsep
      omega

end

/-! ### Splitting the decisions by lane, each cycle with its own masked winner -/

section
variable (win : Engine → Option Lane) (R : Nat → EngBA)

/-- The Boolean decision indicator agrees with `Dec`'s. -/
theorem ite_decA (l : Lane) (A : EngBA) :
    (if decide (DecA win l A) = true then 1 else 0)
      = (if Dec (winA win A.armed) l A.X.x.e then 1 else 0) := by
  by_cases hd : Dec (winA win A.armed) l A.X.x.e
  · rw [if_pos hd, (decide_eq_true hd : decide (DecA win l A) = true), if_pos rfl]
  · rw [if_neg hd, (decide_eq_false hd : decide (DecA win l A) = false),
      if_neg Bool.false_ne_true]

/-- **Other-lane decisions plus lane `y`'s are all the decisions**, along `R`. -/
theorem cntA_decOther_split (y : Lane) (c : Nat) : ∀ n,
    cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c n
      + cntA (fun A => decide (DecA win y A)) R c n
      = cntA (fun A => decAny (winA win A.armed) A.X.x.e) R c n
  | 0 => rfl
  | n + 1 => by
    have ih := cntA_decOther_split y c n
    rw [cntA_succ, cntA_succ, cntA_succ]
    have h := decOther_split (winA win (R (c + n)).armed) y (R (c + n)).X.x.e
    have h2 := ite_decA win y (R (c + n))
    omega

/-- **All decisions, split by lane**, along `R`. -/
theorem cntA_decAny_split (c : Nat) : ∀ n,
    cntA (fun A => decAny (winA win A.armed) A.X.x.e) R c n
      = cntA (fun A => decide (DecA win L0 A)) R c n + cntA (fun A => decide (DecA win L1 A)) R c n
        + cntA (fun A => decide (DecA win L2 A)) R c n
        + cntA (fun A => decide (DecA win L3 A)) R c n
        + cntA (fun A => decide (DecA win L4 A)) R c n
  | 0 => rfl
  | n + 1 => by
    have ih := cntA_decAny_split c n
    rw [cntA_succ, cntA_succ, cntA_succ, cntA_succ, cntA_succ, cntA_succ]
    have h := decAny_split (winA win (R (c + n)).armed) (R (c + n)).X.x.e
    have a0 := ite_decA win L0 (R (c + n))
    have a1 := ite_decA win L1 (R (c + n))
    have a2 := ite_decA win L2 (R (c + n))
    have a3 := ite_decA win L3 (R (c + n))
    have a4 := ite_decA win L4 (R (c + n))
    omega

end

#print axioms cntA_shift
#print axioms cntA_add
#print axioms cntA_reach
#print axioms cntA_zero_of
#print axioms cntA_le_of
#print axioms cntA_sparse_g
#print axioms cntA_decOther_split
#print axioms cntA_decAny_split

end JLane
