import JLane.RespEdfClose
/-!
# Brick Y3 — the EDF response bounds with `hfree` at or before the release (`edf_hfree`, 11-23)

`RespEdf.wb_bound_edf` asks every earlier writeback of `y` to land STRICTLY before the current
release (`hfree`), so the closure's `hrel` -- and the certificate's gap check -- needs
`gap ≥ L + R + 3`. The strictness is used once: to keep `y` out of its own dispatch at the
window's first cycle (`NotMid`, for `LemmaAN.lemmaA_n`). Lemma A's per-cycle identity
(`lemA_step_n`) needs neither `Ready` nor `NotMid`, so a previous writeback landing exactly at
the release -- the tail of the previous dispatch, inside the window's first cycle -- is absorbed:

* `lemA_run_n0`, `lemmaA_n0` -- Lemma A with "never decided" only;
* `wb_bound_edf_le` -- `wb_bound_edf` with `hfree` non-strict (`now_w ≤ ts`);
* `wb_close_edf_le` -- `wb_close_edf` with `hrel` non-strict: the certificate's gap premise is
  `gap ≥ L + R + 2`. pair_busy lane 0 (gap 40, EDF R 38) meets it exactly.
-/
namespace JLane

theorem lemA_run_n0 (P : Program) (win : Engine → Option Lane) (i : Lane) :
    ∀ (t : Nat) (e : Engine), (∀ s, s < t → ¬Dec win i (run P win s e)) →
      3 * cnt P win (fun e => decOther win i e = true) t e
        + cnt P win (fun e => noDecB win e = true) t e + ph e.st
        = t + ph (run P win t e).st
  | 0, e, _ => by simp [cnt, run]
  | t + 1, e, hnd => by
    have hnd0 : ¬Dec win i e := hnd 0 (Nat.succ_pos t)
    have h1 := lemA_step_n P win i e hnd0
    have ih := lemA_run_n0 P win i t (step P win e)
      (fun s hs => hnd (s + 1) (Nat.succ_lt_succ hs))
    have e1 : cnt P win (fun e => decOther win i e = true) (t + 1) e
        = (if decOther win i e = true then 1 else 0)
          + cnt P win (fun e => decOther win i e = true) t (step P win e) := rfl
    have e2 : cnt P win (fun e => noDecB win e = true) (t + 1) e
        = (if noDecB win e = true then 1 else 0)
          + cnt P win (fun e => noDecB win e = true) t (step P win e) := rfl
    have e3 : run P win (t + 1) e = run P win t (step P win e) := rfl
    rw [e3]
    omega

theorem lemmaA_n0 (P : Program) (win : Engine → Option Lane) (i : Lane) (t : Nat) (e : Engine)
    (hnd : ∀ s, s < t → ¬Dec win i (run P win s e)) :
    t ≤ 3 * cnt P win (fun e => decOther win i e = true) t e
      + cnt P win (fun e => noDecB win e = true) t e + 2 := by
  have h := lemA_run_n0 P win i t e hnd
  have h2 := ph_le e.st
  omega

theorem wb_bound_edf_le (P : Program) (win : Engine → Option Lane) (e0 : Engine)
    (h0 : e0.st = .idle) (h0ts : ∀ l, e0.now ≤ e0.ts l) (y : Lane) (hy : P.live y = true)
    (ds : Lane → Nat) (hedf : EdfBeatsB P ds win y)
    (L M S K : Nat) (hK : 3 * M + S + 3 ≤ K)
    (t : Nat) (hwb : IsWB y (run P win t e0))
    (hfree : ∀ w, w + 2 < t → IsWB y (run P win w e0) →
      (run P win w e0).now ≤ (run P win t e0).ts y)
    (hv : ∀ x, x + 2 ≤ t → (run P win x e0).ts y + L ≤ (run P win x e0).now →
      (run P win x e0).headValid y = true)
    (hM : ∀ c, c + K + 2 ≤ t → (run P win (c + K) e0).ts y + L ≤ (run P win c e0).now →
      cnt P win (fun e => decEdf ds win y e = true) K (run P win c e0) ≤ M)
    (hS : ∀ c, c + K + 2 ≤ t → cnt P win (fun e => noDecB win e = true) K (run P win c e0) ≤ S) :
    (run P win t e0).now ≤ (run P win t e0).ts y + L + K + 1 := by
  obtain ⟨D, rfl, hdec⟩ := wb_back P win e0 h0 t y hwb
  obtain ⟨hts2, hnow2⟩ := dec_ts P win e0 D y hdec
  rw [hts2, hnow2]
  rw [hts2] at hfree
  by_cases hfit : (run P win D e0).now + 1 ≤ (run P win D e0).ts y + L + K
  · omega
  · exfalso
    have hnD := now_run P win D e0
    have hts0 := ts_mono P win y e0 0 D (Nat.zero_le D)
    have h00 : (run P win 0 e0).ts y = e0.ts y := rfl
    have h0y := h0ts y
    obtain ⟨c, rfl⟩ : ∃ c, D = c + K := ⟨D - K, by omega⟩
    have hnc := now_run P win c e0
    have noWB : ∀ w, c < w → w < c + K → ¬IsWB y (run P win w e0) := by
      intro w hcw hwD hw
      have h1 := hfree w (by omega) hw
      have h2 := now_run P win w e0
      omega
    -- every cycle of the window is past y's release plus its lateness
    have hpast : ∀ x, c ≤ x → x ≤ c + K →
        (run P win x e0).ts y + L ≤ (run P win x e0).now := by
      intro x hcx hxD
      have h1 := ts_mono P win y e0 x (c + K) hxD
      have h2 := now_run P win x e0
      omega
    have hnd : ∀ s, s < K → ¬Dec win y (run P win s (run P win c e0)) := by
      intro s hs hds
      rw [← run_add] at hds
      have hw2 := dec_wb P win e0 (c + s) y hds
      rcases Nat.lt_or_ge (c + s + 2) (c + K) with hlt | hge
      · exact noWB (c + s + 2) (by omega) hlt hw2
      · have hidle : (run P win (c + K) e0).st = .idle := by
          obtain ⟨h1, -, -⟩ := hdec
          exact h1
        have hst1 : (run P win (c + s + 1) e0).st = .drive := by
          rw [run_succ']
          exact (step_of_dec P win _ y hds).1
        have hst2 : (run P win (c + s + 2) e0).st = .wb := by
          obtain ⟨h, -⟩ := hw2
          exact h
        have : c + K = c + s + 1 ∨ c + K = c + s + 2 := by omega
        rcases this with h | h
        · rw [h, hst1] at hidle
          cases hidle
        · rw [h, hst2] at hidle
          cases hidle
    -- in the window every other decision is EDF-earlier than y's current word
    have hsub : cnt P win (fun e => decOther win y e = true) K (run P win c e0)
        ≤ cnt P win (fun e => decEdf ds win y e = true) K (run P win c e0) := by
      apply cnt_mono_run
      intro s hs hq
      rw [← run_add] at hq ⊢
      have hp := hpast (c + s) (by omega) (by omega)
      have hrd : Ready P y (run P win (c + s) e0) := ⟨hy, by omega⟩
      have hvy := hv (c + s) (by omega) hp
      unfold decOther at hq
      unfold decEdf
      cases hw : win (run P win (c + s) e0) with
      | none => rw [hw] at hq; cases hq
      | some w =>
        rw [hw] at hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq ⊢
        obtain ⟨⟨hid, hne⟩, hvw⟩ := hq
        exact ⟨⟨⟨hid, hne⟩, hvw⟩, hedf _ w hw hne hrd hvy⟩
    have hA := lemmaA_n0 P win y K (run P win c e0) hnd
    have hm := hM c (by omega) (by
      have := hpast c (Nat.le_refl c) (by omega)
      have h1 := ts_mono P win y e0 c (c + K) (by omega)
      omega)
    have hs := hS c (by omega)
    omega

theorem wb_close_edf_le (P : Program) (win : Engine → Option Lane) (e0 : Engine) (T S : Nat)
    (ds L R : Lane → Nat) (m G : Lane → Lane → Nat)
    (h0 : e0.st = .idle) (h0ts : ∀ l, e0.now ≤ e0.ts l)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hedf : ∀ y, EdfBeatsB P ds win y)
    (hv : ∀ y x, x < T → (run P win x e0).ts y + L y ≤ (run P win x e0).now →
      (run P win x e0).headValid y = true)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hS : ∀ y c, P.live y = true → c + (R y + 1) ≤ T →
      cnt P win (fun e => noDecB win e = true) (R y + 1) (run P win c e0) ≤ S)
    (hspan : ∀ y z x1 n, cnt P win (IsWB z) n (run P win x1 e0) = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (run P win x e0) →
        (run P win x e0).now ≤ (run P win x e0).ts z + (L z + R z) + 2) →
      (run P win x1 e0).ts z + G y z ≤ (run P win (x1 + n) e0).ts z)
    (hrel : ∀ y x, IsWB y (run P win x e0) →
      (run P win x e0).now ≤ (run P win x e0).ts y + (L y + R y) + 2 →
      (run P win x e0).now ≤ (run P win (x + 1) e0).ts y)
    (hG : ∀ y z, z ≠ y → ds y + (L z + R z) ≤ ds z + L y + G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S + 3 ≤ R y + 1) :
    ∀ t, t < T → ∀ y, P.live y = true → IsWB y (run P win t e0) →
      (run P win t e0).now ≤ (run P win t e0).ts y + (L y + R y) + 2 := by
  have key : ∀ n, ∀ t, t < n → t < T → ∀ y, P.live y = true → IsWB y (run P win t e0) →
      (run P win t e0).now ≤ (run P win t e0).ts y + (L y + R y) + 2 := by
    intro n
    induction n with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
    | succ n ih =>
      intro t ht htT y hy hwb
      rcases Nat.lt_or_ge t n with htn | htn
      · exact ih t htn htT y hy hwb
      · have IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (run P win t' e0) →
            (run P win t' e0).now ≤ (run P win t' e0).ts z + (L z + R z) + 2 :=
          fun t' h' => ih t' (by omega) (by omega)
        have hw := wb_bound_edf_le P win e0 h0 h0ts y hy ds (hedf y) (L y)
          (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) S (R y + 1) (hK y) t hwb
          (fun w hw hwbw => by
            have hr := IH w (by omega) y hy hwbw
            have h1 := hrel y w hwbw hr
            have h2 := ts_mono P win y e0 (w + 1) t (by omega)
            omega)
          (fun x hx hp => hv y x (by omega) hp)
          (fun c hc hpast => by
            -- the bound every counted deadline is below: y's timestamp at the window's end
            have hz : ∀ z, cnt P win (DecBelow ds win y z
                ((run P win (c + (R y + 1)) e0).ts y + ds y)) (R y + 1) (run P win c e0)
                ≤ (if z = y then 0 else m y z) := by
              intro z
              by_cases hzy : z = y
              · rw [if_pos hzy]
                have := cnt_zero_of P win (DecBelow ds win y z
                  ((run P win (c + (R y + 1)) e0).ts y + ds y)) (R y + 1) (run P win c e0)
                  (fun s _ hd => hd.1 hzy)
                omega
              rw [if_neg hzy]
              rcases Nat.lt_or_ge (cnt P win (DecBelow ds win y z
                  ((run P win (c + (R y + 1)) e0).ts y + ds y)) (R y + 1) (run P win c e0))
                  (m y z + 1) with hlt | hge
              · omega
              · exfalso
                obtain ⟨i, hi, hci, hdi⟩ := cnt_reach P win (DecBelow ds win y z ((run P win (c + (R y + 1)) e0).ts y + ds y)) (R y + 1) (run P win c e0) 0 (by omega)
                obtain ⟨j, hj, hcj, hdj⟩ :=
                  cnt_reach P win (DecBelow ds win y z ((run P win (c + (R y + 1)) e0).ts y + ds y)) (R y + 1) (run P win c e0) (m y z) (by omega)
                rw [← run_add] at hdi hdj
                have hij : i < j := by
                  rcases Nat.lt_or_ge i j with h' | h'
                  · exact h'
                  · have := cnt_mono P win (DecBelow ds win y z ((run P win (c + (R y + 1)) e0).ts y + ds y)) (run P win c e0) j i h'
                    have := hm1 y z
                    omega
                have h3 := dec_sep P win e0 z (c + i) (c + j) (by omega) hdi.2.1 hdj.2.1
                -- every decision of z in [c+i, c+j] is below the bound (timestamps only grow)
                have hbelow : ∀ s, s < j - i → Dec win z (run P win s (run P win (c + i) e0)) →
                    DecBelow ds win y z ((run P win (c + (R y + 1)) e0).ts y + ds y)
                      (run P win s (run P win (c + i) e0)) := by
                  intro s hs hd
                  have e1 : run P win s (run P win (c + i) e0) = run P win (c + i + s) e0 :=
                    (run_add P win (c + i) s e0).symm
                  rw [e1] at hd ⊢
                  refine ⟨hzy, hd, ?_⟩
                  have h1 := ts_mono P win z e0 (c + i + s) (c + j) (by omega)
                  have h2 := hdj.2.2
                  omega
                -- the decisions in [c+i, c+j): exactly m y z of z, none in the last two cycles
                have hsplit := cnt_add P win (DecBelow ds win y z ((run P win (c + (R y + 1)) e0).ts y + ds y)) i (j - i) (run P win c e0)
                rw [show i + (j - i) = j by omega, ← run_add] at hsplit
                have hsplit2 := cnt_add P win (Dec win z) (j - i - 2) 2 (run P win (c + i) e0)
                rw [show j - i - 2 + 2 = j - i by omega, ← run_add] at hsplit2
                have hlast : cnt P win (Dec win z) 2 (run P win (c + i + (j - i - 2)) e0) = 0 :=
                  cnt_zero_of P win (Dec win z) 2 _ (fun s hs hds => by
                    rw [← run_add] at hds
                    have := dec_sep P win e0 z (c + i + (j - i - 2) + s) (c + j) (by omega)
                      hds hdj.2.1
                    omega)
                have hle1 := cnt_mono_run P win (Dec win z) (DecBelow ds win y z ((run P win (c + (R y + 1)) e0).ts y + ds y)) (j - i) (run P win (c + i) e0) hbelow
                have hle2 := cnt_mono_run P win (DecBelow ds win y z ((run P win (c + (R y + 1)) e0).ts y + ds y)) (Dec win z) (j - i) (run P win (c + i) e0)
                  (fun s _ hd => hd.2.1)
                have hshift := cnt_wb_shift P win e0 h0 z (j - i - 2) (c + i)
                have hlz := (hwin _ z hdi.2.1.2.1).1
                have hsp := hspan y z (c + i + 2) (j - i - 2) (by omega) (fun x hx1 hx2 hxw =>
                  IH x (by omega) z hlz hxw)
                rw [show c + i + 2 + (j - i - 2) = c + j by omega] at hsp
                obtain ⟨hts2, hnow2⟩ := dec_ts P win e0 (c + i) z hdi.2.1
                have hr := IH (c + i + 2) (by omega) z hlz (dec_wb P win e0 (c + i) z hdi.2.1)
                have hni := now_run P win (c + i) e0
                have hnc := now_run P win c e0
                have hg := hG y z hzy
                have hdj3 := hdj.2.2
                omega
            -- every EDF-earlier decision in the window is some z's decision below the bound
            have hsum := cnt_le_sum5 P win (fun e => decEdf ds win y e = true)
              (DecBelow ds win y L0 ((run P win (c + (R y + 1)) e0).ts y + ds y))
              (DecBelow ds win y L1 ((run P win (c + (R y + 1)) e0).ts y + ds y))
              (DecBelow ds win y L2 ((run P win (c + (R y + 1)) e0).ts y + ds y))
              (DecBelow ds win y L3 ((run P win (c + (R y + 1)) e0).ts y + ds y))
              (DecBelow ds win y L4 ((run P win (c + (R y + 1)) e0).ts y + ds y))
              (R y + 1) (run P win c e0) (fun s hs hq => by
                rw [← run_add] at hq ⊢
                have hty := ts_mono P win y e0 (c + s) (c + (R y + 1)) (by omega)
                unfold decEdf at hq
                cases hw : win (run P win (c + s) e0) with
                | none => rw [hw] at hq; cases hq
                | some w =>
                  rw [hw] at hq
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
                  obtain ⟨⟨⟨hid, hne⟩, hvw⟩, hlt⟩ := hq
                  have hd : DecBelow ds win y w ((run P win (c + (R y + 1)) e0).ts y + ds y)
                      (run P win (c + s) e0) := ⟨hne, ⟨hid, hw, hvw⟩, by omega⟩
                  rcases lane_cases w with rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl hd
                  · exact Or.inr (Or.inl hd)
                  · exact Or.inr (Or.inr (Or.inl hd))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr hd))))
            have a := hz L0; have b := hz L1; have c' := hz L2; have d := hz L3; have f := hz L4
            rcases lane_cases y with rfl | rfl | rfl | rfl | rfl <;>
              simp only [if_true, if_false, show L0 ≠ L1 from by decide, show L0 ≠ L2 from by decide,
                show L0 ≠ L3 from by decide, show L0 ≠ L4 from by decide,
                show L1 ≠ L0 from by decide, show L1 ≠ L2 from by decide,
                show L1 ≠ L3 from by decide, show L1 ≠ L4 from by decide,
                show L2 ≠ L0 from by decide, show L2 ≠ L1 from by decide,
                show L2 ≠ L3 from by decide, show L2 ≠ L4 from by decide,
                show L3 ≠ L0 from by decide, show L3 ≠ L1 from by decide,
                show L3 ≠ L2 from by decide, show L3 ≠ L4 from by decide,
                show L4 ≠ L0 from by decide, show L4 ≠ L1 from by decide,
                show L4 ≠ L2 from by decide, show L4 ≠ L3 from by decide] at a b c' d f <;>
              omega)
          (fun c hc => hS y c hy (by omega))
        omega
  intro t ht
  exact key (t + 1) t (Nat.lt_succ_self t) ht


end JLane
