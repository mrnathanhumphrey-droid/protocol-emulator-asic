import JLane.GridPack
/-!
# Brick Y5 — the closure with one lane on the grid bound (`edf_hfree`, uart_tx_busy piece 2)

`RespEdfLe.wb_close_edf_le` with one lane `y0` bounded by the WINDOW argument
(`RespWinN.wb_bound_win_n`) instead of EDF: its `hM` -- the other lanes' decisions in a window --
from their release grid (`GridPack.hM_grid`, the packing bound `PackBound` the certificate
evaluates), each other lane's own bound from the induction. Every other lane keeps its EDF step;
`y0` enters their counts only through its own (now smaller) bound. uart_tx_busy lane 0: `R y0 = 14`
(M0 = 4 in every 15-window), against its REARM gap 20 (`hrel0`, strict: 16 < 20).

`wb_close_mixed` -- every writeback of every live lane within `L + R + 2` of its timestamp; the
EDF premises (`hv`, `hspan`, `hrel`, `hG`, `hK`) asked of the lanes other than `y0` only.
-/
namespace JLane

theorem wb_close_mixed (P : Program) (win : Engine → Option Lane) (e0 : Engine) (T S : Nat)
    (ds L R : Lane → Nat) (m G : Lane → Lane → Nat) (y0 : Lane) (g0 Pd : Lane → Nat) (M0 : Nat)
    (h0 : e0.st = .idle) (h0ts : ∀ l, e0.now ≤ e0.ts l)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hedf : ∀ y, EdfBeatsB P ds win y)
    (hv : ∀ y x, y ≠ y0 → x < T → (run P win x e0).ts y + L y ≤ (run P win x e0).now →
      (run P win x e0).headValid y = true)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hS : ∀ y c, P.live y = true → c + (R y + 1) ≤ T →
      cnt P win (fun e => noDecB win e = true) (R y + 1) (run P win c e0) ≤ S)
    (hspan : ∀ y z x1 n, y ≠ y0 → cnt P win (IsWB z) n (run P win x1 e0) = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (run P win x e0) →
        (run P win x e0).now ≤ (run P win x e0).ts z + (L z + R z) + 2) →
      (run P win x1 e0).ts z + G y z ≤ (run P win (x1 + n) e0).ts z)
    (hrel : ∀ y x, y ≠ y0 → IsWB y (run P win x e0) →
      (run P win x e0).now ≤ (run P win x e0).ts y + (L y + R y) + 2 →
      (run P win x e0).now ≤ (run P win (x + 1) e0).ts y)
    (hG : ∀ y z, y ≠ y0 → z ≠ y → ds y + (L z + R z) ≤ ds z + L y + G y z)
    (hK : ∀ y, y ≠ y0 → 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S + 3 ≤ R y + 1)
    (hL0 : L y0 = 0) (hK0 : 3 * M0 + S + 3 ≤ R y0 + 1)
    (hrel0 : ∀ x, IsWB y0 (run P win x e0) →
      (run P win x e0).now ≤ (run P win x e0).ts y0 + R y0 + 2 →
      (run P win x e0).now < (run P win (x + 1) e0).ts y0)
    (hdly : ∀ z, z ≠ y0 → 0 < P.dly z)
    (hgd : ∀ z, z ≠ y0 → P.dly z % Pd z = 0) (hge : ∀ z n, z ≠ y0 → P.ext n z % Pd z = 0)
    (hg0 : ∀ z, z ≠ y0 → g0 z ≤ e0.ts z ∧ (e0.ts z - g0 z) % Pd z = 0)
    (hpack0 : PackBound g0 Pd (fun z => L z + R z) y0 (R y0 + 1) M0) :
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
        by_cases hy0 : y = y0
        · rw [hy0] at hy hwb ⊢
          have hw := wb_bound_win_n P win e0 h0 h0ts y0 hy M0 S (R y0 + 1) hK0 t hwb
            (fun w hw hwbw => by
              have hr := IH w (by omega) y0 hy hwbw
              rw [hL0] at hr
              have h1 := hrel0 w hwbw (by omega)
              have h2 := ts_mono P win y0 e0 (w + 1) t (by omega)
              omega)
            (fun c hc => hM_grid P win y0 g0 Pd (fun z => L z + R z) (R y0 + 1) M0 hwin hdly
              (run P win c e0)
              (fun s z hz => by
                rw [← run_add]
                exact grid_run P win g0 Pd z (hgd z hz) (fun n => hge z n hz) (c + s) e0
                  (hg0 z hz).1 (hg0 z hz).2)
              (fun s z hz hs hl hwz => by
                rw [← run_add] at hwz ⊢
                exact IH (c + s) (by omega) z hl hwz)
              hpack0)
            (fun c hc => hS y0 c hy (by omega))
          rw [hL0]
          omega
        have hw := wb_bound_edf_le P win e0 h0 h0ts y hy ds (hedf y) (L y)
          (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) S (R y + 1) (hK y hy0) t hwb
          (fun w hw hwbw => by
            have hr := IH w (by omega) y hy hwbw
            have h1 := hrel y w hy0 hwbw hr
            have h2 := ts_mono P win y e0 (w + 1) t (by omega)
            omega)
          (fun x hx hp => hv y x hy0 (by omega) hp)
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
                have hsp := hspan y z (c + i + 2) (j - i - 2) hy0 (by omega) (fun x hx1 hx2 hxw =>
                  IH x (by omega) z hlz hxw)
                rw [show c + i + 2 + (j - i - 2) = c + j by omega] at hsp
                obtain ⟨hts2, hnow2⟩ := dec_ts P win e0 (c + i) z hdi.2.1
                have hr := IH (c + i + 2) (by omega) z hlz (dec_wb P win e0 (c + i) z hdi.2.1)
                have hni := now_run P win (c + i) e0
                have hnc := now_run P win c e0
                have hg := hG y z hy0 hzy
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
