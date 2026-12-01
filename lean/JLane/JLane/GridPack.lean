import JLane.RespEdfLe
/-!
# Brick Y4 — the window count from the release grid (`edf_hfree`, uart_tx_busy, 11-23)

`RespWinN.wb_bound_win_n` takes `hM` -- the other lanes' decisions in every `K`-window of `y`'s
wait -- as a count along the run. The certificate's count (`branch_budget._decisions`) lets each
lane's response jitter act independently, so a lane spaced 20 with response 14 is counted twice in
a 15-window, and on uart_tx_busy lane 0 the bound settles near 38 (EDF: 158). The RTL's 14 comes
from the GRID: every lane's `ts` advances by exactly its delay, so its releases sit on fixed
cycles, and lanes 1-4 release together every 20 cycles.

Here `hM` is derived from that grid:

* `decListR` -- the window's other-lane decisions as (cycle, lane, grid index) triples, in order;
  `decListR_len` -- as many as `cnt` counts;
* each triple is at least 3 cycles after the one before (`dec_spacing`: a decision is followed by
  DRIVE and WB), no lane twice at one grid index (its `ts` moves on at its writeback,
  `P.dly > 0`), and each sits inside its release interval `[g0 + Pd·k, g0 + Pd·k + R]`
  (released by the winner contract; decided within `R` by the lane's own bound);
* `PackBound` -- the per-image packing bound: any such list in a `K`-window has at most `M`
  entries. The certificate evaluates it (as it evaluates `hspan`); `hM_grid` -- `hM` from it.
-/
namespace JLane

/-- The per-image packing bound: a list of (cycle, lane, grid index) in a `K`-window, at least 3
cycles apart in order, no (lane, index) twice, each inside its lane's release interval, has at
most `M` entries. -/
def PackBound (g0 Pd R : Lane → Nat) (y : Lane) (K M : Nat) : Prop :=
  ∀ (r : Nat) (S : List (Nat × Lane × Nat)),
    S.Pairwise (fun a b => a.1 + 3 ≤ b.1) →
    S.Pairwise (fun a b => a.2 ≠ b.2) →
    (∀ a ∈ S, r ≤ a.1 ∧ a.1 < r + K ∧ a.2.1 ≠ y ∧
      g0 a.2.1 + Pd a.2.1 * a.2.2 ≤ a.1 ∧ a.1 ≤ g0 a.2.1 + Pd a.2.1 * a.2.2 + R a.2.1) →
    S.length ≤ M

section
variable (P : Program) (win : Engine → Option Lane) (y : Lane) (g0 Pd : Lane → Nat)

/-- The other-lane decisions of `n` cycles from `e`, as (cycle, lane, grid index). -/
def decListR : Nat → Engine → List (Nat × Lane × Nat)
  | 0, _ => []
  | n + 1, e => (match win e with
      | some w => if decOther win y e = true then [(e.now, w, (e.ts w - g0 w) / Pd w)] else []
      | none => []) ++ decListR n (step P win e)

theorem decListR_len : ∀ n e, (decListR P win y g0 Pd n e).length
    = cnt P win (fun e => decOther win y e = true) n e
  | 0, _ => rfl
  | n + 1, e => by
    show (_ ++ decListR P win y g0 Pd n (step P win e)).length
      = (if decOther win y e = true then 1 else 0)
        + cnt P win (fun e => decOther win y e = true) n (step P win e)
    rw [List.length_append, decListR_len n (step P win e)]
    cases hw : win e with
    | none =>
      have : decOther win y e = false := by unfold decOther; rw [hw]
      simp [this]
    | some w =>
      simp only
      split <;> simp_all

theorem mem_decListR : ∀ n e a, a ∈ decListR P win y g0 Pd n e →
    ∃ s, s < n ∧ decOther win y (run P win s e) = true ∧ win (run P win s e) = some a.2.1 ∧
      a.1 = (run P win s e).now ∧ a.2.2 = ((run P win s e).ts a.2.1 - g0 a.2.1) / Pd a.2.1
  | 0, _, _, h => by simp [decListR] at h
  | n + 1, e, a, h => by
    have h' : a ∈ (match win e with
        | some w => if decOther win y e = true then [(e.now, w, (e.ts w - g0 w) / Pd w)] else []
        | none => []) ++ decListR P win y g0 Pd n (step P win e) := h
    rcases List.mem_append.mp h' with hh | hr
    · cases hw : win e with
      | none => rw [hw] at hh; simp at hh
      | some w =>
        rw [hw] at hh
        simp only at hh
        split at hh
        · rename_i hd
          simp only [List.mem_singleton] at hh
          subst hh
          exact ⟨0, by omega, hd, hw, rfl, rfl⟩
        · simp at hh
    · obtain ⟨s, hs, h1, h2, h3, h4⟩ := mem_decListR n (step P win e) a hr
      exact ⟨s + 1, by omega, h1, h2, h3, h4⟩

/-- `decOther` names a decision. -/
theorem dec_of_decOther (e : Engine) (w : Lane) (hw : win e = some w)
    (h : decOther win y e = true) : Dec win w e ∧ w ≠ y := by
  unfold decOther at h
  rw [hw] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1, hw, h.2⟩, h.1.2⟩

/-- **A decision is followed by two cycles with none.** -/
theorem dec_spacing (e : Engine) (w : Lane) (h : Dec win w e) :
    decOther win y (run P win 1 e) = false ∧ decOther win y (run P win 2 e) = false := by
  obtain ⟨h1, _⟩ := step_of_dec P win e w h
  obtain ⟨h3, _⟩ := step_drive P win (step P win e) h1
  have e1 : run P win 1 e = step P win e := rfl
  have e2 : run P win 2 e = step P win (step P win e) := rfl
  constructor
  · rw [e1]; unfold decOther; cases win (step P win e) <;> simp [h1]
  · rw [e2]; unfold decOther; cases win (step P win (step P win e)) <;> simp [h3]

theorem decOther_ge3 (e : Engine) (w : Lane) (h : Dec win w e) (s : Nat)
    (hs : decOther win y (run P win (s + 1) e) = true) : 2 ≤ s := by
  obtain ⟨d1, d2⟩ := dec_spacing P win y e w h
  rcases Nat.lt_or_ge s 2 with hl | hg
  · exfalso
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl
    · rw [d1] at hs; cases hs
    · rw [d2] at hs; cases hs
  · exact hg

/-- Grid indices: on the grid, equal indices mean equal timestamps. -/
theorem grid_inj (g0 Pd a b : Nat) (ha : g0 ≤ a) (hb : g0 ≤ b) (hma : (a - g0) % Pd = 0)
    (hmb : (b - g0) % Pd = 0) (h : (a - g0) / Pd = (b - g0) / Pd) : a = b := by
  have e1 := Nat.div_add_mod (a - g0) Pd
  have e2 := Nat.div_add_mod (b - g0) Pd
  rw [hma, h] at e1
  rw [hmb] at e2
  omega

/-- **The triples are ordered: 3 cycles apart, no (lane, index) twice.** -/
theorem pair_decListR (hdly : ∀ z, z ≠ y → 0 < P.dly z) :
    ∀ n (e : Engine),
    (∀ s z, z ≠ y → g0 z ≤ (run P win s e).ts z ∧ ((run P win s e).ts z - g0 z) % Pd z = 0) →
      (decListR P win y g0 Pd n e).Pairwise (fun a b => a.1 + 3 ≤ b.1) ∧
      (decListR P win y g0 Pd n e).Pairwise (fun a b => a.2 ≠ b.2)
  | 0, _, _ => by simp [decListR]
  | n + 1, e, hgrid => by
    have hgrid' : ∀ s z, z ≠ y → g0 z ≤ (run P win s (step P win e)).ts z ∧
        ((run P win s (step P win e)).ts z - g0 z) % Pd z = 0 := fun s z hz => hgrid (s + 1) z hz
    obtain ⟨ih1, ih2⟩ := pair_decListR hdly n (step P win e) hgrid'
    show (_ ++ decListR P win y g0 Pd n (step P win e)).Pairwise _ ∧
      (_ ++ decListR P win y g0 Pd n (step P win e)).Pairwise _
    cases hw : win e with
    | none => simp only [List.nil_append]; exact ⟨ih1, ih2⟩
    | some w =>
      simp only
      split
      · rename_i hd
        obtain ⟨hD, hwy⟩ := dec_of_decOther win y e w hw hd
        -- the writeback two cycles on moves w's timestamp past e's
        have hwb := dec_wb P win e 0 w hD
        have hts2 := (dec_ts P win e 0 w hD).1
        have hts3 : (run P win 3 e).ts w = (run P win 2 e).ts w + P.dly w + P.ext (run P win 2 e).now w := by
          rw [show (3 : Nat) = 2 + 1 from rfl, run_succ', ts_step, if_pos hwb, Nat.add_assoc]
        have hdw := hdly w hwy
        have h0 : run P win 0 e = e := rfl
        have hts2' : (run P win 2 e).ts w = e.ts w := hts2
        refine ⟨List.pairwise_append.mpr ⟨by simp, ih1, ?_⟩, List.pairwise_append.mpr ⟨by simp, ih2, ?_⟩⟩
        · intro a ha b hb
          simp only [List.mem_singleton] at ha
          subst ha
          obtain ⟨s, _, hds, _, hb1, _⟩ := mem_decListR P win y g0 Pd n (step P win e) b hb
          have hs := decOther_ge3 P win y e w hD s hds
          have hn := now_run P win s (step P win e)
          have hn1 : (step P win e).now = e.now + 1 := rfl
          show e.now + 3 ≤ b.1
          omega
        · intro a ha b hb
          simp only [List.mem_singleton] at ha
          subst ha
          obtain ⟨s, _, hds, hwb', hb1, hb2⟩ := mem_decListR P win y g0 Pd n (step P win e) b hb
          have hs := decOther_ge3 P win y e w hD s hds
          intro heq
          have hz : b.2.1 = w := (congrArg Prod.fst heq).symm
          have hk : b.2.2 = (e.ts w - g0 w) / Pd w := (congrArg Prod.snd heq).symm
          rw [hz] at hb2
          have hrun : run P win s (step P win e) = run P win (s + 1) e := rfl
          rw [hrun] at hb2
          have hmo := ts_mono P win w e 3 (s + 1) (by omega)
          obtain ⟨ga, ma⟩ := hgrid 0 w hwy
          obtain ⟨gb, mb⟩ := hgrid (s + 1) w hwy
          rw [h0] at ga ma
          have := grid_inj (g0 w) (Pd w) _ _ ga gb ma mb (hk.symm.trans hb2)
          omega
      · simp only [List.nil_append]; exact ⟨ih1, ih2⟩

/-- **The grid from the program**: a lane starting on its grid, whose `dly` and every `ext` are
multiples of its period, stays on it (its `ts` moves only at its writebacks, by `dly + ext`). -/
theorem grid_run (z : Lane) (hd : P.dly z % Pd z = 0) (he : ∀ n, P.ext n z % Pd z = 0) :
    ∀ s (e : Engine), g0 z ≤ e.ts z → (e.ts z - g0 z) % Pd z = 0 →
      g0 z ≤ (run P win s e).ts z ∧ ((run P win s e).ts z - g0 z) % Pd z = 0
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | s + 1, e, h1, h2 => by
    have ht := ts_step P win e z
    have hx : (if IsWB z e then P.dly z + P.ext e.now z else 0) % Pd z = 0 := by
      split
      · rw [Nat.add_mod, hd, he]; simp
      · exact Nat.zero_mod _
    have h1' : g0 z ≤ (step P win e).ts z := by rw [ht]; omega
    have h2' : ((step P win e).ts z - g0 z) % Pd z = 0 := by
      rw [ht, show e.ts z + (if IsWB z e then P.dly z + P.ext e.now z else 0) - g0 z
        = (e.ts z - g0 z) + (if IsWB z e then P.dly z + P.ext e.now z else 0) by omega,
        Nat.add_mod, h2, hx]
      simp
    exact grid_run z hd he s (step P win e) h1' h2'

/-- **`hM` from the grid.** -/
theorem hM_grid (R : Lane → Nat) (K M : Nat)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hdly : ∀ z, z ≠ y → 0 < P.dly z) (e : Engine)
    (hgrid : ∀ s z, z ≠ y → g0 z ≤ (run P win s e).ts z ∧ ((run P win s e).ts z - g0 z) % Pd z = 0)
    (hR : ∀ s z, z ≠ y → s < K + 2 → P.live z = true → IsWB z (run P win s e) →
      (run P win s e).now ≤ (run P win s e).ts z + R z + 2)
    (hpack : PackBound g0 Pd R y K M) :
    cnt P win (fun e => decOther win y e = true) K e ≤ M := by
  rw [← decListR_len]
  obtain ⟨h1, h2⟩ := pair_decListR P win y g0 Pd hdly K e hgrid
  apply hpack e.now _ h1 h2
  intro a ha
  obtain ⟨s, hs, hd, hw, ha1, ha2⟩ := mem_decListR P win y g0 Pd K e a ha
  obtain ⟨hD, hwy⟩ := dec_of_decOther win y _ a.2.1 hw hd
  have hn := now_run P win s e
  have hrel := (hwin _ _ hw).2
  have hwb := dec_wb P win e s a.2.1 hD
  obtain ⟨ht2, hn2⟩ := dec_ts P win e s a.2.1 hD
  have hb := hR (s + 2) a.2.1 hwy (by omega) (hwin _ _ hw).1 hwb
  rw [ht2, hn2] at hb
  obtain ⟨gg, gm⟩ := hgrid s a.2.1 hwy
  have hk := Nat.div_add_mod ((run P win s e).ts a.2.1 - g0 a.2.1) (Pd a.2.1)
  rw [gm, ← ha2] at hk
  refine ⟨by omega, by omega, hwy, ?_, ?_⟩
  · rw [Nat.mul_comm] at hk ⊢; omega
  · rw [Nat.mul_comm] at hk ⊢; omega

end

end JLane
