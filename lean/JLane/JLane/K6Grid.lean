import JLane.K6Edf
import JLane.GridPack
/-!
# 12-27 -- the grid route on K6's armed run (`GridPack` / `MixedClose` carried to K6)

`K6Edf.closeA_joint_rel_edf` bounds every lane's decisions in a waiting lane's window by EDF.
On two shipped programs (pair_busy, uart_tx_busy) one lane `y0` waits behind four lanes that
release together on a common grid, and the EDF count leaves `y0` with a response bound (38, 158)
its own words cannot space (`hgap`: release gap 40 and 20). The old engine's answer was the GRID
(`GridPack.hM_grid`, `MixedClose.wb_close_mixed`): every other lane's timestamp moves only at
its writebacks, by a positive multiple of its period, so its releases sit on fixed cycles and
the other-lane decisions in a `K`-window obey the per-image packing bound `PackBound` the
certificate evaluates exactly. This file carries that to K6's armed run:

* `ts_stepK` / `grid_runK` -- on a program that never arms a lane (`hunA`) a lane's `ts` moves
  only at its writeback, by `dly + ext`; priced on a multiple of `Pd`, it stays on its grid;
* `decListK` -- the other-lane decisions of a window as (cycle, lane, grid index) triples;
  `pair_decListK` -- 3 cycles apart (a decision is followed by DRIVE and WB) and no
  (lane, index) twice (its `ts` moves on at its writeback);
* `hM_gridK` -- `hM` from `PackBound`: each triple sits in `[ts, ts + Q]` (released by `hwin`;
  decided within `Rr z ≤ Q z` by the induction's bound on its writeback two cycles on, the
  rebase bit clear, `hreb0`);
* `closeA_joint_rel_w2` -- `K6Edf.closeA_joint_rel_w` with the window count `hMw` given the
  window's full `c + K y + 2 ≤ t` (the decisions' writebacks are inside the induction);
* `closeA_joint_rel_grid` -- the closure with `y0`'s count from the grid (`hK0`, `hpack0`) and
  every other lane's by EDF (`hm1`, `hspan`, `hGe`, `hK` asked of `y ≠ y0` only), on a program
  with no ARM word (`hunA`, `hreb0`: no lane is ever armed, no rebase bit is ever set); every
  other premise is `closeA_joint_rel_edf`'s. `wb_closeA_D_rel_grid` / `head_rel_K6_grid`: its
  first and third parts.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- One cycle's other-lane decision, as a (cycle, lane, grid index) triple (or none). -/
def entK (y : Lane) (g0 Pd : Lane → Nat) (A : EngBA) : List (Nat × Lane × Nat) :=
  match winA win A.armed A.X.x.e with
  | some w => if decOther (winA win A.armed) y A.X.x.e = true
      then [(A.X.x.e.now, w, (A.X.x.e.ts w - g0 w) / Pd w)] else []
  | none => []

/-- The other-lane decisions of cycles `c, …, c + n - 1` of `R`, in order. -/
def decListK (R : Nat → EngBA) (y : Lane) (g0 Pd : Lane → Nat) (c : Nat) :
    Nat → List (Nat × Lane × Nat)
  | 0 => []
  | n + 1 => decListK R y g0 Pd c n ++ entK win y g0 Pd (R (c + n))

theorem entK_len (y : Lane) (g0 Pd : Lane → Nat) (A : EngBA) :
    (entK win y g0 Pd A).length
      = if decOther (winA win A.armed) y A.X.x.e = true then 1 else 0 := by
  unfold entK
  cases hw : winA win A.armed A.X.x.e with
  | none =>
    have : decOther (winA win A.armed) y A.X.x.e = false := by unfold decOther; rw [hw]
    simp [this]
  | some w =>
    simp only
    split <;> simp_all

theorem decListK_len (R : Nat → EngBA) (y : Lane) (g0 Pd : Lane → Nat) (c : Nat) :
    ∀ n, (decListK win R y g0 Pd c n).length
      = cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c n
  | 0 => rfl
  | n + 1 => by
    show (decListK win R y g0 Pd c n ++ entK win y g0 Pd (R (c + n))).length
      = cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c n
        + (if decOther (winA win (R (c + n)).armed) y (R (c + n)).X.x.e = true then 1 else 0)
    rw [List.length_append, decListK_len R y g0 Pd c n, entK_len]

theorem mem_entK (y : Lane) (g0 Pd : Lane → Nat) (A : EngBA) (a : Nat × Lane × Nat)
    (h : a ∈ entK win y g0 Pd A) :
    decOther (winA win A.armed) y A.X.x.e = true ∧ winA win A.armed A.X.x.e = some a.2.1 ∧
      a.1 = A.X.x.e.now ∧ a.2.2 = (A.X.x.e.ts a.2.1 - g0 a.2.1) / Pd a.2.1 := by
  unfold entK at h
  cases hw : winA win A.armed A.X.x.e with
  | none => rw [hw] at h; simp at h
  | some w =>
    rw [hw] at h
    simp only at h
    split at h
    · rename_i hd
      simp only [List.mem_singleton] at h
      subst h
      exact ⟨hd, rfl, rfl, rfl⟩
    · simp at h

theorem mem_decListK (R : Nat → EngBA) (y : Lane) (g0 Pd : Lane → Nat) (c : Nat) :
    ∀ n a, a ∈ decListK win R y g0 Pd c n → ∃ s, s < n ∧
      decOther (winA win (R (c + s)).armed) y (R (c + s)).X.x.e = true ∧
      winA win (R (c + s)).armed (R (c + s)).X.x.e = some a.2.1 ∧
      a.1 = (R (c + s)).X.x.e.now ∧
      a.2.2 = ((R (c + s)).X.x.e.ts a.2.1 - g0 a.2.1) / Pd a.2.1
  | 0, _, h => by simp [decListK] at h
  | n + 1, a, h => by
    have h' : a ∈ decListK win R y g0 Pd c n ++ entK win y g0 Pd (R (c + n)) := h
    rcases List.mem_append.mp h' with hl | hr
    · obtain ⟨s, hs, h1⟩ := mem_decListK R y g0 Pd c n a hl
      exact ⟨s, by omega, h1⟩
    · exact ⟨n, by omega, mem_entK win y g0 Pd _ a hr⟩

/-- An other-lane decision is a dispatcher decision of its winner. -/
theorem decOther_dec (y : Lane) (A : EngBA) (w : Lane)
    (hw : winA win A.armed A.X.x.e = some w)
    (h : decOther (winA win A.armed) y A.X.x.e = true) : DecA win w A ∧ w ≠ y :=
  dec_of_decOther (winA win A.armed) y A.X.x.e w hw h

theorem decOther_idle (wn : Engine → Option Lane) (y : Lane) (e : Engine)
    (h : decOther wn y e = true) : e.st = .idle := by
  unfold decOther at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  · cases h

/-- A list of at most one element is pairwise for any relation. -/
theorem pairwise_len_le_one {α : Type} (r : α → α → Prop) :
    ∀ (l : List α), l.length ≤ 1 → l.Pairwise r
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton r a
  | _ :: _ :: _, h => by simp at h

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

/-- **An unarmed lane's timestamp**: it moves only at its writeback, by `dly + ext`. -/
theorem ts_stepK (z : Lane) (n : Nat) (ha : (R n).armed z = false) :
    (R (n + 1)).X.x.e.ts z = (R n).X.x.e.ts z
      + (if IsWB z (R n).X.x.e then P.dly z + P.ext (R n).X.x.e.now z else 0) := by
  obtain ⟨ftw, pet, k, h⟩ := hR n
  rw [h, (stepBT6_ts_reb P win usb sreq isArm edge ftw pet k (R n) z ha).1]
  unfold tsNext
  by_cases hw : (R n).X.x.e.st = .wb ∧ z = (R n).X.x.e.cur
  · have hw' : IsWB z (R n).X.x.e := ⟨hw.1, hw.2.symm⟩
    rw [if_pos hw, if_pos hw', Nat.add_assoc]
  · have hw' : ¬IsWB z (R n).X.x.e := fun h' => hw ⟨h'.1, h'.2.symm⟩
    rw [if_neg hw, if_neg hw', Nat.add_zero]

theorem ts_monoK (z : Lane) (hna : ∀ n, (R n).armed z = false) (a : Nat) :
    ∀ j, (R a).X.x.e.ts z ≤ (R (a + j)).X.x.e.ts z
  | 0 => Nat.le_refl _
  | j + 1 => by
    have h1 := ts_monoK z hna a j
    have h2 := ts_stepK P win usb sreq isArm edge R hR z (a + j) (hna (a + j))
    rw [show a + (j + 1) = a + j + 1 by omega, h2]
    omega

/-- **The grid from the program**: an unarmed lane starting on its grid, every writeback priced
on a multiple of its period, stays on it. -/
theorem grid_runK (z : Lane) (g0 Pd : Nat) (hna : ∀ n, (R n).armed z = false)
    (hpr : ∀ n, IsWB z (R n).X.x.e → (P.dly z + P.ext (R n).X.x.e.now z) % Pd = 0)
    (h0 : g0 ≤ (R 0).X.x.e.ts z ∧ ((R 0).X.x.e.ts z - g0) % Pd = 0) :
    ∀ n, g0 ≤ (R n).X.x.e.ts z ∧ ((R n).X.x.e.ts z - g0) % Pd = 0
  | 0 => h0
  | n + 1 => by
    obtain ⟨h1, h2⟩ := grid_runK z g0 Pd hna hpr h0 n
    have ht := ts_stepK P win usb sreq isArm edge R hR z n (hna n)
    have hx : (if IsWB z (R n).X.x.e then P.dly z + P.ext (R n).X.x.e.now z else 0) % Pd = 0 := by
      split
      · rename_i hw; exact hpr n hw
      · exact Nat.zero_mod _
    refine ⟨by rw [ht]; omega, ?_⟩
    rw [ht, show (R n).X.x.e.ts z
        + (if IsWB z (R n).X.x.e then P.dly z + P.ext (R n).X.x.e.now z else 0) - g0
        = ((R n).X.x.e.ts z - g0)
          + (if IsWB z (R n).X.x.e then P.dly z + P.ext (R n).X.x.e.now z else 0) by omega,
      Nat.add_mod, h2, hx]
    simp

/-- **Two other-lane decisions are a dispatch apart.** -/
theorem decOther_sepK (y : Lane) (a b : Nat) (hab : a < b)
    (ha : decOther (winA win (R a).armed) y (R a).X.x.e = true)
    (hb : decOther (winA win (R b).armed) y (R b).X.x.e = true) : a + 3 ≤ b := by
  cases hw : winA win (R a).armed (R a).X.x.e with
  | none =>
    exfalso
    have : decOther (winA win (R a).armed) y (R a).X.x.e = false := by unfold decOther; rw [hw]
    rw [this] at ha; cases ha
  | some w =>
    obtain ⟨hd, _⟩ := decOther_dec win y (R a) w hw ha
    obtain ⟨hd1, hw2⟩ := runA_dec_wb P win usb sreq isArm edge R hR w a hd
    have hbi := decOther_idle _ y _ hb
    rcases Nat.lt_or_ge b (a + 3) with hlt | hge
    · exfalso
      rcases (show b = a + 1 ∨ b = a + 2 by omega) with rfl | rfl
      · rw [hd1] at hbi; cases hbi
      · rw [hw2.1] at hbi; cases hbi
    · exact hge

/-- **The triples are ordered**: 3 cycles apart, no (lane, index) twice. -/
theorem pair_decListK (y : Lane) (g0 Pd : Lane → Nat)
    (hna : ∀ n z, (R n).armed z = false)
    (hpos : ∀ z n, z ≠ y → IsWB z (R n).X.x.e → 0 < P.dly z + P.ext (R n).X.x.e.now z)
    (hgrid : ∀ n z, z ≠ y → g0 z ≤ (R n).X.x.e.ts z ∧ ((R n).X.x.e.ts z - g0 z) % Pd z = 0)
    (c : Nat) : ∀ n,
      (decListK win R y g0 Pd c n).Pairwise (fun a b => a.1 + 3 ≤ b.1) ∧
      (decListK win R y g0 Pd c n).Pairwise (fun a b => a.2 ≠ b.2)
  | 0 => by simp [decListK]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := pair_decListK y g0 Pd hna hpos hgrid c n
    have hle : (entK win y g0 Pd (R (c + n))).length ≤ 1 := by
      rw [entK_len]; split <;> omega
    have hcross : ∀ a, a ∈ decListK win R y g0 Pd c n → ∀ b, b ∈ entK win y g0 Pd (R (c + n)) →
        a.1 + 3 ≤ b.1 ∧ a.2 ≠ b.2 := by
      intro a ha b hb
      obtain ⟨s, hs, hda, hwa, ha1, ha2⟩ := mem_decListK win R y g0 Pd c n a ha
      obtain ⟨hdb, _hwb, hb1, hb2⟩ := mem_entK win y g0 Pd _ b hb
      have hsep := decOther_sepK P win usb sreq isArm edge R hR y (c + s) (c + n) (by omega)
        hda hdb
      have hn1 := runA_now P win usb sreq isArm edge R hR (c + s)
      have hn2 := runA_now P win usb sreq isArm edge R hR (c + n)
      refine ⟨by omega, fun heq => ?_⟩
      have hz : a.2.1 = b.2.1 := congrArg Prod.fst heq
      have hk : a.2.2 = b.2.2 := congrArg Prod.snd heq
      obtain ⟨hD, hwy⟩ := decOther_dec win y (R (c + s)) a.2.1 hwa hda
      -- the writeback two cycles on moves the lane's timestamp past the decision's
      obtain ⟨hd1, hwb2⟩ := runA_dec_wb P win usb sreq isArm edge R hR a.2.1 (c + s) hD
      have hi : ¬IsWB a.2.1 (R (c + s)).X.x.e := not_wb_of_st _ _ (by rw [hD.1]; decide)
      have hd' : ¬IsWB a.2.1 (R (c + s + 1)).X.x.e := not_wb_of_st _ _ (by rw [hd1]; decide)
      have t1 := ts_stepK P win usb sreq isArm edge R hR a.2.1 (c + s) (hna _ _)
      have t2 := ts_stepK P win usb sreq isArm edge R hR a.2.1 (c + s + 1) (hna _ _)
      have t3 := ts_stepK P win usb sreq isArm edge R hR a.2.1 (c + s + 2) (hna _ _)
      rw [if_neg hi] at t1
      rw [if_neg hd', show c + s + 1 + 1 = c + s + 2 by omega] at t2
      rw [if_pos hwb2] at t3
      have hp := hpos a.2.1 (c + s + 2) hwy hwb2
      have hmo := ts_monoK P win usb sreq isArm edge R hR a.2.1 (fun m => hna m _) (c + s + 3)
        (n - s - 3)
      rw [show c + s + 3 + (n - s - 3) = c + n by omega] at hmo
      obtain ⟨ga, ma⟩ := hgrid (c + s) a.2.1 hwy
      obtain ⟨gb, mb⟩ := hgrid (c + n) a.2.1 hwy
      have hidx : ((R (c + s)).X.x.e.ts a.2.1 - g0 a.2.1) / Pd a.2.1
          = ((R (c + n)).X.x.e.ts a.2.1 - g0 a.2.1) / Pd a.2.1 := by
        rw [← ha2, hk, hb2, ← hz]
      have := grid_inj (g0 a.2.1) (Pd a.2.1) _ _ ga gb ma mb hidx
      rw [show c + s + 2 + 1 = c + s + 3 by omega] at t3
      omega
    exact ⟨List.pairwise_append.mpr ⟨ih1, pairwise_len_le_one _ _ hle,
        fun a ha b hb => (hcross a ha b hb).1⟩,
      List.pairwise_append.mpr ⟨ih2, pairwise_len_le_one _ _ hle,
        fun a ha b hb => (hcross a ha b hb).2⟩⟩

/-- **`hM` from the grid** (`GridPack.hM_grid` on K6's run): on a program that never arms a lane
and never sets a rebase bit, the other-lane decisions in a `K`-window of `y`'s wait are at most
the packing bound `M`, given each other lane's writebacks within `release + Rr + 2` up to the
window's last decision's writeback (`IH`, `c + K + 2 ≤ t`) and `Rr z ≤ Q z`. -/
theorem hM_gridK (y : Lane) (g0 Pd Q : Lane → Nat) (Rr : Lane → Nat → Nat) (K M : Nat)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hna : ∀ n z, (R n).armed z = false) (hreb0 : ∀ n z, (R n).X.reb z = false)
    (hpos : ∀ z n, z ≠ y → IsWB z (R n).X.x.e → 0 < P.dly z + P.ext (R n).X.x.e.now z)
    (hgrid : ∀ n z, z ≠ y → g0 z ≤ (R n).X.x.e.ts z ∧ ((R n).X.x.e.ts z - g0 z) % Pd z = 0)
    (hQ : ∀ z n, z ≠ y → Rr z n ≤ Q z)
    (t c : Nat) (hct : c + K + 2 ≤ t)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hpack : PackBound g0 Pd Q y K M) :
    cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c K ≤ M := by
  rw [← decListK_len win R y g0 Pd c K]
  obtain ⟨h1, h2⟩ := pair_decListK P win usb sreq isArm edge R hR y g0 Pd hna hpos hgrid c K
  apply hpack (R c).X.x.e.now _ h1 h2
  intro a ha
  obtain ⟨s, hs, hd, hw, ha1, ha2⟩ := mem_decListK win R y g0 Pd c K a ha
  obtain ⟨hD, hwy⟩ := decOther_dec win y (R (c + s)) a.2.1 hw hd
  have hn := runA_now P win usb sreq isArm edge R hR (c + s)
  have hn0 := runA_now P win usb sreq isArm edge R hR c
  have hw' := hwin _ _ (winA_some win _ _ _ hw)
  -- the decision's writeback, two cycles on, within the induction's bound
  obtain ⟨hd1, hwb2⟩ := runA_dec_wb P win usb sreq isArm edge R hR a.2.1 (c + s) hD
  have hb := IH (c + s + 2) (by omega) a.2.1 hw'.1 hwb2
  have hn2 := runA_now P win usb sreq isArm edge R hR (c + s + 2)
  have hi : ¬IsWB a.2.1 (R (c + s)).X.x.e := not_wb_of_st _ _ (by rw [hD.1]; decide)
  have hd' : ¬IsWB a.2.1 (R (c + s + 1)).X.x.e := not_wb_of_st _ _ (by rw [hd1]; decide)
  have r1 := (runA_rel_step P win usb sreq isArm edge R hR a.2.1 (c + s) (hna _ _)).2 hi
  have r2 := (runA_rel_step P win usb sreq isArm edge R hR a.2.1 (c + s + 1) (hna _ _)).2 hd'
  rw [show c + s + 1 + 1 = c + s + 2 by omega] at r2
  have hrel := rel_eq (R (c + s)).X a.2.1
  rw [hreb0 (c + s) a.2.1] at hrel
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at hrel
  have hq := hQ a.2.1 (c + s + 2) hwy
  obtain ⟨gg, gm⟩ := hgrid (c + s) a.2.1 hwy
  have hk := Nat.div_add_mod ((R (c + s)).X.x.e.ts a.2.1 - g0 a.2.1) (Pd a.2.1)
  rw [gm, ← ha2] at hk
  have hk' : Pd a.2.1 * a.2.2 = (R (c + s)).X.x.e.ts a.2.1 - g0 a.2.1 := by omega
  have hup : (R (c + s)).X.x.e.now ≤ (R (c + s)).X.x.e.ts a.2.1 + Q a.2.1 := by omega
  have hlo := hw'.2
  refine ⟨by omega, by omega, hwy, by omega, by omega⟩

/-- On a program that never arms (`hnoarm`), no lane is ever armed. -/
theorem unarmed_of_noarm (h0a : ∀ l, (R 0).armed l = false)
    (hnoarm : ∀ n l, (R n).arms P isArm l = false) : ∀ n l, (R n).armed l = false
  | 0, l => h0a l
  | n + 1, l => runA_armed_succ_false P win usb sreq isArm edge R hR l n
      (unarmed_of_noarm h0a hnoarm n l) (hnoarm n l)

end run

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **`K6Edf.closeA_joint_rel_w` with the window count given the full window.** Its proof, with
`hMw` asked on the windows `wb_stepAUw` uses (`c + K y + 2 ≤ t`: every decision of the window has
its writeback inside the induction) -- the grid count needs each decision's writeback bound. -/
theorem closeA_joint_rel_w2 (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (𝓡 t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (M : Lane → Nat) (hK : ∀ y, 3 * M y + S y + 3 ≤ K y)
    (hMw : ∀ y t, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓡 t').X.x.e →
        (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel z + Rr z t' + 2) →
      (∀ n, n < t → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
        ((𝓡 n).armed y = true ∨ (𝓡 n).X.rel y + lat y n ≤ (𝓡 n).X.x.e.now) →
        (𝓡 n).X.x.e.headValid y = true) →
      ∀ c, c + K y + 2 ≤ t → WinE win (fun n => 𝓡 n) y (lat y) c (K y) →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) (fun n => 𝓡 n) c (K y) ≤ M y)
    (hMp : ∀ z p, P.live z = true →
      (∀ t', t' < p → ∀ l, P.live l = true → IsWB l (𝓡 t').X.x.e →
        (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel l + Rr l t' + 2) →
      (∀ n, n < p → (𝓡 n).X.x.e.st = .idle → WaitE win z (𝓡 n) →
        ((𝓡 n).armed z = true ∨ (𝓡 n).X.rel z + lat z n ≤ (𝓡 n).X.x.e.now) →
        (𝓡 n).X.x.e.headValid z = true) →
      ∀ c, c + K z ≤ p → WinP win (fun n => 𝓡 n) z c (K z) →
      cntA (fun A => decOther (winA win A.armed) z A.X.x.e) (fun n => 𝓡 n) c (K z) ≤ M z)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (𝓡 n).armed z = true → notmo (𝓡 n) z = true →
      (𝓡 n).X.x.e.now < (𝓡 n).X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (𝓡 p1).endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => 𝓡 n) p1 n →
      (𝓡 (p1 + n)).endsT win notmo z = true →
      (𝓡 (p1 + 1)).X.rel z + GD y z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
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
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (Rr y) (Zc y) (fun n => lat y (n + 1)) (fun n => rbitA (𝓡 n) y))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => Rr y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)) (fun n => rbitA (𝓡 (f + 3 + n)) y))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    (∀ t y, P.live y = true → IsWB y (𝓡 t).X.x.e →
      (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + Rr y t + 2) ∧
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
        (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + Rr y t + 2) ∧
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
          (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel z + Rr z t' + 2 :=
        fun t' h' => (ih t' (by omega)).1
      have IHp : ∀ p, p < t → ∀ z, (𝓡 p).tmo win z = true →
          (𝓡 p).X.x.e.now + 1 ≤ (𝓡 p).X.x.e.ts z + K z := fun p h' => (ih p (by omega)).2.1
      have IHh : ∀ y n, n < t → P.live y = true → (𝓡 n).X.x.e.st = .idle →
          WaitE win y (𝓡 n) →
          ((𝓡 n).armed y = true ∨ (𝓡 n).X.rel y + lat y n ≤ (𝓡 n).X.x.e.now) →
          (𝓡 n).X.x.e.headValid y = true :=
        fun y n hn => (ih n (by omega)).2.2 y
      refine ⟨fun y hy hwb => ?_, fun z htm => ?_, fun y hy _ hwt hl => ?_⟩
      · exact wb_stepAUw P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0rel h0a h0reb hwin hb
          hws K S lat Rr y hy (hlatw y) (hRr y) (hRrT y) (hgap y) (M y) (hK y) t IHw
          (fun c hc hw => hMw y t hy IHw (fun n hn => IHh y n hn hy) c hc hw)
          (fun n hn => IHh y n hn hy) hwb
          (fun c hc => by
            have h1 := disarmAU_t P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin notmo hut K
              (nD y) (GD y) (hspanD y) y (K y) c (fun z hzy => hGD y z hzy)
              (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · have htm' := htm
        unfold EngBA.tmo at htm'
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htm'
        obtain ⟨⟨⟨⟨_, _⟩, _⟩, hwz⟩, _⟩ := htm'
        have hlz := (hwin _ z hwz).1
        exact pick_boundAUw P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0a h0reb hwin hb hws
          K S lat Rr z (hgap z) (M z) (hK z) t IHw (fun n hn => IHh z n hn hlz) (fun c hc => by
            have h1 := disarmAU_t P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin notmo hut K
              (nD z) (GD z) (hspanD z) z (K z) c (fun l hl => hGD z l hl)
              (fun p hp l ht => IHp p (by omega) l ht)
            have h2 := hSD z
            omega)
          (fun c hc hw => hMp z t hlz IHw (fun n hn => IHh z n hn hlz) c hc hw) htm
      · cases ha : (𝓡 t).armed y with
        | true =>
          exact head_armed_wait6 P win usb sreq isArm edge ftwt pett kt A0 hb h0a hW y hy
            (fun x t' hx hm hp hr => hwinA y x t' hy hx hm hp hr) t ha hwt
        | false =>
          have hlate : (𝓡 t).X.rel y + lat y t ≤ (𝓡 t).X.x.e.now := by
            rcases hl with h | h
            · rw [ha] at h; cases h
            · exact h
          exact head_wait_certR P win usb sreq isArm edge ftwt pett kt A0 hok h0p hk0 h0a hW y hy
            (Bc y) (Rr y) (Zc y) (lat y) (hlat y) (fun j => hT y j hy) (fun j => hft y j hy)
            (fun f => hedge y f hy) (hn0 y hy) (hH0 y hy) (fun t' hq => hC0 y t' hy hq)
            (fun t' f hf he hq => hCf y t' f hy hf he hq) t
            (fun t' h' hwb => IHw t' h' y hy hwb) ha hlate
  exact ⟨fun t y hy hwb => (key (t + 1) t (by omega)).1 y hy hwb,
    fun p z htm => (key (p + 1) p (by omega)).2.1 z htm,
    fun y n hy hst hwt hl => (key (n + 1) n (by omega)).2.2 y hy hst hwt hl⟩


/-- **The grid route on K6** (12-27; `MixedClose.wb_close_mixed` carried to K6's armed run).
`K6Edf.closeA_joint_rel_edf` with one lane `y0` counted by the release grid: its window count from
`PackBound` (`hpack0`, the certificate evaluates it exactly) and its budget `hK0`; every other lane
keeps EDF (`hm1`, `hspan`, `hGe`, `hK` asked of `y ≠ y0` only). The grid needs a program with no
ARM word (`hnoarm`; no lane is ever armed, `hreb0`: no rebase bit), each other lane's writebacks
priced on a positive multiple of its period from a start on its grid (`hprice`, `hg0`: the RTL's
reset puts every `ts` at 0), and its response within `Q` (`hQ`). The conclusions are
`closeA_joint_rel_edf`'s. -/
theorem closeA_joint_rel_grid (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (𝓡 t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (y0 : Lane) (ds : Lane → Nat) (hedf : EdfLe P ds win) (m G : Lane → Lane → Nat)
    (hm1 : ∀ y z, y ≠ y0 → 1 ≤ m y z)
    (hspan : ∀ y z x1 n, y ≠ y0 → IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hGe : ∀ y z n, y ≠ y0 → z ≠ y → IsWB z (𝓡 n).X.x.e → ds y + Rr z n + 2 ≤ ds z + G y z)
    (hK : ∀ y, y ≠ y0 → 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (g0 Pd Q : Lane → Nat) (M0 : Nat) (hK0 : 3 * M0 + S y0 + 3 ≤ K y0)
    (hnoarm : ∀ n l, (𝓡 n).arms P isArm l = false) (hreb0 : ∀ n l, (𝓡 n).X.reb l = false)
    (hprice : ∀ z n, z ≠ y0 → IsWB z (𝓡 n).X.x.e →
      0 < P.dly z + P.ext (𝓡 n).X.x.e.now z ∧ (P.dly z + P.ext (𝓡 n).X.x.e.now z) % Pd z = 0)
    (hg0 : ∀ z, z ≠ y0 → g0 z ≤ (𝓡 0).X.x.e.ts z ∧ ((𝓡 0).X.x.e.ts z - g0 z) % Pd z = 0)
    (hQ : ∀ z n, z ≠ y0 → Rr z n ≤ Q z) (hpack0 : PackBound g0 Pd Q y0 (K y0) M0)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (𝓡 n).armed z = true → notmo (𝓡 n) z = true →
      (𝓡 n).X.x.e.now < (𝓡 n).X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (𝓡 p1).endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => 𝓡 n) p1 n →
      (𝓡 (p1 + n)).endsT win notmo z = true →
      (𝓡 (p1 + 1)).X.rel z + GD y z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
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
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (Rr y) (Zc y) (fun n => lat y (n + 1)) (fun n => rbitA (𝓡 n) y))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => Rr y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)) (fun n => rbitA (𝓡 (f + 3 + n)) y))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    (∀ t y, P.live y = true → IsWB y (𝓡 t).X.x.e →
      (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + Rr y t + 2) ∧
    (∀ p z, (𝓡 p).tmo win z = true → (𝓡 p).X.x.e.now + 1 ≤ (𝓡 p).X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
      ((𝓡 n).armed y = true ∨ (𝓡 n).X.rel y + lat y n ≤ (𝓡 n).X.x.e.now) →
      (𝓡 n).X.x.e.headValid y = true) := by
  have hRR : IsRunBT6 P win usb sreq isArm edge (fun n => 𝓡 n) :=
    isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0
  have hna : ∀ n l, (𝓡 n).armed l = false :=
    unarmed_of_noarm P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0a hnoarm
  have hgrid : ∀ n z, z ≠ y0 → g0 z ≤ (𝓡 n).X.x.e.ts z ∧ ((𝓡 n).X.x.e.ts z - g0 z) % Pd z = 0 :=
    fun n z hz => grid_runK P win usb sreq isArm edge (fun n => 𝓡 n) hRR z (g0 z) (Pd z)
      (fun m => hna m z) (fun m hw => (hprice z m hz hw).2) (hg0 z hz) n
  have hKp : ∀ z, 0 < K z := fun z => by
    by_cases hz : z = y0
    · subst hz; omega
    · have := hK z hz; omega
  exact closeA_joint_rel_w2 P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
    K S lat Rr hlat hRr hRrT hgap
    (fun y => if y = y0 then M0 else m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y)
    (fun y => by
      by_cases hy : y = y0
      · subst hy; dsimp only; rw [if_pos rfl]; exact hK0
      · dsimp only; rw [if_neg hy]; exact hK y hy)
    (fun y t hy IH hh c hc hw => by
      by_cases hy0 : y = y0
      · subst hy0
        dsimp only
        rw [if_pos rfl]
        exact hM_gridK P win usb sreq isArm edge (fun n => 𝓡 n) hRR y g0 Pd Q Rr (K y) M0 hwin
          hna hreb0 (fun z n hz hwz => (hprice z n hz hwz).1) hgrid hQ t c hc IH hpack0
      · dsimp only
        rw [if_neg hy0]
        exact hMw_edf P win usb sreq isArm edge (fun n => 𝓡 n) hRR ds Rr lat hedf (m y) (G y)
          (hm1 y · hy0) (fun z x1 n => hspan y z x1 n hy0) hwin y hy (fun z n => hGe y z n hy0)
          (K y) t IH hh c (by omega) hw)
    (fun z p _ _ _ c _ hw => by
      exfalso
      have ha := (hw 0 (hKp z)).2.1
      rw [hna] at ha
      cases ha)
    notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA

/-- `closeA_joint_rel_grid`, first part: every writeback within `release + Rr + 2`. -/
theorem wb_closeA_D_rel_grid (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (𝓡 t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (y0 : Lane) (ds : Lane → Nat) (hedf : EdfLe P ds win) (m G : Lane → Lane → Nat)
    (hm1 : ∀ y z, y ≠ y0 → 1 ≤ m y z)
    (hspan : ∀ y z x1 n, y ≠ y0 → IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hGe : ∀ y z n, y ≠ y0 → z ≠ y → IsWB z (𝓡 n).X.x.e → ds y + Rr z n + 2 ≤ ds z + G y z)
    (hK : ∀ y, y ≠ y0 → 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (g0 Pd Q : Lane → Nat) (M0 : Nat) (hK0 : 3 * M0 + S y0 + 3 ≤ K y0)
    (hnoarm : ∀ n l, (𝓡 n).arms P isArm l = false) (hreb0 : ∀ n l, (𝓡 n).X.reb l = false)
    (hprice : ∀ z n, z ≠ y0 → IsWB z (𝓡 n).X.x.e →
      0 < P.dly z + P.ext (𝓡 n).X.x.e.now z ∧ (P.dly z + P.ext (𝓡 n).X.x.e.now z) % Pd z = 0)
    (hg0 : ∀ z, z ≠ y0 → g0 z ≤ (𝓡 0).X.x.e.ts z ∧ ((𝓡 0).X.x.e.ts z - g0 z) % Pd z = 0)
    (hQ : ∀ z n, z ≠ y0 → Rr z n ≤ Q z) (hpack0 : PackBound g0 Pd Q y0 (K y0) M0)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (𝓡 n).armed z = true → notmo (𝓡 n) z = true →
      (𝓡 n).X.x.e.now < (𝓡 n).X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (𝓡 p1).endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => 𝓡 n) p1 n →
      (𝓡 (p1 + n)).endsT win notmo z = true →
      (𝓡 (p1 + 1)).X.rel z + GD y z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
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
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (Rr y) (Zc y) (fun n => lat y (n + 1)) (fun n => rbitA (𝓡 n) y))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => Rr y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)) (fun n => rbitA (𝓡 (f + 3 + n)) y))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ t y, P.live y = true → IsWB y (𝓡 t).X.x.e →
      (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + Rr y t + 2 :=
  (closeA_joint_rel_grid P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws K S lat Rr hlat hRr hRrT hgap y0 ds hedf m G hm1 hspan hGe hK g0 Pd Q M0 hK0 hnoarm hreb0 hprice hg0 hQ hpack0 notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).1

/-- `closeA_joint_rel_grid`, third part: a waiting lane's head is valid once it is
armed or `lat` past its release. -/
theorem head_rel_K6_grid (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (𝓡 t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (y0 : Lane) (ds : Lane → Nat) (hedf : EdfLe P ds win) (m G : Lane → Lane → Nat)
    (hm1 : ∀ y z, y ≠ y0 → 1 ≤ m y z)
    (hspan : ∀ y z x1 n, y ≠ y0 → IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hGe : ∀ y z n, y ≠ y0 → z ≠ y → IsWB z (𝓡 n).X.x.e → ds y + Rr z n + 2 ≤ ds z + G y z)
    (hK : ∀ y, y ≠ y0 → 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (g0 Pd Q : Lane → Nat) (M0 : Nat) (hK0 : 3 * M0 + S y0 + 3 ≤ K y0)
    (hnoarm : ∀ n l, (𝓡 n).arms P isArm l = false) (hreb0 : ∀ n l, (𝓡 n).X.reb l = false)
    (hprice : ∀ z n, z ≠ y0 → IsWB z (𝓡 n).X.x.e →
      0 < P.dly z + P.ext (𝓡 n).X.x.e.now z ∧ (P.dly z + P.ext (𝓡 n).X.x.e.now z) % Pd z = 0)
    (hg0 : ∀ z, z ≠ y0 → g0 z ≤ (𝓡 0).X.x.e.ts z ∧ ((𝓡 0).X.x.e.ts z - g0 z) % Pd z = 0)
    (hQ : ∀ z n, z ≠ y0 → Rr z n ≤ Q z) (hpack0 : PackBound g0 Pd Q y0 (K y0) M0)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (𝓡 n).armed z = true → notmo (𝓡 n) z = true →
      (𝓡 n).X.x.e.now < (𝓡 n).X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (𝓡 p1).endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => 𝓡 n) p1 n →
      (𝓡 (p1 + n)).endsT win notmo z = true →
      (𝓡 (p1 + 1)).X.rel z + GD y z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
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
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (Rr y) (Zc y) (fun n => lat y (n + 1)) (fun n => rbitA (𝓡 n) y))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => Rr y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)) (fun n => rbitA (𝓡 (f + 3 + n)) y))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ y n, P.live y = true → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
      ((𝓡 n).armed y = true ∨ (𝓡 n).X.rel y + lat y n ≤ (𝓡 n).X.x.e.now) →
      (𝓡 n).X.x.e.headValid y = true :=
  (closeA_joint_rel_grid P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws K S lat Rr hlat hRr hRrT hgap y0 ds hedf m G hm1 hspan hGe hK g0 Pd Q M0 hK0 hnoarm hreb0 hprice hg0 hQ hpack0 notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).2.2

end

#print axioms entK_len
#print axioms decListK_len
#print axioms mem_entK
#print axioms mem_decListK
#print axioms decOther_dec
#print axioms decOther_idle
#print axioms pairwise_len_le_one
#print axioms ts_stepK
#print axioms ts_monoK
#print axioms grid_runK
#print axioms decOther_sepK
#print axioms pair_decListK
#print axioms hM_gridK
#print axioms unarmed_of_noarm
#print axioms closeA_joint_rel_w2
#print axioms closeA_joint_rel_grid
#print axioms wb_closeA_D_rel_grid
#print axioms head_rel_K6_grid

end JLane
