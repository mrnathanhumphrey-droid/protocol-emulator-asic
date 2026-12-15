import JLane.K6Late
/-!
# Step 2c (12-15, Lean audit) -- the closure in the certificate's own terms

`K6Late` closes the late-word induction with the bound `release + lat y + K y + 2` and asks the
stretch certificate (`CertC`) with response `Rr = K + 1 + lat` in TIMESTAMP terms. `lane_cert`'s
certificate is computed in RELEASE terms (its first gap after an edge-entered word is one short
of the delay, `word_gaps`' `REBASE`, on every word type since the 12-15 fix) with `Rr = lat + R + xr`, `R = K - 1`, `xr = 1` on a FALLTHROUGH ARM's
PC+1. Its numbers did not discharge `K6Late`'s premises literally (step 2b's finding). This file
restates them so they do:

* **the bound** (`wb_closeA_D_rel`): every writeback of a live lane `y` at `t` lands within
  `release + Rr y t + 2`, given `K y + lat y t ≤ Rr y t + 1` at every writeback (`hRr`: the window
  path is `release + lat + K + 1`) and `K y + lat y t ≤ Rr y t` at the first writeback after a
  timeout pick (`hRrT`: the timeout path pays the pick's idle cycle -- lane_cert's `xr = 1` on the
  FT ARM's PC+1). A writeback after the timeout's first one is back on the window path
  (`wb_stepAR`: the window argument restarts after the earlier writeback).
* **the certificate** (`CertCR`): `CertC` with every distance in release terms. `rb x` is the
  rebase bit at `x` (the release is `ts + rb`); the release distance between retirements is
  `rel x2 - rel x`, a writeback's release gap is `gp - rb` (`K6Close.cA`'s contribution). Its `Rr`,
  `Z`, `L` are lane_cert's `Rr`, `Z`, `lat` as computed. `CertCR.toCertT` is the translation to
  GapRunT's timestamp certificate (`Rr + rb`, `Z + rb`): arithmetic only.
* **the gap** (`hgap`): `Rr + 3 + rb ≤ gp` -- check 22's `gap ≥ Rr + 3` on the release gap.
* **the span rule** (`hG`): `K y + Rr z n ≤ G y z` at `z`'s writebacks, with `m`, `G` per PAIR of
  lanes (`branch_budget._decisions(g_z, gaps_z, K_y, rmax_z)` is per pair: span_min(m) ≥ K y + 1 +
  rmax z); the disarm count `nD`, `GD` per pair likewise (`_disarm_S(y, ..)`).

With `Rr y n = K y - 1 + lat y n + xr` every premise is lane_cert's arithmetic on its own outputs.
The window lemmas are reused (`wb_bound_relAL`, `wb_bound_tmoAL`, `hrelAL_of_gap`, `hfree_runAL`,
`head_armed_wait6`, `disarmA`); the steps that carry the bound are restated (suffix `R`).
-/
namespace JLane

/-- **The stretch certificate in release terms**: `CertC` with `rb x` the rebase bit at `x` (the
release at `x` is `ts + rb x`). Release distances are `(ts x2 + rb x2) - (ts x + rb x)`, a release
gap is `gpT - rb`; written additively. `Rr`, `Z`, `L` are the certificate's own numbers. -/
structure CertCR (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
    (sreq : EngB → Option Lane) (y : Lane) (τ : Nat → EngB) (T B : Nat) (Rr Z L rb : Nat → Nat) :
    Prop where
  hB : ∀ a m, a + m ≤ T → m ≤ 23 + B → chargeSumT P usb sreq y τ a m ≤ B
  hZ0 : ∀ x, x < T → IsRet P y (τ x).e → Rr x ≤ Z x
  hZF : ∀ x, x < T → IsRet P y (τ x).e → NpfAt y (τ x).e → Rr x + DSTAR + B ≤ Z x
  hZC : ∀ x x2, x2 < T → ConsecT P y τ x x2 →
    Z x + DSTAR + B + ((τ x).e.ts y + rb x) ≤ ((τ x2).e.ts y + rb x2) + Z x2
  hZS0 : ∀ w0, w0 < T → IsRet P y (τ w0).e → cntT τ (fun z => IsRet P y z.e) w0 = 0 →
    (τ 0).held y = 1 → (τ 0).e.now + DSTAR + B ≤ ((τ w0).e.ts y + rb w0) + Z w0 + 3
  hHD : ∀ x, x < T → IsRet P y (τ x).e → NpfAt y (τ x).e →
    Rr x + HEAD_SLACK + B + rb x ≤ gpT P y τ x + L x
  hHN : ∀ x x2, x2 < T → ConsecT P y τ x x2 →
    Z x + HEAD_SLACK + B + ((τ x).e.ts y + rb x) + rb x2
      ≤ ((τ x2).e.ts y + rb x2) + gpT P y τ x2 + L x2
  hHS0 : ∀ w0, w0 < T → IsRet P y (τ w0).e → cntT τ (fun z => IsRet P y z.e) w0 = 0 →
    (τ 0).held y = 1 →
    (τ 0).e.now + HEAD_SLACK + B + rb w0 ≤ ((τ w0).e.ts y + rb w0) + gpT P y τ w0 + L w0 + 3

/-- **The translation** to GapRunT's timestamp certificate: response `Rr + rb`, chain value
`Z + rb`, the same lateness. `hR` is the release-term bound at each retirement. -/
theorem CertCR.toCertT {P : Program} {win : Engine → Option Lane} {usb : Option Lane}
    {sreq : EngB → Option Lane} {y : Lane} {τ : Nat → EngB} {T B : Nat} {Rr Z L rb : Nat → Nat}
    (h : CertCR P win usb sreq y τ T B Rr Z L rb)
    (hR : ∀ x, x < T → IsRet P y (τ x).e → (τ x).e.now ≤ (τ x).e.ts y + rb x + Rr x + 2)
    (hlate : ∀ x, x < T → IsRet P y (τ x).e →
      cntT τ (fun z => IsRet P y z.e) (x + 1) = cntT τ (fun z => IsRet P y z.e) T →
      (τ T).e.ts y + L x ≤ (τ T).e.now) :
    CertT P win usb sreq y τ T B (fun x => Rr x + rb x) (fun x => Z x + rb x) L where
  hR := fun x hx hr => by have := hR x hx hr; omega
  hB := h.hB
  hZ0 := fun x hx hr => by have := h.hZ0 x hx hr; omega
  hZF := fun x hx hr hn => by have := h.hZF x hx hr hn; omega
  hZC := fun x x2 hx hc => by have := h.hZC x x2 hx hc; unfold rdT; omega
  hZS0 := fun w0 hw hr hc hh => by have := h.hZS0 w0 hw hr hc hh; omega
  hHD := fun x hx hr hn => by have := h.hHD x hx hr hn; omega
  hHN := fun x x2 hx hc => by have := h.hHN x x2 hx hc; unfold rdT; omega
  hHS0 := fun w0 hw hr hc hh => by have := h.hHS0 w0 hw hr hc hh; omega
  hlate := hlate

/-- A cycle meeting `Q` inside the count's range makes the count positive. -/
theorem cntA_pos_at (Q : EngBA → Bool) (R : Nat → EngBA) (c s : Nat) :
    ∀ n, s < n → Q (R (c + s)) = true → 0 < cntA Q R c n
  | 0, h, _ => absurd h (Nat.not_lt_zero s)
  | n + 1, h, hq => by
    show 0 < cntA Q R c n + (if Q (R (c + n)) = true then 1 else 0)
    rcases Nat.lt_or_ge s n with hs | hs
    · have := cntA_pos_at Q R c s n hs hq
      omega
    · have e : s = n := by omega
      subst e
      rw [if_pos hq]
      omega

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

/-- **`dec_spanAL` with the certificate's response**: `z`'s writebacks land within
`release + Rr z + 2`, so the span rule needs `K y + Rr z ≤ G z` at `z`'s writebacks. -/
theorem dec_spanAR (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (K m G : Lane → Nat) (Rr : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (y z : Lane) (hG : ∀ n, IsWB z (R n).X.x.e → K y + Rr z n ≤ G z) (c t : Nat)
    (hct : c + K y ≤ t)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2) :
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
    have hg := hG (c + i + 2) hwbi
    have hrdy := runA_rel_le_dec P win usb sreq isArm edge R hR hwin h0reb z (c + j) hdj'
    have hni := runA_now P win usb sreq isArm edge R hR (c + i + 2)
    have hnj := runA_now P win usb sreq isArm edge R hR (c + j)
    omega

/-- **`decOther_spanAL` with the certificate's response** (`dec_spanAR` for each other lane). -/
theorem decOther_spanAR (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (K m G : Lane → Nat) (Rr : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (y : Lane) (hG : ∀ z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G z) (c t : Nat)
    (hct : c + K y ≤ t)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2) :
    cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y)
      ≤ m L0 + m L1 + m L2 + m L3 + m L4 - m y := by
  have hz : ∀ z, z ≠ y → cntA (fun A => decide (DecA win z A)) R c (K y) ≤ m z :=
    fun z hzy => dec_spanAR P win usb sreq isArm edge R hR hwin h0reb K m G Rr hm1 hspan y z
      (fun n hn => hG z n hzy hn) c t hct IH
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

/-- **`wb_stepAL` with the certificate's response**: the bound at writeback `t` is
`release + Rr y t + 2`. The window path (no arming since the last restart, an edge, or a timeout
followed by an earlier writeback) gives `release + lat + K + 1` (`hRr`); the first writeback after
a timeout pick gives `release + lat + K + 2` (`hRrT`). `m`, `G` per pair of lanes. -/
theorem wb_stepAR (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (R n).armed (R n).X.x.e)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, (R n).hit y = false → ¬IsWB y (R n).X.x.e → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (R t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (R f).tmo win y = true → f < t → IsWB y (R t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (R j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hheadL : ∀ y n, n < t → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (y : Lane) (hy : P.live y = true) (hwb : IsWB y (R t).X.x.e)
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickO win y) R c (K y) ≤ S y) :
    (R t).X.x.e.now ≤ (R t).X.rel y + Rr y t + 2 := by
  have h0m : ∀ y, ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y) := fun _ h => h.1 h0
  have hKt := hRr y t hwb
  -- hfree (1c), from the release-after-writeback of each earlier writeback
  have hrelG := hrelAL_of_gap P win usb sreq isArm edge R hR y (fun w => Rr y w + 2) (fun x hx => by
      rcases hgap y x hx with h | h
      · left; dsimp only; omega
      · right; exact h)
  have hfreeG := hfree_runAL P win usb sreq isArm edge R hR y (fun w => Rr y w + 2) t hwb hrelG
    (fun w hw hwbw => by have := IH w hw y hy hwbw; dsimp only; omega)
  -- hM by the span rule
  have hMG : ∀ c, c + K y + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y)
        ≤ m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y := fun c hc =>
    decOther_spanAR P win usb sreq isArm edge R hR hwin h0reb K (m y) (G y) Rr (hm1 y) (hspan y)
      y (fun z n hzy hn => hG y z n hzy hn) c t (by omega) IH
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
  -- the window path from a restart `a + 1` (unarmed from there to `t`, released at its start)
  have hwin_from : ∀ a, a < t → ¬((R (a + 1)).X.x.e.st ≠ .idle ∧ (R (a + 1)).X.x.e.cur = y) →
      (R (a + 1)).X.x.e.now ≤ (R (a + 1)).X.rel y →
      (∀ n, a < n → n < t → (R n).armed y = false) →
      (R t).X.x.e.now ≤ (R t).X.rel y + lat y t + K y + 1 := by
    intro a hat hst h0r hafter
    obtain ⟨t', rfl⟩ : ∃ t', t = a + 1 + t' := ⟨t - (a + 1), by omega⟩
    have hbd := wb_bound_relAL P win usb sreq isArm edge (fun n => R (a + 1 + n))
      (isRunA_shift P win usb sreq isArm edge R hR (a + 1)) y
      hst h0r
      (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) (S y) (K y) (hK y)
      (fun n => lat y (a + 1 + n)) t' hwb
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
    exact hbd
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
      (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) (S y) (K y) (hK y) (lat y) t hwb hnone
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
      have h0r : (R (a + 1)).X.x.e.now ≤ (R (a + 1)).X.rel y := by
        have := runA_rel_hit P win usb sreq isArm edge R hR y a hh
        have := runA_now P win usb sreq isArm edge R hR (a + 1)
        have := runA_now P win usb sreq isArm edge R hR a
        omega
      have hbd := hwin_from a (by omega) (runA_notmid P win usb sreq isArm edge R hR h0 y a haa) h0r (fun n h1 h2 => hafter n h1 h2)
      omega
    | false =>
      have htm : (R a).tmo win y = true := by
        unfold EngBA.ends at hend
        rw [hh] at hend
        simpa using hend
      rcases Nat.eq_zero_or_pos
          (cntA (fun A => decide (IsWB y A.X.x.e)) R (a + 1) (t - (a + 1))) with hz | hpos
      rotate_left
      · -- a writeback since the timeout: the window path restarts after it
        obtain ⟨s, hs, _, hqs⟩ := cntA_reach (fun A => decide (IsWB y A.X.x.e)) R (a + 1)
          (t - (a + 1)) 0 hpos
        have hww : IsWB y (R (a + 1 + s)).X.x.e := of_decide_eq_true hqs
        generalize hw : a + 1 + s = w at hww
        have haw : a < w := by omega
        have hwt : w < t := by omega
        have hst : (R (w + 1)).X.x.e.st = .idle :=
          (runA_st P win usb sreq isArm edge R hR w).1.trans (stA_wb_idle P _ _ hww.1)
        have h0r : (R (w + 1)).X.x.e.now ≤ (R (w + 1)).X.rel y := by
          have h1 := hrelG w t hwt hww hwb
            (fun j h1 h2 => by simp [EngBA.hit, hafter j (by omega) h2])
            (by have := IH w hwt y hy hww; dsimp only; omega)
          have := runA_now P win usb sreq isArm edge R hR (w + 1)
          have := runA_now P win usb sreq isArm edge R hR w
          omega
        have hbd := hwin_from w hwt (fun h => h.1 hst) h0r (fun n h1 h2 => hafter n (by omega) h2)
        omega
      · -- the first writeback after the timeout: from the cycle after the arming writeback
        have hnoW : ∀ j, a < j → j < t → ¬IsWB y (R j).X.x.e := fun j h1 h2 hj => by
          have := cntA_pos_at (fun A => decide (IsWB y A.X.x.e)) R (a + 1) (j - (a + 1))
            (t - (a + 1)) (by omega) (by
              rw [show a + 1 + (j - (a + 1)) = j by omega]
              exact decide_eq_true hj)
          omega
        have hT := hRrT y a t htm hat hwb hnoW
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
          (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) (S y) (K y) (hK y)
          (fun n => lat y (b + 1 + n))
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

/-- **`pick_boundAL` with the certificate's response**: a timeout pick comes at most `K z - 1`
past its deadline, from the bounds `release + Rr + 2` on the writebacks before it (`m`, `G` per
pair of lanes). -/
theorem pick_boundAR (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (R n).armed (R n).X.x.e)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (z : Lane) (p : Nat)
    (IH : ∀ t', t' < p → ∀ l, P.live l = true → IsWB l (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel l + Rr l t' + 2)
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
    have hM := decOther_spanAR P win usb sreq isArm edge R hR hwin h0reb K (m z) (G z) Rr (hm1 z)
      (hspan z) z (fun l n hl hn => hG z l n hl hn) c (c + K z) (Nat.le_refl _) IH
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

/-- The rebase bit as a number: the release is `ts + rbit`. -/
def rbitA (A : EngBA) (y : Lane) : Nat := if A.X.reb y = true then 1 else 0

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **The head of an unarmed, waiting, late lane, from the release-term certificate.**
`head_wait_certL` with `CertCR`: response `Rr` and chain value `Z` as the certificate computed them
(release terms), lateness `L x = lat (x + 1)`, the rebase bit `rbitA` of the run; the bounds at
`y`'s writebacks before `t` in the form `release + Rr + 2` (`IHw`). -/
theorem head_wait_certR (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan)
    (hk0 : A0.X.pkill = false) (h0a : ∀ l, (𝓡 0).armed l = false)
    (hW : ∀ j, Wf6 (𝓡 j).X) (y : Lane) (hy : P.live y = true) (B : Nat) (Rr Z lat : Nat → Nat)
    (hlat : ∀ n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat (n + 1) = lat n)
    (hT : ∀ j, TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
      (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ j, ftwt (𝓡 j).X.x.e.now y = true → (𝓡 j).arms P isArm y = true)
    (hedge : ∀ f, (𝓡 f).ends win y = true →
      (𝓡 f).X.base.hasEdge y (kt (𝓡 f).X.x.e.now y) = true)
    (hn0 : A0.X.x.e.headValid y = false → A0.X.sedge y (!A0.X.x.e.sel y) = false)
    (hH0 : A0.X.base.held y = 1 ∨ A0.X.base.held y = 2)
    (hC0 : ∀ t, (∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t B
        Rr Z (fun n => lat (n + 1)) (fun n => rbitA (𝓡 n) y))
    (hCf : ∀ t f, f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) B (fun n => Rr (f + 3 + n)) (fun n => Z (f + 3 + n))
        (fun n => lat (f + 3 + n + 1)) (fun n => rbitA (𝓡 (f + 3 + n)) y))
    (t : Nat) (IHw : ∀ t', t' < t → IsWB y (𝓡 t').X.x.e →
      (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel y + Rr t' + 2)
    (hun : (𝓡 t).armed y = false)
    (hlate : (𝓡 t).X.rel y + lat t ≤ (𝓡 t).X.x.e.now) :
    (𝓡 t).X.x.e.headValid y = true := by
  have hnc0 : ArmNCA A0 := armNCA_of_unarmed A0 h0a
  have hlt : (𝓡 t).X.x.e.ts y + lat t ≤ (𝓡 t).X.x.e.now := by
    have := EngBK.ts_le_rel (𝓡 t).X y
    omega
  -- `CertT.hR` on a stretch ending at `t`, release terms: `ts + rbit + Rr + 2`
  have hRs : ∀ s T, s + T = t → ∀ x, x < T → IsRet P y ((𝓡 (s + x)).X.base).e →
      ((𝓡 (s + x)).X.base).e.now ≤
        ((𝓡 (s + x)).X.base).e.ts y + rbitA (𝓡 (s + x)) y + Rr (s + x) + 2 := by
    intro s T hsT x hx hret
    simp only [base_e] at hret ⊢
    have h := IHw (s + x) (by omega) (isWB_of_ret P y _ hret)
    rw [rel_eq] at h
    unfold rbitA
    omega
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
      (fun n => Rr n + rbitA (𝓡 n) y) (fun n => Z n + rbitA (𝓡 n) y) (fun n => lat (n + 1))
      (fun j _ => hW j) (fun j _ => hT j) (fun j _ => hft j) (fun f _ => hedge f) hn0 hH0
      (fun hq => by
        have h := (hC0 t hq).toCertT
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
            omega)
        exact h)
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

/-- **The joint closure in the certificate's terms** (step 2c): every writeback of a live lane `y`
within `release + Rr y + 2`, every timeout pick within `K z - 1` of its deadline, and every live
lane waiting in an idle cycle -- armed, or at least `lat y` past its release -- holding a valid
head, in one strong induction over time. `closeA_joint_late` with the response `Rr` lane_cert
computes (`hRr`: `K y + lat ≤ Rr + 1`, `hRrT`: `K y + lat ≤ Rr` on the first writeback after a
timeout pick), the release-term certificate (`hC0`, `hCf`: `CertCR`), the gap on the release
(`hgap`: `Rr + 3 + rebase ≤ gap`), and the span / disarm rules per pair of lanes. -/
theorem closeA_joint_rel (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (𝓡 n).armed (𝓡 n).X.x.e)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (𝓡 t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (𝓡 n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (nD GD : Lane → Lane → Nat) (hnD1 : ∀ y z, 1 ≤ nD y z)
    (hspanD : ∀ y z p1 n, (𝓡 p1).ends win z = true →
      nD y z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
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
      · exact wb_stepAR P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0rel h0a h0reb hwin hb
          hws hK11 K S m G lat Rr hm1 hlatw hRr hRrT hgap hspan hG hK t IHw IHh y hy hwb
          (fun c hc => by
            have h1 := disarmA P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K (nD y) (GD y)
              (hnD1 y) (hspanD y) y (K y) c (fun z hzy => hGD y z hzy)
              (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · exact pick_boundAR P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0a h0reb hwin hb hws
          hK11 K S m G lat Rr hm1 hgap hspan hG hK z t IHw IHh (fun c hc => by
            have h1 := disarmA P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K (nD z) (GD z)
              (hnD1 z) (hspanD z) z (K z) c (fun l hl => hGD z l hl)
              (fun p hp l ht => IHp p (by omega) l ht)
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
          exact head_wait_certR P win usb sreq isArm edge ftwt pett kt A0 hok h0p hk0 h0a hW y hy
            (Bc y) (Rr y) (Zc y) (lat y) (hlat y) (fun j => hT y j hy) (fun j => hft y j hy)
            (fun f => hedge y f hy) (hn0 y hy) (hH0 y hy) (fun t' hq => hC0 y t' hy hq)
            (fun t' f hf he hq => hCf y t' f hy hf he hq) t
            (fun t' h' hwb => IHw t' h' y hy hwb) ha hlate
  exact ⟨fun t y hy hwb => (key (t + 1) t (by omega)).1 y hy hwb,
    fun p z htm => (key (p + 1) p (by omega)).2.1 z htm,
    fun y n hy hst hwt hl => (key (n + 1) n (by omega)).2.2 y hy hst hwt hl⟩

/-- **The response bound in the certificate's terms, on K6's armed run** (step 2c): every
writeback of a live lane `y` lands within `release + Rr y t + 2`, `Rr` lane_cert's response of the
word (`lat + R + xr`, `R = K - 1`). Every premise is lane_cert's arithmetic on its own outputs
(`closeA_joint_rel`). -/
theorem wb_closeA_D_rel (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (𝓡 n).armed (𝓡 n).X.x.e)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (𝓡 t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (𝓡 n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (nD GD : Lane → Lane → Nat) (hnD1 : ∀ y z, 1 ≤ nD y z)
    (hspanD : ∀ y z p1 n, (𝓡 p1).ends win z = true →
      nD y z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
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
  (closeA_joint_rel P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws hK11
      K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT
      hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).1

/-- **The head in the certificate's terms, on K6's armed run** (`head_late_K6` with
`closeA_joint_rel`'s premises): a live lane waiting in an idle cycle, armed or at least `lat y`
past its release, holds a valid head. -/
theorem head_rel_K6 (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (𝓡 n).armed (𝓡 n).X.x.e)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (𝓡 t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (𝓡 n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (nD GD : Lane → Lane → Nat) (hnD1 : ∀ y z, 1 ≤ nD y z)
    (hspanD : ∀ y z p1 n, (𝓡 p1).ends win z = true →
      nD y z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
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
  (closeA_joint_rel P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws hK11
      K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT
      hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).2.2

end

#print axioms CertCR.toCertT
#print axioms cntA_pos_at
#print axioms dec_spanAR
#print axioms decOther_spanAR
#print axioms wb_stepAR
#print axioms pick_boundAR
#print axioms head_wait_certR
#print axioms closeA_joint_rel
#print axioms wb_closeA_D_rel
#print axioms head_rel_K6

end JLane
