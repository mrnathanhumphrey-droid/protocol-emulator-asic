import JLane.K6Prio
/-!
# Step 2d (12-15, Lean audit) -- the generic closure on a USB image, the USB lane's bound supplied

`K6Rel.closeA_joint_rel` asks the window premises (`hRr : K + lat ≤ Rr + 1`, `hRrT`, the span and
disarm rules) of EVERY live lane. The USB (priority) lane does not meet them: lane_cert prices it
`Rr = lat + 2 + tail + xr`, the priority lane's own response, and `K6Prio.prio_stepAR` proves that
bound on K6's armed run. This file closes the joint induction with the two kinds of lane side by
side:

* **the USB lane `u`**: its writebacks within `release + Rr u + 2` from `prio_stepAR` (`hRrU`:
  `lat + 2 ≤ Rr`, `hRrTU`: `lat + 3 ≤ Rr` on the first writeback after a timeout, `hgapU`, the
  priority contract `hpri`); its timeout picks within `release + 2` (`prio_pickA`: while armed the
  released head-valid lane is named, which is its pick), so `now + 1 ≤ ts + K u` once `4 ≤ K u`
  (`hKu`) -- the pick lag the other lanes' disarm count (`disarmAU`, `hGD`) reads;
* **every other lane `y ≠ u`**: `wb_stepAU` / `pick_boundAU`, the window argument of
  `wb_stepAR` / `pick_boundAR` with its premises asked of that lane alone (`hRr`, `hRrT`, `hgap`,
  `hspan`, `hG`, `hK` for `y ≠ u` only; `z = u` still appears as a competitor in `hspan y` /
  `hG y`, with the USB lane's own `Rr`);
* **the heads**: as in `closeA_joint_rel`, for every live lane, the USB lane included
  (`head_wait_certR` with each lane's release-term certificate, or `head_armed_wait6`).

**No `hK11`.** `K11At` (the scheduler never names an ARMED lane while an unarmed lane is ready)
and `hpri` (an idle cycle with `u` released and its head valid names `u`, armed or not) cannot
both hold at an idle cycle where `u` is armed past its deadline with a valid head while another
live unarmed lane is released (`k11_prio_unsat`): a closure taking both would be vacuous on every
run where the USB timeout pick meets a ready lane. K11 served only to place a waiting lane's
undecided cycles in its armed stretch (`noDec_pickO`); the disarm count bounds every other lane's
pick in the window, armed `y` or not (`pickOU`, `noDec_pickOU`, `disarmAU`: the same
`Σ_{z ≠ y} nD z ≤ S y`). The theorems here take no K11 premise. `usb_sched_sat`: one scheduler
meets (b′), `NamesReadyValid`, `hwin` and the priority at once.
-/
namespace JLane

/-- **Another lane's pick while `y` waits, armed or not**: idle, `win` names an armed lane other
than `y` (`pickO` without "`y` armed"). -/
def pickOU (win : Engine → Option Lane) (y : Lane) (A : EngBA) : Bool :=
  decide (A.X.x.e.st = .idle) &&
    (match win A.X.x.e with
     | some v => decide (v ≠ y) && A.armed v
     | none => false)

/-- A cycle of `pickOU` is a pick of the lane `win` names, never of `y`. -/
theorem ite_pickOU_le (win : Engine → Option Lane) (y : Lane) (A : EngBA) :
    (if pickOU win y A = true then 1 else 0) + (if pickZ win y A = true then 1 else 0)
      ≤ (if pickZ win L0 A = true then 1 else 0) + (if pickZ win L1 A = true then 1 else 0)
        + (if pickZ win L2 A = true then 1 else 0) + (if pickZ win L3 A = true then 1 else 0)
        + (if pickZ win L4 A = true then 1 else 0) := by
  have hsum : ∀ l, (if pickZ win l A = true then 1 else 0)
      ≤ (if pickZ win L0 A = true then 1 else 0) + (if pickZ win L1 A = true then 1 else 0)
        + (if pickZ win L2 A = true then 1 else 0) + (if pickZ win L3 A = true then 1 else 0)
        + (if pickZ win L4 A = true then 1 else 0) := by
    intro l
    rcases lane_cases l with rfl | rfl | rfl | rfl | rfl <;> omega
  by_cases hp : pickOU win y A = true
  · have hp' := hp
    unfold pickOU at hp'
    cases hw : win A.X.x.e with
    | none => simp [hw] at hp'
    | some v =>
      simp only [hw, Bool.and_eq_true, decide_eq_true_eq] at hp'
      obtain ⟨hst, hvy, hav⟩ := hp'
      have hv : pickZ win v A = true := by unfold pickZ; simp [hst, hw, hav]
      have hy : pickZ win y A = false := by unfold pickZ; simp [hw, hvy]
      have := hsum v
      rw [if_pos hp, if_neg (by rw [hy]; decide)]
      rw [if_pos hv] at this
      omega
  · rw [if_neg hp]
    have := hsum y
    omega

/-- **The other lanes' picks cover `pickOU`**, along `R`. -/
theorem cntA_pickOU_le (win : Engine → Option Lane) (R : Nat → EngBA) (y : Lane) (c : Nat) :
    ∀ n, cntA (pickOU win y) R c n + cntA (pickZ win y) R c n
      ≤ cntA (pickZ win L0) R c n + cntA (pickZ win L1) R c n + cntA (pickZ win L2) R c n
        + cntA (pickZ win L3) R c n + cntA (pickZ win L4) R c n
  | 0 => by simp [cntA]
  | n + 1 => by
    have ih := cntA_pickOU_le win R y c n
    simp only [cntA_succ]
    have := ite_pickOU_le win y (R (c + n))
    omega

section
variable (P : Program) (win : Engine → Option Lane)

/-- **An undecided idle cycle where `y` waits is another armed lane's pick** -- with no K11:
`y` is ready with its head valid (`hvy`), so `hws` names a winner; (b′) makes the mask the only
drop, so the winner is armed; the winner `y` itself would be `y`'s timeout. -/
theorem noDec_pickOU (y : Lane) (A : EngBA) (hy : P.live y = true) (hwt : WaitE win y A)
    (hws : NamesReadyValid P win) (hvy : A.X.x.e.st = .idle → A.X.x.e.headValid y = true)
    (hb : BPrimeWin win)
    (hq : (noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) = true) :
    pickOU win y A = true := by
  obtain ⟨hrel, _, hnh⟩ := hwt
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
  obtain ⟨hnd, hnt⟩ := hq
  have hst : A.X.x.e.st = .idle := by
    have h' := hnd
    unfold noDecB at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1
  have hts : A.X.x.e.ts y ≤ A.X.x.e.now := Nat.le_trans (EngBK.ts_le_rel A.X y) hrel
  have hrdy : Ready P y A.X.x.e := ⟨hy, hts⟩
  have hne := hws y A.X.x.e hst hrdy (hvy hst)
  cases hw : win A.X.x.e with
  | none => exact absurd hw hne
  | some v =>
    have hva : A.armed v = true := by
      cases ha : A.armed v with
      | true => rfl
      | false =>
        exfalso
        have hwA : winA win A.armed A.X.x.e = some v := by
          simp [winA, hw, ha]
        have hv := hb A.X.x.e v hw
        unfold noDecB at hnd
        simp [hwA, hv] at hnd
    have hvy : v ≠ y := by
      intro hv
      rw [hv] at hva hw
      have : A.tmo win y = true := by
        unfold EngBA.tmo
        simp [hva, hts, hst, hw, hnh]
      rw [this] at hnt
      cases hnt
    unfold pickOU
    simp [hst, hw, hvy, hva]

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

/-- **The disarm count over every pick of another lane** (`disarmA` for `pickOU`): in a
`W`-window, at most `Σ_{z ≠ y} nD z`, given the timeout picks' lateness before the window's end. -/
theorem disarmAU (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (K nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (R p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) R p1 n → (R (p1 + n)).ends win z = true →
      (R (p1 + 1)).X.rel z + GD z ≤ (R (p1 + n)).X.x.e.ts z)
    (y : Lane) (W c : Nat) (hGD : ∀ z, z ≠ y → W + K z ≤ GD z + 1)
    (IHp : ∀ p, p < c + W → ∀ z, (R p).tmo win z = true →
      (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z) :
    cntA (pickOU win y) R c W ≤ nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y := by
  have hz : ∀ z, z ≠ y → cntA (pickZ win z) R c W ≤ nD z := fun z hzy =>
    pickZ_spaceA P win usb sreq isArm edge R hR hwin K nD GD hnD1 hspanD z W c (hGD z hzy)
      (fun p hp ht => IHp p hp z ht)
  have hs := cntA_pickOU_le win R y c W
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

/-- **The priority lane's timeout pick lands within `release + 2`.** Armed since its arming
writeback `x`, `u` is released no earlier than `x + 1` (`hgap`: the ARM timed out, so its gap is
the first case) and its release stands until the pick; at the first idle cycle at or past the
release `u` waits armed with its head valid (`hheadA`), the scheduler names it (`hpri`), and that
is its timeout -- so no earlier cycle of the armed stretch can be passed over. -/
theorem prio_pickA (h0 : (R 0).X.x.e.st = .idle) (u : Lane) (h0a : (R 0).armed u = false)
    (Rr : Nat → Nat)
    (hgap : ∀ x, IsWB u (R x).X.x.e →
      Rr x + 3 + (if (R x).X.reb u = true then 1 else 0) ≤ P.dly u + P.ext (R x).X.x.e.now u ∨
      ((R x).arms P isArm u = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit u = false) → (R j).tmo win u = false))
    (p : Nat) (IH : ∀ t', t' < p → IsWB u (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel u + Rr t' + 2)
    (hpri : ∀ s, s < p → (R s).X.x.e.st = .idle → (R s).X.rel u ≤ (R s).X.x.e.now →
      (R s).X.x.e.headValid u = true → win (R s).X.x.e = some u)
    (hheadA : ∀ n, n < p → (R n).X.x.e.st = .idle → WaitE win u (R n) →
      (R n).armed u = true → (R n).X.x.e.headValid u = true)
    (htm : (R p).tmo win u = true) : (R p).X.x.e.now ≤ (R p).X.rel u + 2 := by
  have htm' := htm
  unfold EngBA.tmo at htm'
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htm'
  obtain ⟨⟨⟨⟨harm, _⟩, _⟩, _⟩, hnh⟩ := htm'
  obtain ⟨x, hxp, harms, -, hpers⟩ := armed_originA P win usb sreq isArm edge R hR u h0a p harm
  have hwbx : IsWB u (R x).X.x.e := arms_wbA P isArm _ u harms
  have hux : (R x).armed u = false := runA_armed_wb P win usb sreq isArm edge R hR h0 u x hwbx
  have hq : ∀ n, x < n → n < p → (R n).hit u = false ∧ (R n).tmo win u = false :=
    fun n h1 h2 =>
      runA_ends_false P win usb sreq isArm edge R hR u n (hpers (n + 1) (by omega) (by omega))
  have hnw : ∀ n, x < n → n ≤ p → ¬IsWB u (R n).X.x.e := fun n h1 h2 hw => by
    have := runA_armed_wb P win usb sreq isArm edge R hR h0 u n hw
    rw [hpers n h1 h2] at this
    cases this
  have hnow := runA_now P win usb sreq isArm edge R hR
  -- released no earlier than x + 1: the ARM timed out, so its gap is the first case
  have h0r : (R (x + 1)).X.x.e.now ≤ (R (x + 1)).X.rel u := by
    have hIx := IH x hxp hwbx
    have ht0 := tmo_of_wb win (R x) u hwbx.1
    have he0 := (unarmed_ends win (R x) u hux).2
    obtain ⟨ftw, pet, k, h⟩ := hR x
    have hw := stepBT6_rel_wb P win usb sreq isArm edge ftw pet k (R x) u hwbx ht0 he0
    rw [← h] at hw
    have hr := rel_eq (R x).X u
    have hn1 := hnow (x + 1)
    have hn0 := hnow x
    rcases hgap x hwbx with hg | ⟨_, hnt⟩
    · omega
    · exfalso
      have hx := hnt p hxp (fun i h1 h2 => by
        rcases Nat.lt_or_ge x i with hxi | hxi
        · rcases Nat.lt_or_ge i p with hip | hip
          · exact (hq i hxi hip).1
          · rw [show i = p by omega]; exact hnh
        · rw [show i = x by omega]
          simp [EngBA.hit, hux])
      rw [htm] at hx
      cases hx
  -- the release stands over the armed stretch
  have hflat : ∀ j, x + 1 + j ≤ p → (R (x + 1 + j)).X.rel u = (R (x + 1)).X.rel u := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hqj := hq (x + 1 + j) (by omega) (by omega)
      have he : (R (x + 1 + j)).ends win u = false := by
        unfold EngBA.ends; rw [hqj.1, hqj.2]; rfl
      rw [show x + 1 + (j + 1) = x + 1 + j + 1 by omega,
        (runA_rel_step_q P win usb sreq isArm edge R hR u (x + 1 + j) hqj.2 he).2
          (hnw (x + 1 + j) (by omega) (by omega)), ih (by omega)]
  have hrp := hflat (p - (x + 1)) (by omega)
  rw [show x + 1 + (p - (x + 1)) = p by omega] at hrp
  rw [hrp]
  by_cases hfit : (R p).X.x.e.now ≤ (R (x + 1)).X.rel u + 2
  · exact hfit
  · exfalso
    obtain ⟨c0, hc0⟩ : ∃ c0, (R (x + 1)).X.x.e.now + c0 = (R (x + 1)).X.rel u :=
      ⟨(R (x + 1)).X.rel u - (R (x + 1)).X.x.e.now, by omega⟩
    obtain ⟨s, hs1, hs2, hsi⟩ := idle3A P win usb sreq isArm edge R hR (x + 1 + c0)
    have hns := hnow s
    have hn1 := hnow (x + 1)
    have hnp := hnow p
    have hsp : s < p := by omega
    have hxs : x < s := by omega
    have has := hpers s hxs (by omega)
    have hrs := hflat (s - (x + 1)) (by omega)
    rw [show x + 1 + (s - (x + 1)) = s by omega] at hrs
    have hrel : (R s).X.rel u ≤ (R s).X.x.e.now := by omega
    have hnd : ¬DecA win u (R s) := fun hd => by
      have := winA_unarmed win _ _ u hd.2.1
      rw [has] at this
      cases this
    have hqs := hq s hxs hsp
    have hwt : WaitE win u (R s) := ⟨hrel, hnd, hqs.1⟩
    have hv := hheadA s hsp hsi hwt has
    have hw := hpri s hsp hsi hrel hv
    have hts : (R s).X.x.e.ts u ≤ (R s).X.x.e.now := by
      have := EngBK.ts_le_rel (R s).X u
      omega
    have htmo : (R s).tmo win u = true := by
      unfold EngBA.tmo
      simp [has, hts, hsi, hw, hqs.1]
    rw [hqs.2] at htmo
    cases htmo

/-- **`wb_stepAR` for one lane**: the bound `release + Rr y t + 2` at writeback `t` of `y`, with
the window premises (`hRr`, `hRrT`, `hgap`, `hspan`, `hG`, `hK`, `hm1`, `hlat`, the head) asked of
`y` alone -- `wb_stepAR` quantifies them over every lane -- and no K11: the undecided cycles while
`y` waits are other lanes' picks (`pickOU`, `hDt`), armed `y` or not. -/
theorem wb_stepAU (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (y : Lane) (hy : P.live y = true)
    (hm1 : ∀ z, 1 ≤ m y z)
    (hlat : ∀ n, (R n).hit y = false → ¬IsWB y (R n).X.x.e → lat y (n + 1) = lat y n)
    (hRr : ∀ t, IsWB y (R t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ f t, (R f).tmo win y = true → f < t → IsWB y (R t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (R j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hheadL : ∀ n, n < t → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (hwb : IsWB y (R t).X.x.e)
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickOU win y) R c (K y) ≤ S y) :
    (R t).X.x.e.now ≤ (R t).X.rel y + Rr y t + 2 := by
  have h0m : ∀ y, ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y) := fun _ h => h.1 h0
  have hKt := hRr t hwb
  -- hfree (1c), from the release-after-writeback of each earlier writeback
  have hrelG := hrelAL_of_gap P win usb sreq isArm edge R hR y (fun w => Rr y w + 2) (fun x hx => by
      rcases hgap x hx with h | h
      · left; dsimp only; omega
      · right; exact h)
  have hfreeG := hfree_runAL P win usb sreq isArm edge R hR y (fun w => Rr y w + 2) t hwb hrelG
    (fun w hw hwbw => by have := IH w hw y hy hwbw; dsimp only; omega)
  -- hM by the span rule
  have hMG : ∀ c, c + K y + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y)
        ≤ m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y := fun c hc =>
    decOther_spanAR P win usb sreq isArm edge R hR hwin h0reb K (m y) (G y) Rr hm1 hspan
      y hG c t (by omega) IH
  -- hS: other lanes' picks while y is armed (hD); none while y is unarmed
  have hSG : ∀ c, c + K y + 2 ≤ t →
      (∀ i, i < K y → WaitE win y (R (c + i)) ∧
        (R (c + i)).X.rel y + lat y (c + i) ≤ (R (c + i)).X.x.e.now) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c (K y) ≤ S y := by
    intro c hc hw
    have h1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y)
      (pickOU win y) R c (K y)
      (fun s hs hq => noDec_pickOU P win y (R (c + s)) hy (hw s hs).1 hws
        (fun hst => hheadL (c + s) (by omega) hst (hw s hs).1 (Or.inr (hw s hs).2)) hb hq)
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
      (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) (S y) (K y) hK
      (fun n => lat y (a + 1 + n)) t' hwb
      (fun n hn => hafter (a + 1 + n) (by omega) (by omega))
      (fun n hn hw => by
        show lat y (a + 1 + (n + 1)) = lat y (a + 1 + n)
        rw [show a + 1 + (n + 1) = a + 1 + n + 1 by omega]
        exact hlat _ (by simp [EngBA.hit, hafter (a + 1 + n) (by omega) (by omega)]) hw)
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
      (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) (S y) (K y) hK (lat y) t hwb hnone
      (fun n hn hw => hlat n (by simp [EngBA.hit, hnone n hn]) hw) hfreeG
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
        have hT := hRrT a t htm hat hwb hnoW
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
          rcases hgap b hwbb with hg | ⟨_, hnt⟩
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
          (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) (S y) (K y) hK
          (fun n => lat y (b + 1 + n))
          f t' hwb
          (fun n hn => hbarm (b + 1 + n) (by omega) (by omega))
          hq' htm
          (fun n h1 h2 => hafter (b + 1 + n) (by omega) (by omega))
          (fun n hn hh' hw => by
            show lat y (b + 1 + (n + 1)) = lat y (b + 1 + n)
            rw [show b + 1 + (n + 1) = b + 1 + n + 1 by omega]
            exact hlat _ hh' hw)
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

/-- **`pick_boundAR` for one lane**: a timeout pick of `z` comes at most `K z - 1` past its
deadline, with the span rule and window premises asked of `z` alone and no K11 (`z` is armed
while it waits for the pick, so its undecided cycles are other lanes' picks, `pickOU`). -/
theorem pick_boundAU (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (z : Lane) (hm1 : ∀ l, 1 ≤ m z l)
    (hgap : ∀ x, IsWB z (R x).X.x.e →
      Rr z x + 3 + (if (R x).X.reb z = true then 1 else 0) ≤ P.dly z + P.ext (R x).X.x.e.now z ∨
      ((R x).arms P isArm z = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit z = false) → (R j).tmo win z = false))
    (hspan : ∀ l x1 n, IsWB l (R x1).X.x.e →
      cntA (fun A => decide (IsWB l A.X.x.e)) R x1 n = m z l →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB l (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel l + Rr l x + 2) →
      (R x1).X.rel l + G z l ≤ (R (x1 + n)).X.rel l)
    (hG : ∀ l n, l ≠ z → IsWB l (R n).X.x.e → K z + Rr l n ≤ G z l)
    (hK : 3 * (m z L0 + m z L1 + m z L2 + m z L3 + m z L4 - m z z) + S z + 3 ≤ K z)
    (p : Nat)
    (IH : ∀ t', t' < p → ∀ l, P.live l = true → IsWB l (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel l + Rr l t' + 2)
    (hheadL : ∀ n, n < p → (R n).X.x.e.st = .idle → WaitE win z (R n) →
      ((R n).armed z = true ∨ (R n).X.rel z + lat z n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid z = true)
    (hDp : ∀ c, c + K z ≤ p → cntA (pickOU win z) R c (K z) ≤ S z)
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
  rcases hgap x hwbx with hg | ⟨_, hnt⟩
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
    have hM := decOther_spanAR P win usb sreq isArm edge R hR hwin h0reb K (m z) (G z) Rr hm1
      hspan z hG c (c + K z) (Nat.le_refl _) IH
    have hS1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e) (pickOU win z) R c (K z)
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
        refine noDec_pickOU P win z (R (c + s)) hlz hwt hws
          (fun hst => hheadL (c + s) (by omega) hst hwt
            (Or.inl (hpers (c + s) (by omega) (by omega)))) hb ?_
        · show (noDecB (winA win (R (c + s)).armed) (R (c + s)).X.x.e
            && !(R (c + s)).tmo win z) = true
          rw [hn'.2]
          simpa using hq)
    have hS2 := hDp c (Nat.le_refl _)
    have h2 := ph_le (R c).X.x.e.st
    have hk := hK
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

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **The joint closure on a USB image** (step 2d): every writeback of a live lane within
`release + Rr y + 2` -- the USB lane `u` at its own response (`K6Prio.prio_stepAR`: `hRrU`,
`hRrTU`, `hgapU`, the priority `hpri`), every other lane at the window bound (`wb_stepAU`: `hRr`,
`hRrT`, `hgap`, the span and disarm rules, all asked for `y ≠ u` only) -- every timeout pick
within `K z - 1` of its deadline (the USB lane's from `prio_pickA` and `hKu : 4 ≤ K u`, the
others' from `pick_boundAU`), and every live lane waiting in an idle cycle -- armed, or at least
`lat y` past its release -- holding a valid head (each lane's release-term certificate, the USB
lane's with lane_cert's USB numbers), in one strong induction over time. No K11 premise (it
contradicts `hpri` at the USB lane's timeout pick: `k11_prio_unsat`). -/
theorem closeA_joint_usb (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (u : Lane)
    (hpri : ∀ s, (𝓡 s).X.x.e.st = .idle → (𝓡 s).X.rel u ≤ (𝓡 s).X.x.e.now →
      (𝓡 s).X.x.e.headValid u = true → win (𝓡 s).X.x.e = some u)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hRrU : ∀ t, IsWB u (𝓡 t).X.x.e → lat u t + 2 ≤ Rr u t)
    (hRrTU : ∀ f t, (𝓡 f).tmo win u = true → f < t → IsWB u (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB u (𝓡 j).X.x.e) → lat u t + 3 ≤ Rr u t)
    (hgapU : ∀ x, IsWB u (𝓡 x).X.x.e →
      Rr u x + 3 + (if (𝓡 x).X.reb u = true then 1 else 0)
        ≤ P.dly u + P.ext (𝓡 x).X.x.e.now u ∨
      ((𝓡 x).arms P isArm u = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit u = false) → (𝓡 j).tmo win u = false))
    (hKu : 4 ≤ K u)
    (hm1 : ∀ y, y ≠ u → ∀ z, 1 ≤ m y z)
    (hRr : ∀ y, y ≠ u → ∀ t, IsWB y (𝓡 t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y, y ≠ u → ∀ f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y, y ≠ u → ∀ x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ y, y ≠ u → ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y, y ≠ u → ∀ z n, z ≠ y → IsWB z (𝓡 n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, y ≠ u → 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (nD GD : Lane → Lane → Nat) (hnD1 : ∀ y, y ≠ u → ∀ z, 1 ≤ nD y z)
    (hspanD : ∀ y, y ≠ u → ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD y z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD y z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y, y ≠ u → ∀ z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, y ≠ u → nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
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
      · rcases Decidable.em (y = u) with hyu | hyu
        · -- the USB lane: its own response (K6Prio)
          rw [hyu] at hy hwb ⊢
          exact prio_stepAR P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 u (h0rel u) (h0a u)
            (lat u) (Rr u) (hlatw u) hRrU hRrTU hgapU t
            (fun t' h' hw => IHw t' h' u hy hw) (fun s _ => hpri s)
            (fun n hn => IHh u n hn hy) hwb
        · -- a generic lane: the window bound, its premises asked of it alone
          exact wb_stepAU P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0rel h0a h0reb hwin hb
            hws K S m G lat Rr y hy (hm1 y hyu) (hlatw y) (hRr y hyu) (hRrT y hyu) (hgap y hyu)
            (hspan y hyu) (hG y hyu) (hK y hyu) t IHw (fun n hn => IHh y n hn hy) hwb
            (fun c hc => by
              have h1 := disarmAU P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K (nD y)
                (GD y) (hnD1 y hyu) (hspanD y hyu) y (K y) c (fun z hzy => hGD y hyu z hzy)
                (fun p hp z ht => IHp p (by omega) z ht)
              have h2 := hSD y hyu
              omega)
      · have htm' := htm
        unfold EngBA.tmo at htm'
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htm'
        obtain ⟨⟨⟨⟨_, _⟩, _⟩, hwz⟩, _⟩ := htm'
        have hlz := (hwin _ z hwz).1
        rcases Decidable.em (z = u) with hzu | hzu
        · -- the USB lane's pick: within release + 2 (the priority), so within K u - 1
          rw [hzu] at htm hlz ⊢
          have hp : (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel u + 2 :=
            prio_pickA P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 u (h0a u) (Rr u) hgapU t
              (fun t' h' hw => IHw t' h' u hlz hw) (fun s _ => hpri s)
              (fun n hn hst hwt ha => IHh u n hn hlz hst hwt (Or.inl ha)) htm
          have hr := rel_eq (𝓡 t).X u
          have hb1 := rbit_le ((𝓡 t).X.reb u)
          omega
        · exact pick_boundAU P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0a h0reb hwin hb hws
            K S m G lat Rr z (hm1 z hzu) (hgap z hzu) (hspan z hzu) (hG z hzu) (hK z hzu) t IHw
            (fun n hn => IHh z n hn hlz)
            (fun c hc => by
              have h1 := disarmAU P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K (nD z)
                (GD z) (hnD1 z hzu) (hspanD z hzu) z (K z) c (fun l hl => hGD z hzu l hl)
                (fun p hp l ht => IHp p (by omega) l ht)
              have h2 := hSD z hzu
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

/-- **The response bound on a USB image, on K6's armed run** (step 2d): every writeback of a live
lane lands within `release + Rr y t + 2` -- the USB lane `u` at its own response (lane_cert's USB
`Rr = lat + 2 + tail + xr`), every other lane at the window bound (`Rr = lat + R + xr`).
`closeA_joint_usb`'s premises. -/
theorem wb_closeA_D_usb (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (u : Lane)
    (hpri : ∀ s, (𝓡 s).X.x.e.st = .idle → (𝓡 s).X.rel u ≤ (𝓡 s).X.x.e.now →
      (𝓡 s).X.x.e.headValid u = true → win (𝓡 s).X.x.e = some u)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hRrU : ∀ t, IsWB u (𝓡 t).X.x.e → lat u t + 2 ≤ Rr u t)
    (hRrTU : ∀ f t, (𝓡 f).tmo win u = true → f < t → IsWB u (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB u (𝓡 j).X.x.e) → lat u t + 3 ≤ Rr u t)
    (hgapU : ∀ x, IsWB u (𝓡 x).X.x.e →
      Rr u x + 3 + (if (𝓡 x).X.reb u = true then 1 else 0)
        ≤ P.dly u + P.ext (𝓡 x).X.x.e.now u ∨
      ((𝓡 x).arms P isArm u = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit u = false) → (𝓡 j).tmo win u = false))
    (hKu : 4 ≤ K u)
    (hm1 : ∀ y, y ≠ u → ∀ z, 1 ≤ m y z)
    (hRr : ∀ y, y ≠ u → ∀ t, IsWB y (𝓡 t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y, y ≠ u → ∀ f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y, y ≠ u → ∀ x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ y, y ≠ u → ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y, y ≠ u → ∀ z n, z ≠ y → IsWB z (𝓡 n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, y ≠ u → 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (nD GD : Lane → Lane → Nat) (hnD1 : ∀ y, y ≠ u → ∀ z, 1 ≤ nD y z)
    (hspanD : ∀ y, y ≠ u → ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD y z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD y z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y, y ≠ u → ∀ z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, y ≠ u → nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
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
  (closeA_joint_usb P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin
      hb hws u hpri K S m G lat Rr hlat hRrU hRrTU hgapU hKu hm1 hRr hRrT hgap hspan hG hK
      nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).1

/-- **The head on a USB image, on K6's armed run** (`closeA_joint_usb`'s third part): a live
lane -- the USB lane included -- waiting in an idle cycle, armed or at least `lat y` past its
release, holds a valid head. -/
theorem head_usb_K6 (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (u : Lane)
    (hpri : ∀ s, (𝓡 s).X.x.e.st = .idle → (𝓡 s).X.rel u ≤ (𝓡 s).X.x.e.now →
      (𝓡 s).X.x.e.headValid u = true → win (𝓡 s).X.x.e = some u)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hRrU : ∀ t, IsWB u (𝓡 t).X.x.e → lat u t + 2 ≤ Rr u t)
    (hRrTU : ∀ f t, (𝓡 f).tmo win u = true → f < t → IsWB u (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB u (𝓡 j).X.x.e) → lat u t + 3 ≤ Rr u t)
    (hgapU : ∀ x, IsWB u (𝓡 x).X.x.e →
      Rr u x + 3 + (if (𝓡 x).X.reb u = true then 1 else 0)
        ≤ P.dly u + P.ext (𝓡 x).X.x.e.now u ∨
      ((𝓡 x).arms P isArm u = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit u = false) → (𝓡 j).tmo win u = false))
    (hKu : 4 ≤ K u)
    (hm1 : ∀ y, y ≠ u → ∀ z, 1 ≤ m y z)
    (hRr : ∀ y, y ≠ u → ∀ t, IsWB y (𝓡 t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y, y ≠ u → ∀ f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y, y ≠ u → ∀ x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ y, y ≠ u → ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y, y ≠ u → ∀ z n, z ≠ y → IsWB z (𝓡 n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, y ≠ u → 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (nD GD : Lane → Lane → Nat) (hnD1 : ∀ y, y ≠ u → ∀ z, 1 ≤ nD y z)
    (hspanD : ∀ y, y ≠ u → ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD y z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD y z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y, y ≠ u → ∀ z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, y ≠ u → nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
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
  (closeA_joint_usb P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin
      hb hws u hpri K S m G lat Rr hlat hRrU hRrTU hgapU hKu hm1 hRr hRrT hgap hspan hG hK
      nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).2.2

end

/-! ## The scheduler contracts with the priority: satisfiable, and why K11 is left out -/

/-- **The priority, statically**: an idle engine with `u` released (by its timestamp) and its head
valid names `u`, armed or not. On any run it gives `hpri` (`hpri_of_prioWin`: the release is at
or past the timestamp). -/
def PrioWin (win : Engine → Option Lane) (u : Lane) : Prop :=
  ∀ e, e.st = .idle → e.ts u ≤ e.now → e.headValid u = true → win e = some u

/-- The static priority gives the run premise `hpri` at every state. -/
theorem hpri_of_prioWin (win : Engine → Option Lane) (u : Lane) (h : PrioWin win u) (A : EngBA)
    (hs : A.X.x.e.st = .idle) (hr : A.X.rel u ≤ A.X.x.e.now)
    (hv : A.X.x.e.headValid u = true) : win A.X.x.e = some u :=
  h _ hs (Nat.le_trans (EngBK.ts_le_rel A.X u) hr) hv

/-- A (b′) scheduler with the priority lane first: `u` when it is a candidate (live, released,
head valid), else `winSat`'s first candidate. -/
def winSatU (P : Program) (u : Lane) (e : Engine) : Option Lane :=
  if e.st = .idle ∧ satCand P e u = true then some u else winSat P e

/-- **The scheduler premises of `closeA_joint_usb` are satisfiable together**: one scheduler meets
(b′) (`hb`), the restricted names-ready contract (`hws`), names only live released lanes (`hwin`)
and gives the live lane `u` priority (`hpri`, through `hpri_of_prioWin`). -/
theorem usb_sched_sat (P : Program) (u : Lane) (hu : P.live u = true) :
    ∃ win : Engine → Option Lane, BPrimeWin win ∧ NamesReadyValid P win ∧
      (∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now) ∧ PrioWin win u := by
  refine ⟨winSatU P u, ?_, ?_, ?_, ?_⟩
  · intro e w h
    unfold winSatU at h
    split at h
    · rename_i hc
      cases h
      have h2 := hc.2
      simp only [satCand, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.2
    · exact winSat_bprime P e w h
  · intro y e hst hr hv h
    unfold winSatU at h
    split at h
    · cases h
    · exact winSat_names P y e hst hr hv h
  · intro e w h
    unfold winSatU at h
    split at h
    · rename_i hc
      cases h
      have h2 := hc.2
      simp only [satCand, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.1
    · exact winSat_released P e w h
  · intro e hst hts hv
    unfold winSatU
    rw [if_pos ⟨hst, by simp only [satCand, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hu, hts⟩, hv⟩⟩]

/-- **K11 and the priority contradict at the USB lane's timeout pick**: an idle state with `u`
armed, released, its head valid, and another live lane unarmed and released -- `hpri` makes the
scheduler name `u`, K11 forbids naming an armed lane there. A closure taking both premises at
every cycle holds vacuously for any run reaching such a state; `closeA_joint_usb` takes no K11. -/
theorem k11_prio_conflict (P : Program) (win : Engine → Option Lane) (u l : Lane) (A : EngBA)
    (hpri : A.X.x.e.st = .idle → A.X.rel u ≤ A.X.x.e.now → A.X.x.e.headValid u = true →
      win A.X.x.e = some u)
    (hK : K11At P win A.armed A.X.x.e) (hst : A.X.x.e.st = .idle)
    (hrel : A.X.rel u ≤ A.X.x.e.now) (hv : A.X.x.e.headValid u = true)
    (hau : A.armed u = true) (hal : A.armed l = false) (hr : Ready P l A.X.x.e) : False :=
  hK u (hpri hst hrel hv) hau l hal hr

/-- An idle engine at cycle 0 with every slot full and every lane released. -/
def fullEngine (l : Lane) : Engine := { emptyEngine l with actv := fun _ _ => true }

/-- **The trap is not empty**: with the priority lane armed and another live lane, the static
priority and K11 have no common scheduler at the full engine (the must-fire for keeping K11
beside `hpri`, as `global_names_ready_unsat` is for the unrestricted names-ready contract). -/
theorem k11_prio_unsat (P : Program) (u l : Lane) (hl : P.live l = true) (hlu : l ≠ u)
    (win : Engine → Option Lane) (hpw : PrioWin win u)
    (hK : K11At P win (fun v => decide (v = u)) (fullEngine u)) : False :=
  hK u (hpw (fullEngine u) rfl (Nat.le_refl 0) rfl) (by simp) l (by simp [hlu])
    ⟨hl, Nat.le_refl 0⟩

#print axioms ite_pickOU_le
#print axioms cntA_pickOU_le
#print axioms noDec_pickOU
#print axioms disarmAU
#print axioms prio_pickA
#print axioms wb_stepAU
#print axioms pick_boundAU
#print axioms closeA_joint_usb
#print axioms wb_closeA_D_usb
#print axioms head_usb_K6
#print axioms hpri_of_prioWin
#print axioms usb_sched_sat
#print axioms k11_prio_conflict
#print axioms k11_prio_unsat

end JLane
