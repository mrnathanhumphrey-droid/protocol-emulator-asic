import JLane.K6Timed
/-!
# a2/dstar (12-24) -- the K6 closure with the decision count by EDF

`K6Timed.closeA_joint_rel_t` (the closure of record) bounds the other lanes' decisions in a lane's
window by the SPAN rule: lane `z` is decided at most `m y z` times in `y`'s window of `K y` cycles
as long as `K y + Rr z ≤ G y z`, `G y z` the release advance over `m y z` of `z`'s writebacks.
That condition grows with the window, and it cannot be met at the refill spacing D* = 20: with
`m = 1` it needs `d z ≥ K y + Rr z = 29`, with `m = 2` the window grows to `K = 27` and the head
needs `d ≥ 26`. The old engine's answer is `RespEdfClose.wb_close_edf`: count only the decisions
whose absolute deadline beats the waiting lane's, which the RTL's EDF guarantees for every
decision made while that lane is ready with a valid head. Their timestamps lie in an interval
whose length does not depend on the window. This file carries that to K6's armed run.

* **`EdfLe`** -- the RTL's EDF contract with ties: when `win` names `w` and another lane `u` is
  ready with a valid head, `ts w + ds w ≤ ts u + ds u` (`pe_engine.v` the argmin tree over
  `edf_key_off = key_q = l_timestamp + l_d - now`, l.3412, ties to the lowest index -- hence `≤`,
  not `EdfB.EdfBeatsB`'s `<`). RTL contract `edf_order` (model/rtl_contracts.py).
* **`dec_span_edf`** -- one other lane `z`: in a window `[c, c + Kw)` where every decision of `z`
  has `ts z + ds z ≤ Q`, `z` is decided at most `m` times when `Q + Rr z + 2 ≤ now c + ds z + G`
  over `m` writebacks (`hspan`). No `Kw` on the right: window-independent.
* **`WinE` / `WinP`** -- the windows the closure's two counts are asked on: `y` waiting (released by
  the window's start, lateness included) and an armed `z` waiting for its timeout pick (its
  deadline passed by the window's start).
* **`wb_bound_relALw` / `wb_bound_tmoALw` / `wb_stepAUw` / `pick_boundAUw`** -- K6Late's / K6Usb's
  lemmas with the decision count `hM` asked only on the windows the proof actually uses (the
  originals ask it of every window). The proofs are the originals', the window facts passed on.
* **`closeA_joint_rel_w`** -- `closeA_joint_rel_t` with the decision count as two abstract premises
  (`hMw`, `hMp`) taking the induction hypotheses; **`closeA_joint_rel_edf`** discharges them from
  `EdfLe` and the per-pair EDF span rule `hGe : ds y + Rr z n + 2 ≤ ds z + G y z`.
-/
namespace JLane

/-- **The RTL's EDF contract, ties included** (`≤`): the winner's absolute deadline is no later
than that of any other lane that is ready with a valid head. -/
def EdfLe (P : Program) (ds : Lane → Nat) (win : Engine → Option Lane) : Prop :=
  ∀ e w u, win e = some w → w ≠ u → Ready P u e → e.headValid u = true →
    e.ts w + ds w ≤ e.ts u + ds u

/-- `y` waits through `[c, c + K)`, released (with its lateness `Lf`) by the window's start. -/
abbrev WinE (win : Engine → Option Lane) (R : Nat → EngBA) (y : Lane) (Lf : Nat → Nat)
    (c K : Nat) : Prop :=
  ∀ i, i < K → WaitE win y (R (c + i)) ∧ (R (c + i)).X.rel y + Lf (c + i) ≤ (R c).X.x.e.now

/-- An armed `z` waits for its timeout pick through `[c, c + K)`, its deadline passed by `c`. -/
abbrev WinP (win : Engine → Option Lane) (R : Nat → EngBA) (z : Lane) (c K : Nat) : Prop :=
  ∀ i, i < K → WaitE win z (R (c + i)) ∧ (R (c + i)).armed z = true ∧
    (R (c + i)).X.x.e.ts z ≤ (R c).X.x.e.now

theorem rel_le_ts_succ (X : EngBK) (l : Lane) : X.rel l ≤ X.x.e.ts l + 1 := by
  rw [rel_eq]; split <;> omega

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

/-- **The EDF count for one other lane.** In `[c, c + Kw)` every decision of `z` has its
absolute deadline at most `Q`; `z`'s writebacks before `t` land within `release + Rr z + 2`; `m`
writebacks of `z` move its release by `G`. Then `z` is decided at most `m` times, given
`Q + Rr z + 2 ≤ now c + ds z + G`: the first decision's job was released no earlier than
`now c - Rr z`, the `(m+1)`-th's at least `G` later, and its deadline is at most `Q`. -/
theorem dec_span_edf (ds : Lane → Nat) (Rr : Lane → Nat → Nat) (z : Lane) (m G : Nat)
    (hm1 : 1 ≤ m)
    (hspan : ∀ x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G ≤ (R (x1 + n)).X.rel z)
    (c Kw t Q : Nat) (hct : c + Kw ≤ t)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hlz : P.live z = true)
    (hQ : ∀ s, s < Kw → DecA win z (R (c + s)) → (R (c + s)).X.x.e.ts z + ds z ≤ Q)
    (hGe : ∀ n, IsWB z (R n).X.x.e → Q + Rr z n + 2 ≤ (R c).X.x.e.now + ds z + G) :
    cntA (fun A => decide (DecA win z A)) R c Kw ≤ m := by
  rcases Nat.lt_or_ge (cntA (fun A => decide (DecA win z A)) R c Kw) (m + 1) with hlt | hge
  · omega
  · exfalso
    obtain ⟨i, hi, hci, hdi⟩ := cntA_reach (fun A => decide (DecA win z A)) R c Kw 0 (by omega)
    obtain ⟨j, hj, hcj, hdj⟩ :=
      cntA_reach (fun A => decide (DecA win z A)) R c Kw m (by omega)
    have hdi' : DecA win z (R (c + i)) := of_decide_eq_true hdi
    have hdj' : DecA win z (R (c + j)) := of_decide_eq_true hdj
    have hm := hm1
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
    have hwbi := (runA_dec_wb P win usb sreq isArm edge R hR z (c + i) hdi').2
    have hsp := hspan (c + i + 2) (j - i - 2) hwbi (by omega)
      (fun x hx1 hx2 hxw => IH x (by omega) z hlz hxw)
    rw [show c + i + 2 + (j - i - 2) = c + j by omega] at hsp
    have hr := IH (c + i + 2) (by omega) z hlz hwbi
    have hg := hGe (c + i + 2) hwbi
    have hq := hQ j hj hdj'
    have hts := rel_le_ts_succ (R (c + j)).X z
    have hni := runA_now P win usb sreq isArm edge R hR (c + i + 2)
    have hnc := runA_now P win usb sreq isArm edge R hR c
    omega

/-- **The EDF count over all other lanes**, for a window in which a lane `u` (`≠` each counted
lane) is ready with a valid head at every decision cycle and its absolute deadline is at most
`Q`. -/
theorem decOther_edf (ds : Lane → Nat) (Rr : Lane → Nat → Nat) (hedf : EdfLe P ds win)
    (m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (u : Lane) (c Kw t Q : Nat) (hct : c + Kw ≤ t)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hu : ∀ s, s < Kw → (R (c + s)).X.x.e.st = .idle →
      Ready P u (R (c + s)).X.x.e ∧ (R (c + s)).X.x.e.headValid u = true ∧
        (R (c + s)).X.x.e.ts u + ds u ≤ Q)
    (hGe : ∀ z n, z ≠ u → IsWB z (R n).X.x.e → Q + Rr z n + 2 ≤ (R c).X.x.e.now + ds z + G z) :
    cntA (fun A => decOther (winA win A.armed) u A.X.x.e) R c Kw
      ≤ m L0 + m L1 + m L2 + m L3 + m L4 - m u := by
  have hz : ∀ z, z ≠ u → cntA (fun A => decide (DecA win z A)) R c Kw ≤ m z := by
    intro z hzu
    -- a lane never decided in the window counts 0; otherwise it is live (`hwin`)
    by_cases hlz : P.live z = true
    · exact dec_span_edf P win usb sreq isArm edge R hR ds Rr z (m z) (G z) (hm1 z) (hspan z) c Kw t Q hct
        IH hlz
        (fun s hs hd => by
          have hid : (R (c + s)).X.x.e.st = .idle := hd.1
          obtain ⟨hr, hv, hq⟩ := hu s hs hid
          have hw := winA_some win _ _ z hd.2.1
          have := hedf _ z u hw hzu hr hv
          omega)
        (fun n hn => hGe z n hzu hn)
    · have : cntA (fun A => decide (DecA win z A)) R c Kw = 0 :=
        cntA_zero_of (fun A => decide (DecA win z A)) R c Kw (fun s _ => by
          cases hq : decide (DecA win z (R (c + s))) with
          | false => exact hq
          | true =>
            exfalso
            have hd : DecA win z (R (c + s)) := of_decide_eq_true hq
            exact hlz (hwin _ z (winA_some win _ _ z hd.2.1)).1)
      omega
  have hs := cntA_decOther_split win R u c Kw
  have ha := cntA_decAny_split win R c Kw
  rcases lane_cases u with rfl | rfl | rfl | rfl | rfl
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

/-- **The wait-window count by EDF**: `y` waits through `[c, c + K)` released (lateness
included) by `c`; its head is valid at every idle cycle there (`hheadL`, the induction's head
part). Each other lane `z` is decided at most `m y z` times, given `ds y + Rr z + 2 ≤ ds z + G`. -/
theorem hMw_edf (ds : Lane → Nat) (Rr lat : Lane → Nat → Nat) (hedf : EdfLe P ds win)
    (m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (y : Lane) (hy : P.live y = true)
    (hGe : ∀ z n, z ≠ y → IsWB z (R n).X.x.e → ds y + Rr z n + 2 ≤ ds z + G z)
    (Kw t : Nat)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hheadL : ∀ n, n < t → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (c : Nat) (hct : c + Kw ≤ t) (hw : WinE win R y (lat y) c Kw) :
    cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c Kw
      ≤ m L0 + m L1 + m L2 + m L3 + m L4 - m y :=
  decOther_edf P win usb sreq isArm edge R hR ds Rr hedf m G hm1 hspan hwin y c Kw t
    ((R c).X.x.e.now + ds y) hct IH
    (fun s hs hid => by
      obtain ⟨hwt, hl⟩ := hw s hs
      have hnc := runA_now P win usb sreq isArm edge R hR c
      have hns := runA_now P win usb sreq isArm edge R hR (c + s)
      have htr := EngBK.ts_le_rel (R (c + s)).X y
      refine ⟨⟨hy, by omega⟩, hheadL (c + s) (by omega) hid hwt (Or.inr (by omega)), by omega⟩)
    (fun z n hzy hn => by have := hGe z n hzy hn; omega)

/-- **The pick-window count by EDF**: an armed `z` waits through `[c, c + K)` for its timeout
pick, its deadline (`ts z`) passed by `c`; its head is valid at every idle cycle there. -/
theorem hMp_edf (ds : Lane → Nat) (Rr lat : Lane → Nat → Nat) (hedf : EdfLe P ds win)
    (m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hspan : ∀ l x1 n, IsWB l (R x1).X.x.e →
      cntA (fun A => decide (IsWB l A.X.x.e)) R x1 n = m l →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB l (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel l + Rr l x + 2) →
      (R x1).X.rel l + G l ≤ (R (x1 + n)).X.rel l)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (z : Lane) (hlz : P.live z = true)
    (hGe : ∀ l n, l ≠ z → IsWB l (R n).X.x.e → ds z + Rr l n + 2 ≤ ds l + G l)
    (Kw p : Nat)
    (IH : ∀ t', t' < p → ∀ l, P.live l = true → IsWB l (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel l + Rr l t' + 2)
    (hheadL : ∀ n, n < p → (R n).X.x.e.st = .idle → WaitE win z (R n) →
      ((R n).armed z = true ∨ (R n).X.rel z + lat z n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid z = true)
    (c : Nat) (hcp : c + Kw ≤ p) (hw : WinP win R z c Kw) :
    cntA (fun A => decOther (winA win A.armed) z A.X.x.e) R c Kw
      ≤ m L0 + m L1 + m L2 + m L3 + m L4 - m z :=
  decOther_edf P win usb sreq isArm edge R hR ds Rr hedf m G hm1 hspan hwin z c Kw p
    ((R c).X.x.e.now + ds z) hcp IH
    (fun s hs hid => by
      obtain ⟨hwt, ha, hts⟩ := hw s hs
      have hnc := runA_now P win usb sreq isArm edge R hR c
      have hns := runA_now P win usb sreq isArm edge R hR (c + s)
      refine ⟨⟨hlz, by omega⟩, hheadL (c + s) (by omega) hid hwt (Or.inl ha), by omega⟩)
    (fun l n hlz' hn => by have := hGe l n hlz' hn; omega)

/-- **`wb_bound_relA` with a late head**: the lane's lateness `Lf` (constant off its writebacks)
moves the bound to `release + Lf + K + 1`. The last `K`-window before the decision then starts at
or past `release + Lf`, so the window budget `hS` is asked only of windows where `y` waits that
late -- where its head has landed. -/
theorem wb_bound_relALw (y : Lane) (h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y))
    (h0rel : (R 0).X.x.e.now ≤ (R 0).X.rel y)
    (M S K : Nat) (hK : 3 * M + S + 3 ≤ K) (Lf : Nat → Nat)
    (t : Nat) (hwb : IsWB y (R t).X.x.e)
    (hun : ∀ n, n < t → (R n).armed y = false)
    (hLf : ∀ n, n < t → ¬IsWB y (R n).X.x.e → Lf (n + 1) = Lf n)
    (hfree : ∀ w, w + 2 < t → IsWB y (R w).X.x.e → (R w).X.x.e.now < (R t).X.rel y)
    (hM : ∀ c, c + K + 2 ≤ t → WinE win R y Lf c K →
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
    -- the window's facts, with the release (lateness included) by the window's START
    have hwf : ∀ i, i < K → WaitA win y (R (c + i)) ∧
        (R (c + i)).X.rel y + Lf (c + i) ≤ (R c).X.x.e.now := fun i hi => by
      have hmo := runA_rel_mono2 P win usb sreq isArm edge R hR y (c + i) (K - i)
        (fun n hn => hun _ (by omega))
      have e : c + i + (K - i) = c + K := by omega
      rw [e] at hmo
      have hLc := lam_const Lf (c + i) (K - i)
        (fun j hj => hLf (c + i + j) (by omega) (noWB (c + i + j) (by omega) (by omega)))
      rw [e] at hLc
      have := hnow (c + i)
      have := hnow c
      exact ⟨⟨hun _ (by omega), by omega, hnd i hi⟩, by omega⟩
    have hm := hM c (by omega) (fun i hi => by
      obtain ⟨⟨ha, hr, hd⟩, hl⟩ := hwf i hi
      exact ⟨⟨hr, hd, by simp [EngBA.hit, ha]⟩, hl⟩)
    have hs := hS c (by omega) (fun i hi => by
      have h1 := hwf i hi
      have := hnow (c + i)
      have := hnow c
      exact ⟨h1.1, by omega⟩)
    have h2 := ph_le (R c).X.x.e.st
    omega

/-- **`wb_bound_tmoA` with a late head**: as `wb_bound_relALw`, the lateness `Lf` (constant off
`y`'s writebacks and edges) moves the bound to `release + Lf + K + 2`; the window budget is asked
only of windows where `y` waits at least `Lf` past its release. -/
theorem wb_bound_tmoALw (y : Lane) (h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y))
    (h0rel : (R 0).X.x.e.now ≤ (R 0).X.rel y)
    (M S K : Nat) (hK : 3 * M + S + 3 ≤ K) (Lf : Nat → Nat)
    (f t : Nat) (hwb : IsWB y (R t).X.x.e)
    (harm : ∀ n, n ≤ f → (R n).armed y = true)
    (hq : ∀ n, n < f → (R n).hit y = false ∧ (R n).tmo win y = false)
    (htm : (R f).tmo win y = true)
    (hun : ∀ n, f < n → n < t → (R n).armed y = false)
    (hLf : ∀ n, n < t → (R n).hit y = false → ¬IsWB y (R n).X.x.e → Lf (n + 1) = Lf n)
    (hfree : ∀ w, w + 2 < t → IsWB y (R w).X.x.e → (R w).X.x.e.now < (R t).X.rel y)
    (hM : ∀ c, c + K + 2 ≤ t → WinE win R y Lf c K →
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
    -- the same releases, by the window's START
    have hwaitc : ∀ i, i < K + 1 →
        (R (c + i)).X.rel y + Lf (c + i) ≤ (R c).X.x.e.now := by
      intro i hi
      have hm := hmono (c + i) (K + 1 - i) (by omega)
      rw [show c + i + (K + 1 - i) = c + K + 1 by omega] at hm
      have hLc := lam_const Lf (c + i) (K + 1 - i)
        (fun j hj => hLf (c + i + j) (by omega) (hhit (c + i + j) (by omega))
          (noWB (c + i + j) (by omega) (by omega)))
      rw [show c + i + (K + 1 - i) = c + K + 1 by omega] at hLc
      have := hnow c
      omega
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
      have hm := hM c (by omega) (fun i hi => ⟨(hwait i (by omega)).1, hwaitc i (by omega)⟩)
      have hs := hnD c (by omega) (fun i hi => hwait i (by omega))
      omega
    | idle =>
      have hA := runA_lemA P win usb sreq isArm edge R hR y (c + 1) K (fun s hs => by
        have := hnd (s + 1) (by omega)
        rwa [show c + (s + 1) = c + 1 + s by omega] at this)
      rw [hst] at hA
      have hm := hM (c + 1) (by omega) (fun i hi => by
        have h1 := hwait (i + 1) (by omega)
        have h2 := hwaitc (i + 1) (by omega)
        have := hnow c
        have := hnow (c + 1)
        rw [show c + (i + 1) = c + 1 + i by omega] at h1 h2
        exact ⟨h1.1, by omega⟩)
      have hs := hnD (c + 1) (by omega) (fun i hi => by
        have := hwait (i + 1) (by omega)
        rwa [show c + (i + 1) = c + 1 + i by omega] at this)
      omega
    | wb =>
      have hA := runA_lemA P win usb sreq isArm edge R hR y (c + 1) K (fun s hs => by
        have := hnd (s + 1) (by omega)
        rwa [show c + (s + 1) = c + 1 + s by omega] at this)
      rw [hst] at hA
      have hm := hM (c + 1) (by omega) (fun i hi => by
        have h1 := hwait (i + 1) (by omega)
        have h2 := hwaitc (i + 1) (by omega)
        have := hnow c
        have := hnow (c + 1)
        rw [show c + (i + 1) = c + 1 + i by omega] at h1 h2
        exact ⟨h1.1, by omega⟩)
      have hs := hnD (c + 1) (by omega) (fun i hi => by
        have := hwait (i + 1) (by omega)
        rwa [show c + (i + 1) = c + 1 + i by omega] at this)
      omega

/-- **`wb_stepAR` for one lane**: the bound `release + Rr y t + 2` at writeback `t` of `y`, with
the window premises (`hRr`, `hRrT`, `hgap`, `hspan`, `hG`, `hK`, `hm1`, `hlat`, the head) asked of
`y` alone -- `wb_stepAR` quantifies them over every lane -- and no K11: the undecided cycles while
`y` waits are other lanes' picks (`pickOU`, `hDt`), armed `y` or not. -/
theorem wb_stepAUw (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (y : Lane) (hy : P.live y = true)
    (hlat : ∀ n, (R n).hit y = false → ¬IsWB y (R n).X.x.e → lat y (n + 1) = lat y n)
    (hRr : ∀ t, IsWB y (R t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ f t, (R f).tmo win y = true → f < t → IsWB y (R t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (R j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (M : Nat) (hK : 3 * M + S y + 3 ≤ K y)
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2)
    (hMw : ∀ c, c + K y + 2 ≤ t → WinE win R y (lat y) c (K y) →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y) ≤ M)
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
    have hbd := wb_bound_relALw P win usb sreq isArm edge (fun n => R (a + 1 + n))
      (isRunA_shift P win usb sreq isArm edge R hR (a + 1)) y
      hst h0r
      M (S y) (K y) hK
      (fun n => lat y (a + 1 + n)) t' hwb
      (fun n hn => hafter (a + 1 + n) (by omega) (by omega))
      (fun n hn hw => by
        show lat y (a + 1 + (n + 1)) = lat y (a + 1 + n)
        rw [show a + 1 + (n + 1) = a + 1 + n + 1 by omega]
        exact hlat _ (by simp [EngBA.hit, hafter (a + 1 + n) (by omega) (by omega)]) hw)
      (fun w hw hx => hfreeG (a + 1 + w) (by omega) hx)
      (fun c hc hw => by
        rw [cntA_shift _ R (a + 1) c (K y)]
        exact hMw (a + 1 + c) (by omega) (fun i hi => by
          have e : a + 1 + c + i = a + 1 + (c + i) := by omega
          rw [e]
          exact hw i hi))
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
    have hbd := wb_bound_relALw P win usb sreq isArm edge R hR y (h0m y) (h0rel y)
      M (S y) (K y) hK (lat y) t hwb hnone
      (fun n hn hw => hlat n (by simp [EngBA.hit, hnone n hn]) hw) hfreeG
      hMw hSA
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
        have hbd := wb_bound_tmoALw P win usb sreq isArm edge (fun n => R (b + 1 + n))
          (isRunA_shift P win usb sreq isArm edge R hR (b + 1)) y
          (fun h => h.1 h0s) h0r
          M (S y) (K y) hK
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
          (fun c hc hw => by
            rw [cntA_shift _ R (b + 1) c (K y)]
            exact hMw (b + 1 + c) (by omega) (fun i hi => by
              have e : b + 1 + c + i = b + 1 + (c + i) := by omega
              rw [e]
              exact hw i hi))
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
theorem pick_boundAUw (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (z : Lane)
    (hgap : ∀ x, IsWB z (R x).X.x.e →
      Rr z x + 3 + (if (R x).X.reb z = true then 1 else 0) ≤ P.dly z + P.ext (R x).X.x.e.now z ∨
      ((R x).arms P isArm z = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit z = false) → (R j).tmo win z = false))
    (M : Nat) (hK : 3 * M + S z + 3 ≤ K z)
    (p : Nat)
    (IH : ∀ t', t' < p → ∀ l, P.live l = true → IsWB l (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel l + Rr l t' + 2)
    (hheadL : ∀ n, n < p → (R n).X.x.e.st = .idle → WaitE win z (R n) →
      ((R n).armed z = true ∨ (R n).X.rel z + lat z n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid z = true)
    (hDp : ∀ c, c + K z ≤ p → cntA (pickOU win z) R c (K z) ≤ S z)
    (hMp : ∀ c, c + K z ≤ p → WinP win R z c (K z) →
      cntA (fun A => decOther (winA win A.armed) z A.X.x.e) R c (K z) ≤ M)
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
    have hM := hMp c (Nat.le_refl _) (fun s hs => by
      have hn := hend (c + s) (by omega) (by omega)
      have hn' := hn
      unfold EngBA.ends at hn'
      simp only [Bool.or_eq_false_iff] at hn'
      have e1 := runA_ts_armed P win usb sreq isArm edge R hR h0 z x (c + K z) hxp hpers hend
        (c + s - (x + 1)) (by omega)
      rw [show x + 1 + (c + s - (x + 1)) = c + s by omega] at e1
      have e2 := runA_now P win usb sreq isArm edge R hR (c + s)
      have e3 := runA_now P win usb sreq isArm edge R hR c
      have hts_s : (R (c + s)).X.x.e.ts z ≤ (R (c + s)).X.x.e.now := by omega
      exact ⟨⟨rel_le_now _ z (runA_reb_lt P win usb sreq isArm edge R hR h0reb (c + s) z) hts_s,
        hnd s hs, hn'.1⟩, hpers (c + s) (by omega) (by omega), by omega⟩)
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

/-- **`K6Timed.closeA_joint_rel_t` with the decision count abstract.** The span premises
(`hm1`, `hspan`, `hG`, and `hK` over `m`) are replaced by the two counts the proof uses, each
asked only on the windows it is used on and given the induction hypotheses up to its cycle:
`hMw` (other lanes' decisions while `y` waits, released by the window's start) and `hMp` (while
an armed `y` waits for its timeout pick), both at most `M y`, with `3 M y + S y + 3 ≤ K y`.
Every other premise is `closeA_joint_rel_t`'s, unchanged. `closeA_joint_rel_edf` discharges
`hMw` / `hMp` by EDF. -/
theorem closeA_joint_rel_w (h0 : (𝓡 0).X.x.e.st = .idle)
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
      ∀ c, c + K y ≤ t → WinE win (fun n => 𝓡 n) y (lat y) c (K y) →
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
          (fun c hc hw => hMw y t hy IHw (fun n hn => IHh y n hn hy) c (by omega) hw)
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


/-- **The K6 closure with the decision count by EDF** (a2/dstar). `closeA_joint_rel_t` with its
span rule `hG : K y + Rr z ≤ G y z` replaced by the EDF span rule
`hGe : ds y + Rr z + 2 ≤ ds z + G y z` (window-independent) and the RTL's EDF contract `hedf`;
every other premise is `closeA_joint_rel_t`'s, unchanged. Conclusions: every writeback of a live
lane within `release + Rr + 2`, every timeout pick within `K` of its deadline, and a waiting
lane's head valid once it is armed or `lat` past its release. -/
theorem closeA_joint_rel_edf (h0 : (𝓡 0).X.x.e.st = .idle)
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
    (ds : Lane → Nat) (hedf : EdfLe P ds win) (m G : Lane → Lane → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hspan : ∀ y z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hGe : ∀ y z n, z ≠ y → IsWB z (𝓡 n).X.x.e → ds y + Rr z n + 2 ≤ ds z + G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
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
      (𝓡 n).X.x.e.headValid y = true)  := by
  have hRR : IsRunBT6 P win usb sreq isArm edge (fun n => 𝓡 n) :=
    isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0
  exact closeA_joint_rel_w P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws K S lat Rr hlat hRr hRrT hgap
    (fun y => m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) hK
    (fun y t hy IH hh c hc hw => hMw_edf P win usb sreq isArm edge (fun n => 𝓡 n) hRR ds Rr lat
      hedf (m y) (G y) (hm1 y) (hspan y) hwin y hy (hGe y) (K y) t IH hh c hc hw)
    (fun z p hlz IH hh c hc hw => hMp_edf P win usb sreq isArm edge (fun n => 𝓡 n) hRR ds Rr lat
      hedf (m z) (G z) (hm1 z) (hspan z) hwin z hlz (hGe z) (K z) p IH hh c hc hw)
    notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA

/-- `closeA_joint_rel_edf`, first part: every writeback within `release + Rr + 2`. -/
theorem wb_closeA_D_rel_edf (h0 : (𝓡 0).X.x.e.st = .idle)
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
    (ds : Lane → Nat) (hedf : EdfLe P ds win) (m G : Lane → Lane → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hspan : ∀ y z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hGe : ∀ y z n, z ≠ y → IsWB z (𝓡 n).X.x.e → ds y + Rr z n + 2 ≤ ds z + G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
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
  (closeA_joint_rel_edf P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws K S lat Rr hlat hRr hRrT hgap ds hedf m G hm1 hspan hGe hK notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).1

/-- `closeA_joint_rel_edf`, third part: a waiting lane's head is valid once it is armed or `lat`
past its release. -/
theorem head_rel_K6_edf (h0 : (𝓡 0).X.x.e.st = .idle)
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
    (ds : Lane → Nat) (hedf : EdfLe P ds win) (m G : Lane → Lane → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hspan : ∀ y z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hGe : ∀ y z n, z ≠ y → IsWB z (𝓡 n).X.x.e → ds y + Rr z n + 2 ≤ ds z + G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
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
  (closeA_joint_rel_edf P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws K S lat Rr hlat hRr hRrT hgap ds hedf m G hm1 hspan hGe hK notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).2.2

end

end JLane
