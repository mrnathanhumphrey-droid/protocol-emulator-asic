import JLane.K6Close
/-!
# Option 2, S4c item 3, piece 1d′ -- the disarm count discharged (`hD`)

`K6Close.wb_closeA` takes the armed stretch's undecided idle cycles as a premise `hD`: the cycles
where `y` is armed and `win` names another armed lane (`pickO`), counted in every `K y`-window --
`branch_budget._disarm_S`'s charge. Here it is discharged.

* **Each such cycle is a pick of one other lane `z`** (`pickZ`: idle, `win` names `z`, `z` armed),
  and every pick ends `z`'s arming (`pickZ_ends`: its edge, or -- released by `hwin` -- its
  timeout). So `y`'s count is at most the other lanes' pick counts (`cntA_pickO_le`).
* **How late a timeout pick comes** (`pick_boundA`): at most `K z - 1` past its deadline. On the
  armed stretch the deadline is the arming writeback's `ts + dly + ext` (`runA_ts_armed`); the ARM
  did time out, so `hgap` puts the deadline past the cycle after the writeback; a later pick
  leaves `z` waiting -- released, armed, masked -- through a `K z`-window before it, where Lemma A
  (`runA_lemA`) meets the span rule's `M` (`decOther_spanA`) and the window's own disarm count:
  the same `hK`.
* **The spacing** (`pickZ_spaceA`): from the cycle after one pick of `z`, the `nD z`-th later end
  of an arming has its deadline at least `GD z` past `z`'s release then (`hspanD`, the run form of
  the pick-anchored count -- lane-cert's `_disarms` measured from the first pick, the last ARM's
  timeout included). The first pick releases `z` by `now + 1` (edge) or within `K z - 1` of now
  (timeout, `pick_boundA`), and the last is released (`hwin`); so more than `nD z` picks in a
  `W`-window need `GD z ≤ W + K z - 2`. `hGD : W + K z ≤ GD z + 1` excludes it.
* **The joint closure** (`closeA_joint`): writebacks (`wb_stepA`) and picks (`pick_boundA`) in one
  strong induction over time, each window's disarm count from the picks before it
  (`disarmA`). `wb_closeA_D` is `wb_closeA` with `hD` replaced by `hspanD`, `hGD` and
  `S y ≥ Σ_{z ≠ y} nD z`.

The certificate's figure: `_disarm_S` leaves a run of FT ARMs out only when its pick-anchored span
reaches `K + 1 + rmax_z ≥ K y + K z`, past what `hGD` needs (`K y + K z - 1`); the probe of
11-29 found the pick-anchored count equal to `_disarm_S` on all 89 images.
-/
namespace JLane

/-- **A pick of `z`**: idle, `win` names `z`, `z` armed (the mask drops it). -/
def pickZ (win : Engine → Option Lane) (z : Lane) (A : EngBA) : Bool :=
  decide (A.X.x.e.st = .idle) && decide (win A.X.x.e = some z) && A.armed z

/-- A cycle of `pickO` is a pick of the lane `win` names, never of `y`. -/
theorem ite_pickO_le (win : Engine → Option Lane) (y : Lane) (A : EngBA) :
    (if pickO win y A = true then 1 else 0) + (if pickZ win y A = true then 1 else 0)
      ≤ (if pickZ win L0 A = true then 1 else 0) + (if pickZ win L1 A = true then 1 else 0)
        + (if pickZ win L2 A = true then 1 else 0) + (if pickZ win L3 A = true then 1 else 0)
        + (if pickZ win L4 A = true then 1 else 0) := by
  have hsum : ∀ l, (if pickZ win l A = true then 1 else 0)
      ≤ (if pickZ win L0 A = true then 1 else 0) + (if pickZ win L1 A = true then 1 else 0)
        + (if pickZ win L2 A = true then 1 else 0) + (if pickZ win L3 A = true then 1 else 0)
        + (if pickZ win L4 A = true then 1 else 0) := by
    intro l
    rcases lane_cases l with rfl | rfl | rfl | rfl | rfl <;> omega
  by_cases hp : pickO win y A = true
  · have hp' := hp
    unfold pickO at hp'
    cases hw : win A.X.x.e with
    | none => simp [hw] at hp'
    | some v =>
      simp only [hw, Bool.and_eq_true, decide_eq_true_eq] at hp'
      obtain ⟨⟨_, hst⟩, hvy, hav⟩ := hp'
      have hv : pickZ win v A = true := by unfold pickZ; simp [hst, hw, hav]
      have hy : pickZ win y A = false := by unfold pickZ; simp [hw, hvy]
      have := hsum v
      rw [if_pos hp, if_neg (by rw [hy]; decide)]
      rw [if_pos hv] at this
      omega
  · rw [if_neg hp]
    have := hsum y
    omega

/-- **The other lanes' picks cover `pickO`**, along `R`. -/
theorem cntA_pickO_le (win : Engine → Option Lane) (R : Nat → EngBA) (y : Lane) (c : Nat) :
    ∀ n, cntA (pickO win y) R c n + cntA (pickZ win y) R c n
      ≤ cntA (pickZ win L0) R c n + cntA (pickZ win L1) R c n + cntA (pickZ win L2) R c n
        + cntA (pickZ win L3) R c n + cntA (pickZ win L4) R c n
  | 0 => by simp [cntA]
  | n + 1 => by
    have ih := cntA_pickO_le win R y c n
    simp only [cntA_succ]
    have := ite_pickO_le win y (R (c + n))
    omega

section
variable (P : Program) (win : Engine → Option Lane)

/-- **A pick ends the arming**: the edge, or the timeout (released by `hwin`). -/
theorem pickZ_ends (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (z : Lane) (A : EngBA) (h : pickZ win z A = true) : A.ends win z = true := by
  unfold pickZ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hst, hw⟩, ha⟩ := h
  have hts := (hwin _ z hw).2
  unfold EngBA.ends
  cases hh : A.hit z with
  | true => rfl
  | false =>
    have : A.tmo win z = true := by
      unfold EngBA.tmo
      simp [ha, hts, hst, hw, hh]
    rw [this]
    rfl

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

/-- **On the armed stretch the deadline stands**: armed on `(x, p]` with no end before `p`, `ts`
is the arming writeback's opening throughout. -/
theorem runA_ts_armed (h0 : (R 0).X.x.e.st = .idle) (z : Lane) (x p : Nat) (hxp : x < p)
    (harm : ∀ j, x < j → j ≤ p → (R j).armed z = true)
    (hend : ∀ n, x < n → n < p → (R n).ends win z = false) :
    ∀ j, x + 1 + j ≤ p → (R (x + 1 + j)).X.x.e.ts z = (R (x + 1)).X.x.e.ts z
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := runA_ts_armed h0 z x p hxp harm hend j (by omega)
    have ha := harm (x + 1 + j) (by omega) (by omega)
    have hnw : ¬IsWB z (R (x + 1 + j)).X.x.e := fun hw => by
      rw [runA_armed_wb P win usb sreq isArm edge R hR h0 z (x + 1 + j) hw] at ha
      cases ha
    have he := hend (x + 1 + j) (by omega) (by omega)
    have ht : (R (x + 1 + j)).tmo win z = false := by
      have he' := he
      unfold EngBA.ends at he'
      simp only [Bool.or_eq_false_iff] at he'
      exact he'.2
    obtain ⟨ftw, pet, k, h⟩ := hR (x + 1 + j)
    have hts := (stepBT6_ts_reb_q P win usb sreq isArm edge ftw pet k (R (x + 1 + j)) z ht he).1
    rw [← h] at hts
    unfold tsNext at hts
    rw [if_neg (fun h' => hnw ⟨h'.1, h'.2.symm⟩)] at hts
    show (R (x + 1 + j + 1)).X.x.e.ts z = _
    rw [hts, ih]

/-- **The span rule's `M`**, for any window ending by `t`. -/
theorem decOther_spanA (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (K m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z, z ≠ y → K y + K z ≤ G z) (y : Lane) (c t : Nat) (hct : c + K y ≤ t)
    (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + K z + 2) :
    cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y)
      ≤ m L0 + m L1 + m L2 + m L3 + m L4 - m y := by
  have hz : ∀ z, z ≠ y → cntA (fun A => decide (DecA win z A)) R c (K y) ≤ m z :=
    fun z hzy => dec_spanA P win usb sreq isArm edge R hR hwin h0reb K m G hm1 hspan y z
      (hG y z hzy) c t hct IH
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

/-- **How late a timeout pick comes**: at most `K z - 1` past its deadline, from the writeback
bounds before it and the disarm count in the `K z`-window ending at it. -/
theorem pick_boundA (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (R n).armed (R n).X.x.e)
    (K S m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      K y + 2 + 1 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z, z ≠ y → K y + K z ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (z : Lane) (p : Nat)
    (IH : ∀ t', t' < p → ∀ l, P.live l = true → IsWB l (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel l + K l + 2)
    (hhead : ∀ y n, n < p → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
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
    have hM := decOther_spanA P win usb sreq isArm edge R hR hwin h0reb K m G hm1 hspan hG z c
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
          (fun hst => hhead z (c + s) (by omega) hlz hst hwt) hb ?_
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

/-- **The spacing of one lane's picks**: at most `nD z` in a `W`-window, given the pick-anchored
span `hspanD` and the timeout picks' lateness before the window's end. -/
theorem pickZ_spaceA (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (K nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (R p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) R p1 n → (R (p1 + n)).ends win z = true →
      (R (p1 + 1)).X.rel z + GD z ≤ (R (p1 + n)).X.x.e.ts z)
    (z : Lane) (W c : Nat) (hGD : W + K z ≤ GD z + 1)
    (IHp : ∀ p, p < c + W → (R p).tmo win z = true →
      (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z) :
    cntA (pickZ win z) R c W ≤ nD z := by
  rcases Nat.lt_or_ge (cntA (pickZ win z) R c W) (nD z + 1) with hlt | hge
  · omega
  · exfalso
    obtain ⟨i, hi, hci, hpi⟩ := cntA_reach (pickZ win z) R c W 0 (by omega)
    obtain ⟨j, hj, hcj, hpj⟩ := cntA_reach (pickZ win z) R c W (nD z) (by omega)
    have hn1 := hnD1 z
    have hij : i < j := by
      rcases Nat.lt_or_ge i j with h' | h'
      · exact h'
      · have := cntA_mono (pickZ win z) R c j i h'
        omega
    have hsplit := cntA_add (pickZ win z) R c i (j - i)
    rw [show i + (j - i) = j by omega] at hsplit
    have hle := cntA_le_of (pickZ win z) R (fun A => A.ends win z) (c + i)
      (fun s hs => pickZ_ends P win hwin z _ hs) (j - i)
    have he1 := pickZ_ends P win hwin z _ hpi
    have hts2 : (R (c + j)).X.x.e.ts z ≤ (R (c + j)).X.x.e.now := by
      have hpj' := hpj
      unfold pickZ at hpj'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpj'
      exact (hwin _ z hpj'.1.2).2
    have he2 := pickZ_ends P win hwin z _ hpj
    rw [show c + j = c + i + (j - i) by omega] at he2 hts2
    have hsp := hspanD z (c + i) (j - i) he1 (by omega) he2
    have hrel1 : (R (c + i)).X.x.e.now + 1 ≤ (R (c + i + 1)).X.rel z + K z := by
      cases hh : (R (c + i)).hit z with
      | true =>
        have := runA_rel_hit P win usb sreq isArm edge R hR z (c + i) hh
        omega
      | false =>
        have ht : (R (c + i)).tmo win z = true := by
          have he1' := he1
          unfold EngBA.ends at he1'
          rw [hh] at he1'
          simpa using he1'
        have h1 := runA_rel_tmo P win usb sreq isArm edge R hR z (c + i) ht
        have h2 := IHp (c + i) (by omega) ht
        have h3 := EngBK.ts_le_rel (R (c + i)).X z
        omega
    have hn1' := runA_now P win usb sreq isArm edge R hR (c + i)
    have hn2 := runA_now P win usb sreq isArm edge R hR (c + i + (j - i))
    omega

/-- **The disarm count discharged**: `y`'s armed-stretch picks of other lanes in a `W`-window are
at most `Σ_{z ≠ y} nD z`, given the timeout picks' lateness before the window's end. -/
theorem disarmA (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (K nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (R p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) R p1 n → (R (p1 + n)).ends win z = true →
      (R (p1 + 1)).X.rel z + GD z ≤ (R (p1 + n)).X.x.e.ts z)
    (y : Lane) (W c : Nat) (hGD : ∀ z, z ≠ y → W + K z ≤ GD z + 1)
    (IHp : ∀ p, p < c + W → ∀ z, (R p).tmo win z = true →
      (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z) :
    cntA (pickO win y) R c W ≤ nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y := by
  have hz : ∀ z, z ≠ y → cntA (pickZ win z) R c W ≤ nD z := fun z hzy =>
    pickZ_spaceA P win usb sreq isArm edge R hR hwin K nD GD hnD1 hspanD z W c (hGD z hzy)
      (fun p hp ht => IHp p hp z ht)
  have hs := cntA_pickO_le win R y c W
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

/-- **The joint closure** (piece 1d′): every writeback within `K y + 2` of its release and every
timeout pick within `K z - 1` of its deadline, in one strong induction over time -- `wb_closeA`'s
premises with `hD` replaced by the pick-anchored span (`hspanD`, `hGD`) and `S y ≥ Σ_{z ≠ y} nD z`
(`hSD`). -/
theorem closeA_joint (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hhead : ∀ y n, P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true)
    (hK11 : ∀ n, K11At P win (R n).armed (R n).X.x.e)
    (K S m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      K y + 2 + 1 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z, z ≠ y → K y + K z ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (R p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) R p1 n → (R (p1 + n)).ends win z = true →
      (R (p1 + 1)).X.rel z + GD z ≤ (R (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y) :
    (∀ t y, P.live y = true → IsWB y (R t).X.x.e →
      (R t).X.x.e.now ≤ (R t).X.rel y + K y + 2) ∧
    (∀ p z, (R p).tmo win z = true → (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z) := by
  have key : ∀ N t, t < N →
      (∀ y, P.live y = true → IsWB y (R t).X.x.e →
        (R t).X.x.e.now ≤ (R t).X.rel y + K y + 2) ∧
      (∀ z, (R t).tmo win z = true → (R t).X.x.e.now + 1 ≤ (R t).X.x.e.ts z + K z) := by
    intro N
    induction N with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
    | succ N ih =>
      intro t ht
      rcases Nat.lt_or_ge t N with htn | htn
      · exact ih t htn
      have IHw : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
          (R t').X.x.e.now ≤ (R t').X.rel z + K z + 2 := fun t' h' => (ih t' (by omega)).1
      have IHp : ∀ p, p < t → ∀ z, (R p).tmo win z = true →
          (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z := fun p h' => (ih p (by omega)).2
      refine ⟨fun y hy hwb => ?_, fun z htm => ?_⟩
      · exact wb_stepA P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb hws hK11 K S m G
          hm1 hgap hspan hG hK t IHw (fun y n _ => hhead y n) y hy hwb (fun c hc => by
            have h1 := disarmA P win usb sreq isArm edge R hR hwin K nD GD hnD1 hspanD y (K y) c
              (fun z hzy => hGD y z hzy) (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · exact pick_boundA P win usb sreq isArm edge R hR h0 h0a h0reb hwin hb hws hK11 K S m G hm1
          hgap hspan hG hK z t IHw (fun y n _ => hhead y n) (fun c hc => by
            have h1 := disarmA P win usb sreq isArm edge R hR hwin K nD GD hnD1 hspanD z (K z) c
              (fun l hl => hGD z l hl) (fun p hp l ht => IHp p (by omega) l ht)
            have h2 := hSD z
            omega) htm
  exact ⟨fun t y hy hwb => (key (t + 1) t (by omega)).1 y hy hwb,
    fun p z htm => (key (p + 1) p (by omega)).2 z htm⟩

/-- **`wb_closeA` with the disarm count discharged** (piece 1d′). -/
theorem wb_closeA_D (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hhead : ∀ y n, P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true)
    (hK11 : ∀ n, K11At P win (R n).armed (R n).X.x.e)
    (K S m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      K y + 2 + 1 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z, z ≠ y → K y + K z ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (R p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) R p1 n → (R (p1 + n)).ends win z = true →
      (R (p1 + 1)).X.rel z + GD z ≤ (R (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y) :
    ∀ t y, P.live y = true → IsWB y (R t).X.x.e →
      (R t).X.x.e.now ≤ (R t).X.rel y + K y + 2 :=
  (closeA_joint P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb hws hhead hK11 K S m G hm1
    hgap hspan hG hK nD GD hnD1 hspanD hGD hSD).1

end run

end

#print axioms ite_pickO_le
#print axioms cntA_pickO_le
#print axioms pickZ_ends
#print axioms runA_ts_armed
#print axioms pick_boundA
#print axioms pickZ_spaceA
#print axioms disarmA
#print axioms closeA_joint
#print axioms wb_closeA_D

end JLane
