import JLane.K6Rel
/-!
# Step 2c, task 2 (12-15, Lean audit) -- the USB lane's tight bound on K6's armed run

lane_cert prices the USB lane's response `Rr = lat + 2 (+ tail) + xr`: the priority lane is
decided at the first idle cycle after its head lands (`PrioResp.prio_resp`, on plain `run`). On K6
(the model of record) the lane is armed between an ARM's writeback and its edge or timeout, the
dispatcher masks it while armed, an edge rebases it, and a FALLTHROUGH timeout's pick only disarms
it. This file proves the same bound there, in release terms:

* **the window path** (`prio_winA`): from a restart where the lane is released and unarmed, its
  writeback lands within `release + Lf + 4` -- `Lf` its lateness: the dispatcher idles within
  three cycles (`idle3A`), and at an idle cycle where the lane is released, `Lf` past it and
  undecided, its head is valid (`hhv`) so the scheduler names it (`hpri`, the priority contract);
* **the timeout path** (`prio_tmoA`): the first writeback after a timeout pick lands within
  `release + Lf + 5` -- while armed the scheduler names the released lane, which is its timeout
  pick (so the pick comes within two cycles of `release + Lf`), the pick's cycle is idle with no
  decision (`runA_tmo_idle`), and the next idle cycle decides it: lane_cert's `xr = 1`;
* **the step** (`prio_stepAR`): every writeback of the lane within `release + Rr + 2` given
  `lat + 2 ≤ Rr` (`hRr`) and `lat + 3 ≤ Rr` on the first writeback after a timeout (`hRrT`) --
  lane_cert's `Rr = lat + 2 + tail + xr` meets both (`tail ≥ 0`, `xr = 1` on an FT ARM's PC+1);
* **the joint closure for the lane alone** (`prio_joint_K6`): the bound and the lane's head in
  one induction -- the head from the release-term certificate (`K6Rel.head_wait_certR`, lane_cert's
  USB `Rr` / `Z` / `lat`) or the arming window (`head_armed_wait6`). No other lane's bound enters:
  the priority lane's response is its own.

The priority premise `hpri` is the K6 form of `usb_wins`: in an idle cycle where the lane is
released with a valid head, the scheduler names it -- armed (its timeout pick) or not.
-/
namespace JLane

/-- The masked dispatcher keeps an unarmed lane the scheduler names. -/
theorem winA_of_unarmed (win : Engine → Option Lane) (armed : Lane → Bool) (e : Engine)
    (u : Lane) (hw : win e = some u) (ha : armed u = false) : winA win armed e = some u := by
  unfold winA
  rw [hw]
  simp [ha]

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

/-- The dispatcher idles within three cycles, along K6's armed run. -/
theorem idle3A (c : Nat) : ∃ s, c ≤ s ∧ s ≤ c + 2 ∧ (R s).X.x.e.st = .idle := by
  cases hs : (R c).X.x.e.st with
  | idle => exact ⟨c, Nat.le_refl c, by omega, hs⟩
  | wb =>
    refine ⟨c + 1, by omega, by omega, ?_⟩
    exact (runA_st P win usb sreq isArm edge R hR c).1.trans (step_wb_idle P _ _ hs)
  | drive =>
    refine ⟨c + 2, by omega, Nat.le_refl _, ?_⟩
    have h1 : (R (c + 1)).X.x.e.st = .wb :=
      (runA_st P win usb sreq isArm edge R hR c).1.trans (step_drive P _ _ hs).1
    exact (runA_st P win usb sreq isArm edge R hR (c + 1)).1.trans (step_wb_idle P _ _ h1)

/-- A timeout pick decides nothing: the next cycle is idle. -/
theorem runA_tmo_idle (u : Lane) (a : Nat) (ht : (R a).tmo win u = true) :
    (R (a + 1)).X.x.e.st = .idle := by
  have h := ht
  unfold EngBA.tmo at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨harm, _⟩, hst⟩, hw⟩, _⟩ := h
  have hn : winA win (R a).armed (R a).X.x.e = none := by
    unfold winA
    rw [hw]
    simp [harm]
  rw [(runA_st P win usb sreq isArm edge R hR a).1]
  show (dispNext (winA win (R a).armed) (R a).X.x.e).st = .idle
  simp [dispNext, hst, hn]

/-- An unarmed lane with no writeback keeps its release. -/
theorem runA_rel_flat (u : Lane) (s : Nat) : ∀ j,
    (∀ i, i < j → (R (s + i)).armed u = false ∧ ¬IsWB u (R (s + i)).X.x.e) →
    (R (s + j)).X.rel u = (R s).X.rel u
  | 0, _ => rfl
  | j + 1, h => by
    rw [← Nat.add_assoc, (runA_rel_step P win usb sreq isArm edge R hR u (s + j)
      (h j (by omega)).1).2 (h j (by omega)).2]
    exact runA_rel_flat u s j (fun i hi => h i (by omega))

/-- **The priority lane on the window path** (`prio_resp` on K6's armed run): unarmed from the
start, released at it, the lane's writeback lands within `release + Lf + 4`, `Lf` its lateness
(constant off its writebacks). -/
theorem prio_winA (u : Lane) (h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = u))
    (h0rel : (R 0).X.x.e.now ≤ (R 0).X.rel u) (Lf : Nat → Nat) (t : Nat)
    (hwb : IsWB u (R t).X.x.e)
    (hun : ∀ n, n < t → (R n).armed u = false)
    (hLf : ∀ n, n < t → ¬IsWB u (R n).X.x.e → Lf (n + 1) = Lf n)
    (hfree : ∀ w, w + 2 < t → IsWB u (R w).X.x.e → (R w).X.x.e.now < (R t).X.rel u)
    (hpri : ∀ s, s < t → (R s).X.x.e.st = .idle → (R s).X.rel u ≤ (R s).X.x.e.now →
      (R s).X.x.e.headValid u = true → win (R s).X.x.e = some u)
    (hhv : ∀ s, s < t → (R s).X.x.e.st = .idle → WaitE win u (R s) →
      (R s).X.rel u + Lf s ≤ (R s).X.x.e.now → (R s).X.x.e.headValid u = true) :
    (R t).X.x.e.now ≤ (R t).X.rel u + Lf t + 4 := by
  obtain ⟨D, rfl, hdec⟩ := runA_wb_back2 P win usb sreq isArm edge R hR u h0m t hwb
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have hdrive := (runA_dec_wb P win usb sreq isArm edge R hR u D hdec).1
  have t1 := (runA_rel_step P win usb sreq isArm edge R hR u D (hun D (by omega))).2
    (not_wb_of_st u _ (by rw [hidle]; decide))
  have t2 := (runA_rel_step P win usb sreq isArm edge R hR u (D + 1) (hun (D + 1) (by omega))).2
    (not_wb_of_st u _ (by rw [hdrive]; decide))
  have hrel2 : (R (D + 2)).X.rel u = (R D).X.rel u := t2.trans t1
  have hL2 : Lf (D + 2) = Lf D := by
    rw [hLf (D + 1) (by omega) (not_wb_of_st u _ (by rw [hdrive]; decide)),
      hLf D (by omega) (not_wb_of_st u _ (by rw [hidle]; decide))]
  have hnow := runA_now P win usb sreq isArm edge R hR
  rw [hrel2, hnow (D + 2), hL2]
  rw [hrel2] at hfree
  by_cases hfit : (R 0).X.x.e.now + D ≤ (R D).X.rel u + Lf D + 2
  · omega
  · exfalso
    have hr0 := runA_rel_mono2 P win usb sreq isArm edge R hR u 0 D (fun n hn => hun _ (by omega))
    rw [Nat.zero_add] at hr0
    obtain ⟨c0, hc0⟩ : ∃ c0, (R 0).X.x.e.now + c0 = (R D).X.rel u + Lf D :=
      ⟨(R D).X.rel u + Lf D - (R 0).X.x.e.now, by omega⟩
    have noWB : ∀ w, c0 ≤ w → w < D → ¬IsWB u (R w).X.x.e := by
      intro w h1 h2 hw
      have := hfree w (by omega) hw
      have := hnow w
      omega
    obtain ⟨s, hs1, hs2, hsi⟩ := idle3A P win usb sreq isArm edge R hR c0
    have hsD : s + 1 ≤ D := by omega
    have hrs := runA_rel_flat P win usb sreq isArm edge R hR u s (D - s) (fun i hi =>
      ⟨hun _ (by omega), noWB _ (by omega) (by omega)⟩)
    rw [show s + (D - s) = D by omega] at hrs
    have hLs := lam_const Lf s (D - s) (fun j hj => hLf (s + j) (by omega) (noWB _ (by omega)
      (by omega)))
    rw [show s + (D - s) = D by omega] at hLs
    have hns := hnow s
    have hus := hun s (by omega)
    have hd : DecA win u (R s) := by
      by_cases hd : DecA win u (R s)
      · exact hd
      · exfalso
        have hwt : WaitE win u (R s) :=
          ⟨by omega, hd, by simp [EngBA.hit, hus]⟩
        have hv := hhv s (by omega) hsi hwt (by omega)
        have hw := hpri s (by omega) hsi (by omega) hv
        exact hd ⟨hsi, winA_of_unarmed win _ _ u hw hus, hv⟩
    have hw2 := (runA_dec_wb P win usb sreq isArm edge R hR u s hd)
    rcases Nat.lt_or_ge (s + 2) D with hlt | hge
    · exact noWB (s + 2) (by omega) hlt hw2.2
    · rcases (show D = s + 1 ∨ D = s + 2 by omega) with h | h
      · rw [h, hw2.1] at hidle; cases hidle
      · rw [h, hw2.2.1] at hidle; cases hidle

/-- **The priority lane across a timeout** (lane_cert's `xr = 1`): armed from the start through
the pick `f`, timed out at `f`, unarmed after, `t` its first writeback after the pick: it lands
within `release + Lf + 5`. While armed the scheduler names the released lane (its timeout pick),
so the pick is within two cycles of `release + Lf`; the pick's next cycle is idle. -/
theorem prio_tmoA (u : Lane) (h0s : (R 0).X.x.e.st = .idle)
    (h0rel : (R 0).X.x.e.now ≤ (R 0).X.rel u) (Lf : Nat → Nat) (f t : Nat)
    (hwb : IsWB u (R t).X.x.e)
    (harm : ∀ n, n ≤ f → (R n).armed u = true)
    (hq : ∀ n, n < f → (R n).hit u = false ∧ (R n).tmo win u = false)
    (htm : (R f).tmo win u = true)
    (hun : ∀ n, f < n → n < t → (R n).armed u = false)
    (hnoW : ∀ j, f < j → j < t → ¬IsWB u (R j).X.x.e)
    (hLf : ∀ n, n < t → (R n).hit u = false → ¬IsWB u (R n).X.x.e → Lf (n + 1) = Lf n)
    (hpri : ∀ s, s < t → (R s).X.x.e.st = .idle → (R s).X.rel u ≤ (R s).X.x.e.now →
      (R s).X.x.e.headValid u = true → win (R s).X.x.e = some u)
    (hhv : ∀ s, s < t → (R s).X.x.e.st = .idle → WaitE win u (R s) →
      ((R s).armed u = true ∨ (R s).X.rel u + Lf s ≤ (R s).X.x.e.now) →
      (R s).X.x.e.headValid u = true) :
    (R t).X.x.e.now ≤ (R t).X.rel u + Lf t + 5 := by
  have hnow := runA_now P win usb sreq isArm edge R hR
  have hft : f < t := by
    rcases Nat.lt_or_ge f t with h | h
    · exact h
    · exfalso
      have := runA_armed_wb P win usb sreq isArm edge R hR h0s u t hwb
      rw [harm t h] at this
      cases this
  have hhit : ∀ m, m < t → (R m).hit u = false := by
    intro m hm
    rcases Nat.lt_trichotomy m f with h | h | h
    · exact (hq m h).1
    · rw [h]
      have hA := htm
      unfold EngBA.tmo at hA
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hA
      exact hA.2
    · simp [EngBA.hit, hun m h hm]
  have hnw : ∀ m, m < t → ¬IsWB u (R m).X.x.e := by
    intro m hm hw
    rcases Nat.lt_or_ge f m with h | h
    · exact hnoW m h hm hw
    · have := runA_armed_wb P win usb sreq isArm edge R hR h0s u m hw
      rw [harm m h] at this
      cases this
  -- the release and the lateness are flat over [0, t]
  have hflat : ∀ n, n ≤ t → (R n).X.rel u = (R 0).X.rel u ∧ Lf n = Lf 0 := by
    intro n
    induction n with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      refine ⟨?_, by rw [hLf n (by omega) (hhit n (by omega)) (hnw n (by omega)), ih2]⟩
      rcases Nat.lt_trichotomy n f with h | h | h
      · have he : (R n).ends win u = false := by
          unfold EngBA.ends; rw [(hq n h).1, (hq n h).2]; rfl
        rw [(runA_rel_step_q P win usb sreq isArm edge R hR u n (hq n h).2 he).2
          (hnw n (by omega)), ih1]
      · rw [h] at ih1 ⊢
        rw [runA_rel_tmo P win usb sreq isArm edge R hR u f htm, ih1]
      · rw [(runA_rel_step P win usb sreq isArm edge R hR u n (hun n h (by omega))).2
          (hnw n (by omega)), ih1]
  obtain ⟨hrt, hLt⟩ := hflat t (Nat.le_refl t)
  rw [hrt, hLt]
  obtain ⟨D, rfl, hdec⟩ := runA_wb_back2 P win usb sreq isArm edge R hR u (fun h => h.1 h0s) t hwb
  have hDf : f < D := by
    rcases Nat.lt_or_ge f D with h | h
    · exact h
    · exfalso
      have h1 := winA_unarmed win (R D).armed (R D).X.x.e u hdec.2.1
      rw [harm D h] at h1
      cases h1
  rw [hnow (D + 2)]
  by_cases hfit : (R 0).X.x.e.now + D ≤ (R 0).X.rel u + Lf 0 + 3
  · omega
  · exfalso
    obtain ⟨c0, hc0⟩ : ∃ c0, (R 0).X.x.e.now + c0 = (R 0).X.rel u + Lf 0 :=
      ⟨(R 0).X.rel u + Lf 0 - (R 0).X.x.e.now, by omega⟩
    -- the pick is within two cycles of release + lateness
    have hfc : f ≤ c0 + 2 := by
      obtain ⟨s, hs1, hs2, hsi⟩ := idle3A P win usb sreq isArm edge R hR c0
      rcases Nat.lt_or_ge s f with hsf | hsf
      · exfalso
        have has := harm s (by omega)
        obtain ⟨hrs, hLs⟩ := hflat s (by omega)
        have hns := hnow s
        have hnd : ¬DecA win u (R s) := fun hd => by
          have := winA_unarmed win _ _ u hd.2.1
          rw [has] at this
          cases this
        have hwt : WaitE win u (R s) := ⟨by omega, hnd, (hq s hsf).1⟩
        have hv := hhv s (by omega) hsi hwt (Or.inl has)
        have hw := hpri s (by omega) hsi (by omega) hv
        have hts : (R s).X.x.e.ts u ≤ (R s).X.x.e.now := by
          have := EngBK.ts_le_rel (R s).X u
          omega
        have htmo : (R s).tmo win u = true := by
          unfold EngBA.tmo
          simp [has, hts, hsi, hw, (hq s hsf).1]
        rw [(hq s hsf).2] at htmo
        cases htmo
      · exact Nat.le_trans hsf hs2
    -- an idle cycle s after the pick, at or past release + lateness, before D
    obtain ⟨s, hfs, hcs, hs3, hsi⟩ : ∃ s, f < s ∧ c0 ≤ s ∧ s ≤ c0 + 3 ∧
        (R s).X.x.e.st = .idle := by
      rcases Nat.lt_or_ge (f + 1) c0 with h | h
      · obtain ⟨s, hs1, hs2, hsi⟩ := idle3A P win usb sreq isArm edge R hR c0
        exact ⟨s, by omega, hs1, by omega, hsi⟩
      · exact ⟨f + 1, by omega, h, by omega,
          runA_tmo_idle P win usb sreq isArm edge R hR u f htm⟩
    have hsD : s + 1 ≤ D := by omega
    obtain ⟨hrs, hLs⟩ := hflat s (by omega)
    have hns := hnow s
    have hus := hun s hfs (by omega)
    have hd : DecA win u (R s) := by
      by_cases hd : DecA win u (R s)
      · exact hd
      · exfalso
        have hwt : WaitE win u (R s) := ⟨by omega, hd, by simp [EngBA.hit, hus]⟩
        have hv := hhv s (by omega) hsi hwt (Or.inr (by omega))
        have hw := hpri s (by omega) hsi (by omega) hv
        exact hd ⟨hsi, winA_of_unarmed win _ _ u hw hus, hv⟩
    exact hnoW (s + 2) (by omega) (by omega)
      (runA_dec_wb P win usb sreq isArm edge R hR u s hd).2

/-- **The priority lane's step on K6's armed run**: every writeback of `u` lands within
`release + Rr + 2`, given `lat + 2 ≤ Rr` (`hRr`, the window path) and `lat + 3 ≤ Rr` on the
first writeback after a timeout pick (`hRrT`), the gap on the release (`hgap`, for `hfree`), the
bounds on `u`'s earlier writebacks (`IH`), the priority contract (`hpri`) and `u`'s head while it
waits (`hheadU`, before `t`). -/
theorem prio_stepAR (h0 : (R 0).X.x.e.st = .idle) (u : Lane)
    (h0rel : (R 0).X.x.e.now ≤ (R 0).X.rel u) (h0a : (R 0).armed u = false)
    (lat Rr : Nat → Nat)
    (hlat : ∀ n, (R n).hit u = false → ¬IsWB u (R n).X.x.e → lat (n + 1) = lat n)
    (hRr : ∀ t, IsWB u (R t).X.x.e → lat t + 2 ≤ Rr t)
    (hRrT : ∀ f t, (R f).tmo win u = true → f < t → IsWB u (R t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB u (R j).X.x.e) → lat t + 3 ≤ Rr t)
    (hgap : ∀ x, IsWB u (R x).X.x.e →
      Rr x + 3 + (if (R x).X.reb u = true then 1 else 0) ≤ P.dly u + P.ext (R x).X.x.e.now u ∨
      ((R x).arms P isArm u = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit u = false) → (R j).tmo win u = false))
    (t : Nat) (IH : ∀ t', t' < t → IsWB u (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel u + Rr t' + 2)
    (hpri : ∀ s, s < t → (R s).X.x.e.st = .idle → (R s).X.rel u ≤ (R s).X.x.e.now →
      (R s).X.x.e.headValid u = true → win (R s).X.x.e = some u)
    (hheadU : ∀ n, n < t → (R n).X.x.e.st = .idle → WaitE win u (R n) →
      ((R n).armed u = true ∨ (R n).X.rel u + lat n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid u = true)
    (hwb : IsWB u (R t).X.x.e) :
    (R t).X.x.e.now ≤ (R t).X.rel u + Rr t + 2 := by
  have h0m : ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = u) := fun h => h.1 h0
  have hKt := hRr t hwb
  have hrelG := hrelAL_of_gap P win usb sreq isArm edge R hR u (fun w => Rr w + 2) (fun x hx => by
      rcases hgap x hx with h | h
      · left; dsimp only; omega
      · right; exact h)
  have hfreeG := hfree_runAL P win usb sreq isArm edge R hR u (fun w => Rr w + 2) t hwb hrelG
    (fun w hw hwbw => by have := IH w hw hwbw; dsimp only; omega)
  -- the window path from a restart `a + 1`
  have hwin_from : ∀ a, a < t → ¬((R (a + 1)).X.x.e.st ≠ .idle ∧ (R (a + 1)).X.x.e.cur = u) →
      (R (a + 1)).X.x.e.now ≤ (R (a + 1)).X.rel u →
      (∀ n, a < n → n < t → (R n).armed u = false) →
      (R t).X.x.e.now ≤ (R t).X.rel u + lat t + 4 := by
    intro a hat hst h0r hafter
    obtain ⟨t', rfl⟩ : ∃ t', t = a + 1 + t' := ⟨t - (a + 1), by omega⟩
    have hbd := prio_winA P win usb sreq isArm edge (fun n => R (a + 1 + n))
      (isRunA_shift P win usb sreq isArm edge R hR (a + 1)) u hst h0r
      (fun n => lat (a + 1 + n)) t' hwb
      (fun n hn => hafter (a + 1 + n) (by omega) (by omega))
      (fun n hn hw => by
        show lat (a + 1 + (n + 1)) = lat (a + 1 + n)
        rw [show a + 1 + (n + 1) = a + 1 + n + 1 by omega]
        exact hlat _ (by simp [EngBA.hit, hafter (a + 1 + n) (by omega) (by omega)]) hw)
      (fun w hw hx => hfreeG (a + 1 + w) (by omega) hx)
      (fun s hs => hpri (a + 1 + s) (by omega))
      (fun s hs hi hw hl => hheadU (a + 1 + s) (by omega) hi hw (Or.inr hl))
    try dsimp only at hbd
    exact hbd
  obtain ⟨D, hD2, hdec⟩ := runA_wb_back2 P win usb sreq isArm edge R hR u h0m t hwb
  have haD : (R D).armed u = false := winA_unarmed win _ _ u hdec.2.1
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have haD1 : (R (D + 1)).armed u = false :=
    runA_armed_succ_false P win usb sreq isArm edge R hR u D haD
      (arms_false_of_st P isArm _ u (by rw [hidle]; decide))
  rcases last_armedA R u t with hnone | ⟨a, hat, haa, hafter⟩
  · -- no arming before t: from the start
    have hbd := prio_winA P win usb sreq isArm edge R hR u h0m h0rel lat t hwb hnone
      (fun n hn hw => hlat n (by simp [EngBA.hit, hnone n hn]) hw) hfreeG hpri
      (fun s hs hi hw hl => hheadU s hs hi hw (Or.inr hl))
    omega
  · have haD' : a < D := by
      rcases Nat.lt_or_ge a D with h | h
      · exact h
      · exfalso
        rcases (show a = D ∨ a = D + 1 by omega) with rfl | rfl
        · rw [haD] at haa; cases haa
        · rw [haD1] at haa; cases haa
    have ha1 : (R (a + 1)).armed u = false := hafter (a + 1) (by omega) (by omega)
    have hend : (R a).ends win u = true := by
      cases he : (R a).ends win u with
      | true => rfl
      | false =>
        exfalso
        have h1 := ha1
        rw [runA_armed_succ P win usb sreq isArm edge R hR, he, haa] at h1
        cases hm : (R a).arms P isArm u <;> simp [hm] at h1
    cases hh : (R a).hit u with
    | true =>
      have h0r : (R (a + 1)).X.x.e.now ≤ (R (a + 1)).X.rel u := by
        have := runA_rel_hit P win usb sreq isArm edge R hR u a hh
        have := runA_now P win usb sreq isArm edge R hR (a + 1)
        have := runA_now P win usb sreq isArm edge R hR a
        omega
      have hbd := hwin_from a (by omega) (runA_notmid P win usb sreq isArm edge R hR h0 u a haa)
        h0r (fun n h1 h2 => hafter n h1 h2)
      omega
    | false =>
      have htm : (R a).tmo win u = true := by
        unfold EngBA.ends at hend
        rw [hh] at hend
        simpa using hend
      rcases Nat.eq_zero_or_pos
          (cntA (fun A => decide (IsWB u A.X.x.e)) R (a + 1) (t - (a + 1))) with hz | hpos
      rotate_left
      · -- a writeback since the timeout: the window path restarts after it
        obtain ⟨s, hs, _, hqs⟩ := cntA_reach (fun A => decide (IsWB u A.X.x.e)) R (a + 1)
          (t - (a + 1)) 0 hpos
        have hww : IsWB u (R (a + 1 + s)).X.x.e := of_decide_eq_true hqs
        generalize hw : a + 1 + s = w at hww
        have haw : a < w := by omega
        have hwt : w < t := by omega
        have hst : (R (w + 1)).X.x.e.st = .idle :=
          (runA_st P win usb sreq isArm edge R hR w).1.trans (stA_wb_idle P _ _ hww.1)
        have h0r : (R (w + 1)).X.x.e.now ≤ (R (w + 1)).X.rel u := by
          have h1 := hrelG w t hwt hww hwb
            (fun j h1 h2 => by simp [EngBA.hit, hafter j (by omega) h2])
            (by have := IH w hwt hww; dsimp only; omega)
          have := runA_now P win usb sreq isArm edge R hR (w + 1)
          have := runA_now P win usb sreq isArm edge R hR w
          omega
        have hbd := hwin_from w hwt (fun h => h.1 hst) h0r (fun n h1 h2 => hafter n (by omega) h2)
        omega
      · -- the first writeback after the timeout: from the cycle after the arming writeback
        have hnoW : ∀ j, a < j → j < t → ¬IsWB u (R j).X.x.e := fun j h1 h2 hj => by
          have := cntA_pos_at (fun A => decide (IsWB u A.X.x.e)) R (a + 1) (j - (a + 1))
            (t - (a + 1)) (by omega) (by
              rw [show a + 1 + (j - (a + 1)) = j by omega]
              exact decide_eq_true hj)
          omega
        have hT := hRrT a t htm hat hwb hnoW
        obtain ⟨b, hba, hbu, hbarm⟩ := last_unarmedA R u h0a a haa
        have hab : (R b).arms P isArm u = true := by
          have h1 := hbarm (b + 1) (by omega) (by omega)
          rw [runA_armed_succ P win usb sreq isArm edge R hR, hbu] at h1
          cases hm : (R b).arms P isArm u with
          | true => rfl
          | false =>
            exfalso
            rw [hm] at h1
            cases he : (R b).ends win u <;> simp [he] at h1
        have hwbb : IsWB u (R b).X.x.e := arms_wbA P isArm _ u hab
        obtain ⟨f, rfl⟩ : ∃ f, a = b + 1 + f := ⟨a - (b + 1), by omega⟩
        obtain ⟨t', rfl⟩ : ∃ t', t = b + 1 + t' := ⟨t - (b + 1), by omega⟩
        have hq' : ∀ n, n < f → (R (b + 1 + n)).hit u = false ∧
            (R (b + 1 + n)).tmo win u = false := fun n hn =>
          runA_ends_false P win usb sreq isArm edge R hR u (b + 1 + n)
            (hbarm (b + 1 + n + 1) (by omega) (by omega))
        have h0s : (R (b + 1)).X.x.e.st = .idle :=
          (runA_st P win usb sreq isArm edge R hR b).1.trans (stA_wb_idle P _ _ hwbb.1)
        have h0r : (R (b + 1)).X.x.e.now ≤ (R (b + 1)).X.rel u := by
          have hIb := IH b (by omega) hwbb
          have ht0 := tmo_of_wb win (R b) u hwbb.1
          have he0 := (unarmed_ends win (R b) u hbu).2
          obtain ⟨ftw, pet, k, h⟩ := hR b
          have hw := stepBT6_rel_wb P win usb sreq isArm edge ftw pet k (R b) u hwbb ht0 he0
          rw [← h] at hw
          have hr := rel_eq (R b).X u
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
        have hbd := prio_tmoA P win usb sreq isArm edge (fun n => R (b + 1 + n))
          (isRunA_shift P win usb sreq isArm edge R hR (b + 1)) u h0s h0r
          (fun n => lat (b + 1 + n)) f t' hwb
          (fun n hn => hbarm (b + 1 + n) (by omega) (by omega))
          hq' htm
          (fun n h1 h2 => hafter (b + 1 + n) (by omega) (by omega))
          (fun j h1 h2 => hnoW (b + 1 + j) (by omega) (by omega))
          (fun n hn hh' hw => by
            show lat (b + 1 + (n + 1)) = lat (b + 1 + n)
            rw [show b + 1 + (n + 1) = b + 1 + n + 1 by omega]
            exact hlat _ hh' hw)
          (fun s hs => hpri (b + 1 + s) (by omega))
          (fun s hs hi hw hl => hheadU (b + 1 + s) (by omega) hi hw hl)
        try dsimp only at hbd
        omega

end run

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **The priority lane's bound and head together, on K6's armed run** (task 2): every
writeback of the priority lane `u` within `release + Rr + 2`, and `u` waiting in an idle cycle --
armed, or at least `lat` past its release -- holding a valid head, in one strong induction over
time. `Rr` is lane_cert's USB response (`lat + 2 + tail + xr`: `hRr`, `hRrT`); the head comes from
the release-term certificate with lane_cert's USB `Rr` / `Z` / `lat` (`hC0`, `hCf`) or the arming
window (`hwinA`). The priority contract `hpri` is the only scheduler premise; no other lane's
bound enters. -/
theorem prio_joint_K6 (h0 : (𝓡 0).X.x.e.st = .idle) (u : Lane) (hu : P.live u = true)
    (h0rel : (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel u) (h0a : ∀ l, (𝓡 0).armed l = false)
    (hb : BPrimeWin win)
    (hpri : ∀ s, (𝓡 s).X.x.e.st = .idle → (𝓡 s).X.rel u ≤ (𝓡 s).X.x.e.now →
      (𝓡 s).X.x.e.headValid u = true → win (𝓡 s).X.x.e = some u)
    (lat Rr : Nat → Nat)
    (hlat : ∀ n, ¬IsRet P u (𝓡 n).X.base.e → (𝓡 n).hit u = false → lat (n + 1) = lat n)
    (hRr : ∀ t, IsWB u (𝓡 t).X.x.e → lat t + 2 ≤ Rr t)
    (hRrT : ∀ f t, (𝓡 f).tmo win u = true → f < t → IsWB u (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB u (𝓡 j).X.x.e) → lat t + 3 ≤ Rr t)
    (hgap : ∀ x, IsWB u (𝓡 x).X.x.e →
      Rr x + 3 + (if (𝓡 x).X.reb u = true then 1 else 0) ≤ P.dly u + P.ext (𝓡 x).X.x.e.now u ∨
      ((𝓡 x).arms P isArm u = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit u = false) → (𝓡 j).tmo win u = false))
    (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan) (hk0 : A0.X.pkill = false)
    (hW : ∀ j, Wf6 (𝓡 j).X)
    (hT : ∀ j, TagProv P win usb sreq u (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
      (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ j, ftwt (𝓡 j).X.x.e.now u = true → (𝓡 j).arms P isArm u = true)
    (hedge : ∀ f, (𝓡 f).ends win u = true →
      (𝓡 f).X.base.hasEdge u (kt (𝓡 f).X.x.e.now u) = true)
    (hn0 : A0.X.x.e.headValid u = false → A0.X.sedge u (!A0.X.x.e.sel u) = false)
    (hH0 : A0.X.base.held u = 1 ∨ A0.X.base.held u = 2)
    (Bc : Nat) (Zc : Nat → Nat)
    (hC0 : ∀ t, (∀ j, j < t → (𝓡 j).ends win u = false ∧ ftwt (𝓡 j).X.x.e.now u = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq u (fun n => (𝓡 (0 + n)).X.base) t Bc
        Rr Zc (fun n => lat (n + 1)) (fun n => rbitA (𝓡 n) u))
    (hCf : ∀ t f, f + 3 ≤ t → (𝓡 f).ends win u = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win u = false ∧ ftwt (𝓡 j).X.x.e.now u = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq u (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) Bc (fun n => Rr (f + 3 + n)) (fun n => Zc (f + 3 + n))
        (fun n => lat (f + 3 + n + 1)) (fun n => rbitA (𝓡 (f + 3 + n)) u))
    (hwinA : ∀ x t, x < t → (𝓡 x).arms P isArm u = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed u = true) → (𝓡 t).X.rel u ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid u = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt u (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel u - (𝓡 (x + 1)).X.x.e.now)) :
    (∀ t, IsWB u (𝓡 t).X.x.e → (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel u + Rr t + 2) ∧
    (∀ n, (𝓡 n).X.x.e.st = .idle → WaitE win u (𝓡 n) →
      ((𝓡 n).armed u = true ∨ (𝓡 n).X.rel u + lat n ≤ (𝓡 n).X.x.e.now) →
      (𝓡 n).X.x.e.headValid u = true) := by
  have hRR : IsRunBT6 P win usb sreq isArm edge (fun n => 𝓡 n) :=
    isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0
  have hlatw : ∀ n, (𝓡 n).hit u = false → ¬IsWB u (𝓡 n).X.x.e → lat (n + 1) = lat n :=
    fun n hh hw => hlat n (fun hr => hw (by
      have h := isWB_of_ret P u _ hr
      rwa [base_e] at h)) hh
  have key : ∀ N t, t < N →
      (IsWB u (𝓡 t).X.x.e → (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel u + Rr t + 2) ∧
      ((𝓡 t).X.x.e.st = .idle → WaitE win u (𝓡 t) →
        ((𝓡 t).armed u = true ∨ (𝓡 t).X.rel u + lat t ≤ (𝓡 t).X.x.e.now) →
        (𝓡 t).X.x.e.headValid u = true) := by
    intro N
    induction N with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
    | succ N ih =>
      intro t ht
      rcases Nat.lt_or_ge t N with htn | htn
      · exact ih t htn
      have IHw : ∀ t', t' < t → IsWB u (𝓡 t').X.x.e →
          (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel u + Rr t' + 2 := fun t' h' => (ih t' (by omega)).1
      have IHh : ∀ n, n < t → (𝓡 n).X.x.e.st = .idle → WaitE win u (𝓡 n) →
          ((𝓡 n).armed u = true ∨ (𝓡 n).X.rel u + lat n ≤ (𝓡 n).X.x.e.now) →
          (𝓡 n).X.x.e.headValid u = true := fun n hn => (ih n (by omega)).2
      refine ⟨fun hwb => ?_, fun _ hwt hl => ?_⟩
      · exact prio_stepAR P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 u h0rel (h0a u) lat Rr
          hlatw hRr hRrT hgap t IHw (fun s _ => hpri s) IHh hwb
      · cases ha : (𝓡 t).armed u with
        | true =>
          exact head_armed_wait6 P win usb sreq isArm edge ftwt pett kt A0 hb h0a hW u hu
            hwinA t ha hwt
        | false =>
          have hlate : (𝓡 t).X.rel u + lat t ≤ (𝓡 t).X.x.e.now := by
            rcases hl with h | h
            · rw [ha] at h; cases h
            · exact h
          exact head_wait_certR P win usb sreq isArm edge ftwt pett kt A0 hok h0p hk0 h0a hW u hu
            Bc Rr Zc lat hlat hT hft hedge hn0 hH0 hC0 hCf t IHw ha hlate
  exact ⟨fun t hwb => (key (t + 1) t (by omega)).1 hwb,
    fun n hst hwt hl => (key (n + 1) n (by omega)).2 hst hwt hl⟩

/-- **The USB lane's certified figure on K6's armed run**: every writeback of the priority lane
lands within `release + Rr + 2`, `Rr` lane_cert's USB response (`lat + 2 + tail + xr`).
`prio_joint_K6`'s premises. -/
theorem wb_prio_K6 (h0 : (𝓡 0).X.x.e.st = .idle) (u : Lane) (hu : P.live u = true)
    (h0rel : (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel u) (h0a : ∀ l, (𝓡 0).armed l = false)
    (hb : BPrimeWin win)
    (hpri : ∀ s, (𝓡 s).X.x.e.st = .idle → (𝓡 s).X.rel u ≤ (𝓡 s).X.x.e.now →
      (𝓡 s).X.x.e.headValid u = true → win (𝓡 s).X.x.e = some u)
    (lat Rr : Nat → Nat)
    (hlat : ∀ n, ¬IsRet P u (𝓡 n).X.base.e → (𝓡 n).hit u = false → lat (n + 1) = lat n)
    (hRr : ∀ t, IsWB u (𝓡 t).X.x.e → lat t + 2 ≤ Rr t)
    (hRrT : ∀ f t, (𝓡 f).tmo win u = true → f < t → IsWB u (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB u (𝓡 j).X.x.e) → lat t + 3 ≤ Rr t)
    (hgap : ∀ x, IsWB u (𝓡 x).X.x.e →
      Rr x + 3 + (if (𝓡 x).X.reb u = true then 1 else 0) ≤ P.dly u + P.ext (𝓡 x).X.x.e.now u ∨
      ((𝓡 x).arms P isArm u = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit u = false) → (𝓡 j).tmo win u = false))
    (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan) (hk0 : A0.X.pkill = false)
    (hW : ∀ j, Wf6 (𝓡 j).X)
    (hT : ∀ j, TagProv P win usb sreq u (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
      (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ j, ftwt (𝓡 j).X.x.e.now u = true → (𝓡 j).arms P isArm u = true)
    (hedge : ∀ f, (𝓡 f).ends win u = true →
      (𝓡 f).X.base.hasEdge u (kt (𝓡 f).X.x.e.now u) = true)
    (hn0 : A0.X.x.e.headValid u = false → A0.X.sedge u (!A0.X.x.e.sel u) = false)
    (hH0 : A0.X.base.held u = 1 ∨ A0.X.base.held u = 2)
    (Bc : Nat) (Zc : Nat → Nat)
    (hC0 : ∀ t, (∀ j, j < t → (𝓡 j).ends win u = false ∧ ftwt (𝓡 j).X.x.e.now u = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq u (fun n => (𝓡 (0 + n)).X.base) t Bc
        Rr Zc (fun n => lat (n + 1)) (fun n => rbitA (𝓡 n) u))
    (hCf : ∀ t f, f + 3 ≤ t → (𝓡 f).ends win u = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win u = false ∧ ftwt (𝓡 j).X.x.e.now u = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq u (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) Bc (fun n => Rr (f + 3 + n)) (fun n => Zc (f + 3 + n))
        (fun n => lat (f + 3 + n + 1)) (fun n => rbitA (𝓡 (f + 3 + n)) u))
    (hwinA : ∀ x t, x < t → (𝓡 x).arms P isArm u = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed u = true) → (𝓡 t).X.rel u ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid u = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt u (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel u - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ t, IsWB u (𝓡 t).X.x.e → (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel u + Rr t + 2 :=
  (prio_joint_K6 P win usb sreq isArm edge ftwt pett kt A0 h0 u hu h0rel h0a hb hpri lat Rr hlat hRr hRrT hgap hok h0p hk0
      hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).1

/-- **The priority lane's head on K6's armed run** (`prio_joint_K6`'s second half). -/
theorem head_prio_K6 (h0 : (𝓡 0).X.x.e.st = .idle) (u : Lane) (hu : P.live u = true)
    (h0rel : (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel u) (h0a : ∀ l, (𝓡 0).armed l = false)
    (hb : BPrimeWin win)
    (hpri : ∀ s, (𝓡 s).X.x.e.st = .idle → (𝓡 s).X.rel u ≤ (𝓡 s).X.x.e.now →
      (𝓡 s).X.x.e.headValid u = true → win (𝓡 s).X.x.e = some u)
    (lat Rr : Nat → Nat)
    (hlat : ∀ n, ¬IsRet P u (𝓡 n).X.base.e → (𝓡 n).hit u = false → lat (n + 1) = lat n)
    (hRr : ∀ t, IsWB u (𝓡 t).X.x.e → lat t + 2 ≤ Rr t)
    (hRrT : ∀ f t, (𝓡 f).tmo win u = true → f < t → IsWB u (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB u (𝓡 j).X.x.e) → lat t + 3 ≤ Rr t)
    (hgap : ∀ x, IsWB u (𝓡 x).X.x.e →
      Rr x + 3 + (if (𝓡 x).X.reb u = true then 1 else 0) ≤ P.dly u + P.ext (𝓡 x).X.x.e.now u ∨
      ((𝓡 x).arms P isArm u = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit u = false) → (𝓡 j).tmo win u = false))
    (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan) (hk0 : A0.X.pkill = false)
    (hW : ∀ j, Wf6 (𝓡 j).X)
    (hT : ∀ j, TagProv P win usb sreq u (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
      (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ j, ftwt (𝓡 j).X.x.e.now u = true → (𝓡 j).arms P isArm u = true)
    (hedge : ∀ f, (𝓡 f).ends win u = true →
      (𝓡 f).X.base.hasEdge u (kt (𝓡 f).X.x.e.now u) = true)
    (hn0 : A0.X.x.e.headValid u = false → A0.X.sedge u (!A0.X.x.e.sel u) = false)
    (hH0 : A0.X.base.held u = 1 ∨ A0.X.base.held u = 2)
    (Bc : Nat) (Zc : Nat → Nat)
    (hC0 : ∀ t, (∀ j, j < t → (𝓡 j).ends win u = false ∧ ftwt (𝓡 j).X.x.e.now u = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq u (fun n => (𝓡 (0 + n)).X.base) t Bc
        Rr Zc (fun n => lat (n + 1)) (fun n => rbitA (𝓡 n) u))
    (hCf : ∀ t f, f + 3 ≤ t → (𝓡 f).ends win u = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win u = false ∧ ftwt (𝓡 j).X.x.e.now u = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq u (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) Bc (fun n => Rr (f + 3 + n)) (fun n => Zc (f + 3 + n))
        (fun n => lat (f + 3 + n + 1)) (fun n => rbitA (𝓡 (f + 3 + n)) u))
    (hwinA : ∀ x t, x < t → (𝓡 x).arms P isArm u = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed u = true) → (𝓡 t).X.rel u ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid u = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt u (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel u - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ n, (𝓡 n).X.x.e.st = .idle → WaitE win u (𝓡 n) →
      ((𝓡 n).armed u = true ∨ (𝓡 n).X.rel u + lat n ≤ (𝓡 n).X.x.e.now) →
      (𝓡 n).X.x.e.headValid u = true :=
  (prio_joint_K6 P win usb sreq isArm edge ftwt pett kt A0 h0 u hu h0rel h0a hb hpri lat Rr hlat hRr hRrT hgap hok h0p hk0
      hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).2

end

#print axioms winA_of_unarmed
#print axioms idle3A
#print axioms runA_tmo_idle
#print axioms runA_rel_flat
#print axioms prio_winA
#print axioms prio_tmoA
#print axioms prio_stepAR
#print axioms prio_joint_K6
#print axioms wb_prio_K6
#print axioms head_prio_K6

end JLane
