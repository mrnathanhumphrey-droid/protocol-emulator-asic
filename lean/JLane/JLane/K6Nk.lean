import JLane.K6Usb
/-!
# Step 2e (12-15, Lean audit) -- every K6 closure without K11

The K6 closures (`K6Close`, `K6Disarm`, `K6HR`, `K6HeadClose`, `K6Late`, `K6Rel`) take
`hK11 : ∀ n, K11At P win (R n).armed (R n).X.x.e` -- the scheduler never names an ARMED lane while
an unarmed lane is ready -- at EVERY cycle. That is stronger than what the RTL gives:
`ArmT.K11At_unless_ending` holds except at cycles where an arming ends (a timeout pick names the
armed lane while others may be ready), and with a priority lane it contradicts the priority
outright (`K6Usb.k11_prio_unsat`).

K11 has one use in every engine: `noDec_pickO`, which places an undecided idle cycle where `y`
waits among the other lanes' picks WHILE `y` IS ARMED (`pickO`). `K6Usb.noDec_pickOU` drops "`y`
armed" and needs no K11, and the disarm count bounds the larger count with the same `S`
(`K6Usb.disarmAU`, the premises of `disarmA`). Each theorem here is its original with K11 dropped,
`noDec_pickO` / `pickO` / `disarmA` replaced by `noDec_pickOU` / `pickOU` / `disarmAU`, and every
other premise unchanged -- except where the disarm count is itself a premise (`wb_closeA_nk`'s `hD`,
the step lemmas' `hDt` / `hDp`): there it is asked of `pickOU`, the other lanes' picks while `y`
waits, armed or not (the closures with the count discharged, `closeA_joint_nk` and after, prove it
from the same `hspanD` / `hGD` / `hSD` as before). K6Rel's step lemmas are `K6Usb.wb_stepAU` /
`pick_boundAU` with the per-lane premises read off the all-lane ones.

Satisfiability: the scheduler premises left (`hwin`, (b′) `hb`, `hws : NamesReadyValid`) are met
together by `SchedSat.winSat` (`sched_contract_sat`).
-/

namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

/-- `K6Close.wb_stepA` with no K11: the disarm count `hDt` is of `pickOU` (other lanes'
picks while `y` waits, armed or not), so `noDec_pickOU` needs no K11. -/
theorem wb_stepA_nk (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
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
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + K z + 2)
    (hhead : ∀ y n, n < t → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true)
    (y : Lane) (hy : P.live y = true) (hwb : IsWB y (R t).X.x.e)
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickOU win y) R c (K y) ≤ S y) :
    (R t).X.x.e.now ≤ (R t).X.rel y + K y + 2 := by
  have h0m : ∀ y, ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y) := fun _ h => h.1 h0
  -- hfree (1c)
  have hfreeG := hfree_runA P win usb sreq isArm edge R hR y (K y + 2) t hwb
    (hrelA_of_gap P win usb sreq isArm edge R hR y (K y + 2) (hgap y))
    (fun w hw hwbw => IH w hw y hy hwbw)
  -- hM by the span rule
  have hMG : ∀ c, c + K y + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y)
        ≤ m L0 + m L1 + m L2 + m L3 + m L4 - m y := by
    intro c hc
    have hz : ∀ z, z ≠ y → cntA (fun A => decide (DecA win z A)) R c (K y) ≤ m z :=
      fun z hzy => dec_spanA P win usb sreq isArm edge R hR hwin h0reb K m G hm1 hspan y z
        (hG y z hzy) c t (by omega) IH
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
  -- hS: other lanes' picks while y is armed (hD); none while y is unarmed
  have hSG : ∀ c, c + K y + 2 ≤ t → (∀ i, i < K y → WaitE win y (R (c + i))) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c (K y) ≤ S y := by
    intro c hc hw
    have h1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y)
      (pickOU win y) R c (K y)
      (fun s hs hq => noDec_pickOU P win y (R (c + s)) hy (hw s hs) hws
        (fun hst => hhead y (c + s) (by omega) hy hst (hw s hs)) hb hq)
    have h2 := hDt c hc
    omega
  have hSA : ∀ c, c + K y + 2 ≤ t → (∀ i, i < K y → WaitA win y (R (c + i))) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e) R c (K y) ≤ S y := by
    intro c hc hw
    have hwe : ∀ i, i < K y → WaitE win y (R (c + i)) := by
      intro i hi
      obtain ⟨ha, hr, hd⟩ := hw i hi
      exact ⟨hr, hd, by simp [EngBA.hit, ha]⟩
    have h1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e)
      (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c (K y)
      (fun s hs hq => by
        have ht := (unarmed_ends win (R (c + s)) y (hw s hs).1).1
        show (noDecB (winA win (R (c + s)).armed) (R (c + s)).X.x.e
          && !(R (c + s)).tmo win y) = true
        rw [ht]
        simpa using hq)
    have h2 := hSG c hc hwe
    omega
  -- the decision two cycles back
  obtain ⟨D, hD2, hdec⟩ := runA_wb_back2 P win usb sreq isArm edge R hR y (h0m y) t hwb
  have haD : (R D).armed y = false := winA_unarmed win _ _ y hdec.2.1
  have hidle : (R D).X.x.e.st = .idle := hdec.1
  have haD1 : (R (D + 1)).armed y = false :=
    runA_armed_succ_false P win usb sreq isArm edge R hR y D haD
      (arms_false_of_st P isArm _ y (by rw [hidle]; decide))
  rcases last_armedA R y t with hnone | ⟨a, hat, haa, hafter⟩
  · -- no arming before t: from the start
    have hbd := wb_bound_relA P win usb sreq isArm edge R hR y (h0m y) (h0rel y)
      (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) t hwb hnone hfreeG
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
      obtain ⟨t', rfl⟩ : ∃ t', t = a + 1 + t' := ⟨t - (a + 1), by omega⟩
      have h0r : (R (a + 1)).X.x.e.now ≤ (R (a + 1)).X.rel y := by
        have := runA_rel_hit P win usb sreq isArm edge R hR y a hh
        have := runA_now P win usb sreq isArm edge R hR (a + 1)
        have := runA_now P win usb sreq isArm edge R hR a
        omega
      have hbd := wb_bound_relA P win usb sreq isArm edge (fun n => R (a + 1 + n))
        (isRunA_shift P win usb sreq isArm edge R hR (a + 1)) y
        (runA_notmid P win usb sreq isArm edge R hR h0 y a haa) h0r
        (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) t' hwb
        (fun n hn => hafter (a + 1 + n) (by omega) (by omega))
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
      omega
    | false =>
      -- the timeout: from the cycle after the arming writeback
      have htm : (R a).tmo win y = true := by
        unfold EngBA.ends at hend
        rw [hh] at hend
        simpa using hend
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
      have hbd := wb_bound_tmoA P win usb sreq isArm edge (fun n => R (b + 1 + n))
        (isRunA_shift P win usb sreq isArm edge R hR (b + 1)) y
        (fun h => h.1 h0s) h0r
        (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) f t' hwb
        (fun n hn => hbarm (b + 1 + n) (by omega) (by omega))
        hq' htm
        (fun n h1 h2 => hafter (b + 1 + n) (by omega) (by omega))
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

/-- `K6Close.wb_closeA` with no K11; the disarm count `hD` asked of `pickOU`. -/
theorem wb_closeA_nk (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hhead : ∀ y n, P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true)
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
    (hD : ∀ y c, (∀ x z, x < c + K y → P.live z = true → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + K z + 2) →
      cntA (pickOU win y) R c (K y) ≤ S y)
    (hG : ∀ y z, z ≠ y → K y + K z ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y) :
    ∀ t y, P.live y = true → IsWB y (R t).X.x.e →
      (R t).X.x.e.now ≤ (R t).X.rel y + K y + 2 := by
  have key : ∀ N t, t < N → ∀ y, P.live y = true → IsWB y (R t).X.x.e →
      (R t).X.x.e.now ≤ (R t).X.rel y + K y + 2 := by
    intro N
    induction N with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
    | succ N ih =>
      intro t ht y hy hwb
      rcases Nat.lt_or_ge t N with htn | htn
      · exact ih t htn y hy hwb
      exact wb_stepA_nk P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb hws K S m G
        hm1 hgap hspan hG hK t (fun t' h' => ih t' (by omega)) (fun y n _ => hhead y n) y hy hwb
        (fun c hc => hD y c (fun x z hx hz hxw => ih x (by omega) z hz hxw))
  intro t y hy hwb
  exact key (t + 1) t (Nat.lt_succ_self t) y hy hwb

/-- `K6Disarm.pick_boundA` with no K11 (`hDp` of `pickOU`). -/
theorem pick_boundA_nk (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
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

/-- `K6Disarm.closeA_joint` with no K11: the disarm count (`disarmAU`) bounds `pickOU`
from the same `hspanD` / `hGD` / `hSD`. -/
theorem closeA_joint_nk (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hhead : ∀ y n, P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true)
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
      · exact wb_stepA_nk P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb hws K S m G
          hm1 hgap hspan hG hK t IHw (fun y n _ => hhead y n) y hy hwb (fun c hc => by
            have h1 := disarmAU P win usb sreq isArm edge R hR hwin K nD GD hnD1 hspanD y (K y) c
              (fun z hzy => hGD y z hzy) (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · exact pick_boundA_nk P win usb sreq isArm edge R hR h0 h0a h0reb hwin hb hws K S m G hm1
          hgap hspan hG hK z t IHw (fun y n _ => hhead y n) (fun c hc => by
            have h1 := disarmAU P win usb sreq isArm edge R hR hwin K nD GD hnD1 hspanD z (K z) c
              (fun l hl => hGD z l hl) (fun p hp l ht => IHp p (by omega) l ht)
            have h2 := hSD z
            omega) htm
  exact ⟨fun t y hy hwb => (key (t + 1) t (by omega)).1 y hy hwb,
    fun p z htm => (key (p + 1) p (by omega)).2 z htm⟩

/-- `K6Disarm.wb_closeA_D` with no K11 (`closeA_joint_nk`). -/
theorem wb_closeA_D_nk (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hhead : ∀ y n, P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true)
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
  (closeA_joint_nk P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb hws hhead K S m G hm1
    hgap hspan hG hK nD GD hnD1 hspanD hGD hSD).1

/-- `K6Late.wb_stepAL` with no K11 (`hDt` of `pickOU`). -/
theorem wb_stepAL_nk (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hlat : ∀ y n, (R n).hit y = false → ¬IsWB y (R n).X.x.e → lat y (n + 1) = lat y n)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      K y + lat y x + 2 + 1 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + lat z x + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → K y + K z + lat z n ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (t : Nat) (IH : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel z + lat z t' + K z + 2)
    (hheadL : ∀ y n, n < t → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
    (y : Lane) (hy : P.live y = true) (hwb : IsWB y (R t).X.x.e)
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickOU win y) R c (K y) ≤ S y) :
    (R t).X.x.e.now ≤ (R t).X.rel y + lat y t + K y + 2 := by
  have h0m : ∀ y, ¬((R 0).X.x.e.st ≠ .idle ∧ (R 0).X.x.e.cur = y) := fun _ h => h.1 h0
  -- hfree (1c)
  have hfreeG := hfree_runAL P win usb sreq isArm edge R hR y (fun w => K y + lat y w + 2) t hwb
    (hrelAL_of_gap P win usb sreq isArm edge R hR y (fun w => K y + lat y w + 2) (fun x hx => by
      rcases hgap y x hx with h | h
      · left; omega
      · right; exact h))
    (fun w hw hwbw => by have := IH w hw y hy hwbw; dsimp only; omega)
  -- hM by the span rule
  have hMG : ∀ c, c + K y + 2 ≤ t →
      cntA (fun A => decOther (winA win A.armed) y A.X.x.e) R c (K y)
        ≤ m L0 + m L1 + m L2 + m L3 + m L4 - m y := by
    intro c hc
    have hz : ∀ z, z ≠ y → cntA (fun A => decide (DecA win z A)) R c (K y) ≤ m z :=
      fun z hzy => dec_spanAL P win usb sreq isArm edge R hR hwin h0reb K m G lat hm1 hspan y z
        (fun n => hG y z n hzy) c t (by omega) IH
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
  -- hS: other lanes' picks while y is armed (hD); none while y is unarmed
  have hSG : ∀ c, c + K y + 2 ≤ t →
      (∀ i, i < K y → WaitE win y (R (c + i)) ∧
        (R (c + i)).X.rel y + lat y (c + i) ≤ (R (c + i)).X.x.e.now) →
      cntA (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y) R c (K y) ≤ S y := by
    intro c hc hw
    have h1 := cntA_le_of_lt (fun A => noDecB (winA win A.armed) A.X.x.e && !A.tmo win y)
      (pickOU win y) R c (K y)
      (fun s hs hq => noDec_pickOU P win y (R (c + s)) hy (hw s hs).1 hws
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
      (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) (lat y) t hwb hnone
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
      obtain ⟨t', rfl⟩ : ∃ t', t = a + 1 + t' := ⟨t - (a + 1), by omega⟩
      have h0r : (R (a + 1)).X.x.e.now ≤ (R (a + 1)).X.rel y := by
        have := runA_rel_hit P win usb sreq isArm edge R hR y a hh
        have := runA_now P win usb sreq isArm edge R hR (a + 1)
        have := runA_now P win usb sreq isArm edge R hR a
        omega
      have hbd := wb_bound_relAL P win usb sreq isArm edge (fun n => R (a + 1 + n))
        (isRunA_shift P win usb sreq isArm edge R hR (a + 1)) y
        (runA_notmid P win usb sreq isArm edge R hR h0 y a haa) h0r
        (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) (fun n => lat y (a + 1 + n))
        t' hwb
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
      omega
    | false =>
      -- the timeout: from the cycle after the arming writeback
      have htm : (R a).tmo win y = true := by
        unfold EngBA.ends at hend
        rw [hh] at hend
        simpa using hend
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
        (m L0 + m L1 + m L2 + m L3 + m L4 - m y) (S y) (K y) (hK y) (fun n => lat y (b + 1 + n))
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

/-- `K6Late.pick_boundAL` with no K11 (`hDp` of `pickOU`). -/
theorem pick_boundAL_nk (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      K y + lat y x + 2 + 1 + (if (R x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + lat z x + K z + 2) →
      (R x1).X.rel z + G z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → K y + K z + lat z n ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (z : Lane) (p : Nat)
    (IH : ∀ t', t' < p → ∀ l, P.live l = true → IsWB l (R t').X.x.e →
      (R t').X.x.e.now ≤ (R t').X.rel l + lat l t' + K l + 2)
    (hheadL : ∀ y n, n < p → P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true)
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
    have hM := decOther_spanAL P win usb sreq isArm edge R hR hwin h0reb K m G lat hm1 hspan hG z c
      (c + K z) (Nat.le_refl _) IH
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

/-- `K6Rel.wb_stepAR` with no K11 (`hDt` of `pickOU`): `K6Usb.wb_stepAU` at lane `y`. -/
theorem wb_stepAR_nk (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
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
    (hDt : ∀ c, c + K y + 2 ≤ t → cntA (pickOU win y) R c (K y) ≤ S y) :
    (R t).X.x.e.now ≤ (R t).X.rel y + Rr y t + 2 :=
  wb_stepAU P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb hws K S m G lat Rr y hy (hm1 y)
    (hlat y) (hRr y) (hRrT y) (hgap y) (hspan y) (hG y) (hK y) t IH
    (fun n hn => hheadL y n hn hy) hwb hDt

/-- `K6Rel.pick_boundAR` with no K11 (`hDp` of `pickOU`): `K6Usb.pick_boundAU` at lane `z`. -/
theorem pick_boundAR_nk (h0 : (R 0).X.x.e.st = .idle) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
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
    (hDp : ∀ c, c + K z ≤ p → cntA (pickOU win z) R c (K z) ≤ S z)
    (htm : (R p).tmo win z = true) : (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z := by
  have htm' := htm
  unfold EngBA.tmo at htm'
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htm'
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hwz⟩, _⟩ := htm'
  have hlz := (hwin _ z hwz).1
  exact pick_boundAU P win usb sreq isArm edge R hR h0 h0a h0reb hwin hb hws K S m G lat Rr z (hm1 z)
    (hgap z) (hspan z) (hG z) (hK z) p IH (fun n hn => hheadL z n hn hlz) hDp htm

end run

/-- `K6HR.hR_stretchA_D` with no K11 (`wb_closeA_D_nk`). -/
theorem hR_stretchA_D_nk (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
    (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hhead : ∀ y n, P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      (R n).X.x.e.headValid y = true)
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
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
    (y : Lane) (hy : P.live y = true) (s T : Nat) :
    ∀ x, x < T → IsRet P y ((fun n => (R (s + n)).X.base) x).e →
      ((fun n => (R (s + n)).X.base) x).e.now ≤
        ((fun n => (R (s + n)).X.base) x).e.ts y
          + (K y + (if (R (s + x)).X.reb y = true then 1 else 0)) + 2 :=
  hR_stretchA P R y K
    (fun t hwb => wb_closeA_D_nk P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin
      hb hws hhead K S m G hm1 hgap hspan hG hK nD GD hnD1 hspanD hGD hSD t y hy hwb) s T

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- `K6HeadClose.closeA_joint_head` with no K11. -/
theorem closeA_joint_head_nk (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      K y + 2 + 1 + (if (𝓡 x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + K z + 2) →
      (𝓡 x1).X.rel z + G z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z, z ≠ y → K y + K z ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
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
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (fun _ => K y + 1) (Zc y) (fun _ => 0))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun _ => K y + 1) (fun n => Zc y (f + 3 + n)) (fun _ => 0))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    (∀ t y, P.live y = true → IsWB y (𝓡 t).X.x.e →
      (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + K y + 2) ∧
    (∀ p z, (𝓡 p).tmo win z = true → (𝓡 p).X.x.e.now + 1 ≤ (𝓡 p).X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
      (𝓡 n).X.x.e.headValid y = true) := by
  have hRR : IsRunBT6 P win usb sreq isArm edge (fun n => 𝓡 n) :=
    isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0
  have key : ∀ N t, t < N →
      (∀ y, P.live y = true → IsWB y (𝓡 t).X.x.e →
        (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + K y + 2) ∧
      (∀ z, (𝓡 t).tmo win z = true → (𝓡 t).X.x.e.now + 1 ≤ (𝓡 t).X.x.e.ts z + K z) ∧
      (∀ y, P.live y = true → (𝓡 t).X.x.e.st = .idle → WaitE win y (𝓡 t) →
        (𝓡 t).X.x.e.headValid y = true) := by
    intro N
    induction N with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
    | succ N ih =>
      intro t ht
      rcases Nat.lt_or_ge t N with htn | htn
      · exact ih t htn
      have IHw : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓡 t').X.x.e →
          (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel z + K z + 2 := fun t' h' => (ih t' (by omega)).1
      have IHp : ∀ p, p < t → ∀ z, (𝓡 p).tmo win z = true →
          (𝓡 p).X.x.e.now + 1 ≤ (𝓡 p).X.x.e.ts z + K z := fun p h' => (ih p (by omega)).2.1
      have IHh : ∀ y n, n < t → P.live y = true → (𝓡 n).X.x.e.st = .idle →
          WaitE win y (𝓡 n) → (𝓡 n).X.x.e.headValid y = true :=
        fun y n hn => (ih n (by omega)).2.2 y
      refine ⟨fun y hy hwb => ?_, fun z htm => ?_, fun y hy _ hwt => ?_⟩
      · exact wb_stepA_nk P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0rel h0a h0reb hwin hb
          hws K S m G hm1 hgap hspan hG hK t IHw IHh y hy hwb (fun c hc => by
            have h1 := disarmAU P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K nD GD hnD1
              hspanD y (K y) c (fun z hzy => hGD y z hzy) (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · exact pick_boundA_nk P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0a h0reb hwin hb hws
          K S m G hm1 hgap hspan hG hK z t IHw IHh (fun c hc => by
            have h1 := disarmAU P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K nD GD hnD1
              hspanD z (K z) c (fun l hl => hGD z l hl) (fun p hp l ht => IHp p (by omega) l ht)
            have h2 := hSD z
            omega) htm
      · cases ha : (𝓡 t).armed y with
        | true =>
          exact head_armed_wait6 P win usb sreq isArm edge ftwt pett kt A0 hb h0a hW y hy
            (fun x t' hx hm hp hr => hwinA y x t' hy hx hm hp hr) t ha hwt
        | false =>
          exact head_wait_cert6 P win usb sreq isArm edge ftwt pett kt A0 hok h0p hk0 h0a hW y hy
            (K y) (Bc y) (Zc y) (fun j => hT y j hy) (fun j => hft y j hy) (fun f => hedge y f hy)
            (hn0 y hy) (hH0 y hy) (fun t' hq => hC0 y t' hy hq)
            (fun t' f hf he hq => hCf y t' f hy hf he hq) t
            (fun t' h' hwb => IHw t' h' y hy hwb) hwt ha
  exact ⟨fun t y hy hwb => (key (t + 1) t (by omega)).1 y hy hwb,
    fun p z htm => (key (p + 1) p (by omega)).2.1 z htm,
    fun y n hy hst hwt => (key (n + 1) n (by omega)).2.2 y hy hst hwt⟩

/-- `K6HeadClose.head_at_release_K6` with no K11 (`closeA_joint_head_nk`). -/
theorem head_at_release_K6_nk (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      K y + 2 + 1 + (if (𝓡 x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + K z + 2) →
      (𝓡 x1).X.rel z + G z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z, z ≠ y → K y + K z ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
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
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (fun _ => K y + 1) (Zc y) (fun _ => 0))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun _ => K y + 1) (fun n => Zc y (f + 3 + n)) (fun _ => 0))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ y n, P.live y = true → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
      (𝓡 n).X.x.e.headValid y = true :=
  (closeA_joint_head_nk P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
      K S m G hm1 hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc
      Zc hC0 hCf hwinA).2.2

/-- `K6HeadClose.wb_closeA_D_head` with no K11 (`closeA_joint_head_nk`). -/
theorem wb_closeA_D_head_nk (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      K y + 2 + 1 + (if (𝓡 x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + K z + 2) →
      (𝓡 x1).X.rel z + G z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z, z ≠ y → K y + K z ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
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
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (fun _ => K y + 1) (Zc y) (fun _ => 0))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun _ => K y + 1) (fun n => Zc y (f + 3 + n)) (fun _ => 0))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ t y, P.live y = true → IsWB y (𝓡 t).X.x.e →
      (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + K y + 2 :=
  (closeA_joint_head_nk P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
      K S m G hm1 hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc
      Zc hC0 hCf hwinA).1

/-- `K6HeadClose.hR_stretchA_D_head` with no K11 (`closeA_joint_head_nk`). -/
theorem hR_stretchA_D_head_nk (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      K y + 2 + 1 + (if (𝓡 x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + K z + 2) →
      (𝓡 x1).X.rel z + G z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z, z ≠ y → K y + K z ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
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
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (fun _ => K y + 1) (Zc y) (fun _ => 0))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun _ => K y + 1) (fun n => Zc y (f + 3 + n)) (fun _ => 0))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now))
    (y : Lane) (hy : P.live y = true) (s T : Nat) :
    ∀ x, x < T → IsRet P y ((fun n => (𝓡 (s + n)).X.base) x).e →
      ((fun n => (𝓡 (s + n)).X.base) x).e.now ≤
        ((fun n => (𝓡 (s + n)).X.base) x).e.ts y
          + (K y + (if (𝓡 (s + x)).X.reb y = true then 1 else 0)) + 2 :=
  hR_stretchA P (fun n => 𝓡 n) y K
    (fun t hwb => (closeA_joint_head_nk P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
      K S m G hm1 hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc
      Zc hC0 hCf hwinA).1 t y hy hwb) s T

/-- `K6Late.closeA_joint_late` with no K11. -/
theorem closeA_joint_late_nk (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      K y + lat y x + 2 + 1 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + lat z x + K z + 2) →
      (𝓡 x1).X.rel z + G z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → K y + K z + lat z n ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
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
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (fun n => K y + 1 + lat y n) (Zc y) (fun n => lat y (n + 1)))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => K y + 1 + lat y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    (∀ t y, P.live y = true → IsWB y (𝓡 t).X.x.e →
      (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + lat y t + K y + 2) ∧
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
        (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + lat y t + K y + 2) ∧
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
          (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel z + lat z t' + K z + 2 :=
        fun t' h' => (ih t' (by omega)).1
      have IHp : ∀ p, p < t → ∀ z, (𝓡 p).tmo win z = true →
          (𝓡 p).X.x.e.now + 1 ≤ (𝓡 p).X.x.e.ts z + K z := fun p h' => (ih p (by omega)).2.1
      have IHh : ∀ y n, n < t → P.live y = true → (𝓡 n).X.x.e.st = .idle →
          WaitE win y (𝓡 n) →
          ((𝓡 n).armed y = true ∨ (𝓡 n).X.rel y + lat y n ≤ (𝓡 n).X.x.e.now) →
          (𝓡 n).X.x.e.headValid y = true :=
        fun y n hn => (ih n (by omega)).2.2 y
      refine ⟨fun y hy hwb => ?_, fun z htm => ?_, fun y hy _ hwt hl => ?_⟩
      · exact wb_stepAL_nk P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0rel h0a h0reb hwin hb
          hws K S m G lat hm1 hlatw hgap hspan hG hK t IHw IHh y hy hwb (fun c hc => by
            have h1 := disarmAU P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K nD GD hnD1
              hspanD y (K y) c (fun z hzy => hGD y z hzy) (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · exact pick_boundAL_nk P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0a h0reb hwin hb hws
          K S m G lat hm1 hgap hspan hG hK z t IHw IHh (fun c hc => by
            have h1 := disarmAU P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K nD GD hnD1
              hspanD z (K z) c (fun l hl => hGD z l hl) (fun p hp l ht => IHp p (by omega) l ht)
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
          exact head_wait_certL P win usb sreq isArm edge ftwt pett kt A0 hok h0p hk0 h0a hW y hy
            (K y) (Bc y) (Zc y) (lat y) (hlat y) (fun j => hT y j hy) (fun j => hft y j hy)
            (fun f => hedge y f hy) (hn0 y hy) (hH0 y hy) (fun t' hq => hC0 y t' hy hq)
            (fun t' f hf he hq => hCf y t' f hy hf he hq) t
            (fun t' h' hwb => IHw t' h' y hy hwb) ha hlate
  exact ⟨fun t y hy hwb => (key (t + 1) t (by omega)).1 y hy hwb,
    fun p z htm => (key (p + 1) p (by omega)).2.1 z htm,
    fun y n hy hst hwt hl => (key (n + 1) n (by omega)).2.2 y hy hst hwt hl⟩

/-- `K6Late.head_late_K6` with no K11 (`closeA_joint_late_nk`). -/
theorem head_late_K6_nk (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      K y + lat y x + 2 + 1 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + lat z x + K z + 2) →
      (𝓡 x1).X.rel z + G z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → K y + K z + lat z n ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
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
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (fun n => K y + 1 + lat y n) (Zc y) (fun n => lat y (n + 1)))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => K y + 1 + lat y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ y n, P.live y = true → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
      ((𝓡 n).armed y = true ∨ (𝓡 n).X.rel y + lat y n ≤ (𝓡 n).X.x.e.now) →
      (𝓡 n).X.x.e.headValid y = true :=
  (closeA_joint_late_nk P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
      K S m G lat hm1 hlat hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0
      hH0 Bc Zc hC0 hCf hwinA).2.2

/-- `K6Late.wb_closeA_D_late` with no K11 (`closeA_joint_late_nk`). -/
theorem wb_closeA_D_late_nk (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S m G : Lane → Nat) (lat : Lane → Nat → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      K y + lat y x + 2 + 1 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (hspan : ∀ z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + lat z x + K z + 2) →
      (𝓡 x1).X.rel z + G z ≤ (𝓡 (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → K y + K z + lat z n ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S y + 3 ≤ K y)
    (nD GD : Lane → Nat) (hnD1 : ∀ z, 1 ≤ nD z)
    (hspanD : ∀ z p1 n, (𝓡 p1).ends win z = true →
      nD z ≤ cntA (fun A => A.ends win z) (fun n => 𝓡 n) p1 n → (𝓡 (p1 + n)).ends win z = true →
      (𝓡 (p1 + 1)).X.rel z + GD z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD z + 1)
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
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
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (fun n => K y + 1 + lat y n) (Zc y) (fun n => lat y (n + 1)))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => K y + 1 + lat y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ t y, P.live y = true → IsWB y (𝓡 t).X.x.e →
      (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + lat y t + K y + 2 :=
  (closeA_joint_late_nk P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
      K S m G lat hm1 hlat hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0
      hH0 Bc Zc hC0 hCf hwinA).1

/-- `K6Rel.closeA_joint_rel` with no K11 (the model of record's joint closure). -/
theorem closeA_joint_rel_nk (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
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
      · exact wb_stepAR_nk P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0rel h0a h0reb hwin hb
          hws K S m G lat Rr hm1 hlatw hRr hRrT hgap hspan hG hK t IHw IHh y hy hwb
          (fun c hc => by
            have h1 := disarmAU P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K (nD y) (GD y)
              (hnD1 y) (hspanD y) y (K y) c (fun z hzy => hGD y z hzy)
              (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · exact pick_boundAR_nk P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0a h0reb hwin hb hws
          K S m G lat Rr hm1 hgap hspan hG hK z t IHw IHh (fun c hc => by
            have h1 := disarmAU P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K (nD z) (GD z)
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

/-- `K6Rel.wb_closeA_D_rel` with no K11 (`closeA_joint_rel_nk`). -/
theorem wb_closeA_D_rel_nk (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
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
  (closeA_joint_rel_nk P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
      K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT
      hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).1

/-- `K6Rel.head_rel_K6` with no K11 (`closeA_joint_rel_nk`). -/
theorem head_rel_K6_nk (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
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
  (closeA_joint_rel_nk P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
      K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT
      hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).2.2

end

#print axioms wb_stepA_nk
#print axioms wb_closeA_nk
#print axioms pick_boundA_nk
#print axioms closeA_joint_nk
#print axioms wb_closeA_D_nk
#print axioms wb_stepAL_nk
#print axioms pick_boundAL_nk
#print axioms wb_stepAR_nk
#print axioms pick_boundAR_nk
#print axioms hR_stretchA_D_nk
#print axioms closeA_joint_head_nk
#print axioms head_at_release_K6_nk
#print axioms wb_closeA_D_head_nk
#print axioms hR_stretchA_D_head_nk
#print axioms closeA_joint_late_nk
#print axioms head_late_K6_nk
#print axioms wb_closeA_D_late_nk
#print axioms closeA_joint_rel_nk
#print axioms wb_closeA_D_rel_nk
#print axioms head_rel_K6_nk

end JLane
