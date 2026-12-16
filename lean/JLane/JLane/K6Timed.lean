import JLane.K6Nk
/-!
# Step 2f (12-15) -- an untimed armed lane is never picked; the disarm count over timed arms

The disarm count (`K6Disarm.pickZ_spaceA`, `K6Usb.disarmAU`) bounds the other lanes' picks while
`y` waits by `Σ_{z ≠ y} nD z`, where `hspanD` counts EVERY end of an arming of `z` and `hnD1`
asks `nD z ≥ 1` of every lane. Taken literally that charges lanes that never arm, and plain ARMs,
one pick each -- more than the chip loses: on the RTL a lane waiting loses a decision cycle to
another lane `z` only when `z`'s arming is TIMED (measured 12-15 over the clean benches; an FT
ARM, or a plain ARM with a delay).

**The RTL rule.** `pe_engine.v`'s release `rel_q` excludes `l_armed & l_notmo`: an armed lane
whose arming is untimed (`l_notmo`: an ARM with delay 0, a windowed ARM, a park) is never a
release candidate, so the scheduler never names it -- its arming ends only at its edge, with no
pick. The model's release is `ts ≤ now` (`Ready`, `hwin`); the rule enters as the premise

  `hut : ∀ n z, (R n).armed z = true → notmo (R n) z = true → (R n).X.x.e.now < (R n).X.x.e.ts z`

-- while `z` is armed untimed it is not released (`¬Ready`) -- with `notmo : EngBA → Lane → Bool`
the RTL's `l_notmo`, abstract like `isArm`. It is the per-arming form of `ArmRel.EdgeFirst` (the
deadline past the edge, `armE < ts`, with `ArmInvB`'s `now ≤ armE`: `hut_of_edgeFirst`), the
model's existing scope for an arming that never times out. RTL contract `untimed_unreleased`
(model/rtl_contracts.py).

* `pickZ_endsT` -- a pick of `z` (the scheduler names it, so `ts z ≤ now` by `hwin`) is a TIMED
  end of `z`'s arming (`EngBA.endsT`: `ends` and not `notmo`).
* `pickZ_spaceA_t` / `disarmAU_t` -- the disarm count with `hspanD` over timed ends only and no
  `hnD1`: `nD z = 0` is allowed, and for such `z` `hspanD` (at `n = 0`) says `z` has no timed end
  at all -- vacuous for a lane with no timed ARM. That is `branch_budget._disarm_S`'s count (the
  certificate charges FALLTHROUGH ARMs only; no window-certified image has a plain timed ARM).
* `closeA_joint_rel_t` / `wb_closeA_D_rel_t` / `head_rel_K6_t` (K6Nk's `_rel_nk` closures) and
  `closeA_joint_usb_t` / `wb_closeA_D_usb_t` / `head_usb_K6_t` (K6Usb's): the same closures with
  `disarmAU_t`, `hut` added, `hnD1` dropped, `hspanD` over timed ends. Nothing else changed.

Satisfiability: `notmo = fun _ _ => false` makes `hut` vacuous and `endsT = ends`
(`endsT_notmo_false`), so the `_nk` / USB premises (less `hnD1`) are a special case and
`SchedSat.sched_contract_sat` / `K6Usb.usb_sched_sat` meet the scheduler premises. With untimed
armings, `hut` holds wherever each untimed arming's deadline is past its edge
(`hut_of_edgeFirst`), and it is consistent with the scheduler premises: an untimed armed lane is
neither ready (`NamesReadyValid` does not ask for it) nor released for `hpri`
(`untimed_unnamed`, `untimed_not_pri`).
-/
namespace JLane

/-- **A timed end**: the arming of `l` ends this cycle (edge or timeout) and it is not untimed
(`notmo`, the RTL's `l_notmo`). -/
def EngBA.endsT (A : EngBA) (win : Engine → Option Lane) (notmo : EngBA → Lane → Bool)
    (l : Lane) : Bool :=
  A.ends win l && !notmo A l

/-- With no lane untimed, a timed end is an end. -/
theorem endsT_notmo_false (A : EngBA) (win : Engine → Option Lane) (l : Lane) :
    A.endsT win (fun _ _ => false) l = A.ends win l := by
  unfold EngBA.endsT; simp

/-- **`hut` from the edge-first scope**: an untimed arming whose deadline is past its edge
(`ArmRel.EdgeFirst` per arming) is unreleased while armed (`ArmInvB`: `now ≤ armE`). -/
theorem hut_of_edgeFirst (notmo : EngBA → Lane → Bool) (A : EngBA) (hA : ArmInvB A)
    (hE : ∀ z, A.armed z = true → notmo A z = true → A.armE z < A.X.x.e.ts z)
    (z : Lane) (ha : A.armed z = true) (hn : notmo A z = true) : A.X.x.e.now < A.X.x.e.ts z := by
  have h1 := hA.2 z ha
  have h2 := hE z ha hn
  omega

/-- **An untimed armed lane is never named** by a scheduler naming only released lanes. -/
theorem untimed_unnamed (P : Program) (win : Engine → Option Lane)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (A : EngBA) (z : Lane) (hlt : A.X.x.e.now < A.X.x.e.ts z) : win A.X.x.e ≠ some z := by
  intro hw
  have := (hwin _ z hw).2
  omega

/-- **An untimed armed lane is not ready and not released**: neither `NamesReadyValid` nor the
priority `hpri` (both asking `ts ≤ now`, resp. `rel ≤ now`) can ask the scheduler to name it. -/
theorem untimed_not_pri (P : Program) (A : EngBA) (z : Lane)
    (hlt : A.X.x.e.now < A.X.x.e.ts z) :
    ¬Ready P z A.X.x.e ∧ ¬A.X.rel z ≤ A.X.x.e.now := by
  have h := EngBK.ts_le_rel A.X z
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · have := hr.2
    omega
  · omega

/-- **A pick is a timed end**: the scheduler names `z` (released, `hwin`), so `z` is not
armed untimed (`hut` at this state), and the pick ends its arming (`pickZ_ends`). -/
theorem pickZ_endsT (P : Program) (win : Engine → Option Lane)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (notmo : EngBA → Lane → Bool) (z : Lane) (A : EngBA)
    (hut : A.armed z = true → notmo A z = true → A.X.x.e.now < A.X.x.e.ts z)
    (h : pickZ win z A = true) : A.endsT win notmo z = true := by
  have he := pickZ_ends P win hwin z A h
  have h' := h
  unfold pickZ at h'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨_, hw⟩, ha⟩ := h'
  have hts := (hwin _ z hw).2
  unfold EngBA.endsT
  cases hn : notmo A z with
  | false => simp [he]
  | true =>
    have := hut ha hn
    omega

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

/-- **The spacing of one lane's picks, over timed ends** (`pickZ_spaceA` with `hspanD` counting
timed ends and no `hnD1`): at most `nD z` in a `W`-window. -/
theorem pickZ_spaceA_t (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (R n).armed z = true → notmo (R n) z = true →
      (R n).X.x.e.now < (R n).X.x.e.ts z)
    (K nD GD : Lane → Nat)
    (hspanD : ∀ z p1 n, (R p1).endsT win notmo z = true →
      nD z ≤ cntA (fun A => A.endsT win notmo z) R p1 n →
      (R (p1 + n)).endsT win notmo z = true →
      (R (p1 + 1)).X.rel z + GD z ≤ (R (p1 + n)).X.x.e.ts z)
    (z : Lane) (W c : Nat) (hGD : W + K z ≤ GD z + 1)
    (IHp : ∀ p, p < c + W → (R p).tmo win z = true →
      (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z) :
    cntA (pickZ win z) R c W ≤ nD z := by
  have hT : ∀ s, pickZ win z (R s) = true → (R s).endsT win notmo z = true := fun s hs =>
    pickZ_endsT P win hwin notmo z (R s) (hut s z) hs
  rcases Nat.lt_or_ge (cntA (pickZ win z) R c W) (nD z + 1) with hlt | hge
  · omega
  · exfalso
    obtain ⟨i, hi, hci, hpi⟩ := cntA_reach (pickZ win z) R c W 0 (by omega)
    obtain ⟨j, hj, hcj, hpj⟩ := cntA_reach (pickZ win z) R c W (nD z) (by omega)
    have hij : i ≤ j := by
      rcases Nat.lt_or_ge j i with h' | h'
      · have h1 := cntA_mono (pickZ win z) R c (j + 1) i h'
        have h2 := cntA_succ (pickZ win z) R c j
        rw [if_pos hpj] at h2
        omega
      · exact h'
    have hsplit := cntA_add (pickZ win z) R c i (j - i)
    rw [show i + (j - i) = j by omega] at hsplit
    have hle := cntA_le_of (pickZ win z) R (fun A => A.endsT win notmo z) (c + i)
      (fun s hs => hT (c + i + s) hs) (j - i)
    have he1 := hT (c + i) hpi
    have hts2 : (R (c + j)).X.x.e.ts z ≤ (R (c + j)).X.x.e.now := by
      have hpj' := hpj
      unfold pickZ at hpj'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpj'
      exact (hwin _ z hpj'.1.2).2
    have he2 := hT (c + j) hpj
    rw [show c + j = c + i + (j - i) by omega] at he2 hts2
    have hsp := hspanD z (c + i) (j - i) he1 (by omega) he2
    have hrel1 : (R (c + i)).X.x.e.now + 1 ≤ (R (c + i + 1)).X.rel z + K z := by
      cases hh : (R (c + i)).hit z with
      | true =>
        have := runA_rel_hit P win usb sreq isArm edge R hR z (c + i) hh
        omega
      | false =>
        have ht : (R (c + i)).tmo win z = true := by
          have he1' := pickZ_ends P win hwin z _ hpi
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

/-- **The disarm count over timed ends** (`disarmAU` with `hspanD` over timed ends, no `hnD1`):
in a `W`-window the other lanes' picks while `y` waits, armed or not, are at most
`Σ_{z ≠ y} nD z`. -/
theorem disarmAU_t (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (R n).armed z = true → notmo (R n) z = true →
      (R n).X.x.e.now < (R n).X.x.e.ts z)
    (K nD GD : Lane → Nat)
    (hspanD : ∀ z p1 n, (R p1).endsT win notmo z = true →
      nD z ≤ cntA (fun A => A.endsT win notmo z) R p1 n →
      (R (p1 + n)).endsT win notmo z = true →
      (R (p1 + 1)).X.rel z + GD z ≤ (R (p1 + n)).X.x.e.ts z)
    (y : Lane) (W c : Nat) (hGD : ∀ z, z ≠ y → W + K z ≤ GD z + 1)
    (IHp : ∀ p, p < c + W → ∀ z, (R p).tmo win z = true →
      (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z) :
    cntA (pickOU win y) R c W ≤ nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y := by
  have hz : ∀ z, z ≠ y → cntA (pickZ win z) R c W ≤ nD z := fun z hzy =>
    pickZ_spaceA_t P win usb sreq isArm edge R hR hwin notmo hut K nD GD hspanD z W c (hGD z hzy)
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

end run

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **`K6Nk.closeA_joint_rel_nk` with untimed arms never picked**: the disarm count
(`disarmAU_t`) over TIMED arming ends only (`hspanD` on `endsT`, no `hnD1`), the RTL's rule as
`hut` (an armed untimed lane is not released). Every other premise as the original's. -/
theorem closeA_joint_rel_t (h0 : (𝓡 0).X.x.e.st = .idle)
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
      · exact wb_stepAR_nk P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0rel h0a h0reb hwin hb
          hws K S m G lat Rr hm1 hlatw hRr hRrT hgap hspan hG hK t IHw IHh y hy hwb
          (fun c hc => by
            have h1 := disarmAU_t P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin notmo hut K
              (nD y) (GD y) (hspanD y) y (K y) c (fun z hzy => hGD y z hzy)
              (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · exact pick_boundAR_nk P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0a h0reb hwin hb hws
          K S m G lat Rr hm1 hgap hspan hG hK z t IHw IHh (fun c hc => by
            have h1 := disarmAU_t P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin notmo hut K
              (nD z) (GD z) (hspanD z) z (K z) c (fun l hl => hGD z l hl)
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

/-- `K6Nk.wb_closeA_D_rel_nk` with untimed arms never picked (`closeA_joint_rel_t`). -/
theorem wb_closeA_D_rel_t (h0 : (𝓡 0).X.x.e.st = .idle)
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
  (closeA_joint_rel_t P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
      K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT
      hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).1

/-- `K6Nk.head_rel_K6_nk` with untimed arms never picked (`closeA_joint_rel_t`). -/
theorem head_rel_K6_t (h0 : (𝓡 0).X.x.e.st = .idle)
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
  (closeA_joint_rel_t P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
      K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT
      hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).2.2


/-- **`K6Usb.closeA_joint_usb` with untimed arms never picked**: the other lanes' disarm
count (`disarmAU_t`) over TIMED arming ends only (`hspanD` on `endsT`, no `hnD1`), the RTL's rule
as `hut`. The USB lane's priority (`hpri`) asks `rel u ≤ now`, which `hut` denies an untimed
armed USB lane (`untimed_not_pri`), so the two never meet. Every other premise as the original's. -/
theorem closeA_joint_usb_t (h0 : (𝓡 0).X.x.e.st = .idle)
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
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (𝓡 n).armed z = true → notmo (𝓡 n) z = true →
      (𝓡 n).X.x.e.now < (𝓡 n).X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y, y ≠ u → ∀ z p1 n, (𝓡 p1).endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => 𝓡 n) p1 n →
      (𝓡 (p1 + n)).endsT win notmo z = true →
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
              have h1 := disarmAU_t P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin notmo hut K
                (nD y) (GD y) (hspanD y hyu) y (K y) c (fun z hzy => hGD y hyu z hzy)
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
              have h1 := disarmAU_t P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin notmo hut K
                (nD z) (GD z) (hspanD z hzu) z (K z) c (fun l hl => hGD z hzu l hl)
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

/-- `K6Usb.wb_closeA_D_usb` with untimed arms never picked (`closeA_joint_usb_t`). -/
theorem wb_closeA_D_usb_t (h0 : (𝓡 0).X.x.e.st = .idle)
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
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (𝓡 n).armed z = true → notmo (𝓡 n) z = true →
      (𝓡 n).X.x.e.now < (𝓡 n).X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y, y ≠ u → ∀ z p1 n, (𝓡 p1).endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => 𝓡 n) p1 n →
      (𝓡 (p1 + n)).endsT win notmo z = true →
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
  (closeA_joint_usb_t P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin
      hb hws u hpri K S m G lat Rr hlat hRrU hRrTU hgapU hKu hm1 hRr hRrT hgap hspan hG hK
      notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).1

/-- `K6Usb.head_usb_K6` with untimed arms never picked (`closeA_joint_usb_t`). -/
theorem head_usb_K6_t (h0 : (𝓡 0).X.x.e.st = .idle)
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
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (𝓡 n).armed z = true → notmo (𝓡 n) z = true →
      (𝓡 n).X.x.e.now < (𝓡 n).X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y, y ≠ u → ∀ z p1 n, (𝓡 p1).endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => 𝓡 n) p1 n →
      (𝓡 (p1 + n)).endsT win notmo z = true →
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
  (closeA_joint_usb_t P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin
      hb hws u hpri K S m G lat Rr hlat hRrU hRrTU hgapU hKu hm1 hRr hRrT hgap hspan hG hK
      notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc Zc hC0 hCf hwinA).2.2


end

#print axioms endsT_notmo_false
#print axioms hut_of_edgeFirst
#print axioms untimed_unnamed
#print axioms untimed_not_pri
#print axioms pickZ_endsT
#print axioms pickZ_spaceA_t
#print axioms disarmAU_t
#print axioms closeA_joint_rel_t
#print axioms wb_closeA_D_rel_t
#print axioms head_rel_K6_t
#print axioms closeA_joint_usb_t
#print axioms wb_closeA_D_usb_t
#print axioms head_usb_K6_t

end JLane
