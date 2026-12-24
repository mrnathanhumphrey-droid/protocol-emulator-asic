import JLane.DStarK6
/-!
# a2/dstar (12-24) -- the branch-1 / slot budget B = 0 on a plain program, proved

`DStarK6.dstar_k6` takes the certificate's port budget `hB` (other lanes' slot fetches and
branch-1 refills per `23 + B` window) as a premise, as every closure of record does. Here it is
discharged at `B = 0` for a plain program -- no arming, no edge, no rebase, no slot request -- by
a joint induction over time (`dstar39`'s scheme on K6's run):

* `head_wait_certR1` -- `K6Rel.head_wait_certR` asking the certificate at the one horizon it uses;
  its conclusion holds at ANY cycle the lane is released and unarmed, not only at idle waits;
* `closeA_joint_rel_wN` -- the closure on a prefix: certificates at horizons `≤ Nb`, conclusions
  before `Nb`;
* `nocharge_plain` -- every scan's charge is 0, by induction: the charge at `n` needs branch 1's
  target (a lane released with an empty head at `n - 1`) to be absent, i.e. every released head
  valid at `n - 1`, which the prefix closure and the certificate at horizon `n - 1` give from the
  charges before `n - 1`;
* `dstar_k6_b0` -- `dstar_k6` at `B = 0` with the budget proved.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- With no slot request and no branch-1 target this cycle, the scan charges nobody. -/
theorem chargeB_zero (y : Lane) (x : EngB) (hsq : sreq x = none) (hb1 : br1 P x.e = none) :
    chargeB P usb sreq y x = 0 := by
  have hc : charge P y x.e = 0 := by simp only [charge, hb1]
  simp [chargeB, hsq, hc]

theorem chargeSumT_zero (y : Lane) (τ : Nat → EngB) (m : Nat) :
    ∀ a, (∀ n, a ≤ n → n < a + m → chargeB P usb sreq y (τ n) = 0) →
      chargeSumT P usb sreq y τ a m = 0 := by
  induction m with
  | zero => intro a _; simp [chargeSumT]
  | succ m ih =>
    intro a h
    show chargeB P usb sreq y (τ a) + chargeSumT P usb sreq y τ (a + 1) m = 0
    rw [h a (Nat.le_refl a) (by omega), ih (a + 1) (fun n h1 h2 => h n (by omega) (by omega))]

/-- `K6Rel.head_wait_certR` with the certificate asked at the ONE horizon it is used at (`t`),
not at every horizon: the proof is the original's. This is what lets a closure run on a prefix
(`closeA_joint_rel_wN`). Note the conclusion holds at ANY cycle `t` where `y` is unarmed and its
lateness past its release has passed -- not only at idle waits. -/
theorem head_wait_certR1 (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan)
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
    (t : Nat)
    (hC0 : (∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t B
        Rr Z (fun n => lat (n + 1)) (fun n => rbitA (𝓡 n) y))
    (hCf : ∀ f, f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) B (fun n => Rr (f + 3 + n)) (fun n => Z (f + 3 + n))
        (fun n => lat (f + 3 + n + 1)) (fun n => rbitA (𝓡 (f + 3 + n)) y))
    (IHw : ∀ t', t' < t → IsWB y (𝓡 t').X.x.e →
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
        have h := (hC0 hq).toCertT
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
      (fun f hf he hq => (hCf f hf he hq).toCertT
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

/-- **`closeA_joint_rel_w` on a prefix**: the certificate asked only at horizons `t ≤ Nb`, the
conclusions for cycles `< Nb`. The proof is `closeA_joint_rel_w`'s, its induction stopped at `Nb`
(it never reads a certificate past the cycle it is at). Original doc: The span premises
(`hm1`, `hspan`, `hG`, and `hK` over `m`) are replaced by the two counts the proof uses, each
asked only on the windows it is used on and given the induction hypotheses up to its cycle:
`hMw` (other lanes' decisions while `y` waits, released by the window's start) and `hMp` (while
an armed `y` waits for its timeout pick), both at most `M y`, with `3 M y + S y + 3 ≤ K y`.
Every other premise is `closeA_joint_rel_t`'s, unchanged. `closeA_joint_rel_edf` discharges
`hMw` / `hMp` by EDF. -/
theorem closeA_joint_rel_wN (Nb : Nat) (h0 : (𝓡 0).X.x.e.st = .idle)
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
    (hC0 : ∀ y t, t ≤ Nb → P.live y = true →
      (∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (Rr y) (Zc y) (fun n => lat y (n + 1)) (fun n => rbitA (𝓡 n) y))
    (hCf : ∀ y t f, t ≤ Nb → P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => Rr y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)) (fun n => rbitA (𝓡 (f + 3 + n)) y))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    (∀ t y, t < Nb → P.live y = true → IsWB y (𝓡 t).X.x.e →
      (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + Rr y t + 2) ∧
    (∀ p z, p < Nb → (𝓡 p).tmo win z = true → (𝓡 p).X.x.e.now + 1 ≤ (𝓡 p).X.x.e.ts z + K z) ∧
    (∀ y n, n < Nb → P.live y = true → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
      ((𝓡 n).armed y = true ∨ (𝓡 n).X.rel y + lat y n ≤ (𝓡 n).X.x.e.now) →
      (𝓡 n).X.x.e.headValid y = true) := by
  have hRR : IsRunBT6 P win usb sreq isArm edge (fun n => 𝓡 n) :=
    isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0
  have hlatw : ∀ y n, (𝓡 n).hit y = false → ¬IsWB y (𝓡 n).X.x.e → lat y (n + 1) = lat y n :=
    fun y n hh hw => hlat y n (fun hr => hw (by
      have h := isWB_of_ret P y _ hr
      rwa [base_e] at h)) hh
  have key : ∀ N, N ≤ Nb → ∀ t, t < N →
      (∀ y, P.live y = true → IsWB y (𝓡 t).X.x.e →
        (𝓡 t).X.x.e.now ≤ (𝓡 t).X.rel y + Rr y t + 2) ∧
      (∀ z, (𝓡 t).tmo win z = true → (𝓡 t).X.x.e.now + 1 ≤ (𝓡 t).X.x.e.ts z + K z) ∧
      (∀ y, P.live y = true → (𝓡 t).X.x.e.st = .idle → WaitE win y (𝓡 t) →
        ((𝓡 t).armed y = true ∨ (𝓡 t).X.rel y + lat y t ≤ (𝓡 t).X.x.e.now) →
        (𝓡 t).X.x.e.headValid y = true) := by
    intro N
    induction N with
    | zero => intro _ t ht; exact absurd ht (Nat.not_lt_zero t)
    | succ N ih =>
      intro hNb t ht
      rcases Nat.lt_or_ge t N with htn | htn
      · exact ih (by omega) t htn
      have IHw : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓡 t').X.x.e →
          (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel z + Rr z t' + 2 :=
        fun t' h' => (ih (by omega) t' (by omega)).1
      have IHp : ∀ p, p < t → ∀ z, (𝓡 p).tmo win z = true →
          (𝓡 p).X.x.e.now + 1 ≤ (𝓡 p).X.x.e.ts z + K z := fun p h' => (ih (by omega) p (by omega)).2.1
      have IHh : ∀ y n, n < t → P.live y = true → (𝓡 n).X.x.e.st = .idle →
          WaitE win y (𝓡 n) →
          ((𝓡 n).armed y = true ∨ (𝓡 n).X.rel y + lat y n ≤ (𝓡 n).X.x.e.now) →
          (𝓡 n).X.x.e.headValid y = true :=
        fun y n hn => (ih (by omega) n (by omega)).2.2 y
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
          exact head_wait_certR1 P win usb sreq isArm edge ftwt pett kt A0 hok h0p hk0 h0a hW y hy
            (Bc y) (Rr y) (Zc y) (lat y) (hlat y) (fun j => hT y j hy) (fun j => hft y j hy)
            (fun f => hedge y f hy) (hn0 y hy) (hH0 y hy) t
            (fun hq => hC0 y t (by omega) hy hq)
            (fun f hf he hq => hCf y t f (by omega) hy hf he hq)
            (fun t' h' hwb => IHw t' h' y hy hwb) ha hlate
  exact ⟨fun t y htN hy hwb => (key (t + 1) (by omega) t (by omega)).1 y hy hwb,
    fun p z hpN htm => (key (p + 1) (by omega) p (by omega)).2.1 z htm,
    fun y n hnN hy hst hwt hl => (key (n + 1) (by omega) n (by omega)).2.2 y hy hst hwt hl⟩


/-- **B = 0 on a plain program** (a2/dstar, the dstar39-style joint induction): no scan ever
charges any lane. At each cycle there is no slot request (`hsq0`), and branch 1 has no target:
its target is a lane released with an empty head the cycle before (`hbr1`, the RTL's `pf_q`),
and every lane's head is valid at EVERY released cycle (`head_wait_certR1` -- not only at idle
waits), because the response bound before that cycle (`closeA_joint_rel_wN` on the prefix) and
the certificate at that horizon only need the charges before it, which are 0 by induction. -/
theorem nocharge_plain (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (Rr : Lane → Nat → Nat)
    (hRr : ∀ y t, IsWB y (𝓡 t).X.x.e → K y ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (ds : Lane → Nat) (hedf : EdfLe P ds win) (m' G : Lane → Lane → Nat)
    (hm1 : ∀ y z, 1 ≤ m' y z)
    (hspan : ∀ y z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m' y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hGe : ∀ y z n, z ≠ y → IsWB z (𝓡 n).X.x.e → ds y + Rr z n + 2 ≤ ds z + G y z)
    (hK : ∀ y, 3 * (m' y L0 + m' y L1 + m' y L2 + m' y L3 + m' y L4 - m' y y) + S y + 3 ≤ K y)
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
    -- the plain scope: no arming, no edge, no rebase, no slot request on the run; branch 1
    -- targets only a lane released with an empty head the cycle before (the RTL's `pf_q`)
    (hunA : ∀ n y, (𝓡 n).armed y = false) (hnoend : ∀ n z, (𝓡 n).ends win z = false)
    (hreb0 : ∀ n y, (𝓡 n).X.reb y = false) (hsq0 : ∀ n, sreq (𝓡 n).X.base = none)
    (h0b1 : br1 P (𝓡 0).X.x.e = none)
    (hbr1 : ∀ n w, br1 P (𝓡 (n + 1)).X.x.e = some w →
      P.live w = true ∧ (𝓡 n).X.x.e.ts w ≤ (𝓡 n).X.x.e.now ∧ (𝓡 n).X.x.e.headValid w = false)
    -- the certificate's own arithmetic, GIVEN the zero budget (certCR_two_part at B = 0)
    (hCert : ∀ y t, P.live y = true →
      (∀ a k, a + k ≤ t → k ≤ 23 + 0 →
        chargeSumT P usb sreq y (fun n => (𝓡 (0 + n)).X.base) a k ≤ 0) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t 0
        (Rr y) (Rr y) (fun _ => 0) (fun n => rbitA (𝓡 n) y))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ n y, chargeB P usb sreq y (𝓡 n).X.base = 0 := by
  have hRR : IsRunBT6 P win usb sreq isArm edge (fun n => 𝓡 n) :=
    isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0
  have key : ∀ N n, n < N → ∀ y, chargeB P usb sreq y (𝓡 n).X.base = 0 := by
    intro N
    induction N with
    | zero => intro n hn; exact absurd hn (Nat.not_lt_zero n)
    | succ N ih =>
      intro n hn y
      rcases Nat.lt_or_ge n N with hlt | hge
      · exact ih n hlt y
      have hnN : n = N := by omega
      subst hnN
      -- the zero budget on every stretch ending by n
      have hbud : ∀ l t, t ≤ n → ∀ a k, a + k ≤ t → k ≤ 23 + 0 →
          chargeSumT P usb sreq l (fun j => (𝓡 (0 + j)).X.base) a k ≤ 0 :=
        fun l t ht a k hak _ => Nat.le_of_eq (chargeSumT_zero P usb sreq l _ k a
          (fun j h1 h2 => by
            show chargeB P usb sreq l (𝓡 (0 + j)).X.base = 0
            rw [Nat.zero_add]
            exact ih j (by omega) l))
      apply chargeB_zero P usb sreq y _ (hsq0 n)
      rw [base_e]
      cases n with
      | zero => exact h0b1
      | succ m =>
        cases hbw : br1 P (𝓡 (m + 1)).X.x.e with
        | none => rfl
        | some w =>
          exfalso
          obtain ⟨hlw, hts, hhv⟩ := hbr1 m w hbw
          -- the response bound before m, on the prefix (the certificate at horizons <= m)
          have hcl := closeA_joint_rel_wN P win usb sreq isArm edge ftwt pett kt A0 m h0 h0rel h0a
            h0reb hwin hb hws K S (fun _ _ => 0) Rr (fun _ _ _ _ => rfl) hRr hRrT hgap
            (fun y => m' y L0 + m' y L1 + m' y L2 + m' y L3 + m' y L4 - m' y y) hK
            (fun y t hy IH hh c hc hw => hMw_edf P win usb sreq isArm edge (fun n => 𝓡 n) hRR ds Rr
              (fun _ _ => 0) hedf (m' y) (G y) (hm1 y) (hspan y) hwin y hy (hGe y) (K y) t IH hh c hc hw)
            (fun z p hlz IH hh c hc hw => hMp_edf P win usb sreq isArm edge (fun n => 𝓡 n) hRR ds Rr
              (fun _ _ => 0) hedf (m' z) (G z) (hm1 z) (hspan z) hwin z hlz (hGe z) (K z) p IH hh c hc hw)
            notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 (fun _ => 0) Rr
            (fun l t ht hl _ => hCert l t hl (hbud l t (by omega)))
            (fun l t f _ _ _ he _ => by rw [hnoend f l] at he; cases he) hwinA
          -- so w's head is valid at m: released, unarmed, lateness 0
          have hv := head_wait_certR1 P win usb sreq isArm edge ftwt pett kt A0 hok h0p hk0 h0a hW w
            hlw 0 (Rr w) (Rr w) (fun _ => 0) (fun _ _ _ => rfl) (fun j => hT w j hlw)
            (fun j => hft w j hlw) (fun f => hedge w f hlw) (hn0 w hlw) (hH0 w hlw) m
            (fun _ => hCert w m hlw (hbud w m (by omega)))
            (fun f _ he _ => by rw [hnoend f w] at he; cases he)
            (fun t' h' hwb => hcl.1 t' w h' hlw hwb) (hunA m w)
            (by
              show (𝓡 m).X.rel w + 0 ≤ (𝓡 m).X.x.e.now
              rw [rel_eq, hreb0 m w]
              simpa using hts)
          rw [hv] at hhv
          cases hhv
  exact fun n y => key (n + 1) n (by omega) y

/-- **D* on a plain program with the budget discharged**: `dstar_k6` at `B = 0`, the budget proved
(`nocharge_plain`) instead of assumed. -/
theorem dstar_k6_b0 (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (Rr : Lane → Nat → Nat)
    (hRr : ∀ y t, IsWB y (𝓡 t).X.x.e → K y ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y ≤ Rr y t)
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
    -- the plain scope: no arming, no edge, no rebase, no slot request on the run; branch 1
    -- targets only a lane released with an empty head the cycle before (the RTL's `pf_q`)
    (hunA : ∀ n y, (𝓡 n).armed y = false) (hnoend : ∀ n z, (𝓡 n).ends win z = false)
    (hreb0 : ∀ n y, (𝓡 n).X.reb y = false) (hsq0 : ∀ n, sreq (𝓡 n).X.base = none)
    (h0b1 : br1 P (𝓡 0).X.x.e = none)
    (hbr1 : ∀ n w, br1 P (𝓡 (n + 1)).X.x.e = some w →
      P.live w = true ∧ (𝓡 n).X.x.e.ts w ≤ (𝓡 n).X.x.e.now ∧ (𝓡 n).X.x.e.headValid w = false)
    -- the certificate's own arithmetic, GIVEN the zero budget (certCR_two_part at B = 0)
    (hCert : ∀ y t, P.live y = true →
      (∀ a k, a + k ≤ t → k ≤ 23 + 0 →
        chargeSumT P usb sreq y (fun n => (𝓡 (0 + n)).X.base) a k ≤ 0) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t 0
        (Rr y) (Rr y) (fun _ => 0) (fun n => rbitA (𝓡 n) y))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ y n, P.live y = true → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
      (𝓡 n).X.x.e.headValid y = true := by
  have hch := nocharge_plain P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws K S Rr hRr hRrT hgap ds hedf m G hm1 hspan hGe hK notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 hunA hnoend
    hreb0 hsq0 h0b1 hbr1 hCert hwinA
  exact dstar_k6 P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws K S Rr hRr hRrT hgap ds hedf m G hm1 hspan hGe hK notmo hut nD GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 (fun _ => 0)
    (fun y t hy _ => hCert y t hy (fun a k _ _ => Nat.le_of_eq (chargeSumT_zero P usb sreq y _ k a
      (fun j _ _ => by
        show chargeB P usb sreq y (𝓡 (0 + j)).X.base = 0
        rw [Nat.zero_add]
        exact hch j y))))
    (fun y t f _ _ he _ => by rw [hnoend f y] at he; cases he) hwinA

end

#print axioms nocharge_plain
#print axioms dstar_k6_b0

end JLane
