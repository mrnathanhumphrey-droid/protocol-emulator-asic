import JLane.K6Head
import JLane.K6HR
import JLane.K6KeepTmo
/-!
# Step 2 (12-15, Lean audit) -- the head at release, discharged on K6's armed run

Step 1 (`SchedSat`) left the closures (`K6Disarm.wb_closeA_D`, `K6HR.hR_stretchA_D`) one premise
the restricted scheduler contract does not give: `hhead`, "in an idle cycle where a live `y` waits
(`WaitE`: released, undecided, no edge), its head is valid" -- the refill-timing claim (RTL
contract `head_at_release`). This file proves it on K6's armed run from the head theorems already
proved, together with the closure, in one strong induction over time:

* **`y` unarmed at `t`** -- `K6Head.head_valid_runBT6` (L3): the head is valid at `t` given the
  certificate on the stretch that holds `t`. The certificate's response field (`CertT.hR`, every
  retirement before `t` within `K y + 3` of its `ts`) is the closure's bound at writebacks before
  `t`; its lateness field (`CertT.hlate`) is automatic at a cycle where `y` is released, with
  lateness `L = 0`. Everything else is the certificate alone (`CertC`).
* **`y` armed at `t`** -- if `t` is `y`'s timeout pick, (b′) picked a valid head
  (`head_of_tmo_bprime`). Otherwise the arming writeback `x < t` (`armed_originA`) opens a window
  with no end of `y` up to `t`: either the writeback swapped (the head valid at `x + 1`, held while
  armed: `pc1_head_heldAtT6`), or S3b's no-swap window holds to the deadline (`NoSwapWin6` with
  `d = rel - now` at `x + 1`). `y` released at `t` with its release flat while armed puts `t` past
  `23 + B`, so the refill has landed (`pc1_head_atT6`).
* **the closure** -- `wb_stepA` / `pick_boundA` use the head only in windows strictly before their
  cycle, so writebacks, picks and heads close together (`closeA_joint_head`).

Results: `head_at_release_K6` (hhead itself, on the run), `wb_closeA_D_head` and
`hR_stretchA_D_head` (the closures with no `hhead`).

**Scope.** `L = 0` is the D* claim: the certificate prices no lateness on this lane. A word the
certificate makes late (`lane_cert.certificate`'s `lat[w] > 0`: its refill lands after its
release) has, on the RTL, a released waiting lane with an empty head -- `hhead` is false there and
neither the hhead closures nor these apply to that program.
-/
namespace JLane

/-- `CertT` less its two run-side fields: `hR` (the response bound, from the closure) and `hlate`
(the lateness at the stretch's end, from the release). What is left is the certificate's alone. -/
structure CertC (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
    (sreq : EngB → Option Lane) (y : Lane) (τ : Nat → EngB) (T B : Nat) (Rr Z L : Nat → Nat) :
    Prop where
  hB : ∀ a m, a + m ≤ T → m ≤ 23 + B → chargeSumT P usb sreq y τ a m ≤ B
  hZ0 : ∀ x, x < T → IsRet P y (τ x).e → Rr x ≤ Z x
  hZF : ∀ x, x < T → IsRet P y (τ x).e → NpfAt y (τ x).e → Rr x + DSTAR + B ≤ Z x
  hZC : ∀ x x2, x2 < T → ConsecT P y τ x x2 → Z x + DSTAR + B ≤ rdT y τ x x2 + Z x2
  hZS0 : ∀ w0, w0 < T → IsRet P y (τ w0).e → cntT τ (fun z => IsRet P y z.e) w0 = 0 →
    (τ 0).held y = 1 → (τ 0).e.now + DSTAR + B ≤ (τ w0).e.ts y + Z w0 + 3
  hHD : ∀ x, x < T → IsRet P y (τ x).e → NpfAt y (τ x).e →
    Rr x + HEAD_SLACK + B ≤ gpT P y τ x + L x
  hHN : ∀ x x2, x2 < T → ConsecT P y τ x x2 →
    Z x + HEAD_SLACK + B ≤ rdT y τ x x2 + gpT P y τ x2 + L x2
  hHS0 : ∀ w0, w0 < T → IsRet P y (τ w0).e → cntT τ (fun z => IsRet P y z.e) w0 = 0 →
    (τ 0).held y = 1 → (τ 0).e.now + HEAD_SLACK + B ≤ (τ w0).e.ts y + gpT P y τ w0 + L w0 + 3

/-- The certificate with the two run-side fields is `CertT`. -/
theorem CertC.toCertT {P : Program} {win : Engine → Option Lane} {usb : Option Lane}
    {sreq : EngB → Option Lane} {y : Lane} {τ : Nat → EngB} {T B : Nat} {Rr Z L : Nat → Nat}
    (h : CertC P win usb sreq y τ T B Rr Z L)
    (hR : ∀ x, x < T → IsRet P y (τ x).e → (τ x).e.now ≤ (τ x).e.ts y + Rr x + 2)
    (hlate : ∀ x, x < T → IsRet P y (τ x).e →
      cntT τ (fun z => IsRet P y z.e) (x + 1) = cntT τ (fun z => IsRet P y z.e) T →
      (τ T).e.ts y + L x ≤ (τ T).e.now) :
    CertT P win usb sreq y τ T B Rr Z L :=
  ⟨hR, h.hB, h.hZ0, h.hZF, h.hZC, h.hZS0, h.hHD, h.hHN, h.hHS0, hlate⟩

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **The head of an armed, waiting lane** (the FT window). At a cycle `t` where `y` is armed and
waits (`WaitE`), its head is valid: at its own timeout pick by (b′); otherwise from the window its
arming writeback `x` opened -- swapped (valid at `x + 1`, held), or S3b's no-swap window to the
deadline, which `t` is past because `y` is released at `t` and its release is flat while armed. -/
theorem head_armed_wait6 (hb : BPrimeWin win) (h0a : ∀ l, (𝓡 0).armed l = false)
    (hW : ∀ j, Wf6 (𝓡 j).X) (y : Lane) (hy : P.live y = true)
    (hwinA : ∀ x t, x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now))
    (t : Nat) (harm : (𝓡 t).armed y = true) (hwt : WaitE win y (𝓡 t)) :
    (𝓡 t).X.x.e.headValid y = true := by
  have hRR : IsRunBT6 P win usb sreq isArm edge (fun n => 𝓡 n) :=
    isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0
  have hshift : ∀ a b, (𝓡 (a + b)) =
      runBT6 P win usb sreq isArm edge ftwt pett kt b (𝓡 a) := fun a b =>
    runBT6_add P win usb sreq isArm edge ftwt pett kt a b A0
  cases htm : (𝓡 t).tmo win y with
  | true => exact head_of_tmo_bprime win hb _ y htm
  | false =>
  obtain ⟨x, hxt, harms, -, hpers⟩ :=
    armed_originA P win usb sreq isArm edge (fun n => 𝓡 n) hRR y (h0a y) t harm
  have hnc0 : ArmNCA A0 := armNCA_of_unarmed A0 h0a
  have hnc : ∀ n, ArmNCA (𝓡 n) := fun n =>
    armNCA_run6 P win usb sreq isArm edge ftwt pett kt n A0 hnc0
  -- no end of `y` on `(x, t)`
  have hend : ∀ n, x < n → n < t → (𝓡 n).ends win y = false := fun n h1 h2 => by
    have := runA_ends_false P win usb sreq isArm edge (fun n => 𝓡 n) hRR y n
      (hpers (n + 1) (by omega) (by omega))
    unfold EngBA.ends
    rw [this.1, this.2]
    rfl
  have harm1 : (𝓡 (x + 1)).armed y = true := hpers (x + 1) (by omega) (by omega)
  have hfl : ∀ j, j < t - (x + 1) →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j (𝓡 (x + 1))).ends win y = false := by
    intro j hj
    rw [← hshift]
    exact hend _ (by omega) (by omega)
  have hWw : ∀ j, j ≤ t - (x + 1) →
      Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j (𝓡 (x + 1))).X := by
    intro j _
    rw [← hshift]
    exact hW _
  have et : (runBT6 P win usb sreq isArm edge ftwt pett kt (t - (x + 1)) (𝓡 (x + 1))) = 𝓡 t := by
    rw [← hshift, show x + 1 + (t - (x + 1)) = t by omega]
  rcases hwinA x t hxt harms hpers hwt.1 with hv | ⟨B, hNS⟩
  · -- swap: valid from the start of the window, held while armed
    have h := pc1_head_heldAtT6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) (t - (x + 1))
      hWw (hnc _) harm1 hfl hv
    rwa [et] at h
  · -- no swap: the release is flat over the window, so `t` is past `23 + B`
    obtain ⟨hd, hh, hb0, hpet, hsp, hB⟩ := hNS
    have hflat : ∀ i, x + 1 + i ≤ t → (𝓡 (x + 1 + i)).X.rel y = (𝓡 (x + 1)).X.rel y := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have he := hend (x + 1 + i) (by omega) (by omega)
        have he' := he
        unfold EngBA.ends at he'
        simp only [Bool.or_eq_false_iff] at he'
        have hnw : ¬IsWB y (𝓡 (x + 1 + i)).X.x.e := fun h =>
          hnc (x + 1 + i) y (hpers (x + 1 + i) (by omega) (by omega)) ⟨by rw [h.1]; decide, h.2⟩
        have hq := (runA_rel_step_q P win usb sreq isArm edge (fun n => 𝓡 n) hRR y (x + 1 + i)
          he'.2 he).2 hnw
        rw [show x + 1 + (i + 1) = x + 1 + i + 1 by omega]
        exact hq.trans (ih (by omega))
    have hr := hflat (t - (x + 1)) (by omega)
    rw [show x + 1 + (t - (x + 1)) = t by omega] at hr
    have hnt := runA_now P win usb sreq isArm edge (fun n => 𝓡 n) hRR t
    have hnx := runA_now P win usb sreq isArm edge (fun n => 𝓡 n) hRR (x + 1)
    have hrel := hwt.1
    have hd' : 23 + B < t - (x + 1) := by
      simp only at hnt hnx
      omega
    have h := pc1_head_atT6 P win usb sreq isArm edge ftwt pett kt y hy (𝓡 (x + 1)) B
      (t - (x + 1)) hd' hWw (hnc _) harm1 hfl hh hb0 hpet hsp hB
    rwa [et] at h

/-- **The head of an unarmed, waiting lane** (L3 with the run-side certificate fields supplied).
At a cycle `t` where `y` is unarmed and released, its head is valid, given the certificate less
`hR` / `hlate` on the stretch holding `t` (`CertC`, response `Rr = K + 1`, lateness `L = 0`) and
the response bound at `y`'s writebacks before `t` (`IHw`). -/
theorem head_wait_cert6 (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan)
    (hk0 : A0.X.pkill = false) (h0a : ∀ l, (𝓡 0).armed l = false)
    (hW : ∀ j, Wf6 (𝓡 j).X) (y : Lane) (hy : P.live y = true) (K B : Nat) (Z : Nat → Nat)
    (hT : ∀ j, TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
      (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ j, ftwt (𝓡 j).X.x.e.now y = true → (𝓡 j).arms P isArm y = true)
    (hedge : ∀ f, (𝓡 f).ends win y = true →
      (𝓡 f).X.base.hasEdge y (kt (𝓡 f).X.x.e.now y) = true)
    (hn0 : A0.X.x.e.headValid y = false → A0.X.sedge y (!A0.X.x.e.sel y) = false)
    (hH0 : A0.X.base.held y = 1 ∨ A0.X.base.held y = 2)
    (hC0 : ∀ t, (∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t B
        (fun _ => K + 1) Z (fun _ => 0))
    (hCf : ∀ t f, f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertC P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) B (fun _ => K + 1) (fun n => Z (f + 3 + n)) (fun _ => 0))
    (t : Nat) (IHw : ∀ t', t' < t → IsWB y (𝓡 t').X.x.e →
      (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel y + K + 2)
    (hwt : WaitE win y (𝓡 t)) (hun : (𝓡 t).armed y = false) :
    (𝓡 t).X.x.e.headValid y = true := by
  have hnc0 : ArmNCA A0 := armNCA_of_unarmed A0 h0a
  have hlt : (𝓡 t).X.x.e.ts y ≤ (𝓡 t).X.x.e.now :=
    Nat.le_trans (EngBK.ts_le_rel _ y) hwt.1
  -- `CertT.hR` on a stretch ending at `t`
  have hRs : ∀ s T, s + T = t → ∀ x, x < T →
      IsRet P y ((fun n => (𝓡 (s + n)).X.base) x).e →
      ((fun n => (𝓡 (s + n)).X.base) x).e.now ≤
        ((fun n => (𝓡 (s + n)).X.base) x).e.ts y + (fun _ => K + 1) x + 2 := by
    intro s T hsT x hx hret
    simp only [base_e] at hret ⊢
    have h := IHw (s + x) (by omega) (isWB_of_ret P y _ hret)
    rw [rel_eq] at h
    split at h <;> omega
  rcases head_valid_runBT6 P win usb sreq isArm edge ftwt pett kt A0 hok h0p hk0 hnc0 y hy t B
      (fun _ => K + 1) Z (fun _ => 0) (fun j _ => hW j) (fun j _ => hT j) (fun j _ => hft j)
      (fun f _ => hedge f) hn0 hH0
      (fun hq => (hC0 t hq).toCertT (hRs 0 t (Nat.zero_add t)) (fun _ _ _ _ => by
        show (𝓡 (0 + t)).X.base.e.ts y + 0 ≤ (𝓡 (0 + t)).X.base.e.now
        rw [base_e, Nat.zero_add]
        omega))
      (fun f hf he hq => (hCf t f hf he hq).toCertT (hRs (f + 3) (t - (f + 3)) (by omega))
        (fun _ _ _ _ => by
          show (𝓡 (f + 3 + (t - (f + 3)))).X.base.e.ts y + 0 ≤
            (𝓡 (f + 3 + (t - (f + 3)))).X.base.e.now
          rw [base_e, show f + 3 + (t - (f + 3)) = t by omega]
          omega)) with h | h
  · exact h
  · rw [hun] at h; cases h

/-- **The joint closure with the head** (step 2): every writeback within `K y + 2` of its release,
every timeout pick within `K z - 1` of its deadline, and every live lane waiting in an idle cycle
holding a valid head -- in one strong induction over time. `closeA_joint`'s premises less
`hhead`, plus the head's: the run's contracts (`hok`, `hW`, `hT`, `hft`, `hedge`), the start
(`h0p`, `hk0`, `hn0`, `hH0`), the certificate on each stretch with lateness 0 (`hC0`, `hCf`) and
each arming window's refill (`hwinA`). -/
theorem closeA_joint_head (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (𝓡 n).armed (𝓡 n).X.x.e)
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
      · exact wb_stepA P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0rel h0a h0reb hwin hb
          hws hK11 K S m G hm1 hgap hspan hG hK t IHw IHh y hy hwb (fun c hc => by
            have h1 := disarmA P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K nD GD hnD1
              hspanD y (K y) c (fun z hzy => hGD y z hzy) (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · exact pick_boundA P win usb sreq isArm edge (fun n => 𝓡 n) hRR h0 h0a h0reb hwin hb hws
          hK11 K S m G hm1 hgap hspan hG hK z t IHw IHh (fun c hc => by
            have h1 := disarmA P win usb sreq isArm edge (fun n => 𝓡 n) hRR hwin K nD GD hnD1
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


/-- **The head at release, on K6's armed run** (`hhead`, RTL contract `head_at_release`,
discharged): in an idle cycle where a live lane waits -- released, undecided, no edge -- its head
is valid. Premises: `closeA_joint_head`'s. -/
theorem head_at_release_K6 (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (𝓡 n).armed (𝓡 n).X.x.e)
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
  (closeA_joint_head P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws hK11
      K S m G hm1 hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc
      Zc hC0 hCf hwinA).2.2

/-- **`wb_closeA_D` with no `hhead`** (step 2): every writeback of a live lane on K6's armed run
lands within `K y + 2` of its release. The head at release is proved alongside
(`closeA_joint_head`), from the certificate with lateness 0 and each arming window's refill. -/
theorem wb_closeA_D_head (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (𝓡 n).armed (𝓡 n).X.x.e)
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
  (closeA_joint_head P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws hK11
      K S m G hm1 hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc
      Zc hC0 hCf hwinA).1

/-- **`hR_stretchA_D` with no `hhead`**: `CertT.hR` on any stretch of K6's armed run, from
`wb_closeA_D_head`. -/
theorem hR_stretchA_D_head (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hK11 : ∀ n, K11At P win (𝓡 n).armed (𝓡 n).X.x.e)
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
    (fun t hwb => (closeA_joint_head P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws hK11
      K S m G hm1 hgap hspan hG hK nD GD hnD1 hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc
      Zc hC0 hCf hwinA).1 t y hy hwb) s T

end

#print axioms head_armed_wait6
#print axioms head_wait_cert6
#print axioms closeA_joint_head
#print axioms head_at_release_K6
#print axioms wb_closeA_D_head
#print axioms hR_stretchA_D_head

end JLane
