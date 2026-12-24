import JLane.K6RunIP
/-!
# a2/dstar re-host, stage R5 (timing part) -- `closeA_joint_rel_t` over `RunI`, and on the RTL run

`closeA_joint_rel_t_i` is `K6Timed.closeA_joint_rel_t` on any `RunI` run, with the head-valid
step taken as ONE named premise `hhead` instead of K6's certificate premises (`hok` … `hwinA`):
at an idle cycle where `y` waits, armed or released-plus-lateness, the head is valid, given the
closure's writeback bounds on every earlier cycle. That is exactly what K6's closure derives at
that point (`K6HeadClose.head_armed_wait6` for an armed lane, `K6Rel.head_wait_certR` from the
certificate otherwise, both reading only the earlier bounds), so on K6 it is a theorem
(`hhead_K6`); on the RTL-side run it is stage R3's obligation (a certificate restart at a
plain edge with the slots kept). Every other premise is `closeA_joint_rel_t`'s, verbatim.

`closeA_joint_rel_t_P` -- the same on the RTL-side run (`K6P.runBPR6`, read through `A`) with
`runI_of_P`'s three premises (no halt, no park, the no-timeout rule): **the closure's conclusion,
`now ≤ rel y + Rr y t + 2`, holds on armed windows containing plain ARMs**, given `hhead`.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **`closeA_joint_rel_t` over `RunI`, head step premised (`hhead`).** -/
theorem closeA_joint_rel_t_i (R : Nat → EngBA) (hR : RunI P win usb sreq isArm edge R)
    (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, ¬IsRet P y (R n).X.base.e → (R n).hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (R t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (R f).tmo win y = true → f < t → IsWB y (R t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (R j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (R n).armed z = true → notmo (R n) z = true →
      (R n).X.x.e.now < (R n).X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (R p1).endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) R p1 n →
      (R (p1 + n)).endsT win notmo z = true →
      (R (p1 + 1)).X.rel z + GD y z ≤ (R (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
    (hhead : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
        (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2) →
      (R t).X.x.e.st = .idle → WaitE win y (R t) →
      ((R t).armed y = true ∨ (R t).X.rel y + lat y t ≤ (R t).X.x.e.now) →
      (R t).X.x.e.headValid y = true) :
    (∀ t y, P.live y = true → IsWB y (R t).X.x.e →
      (R t).X.x.e.now ≤ (R t).X.rel y + Rr y t + 2) ∧
    (∀ p z, (R p).tmo win z = true → (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true) := by
  have hlatw : ∀ y n, (R n).hit y = false → ¬IsWB y (R n).X.x.e → lat y (n + 1) = lat y n :=
    fun y n hh hw => hlat y n (fun hr => hw (by
      have h := isWB_of_ret P y _ hr
      rwa [base_e] at h)) hh
  have key : ∀ N t, t < N →
      (∀ y, P.live y = true → IsWB y (R t).X.x.e →
        (R t).X.x.e.now ≤ (R t).X.rel y + Rr y t + 2) ∧
      (∀ z, (R t).tmo win z = true → (R t).X.x.e.now + 1 ≤ (R t).X.x.e.ts z + K z) := by
    intro N
    induction N with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
    | succ N ih =>
      intro t ht
      rcases Nat.lt_or_ge t N with htn | htn
      · exact ih t htn
      have IHw : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
          (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2 :=
        fun t' h' => (ih t' (by omega)).1
      have IHp : ∀ p, p < t → ∀ z, (R p).tmo win z = true →
          (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z := fun p h' => (ih p (by omega)).2
      have IHh : ∀ y n, n < t → P.live y = true → (R n).X.x.e.st = .idle →
          WaitE win y (R n) →
          ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
          (R n).X.x.e.headValid y = true :=
        fun y n hn hy => hhead n y hy (fun t' h' => IHw t' (by omega))
      refine ⟨fun y hy hwb => ?_, fun z htm => ?_⟩
      · exact wb_stepAR_nk_i P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb
          hws K S m G lat Rr hm1 hlatw hRr hRrT hgap hspan hG hK t IHw IHh y hy hwb
          (fun c hc => by
            have h1 := disarmAU_t_i P win usb sreq isArm edge R hR hwin notmo hut K
              (nD y) (GD y) (hspanD y) y (K y) c (fun z hzy => hGD y z hzy)
              (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · exact pick_boundAR_nk_i P win usb sreq isArm edge R hR h0 h0a h0reb hwin hb hws
          K S m G lat Rr hm1 hgap hspan hG hK z t IHw IHh (fun c hc => by
            have h1 := disarmAU_t_i P win usb sreq isArm edge R hR hwin notmo hut K
              (nD z) (GD z) (hspanD z) z (K z) c (fun l hl => hGD z l hl)
              (fun p hp l ht => IHp p (by omega) l ht)
            have h2 := hSD z
            omega) htm
  refine ⟨fun t y hy hwb => (key (t + 1) t (by omega)).1 y hy hwb,
    fun p z htm => (key (p + 1) p (by omega)).2 z htm,
    fun y n hy hst hwt hl => hhead n y hy (fun t' h' => (key (t' + 1) t' (by omega)).1) hst hwt hl⟩

variable (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- **`closeA_joint_rel_t` on the RTL-side run, plain ARMs inside** (`runI_of_P`): no halt, no
park, the no-timeout rule; the head step premised (`hhead`, stage R3's obligation); every
numeric premise as `closeA_joint_rel_t`'s, read on the RTL-side states. -/
theorem closeA_joint_rel_t_P (R : Nat → EngBP) (hR : IsRunBP6 P win usb sreq isArm edge isFT offW ntW isPark hdW R)
    (hnh : ∀ n l, (R n).halt l = false)
    (hpk : ∀ n l, (R n).parks isPark l = false)
    (hnt : ∀ n l, (R n).A.armed l = true → (R n).nt l = true →
      (R n).A.X.x.e.now < (R n).A.X.x.e.ts l)
    (h0 : (R 0).A.X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).A.X.x.e.now ≤ (R 0).A.X.rel l) (h0a : ∀ l, (R 0).A.armed l = false)
    (h0reb : ∀ l, (R 0).A.X.reb l = true → (R 0).A.X.x.e.ts l < (R 0).A.X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, ¬IsRet P y (R n).A.X.base.e → (R n).A.hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (R t).A.X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (R f).A.tmo win y = true → f < t → IsWB y (R t).A.X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (R j).A.X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (R x).A.X.x.e →
      Rr y x + 3 + (if (R x).A.X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (R x).A.X.x.e.now y ∨
      ((R x).A.arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).A.hit y = false) → (R j).A.tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (R x1).A.X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => (R n).A) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).A.X.x.e →
        (R x).A.X.x.e.now ≤ (R x).A.X.rel z + Rr z x + 2) →
      (R x1).A.X.rel z + G y z ≤ (R (x1 + n)).A.X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (R n).A.X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (R n).A.armed z = true → notmo (R n).A z = true →
      (R n).A.X.x.e.now < (R n).A.X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (R p1).A.endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => (R n).A) p1 n →
      (R (p1 + n)).A.endsT win notmo z = true →
      (R (p1 + 1)).A.X.rel z + GD y z ≤ (R (p1 + n)).A.X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
    (hhead : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').A.X.x.e →
        (R t').A.X.x.e.now ≤ (R t').A.X.rel z + Rr z t' + 2) →
      (R t).A.X.x.e.st = .idle → WaitE win y (R t).A →
      ((R t).A.armed y = true ∨ (R t).A.X.rel y + lat y t ≤ (R t).A.X.x.e.now) →
      (R t).A.X.x.e.headValid y = true) :
    (∀ t y, P.live y = true → IsWB y (R t).A.X.x.e →
      (R t).A.X.x.e.now ≤ (R t).A.X.rel y + Rr y t + 2) ∧
    (∀ p z, (R p).A.tmo win z = true → (R p).A.X.x.e.now + 1 ≤ (R p).A.X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (R n).A.X.x.e.st = .idle → WaitE win y (R n).A →
      ((R n).A.armed y = true ∨ (R n).A.X.rel y + lat y n ≤ (R n).A.X.x.e.now) →
      (R n).A.X.x.e.headValid y = true) :=
  closeA_joint_rel_t_i P win usb sreq isArm edge (fun n => (R n).A)
    (runI_of_P P win usb sreq isArm edge isFT offW ntW isPark hdW R hR hnh hpk hnt) h0 h0rel h0a h0reb hwin hb hws K S m G lat Rr hm1 hlat
    hRr hRrT hgap hspan hG hK notmo hut nD GD hspanD hGD hSD hhead

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **`hhead` holds on K6's run** from `closeA_joint_rel_t`'s certificate premises (the closure's
own third branch: `head_armed_wait6` armed, `head_wait_certR` unarmed). So `closeA_joint_rel_t_i`
on `runI_of_K6` recovers `closeA_joint_rel_t`'s conclusion: the premise class is satisfiable
exactly where the closure of record's is. -/
theorem hhead_K6 (h0a : ∀ l, (𝓡 0).armed l = false)
    (hb : BPrimeWin win) (lat Rr : Lane → Nat → Nat)
    (hlat : ∀ y n, ¬IsRet P y (𝓡 n).X.base.e → (𝓡 n).hit y = false → lat y (n + 1) = lat y n)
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
    ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓡 t').X.x.e →
        (𝓡 t').X.x.e.now ≤ (𝓡 t').X.rel z + Rr z t' + 2) →
      (𝓡 t).X.x.e.st = .idle → WaitE win y (𝓡 t) →
      ((𝓡 t).armed y = true ∨ (𝓡 t).X.rel y + lat y t ≤ (𝓡 t).X.x.e.now) →
      (𝓡 t).X.x.e.headValid y = true := by
  intro t y hy IHw _ hwt hl
  cases ha : (𝓡 t).armed y with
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

end

#print axioms hhead_K6
#print axioms closeA_joint_rel_t_i
#print axioms closeA_joint_rel_t_P

end JLane
