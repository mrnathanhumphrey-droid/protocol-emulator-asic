import JLane.K6HeadP
/-!
# a2/dstar re-host, stage R3 (d) continued -- `hhead`'s armed half on the RTL-side run

`hhead_P` premises the armed half (`hArm`). K6 proves it (`K6HeadClose.head_armed_wait6`) from
the arming writeback `x` behind the armed cycle: swapped (head valid at `x + 1`, held while armed:
`pc1_head_heldAtT6`) or S3b's no-swap window (`NoSwapWin6`: the refill lands within `23 + B`,
`pc1_head_atT6`), the release past it.

Here the holding part is proved on the RTL-side run (`head_armed_heldP`: once valid inside the
armed window, the head stays valid to any later armed cycle -- armed lanes neither retire nor
flush, `head_stayP`), and the armed half reduces to ONE premise per arming, `hNS`: **by the time
the armed lane is released, its head has been valid at some cycle of the armed window** (K6's swap
case: `x + 1`; its no-swap case: `pc1_headT6`'s capture `c ≤ 23 + B < release`). The port of
`pc1_headT6` to `runBPR6` is what remains owed for it.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

section run
variable (R : Nat → EngBP) (hR : IsRunBP6 P win usb sreq isArm edge isFT offW ntW isPark hdW R)
include hR

/-- **The head held through an armed window** on the RTL-side run: valid at `c`, `y` armed on
`[c, t]` (so no end of its arming before `t`, no writeback of `y`): valid at `t`. -/
theorem head_armed_heldP (h0 : (R 0).A.X.x.e.st = .idle) (hnh : ∀ n l, (R n).halt l = false)
    (y : Lane) (c t : Nat) (hct : c ≤ t) (harm : ∀ j, c ≤ j → j ≤ t → (R j).A.armed y = true)
    (hv : (R c).A.X.x.e.headValid y = true) : (R t).A.X.x.e.headValid y = true := by
  have key : ∀ i, c + i ≤ t → (R (c + i)).A.X.x.e.headValid y = true := by
    intro i
    induction i with
    | zero => intro _; exact hv
    | succ i ih =>
      intro hi
      have ha := harm (c + i) (by omega) (by omega)
      have ha1 := harm (c + i + 1) (by omega) (by omega)
      obtain ⟨hh, htm⟩ := runP_ends_false P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y
        (c + i) ha1
      have hfl : (R (c + i)).fl win y = false := by
        apply flP_of_ends
        unfold EngBP.ends
        rw [hh, htm]
        rfl
      have hnr : ¬RetL P (R (c + i)).A.X.x y := fun hr => by
        have := runP_armed_wb P win usb sreq isArm edge isFT offW ntW isPark hdW R hR h0 y (c + i)
          ⟨hr.1, hr.2.1.symm⟩
        rw [ha] at this
        cases this
      obtain ⟨wd, ftw, pet, k, h⟩ := hR (c + i)
      rw [show c + (i + 1) = c + i + 1 by omega, h]
      exact (head_stayP P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R (c + i)) y
        (hnh (c + i)) hfl hnr (ih (by omega))).2
  have h := key (t - c) (by omega)
  rwa [show c + (t - c) = t by omega] at h

/-- **`hhead`'s armed half on the RTL-side run**, from `hNS` (per arming: the head valid at some
cycle of the armed window by the release). -/
theorem head_armed_waitP (h0 : (R 0).A.X.x.e.st = .idle) (h0a : ∀ l, (R 0).A.armed l = false)
    (hnh : ∀ n l, (R n).halt l = false) (y : Lane)
    (hNS : ∀ x t, x < t → ((R x).A.arms P isArm y || (R x).parks isPark y) = true →
      (∀ j, x < j → j ≤ t → (R j).A.armed y = true) → (R t).A.X.rel y ≤ (R t).A.X.x.e.now →
      ∃ c, x < c ∧ c ≤ t ∧ (R c).A.X.x.e.headValid y = true)
    (t : Nat) (ha : (R t).A.armed y = true) (hrel : (R t).A.X.rel y ≤ (R t).A.X.x.e.now) :
    (R t).A.X.x.e.headValid y = true := by
  obtain ⟨x, hxt, hm, -, hpers⟩ :=
    armed_originP P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y (h0a y) t ha
  obtain ⟨c, hxc, hct, hv⟩ := hNS x t hxt hm hpers hrel
  exact head_armed_heldP P win usb sreq isArm edge isFT offW ntW isPark hdW R hR h0 hnh y c t hct
    (fun j h1 h2 => hpers j (by omega) h2) hv

end run

variable (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)

local notation "𝓟" j:max =>
  runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B0

/-- **`hhead_P`'s `hArm` premise from `hNS`** on the concrete RTL-side run: plug into
`hhead_P` / `closeA_joint_rel_t_PH`. -/
theorem hArm_of_NS (h0 : (𝓟 0).A.X.x.e.st = .idle) (h0a : ∀ l, (𝓟 0).A.armed l = false)
    (hnh : ∀ n l, (𝓟 n).halt l = false) (Rr : Lane → Nat → Nat)
    (hNS : ∀ y x t, P.live y = true → x < t →
      ((𝓟 x).A.arms P isArm y || (𝓟 x).parks isPark y) = true →
      (∀ j, x < j → j ≤ t → (𝓟 j).A.armed y = true) → (𝓟 t).A.X.rel y ≤ (𝓟 t).A.X.x.e.now →
      ∃ c, x < c ∧ c ≤ t ∧ (𝓟 c).A.X.x.e.headValid y = true) :
    ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 t).A.X.x.e.st = .idle → WaitE win y (𝓟 t).A → (𝓟 t).A.armed y = true →
      (𝓟 t).A.X.x.e.headValid y = true :=
  fun t y hy _ _ hwt ha =>
    head_armed_waitP P win usb sreq isArm edge isFT offW ntW isPark hdW (fun n => 𝓟 n)
      (isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0)
      h0 h0a hnh y (fun x t' hx hm hp hr => hNS y x t' hy hx hm hp hr) t ha hwt.1

end

#print axioms head_armed_heldP
#print axioms head_armed_waitP
#print axioms hArm_of_NS

end JLane
