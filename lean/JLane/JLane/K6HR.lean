import JLane.K6Disarm
import JLane.K6Keep
/-!
# S6 B3 -- L4's `hR` on a stretch of K6's armed run (12-06)

On the old engine `ComposeB.hR_stretch` built `CertT.hR` (a retirement within `Rr + 2` of its
`ts`) stretch by stretch from `RespWinB.wb_bound_winBK_fl`, which needed the stretch's start
release (`hstart`, `hstart_after_flush`) and no flush from `s - 2`.

On K6 the response bound is closed over the WHOLE run: `K6Close.wb_closeA` / `K6Disarm.wb_closeA_D`
give every writeback of a live lane within `K y + 2` of its release (`rel = ts + reb`), with the
certificate's span and scheduler premises and no stretch condition. So on K6:

* `hR_stretchA` -- for ANY stretch (start `s`, length `T`), `CertT.hR` holds with
  `Rr x = K y + reb` at `s + x`, given the run-wide bound (the conclusion of `wb_closeA_D`);
* `hR_stretchA_D` -- the same with the bound taken from `wb_closeA_D` itself.

`hstart_after_flush` has no K6 counterpart to prove: the run-wide bound needs no start release.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **`CertT.hR` on any stretch of a run, from a run-wide response bound** (S6 B3 on K6). -/
theorem hR_stretchA (R : Nat → EngBA) (y : Lane) (K : Lane → Nat)
    (hbound : ∀ t, IsWB y (R t).X.x.e → (R t).X.x.e.now ≤ (R t).X.rel y + K y + 2)
    (s T : Nat) :
    ∀ x, x < T → IsRet P y ((fun n => (R (s + n)).X.base) x).e →
      ((fun n => (R (s + n)).X.base) x).e.now ≤
        ((fun n => (R (s + n)).X.base) x).e.ts y
          + (K y + (if (R (s + x)).X.reb y = true then 1 else 0)) + 2 := by
  intro x _ hret
  simp only [base_e] at hret ⊢
  have h := hbound (s + x) (isWB_of_ret P y _ hret)
  unfold EngBK.rel at h
  omega

/-- **`CertT.hR` on any stretch, with the bound from `wb_closeA_D`** (the per-lane closure with the
disarm count discharged): the same premises as `wb_closeA_D`, for a live `y`. -/
theorem hR_stretchA_D (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
    (h0 : (R 0).X.x.e.st = .idle)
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
    (hSD : ∀ y, nD L0 + nD L1 + nD L2 + nD L3 + nD L4 - nD y ≤ S y)
    (y : Lane) (hy : P.live y = true) (s T : Nat) :
    ∀ x, x < T → IsRet P y ((fun n => (R (s + n)).X.base) x).e →
      ((fun n => (R (s + n)).X.base) x).e.now ≤
        ((fun n => (R (s + n)).X.base) x).e.ts y
          + (K y + (if (R (s + x)).X.reb y = true then 1 else 0)) + 2 :=
  hR_stretchA P R y K
    (fun t hwb => wb_closeA_D P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin
      hb hws hhead hK11 K S m G hm1 hgap hspan hG hK nD GD hnD1 hspanD hGD hSD t y hy hwb) s T

end

end JLane

#print axioms JLane.hR_stretchA
#print axioms JLane.hR_stretchA_D
