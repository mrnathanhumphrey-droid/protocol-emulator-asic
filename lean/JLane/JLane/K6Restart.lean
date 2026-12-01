import JLane.K6Spacing
import JLane.K6Free
import JLane.K6Tmo
/-!
# S6 hZS + the restart's release, batch B2 -- the restart's start conditions on K6 (12-01)

K6's counterparts of `RestartZS.start_rel_runBK`, `hZS0_runBK`, `hHS0_runBK`: the two start
conditions `CertT.hZS0` / `CertT.hHS0` on the stretch from `f + 3` after an end of `y`'s arming at
`f`, derived from check 20's restart margins.

The old run's flush always rebased `y`'s release to `now_f + 1` (K4). On K6 an end is an edge or a
timeout, and they differ:

* **edge** (`hit`): the flush rebases the release to `now_f + 1`, and it stays past that for the
  rest of the run (`K6Free.rel_after_hitA`) -- the old fact, with no stretch premise at all;
* **timeout** (`tmo`): `keepTs` keeps `ts` and the rebase bit, so the release after the timeout is
  the release before it (`K6Tmo.runA_rel_tmo`), and the timeout fires at a pick with `ts ≤ now`:
  the release can lie before `now_f + 1`. How far is not a stretch fact.

So the start condition carries a **lag** `lag` with `hlag`: on a timeout,
`now_f + 1 ≤ rel_f + lag`. `start_relT6`: `now (f + 3) ≤ rel (f + 3 + w) + 2 + lag`. The margins
`hZS0_runBT6` / `hHS0_runBT6` ask check 20's margin plus `lag`; at `lag = 0` (every edge restart,
and a timeout at its own release) they are check 20's margins unchanged. Whether check 20's figures
take a timeout lag is a ruling point (Wilson), not set here.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **The release at the restart on K6**: after an end of `y`'s arming at `f` with none after it
before `f + 3 + w`, `y`'s release is at least the stretch's start less `2 + lag`, where `lag` is
`0` after an edge and bounds the timeout's lag behind the release (`hlag`). -/
theorem start_relT6 (y : Lane) (f lag : Nat) (he : (𝓡 f).ends win y = true)
    (hlag : (𝓡 f).tmo win y = true → (𝓡 f).X.x.e.now + 1 ≤ (𝓡 f).X.rel y + lag)
    (w : Nat) (hlast : ∀ j, f < j → j < f + 3 + w → (𝓡 j).ends win y = false) :
    (𝓡 (f + 3)).X.x.e.now ≤ (𝓡 (f + 3 + w)).X.rel y + 2 + lag := by
  have hR := isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0
  have hnow : ∀ n, (𝓡 n).X.x.e.now = A0.X.x.e.now + n := fun n =>
    runA_now P win usb sreq isArm edge _ hR n
  rw [hnow (f + 3)]
  cases hh : (𝓡 f).hit y
  · -- a timeout: the release is kept, then never decreases
    have ht : (𝓡 f).tmo win y = true := by
      have h := he
      unfold EngBA.ends at h
      rw [hh] at h
      simpa using h
    have r1 : (𝓡 (f + 1)).X.rel y = (𝓡 f).X.rel y :=
      runA_rel_tmo P win usb sreq isArm edge _ hR y f ht
    have m : (𝓡 (f + 1)).X.rel y ≤ (𝓡 (f + 1 + (2 + w))).X.rel y :=
      runA_rel_mono_nohit P win usb sreq isArm edge _ hR y (f + 1) (2 + w) (fun i hi => by
        have h := hlast (f + 1 + i) (by omega) (by omega)
        unfold EngBA.ends at h
        simp only [Bool.or_eq_false_iff] at h
        exact h.1)
    rw [show f + 1 + (2 + w) = f + 3 + w by omega] at m
    have hl := hlag ht
    rw [hnow f] at hl
    omega
  · -- an edge: the release is past the edge cycle for the rest of the run
    have h : (𝓡 f).X.x.e.now + 1 ≤ (𝓡 (f + 1 + (2 + w))).X.rel y :=
      rel_after_hitA P win usb sreq isArm edge _ hR y f hh (2 + w)
    rw [show f + 1 + (2 + w) = f + 3 + w by omega, hnow f] at h
    omega

/-- **`hZS0` on K6's armed run** (`RestartZS.hZS0_runBK`), from check 20's margin
`D* + B ≤ Z w₀ + 1` plus the restart's lag (`0` after an edge). -/
theorem hZS0_runBT6 (y : Lane) (f t lag : Nat) (hft : f + 3 ≤ t) (he : (𝓡 f).ends win y = true)
    (hlag : (𝓡 f).tmo win y = true → (𝓡 f).X.x.e.now + 1 ≤ (𝓡 f).X.rel y + lag)
    (hlast : ∀ j, f < j → j < t → (𝓡 j).ends win y = false)
    (B : Nat) (Z : Nat → Nat)
    (hzm : ∀ w0, w0 < t - (f + 3) →
      IsRet P y ((fun n => (𝓡 (f + 3 + n)).X.base) w0).e →
      cntT (fun n => (𝓡 (f + 3 + n)).X.base) (fun z => IsRet P y z.e) w0 = 0 →
      DSTAR + B + lag + (if (𝓡 (f + 3 + w0)).X.reb y = true then 1 else 0) ≤ Z w0 + 1) :
    ∀ w0, w0 < t - (f + 3) →
      IsRet P y ((fun n => (𝓡 (f + 3 + n)).X.base) w0).e →
      cntT (fun n => (𝓡 (f + 3 + n)).X.base) (fun z => IsRet P y z.e) w0 = 0 →
      ((fun n => (𝓡 (f + 3 + n)).X.base) 0).held y = 1 →
      ((fun n => (𝓡 (f + 3 + n)).X.base) 0).e.now + DSTAR + B
        ≤ ((fun n => (𝓡 (f + 3 + n)).X.base) w0).e.ts y + Z w0 + 3 := by
  intro w0 hw0 hret hc _
  have hr := start_relT6 P win usb sreq isArm edge ftwt pett kt A0 y f lag he hlag w0
    (fun j h1 h2 => hlast j h1 (by omega))
  have hz := hzm w0 hw0 hret hc
  show (𝓡 (f + 3 + 0)).X.base.e.now + DSTAR + B ≤ (𝓡 (f + 3 + w0)).X.base.e.ts y + Z w0 + 3
  rw [Nat.add_zero]
  unfold EngBK.rel at hr
  simp only [base_e] at hr ⊢
  omega

/-- **`hHS0` on K6's armed run** (`RestartZS.hHS0_runBK`), from check 20's margin
`HEAD_SLACK + B ≤ gp w₀ + L w₀ + 1` plus the restart's lag (`0` after an edge). -/
theorem hHS0_runBT6 (y : Lane) (f t lag : Nat) (hft : f + 3 ≤ t) (he : (𝓡 f).ends win y = true)
    (hlag : (𝓡 f).tmo win y = true → (𝓡 f).X.x.e.now + 1 ≤ (𝓡 f).X.rel y + lag)
    (hlast : ∀ j, f < j → j < t → (𝓡 j).ends win y = false)
    (B : Nat) (L : Nat → Nat)
    (hhm : ∀ w0, w0 < t - (f + 3) →
      IsRet P y ((fun n => (𝓡 (f + 3 + n)).X.base) w0).e →
      cntT (fun n => (𝓡 (f + 3 + n)).X.base) (fun z => IsRet P y z.e) w0 = 0 →
      HEAD_SLACK + B + lag + (if (𝓡 (f + 3 + w0)).X.reb y = true then 1 else 0)
        ≤ gpT P y (fun n => (𝓡 (f + 3 + n)).X.base) w0 + L w0 + 1) :
    ∀ w0, w0 < t - (f + 3) →
      IsRet P y ((fun n => (𝓡 (f + 3 + n)).X.base) w0).e →
      cntT (fun n => (𝓡 (f + 3 + n)).X.base) (fun z => IsRet P y z.e) w0 = 0 →
      ((fun n => (𝓡 (f + 3 + n)).X.base) 0).held y = 1 →
      ((fun n => (𝓡 (f + 3 + n)).X.base) 0).e.now + HEAD_SLACK + B
        ≤ ((fun n => (𝓡 (f + 3 + n)).X.base) w0).e.ts y
          + gpT P y (fun n => (𝓡 (f + 3 + n)).X.base) w0 + L w0 + 3 := by
  intro w0 hw0 hret hc _
  have hr := start_relT6 P win usb sreq isArm edge ftwt pett kt A0 y f lag he hlag w0
    (fun j h1 h2 => hlast j h1 (by omega))
  have hh := hhm w0 hw0 hret hc
  show (𝓡 (f + 3 + 0)).X.base.e.now + HEAD_SLACK + B
    ≤ (𝓡 (f + 3 + w0)).X.base.e.ts y
      + gpT P y (fun n => (𝓡 (f + 3 + n)).X.base) w0 + L w0 + 3
  rw [Nat.add_zero]
  unfold EngBK.rel at hr
  simp only [base_e] at hr ⊢
  omega

/-- **After an edge the lag is 0**: `hlag` holds vacuously (an edge is not a timeout). -/
theorem hlag_hitT6 (y : Lane) (f : Nat) (hh : (𝓡 f).hit y = true) :
    (𝓡 f).tmo win y = true → (𝓡 f).X.x.e.now + 1 ≤ (𝓡 f).X.rel y + 0 := by
  intro ht
  rw [hit_tmo_excl (𝓡 f) win y hh] at ht
  exact absurd ht (by decide)

end

#print axioms start_relT6
#print axioms hZS0_runBT6
#print axioms hHS0_runBT6
#print axioms hlag_hitT6

end JLane
