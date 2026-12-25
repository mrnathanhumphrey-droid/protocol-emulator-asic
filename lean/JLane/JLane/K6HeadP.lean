import JLane.K6PlainP
import JLane.K6CloseP
/-!
# a2/dstar re-host, stage R3 (d) -- `hhead` on the RTL-side run, by the last event of `y`

`closeA_joint_rel_t_P` premises `hhead` (the head of an idle-cycle waiting lane is valid). On K6
it is `hhead_K6`: armed -> `head_armed_wait6`; unarmed -> `head_wait_certR`, which cuts the run at
`y`'s last event before `t` (an end of its arming, or an FT writeback) and restarts a certified
trajectory at `f + 3` after the flush. On the RTL-side run (`K6P.runBPR6`) the cut has one more
kind of end:

* **no event** -- the stretch from 0 (`hC0`);
* **an FT writeback at `f`, no end after** -- `y` is armed from `f + 1` to `t` (`armedP_arm`,
  `armedP_keep`): not the unarmed case;
* **an FT end at `f`** (edge or timeout, `fl`): the flush keeps the edge word (`head_flushP1`, K1:
  `hedge`), held over `f + 1`, `f + 2` (`y` armed at `f`: not mid-dispatch, `runP_notmid`), the
  stretch from `f + 3` (`hCf`) -- K6's restart;
* **a plain edge at `f`** (`pe`): no flush; the head at `f` (`hK1`, the counterpart of K1 at a
  plain edge) is kept to `f + 1` (`head_plain_edge1`), the stretch from `f + 1` with the slots as
  held (`hCp`; start terms `K6PlainP.plain_start_terms`);
* **a plain timeout** -- the lane halts (`runP_halt_ph`): excluded by `hnh`.

`hhead_P` discharges the UNARMED half of `hhead` on the RTL run from these, the stretch conditions
at the three restart points (`StretchR`: K6StretchW's three on the RTL states -- K6 proves them
from `TagProv` in `K6StretchRun`, the port is owed) and the armed half `hArm` as a premise (K6:
`head_armed_wait6`; port owed). `closeA_joint_rel_t_PH` is `closeA_joint_rel_t_P` with `hhead`
replaced by them.
-/
namespace JLane

/-- An arming that ends was armed (RTL-side). -/
theorem endsP_armed (B : EngBP) (win : Engine → Option Lane) (l : Lane)
    (h : B.ends win l = true) : B.A.armed l = true := by
  cases ha : B.A.armed l
  · simp [EngBP.ends, EngBP.tmo, EngBA.hit, EngBA.tmo, ha] at h
  · rfl

/-- No end, no edge (RTL-side). -/
theorem hitP_of_ends (B : EngBP) (win : Engine → Option Lane) (l : Lane)
    (h : B.ends win l = false) : B.A.hit l = false := by
  unfold EngBP.ends at h
  simp only [Bool.or_eq_false_iff] at h
  exact h.1

/-- No end, no flush (RTL-side). -/
theorem flP_of_ends (B : EngBP) (win : Engine → Option Lane) (l : Lane)
    (h : B.ends win l = false) : B.fl win l = false := by
  unfold EngBP.fl
  rw [h]
  rfl

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- **The flush keeps the edge word as the head** (K1) on the RTL step: an FT end of `y`. -/
theorem head_flushP1 (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP) (y : Lane)
    (hfl : B.fl win y = true)
    (hk : B.A.X.base.hasEdge y (k y) = true) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.headValid y
      = true := by
  unfold Engine.headValid
  rw [stP_sel P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y, if_pos hfl,
    stP_actv P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y _, if_pos hfl, hk]
  simp

section run
variable (R : Nat → EngBP) (hR : IsRunBP6 P win usb sreq isArm edge isFT offW ntW isPark hdW R)
include hR

/-- **A restart anywhere**: the head valid at `s`, the stretch's conditions from `s` and the
certificate on it give the head at `s + T` (`head_after_plain_edgeP` without the edge). -/
theorem head_restartP (hnh : ∀ n l, (R n).halt l = false)
    (hok : SReqB P sreq) (y : Lane) (hy : P.live y = true) (s T B : Nat) (Rr Z L : Nat → Nat)
    (hv : (R s).A.X.x.e.headValid y = true)
    (hq : ∀ n, n < T → ∃ ftw pet, (∃ wd k, R (s + n + 1) =
        stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R (s + n))) ∧
      (R (s + n)).ends win y = false ∧
      ¬((R (s + n)).A.X.kc = true ∧ (R (s + n)).A.X.x.e.pl = y) ∧
      ((R (s + n)).A.X.x.e.pst = .cap → (R (s + n)).A.X.x.e.pl = y →
        (R (s + n)).A.X.pedge = true → (R (s + n)).A.X.pkill = false →
        (R (s + n)).A.X.tgtHead = false) ∧
      (pet = true → (R (s + n)).A.X.x.e.pst = .scan →
        (portNextB P usb sreq (R (s + n)).A.X.base).pst ≠ .scan →
        (portNextB P usb sreq (R (s + n)).A.X.base).pl = y →
        (portNextB P usb sreq (R (s + n)).A.X.base).pslot = !(R (s + n)).A.X.x.e.sel y) ∧
      ftw y = false ∧
      ((R (s + n)).A.X.x.buf y = true → (R (s + n)).A.X.x.e.headValid y = true))
    (hW : ∀ n, n ≤ T → Wf6 (R (s + n)).A.X)
    (hns : ∀ n, n ≤ T →
      ((R (s + n)).A.X.x.e.headValid y = false →
        (R (s + n)).A.X.sedge y (!(R (s + n)).A.X.x.e.sel y) = false) ∧
      ((R (s + n)).A.X.x.buf y = true → (R (s + n)).A.X.x.e.headValid y = true))
    (hC : CertT P (winS6 win (fun n => (R n).A)) usb sreq y (fun n => (R (s + n)).A.X.base)
      T B Rr Z L) :
    (R (s + T)).A.X.x.e.headValid y = true := by
  have hT := trajY_runBPR6W P win usb sreq isArm edge isFT offW ntW isPark hdW R hR hnh y s T hq
  have hWf : ∀ n, n ≤ T → WfY y ((fun n => (R (s + n)).A.X.base) n) := fun n hn =>
    wfY_of_wf6 _ (hW n hn) y (hns n hn).1 (hns n hn).2
  have hH : 1 ≤ ((fun n => (R (s + n)).A.X.base) 0).held y := by
    show 1 ≤ (R (s + 0)).A.X.base.held y
    apply held_pos_of_head
    rw [base_e]
    exact hv
  have h := head_of_cert1 P _ usb sreq hok y hy _ T B Rr Z L hT hWf hH hC
  simp only [base_e] at h
  exact h

end run

variable (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)

local notation "𝓟" j:max =>
  runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B0

/-- **The stretch's conditions on the RTL-side run** from `s` over `T` cycles (K6StretchW's three
less the no-event parts, which the cut supplies): no kill of `y`'s capture, a capture of `y` with
a pending edge not tagged for the head, an issue for `y` into the spare, `Wf6`, and `y` outside
the edge-first window with its buffered word behind a valid head. -/
def StretchR (y : Lane) (s T : Nat) : Prop :=
  (∀ n, n < T →
    ¬((𝓟 (s + n)).A.X.kc = true ∧ (𝓟 (s + n)).A.X.x.e.pl = y) ∧
    ((𝓟 (s + n)).A.X.x.e.pst = .cap → (𝓟 (s + n)).A.X.x.e.pl = y →
      (𝓟 (s + n)).A.X.pedge = true → (𝓟 (s + n)).A.X.pkill = false →
      (𝓟 (s + n)).A.X.tgtHead = false) ∧
    (pett (𝓟 (s + n)).A.X.x.e.now = true → (𝓟 (s + n)).A.X.x.e.pst = .scan →
      (portNextB (P.haltP (𝓟 (s + n)).halt) usb sreq (𝓟 (s + n)).A.X.base).pst ≠ .scan →
      (portNextB (P.haltP (𝓟 (s + n)).halt) usb sreq (𝓟 (s + n)).A.X.base).pl = y →
      (portNextB (P.haltP (𝓟 (s + n)).halt) usb sreq (𝓟 (s + n)).A.X.base).pslot =
        !(𝓟 (s + n)).A.X.x.e.sel y)) ∧
  (∀ n, n ≤ T → Wf6 (𝓟 (s + n)).A.X) ∧
  (∀ n, n ≤ T →
    ((𝓟 (s + n)).A.X.x.e.headValid y = false →
      (𝓟 (s + n)).A.X.sedge y (!(𝓟 (s + n)).A.X.x.e.sel y) = false) ∧
    ((𝓟 (s + n)).A.X.x.buf y = true → (𝓟 (s + n)).A.X.x.e.headValid y = true))

/-- An armed lane stays armed over a cycle with no end of its arming and no halt after. -/
theorem armedP_keep (y : Lane) (n : Nat) (ha : (𝓟 n).A.armed y = true)
    (he : (𝓟 n).ends win y = false) (hh : (𝓟 (n + 1)).halt y = false) :
    (𝓟 (n + 1)).A.armed y = true := by
  rw [runBPR6_succ] at hh ⊢
  simp only [stepBPR6, Bool.or_eq_false_iff] at hh ⊢
  simp [he, hh.2, ha]

/-- An arming writeback arms the lane (no end of an earlier arming that cycle, no halt after). -/
theorem armedP_arm (y : Lane) (n : Nat) (hm : (𝓟 n).A.arms P isArm y = true)
    (he : (𝓟 n).ends win y = false) (hh : (𝓟 (n + 1)).halt y = false) :
    (𝓟 (n + 1)).A.armed y = true := by
  rw [runBPR6_succ] at hh ⊢
  simp only [stepBPR6, Bool.or_eq_false_iff] at hh ⊢
  simp [he, hh.2, hm]

/-- **The head through the flush window** on the RTL-side run: valid at `f + 1` (the edge word),
and kept to `f + 2`, `f + 3` while `y` is not flushed again (armed at `f`, so not mid-dispatch). -/
theorem head_flushP123 (h0 : (𝓟 0).A.X.x.e.st = .idle)
    (y : Lane) (f : Nat) (hend : (𝓟 f).ends win y = true) (hfl : (𝓟 f).fl win y = true)
    (hk : (𝓟 f).A.X.base.hasEdge y (kt (𝓟 f).A.X.x.e.now y) = true) :
    (𝓟 (f + 1)).A.X.x.e.headValid y = true ∧
      ((𝓟 (f + 1)).fl win y = false → (𝓟 (f + 2)).A.X.x.e.headValid y = true ∧
        ((𝓟 (f + 2)).fl win y = false → (𝓟 (f + 3)).A.X.x.e.headValid y = true)) := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  have ha := endsP_armed (𝓟 f) win y hend
  have hnm := runP_notmid P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun h0 y f ha
  have hv1 : (𝓟 (f + 1)).A.X.x.e.headValid y = true := by
    rw [runBPR6_succ]
    exact head_flushP1 P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ (𝓟 f) y
      hfl hk
  refine ⟨hv1, fun hf1 => ?_⟩
  have hnr1 : ¬RetL P (𝓟 (f + 1)).A.X.x y := fun h => hnm ⟨by rw [h.1]; decide, h.2.1.symm⟩
  have hv2 : (𝓟 (f + 2)).A.X.x.e.headValid y = true := by
    rw [show f + 2 = f + 1 + 1 by omega, runBPR6_succ]
    exact (head_stayP P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ (𝓟 (f + 1)) y
      hf1 hnr1 hv1).2
  refine ⟨hv2, fun hf2 => ?_⟩
  have hnr2 : ¬RetL P (𝓟 (f + 2)).A.X.x y := fun h => by
    have hp := runP_wb_prev P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y (f + 1)
      ⟨h.1, h.2.1.symm⟩
    exact hnm ⟨by rw [hp.1]; decide, hp.2⟩
  rw [show f + 3 = f + 2 + 1 by omega, runBPR6_succ]
  exact (head_stayP P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ (𝓟 (f + 2)) y
    hf2 hnr2 hv2).2

/-- **The head at the end of a certified stretch from a restart `s`** (release-term certificate,
`head_wait_certR`'s form): the response bound at the stretch's retirements from the closure's
earlier writebacks (`IHw`), the lateness at its end from `y`'s release (`hlate`). -/
theorem head_stretch_certR (hnh : ∀ n l, (𝓟 n).halt l = false) (hok : SReqB P sreq)
    (y : Lane) (hy : P.live y = true) (lat Rr Zc : Nat → Nat) (Bc : Nat)
    (hlat : ∀ n, ¬IsRet P y (𝓟 n).A.X.base.e → (𝓟 n).A.hit y = false → lat (n + 1) = lat n)
    (s t : Nat) (hst : s ≤ t) (hv : (𝓟 s).A.X.x.e.headValid y = true)
    (hev : ∀ j, s ≤ j → j < t →
      (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false)
    (hS : StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y s (t - s))
    (hC : CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (s + n)).A.X.base)
      (t - s) Bc (fun n => Rr (s + n)) (fun n => Zc (s + n)) (fun n => lat (s + n + 1))
      (fun n => rbitA (𝓟 (s + n)).A y))
    (IHw : ∀ t', t' < t → IsWB y (𝓟 t').A.X.x.e →
      (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel y + Rr t' + 2)
    (hlate : (𝓟 t).A.X.rel y + lat t ≤ (𝓟 t).A.X.x.e.now) :
    (𝓟 t).A.X.x.e.headValid y = true := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  have hlt : (𝓟 t).A.X.x.e.ts y + lat t ≤ (𝓟 t).A.X.x.e.now := by
    have := EngBK.ts_le_rel (𝓟 t).A.X y
    omega
  have hCT := hC.toCertT
    (fun x hx hret => by
      simp only [base_e] at hret ⊢
      have h := IHw (s + x) (by omega) (isWB_of_ret P y _ hret)
      rw [rel_eq] at h
      unfold rbitA
      omega)
    (fun x hx _ hc => by
      have hL := lam_const lat (s + x + 1) (t - s - (x + 1)) (fun j hj => hlat _ (by
          have hn := no_event_betweenT (fun n => (𝓟 (s + n)).A.X.base) (fun z => IsRet P y z.e)
            (x + 1) (t - s) (x + 1 + j) (by omega) (by omega) hc
          dsimp only at hn
          rwa [show s + (x + 1 + j) = s + x + 1 + j by omega] at hn)
        (hitP_of_ends _ win y (hev _ (by omega) (by omega)).1))
      rw [show s + x + 1 + (t - s - (x + 1)) = t by omega] at hL
      show (𝓟 (s + (t - s))).A.X.base.e.ts y + lat (s + x + 1) ≤ (𝓟 (s + (t - s))).A.X.base.e.now
      rw [base_e, show s + (t - s) = t by omega]
      omega)
  have h := head_restartP P win usb sreq isArm edge isFT offW ntW isPark hdW (fun n => 𝓟 n) hRun
    hnh hok y hy s (t - s) Bc _ _ _ hv
    (fun n hn => ⟨ftwt (𝓟 (s + n)).A.X.x.e.now, pett (𝓟 (s + n)).A.X.x.e.now,
      ⟨wdt (𝓟 (s + n)).A.X.x.e.now, kt (𝓟 (s + n)).A.X.x.e.now,
        runBPR6_succ P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (s + n) B0⟩,
      (hev (s + n) (by omega) (by omega)).1, (hS.1 n hn).1, (hS.1 n hn).2.1,
      (by have h := (hS.1 n hn).2.2; rwa [haltP_none P _ (hnh (s + n))] at h),
      (hev (s + n) (by omega) (by omega)).2, (hS.2.2 n (by omega)).2⟩)
    (fun n hn => hS.2.1 n hn) (fun n hn => hS.2.2 n hn) hCT
  simp only [show s + (t - s) = t by omega] at h
  exact h

/-- **`hhead`'s unarmed half on the RTL-side run, by `y`'s last event** (see the header). The
armed half is `hArm`. Every certificate premise is `hhead_K6`'s, the plain edge's (`hCp`, from
`f + 1`) added; the stretch conditions at the three restart points are `hS0` / `hSf` / `hSp`. -/
theorem hhead_P (h0 : (𝓟 0).A.X.x.e.st = .idle) (hnh : ∀ n l, (𝓟 n).halt l = false)
    (hok : SReqB P sreq) (lat Rr : Lane → Nat → Nat)
    (hlat : ∀ y n, ¬IsRet P y (𝓟 n).A.X.base.e → (𝓟 n).A.hit y = false → lat y (n + 1) = lat y n)
    (hftA : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      (𝓟 j).A.arms P isArm y = true)
    (hedge : ∀ y f, P.live y = true → (𝓟 f).fl win y = true →
      (𝓟 f).A.X.base.hasEdge y (kt (𝓟 f).A.X.x.e.now y) = true)
    (hK1 : ∀ y f, P.live y = true → (𝓟 f).pe y = true → (𝓟 f).A.X.x.e.headValid y = true)
    (hH0 : ∀ y, P.live y = true → (𝓟 0).A.X.x.e.headValid y = true)
    (hS0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y 0 t)
    (hSf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓟 f).fl win y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 3)
        (t - (f + 3)))
    (hSp : ∀ y t f, P.live y = true → f + 1 ≤ t → (𝓟 f).pe y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
        (t - (f + 1)))
    (Bc : Lane → Nat) (Zc : Lane → Nat → Nat)
    (hC0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (0 + n)).A.X.base)
        (t - 0) (Bc y) (fun n => Rr y (0 + n)) (fun n => Zc y (0 + n)) (fun n => lat y (0 + n + 1))
        (fun n => rbitA (𝓟 (0 + n)).A y))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓟 f).fl win y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (f + 3 + n)).A.X.base)
        (t - (f + 3)) (Bc y) (fun n => Rr y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)) (fun n => rbitA (𝓟 (f + 3 + n)).A y))
    (hCp : ∀ y t f, P.live y = true → f + 1 ≤ t → (𝓟 f).pe y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (f + 1 + n)).A.X.base)
        (t - (f + 1)) (Bc y) (fun n => Rr y (f + 1 + n)) (fun n => Zc y (f + 1 + n))
        (fun n => lat y (f + 1 + n + 1)) (fun n => rbitA (𝓟 (f + 1 + n)).A y))
    (hArm : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 t).A.X.x.e.st = .idle → WaitE win y (𝓟 t).A → (𝓟 t).A.armed y = true →
      (𝓟 t).A.X.x.e.headValid y = true) :
    ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 t).A.X.x.e.st = .idle → WaitE win y (𝓟 t).A →
      ((𝓟 t).A.armed y = true ∨ (𝓟 t).A.X.rel y + lat y t ≤ (𝓟 t).A.X.x.e.now) →
      (𝓟 t).A.X.x.e.headValid y = true := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  intro t y hy IHw hid hwt hl
  cases ha : (𝓟 t).A.armed y with
  | true => exact hArm t y hy IHw hid hwt ha
  | false =>
    have hlate : (𝓟 t).A.X.rel y + lat y t ≤ (𝓟 t).A.X.x.e.now := by
      rcases hl with h | h
      · rw [ha] at h; cases h
      · exact h
    have IHy : ∀ t', t' < t → IsWB y (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel y + Rr y t' + 2 :=
      fun t' h' hwb => IHw t' h' y hy hwb
    rcases last_true (fun j => ((𝓟 j).ends win y || ftwt (𝓟 j).A.X.x.e.now y)) t with
      hnone | ⟨f, hft', hfe, hlast⟩
    · -- no event before `t`: the stretch from 0
      have hq : ∀ j, j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false :=
        fun j hj => Bool.or_eq_false_iff.mp (hnone j hj)
      exact head_stretch_certR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
        B0 hnh hok y hy (lat y) (Rr y) (Zc y) (Bc y) (hlat y) 0 t (Nat.zero_le t) (hH0 y hy)
        (fun j _ h2 => hq j h2) (hS0 y t hy hq) (hC0 y t hy hq) IHy hlate
    · have hq : ∀ j, f < j → j < t →
          (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false :=
        fun j h1 h2 => Bool.or_eq_false_iff.mp (hlast j h1 h2)
      have hfe' : ((𝓟 f).ends win y || ftwt (𝓟 f).A.X.x.e.now y) = true := hfe
      cases hend : (𝓟 f).ends win y with
      | false =>
        -- an FT writeback at `f`, no end after it: armed from `f + 1` through `t`
        exfalso
        have hw : ftwt (𝓟 f).A.X.x.e.now y = true := by
          rw [hend] at hfe'; simpa using hfe'
        have ha1 := armedP_arm P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
          B0 y f (hftA y f hy hw) hend (hnh (f + 1) y)
        have hm : ∀ m, f + 1 + m ≤ t → (𝓟 (f + 1 + m)).A.armed y = true := by
          intro m
          induction m with
          | zero => intro _; exact ha1
          | succ m ih =>
            intro hm
            rw [show f + 1 + (m + 1) = f + 1 + m + 1 by omega]
            exact armedP_keep P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
              B0 y (f + 1 + m) (ih (by omega)) (hq _ (by omega) (by omega)).1 (hnh _ y)
        have h := hm (t - (f + 1)) (by omega)
        rw [show f + 1 + (t - (f + 1)) = t by omega, ha] at h
        cases h
      | true =>
        cases hfl : (𝓟 f).fl win y with
        | false =>
          -- a plain edge at `f` (a plain timeout would halt the lane)
          have hft0 : (𝓟 f).ft y = false := by
            unfold EngBP.fl at hfl
            rw [hend] at hfl
            simpa using hfl
          have hpe : (𝓟 f).pe y = true := by
            cases hh : (𝓟 f).A.hit y with
            | true => unfold EngBP.pe; rw [hh, hft0]; rfl
            | false =>
              exfalso
              have htm : (𝓟 f).tmo win y = true := by
                unfold EngBP.ends at hend
                rw [hh] at hend
                simpa using hend
              have hph : (𝓟 f).ph win y = true := by
                unfold EngBP.ph; rw [htm, hft0]; rfl
              have h := runP_halt_ph P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y f hph
              have h2 := hnh (f + 1) y
              simp only at h
              rw [h2] at h
              cases h
          exact head_stretch_certR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett
            kt B0 hnh hok y hy (lat y) (Rr y) (Zc y) (Bc y) (hlat y) (f + 1) t (by omega)
            (head_plain_edge1 P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun h0 y f
              hpe (hK1 y f hy hpe))
            (fun j h1 h2 => hq j (by omega) h2) (hSp y t f hy (by omega) hpe hq)
            (hCp y t f hy (by omega) hpe hq) IHy hlate
        | true =>
          -- an FT end at `f`: K6's restart at `f + 3`
          obtain ⟨hv1, hv23⟩ := head_flushP123 P win usb sreq isArm edge isFT offW ntW isPark hdW
            wdt ftwt pett kt B0 h0 y f hend hfl (hedge y f hy hfl)
          by_cases h1 : t = f + 1
          · rw [h1]; exact hv1
          have hf1 := flP_of_ends _ win y (hq (f + 1) (by omega) (by omega)).1
          obtain ⟨hv2, hv3⟩ := hv23 hf1
          by_cases h2 : t = f + 2
          · rw [h2]; exact hv2
          have hf2 := flP_of_ends _ win y (hq (f + 2) (by omega) (by omega)).1
          exact head_stretch_certR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett
            kt B0 hnh hok y hy (lat y) (Rr y) (Zc y) (Bc y) (hlat y) (f + 3) t (by omega) (hv3 hf2)
            (fun j h1 h2 => hq j (by omega) h2) (hSf y t f hy (by omega) hfl hq)
            (hCf y t f hy (by omega) hfl hq) IHy hlate

/-- **`closeA_joint_rel_t` on the RTL-side run with `hhead` discharged by `hhead_P`**: the
closure's conclusion on armed windows containing plain ARMs, from `closeA_joint_rel_t_P`'s numeric
premises, `runI_of_P`'s three (`hnh`, `hpk`, `hnt`), and `hhead_P`'s (the certificates at the three
restart points, the stretch conditions there, K1 at FT ends and plain edges, the armed half). -/
theorem closeA_joint_rel_t_PH (h0 : (𝓟 0).A.X.x.e.st = .idle)
    (hnh : ∀ n l, (𝓟 n).halt l = false)
    (hpk : ∀ n l, (𝓟 n).parks isPark l = false)
    (hnt : ∀ n l, (𝓟 n).A.armed l = true → (𝓟 n).nt l = true →
      (𝓟 n).A.X.x.e.now < (𝓟 n).A.X.x.e.ts l)
    (h0rel : ∀ l, (𝓟 0).A.X.x.e.now ≤ (𝓟 0).A.X.rel l) (h0a : ∀ l, (𝓟 0).A.armed l = false)
    (h0reb : ∀ l, (𝓟 0).A.X.reb l = true → (𝓟 0).A.X.x.e.ts l < (𝓟 0).A.X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, ¬IsRet P y (𝓟 n).A.X.base.e → (𝓟 n).A.hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (𝓟 t).A.X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓟 f).A.tmo win y = true → f < t → IsWB y (𝓟 t).A.X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓟 j).A.X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓟 x).A.X.x.e →
      Rr y x + 3 + (if (𝓟 x).A.X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓟 x).A.X.x.e.now y ∨
      ((𝓟 x).A.arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓟 i).A.hit y = false) → (𝓟 j).A.tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (𝓟 x1).A.X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => (𝓟 n).A) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓟 x).A.X.x.e →
        (𝓟 x).A.X.x.e.now ≤ (𝓟 x).A.X.rel z + Rr z x + 2) →
      (𝓟 x1).A.X.rel z + G y z ≤ (𝓟 (x1 + n)).A.X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (𝓟 n).A.X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (𝓟 n).A.armed z = true → notmo (𝓟 n).A z = true →
      (𝓟 n).A.X.x.e.now < (𝓟 n).A.X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (𝓟 p1).A.endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => (𝓟 n).A) p1 n →
      (𝓟 (p1 + n)).A.endsT win notmo z = true →
      (𝓟 (p1 + 1)).A.X.rel z + GD y z ≤ (𝓟 (p1 + n)).A.X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
    (hok : SReqB P sreq)
    (hftA : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      (𝓟 j).A.arms P isArm y = true)
    (hedge : ∀ y f, P.live y = true → (𝓟 f).fl win y = true →
      (𝓟 f).A.X.base.hasEdge y (kt (𝓟 f).A.X.x.e.now y) = true)
    (hK1 : ∀ y f, P.live y = true → (𝓟 f).pe y = true → (𝓟 f).A.X.x.e.headValid y = true)
    (hH0 : ∀ y, P.live y = true → (𝓟 0).A.X.x.e.headValid y = true)
    (hS0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y 0 t)
    (hSf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓟 f).fl win y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 3)
        (t - (f + 3)))
    (hSp : ∀ y t f, P.live y = true → f + 1 ≤ t → (𝓟 f).pe y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
        (t - (f + 1)))
    (Bc : Lane → Nat) (Zc : Lane → Nat → Nat)
    (hC0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (0 + n)).A.X.base)
        (t - 0) (Bc y) (fun n => Rr y (0 + n)) (fun n => Zc y (0 + n)) (fun n => lat y (0 + n + 1))
        (fun n => rbitA (𝓟 (0 + n)).A y))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓟 f).fl win y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (f + 3 + n)).A.X.base)
        (t - (f + 3)) (Bc y) (fun n => Rr y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)) (fun n => rbitA (𝓟 (f + 3 + n)).A y))
    (hCp : ∀ y t f, P.live y = true → f + 1 ≤ t → (𝓟 f).pe y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (f + 1 + n)).A.X.base)
        (t - (f + 1)) (Bc y) (fun n => Rr y (f + 1 + n)) (fun n => Zc y (f + 1 + n))
        (fun n => lat y (f + 1 + n + 1)) (fun n => rbitA (𝓟 (f + 1 + n)).A y))
    (hArm : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 t).A.X.x.e.st = .idle → WaitE win y (𝓟 t).A → (𝓟 t).A.armed y = true →
      (𝓟 t).A.X.x.e.headValid y = true) :
    (∀ t y, P.live y = true → IsWB y (𝓟 t).A.X.x.e →
      (𝓟 t).A.X.x.e.now ≤ (𝓟 t).A.X.rel y + Rr y t + 2) ∧
    (∀ p z, (𝓟 p).A.tmo win z = true → (𝓟 p).A.X.x.e.now + 1 ≤ (𝓟 p).A.X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A →
      ((𝓟 n).A.armed y = true ∨ (𝓟 n).A.X.rel y + lat y n ≤ (𝓟 n).A.X.x.e.now) →
      (𝓟 n).A.X.x.e.headValid y = true) :=
  closeA_joint_rel_t_P P win usb sreq isArm edge isFT offW ntW isPark hdW (fun n => 𝓟 n)
    (isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0)
    hnh hpk hnt h0 h0rel h0a h0reb hwin hb hws K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK
    notmo hut nD GD hspanD hGD hSD
    (hhead_P P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0 hnh hok lat
      Rr hlat hftA hedge hK1 hH0 hS0 hSf hSp Bc Zc hC0 hCf hCp hArm)

end

#print axioms endsP_armed
#print axioms hitP_of_ends
#print axioms flP_of_ends
#print axioms head_flushP1
#print axioms head_restartP
#print axioms armedP_keep
#print axioms armedP_arm
#print axioms head_flushP123
#print axioms head_stretch_certR
#print axioms hhead_P
#print axioms closeA_joint_rel_t_PH

end JLane
