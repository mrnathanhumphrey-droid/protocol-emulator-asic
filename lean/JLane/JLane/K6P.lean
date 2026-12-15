import JLane.ArmP
import JLane.K6KeepTmo
/-!
# K6P — K6's armed run with the ARM's latches (12-06)

K6's armed step (`K6Spec.stepBT6`) flushes at EVERY arming end: its flush set is `A.ends win`,
the edge or the timeout of any ARM. The RTL flushes only at a FALLTHROUGH end: a plain ARM's edge
rebases `ts` to `now + off` with no flush (`ck_rebase`), a plain timeout halts the lane, a
no-timeout ARM never times out (pe_engine.v; `ArmP`'s brick R6, 11-23). Measured 12-06: agent 1's
`trace_parkpp.csv` leaves `replay_k6` at row 316, a looping plain re-arm's edge on lane 0 where the
RTL keeps the spare and K6's step drops it; on `usbdev` under host traffic (33 scenarios) 205 of
lane 0's 234 armings are plain.

`stepBPR6` is `ArmP.stepBPR` with K6's flush step (`stepBK6`: the no-swap decision on the state,
K5's survive relabelled) in place of `stepBKKR`: the latches `ft` / `off` / `nt` / `halt`, the
flush set the FALLTHROUGH ends only, a plain edge's rebase, a plain timeout's halt, the clocked
park and the watchdog -- all as `ArmP`.

* `EngBP.pe6` -- the edge's rebase: a plain edge, or an FT edge with an offset (POS-4's HALF FT
  on the USB lane rebases to `edge + l_t / 2` past the flush; measured on usbdev 12-06);
* `stepBPR6_A_reb` -- **on a state where every ARMED lane is latched FALLTHROUGH with a timeout and
  nothing is halted (`EngBP.FTWinE`), the step is K6's followed by the edge's rebase**;
  `ready_ft_edge_tagP6H` -- K6's edge theorem through it: head valid, the next retirement index,
  and `ts` = the edge cycle + the latched offset (POS-4's HALF FT edge, `l_t / 2`, included);
* `stepBPR6_A_eq` -- **on a state that is also free of edge rebases this cycle (`EngBP.FTWin`;
  a HALF FT ARM's timeout path is inside it), with no park and no watchdog this cycle, the step IS K6's
  `stepBT6`.** Unarmed lanes' latches are not read (an end needs the lane armed), so a lane that
  ran plain ARMs earlier is no obstacle once it is disarmed;
* `runBPR6_A_eq` -- the same over a window: while every state of the window is `FTWin`, the
  RTL-side run from `B` and K6's run from `B.A` agree, state by state;
* `pc1_heldP6`, `ready_ft_edge_tagP6` -- the certificate's two K6 run theorems (`ft_timeout`:
  `K6Ready.pc1_heldT6`; `ft_edge`: `K6Keep.ready_ft_edge_tag6`) on the RTL-side run, for a window
  that is `FTWin`. On `usbdev` lane 0 is the only lane with ARMs, so during an FT arming of lane 0
  the only armed lane is that FT ARM: every state of the window is `FTWin`.
-/
namespace JLane

/-- **The edge's rebase** (`ck_rebase`, every ARM's edge): `ts := now + off`. A plain edge
rebases (`ArmP`'s `pe`); an FT edge flushes, and with an offset -- POS-4 (Wilson 12-01): a HALF
FT ARM on the USB lane, `off = l_t / 2` -- also rebases past the flush (measured 12-06: usbdev's
FT HALF ARM at word 90, `ts` = edge + 20 on lane 0, `l_t` 40). At offset 0 the FT edge's
`ts := now` is the flush's own. -/
def EngBP.pe6 (B : EngBP) (l : Lane) : Bool := B.A.hit l && (!B.ft l || decide (B.off l ≠ 0))

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- **One cycle of K6's armed run with the ARM's latches** (`ArmP.stepBPR` on `stepBK6`), the
edge's rebase at `pe6`: a plain edge, or an FT edge with an offset (POS-4's HALF FT). -/
def stepBPR6 (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP) : EngBP where
  A :=
    { X := EngBK.rebase B.pe6 B.A.X.x.e.now B.off
        (EngBK.keepTs (B.tmo win) B.A.X
          (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k
            B.A.X))
      armed := fun l => if (B.ends win l || wd l) = true then false
        else if (B.A.arms P isArm l || B.parks isPark l) = true then true else B.A.armed l
      armE := fun l => if (B.A.arms P isArm l || B.parks isPark l) = true
        then edge B.A.X.x.e.now l else B.A.armE l }
  ft := fun l => if B.parks isPark l = true then false
    else if B.A.arms P isArm l = true then isFT B.A.X.base else B.ft l
  off := fun l => if B.parks isPark l = true then hdW B.A.X.base
    else if B.A.arms P isArm l = true then offW B.A.X.base else B.off l
  nt := fun l => if B.parks isPark l = true then true
    else if B.A.arms P isArm l = true then ntW B.A.X.base else B.nt l
  halt := fun l => B.halt l || B.ph win l || wd l

/-- `n` cycles; the watchdog, the FT writebacks, the tag and the kept indices read by time. -/
def runBPR6 (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) :
    Nat → EngBP → EngBP
  | 0, B => B
  | n + 1, B => stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW
      (wdt (runBPR6 wdt ftwt pett kt n B).A.X.x.e.now)
      (ftwt (runBPR6 wdt ftwt pett kt n B).A.X.x.e.now)
      (pett (runBPR6 wdt ftwt pett kt n B).A.X.x.e.now)
      (kt (runBPR6 wdt ftwt pett kt n B).A.X.x.e.now) (runBPR6 wdt ftwt pett kt n B)

theorem runBPR6_succ (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (n : Nat) (B : EngBP) :
    runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (n + 1) B
      = stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW
          (wdt (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt n B).A.X.x.e.now)
          (ftwt (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt n B).A.X.x.e.now)
          (pett (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt n B).A.X.x.e.now)
          (kt (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt n B).A.X.x.e.now)
          (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt n B) := rfl

/-- The window from `s`: `s + n` cycles are `n` cycles from the state at `s`. -/
theorem runBPR6_add (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (s : Nat) (B : EngBP) : ∀ n,
    runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (s + n) B
      = runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt n
          (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt s B)
  | 0 => rfl
  | n + 1 => by
    rw [show s + (n + 1) = (s + n) + 1 from rfl, runBPR6_succ, runBPR6_succ,
      runBPR6_add wdt ftwt pett kt s B n]

end

/-- **Every armed lane latched FALLTHROUGH with a timeout, nothing halted.** -/
def EngBP.FTWinE (B : EngBP) : Prop :=
  (∀ l, B.A.armed l = true → B.ft l = true ∧ B.nt l = false) ∧ (∀ l, B.halt l = false)

/-- **The window: `FTWinE` and no edge rebase this cycle** (`pe6`: no plain edge, and no FT edge
with an offset). A HALF FT ARM (POS-4) is inside it on every cycle but its own edge's: its
timeout path is K6's step exactly; its edge is `stepBPR6_A_reb`. -/
def EngBP.FTWin (B : EngBP) : Prop := B.FTWinE ∧ ∀ l, B.pe6 l = false

theorem FTWin_tmo (B : EngBP) (win : Engine → Option Lane) (h : B.FTWinE) :
    B.tmo win = B.A.tmo win := by
  funext l
  unfold EngBP.tmo
  cases ha : B.A.armed l with
  | false =>
    have : B.A.tmo win l = false := by unfold EngBA.tmo; rw [ha]; simp
    rw [this]; simp
  | true => rw [(h.1 l ha).2]; simp

theorem FTWin_ends (B : EngBP) (win : Engine → Option Lane) (h : B.FTWinE) :
    B.ends win = B.A.ends win := by
  funext l
  unfold EngBP.ends EngBA.ends
  rw [FTWin_tmo B win h]

theorem FTWin_fl (B : EngBP) (win : Engine → Option Lane) (h : B.FTWinE) :
    B.fl win = B.A.ends win := by
  funext l
  unfold EngBP.fl
  rw [FTWin_ends B win h]
  cases ha : B.A.armed l with
  | false =>
    have : B.A.ends win l = false := by
      unfold EngBA.ends EngBA.hit EngBA.tmo; rw [ha]; simp
    rw [this]; simp
  | true => rw [(h.1 l ha).1]; simp

theorem FTWin_pe6 (B : EngBP) (h : B.FTWin) : ∀ l, B.pe6 l = false := h.2

theorem FTWin_mask (B : EngBP) (h : B.FTWinE) : B.mask = B.A.armed := by
  funext l
  unfold EngBP.mask
  rw [h.2 l]
  simp

/-- An armed lane latched FT with offset 0 never rebases (`pe6`): the old window condition. -/
theorem FTWin_of_off (B : EngBP) (hE : B.FTWinE)
    (h0 : ∀ l, B.A.armed l = true → B.off l = 0) : B.FTWin := by
  refine ⟨hE, fun l => ?_⟩
  unfold EngBP.pe6
  cases ha : B.A.armed l with
  | false =>
    have : B.A.hit l = false := by unfold EngBA.hit; rw [ha]; simp
    rw [this]; simp
  | true => rw [(hE.1 l ha).1, h0 l ha]; simp

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- **On an `FTWin` state, with no park and no watchdog, the step is K6's.** -/
theorem stepBPR6_A_eq (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)
    (hF : B.FTWin) (hpk : isPark B.A.X.base = false) (hwd : ∀ l, wd l = false) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A
      = stepBT6 P win usb sreq isArm edge ftw pet k B.A := by
  have hP : P.haltP B.halt = P := haltP_none P B.halt hF.1.2
  have hpk' : ∀ l, B.parks isPark l = false := by
    intro l; unfold EngBP.parks; rw [hpk]; simp
  unfold stepBPR6 stepBT6
  dsimp only
  simp only [hpk', hwd, Bool.or_false]
  rw [rebase_none _ _ _ _ (FTWin_pe6 B hF), FTWin_tmo B win hF.1, FTWin_ends B win hF.1,
    FTWin_fl B win hF.1, FTWin_mask B hF.1, hP]

/-- **On an `FTWinE` state the step is K6's, then the edge's rebase** (`pe6`): the RTL's
`ck_rebase` after the flush -- POS-4's HALF FT edge included. -/
theorem stepBPR6_A_reb (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)
    (hF : B.FTWinE) (hpk : isPark B.A.X.base = false) (hwd : ∀ l, wd l = false) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A
      = { stepBT6 P win usb sreq isArm edge ftw pet k B.A with
          X := EngBK.rebase B.pe6 B.A.X.x.e.now B.off
            (stepBT6 P win usb sreq isArm edge ftw pet k B.A).X } := by
  have hP : P.haltP B.halt = P := haltP_none P B.halt hF.2
  have hpk' : ∀ l, B.parks isPark l = false := by
    intro l; unfold EngBP.parks; rw [hpk]; simp
  unfold stepBPR6 stepBT6
  dsimp only
  simp only [hpk', hwd, Bool.or_false]
  rw [FTWin_tmo B win hF, FTWin_ends B win hF, FTWin_fl B win hF, FTWin_mask B hF, hP]

/-- At an edge K6's step puts `ts` at the edge cycle (the flush's `ts := now`). -/
theorem stepBT6_ts_hit (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hh : A.hit y = true) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.ts y = A.X.x.e.now := by
  have h1 : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.ts y
      = (if A.tmo win y = true then A.X.x.e.ts y
         else if A.ends win y = true then A.X.base.e.now else tsNext P A.X.base.e y) := rfl
  have he : A.ends win y = true := by unfold EngBA.ends; rw [hh]; simp
  rw [h1, hit_tmo_excl A win y hh, he, base_e]
  simp

/-- **Over an `FTWin` window the RTL-side run is K6's**, state by state. -/
theorem runBPR6_A_eq (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (B : EngBP) (d : Nat)
    (hF : ∀ j, j < d →
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).FTWin)
    (hpk : ∀ j, j < d → isPark
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.X.base
        = false)
    (hwd : ∀ j, j < d → ∀ l, wdt
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.X.x.e.now l
        = false) :
    ∀ j, j ≤ d →
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A
        = runBT6 P win usb sreq isArm edge ftwt pett kt j B.A := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [runBPR6_succ, stepBPR6_A_eq P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _
      (hF j (by omega)) (hpk j (by omega)) (hwd j (by omega)), ih (by omega),
      runBT6_succ P win usb sreq isArm edge ftwt pett kt j B.A]

/-- **`ft_timeout` on the RTL-side run** (`K6Ready.pc1_heldT6` through `runBPR6_A_eq`): over an
`FTWin` window from `B` to `y`'s end at `d`, the head at `d + 1` is valid and holds the lane's
next retirement index. -/
theorem pc1_heldP6 (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (B : EngBP) (d : Nat)
    (hF : ∀ j, j ≤ d →
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).FTWin)
    (hpk : ∀ j, j ≤ d → isPark
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.X.base
        = false)
    (hwd : ∀ j, j ≤ d → ∀ l, wdt
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.X.x.e.now l
        = false)
    (hW : ∀ j, j ≤ d →
      Wf6 (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.X)
    (hnc : ArmNCA B.A) (harm : B.A.armed y = true)
    (hfl : ∀ j, j < d →
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.ends win y
        = false)
    (hend :
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt d B).A.ends win y
        = true)
    (hv : B.A.X.x.e.headValid y = true)
    (hkeep :
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt d B).A.X.x.e.headValid y
          = true →
        (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt d B).A.X.x.sq y
          ((runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt d B).A.X.x.e.sel y)
        = kt (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt d B).A.X.x.e.now y) :
    (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (d + 1) B).A.X.x.e.headValid y
        = true ∧
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (d + 1) B).A.X.x.sq y
        ((runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (d + 1) B).A.X.x.e.sel y)
      = (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (d + 1) B).A.X.x.nr y := by
  have hE := runBPR6_A_eq P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B (d + 1)
    (fun j hj => hF j (by omega)) (fun j hj => hpk j (by omega)) (fun j hj => hwd j (by omega))
  have hW' : ∀ j, j ≤ d → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).X := by
    intro j hj; rw [← hE j (by omega)]; exact hW j hj
  have hfl' : ∀ j, j < d → (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).ends win y = false := by
    intro j hj; rw [← hE j (by omega)]; exact hfl j hj
  have hend' : (runBT6 P win usb sreq isArm edge ftwt pett kt d B.A).ends win y = true := by
    rw [← hE d (by omega)]; exact hend
  have hkeep' := hkeep
  rw [hE d (by omega)] at hkeep'
  rw [hE (d + 1) (by omega)]
  exact pc1_heldT6 P win usb sreq isArm edge ftwt pett kt y B.A d hW' hnc harm hfl' hend' hv hkeep'

/-- **`ft_timeout_rr` on the RTL-side run** (`K6Ready.pc1_readyT6` through `runBPR6_A_eq`): over
an `FTWin` window from `B` to `y`'s end at `d`, PC+1 heads the lane at `d + 1`. K6's premises are
read on K6's run from `B.A`, which over the window IS the RTL-side run (`runBPR6_A_eq`); the
conclusion is the RTL-side run's. -/
theorem pc1_readyP6 (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (hy : P.live y = true) (B : EngBP) (b d : Nat) (hd : 23 + b < d)
    (hF : ∀ j, j ≤ d →
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).FTWin)
    (hpk : ∀ j, j ≤ d → isPark
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.X.base
        = false)
    (hwd : ∀ j, j ≤ d → ∀ l, wdt
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.X.x.e.now l
        = false)
    (hW : ∀ j, j ≤ d → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).X)
    (hnc : ArmNCA B.A) (harm : B.A.armed y = true)
    (hfl : ∀ j, j < d → (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).ends win y = false)
    (hend : (runBT6 P win usb sreq isArm edge ftwt pett kt d B.A).ends win y = true)
    (hh : B.A.X.x.e.headValid y = false)
    (hb0 : B.A.X.x.buf y = true → B.A.X.bedge y = false)
    (hpet : ∀ j, j < 23 + b →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).X.x.e.headValid y = false →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).X.x.e.pst = .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).X.base).pst
        ≠ .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).X.base).pl = y →
      pett (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).X.x.e.now = false)
    (hsp : ∀ j, j < 23 + b →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).X.pedge = true →
      Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).X.x.e →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j B.A).X.x.e.spareValid y = false)
    (hB : chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (23 + b) B.A ≤ b)
    (hkeep : (runBT6 P win usb sreq isArm edge ftwt pett kt d B.A).X.x.e.headValid y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt d B.A).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt d B.A).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt d B.A).X.x.e.now y) :
    (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (d + 1) B).A.X.x.e.headValid y
        = true ∧
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (d + 1) B).A.X.x.sq y
        ((runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (d + 1) B).A.X.x.e.sel y)
      = (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (d + 1) B).A.X.x.nr y := by
  have hE := runBPR6_A_eq P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B (d + 1)
    (fun j hj => hF j (by omega)) (fun j hj => hpk j (by omega)) (fun j hj => hwd j (by omega))
  rw [hE (d + 1) (by omega)]
  exact pc1_readyT6 P win usb sreq isArm edge ftwt pett kt y hy B.A b d hd hW hnc harm hfl hend hh
    hb0 hpet hsp hB hkeep

/-- **`ft_edge` on the RTL-side run, POS-4 included** (`K6Keep.ready_ft_edge_tag6` through
`stepBPR6_A_reb`): at an edge of `y` on an `FTWinE` state whose kept index names a tagged slot,
the next state's head is valid and holds the next retirement index, and `ts` is the edge cycle
plus the latched offset -- `0` for a plain-offset FT ARM, `l_t / 2` for POS-4's HALF FT ARM on
the USB lane (measured on usbdev, 12-06). The rebase moves only `ts` and the rebase bit. -/
theorem ready_ft_edge_tagP6H (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)
    (y : Lane) (hF : B.FTWinE) (hpk : isPark B.A.X.base = false) (hwd : ∀ l, wd l = false)
    (hW : Wf6 B.A.X) (hnc : ArmNCA B.A) (hhit : B.A.hit y = true)
    (hk : KeepTagAt B.A y (k y)) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.headValid y
        = true ∧
      (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.sq y
        ((stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.sel y)
        = (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.nr y ∧
      (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.ts y
        = B.A.X.x.e.now + B.off y := by
  rw [stepBPR6_A_reb P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B hF hpk hwd]
  obtain ⟨h1, h2, _⟩ := ready_ft_edge_tag6 P win usb sreq isArm edge (fun _ => ftw) (fun _ => pet)
    (fun _ => k) B.A y 0 hW hnc hhit hk
  have hts := stepBT6_ts_hit P win usb sreq isArm edge ftw pet k B.A y hhit
  have harm : B.A.armed y = true := by
    unfold EngBA.hit at hhit; simp only [Bool.and_eq_true] at hhit; exact hhit.1
  refine ⟨h1, h2, ?_⟩
  unfold EngBK.rebase
  dsimp only
  by_cases hp : B.pe6 y = true
  · rw [if_pos hp]
  · rw [if_neg hp, hts]
    have h0 : B.off y = 0 := by
      unfold EngBP.pe6 at hp
      rw [hhit, (hF.1 y harm).1] at hp
      simp at hp
      exact hp
    rw [h0]; rfl

/-- **`ft_edge` on the RTL-side run** (`K6Keep.ready_ft_edge_tag6` through `stepBPR6_A_eq`): at
an edge of `y` on an `FTWin` state whose kept index names a tagged slot, the next state's head is
valid, holds the next retirement index, and `ts + 1 = now`. -/
theorem ready_ft_edge_tagP6 (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)
    (y : Lane) (hF : B.FTWin) (hpk : isPark B.A.X.base = false) (hwd : ∀ l, wd l = false)
    (hW : Wf6 B.A.X) (hnc : ArmNCA B.A) (hhit : B.A.hit y = true)
    (hk : KeepTagAt B.A y (k y)) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.headValid y
        = true ∧
      (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.sq y
        ((stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.sel y)
        = (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.nr y ∧
      (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.ts y + 1
        = (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.now := by
  rw [stepBPR6_A_eq P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B hF hpk hwd]
  exact ready_ft_edge_tag6 P win usb sreq isArm edge (fun _ => ftw) (fun _ => pet) (fun _ => k)
    B.A y 0 hW hnc hhit hk

end

end JLane
