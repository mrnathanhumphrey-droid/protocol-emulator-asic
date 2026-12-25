import JLane.DStarB0
import JLane.K6P
/-!
# a2/dstar (12-24) -- `DStarB0` on the RTL-side run

`DStarB0.dstar_k6_b0` is a theorem about K6's armed run (`runBT6`), which flushes at every arming
end; the RTL flushes only at a FALLTHROUGH end (`K6P`'s header: a plain edge rebases, a plain
timeout halts). On a run where no lane is ever armed and nothing is halted, the two agree state by
state (`K6P.runBPR6_A_eq`), so every K6 conclusion holds on the RTL-side run `runBPR6`:

* `FTWin_of_unarmed` -- an unarmed, unhalted state is `FTWin` (no armed lane to latch, no hit, so
  no edge rebase);
* `runBPR6_eq_unarmed` -- with every RTL-side state unarmed and unhalted, no park and no watchdog
  on the run, the RTL-side run IS K6's from `B.A`;
* **`head_rtl_of_k6`** -- a K6 head conclusion (`dstar_k6_b0`'s) transfers to the RTL-side run.

Premises on the RTL-side run, stated: `hunP` (no lane armed, none halted, at every cycle), `hpk`
(no park), `hwd` (no watchdog). An image with no ARM word meets the first two by construction
(nothing arms, so nothing parks, times out or halts); the watchdog is the run input `wdt`.
-/
namespace JLane

/-- An unarmed, unhalted state is inside the FALLTHROUGH window (vacuously). -/
theorem FTWin_of_unarmed (B : EngBP) (ha : ∀ l, B.A.armed l = false) (hh : ∀ l, B.halt l = false) :
    B.FTWin := by
  unfold EngBP.FTWin EngBP.FTWinE
  refine ⟨⟨fun l h => ?_, hh⟩, fun l => ?_⟩
  · rw [ha l] at h
    exact absurd h (by decide)
  · unfold EngBP.pe6 EngBA.hit
    rw [ha l]
    simp

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- **On an unarmed, unhalted run the RTL-side run is K6's**, at every cycle. -/
theorem runBPR6_eq_unarmed (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool)
    (kt : Nat → Lane → Nat) (B : EngBP)
    (hunP : ∀ j l,
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.armed l
        = false ∧
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).halt l
        = false)
    (hpk : ∀ j, isPark
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.X.base
        = false)
    (hwd : ∀ j l, wdt
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.X.x.e.now l
        = false) (n : Nat) :
    (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt n B).A
      = runBT6 P win usb sreq isArm edge ftwt pett kt n B.A :=
  runBPR6_A_eq P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B n
    (fun j _ => FTWin_of_unarmed _ (fun l => (hunP j l).1) (fun l => (hunP j l).2))
    (fun j _ => hpk j) (fun j _ l => hwd j l) n (Nat.le_refl n)

/-- **K6's head conclusion on the RTL-side run.** Whatever K6's run from `B.A` proves of a waiting
lane's head -- `DStarB0.dstar_k6_b0`'s J = 1, for one -- holds on the RTL-side run from `B`, given
the RTL-side run is unarmed and unhalted with no park and no watchdog. -/
theorem head_rtl_of_k6 (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool)
    (kt : Nat → Lane → Nat) (B : EngBP)
    (hunP : ∀ j l,
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.armed l
        = false ∧
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).halt l
        = false)
    (hpk : ∀ j, isPark
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.X.base
        = false)
    (hwd : ∀ j l, wdt
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B).A.X.x.e.now l
        = false)
    (hK6 : ∀ y n, P.live y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt n B.A).X.x.e.st = .idle →
      WaitE win y (runBT6 P win usb sreq isArm edge ftwt pett kt n B.A) →
      (runBT6 P win usb sreq isArm edge ftwt pett kt n B.A).X.x.e.headValid y = true) :
    ∀ y n, P.live y = true →
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt n B).A.X.x.e.st
        = .idle →
      WaitE win y
        (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt n B).A →
      (runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt n
        B).A.X.x.e.headValid y = true := by
  intro y n hy hst hwt
  have he := runBPR6_eq_unarmed P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
    B hunP hpk hwd n
  rw [he] at hst hwt ⊢
  exact hK6 y n hy hst hwt

end

#print axioms FTWin_of_unarmed
#print axioms runBPR6_eq_unarmed
#print axioms head_rtl_of_k6

end JLane
