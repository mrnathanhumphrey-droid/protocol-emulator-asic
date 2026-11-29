import JLane.K6Traj
import JLane.ReadyBK
/-!
# Option 2, S4c (1) -- the readiness rules on K6's armed run

The six `ready_*_T` run theorems (SlotReadyB, SpareB) -- READY_RULES' `pc1_plain`, `pc2_plain`,
`pc2_arm` and the spare-capture rules -- are proved along any `WfY`-well-formed `TrajY`
trajectory (S4a). K6's armed run is one on every stretch where the lane is quiet (S4b,
`K6Traj.k6_stretch_lift`). So each rule holds on K6's run: the statement is the `_T` theorem's
own premises and conclusion (`ReadyBK.Rdy*`) at `τ :=` the armed run from the stretch's start,
under the run's dispatcher `winS6`.

`K6Stretch` bundles the stretch's premises: `y` quiet every cycle (`K6Traj.QuietY`: not flushed,
no killed or tagged capture on `y`, no tagged word in its buffer, no tagged issue latching its
slot, no no-swap writeback of `y`, its buffered word behind a valid head, its spare untagged
behind an empty head), and `Wf6` (`K6Arm.invA_run`) at every cycle -- `y` outside an FT ARM's
no-swap window, which is the case for every word these rules make ready (a plain ARM's
successors; an FT ARM's words are ft_edge's and ft_timeout(_rr)'s).
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- The stretch's premises on K6's armed run (`k6_stretch_lift`'s). -/
def K6Stretch (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (s T : Nat) : Prop :=
  (∀ n, n < T →
    QuietY P win usb sreq y
      (ftwt (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.now)
      (pett (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.now)
      (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0)) ∧
  (∀ n, n ≤ T → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X) ∧
  (∀ n, n ≤ T →
    ((runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.headValid y = false →
      (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.sedge y
        (!(runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.sel y) = false) ∧
    ((runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.buf y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.headValid y = true))

variable (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)
  (y : Lane) (s T : Nat)

/-- **The lift, bundled.** -/
theorem k6_lift (hS : K6Stretch P win usb sreq isArm edge ftwt pett kt A0 y s T)
    (Rp : (Nat → EngB) → Nat → Prop)
    (hRp : ∀ τ T', TrajY P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0))
      usb sreq y τ T' → (∀ n, n ≤ T' → WfY y (τ n)) → Rp τ T') :
    Rp (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_stretch_lift P win usb sreq isArm edge ftwt pett kt A0 y s T hS.1 hS.2.1 hS.2.2 Rp hRp

/-- **`pc1_plain` on K6's armed run** (`ready_pc1_plain_T` lifted). -/
theorem ready_pc1_plain_K6 (hS : K6Stretch P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc1Plain P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)) usb
      sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_lift P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc1_plain_T P _ usb sreq y τ T' hT hWf)

/-- **`pc2_plain` on K6's armed run** (`ready_pc2_plain_T` lifted). -/
theorem ready_pc2_plain_K6 (hS : K6Stretch P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc2Plain P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)) usb
      sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_lift P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc2_plain_T P _ usb sreq y τ T' hT hWf)

/-- **`pc2_arm` on K6's armed run** (`ready_pc2_arm_T` lifted). -/
theorem ready_pc2_arm_K6 (hS : K6Stretch P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc2Arm P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)) usb
      sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_lift P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc2_arm_T P _ usb sreq y τ T' hT hWf)

/-- **`pc1_spare` on K6's armed run** (`ready_pc1_spare_T` lifted). -/
theorem ready_pc1_spare_K6 (hS : K6Stretch P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc1Spare P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0)) usb
      sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_lift P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc1_spare_T P _ usb sreq y τ T' hT hWf)

/-- **`pc2_plain_spare` on K6's armed run** (`ready_pc2_plain_spare_T` lifted). -/
theorem ready_pc2_plain_spare_K6 (hS : K6Stretch P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc2PlainSpare P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0))
      usb sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_lift P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc2_plain_spare_T P _ usb sreq y τ T' hT hWf)

/-- **`pc2_arm_spare` on K6's armed run** (`ready_pc2_arm_spare_T` lifted). -/
theorem ready_pc2_arm_spare_K6 (hS : K6Stretch P win usb sreq isArm edge ftwt pett kt A0 y s T) :
    RdyPc2ArmSpare P (winS6 win (fun n => runBT6 P win usb sreq isArm edge ftwt pett kt n A0))
      usb sreq y (fun n => (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.base) T :=
  k6_lift P win usb sreq isArm edge ftwt pett kt A0 y s T hS _
    (fun τ T' hT hWf => ready_pc2_arm_spare_T P _ usb sreq y τ T' hT hWf)

end

#print axioms ready_pc1_plain_K6
#print axioms ready_pc2_plain_K6
#print axioms ready_pc2_arm_K6
#print axioms ready_pc1_spare_K6
#print axioms ready_pc2_plain_spare_K6
#print axioms ready_pc2_arm_spare_K6

end JLane
