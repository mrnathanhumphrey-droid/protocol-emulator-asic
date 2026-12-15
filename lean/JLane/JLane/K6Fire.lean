import JLane.K6P
import JLane.K6Ready
import JLane.K6Ord
/-!
# K6Fire — the window counter's fire on K6's armed run (POS-1 item 2, 12-10)

**The event.** A windowed ARM (ARM `count[2]`, after a `WIN`) arms with no timeout of its own
(`pe_engine.v`: `notmo_n := 1` under `a_cnt[2]`). Its window FIRES, EARLY (an edge while the count
is below `lo`) or LATE (the count reaches `hi`): the lane's timestamp is set to `now` and its
no-timeout bit cleared, so its next pick takes the ARM's timeout path. Nothing else moves. The
Python model takes it as the input `wf` of `step_b.step_bpr6`, and `gate_replay_k6` replays the
RTL's windowed runs against it field by field (must-fire `M_RK6_NOWF`).

**Why no run theorem is restated.** Every K6 run theorem is stated from an ARBITRARY start state
(`runBT6 … j A`, `runBPR6 … j B`). A run with a fire into state `f` is, from `f` on, the same run
started at the fired state. So each theorem applies to the segment after the fire as it stands,
once its start-state premises hold there -- and a fire writes only the fields `ts`, the rebase bit
`reb` and the no-timeout latch `nt`, which none of those premises read:

* `wf6_fireTs`, `ord6_fireTs`, `ok6`-free: the well-formedness and order invariants (they read the
  slots, the buffer, the port and the tags);
* `armNCA_fire`, `armB_fire`, `armed_fire`, `head_fire`: the armed-run premises;
* `pc1_readyT6_fire` -- `pc1_readyT6` from the fired state, as the composition the certificate
  relies on: a windowed FALLTHROUGH ARM whose fire comes late enough (`23 + B < d` after it) has
  PC+1 as its valid head when the timeout path is taken; an earlier fire does not meet `hd`, and
  the certificate prices that PC+1 as a refill (`branch_budget.ft_timeout_room`: the room of a
  windowed ARM is its earliest fire, `lane_cert.WIN_FIRE_FLOOR`).

`TagProv` (K6Tag) reads the timeout and so the fired `ts`; it is a contract, checked on the RTL every
cycle by `gate_replay_k6`, which now includes the windowed runs.
-/
namespace JLane

/-- **The fire on the lanes `wf`**: their `ts := t` (the fire's cycle) and their rebase bit
cleared; every other field as it was. -/
def EngBK.fireTs (wf : Lane → Bool) (t : Nat) (X : EngBK) : EngBK where
  x := { X.x with e := { X.x.e with ts := fun l => if wf l = true then t else X.x.e.ts l } }
  pkill := X.pkill
  reb := fun l => if wf l = true then false else X.reb l
  pedge := X.pedge
  bedge := X.bedge
  sedge := X.sedge

/-- The fire on the armed run's state. -/
def EngBA.fire (wf : Lane → Bool) (t : Nat) (A : EngBA) : EngBA :=
  { A with X := A.X.fireTs wf t }

/-- The fire on the latched state: the no-timeout latch cleared on the firing lanes. -/
def EngBP.fire (wf : Lane → Bool) (t : Nat) (B : EngBP) : EngBP :=
  { B with A := B.A.fire wf t, nt := fun l => if wf l = true then false else B.nt l }

/-! ### What a fire leaves alone -/

theorem fireTs_base (wf : Lane → Bool) (t : Nat) (X : EngBK) :
    (X.fireTs wf t).base = { X.base with e := { X.base.e with
      ts := fun l => if wf l = true then t else X.base.e.ts l } } := by
  unfold EngBK.fireTs EngBK.base
  cases X.pkill <;> rfl

theorem fireTs_none (t : Nat) (X : EngBK) : X.fireTs (fun _ => false) t = X := by
  unfold EngBK.fireTs
  cases X; rfl

/-- **Wf6 survives a fire**: it reads no `ts`, no `reb`. -/
theorem wf6_fireTs (wf : Lane → Bool) (t : Nat) (X : EngBK) (h : Wf6 X) :
    Wf6 (X.fireTs wf t) := by
  cases X with
  | mk x pkill reb pedge bedge sedge =>
    cases pkill <;> exact ⟨h.disp, h.hf, h.fe, h.fnb, h.bh, h.sf, h.ki⟩

/-- **Ord6 survives a fire**: it reads the slots' indices, the buffer and the port only. -/
theorem ord6_fireTs (wf : Lane → Bool) (t : Nat) (X : EngBK) (h : Ord6 X) :
    Ord6 (X.fireTs wf t) :=
  ⟨h.ol, h.o3, h.o4, h.o5⟩

theorem armed_fire (wf : Lane → Bool) (t : Nat) (A : EngBA) (l : Lane) :
    (A.fire wf t).armed l = A.armed l := rfl

theorem head_fire (wf : Lane → Bool) (t : Nat) (A : EngBA) (l : Lane) :
    (A.fire wf t).X.x.e.headValid l = A.X.x.e.headValid l := rfl

/-- The armed lanes stay out of their own dispatch across a fire. -/
theorem armNCA_fire (wf : Lane → Bool) (t : Nat) (A : EngBA) (h : ArmNCA A) :
    ArmNCA (A.fire wf t) := h

/-- ArmB (window lanes armed) survives a fire. -/
theorem armB_fire (wf : Lane → Bool) (t : Nat) (A : EngBA) (h : ArmB A) :
    ArmB (A.fire wf t) := ⟨h.w1, h.w2⟩

/-- The fire's own effect, as the RTL's: `ts` is the fire's cycle on a firing lane. -/
theorem fire_ts (wf : Lane → Bool) (t : Nat) (A : EngBA) (l : Lane) (h : wf l = true) :
    (A.fire wf t).X.x.e.ts l = t := by
  show (if wf l = true then t else A.X.x.e.ts l) = t
  rw [if_pos h]

theorem fire_nt (wf : Lane → Bool) (t : Nat) (B : EngBP) (l : Lane) (h : wf l = true) :
    (B.fire wf t).nt l = false := by
  show (if wf l = true then false else B.nt l) = false
  rw [if_pos h]

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **`pc1_readyT6` after a fire** (POS-1 item 2): the run from the fired state `A0.fire wf t` is a
K6 armed run like any other, so PC+1's readiness at the timeout path holds there under the same
premises -- the start-state ones (ArmNCA, armed, the empty head, the buffer's tag) carried across
the fire by the lemmas above. -/
theorem pc1_readyT6_fire (wf : Lane → Bool) (t : Nat) (A0 : EngBA)
    (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (hy : P.live y = true) (B d : Nat) (hd : 23 + B < d)
    (hW : ∀ j, j ≤ d → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j (A0.fire wf t)).X)
    (hnc : ArmNCA A0) (harm : A0.armed y = true)
    (hfl : ∀ j, j < d →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j (A0.fire wf t)).ends win y = false)
    (hend : (runBT6 P win usb sreq isArm edge ftwt pett kt d (A0.fire wf t)).ends win y = true)
    (hh : A0.X.x.e.headValid y = false)
    (hb0 : A0.X.x.buf y = true → A0.X.bedge y = false)
    (hpet : ∀ j, j < 23 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j (A0.fire wf t)).X.x.e.headValid y = false →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j (A0.fire wf t)).X.x.e.pst = .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j (A0.fire wf t)).X.base).pst
        ≠ .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j (A0.fire wf t)).X.base).pl
        = y →
      pett (runBT6 P win usb sreq isArm edge ftwt pett kt j (A0.fire wf t)).X.x.e.now = false)
    (hsp : ∀ j, j < 23 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j (A0.fire wf t)).X.pedge = true →
      Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt j (A0.fire wf t)).X.x.e →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j (A0.fire wf t)).X.x.e.spareValid y = false)
    (hB : chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (23 + B) (A0.fire wf t) ≤ B)
    (hkeep : (runBT6 P win usb sreq isArm edge ftwt pett kt d (A0.fire wf t)).X.x.e.headValid y
        = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt d (A0.fire wf t)).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt d (A0.fire wf t)).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt d (A0.fire wf t)).X.x.e.now y) :
    (runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) (A0.fire wf t)).X.x.e.headValid y
        = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) (A0.fire wf t)).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) (A0.fire wf t)).X.x.e.sel y)
      = (runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) (A0.fire wf t)).X.x.nr y :=
  pc1_readyT6 P win usb sreq isArm edge ftwt pett kt y hy (A0.fire wf t) B d hd hW
    (armNCA_fire wf t A0 hnc) (by rw [armed_fire]; exact harm) hfl hend
    (by rw [head_fire]; exact hh) hb0 hpet hsp hB hkeep

end

#print axioms wf6_fireTs
#print axioms ord6_fireTs
#print axioms armNCA_fire
#print axioms armB_fire
#print axioms pc1_readyT6_fire

end JLane
