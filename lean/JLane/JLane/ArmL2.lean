import JLane.ArmQ
/-!
# The two-pin level ARM (`l_arm2`) on the armed run (Wilson 11-24; the park clears it, 11-23)

The RTL (pe_engine.v): an ARM latches `l_arm2 <= a_mod[0]` (bundle 1, the two-pin level mode);
the clocked park writes `l_arm2 <= 0`; otherwise it holds. An `arm2` arming's edge is a cycle where
BOTH pins sit at the level (`arm_hit = l_arm2 ? (arm2_a & arm2_b) : edge & arm_q_ok`): QUAL's
`arm_q_ok` is in the single-pin branch only, so QUAL does not gate a two-pin arming.

As `ArmQ` did for QUAL, the edge stays abstract (`edge`, read off the trace) and the latch rides on
top of the QUAL run:
* `EngBQ2` is `EngBQ` with `arm2`; `stepBQ2` is `stepBPQ` on the `EngBQ` part (`stepBQ2_Q`,
  `runBQ2_Q`, `runBQ2_B`: every result on `runBPQ` / `runBPR` holds unchanged);
  `stepBQ2_park_arm2` is the park ruling, `stepBQ2_arm_arm2` the ARM's latch from `mod[0]`
  (`arm2W`), `stepBQ2_arm2_keep` the hold;
* `armOK` is the RTL's hit condition on the latches: the two-pin level (`lvl2`) for an `arm2`
  lane (`armOK_arm2`: QUAL ignored), `ArmQ.qualOK` otherwise (`armOK_plain`); `ArmEdges` says
  the trace's edges respect it along the run (the replay's obligation). It gives QUAL's
  obligation on the single-pin lanes (`armEdges_qual`) and the two-pin level on the `arm2` lanes
  (`armEdges_level`).
-/
namespace JLane

/-- The QUAL run's state with the two-pin level latch (`l_arm2`). -/
structure EngBQ2 where
  Q    : EngBQ
  arm2 : Lane → Bool

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat) (qualW : EngB → Bool) (arm2W : EngB → Bool)

/-- **One cycle with `l_arm2`**: `stepBPQ`, and the latch -- cleared by the park, set from the
ARM's `mod[0]` (`arm2W`), else held. -/
def stepBQ2 (wd nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (Q2 : EngBQ2) : EngBQ2 where
  Q := stepBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wd nw pet k Q2.Q
  arm2 := fun l => if Q2.Q.B.parks isPark l = true then false
    else if Q2.Q.B.A.arms P isArm l = true then arm2W Q2.Q.B.A.X.base else Q2.arm2 l

/-- `n` cycles, the inputs read by time as `runBPQ`. -/
def runBQ2 (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) :
    Nat → EngBQ2 → EngBQ2
  | 0, Q2 => Q2
  | n + 1, Q2 => stepBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W
      (wdt (runBQ2 wdt nwt pett kt n Q2).Q.B.A.X.x.e.now)
      (nwt (runBQ2 wdt nwt pett kt n Q2).Q.B.A.X.x.e.now)
      (pett (runBQ2 wdt nwt pett kt n Q2).Q.B.A.X.x.e.now)
      (kt (runBQ2 wdt nwt pett kt n Q2).Q.B.A.X.x.e.now) (runBQ2 wdt nwt pett kt n Q2)

/-- The `EngBQ` part steps as `stepBPQ`. -/
theorem stepBQ2_Q (wd nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (Q2 : EngBQ2) :
    (stepBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wd nw pet k Q2).Q
      = stepBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wd nw pet k Q2.Q := rfl

/-- **The `EngBQ` part runs as `runBPQ`.** -/
theorem runBQ2_Q (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (Q0 : EngBQ2) :
    ∀ n, (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n Q0).Q
      = runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0.Q
  | 0 => rfl
  | n + 1 => by
    show stepBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW
        (wdt (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt
          n Q0).Q.B.A.X.x.e.now)
        (nwt (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt
          n Q0).Q.B.A.X.x.e.now)
        (pett (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt
          n Q0).Q.B.A.X.x.e.now)
        (kt (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt
          n Q0).Q.B.A.X.x.e.now)
        (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n Q0).Q
      = runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt (n + 1) Q0.Q
    rw [runBQ2_Q wdt nwt pett kt Q0 n]
    rfl

/-- **The `EngBP` part runs as `runBPR`**: every armed-run result holds on the `l_arm2` run. -/
theorem runBQ2_B (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (Q0 : EngBQ2) (n : Nat) :
    (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n Q0).Q.B
      = runBPR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt nwt pett kt n Q0.Q.B := by
  rw [runBQ2_Q]
  exact runBPQ_B P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt Q0.Q n

/-- **The park clears `l_arm2`** (Wilson 11-23). -/
theorem stepBQ2_park_arm2 (wd nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (Q2 : EngBQ2)
    (l : Lane) (h : Q2.Q.B.parks isPark l = true) :
    (stepBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wd nw pet k Q2).arm2 l
      = false := by
  show (if Q2.Q.B.parks isPark l = true then false
    else if Q2.Q.B.A.arms P isArm l = true then arm2W Q2.Q.B.A.X.base else Q2.arm2 l) = false
  rw [if_pos h]

/-- **An ARM latches `l_arm2` from `mod[0]`.** -/
theorem stepBQ2_arm_arm2 (wd nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (Q2 : EngBQ2)
    (l : Lane) (hp : Q2.Q.B.parks isPark l = false) (ha : Q2.Q.B.A.arms P isArm l = true) :
    (stepBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wd nw pet k Q2).arm2 l
      = arm2W Q2.Q.B.A.X.base := by
  show (if Q2.Q.B.parks isPark l = true then false
    else if Q2.Q.B.A.arms P isArm l = true then arm2W Q2.Q.B.A.X.base else Q2.arm2 l) = _
  rw [hp, if_neg (by simp), if_pos ha]

/-- Otherwise `l_arm2` holds. -/
theorem stepBQ2_arm2_keep (wd nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (Q2 : EngBQ2)
    (l : Lane) (hp : Q2.Q.B.parks isPark l = false) (ha : Q2.Q.B.A.arms P isArm l = false) :
    (stepBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wd nw pet k Q2).arm2 l
      = Q2.arm2 l := by
  show (if Q2.Q.B.parks isPark l = true then false
    else if Q2.Q.B.A.arms P isArm l = true then arm2W Q2.Q.B.A.X.base else Q2.arm2 l) = _
  rw [hp, ha]
  simp

/-- The RTL's hit condition on the latches: an `arm2` lane's edge is a cycle with both pins at
the level (`lvl2`); any other lane's is `arm_q_ok` (`ArmQ.qualOK`). -/
def armOK (uL : Lane) (se0 lvl2 : Bool) (qual arm2 : Lane → Bool) (l : Lane) : Bool :=
  if arm2 l = true then lvl2 else qualOK uL se0 qual l

/-- **QUAL does not gate a two-pin level arming.** -/
theorem armOK_arm2 (uL : Lane) (se0 lvl2 : Bool) (qual arm2 : Lane → Bool) (l : Lane)
    (h : arm2 l = true) : armOK uL se0 lvl2 qual arm2 l = lvl2 := by
  unfold armOK; rw [if_pos h]

/-- A single-pin arming is gated by `arm_q_ok` as before. -/
theorem armOK_plain (uL : Lane) (se0 lvl2 : Bool) (qual arm2 : Lane → Bool) (l : Lane)
    (h : arm2 l = false) : armOK uL se0 lvl2 qual arm2 l = qualOK uL se0 qual l := by
  unfold armOK; rw [h]; rfl

/-- **The trace's edges respect `arm_hit` along the run** (the replay's obligation): `se0t` is
`usb_qual_ok` by time, `lvl2t t l` the two pins of `l`'s level arming both at the level at `t`. -/
def ArmEdges (uL : Lane) (se0t : Nat → Bool) (lvl2t : Nat → Lane → Bool)
    (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (Q0 : EngBQ2) :
    Prop :=
  ∀ n l,
    (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n
      Q0).Q.B.A.hit l = true →
    armOK uL
      (se0t (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n
        Q0).Q.B.A.X.x.e.now)
      (lvl2t (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt
        n Q0).Q.B.A.X.x.e.now l)
      (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n
        Q0).Q.qual
      (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n
        Q0).arm2 l = true

/-- **On a single-pin lane, `ArmEdges` is QUAL's obligation.** -/
theorem armEdges_qual (uL : Lane) (se0t : Nat → Bool) (lvl2t : Nat → Lane → Bool)
    (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (Q0 : EngBQ2)
    (hE : ArmEdges P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W uL se0t lvl2t wdt
      nwt pett kt Q0) (n : Nat) (l : Lane)
    (h2 : (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n
      Q0).arm2 l = false)
    (hh : (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n
      Q0).Q.B.A.hit l = true) :
    qualOK uL
      (se0t (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n
        Q0).Q.B.A.X.x.e.now)
      (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n
        Q0).Q.qual l = true := by
  have := hE n l hh
  rw [armOK_plain _ _ _ _ _ _ h2] at this
  exact this

/-- **On a two-pin level lane, every edge is a cycle with both pins at the level** (QUAL aside). -/
theorem armEdges_level (uL : Lane) (se0t : Nat → Bool) (lvl2t : Nat → Lane → Bool)
    (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (Q0 : EngBQ2)
    (hE : ArmEdges P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W uL se0t lvl2t wdt
      nwt pett kt Q0) (n : Nat) (l : Lane)
    (h2 : (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n
      Q0).arm2 l = true)
    (hh : (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n
      Q0).Q.B.A.hit l = true) :
    lvl2t (runBQ2 P win usb sreq isArm edge isFT offW ntW isPark hdW qualW arm2W wdt nwt pett kt n
      Q0).Q.B.A.X.x.e.now l = true := by
  have := hE n l hh
  rw [armOK_arm2 _ _ _ _ _ _ h2] at this
  exact this

end

end JLane
