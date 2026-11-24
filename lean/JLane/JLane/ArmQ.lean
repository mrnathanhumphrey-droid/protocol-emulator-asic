import JLane.ArmW
/-!
# QUAL on the RTL-side armed run (11-24, Wilson's park ruling 11-23)

The RTL (pe_engine.v): an ARM latches QUAL from `count[1]` at its writeback
(`l_armqual[cur] <= a_cnt[1]`); the clocked park clears it (Wilson 11-23: the park clears
`l_armft`, `l_armqual`, `l_arm2`); otherwise it holds. A single-pin ARM's edge counts only when
`arm_q_ok = ~l_armqual | ((gi == USB_LANE) & usb_qual_ok)` -- the USB lane after an SE0 run of at
least `USB_N_J` (`usb_qual_ok`).

The armed run keeps the edge abstract (`edge`, the cycle the arming's edge counts, read off the
trace), so QUAL enters in two parts:
* the latch: `EngBQ` is `EngBP` with `qual`, and `stepBPQ` is `stepBPR` on the `EngBP` part
  (`stepBPQ_B`, `runBPQ_B`: every `runBPR` result -- ArmW's half range included -- holds on it
  unchanged); `stepBPQ_park_qual` is the ruling, `stepBPQ_arm_qual` the ARM's latch,
  `stepBPQ_qual_keep` the hold;
* the qualifier: `QualEdges` says the trace's edges respect `arm_q_ok` along the run (the replay's
  obligation). Under it, a QUAL lane off the USB lane never takes an edge (`qual_no_edge`); with a
  no-timeout ARM its arming never ends (`qual_nt_no_end`) and stays armed until the watchdog
  (`qual_nt_stays_armed`; every later cycle: `ArmQInv.qual_nt_armed_forever`). The park's rise is
  unconstrained: the park leaves `qual` false.

Images never reach that hang: `pe_isa.arm_lane_problems` refuses a QUAL ARM off the USB lane
(both ways in `test/run_arm2.py`: `qual_off_usb_lane` refused, `qual_on_usb_lane` accepted).
Corpus 11-24: 17 QUAL ARM words in 89 images, all on the USB lane, all no-timeout.

Not modelled: the two-pin level ARM (`l_arm2`, which `arm_q_ok` does not gate).
-/
namespace JLane

/-- The armed run's state with the QUAL latch (`l_armqual`). -/
structure EngBQ where
  B    : EngBP
  qual : Lane → Bool

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat) (qualW : EngB → Bool)

/-- **One cycle with QUAL**: `stepBPR`, and the latch -- cleared by the park, set from the ARM's
`count[1]` (`qualW`), else held. -/
def stepBPQ (wd nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (Q : EngBQ) : EngBQ where
  B := stepBPR P win usb sreq isArm edge isFT offW ntW isPark hdW wd nw pet k Q.B
  qual := fun l => if Q.B.parks isPark l = true then false
    else if Q.B.A.arms P isArm l = true then qualW Q.B.A.X.base else Q.qual l

/-- `n` cycles, the inputs read by time as `runBPR`. -/
def runBPQ (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) : Nat → EngBQ → EngBQ
  | 0, Q => Q
  | n + 1, Q => stepBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW
      (wdt (runBPQ wdt nwt pett kt n Q).B.A.X.x.e.now) (nwt (runBPQ wdt nwt pett kt n Q).B.A.X.x.e.now)
      (pett (runBPQ wdt nwt pett kt n Q).B.A.X.x.e.now) (kt (runBPQ wdt nwt pett kt n Q).B.A.X.x.e.now) (runBPQ wdt nwt pett kt n Q)

/-- The `EngBP` part steps as `stepBPR`. -/
theorem stepBPQ_B (wd nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (Q : EngBQ) :
    (stepBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wd nw pet k Q).B
      = stepBPR P win usb sreq isArm edge isFT offW ntW isPark hdW wd nw pet k Q.B := rfl

/-- **The `EngBP` part runs as `runBPR`**: every result on `runBPR` holds on the QUAL run. -/
theorem runBPQ_B (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (Q0 : EngBQ) :
    ∀ n, (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B
      = runBPR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt nwt pett kt n Q0.B
  | 0 => rfl
  | n + 1 => by
    show stepBPR P win usb sreq isArm edge isFT offW ntW isPark hdW
        (wdt (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.A.X.x.e.now)
        (nwt (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.A.X.x.e.now)
        (pett (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.A.X.x.e.now) (kt (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.A.X.x.e.now)
        (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B
      = runBPR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt nwt pett kt (n + 1) Q0.B
    rw [runBPQ_B wdt nwt pett kt Q0 n]
    rfl

/-- **The park clears QUAL** (Wilson 11-23). -/
theorem stepBPQ_park_qual (wd nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (Q : EngBQ) (l : Lane)
    (h : Q.B.parks isPark l = true) :
    (stepBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wd nw pet k Q).qual l = false := by
  show (if Q.B.parks isPark l = true then false
    else if Q.B.A.arms P isArm l = true then qualW Q.B.A.X.base else Q.qual l) = false
  rw [if_pos h]

/-- **An ARM latches QUAL from `count[1]`.** -/
theorem stepBPQ_arm_qual (wd nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (Q : EngBQ) (l : Lane)
    (hp : Q.B.parks isPark l = false) (ha : Q.B.A.arms P isArm l = true) :
    (stepBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wd nw pet k Q).qual l
      = qualW Q.B.A.X.base := by
  show (if Q.B.parks isPark l = true then false
    else if Q.B.A.arms P isArm l = true then qualW Q.B.A.X.base else Q.qual l) = _
  rw [hp, if_neg (by simp), if_pos ha]

/-- Otherwise QUAL holds. -/
theorem stepBPQ_qual_keep (wd nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (Q : EngBQ) (l : Lane)
    (hp : Q.B.parks isPark l = false) (ha : Q.B.A.arms P isArm l = false) :
    (stepBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wd nw pet k Q).qual l
      = Q.qual l := by
  show (if Q.B.parks isPark l = true then false
    else if Q.B.A.arms P isArm l = true then qualW Q.B.A.X.base else Q.qual l) = _
  rw [hp, ha]
  simp

/-- The RTL's `arm_q_ok`: not QUAL, or the USB lane `uL` with its SE0 run (`usb_qual_ok`). -/
def qualOK (uL : Lane) (se0 : Bool) (qual : Lane → Bool) (l : Lane) : Bool :=
  !qual l || (decide (l = uL) && se0)

/-- **The trace's edges respect QUAL along the run** (the replay's obligation): every edge taken
by a lane latched QUAL is on a cycle where `arm_q_ok` holds; `se0t` is `usb_qual_ok` by time. -/
def QualEdges (uL : Lane) (se0t : Nat → Bool) (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool)
    (kt : Nat → Lane → Nat) (Q0 : EngBQ) : Prop :=
  ∀ n l,
    (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.A.hit l
      = true →
    qualOK uL (se0t (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n
      Q0).B.A.X.x.e.now)
      (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).qual l
      = true

/-- **A QUAL lane off the USB lane never takes an edge.** -/
theorem qual_no_edge (uL : Lane) (se0t : Nat → Bool) (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool)
    (kt : Nat → Lane → Nat) (Q0 : EngBQ)
    (hQ : QualEdges P win usb sreq isArm edge isFT offW ntW isPark hdW qualW uL se0t wdt nwt pett kt Q0)
    (n : Nat) (l : Lane) (hl : l ≠ uL)
    (hq : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).qual l
      = true) :
    (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.A.hit l
      = false := by
  cases hh : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n
      Q0).B.A.hit l
  · rfl
  · have := hQ n l hh
    unfold qualOK at this
    rw [hq] at this
    simp [hl] at this

/-- **A no-timeout QUAL arming off the USB lane never ends**: no edge, no timeout. -/
theorem qual_nt_no_end (uL : Lane) (se0t : Nat → Bool) (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool)
    (kt : Nat → Lane → Nat) (Q0 : EngBQ)
    (hQ : QualEdges P win usb sreq isArm edge isFT offW ntW isPark hdW qualW uL se0t wdt nwt pett kt Q0)
    (n : Nat) (l : Lane) (hl : l ≠ uL)
    (hq : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).qual l
      = true)
    (hnt : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.nt l
      = true) :
    (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.ends win l
      = false := by
  unfold EngBP.ends
  rw [qual_no_edge P win usb sreq isArm edge isFT offW ntW isPark hdW qualW uL se0t wdt nwt pett kt Q0
    hQ n l hl hq, stepBPR_nt_no_tmo _ win l hnt]
  rfl

/-- **...and stays armed into the next cycle, unless the watchdog fires.** -/
theorem qual_nt_stays_armed (uL : Lane) (se0t : Nat → Bool) (wdt nwt : Nat → Lane → Bool) (pett : Nat → Bool)
    (kt : Nat → Lane → Nat) (Q0 : EngBQ)
    (hQ : QualEdges P win usb sreq isArm edge isFT offW ntW isPark hdW qualW uL se0t wdt nwt pett kt Q0)
    (n : Nat) (l : Lane) (hl : l ≠ uL)
    (hq : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).qual l
      = true)
    (hnt : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.nt l
      = true)
    (ha : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n Q0).B.A.armed
      l = true)
    (hwd : wdt (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n
      Q0).B.A.X.x.e.now l = false) :
    (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt (n + 1)
      Q0).B.A.armed l = true := by
  have he := qual_nt_no_end P win usb sreq isArm edge isFT offW ntW isPark hdW qualW uL se0t wdt
    nwt pett kt Q0 hQ n l hl hq hnt
  generalize hB : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt n
    Q0) = Q at he ha hwd
  have hs : (runBPQ P win usb sreq isArm edge isFT offW ntW isPark hdW qualW wdt nwt pett kt (n + 1)
      Q0).B.A.armed l
      = (if (Q.B.ends win l || wdt Q.B.A.X.x.e.now l) = true then false
        else if (Q.B.A.arms P isArm l || Q.B.parks isPark l) = true then true
        else Q.B.A.armed l) := by
    rw [← hB]; rfl
  rw [hs, he, hwd]
  simp only [Bool.or_self, Bool.false_eq_true, if_false]
  split <;> simp_all

end

end JLane
