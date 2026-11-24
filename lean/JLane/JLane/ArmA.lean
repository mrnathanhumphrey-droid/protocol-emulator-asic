import JLane.RtlRun
/-!
# Lemma (a) on the RTL-side run (Wilson 11-24, K6's placement)

Wilson 11-24: "While a lane is FT-armed, its edge word is never in the head slot." It holds of
the RTL-side run `runBTR` (the no-swap writeback `nw`, `SwapRen.selR`), not of the spec engine
BufEng, where the renaming exchanges head and spare on a no-swap lane.

The edge word is named by its fetch index `E` (OrderH's `hidxH` / K7: the ARM head's index + 1 at
the arming writeback); the statement holds for any `E` meeting the filing premise.

* `ArmNCA`, `armNCA_step`, `armNCA_run` -- an armed lane is not in its own dispatch
  (`ArmInvB`'s first half, on the RTL-side run): the dispatcher's mask holds it out, and an
  arming is at a writeback, after which the FSM is idle;
* `sel_armed` -- while armed and not ending, the lane's select does not move: it is never at its
  own writeback, so neither `selNext` nor the no-swap `selR` moves it;
* `head_after_arm` -- **K6's placement**: at an arming writeback with no swap (`nw`), the head
  select stays on the ARM's slot, and that slot is freed (the retiring writeback clears it): the
  head holds no word at all the cycle after;
* `head_step` -- a step of an armed, non-ending lane puts the word `E` in its head only by a
  capture or a buffer load of `E` into the head slot;
* `lemma_a` -- from the arming writeback `t0` on, while the lane stays armed, its head never
  holds `E`.

Premises, with the RTL rule each stands for (agent 1, 11-24, pe_engine.v):
* `harm`, `hnw` -- the FT ARM's writeback is a no-swap one (`ft_k6 = FT ARM && !ft_spt`: the
  spare holds or is receiving the edge word). The inverted start-up order (the spare holding PC+1,
  `dw_image`) takes the ordinary swap and is outside this lemma (`ft_edge_startup`, owed);
* `hcapE`, `hloadE` -- **the filing rule**: the edge word is never filed into the head -- a
  capture of index `E` never targets the head slot (`cix = pedge ? six : ...`), and the buffer
  never loads `E` into it (`cap_tobuf`, the buffered edge word loads into the spare). In the model
  the edge word's slot fetch is latched at issue (`pb = false`, `pslot`), so for it `hcapE` reads
  "its latched slot is the spare"; a base refill (`pb = true`, `capSlot`: empty head first)
  carrying `E` is exactly what `hcapE` excludes;
* `h0` -- `ArmNCA` at the start (`armNCA_of_unarmed`: nothing armed at the start).
-/
namespace JLane

/-- Lane `y`'s head slot holds the word with fetch index `E`. -/
def EngBK.headHolds (X : EngBK) (y : Lane) (E : Nat) : Bool :=
  X.x.e.actv y (X.x.e.sel y) && decide (X.x.sq y (X.x.e.sel y) = E)

/-- An armed lane is not in its own dispatch (`ArmInvB`'s first half, on `EngBA`). -/
def ArmNCA (A : EngBA) : Prop :=
  ∀ l, A.armed l = true → ¬(A.X.x.e.st ≠ .idle ∧ A.X.x.e.cur = l)

theorem armNCA_of_unarmed (A : EngBA) (h : ∀ l, A.armed l = false) : ArmNCA A := by
  intro l ha
  rw [h l] at ha
  cases ha

/-- The dispatch after the cycle never names an armed lane not in its own dispatch now. -/
theorem disp_ne_armed (win : Engine → Option Lane) (armed : Lane → Bool) (e : Engine) (l : Lane)
    (ha : armed l = true) (hnc : ¬(e.st ≠ .idle ∧ e.cur = l))
    (hne : (dispNext (winA win armed) e).st ≠ .idle) :
    (dispNext (winA win armed) e).cur ≠ l := by
  revert hne
  unfold dispNext
  cases hs : e.st with
  | wb => intro h; exact absurd rfl h
  | drive => intro _ hc; exact hnc ⟨by rw [hs]; decide, hc⟩
  | idle =>
    have hw := winA_not_armed win armed e l ha
    cases hv : winA win armed e with
    | none => intro h; exact absurd rfl h
    | some w =>
      have hwl : w ≠ l := fun h => hw (by rw [hv, h])
      dsimp only
      split
      · intro _ hc; exact hwl hc
      · intro h; exact absurd rfl h

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- The dispatch registers after a `stepBTR` cycle: the base step's, the winner masked. -/
theorem stepBTR_disp (nw : Lane → Bool) (k : Lane → Nat) (A : EngBA) :
    (stepBTR P win usb sreq isArm edge nw k A).X.x.e.st
        = (dispNext (winA win A.armed) A.X.x.e).st ∧
      (stepBTR P win usb sreq isArm edge nw k A).X.x.e.cur
        = (dispNext (winA win A.armed) A.X.x.e).cur := by
  have h1 : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.st
      = (dispNext (winA win A.armed) A.X.base.e).st := rfl
  have h2 : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.cur
      = (dispNext (winA win A.armed) A.X.base.e).cur := rfl
  rw [h1, h2, base_e]
  exact ⟨rfl, rfl⟩

/-- Arming happens only at a writeback. -/
theorem arms_wb (A : EngBA) (l : Lane) (h : A.X.x.e.st ≠ .wb) : A.arms P isArm l = false := by
  unfold EngBA.arms; simp [h]

/-- **`ArmNCA` is kept by the step.** -/
theorem armNCA_step (nw : Lane → Bool) (k : Lane → Nat) (A : EngBA) (hA : ArmNCA A) :
    ArmNCA (stepBTR P win usb sreq isArm edge nw k A) := by
  intro l ha
  obtain ⟨hst, hcur⟩ := stepBTR_disp P win usb sreq isArm edge nw k A
  rw [hst, hcur]
  have ha' : (if A.ends win l = true then false
      else if A.arms P isArm l = true then true else A.armed l) = true := ha
  by_cases hw : A.X.x.e.st = .wb
  · rintro ⟨hne, -⟩
    apply hne
    simp [dispNext, hw]
  · rw [arms_wb P isArm A l hw] at ha'
    have hal : A.armed l = true := by
      revert ha'
      split
      · intro h; cases h
      · simp
    rintro ⟨hne, hc⟩
    exact disp_ne_armed win A.armed A.X.x.e l hal (hA l hal) hne hc

theorem armNCA_run (nwt : Nat → Lane → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)
    (h0 : ArmNCA A0) : ∀ n, ArmNCA (runBTR P win usb sreq isArm edge nwt kt n A0)
  | 0 => h0
  | n + 1 => armNCA_step P win usb sreq isArm edge _ _ _ (armNCA_run nwt kt A0 h0 n)

/-- An armed lane under `ArmNCA` is not at its own writeback. -/
theorem not_wb_armed (A : EngBA) (hA : ArmNCA A) (l : Lane) (ha : A.armed l = true) :
    ¬(A.X.x.e.st = .wb ∧ A.X.x.e.cur = l) := by
  rintro ⟨hw, hc⟩
  exact hA l ha ⟨by rw [hw]; decide, hc⟩

/-- The select after a `stepBTR` cycle of a lane whose arming does not end. -/
theorem stepBTR_sel (nw : Lane → Bool) (k : Lane → Nat) (A : EngBA) (l : Lane)
    (hne : A.ends win l = false) :
    (stepBTR P win usb sreq isArm edge nw k A).X.x.e.sel l = selR P nw A.X.base l := by
  show (if A.ends win l = true then keepSlot A.X.base l (k l) else selR P nw A.X.base l) = _
  rw [hne]
  rfl

/-- **While armed and not ending, the select does not move.** -/
theorem sel_armed (nw : Lane → Bool) (k : Lane → Nat) (A : EngBA) (hA : ArmNCA A) (l : Lane)
    (ha : A.armed l = true) (hne : A.ends win l = false) :
    (stepBTR P win usb sreq isArm edge nw k A).X.x.e.sel l = A.X.x.e.sel l := by
  rw [stepBTR_sel P win usb sreq isArm edge nw k A l hne]
  have hb := base_e A.X
  have hnw := not_wb_armed A hA l ha
  unfold selR selNext
  rw [hb]
  cases hn : nw l
  · simp only [Bool.false_eq_true, if_false]
    split
    · rename_i h
      exact absurd ⟨h.1, h.2.1.symm⟩ hnw
    · rfl
  · rfl

/-- **K6's placement: at a no-swap arming writeback the head is freed and stays the head.** -/
theorem head_after_arm (nw : Lane → Bool) (k : Lane → Nat) (A : EngBA) (hA : ArmNCA A)
    (y : Lane) (E : Nat) (harm : A.arms P isArm y = true) (hnw : nw y = true) :
    (stepBTR P win usb sreq isArm edge nw k A).X.headHolds y E = false ∧
      (stepBTR P win usb sreq isArm edge nw k A).X.x.e.sel y = A.X.x.e.sel y := by
  have harm' := harm
  unfold EngBA.arms at harm'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at harm'
  obtain ⟨⟨⟨hst, hy⟩, hret⟩, -⟩ := harm'
  -- the lane is not armed at its own writeback, so its arming does not end there
  have hna : A.armed y = false := by
    cases h : A.armed y
    · rfl
    · exact absurd ⟨hst, hy.symm⟩ (not_wb_armed A hA y h)
  have hne : A.ends win y = false := by
    unfold EngBA.ends EngBA.tmo EngBA.hit; rw [hna]; simp
  have hsel : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.sel y = A.X.x.e.sel y := by
    rw [stepBTR_sel P win usb sreq isArm edge nw k A y hne]
    unfold selR
    rw [hnw, base_e]
    rfl
  refine ⟨?_, hsel⟩
  unfold EngBK.headHolds
  rw [hsel]
  have hact : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.actv y (A.X.x.e.sel y)
      = (if A.ends win y = true then A.X.base.hasEdge y (k y) &&
            decide (A.X.x.e.sel y = keepSlot A.X.base y (k y))
         else if (A.X.kc && decide (y = A.X.base.e.pl) && capTo A.X.base y (A.X.x.e.sel y)) = true
           then false
         else actvR P A.X.base y (A.X.x.e.sel y)) := rfl
  rw [hact, hne]
  simp only [Bool.false_eq_true, if_false]
  split
  · rfl
  · have hclr : actvR P A.X.base y (A.X.x.e.sel y) = false := by
      unfold actvR
      rw [base_e]
      rw [if_pos ⟨hst, hy, by rw [← hy], hret⟩]
    rw [hclr]
    rfl

/-- **One step of an armed, non-ending lane**: the head comes to hold `E` only by a capture or a
buffer load of `E` into the head slot. -/
theorem head_step (nw : Lane → Bool) (k : Lane → Nat) (A : EngBA) (y : Lane) (E : Nat)
    (hne : A.ends win y = false)
    (hsel : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.sel y = A.X.x.e.sel y)
    (hcap : capTo A.X.base y (A.X.x.e.sel y) = true → A.X.base.psq ≠ E)
    (hld : loadToR A.X.base y (A.X.x.e.sel y) = true → A.X.base.bsq y ≠ E)
    (h : A.X.headHolds y E = false) :
    (stepBTR P win usb sreq isArm edge nw k A).X.headHolds y E = false := by
  unfold EngBK.headHolds at h ⊢
  rw [hsel]
  have hact : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.actv y (A.X.x.e.sel y)
      = (if A.ends win y = true then A.X.base.hasEdge y (k y) &&
            decide (A.X.x.e.sel y = keepSlot A.X.base y (k y))
         else if (A.X.kc && decide (y = A.X.base.e.pl) && capTo A.X.base y (A.X.x.e.sel y)) = true
           then false
         else actvR P A.X.base y (A.X.x.e.sel y)) := rfl
  have hsq : (stepBTR P win usb sreq isArm edge nw k A).X.x.sq y (A.X.x.e.sel y)
      = (if A.ends win y = true ∧ A.X.x.e.sel y = keepSlot A.X.base y (k y)
           then (stepBR P (winA win A.armed) usb sreq nw A.X.base).nr y
         else sqR A.X.base y (A.X.x.e.sel y)) := rfl
  rw [hact, hsq, hne]
  simp only [Bool.false_eq_true, if_false, false_and]
  split
  · rfl
  · unfold actvR sqR
    rw [base_e]
    split
    · rfl
    · cases hc : capTo A.X.base y (A.X.x.e.sel y)
      · cases hl : loadToR A.X.base y (A.X.x.e.sel y)
        · simp only [Bool.or_self, Bool.false_eq_true, if_false]
          rw [base_sq]
          exact h
        · simp [hld hl]
      · simp [hcap hc]

/-- **Lemma (a) (Wilson 11-24): while FT-armed, the edge word is never in the head slot** -- from
the no-swap arming writeback at `t0`, at every cycle `t0 + 1 + i` up to which the lane stays
armed, its head does not hold the word with fetch index `E` (the edge word's), given the filing
rule (`hcapE`, `hloadE`: `E` is never captured or loaded into the head slot while armed). -/
theorem lemma_a (nwt : Nat → Lane → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA) (h0 : ArmNCA A0)
    (y : Lane) (t0 E : Nat)
    (harm : (runBTR P win usb sreq isArm edge nwt kt t0 A0).arms P isArm y = true)
    (hnw : nwt (runBTR P win usb sreq isArm edge nwt kt t0 A0).X.x.e.now y = true)
    (hcapE : ∀ n, t0 < n → (runBTR P win usb sreq isArm edge nwt kt n A0).armed y = true →
      capTo (runBTR P win usb sreq isArm edge nwt kt n A0).X.base y
          ((runBTR P win usb sreq isArm edge nwt kt n A0).X.x.e.sel y) = true →
      (runBTR P win usb sreq isArm edge nwt kt n A0).X.base.psq ≠ E)
    (hloadE : ∀ n, t0 < n → (runBTR P win usb sreq isArm edge nwt kt n A0).armed y = true →
      loadToR (runBTR P win usb sreq isArm edge nwt kt n A0).X.base y
          ((runBTR P win usb sreq isArm edge nwt kt n A0).X.x.e.sel y) = true →
      (runBTR P win usb sreq isArm edge nwt kt n A0).X.base.bsq y ≠ E) :
    ∀ i, (∀ j, j ≤ i → (runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + j) A0).armed y = true) →
      (runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + i) A0).X.headHolds y E = false := by
  intro i
  induction i with
  | zero =>
    intro _
    exact (head_after_arm P win usb sreq isArm edge _ _ _
      (armNCA_run P win usb sreq isArm edge nwt kt A0 h0 t0) y E harm hnw).1
  | succ i ih =>
    intro hall
    have hih := ih (fun j hj => hall j (by omega))
    have hai : (runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + i) A0).armed y = true :=
      hall i (by omega)
    have hnc := armNCA_run P win usb sreq isArm edge nwt kt A0 h0 (t0 + 1 + i)
    generalize hA : runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + i) A0 = A at hih hai hnc
    have hstep : runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + (i + 1)) A0
        = stepBTR P win usb sreq isArm edge (nwt A.X.x.e.now) (kt A.X.x.e.now) A := by
      rw [← hA]; rfl
    have hnext : (runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + (i + 1)) A0).armed y = true :=
      hall (i + 1) (Nat.le_refl _)
    rw [hstep] at hnext ⊢
    have hne : A.ends win y = false := by
      have h' : (if A.ends win y = true then false
          else if A.arms P isArm y = true then true else A.armed y) = true := hnext
      cases he : A.ends win y
      · rfl
      · rw [he] at h'; cases h'
    have hc := hcapE (t0 + 1 + i) (by omega)
    have hl := hloadE (t0 + 1 + i) (by omega)
    rw [hA] at hc hl
    exact head_step P win usb sreq isArm edge _ _ A y E hne
      (sel_armed P win usb sreq isArm edge _ _ A hnc y hai hne) (hc hai) (hl hai) hih

/-! ### `hcapE` from the issue-time latch

A slot fetch latches its target at issue (`portNextB`: `pb = spareValid w`, `pslot = fetchSlot w`,
the spare when the head is valid) and the port keeps `pl`, `pslot`, `psq`, `pb` through P_REQ /
P_WAIT to the capture. `LatchSpare`: a latched (`pb = false`) fetch of `y` carrying `E` targets a
slot other than `y`'s head. -/

/-- A latched fetch of `y` carrying `E` in flight targets a slot other than `y`'s head. -/
def LatchSpare (X : EngBK) (y : Lane) (E : Nat) : Prop :=
  X.x.e.pst ≠ .scan → X.x.e.pl = y → X.x.psq = E → X.x.pb = false → X.x.e.pslot ≠ X.x.e.sel y

theorem not_self (b : Bool) : (!b) ≠ b := by cases b <;> decide

/-- **The issue-time latch**: a fetch issued for `y` while `y`'s head is valid, other than a
branch-1 refetch of `y`'s own head, latches the spare. -/
theorem issue_latch (X : EngBK) (y : Lane) (hs : X.x.e.pst = .scan)
    (hv : X.x.e.headValid y = true) (hb : br1 P X.x.e ≠ some y)
    (hne : (portNextB P usb sreq X.base).pst ≠ .scan) (hpl : (portNextB P usb sreq X.base).pl = y) :
    (portNextB P usb sreq X.base).pslot = !X.x.e.sel y := by
  have hbe := base_e X
  have hfs : X.x.e.fetchSlot y = !X.x.e.sel y := by
    unfold Engine.fetchSlot; rw [hv]; rfl
  revert hne hpl
  unfold portNextB portNextM
  rw [hbe, hs]
  dsimp only
  split
  · split
    · rename_i w hw
      intro _ hpl
      exact absurd (by rw [hw, show w = y from hpl]) hb
    · split
      · intro _ hpl
        rw [← show X.x.e.prr = y from hpl]
        rw [show X.x.e.prr = y from hpl]
        exact hfs
      · intro hne; exact absurd rfl hne
  · split
    · rename_i w _
      intro _ hpl
      rw [show w = y from hpl]
      exact hfs
    · split
      · rename_i w hw
        intro _ hpl
        exact absurd (by rw [hw, show w = y from hpl]) hb
      · split
        · intro _ hpl
          rw [show X.x.e.prr = y from hpl]
          exact hfs
        · intro hne; exact absurd rfl hne

/-- Off the scan state the port keeps the lane and the latched slot. -/
theorem port_keep (X : EngBK) (hs : X.x.e.pst ≠ .scan) :
    (portNextB P usb sreq X.base).pl = X.x.e.pl ∧
      (portNextB P usb sreq X.base).pslot = X.x.e.pslot := by
  have hbe := base_e X
  unfold portNextB
  rw [hbe]
  cases hp : X.x.e.pst with
  | scan => exact absurd hp hs
  | req => simp [portNext, hp]
  | wait => simp [portNext, hp]
  | cap => simp [portNext, hp]

/-- **The latch is kept to the capture**, and a new latched fetch of `E` for `y` latches the
spare (`hiss`: its issue sees `y`'s head valid, not a branch-1 refetch of it). -/
theorem latch_step (nw : Lane → Bool) (k : Lane → Nat) (A : EngBA) (y : Lane) (E : Nat)
    (hJ : LatchSpare A.X y E)
    (hsel : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.sel y = A.X.x.e.sel y)
    (hiss : A.X.x.e.pst = .scan →
      (stepBTR P win usb sreq isArm edge nw k A).X.x.e.pst ≠ .scan →
      (stepBTR P win usb sreq isArm edge nw k A).X.x.e.pl = y →
      (stepBTR P win usb sreq isArm edge nw k A).X.x.psq = E →
      (stepBTR P win usb sreq isArm edge nw k A).X.x.pb = false →
      A.X.x.e.headValid y = true ∧ br1 P A.X.x.e ≠ some y) :
    LatchSpare (stepBTR P win usb sreq isArm edge nw k A).X y E := by
  intro hne hpl hpsq hpb
  rw [hsel]
  have epst : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.pst
      = (portNextB P usb sreq A.X.base).pst := rfl
  have epl : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.pl
      = (portNextB P usb sreq A.X.base).pl := rfl
  have eps : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.pslot
      = (portNextB P usb sreq A.X.base).pslot := rfl
  have epsq : (stepBTR P win usb sreq isArm edge nw k A).X.x.psq
      = psqB P usb sreq A.X.base := rfl
  have epb : (stepBTR P win usb sreq isArm edge nw k A).X.x.pb
      = pbNext P usb sreq A.X.base := rfl
  by_cases hs : A.X.x.e.pst = .scan
  · obtain ⟨hv, hb⟩ := hiss hs hne hpl hpsq hpb
    rw [eps, issue_latch P usb sreq A.X y hs hv hb (by rw [← epst]; exact hne)
      (by rw [← epl]; exact hpl)]
    exact not_self _
  · obtain ⟨hkpl, hkps⟩ := port_keep P usb sreq A.X hs
    have hbe := base_e A.X
    -- off scan the fetch index and the second-fetch flag are kept (from the base)
    have hpsq0 : psqB P usb sreq A.X.base = A.X.base.psq := by
      unfold psqB; rw [hbe]; simp [hs]
    have hpb0 : pbNext P usb sreq A.X.base = A.X.base.pb := by
      unfold pbNext; rw [hbe]
      cases hp : A.X.x.e.pst with
      | scan => exact absurd hp hs
      | req => rfl
      | wait => rfl
      | cap => rfl
    rw [epb, hpb0] at hpb
    have hk : A.X.pkill = false := by
      cases hk : A.X.pkill
      · rfl
      · unfold EngBK.base at hpb; rw [hk] at hpb; cases hpb
    have hnb := base_nokill A.X hk
    rw [hnb] at hpb
    rw [epsq, hpsq0, hnb] at hpsq
    rw [epl, hkpl] at hpl
    rw [eps, hkps]
    exact hJ hs hpl hpsq hpb

/-- **A capture into `y`'s head carrying `E` is a killed one** -- a latched fetch targets the
spare (`LatchSpare`), and a second fetch (`pb = true`) carrying `E` lands while `y`'s head is
valid (`hpb`, RTL rule 1 against `capSlot`), so `capSlot` does not pick the head. -/
theorem cap_ok (A : EngBA) (y : Lane) (E : Nat) (hJ : LatchSpare A.X y E)
    (hpb : A.X.x.e.pst = .cap → A.X.x.e.pl = y → A.X.x.pb = true → A.X.x.psq = E →
      A.X.pkill = false → A.X.x.e.headValid y = true)
    (hc : capTo A.X.base y (A.X.x.e.sel y) = true) :
    (A.X.kc && decide (y = A.X.base.e.pl)) = true ∨ A.X.base.psq ≠ E := by
  have hbe := base_e A.X
  have hc' := hc
  unfold capTo at hc'
  rw [hbe] at hc'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨hcap, hy⟩, hsl⟩ := hc'
  cases hk : A.X.pkill
  · right
    have hnb := base_nokill A.X hk
    rw [hnb]
    intro hpsq
    rw [hnb] at hsl
    cases hp : A.X.x.pb
    · rw [hp] at hsl
      simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at hsl
      exact hJ (by rw [hcap]; decide) hy.symm hpsq hp hsl.symm
    · rw [hp] at hsl
      simp only [if_true, decide_eq_true_eq] at hsl
      have hv := hpb hcap hy.symm hp hpsq hk
      unfold capSlot at hsl
      rw [hv] at hsl
      simp only [Bool.true_eq_false, if_false] at hsl
      split at hsl
      · exact absurd (Option.some.inj hsl) (not_self _)
      · cases hsl
  · left
    unfold EngBK.kc
    rw [hk, hcap, hbe, ← hy]
    simp

/-- `head_step` with the capture premise in the form `cap_ok` gives. -/
theorem head_step_latch (nw : Lane → Bool) (k : Lane → Nat) (A : EngBA) (y : Lane) (E : Nat)
    (hne : A.ends win y = false)
    (hsel : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.sel y = A.X.x.e.sel y)
    (hcap : capTo A.X.base y (A.X.x.e.sel y) = true →
      (A.X.kc && decide (y = A.X.base.e.pl)) = true ∨ A.X.base.psq ≠ E)
    (hld : loadToR A.X.base y (A.X.x.e.sel y) = true → A.X.base.bsq y ≠ E)
    (h : A.X.headHolds y E = false) :
    (stepBTR P win usb sreq isArm edge nw k A).X.headHolds y E = false := by
  unfold EngBK.headHolds at h ⊢
  rw [hsel]
  have hact : (stepBTR P win usb sreq isArm edge nw k A).X.x.e.actv y (A.X.x.e.sel y)
      = (if A.ends win y = true then A.X.base.hasEdge y (k y) &&
            decide (A.X.x.e.sel y = keepSlot A.X.base y (k y))
         else if (A.X.kc && decide (y = A.X.base.e.pl) && capTo A.X.base y (A.X.x.e.sel y)) = true
           then false
         else actvR P A.X.base y (A.X.x.e.sel y)) := rfl
  have hsq : (stepBTR P win usb sreq isArm edge nw k A).X.x.sq y (A.X.x.e.sel y)
      = (if A.ends win y = true ∧ A.X.x.e.sel y = keepSlot A.X.base y (k y)
           then (stepBR P (winA win A.armed) usb sreq nw A.X.base).nr y
         else sqR A.X.base y (A.X.x.e.sel y)) := rfl
  rw [hact, hsq, hne]
  simp only [Bool.false_eq_true, if_false, false_and]
  by_cases hk : (A.X.kc && decide (y = A.X.base.e.pl) && capTo A.X.base y (A.X.x.e.sel y)) = true
  · rw [if_pos hk]; rfl
  · rw [if_neg hk]
    unfold actvR sqR
    rw [base_e]
    split
    · rfl
    · cases hc : capTo A.X.base y (A.X.x.e.sel y)
      · cases hl : loadToR A.X.base y (A.X.x.e.sel y)
        · simp only [Bool.or_self, Bool.false_eq_true, if_false]
          rw [base_sq]
          exact h
        · simp [hld hl]
      · rcases hcap hc with h1 | h2
        · exact absurd (by rw [h1, hc]; rfl) hk
        · simp [h2]

/-- **Lemma (a), `hcapE` discharged from the latch.** As `lemma_a`, with the capture premise
replaced by: `hlat0` -- at the arming writeback a latched fetch of `E` for `y` in flight targets
the spare (its issue, before the arming, latched `fetchSlot` with the ARM in the head:
`issue_latch`); `hiss` -- every later issue of a latched fetch of `E` for `y` sees `y`'s head
valid and is not a branch-1 refetch of it (then `issue_latch` gives the spare); `hpbE` -- a second
fetch (`pb = true`) of `E` for `y` lands only while `y`'s head is valid (RTL rule 1 against the
model's `capSlot`, which files into an empty head first). -/
theorem lemma_a_latch (nwt : Nat → Lane → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)
    (h0 : ArmNCA A0) (y : Lane) (t0 E : Nat)
    (harm : (runBTR P win usb sreq isArm edge nwt kt t0 A0).arms P isArm y = true)
    (hnw : nwt (runBTR P win usb sreq isArm edge nwt kt t0 A0).X.x.e.now y = true)
    (hlat0 : LatchSpare (runBTR P win usb sreq isArm edge nwt kt t0 A0).X y E)
    (hiss : ∀ n, t0 ≤ n →
      (runBTR P win usb sreq isArm edge nwt kt n A0).X.x.e.pst = .scan →
      (runBTR P win usb sreq isArm edge nwt kt (n + 1) A0).X.x.e.pst ≠ .scan →
      (runBTR P win usb sreq isArm edge nwt kt (n + 1) A0).X.x.e.pl = y →
      (runBTR P win usb sreq isArm edge nwt kt (n + 1) A0).X.x.psq = E →
      (runBTR P win usb sreq isArm edge nwt kt (n + 1) A0).X.x.pb = false →
      (runBTR P win usb sreq isArm edge nwt kt n A0).X.x.e.headValid y = true ∧
        br1 P (runBTR P win usb sreq isArm edge nwt kt n A0).X.x.e ≠ some y)
    (hpbE : ∀ n, t0 < n → (runBTR P win usb sreq isArm edge nwt kt n A0).armed y = true →
      (runBTR P win usb sreq isArm edge nwt kt n A0).X.x.e.pst = .cap →
      (runBTR P win usb sreq isArm edge nwt kt n A0).X.x.e.pl = y →
      (runBTR P win usb sreq isArm edge nwt kt n A0).X.x.pb = true →
      (runBTR P win usb sreq isArm edge nwt kt n A0).X.x.psq = E →
      (runBTR P win usb sreq isArm edge nwt kt n A0).X.pkill = false →
      (runBTR P win usb sreq isArm edge nwt kt n A0).X.x.e.headValid y = true)
    (hloadE : ∀ n, t0 < n → (runBTR P win usb sreq isArm edge nwt kt n A0).armed y = true →
      loadToR (runBTR P win usb sreq isArm edge nwt kt n A0).X.base y
          ((runBTR P win usb sreq isArm edge nwt kt n A0).X.x.e.sel y) = true →
      (runBTR P win usb sreq isArm edge nwt kt n A0).X.base.bsq y ≠ E) :
    ∀ i, (∀ j, j ≤ i → (runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + j) A0).armed y = true) →
      (runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + i) A0).X.headHolds y E = false ∧
      LatchSpare (runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + i) A0).X y E := by
  intro i
  induction i with
  | zero =>
    intro _
    have hnc := armNCA_run P win usb sreq isArm edge nwt kt A0 h0 t0
    have hh := head_after_arm P win usb sreq isArm edge
      (nwt (runBTR P win usb sreq isArm edge nwt kt t0 A0).X.x.e.now)
      (kt (runBTR P win usb sreq isArm edge nwt kt t0 A0).X.x.e.now) _ hnc y E harm hnw
    refine ⟨hh.1, ?_⟩
    exact latch_step P win usb sreq isArm edge _ _ _ y E hlat0 hh.2
      (hiss t0 (Nat.le_refl _))
  | succ i ih =>
    intro hall
    obtain ⟨hih, hJ⟩ := ih (fun j hj => hall j (by omega))
    have hai : (runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + i) A0).armed y = true :=
      hall i (by omega)
    have hnc := armNCA_run P win usb sreq isArm edge nwt kt A0 h0 (t0 + 1 + i)
    have hi := hiss (t0 + 1 + i) (by omega)
    have hp := hpbE (t0 + 1 + i) (by omega) hai
    have hl := hloadE (t0 + 1 + i) (by omega) hai
    have hnext : (runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + (i + 1)) A0).armed y = true :=
      hall (i + 1) (Nat.le_refl _)
    generalize hA : runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + i) A0 = A
      at hih hJ hai hnc hi hp hl
    have hstep : runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + (i + 1)) A0
        = stepBTR P win usb sreq isArm edge (nwt A.X.x.e.now) (kt A.X.x.e.now) A := by
      rw [← hA]; rfl
    have hstep' : runBTR P win usb sreq isArm edge nwt kt (t0 + 1 + i + 1) A0
        = stepBTR P win usb sreq isArm edge (nwt A.X.x.e.now) (kt A.X.x.e.now) A := hstep
    rw [hstep'] at hi
    rw [hstep] at hnext ⊢
    have hne : A.ends win y = false := by
      have h' : (if A.ends win y = true then false
          else if A.arms P isArm y = true then true else A.armed y) = true := hnext
      cases he : A.ends win y
      · rfl
      · rw [he] at h'; cases h'
    have hsel := sel_armed P win usb sreq isArm edge (nwt A.X.x.e.now) (kt A.X.x.e.now) A hnc y
      hai hne
    exact ⟨head_step_latch P win usb sreq isArm edge _ _ A y E hne hsel
        (fun hc => cap_ok A y E hJ hp hc) hl hih,
      latch_step P win usb sreq isArm edge _ _ A y E hJ hsel hi⟩

end

end JLane

#print axioms JLane.armNCA_step
#print axioms JLane.armNCA_run
#print axioms JLane.sel_armed
#print axioms JLane.head_after_arm
#print axioms JLane.head_step
#print axioms JLane.lemma_a
#print axioms JLane.issue_latch
#print axioms JLane.port_keep
#print axioms JLane.latch_step
#print axioms JLane.cap_ok
#print axioms JLane.head_step_latch
#print axioms JLane.lemma_a_latch
