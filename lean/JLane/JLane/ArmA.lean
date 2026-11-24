import JLane.RtlRun
/-!
# Lemma (a) on the RTL-side run (Wilson 11-24, K6's placement, RTL rule 1)

Wilson 11-24: "While a lane is FT-armed, its edge word is never in the head slot." It holds of
the RTL-side run `runBTR` (the no-swap writeback `nw`, `SwapRen.selR`; RTL rule 1 in
`SwapRenK.rule1`: a tagged capture or buffer load never goes into the head), not of the spec
engine BufEng, where the renaming exchanges head and spare on a no-swap lane.

The edge word is named by its fetch index `E` (OrderH's `hidxH` / K7: the ARM head's index + 1 at
the arming writeback).

* `ArmNCA`, `armNCA_step`, `armNCA_run` -- an armed lane is not in its own dispatch;
* `sel_armed` -- while armed and not ending, the lane's select does not move;
* `head_after_arm` -- **K6's placement**: at an arming writeback with no swap (`nw`), the head
  select stays on the ARM's slot and the retiring writeback frees it;
* `TagInv`, `tag_step`, `tagInv_run` -- every fetch of `y` carrying `E` in flight is tagged
  (`EngBK.pedge`), and `E` in `y`'s buffer is tagged (`bedge`), kept by every step given the tag
  at each issue (`htag`);
* `head_step_tag` -- under the tags, rule 1 never files `E` into the head: a capture that would
  is redirected (`capR`, from `tgtHead_of_cap`) or killed, a buffer load that would is
  redirected (`ldR`);
* `lemma_a_tag` -- from the arming writeback `t0` on, while the lane stays armed, its head never
  holds `E`.

Premises of `lemma_a_tag`, with what each stands for:
* `h0` -- `ArmNCA` at the start (`armNCA_of_unarmed`: nothing armed at the start); `harm` -- `t0`
  is the FT ARM's arming writeback;
* `hnwk` -- the run's no-swap input at the writeback IS `ft_k6` on the state (`EngBK.ftk6`; the
  replay checks the RTL's `ft_k6` against it at every FT ARM writeback); `hk6` -- `ft_k6` holds
  there: the spare neither holds nor is receiving an UNTAGGED word (`ft_spt` false), i.e. not the
  inverted start-up order (PC+1 primed into the spare, `dw_image`; `ft_edge_startup`, owed): it
  follows from the edge-first fetch order, which the model does not yet prove at start-up (K12);
* `htag` -- **the tag is right**: at every issue of a fetch of `y` carrying index `E`, the run's
  input `pett` is set (the RTL's `pedge` for the edge word, read off the trace by piece 5's
  replay); `hT0` -- the tags are right at the run's start (nothing carrying `E` in flight or
  buffered untagged). Only this direction is needed: a tag on another fetch only makes rule 1
  file that word away from the head too.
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
theorem stepBTR_disp (nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    (stepBTR P win usb sreq isArm edge nw pet k A).X.x.e.st
        = (dispNext (winA win A.armed) A.X.x.e).st ∧
      (stepBTR P win usb sreq isArm edge nw pet k A).X.x.e.cur
        = (dispNext (winA win A.armed) A.X.x.e).cur := by
  have h1 : (stepBTR P win usb sreq isArm edge nw pet k A).X.x.e.st
      = (dispNext (winA win A.armed) A.X.base.e).st := rfl
  have h2 : (stepBTR P win usb sreq isArm edge nw pet k A).X.x.e.cur
      = (dispNext (winA win A.armed) A.X.base.e).cur := rfl
  rw [h1, h2, base_e]
  exact ⟨rfl, rfl⟩

/-- Arming happens only at a writeback. -/
theorem arms_wb (A : EngBA) (l : Lane) (h : A.X.x.e.st ≠ .wb) : A.arms P isArm l = false := by
  unfold EngBA.arms; simp [h]

/-- **`ArmNCA` is kept by the step.** -/
theorem armNCA_step (nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (hA : ArmNCA A) :
    ArmNCA (stepBTR P win usb sreq isArm edge nw pet k A) := by
  intro l ha
  obtain ⟨hst, hcur⟩ := stepBTR_disp P win usb sreq isArm edge nw pet k A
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

theorem armNCA_run (nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)
    (h0 : ArmNCA A0) : ∀ n, ArmNCA (runBTR P win usb sreq isArm edge nwt pett kt n A0)
  | 0 => h0
  | n + 1 => armNCA_step P win usb sreq isArm edge _ _ _ _ (armNCA_run nwt pett kt A0 h0 n)

/-- An armed lane under `ArmNCA` is not at its own writeback. -/
theorem not_wb_armed (A : EngBA) (hA : ArmNCA A) (l : Lane) (ha : A.armed l = true) :
    ¬(A.X.x.e.st = .wb ∧ A.X.x.e.cur = l) := by
  rintro ⟨hw, hc⟩
  exact hA l ha ⟨by rw [hw]; decide, hc⟩

/-- The select after a `stepBTR` cycle of a lane whose arming does not end. -/
theorem stepBTR_sel (nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (l : Lane)
    (hne : A.ends win l = false) :
    (stepBTR P win usb sreq isArm edge nw pet k A).X.x.e.sel l = selR P nw A.X.base l := by
  show (if A.ends win l = true then keepSlot A.X.base l (k l) else selR P nw A.X.base l) = _
  rw [hne]
  rfl

/-- **While armed and not ending, the select does not move.** -/
theorem sel_armed (nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (hA : ArmNCA A) (l : Lane)
    (ha : A.armed l = true) (hne : A.ends win l = false) :
    (stepBTR P win usb sreq isArm edge nw pet k A).X.x.e.sel l = A.X.x.e.sel l := by
  rw [stepBTR_sel P win usb sreq isArm edge nw pet k A l hne]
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
theorem head_after_arm (nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (hA : ArmNCA A)
    (y : Lane) (E : Nat) (harm : A.arms P isArm y = true) (hnw : nw y = true) :
    (stepBTR P win usb sreq isArm edge nw pet k A).X.headHolds y E = false ∧
      (stepBTR P win usb sreq isArm edge nw pet k A).X.x.e.sel y = A.X.x.e.sel y := by
  have harm' := harm
  unfold EngBA.arms at harm'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at harm'
  obtain ⟨⟨⟨hst, hy⟩, hret⟩, -⟩ := harm'
  have hna : A.armed y = false := by
    cases h : A.armed y
    · rfl
    · exact absurd ⟨hst, hy.symm⟩ (not_wb_armed A hA y h)
  have hne : A.ends win y = false := by
    unfold EngBA.ends EngBA.tmo EngBA.hit; rw [hna]; simp
  have hsel : (stepBTR P win usb sreq isArm edge nw pet k A).X.x.e.sel y = A.X.x.e.sel y := by
    rw [stepBTR_sel P win usb sreq isArm edge nw pet k A y hne]
    unfold selR
    rw [hnw, base_e]
    rfl
  refine ⟨?_, hsel⟩
  unfold EngBK.headHolds
  rw [hsel]
  have hact : (stepBTR P win usb sreq isArm edge nw pet k A).X.x.e.actv y (A.X.x.e.sel y)
      = (if A.ends win y = true then A.X.base.hasEdge y (k y) &&
            decide (A.X.x.e.sel y = keepSlot A.X.base y (k y))
         else if (A.X.kc && decide (y = A.X.base.e.pl) && capTo A.X.base y (A.X.x.e.sel y)) = true
           then false
         else (rule1 P A.X pet (stepBR P (winA win A.armed) usb sreq nw A.X.base)).e.actv y
           (A.X.x.e.sel y)) := rfl
  rw [hact, hne]
  simp only [Bool.false_eq_true, if_false]
  split
  · rfl
  · have hclr : (rule1 P A.X pet (stepBR P (winA win A.armed) usb sreq nw A.X.base)).e.actv y
        (A.X.x.e.sel y) = false := by
      show (if A.X.base.e.st = .wb ∧ y = A.X.base.e.cur ∧ A.X.x.e.sel y = A.X.base.e.sel A.X.base.e.cur ∧
            P.ret A.X.base.e.now A.X.base.e.cur = true then false else _) = false
      rw [base_e, if_pos ⟨hst, hy, by rw [← hy], hret⟩]
    rw [hclr]
    rfl

/-! ### Rule 1's tags and lemma (a) on the engine

`TagInv y E X`: every fetch of `y` carrying index `E` in flight is tagged (`pedge`), and a word
`E` in `y`'s buffer is tagged (`bedge y`). It is kept by every step given the tag premise at the
issue (`pet` at each issue of a fetch of `y` with index `E`); under it rule 1 never files `E`
into `y`'s head slot, so the head never comes to hold it (`head_step_tag`). -/

theorem not_self (b : Bool) : (!b) ≠ b := by cases b <;> decide

/-- Every fetch of `y` with index `E` in flight, and `E` in `y`'s buffer, is tagged. -/
def TagInv (y : Lane) (E : Nat) (X : EngBK) : Prop :=
  (X.x.e.pst ≠ .scan → X.x.e.pl = y → X.x.psq = E → X.pedge = true) ∧
    (X.x.buf y = true → X.x.bsq y = E → X.bedge y = true)

theorem baseA_psq (X : EngBK) : X.base.psq = X.x.psq := by unfold EngBK.base; split <;> rfl
theorem baseA_bsq (X : EngBK) : X.base.bsq = X.x.bsq := by unfold EngBK.base; split <;> rfl
theorem baseA_sq (X : EngBK) : X.base.sq = X.x.sq := by unfold EngBK.base; split <;> rfl
theorem baseA_nokill (X : EngBK) (h : X.pkill = false) : X.base = X.x := by
  unfold EngBK.base; rw [if_neg (by rw [h]; decide)]

/-- From P_CAP the port returns to the scan. -/
theorem port_cap (X : EngBK) (h : X.x.e.pst = .cap) : (portNextB P usb sreq X.base).pst = .scan := by
  unfold portNextB
  rw [base_e]
  simp [portNext, h]

/-- From P_REQ / P_WAIT the port stays off the scan and keeps its lane. -/
theorem port_mid (X : EngBK) (h1 : X.x.e.pst ≠ .scan) (h2 : X.x.e.pst ≠ .cap) :
    (portNextB P usb sreq X.base).pst ≠ .scan ∧ (portNextB P usb sreq X.base).pl = X.x.e.pl := by
  unfold portNextB
  rw [base_e]
  cases hp : X.x.e.pst with
  | scan => exact absurd hp h1
  | cap => exact absurd hp h2
  | req => simp [portNext, hp]
  | wait => simp [portNext, hp]

/-- Off the scan, the fetch index is kept. -/
theorem psq_mid (X : EngBK) (h1 : X.x.e.pst ≠ .scan) : psqB P usb sreq X.base = X.x.psq := by
  unfold psqB
  rw [base_e, if_neg (fun h => h1 h.1), baseA_psq]

/-- **The tags are kept by the step** (given the tag at each issue of a fetch of `y` carrying `E`). -/
theorem tag_step (nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane) (E : Nat)
    (hT : TagInv y E A.X)
    (hiss : A.X.x.e.pst = .scan → (portNextB P usb sreq A.X.base).pst ≠ .scan →
      (portNextB P usb sreq A.X.base).pl = y → psqB P usb sreq A.X.base = E → pet = true) :
    TagInv y E (stepBTR P win usb sreq isArm edge nw pet k A).X := by
  have hpst : (stepBR P (winA win A.armed) usb sreq nw A.X.base).e.pst
      = (portNextB P usb sreq A.X.base).pst := rfl
  constructor
  · intro hs hpl hpsq
    change (portNextB P usb sreq A.X.base).pst ≠ .scan at hs
    change (portNextB P usb sreq A.X.base).pl = y at hpl
    change psqB P usb sreq A.X.base = E at hpsq
    show (if A.X.x.e.pst = .cap then false
      else if A.X.iss (stepBR P (winA win A.armed) usb sreq nw A.X.base) = true then pet
      else A.X.pedge) = true
    by_cases hc : A.X.x.e.pst = .cap
    · exact absurd (port_cap P usb sreq A.X hc) hs
    · rw [if_neg hc]
      by_cases hsc : A.X.x.e.pst = .scan
      · have hi : A.X.iss (stepBR P (winA win A.armed) usb sreq nw A.X.base) = true := by
          unfold EngBK.iss
          rw [hpst]
          simp [hsc, hs]
        rw [if_pos hi]
        exact hiss hsc hs hpl hpsq
      · have hi : A.X.iss (stepBR P (winA win A.armed) usb sreq nw A.X.base) = false := by
          unfold EngBK.iss
          simp [hsc]
        rw [hi]
        simp only [Bool.false_eq_true, if_false]
        obtain ⟨-, hpl0⟩ := port_mid P usb sreq A.X hsc hc
        rw [psq_mid P usb sreq A.X hsc] at hpsq
        exact hT.1 hsc (by rw [← hpl0]; exact hpl) hpsq
  · intro hb hbsq
    have hbuf : (stepBTR P win usb sreq isArm edge nw pet k A).X.x.buf y
        = (if A.ends win y = true then false
           else if (A.X.kc && decide (y = A.X.base.e.pl)) = true then false
           else (rule1 P A.X pet (stepBR P (winA win A.armed) usb sreq nw A.X.base)).buf y) := rfl
    have hbsq' : (stepBTR P win usb sreq isArm edge nw pet k A).X.x.bsq y
        = (if (decide (y = A.X.x.e.pl) && A.X.tcB) = true then A.X.base.psq
           else bsqB A.X.base y) := rfl
    have hbe : (stepBTR P win usb sreq isArm edge nw pet k A).X.bedge y
        = (if ((decide (y = A.X.x.e.pl) && A.X.tcB) || capBuf A.X.base y) = true then A.X.pedge
           else if (rule1 P A.X pet (stepBR P (winA win A.armed) usb sreq nw A.X.base)).buf y = true
             then A.X.bedge y else false) := rfl
    have hR : (rule1 P A.X pet (stepBR P (winA win A.armed) usb sreq nw A.X.base)).buf y = true := by
      rw [hbuf] at hb
      split at hb
      · cases hb
      · split at hb
        · cases hb
        · exact hb
    rw [hbsq'] at hbsq
    rw [hbe]
    by_cases hC : ((decide (y = A.X.x.e.pl) && A.X.tcB) || capBuf A.X.base y) = true
    · rw [if_pos hC]
      have hcap : A.X.x.e.pst = .cap ∧ A.X.x.e.pl = y := by
        rcases (Bool.or_eq_true _ _).mp hC with h | h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          unfold EngBK.tcB at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨h.2.1.1.1.1, h.1.symm⟩
        · unfold capBuf at h
          rw [base_e] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨h.1.1.1, h.1.1.2.symm⟩
      have hpsqE : A.X.x.psq = E := by
        rw [← baseA_psq]
        rcases (Bool.or_eq_true _ _).mp hC with h | h
        · rw [if_pos h] at hbsq; exact hbsq
        · by_cases h1 : (decide (y = A.X.x.e.pl) && A.X.tcB) = true
          · rw [if_pos h1] at hbsq; exact hbsq
          · rw [if_neg h1] at hbsq
            unfold bsqB at hbsq
            rw [if_pos h] at hbsq
            exact hbsq
      exact hT.1 (by rw [hcap.1]; decide) hcap.2 hpsqE
    · rw [if_neg hC, if_pos hR]
      have hn1 : (decide (y = A.X.x.e.pl) && A.X.tcB) = false := by
        cases h : (decide (y = A.X.x.e.pl) && A.X.tcB)
        · rfl
        · exact absurd (by rw [h]; rfl) hC
      have hn2 : capBuf A.X.base y = false := by
        cases h : capBuf A.X.base y
        · rfl
        · exact absurd (by rw [h, Bool.or_true]) hC
      rw [if_neg (by rw [hn1]; decide)] at hbsq
      unfold bsqB at hbsq
      rw [if_neg (by rw [hn2]; decide), baseA_bsq] at hbsq
      have hb0 : A.X.x.buf y = true := by
        have h' : (if (capBuf A.X.base y || (decide (y = A.X.x.e.pl) && A.X.tcB)) = true then true
            else if ((loadToR A.X.base y true || loadToR A.X.base y false) && !A.X.tlH y) = true
              then false
            else A.X.base.buf y) = true := hR
        rw [hn1, hn2] at h'
        simp only [Bool.or_false, Bool.false_eq_true, if_false] at h'
        split at h'
        · cases h'
        · rw [base_buf] at h'; exact h'
      exact hT.2 hb0 hbsq

/-- A capture into `y`'s head slot that BufEng makes is one rule 1 sees as aimed at the head. -/
theorem tgtHead_of_cap (X : EngBK) (y : Lane) (hk : X.pkill = false)
    (h : capTo X.base y (X.x.e.sel y) = true) :
    X.x.e.pl = y ∧ X.x.e.pst = .cap ∧ X.tgtHead = true := by
  rw [baseA_nokill X hk] at h
  unfold capTo at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hl⟩, ht⟩ := h
  refine ⟨hl.symm, hc, ?_⟩
  unfold EngBK.tgtHead
  rw [← hl]
  cases hpb : X.x.pb
  · rw [hpb] at ht
    simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at ht
    simp [ht]
  · rw [hpb] at ht
    simp only [if_true, decide_eq_true_eq] at ht
    unfold capSlot at ht
    simp only [if_true]
    cases hv : X.x.e.headValid y
    · rfl
    · rw [hv] at ht
      simp only [Bool.true_eq_false, if_false] at ht
      split at ht
      · exact absurd (Option.some.inj ht) (not_self _)
      · cases ht

/-- **One step never files `E` into an armed lane's head** (rule 1, given the tags). -/
theorem head_step_tag (nw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (E : Nat) (hne : A.ends win y = false)
    (hsel : (stepBTR P win usb sreq isArm edge nw pet k A).X.x.e.sel y = A.X.x.e.sel y)
    (hT : TagInv y E A.X) (h : A.X.headHolds y E = false) :
    (stepBTR P win usb sreq isArm edge nw pet k A).X.headHolds y E = false := by
  unfold EngBK.headHolds at h ⊢
  rw [hsel]
  generalize hs : A.X.x.e.sel y = s at h
  have hact : (stepBTR P win usb sreq isArm edge nw pet k A).X.x.e.actv y s
      = (if A.ends win y = true then A.X.base.hasEdge y (k y) &&
            decide (s = keepSlot A.X.base y (k y))
         else if (A.X.kc && decide (y = A.X.base.e.pl) && capTo A.X.base y s) = true then false
         else (rule1 P A.X pet (stepBR P (winA win A.armed) usb sreq nw A.X.base)).e.actv y s) := rfl
  have hsq : (stepBTR P win usb sreq isArm edge nw pet k A).X.x.sq y s
      = (if A.ends win y = true ∧ s = keepSlot A.X.base y (k y)
           then (rule1 P A.X pet (stepBR P (winA win A.armed) usb sreq nw A.X.base)).nr y
         else (rule1 P A.X pet (stepBR P (winA win A.armed) usb sreq nw A.X.base)).sq y s) := rfl
  rw [hact, hsq, hne]
  simp only [Bool.false_eq_true, if_false, false_and]
  have hcS : A.X.capS y s = false := by
    unfold EngBK.capS; rw [← hs]; simp [not_self]
  have hlS : A.X.ldS y s = false := by
    unfold EngBK.ldS; rw [← hs]; simp [not_self]
  have hRa : (rule1 P A.X pet (stepBR P (winA win A.armed) usb sreq nw A.X.base)).e.actv y s
      = (if A.X.base.e.st = .wb ∧ y = A.X.base.e.cur ∧ s = A.X.base.e.sel A.X.base.e.cur ∧
            P.ret A.X.base.e.now A.X.base.e.cur = true then false
         else if ((capTo A.X.base y s && !A.X.capR y s) || A.X.capS y s ||
            (loadToR A.X.base y s && !A.X.ldR y s) || A.X.ldS y s) = true then true
         else A.X.base.e.actv y s) := rfl
  have hRs : (rule1 P A.X pet (stepBR P (winA win A.armed) usb sreq nw A.X.base)).sq y s
      = (if (A.X.capS y s || (capTo A.X.base y s && !A.X.capR y s)) = true then A.X.base.psq
         else if (A.X.ldS y s || (loadToR A.X.base y s && !A.X.ldR y s)) = true then A.X.base.bsq y
         else A.X.base.sq y s) := rfl
  rw [hRa, hRs, hcS, hlS]
  simp only [Bool.or_false, Bool.false_or]
  -- (i) a capture into the head that rule 1 leaves there cannot carry E (it would be tagged)
  have hc1 : (capTo A.X.base y s && !A.X.capR y s) = true →
      (A.X.kc && decide (y = A.X.base.e.pl) && capTo A.X.base y s) = true ∨ A.X.base.psq ≠ E := by
    intro hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    cases hk : A.X.pkill
    · right
      intro hE
      obtain ⟨hpl, hpc, htg⟩ := tgtHead_of_cap A.X y hk (by rw [hs]; exact hc.1)
      have hped : A.X.pedge = true :=
        hT.1 (by rw [hpc]; decide) hpl (by rw [← baseA_psq]; exact hE)
      have : A.X.capR y s = true := by
        unfold EngBK.capR EngBK.tcS EngBK.tcB
        rw [← hs, hpl, hpc, hped, hk, htg]
        cases hsv : A.X.x.e.spareValid y <;> simp [hsv]
      rw [this] at hc
      cases hc.2
    · left
      have hpc : A.X.x.e.pst = .cap := by
        have := hc.1
        unfold capTo at this
        rw [base_e] at this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.1
      have hpl : y = A.X.base.e.pl := by
        have := hc.1
        unfold capTo at this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.2
      unfold EngBK.kc
      rw [hpc, hk]
      simp only [decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hpl, hc.1⟩
  -- (ii) a buffer load into the head that rule 1 leaves there cannot carry E
  have hl1 : (loadToR A.X.base y s && !A.X.ldR y s) = true → A.X.base.bsq y ≠ E := by
    intro hl hE
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
    have hl0 := hl.1
    unfold loadToR at hl0
    rw [base_e, base_buf] at hl0
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl0
    obtain ⟨⟨hb, hna⟩, hsl⟩ := hl0
    have hhv : A.X.x.e.headValid y = false := by
      cases hv : A.X.x.e.headValid y
      · rfl
      · rw [hv] at hsl
        simp only [if_true, decide_eq_true_eq] at hsl
        rw [← hs] at hsl
        exact absurd hsl.symm (not_self _)
    have hbe : A.X.bedge y = true := hT.2 hb (by rw [← baseA_bsq]; exact hE)
    have : A.X.ldR y s = true := by
      unfold EngBK.ldR EngBK.tlS EngBK.tlH
      rw [← hs, hbe, hb, hhv]
      cases hsv : A.X.x.e.spareValid y <;> simp [hsv]
    rw [this] at hl
    cases hl.2
  split
  · rfl
  · split
    · rfl
    · rename_i hkil hret
      by_cases hc : (capTo A.X.base y s && !A.X.capR y s) = true
      · rcases hc1 hc with hk | hE
        · exact absurd hk hkil
        · rw [if_pos (by simp [hc]), if_pos (by simp [hc])]
          simp [hE]
      · have hc' : (capTo A.X.base y s && !A.X.capR y s) = false := by
          cases h' : (capTo A.X.base y s && !A.X.capR y s)
          · rfl
          · exact absurd h' hc
        rw [hc']
        simp only [Bool.false_or]
        by_cases hl : (loadToR A.X.base y s && !A.X.ldR y s) = true
        · rw [if_pos hl, if_pos hl]
          simp [hl1 hl]
        · have hl' : (loadToR A.X.base y s && !A.X.ldR y s) = false := by
            cases h' : (loadToR A.X.base y s && !A.X.ldR y s)
            · rfl
            · exact absurd h' hl
          rw [hl']
          simp only [Bool.false_eq_true, if_false]
          rw [base_e, baseA_sq]
          exact h

/-- The tag premise at each issue (`htag`) keeps `TagInv` along the run. -/
theorem tagInv_run (nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (E : Nat) (hT0 : TagInv y E A0.X)
    (htag : ∀ n, (runBTR P win usb sreq isArm edge nwt pett kt n A0).X.x.e.pst = .scan →
      (portNextB P usb sreq (runBTR P win usb sreq isArm edge nwt pett kt n A0).X.base).pst ≠ .scan →
      (portNextB P usb sreq (runBTR P win usb sreq isArm edge nwt pett kt n A0).X.base).pl = y →
      psqB P usb sreq (runBTR P win usb sreq isArm edge nwt pett kt n A0).X.base = E →
      pett (runBTR P win usb sreq isArm edge nwt pett kt n A0).X.x.e.now = true) :
    ∀ n, TagInv y E (runBTR P win usb sreq isArm edge nwt pett kt n A0).X
  | 0 => hT0
  | n + 1 => tag_step P win usb sreq isArm edge _ _ _ _ y E (tagInv_run nwt pett kt A0 y E hT0 htag n)
      (htag n)

/-- **Lemma (a) (Wilson 11-24), on the engine with rule 1**: while FT-armed, the edge word is
never in the head slot -- from the no-swap arming writeback at `t0`, at every cycle `t0 + 1 + i`
up to which the lane stays armed, its head does not hold the word with fetch index `E`, given
`htag`: the replay's tag is set at every issue of a fetch of `y` carrying `E` (the RTL's `pedge`
for the edge word), and `hT0`: the tags are right at the run's start. -/
theorem lemma_a_tag (nwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (h0 : ArmNCA A0) (y : Lane) (t0 E : Nat)
    (harm : (runBTR P win usb sreq isArm edge nwt pett kt t0 A0).arms P isArm y = true)
    (hnwk : nwt (runBTR P win usb sreq isArm edge nwt pett kt t0 A0).X.x.e.now y
      = (runBTR P win usb sreq isArm edge nwt pett kt t0 A0).X.ftk6 y)
    (hk6 : (runBTR P win usb sreq isArm edge nwt pett kt t0 A0).X.ftk6 y = true)
    (hT0 : TagInv y E A0.X)
    (htag : ∀ n, (runBTR P win usb sreq isArm edge nwt pett kt n A0).X.x.e.pst = .scan →
      (portNextB P usb sreq (runBTR P win usb sreq isArm edge nwt pett kt n A0).X.base).pst ≠ .scan →
      (portNextB P usb sreq (runBTR P win usb sreq isArm edge nwt pett kt n A0).X.base).pl = y →
      psqB P usb sreq (runBTR P win usb sreq isArm edge nwt pett kt n A0).X.base = E →
      pett (runBTR P win usb sreq isArm edge nwt pett kt n A0).X.x.e.now = true) :
    ∀ i, (∀ j, j ≤ i → (runBTR P win usb sreq isArm edge nwt pett kt (t0 + 1 + j) A0).armed y = true) →
      (runBTR P win usb sreq isArm edge nwt pett kt (t0 + 1 + i) A0).X.headHolds y E = false := by
  have hnw : nwt (runBTR P win usb sreq isArm edge nwt pett kt t0 A0).X.x.e.now y = true := by
    rw [hnwk]; exact hk6
  intro i
  induction i with
  | zero =>
    intro _
    exact (head_after_arm P win usb sreq isArm edge _ _ _ _
      (armNCA_run P win usb sreq isArm edge nwt pett kt A0 h0 t0) y E harm hnw).1
  | succ i ih =>
    intro hall
    have hih := ih (fun j hj => hall j (by omega))
    have hai : (runBTR P win usb sreq isArm edge nwt pett kt (t0 + 1 + i) A0).armed y = true :=
      hall i (by omega)
    have hnc := armNCA_run P win usb sreq isArm edge nwt pett kt A0 h0 (t0 + 1 + i)
    have hTi := tagInv_run P win usb sreq isArm edge nwt pett kt A0 y E hT0 htag (t0 + 1 + i)
    generalize hA : runBTR P win usb sreq isArm edge nwt pett kt (t0 + 1 + i) A0 = A at hih hai hnc hTi
    have hstep : runBTR P win usb sreq isArm edge nwt pett kt (t0 + 1 + (i + 1)) A0
        = stepBTR P win usb sreq isArm edge (nwt A.X.x.e.now) (pett A.X.x.e.now)
            (kt A.X.x.e.now) A := by
      rw [← hA]; rfl
    have hnext : (runBTR P win usb sreq isArm edge nwt pett kt (t0 + 1 + (i + 1)) A0).armed y = true :=
      hall (i + 1) (Nat.le_refl _)
    rw [hstep] at hnext ⊢
    have hne : A.ends win y = false := by
      have h' : (if A.ends win y = true then false
          else if A.arms P isArm y = true then true else A.armed y) = true := hnext
      cases he : A.ends win y
      · rfl
      · rw [he] at h'; cases h'
    exact head_step_tag P win usb sreq isArm edge _ _ _ A y E hne
      (sel_armed P win usb sreq isArm edge _ _ _ A hnc y hai hne) hTi hih

end

end JLane
