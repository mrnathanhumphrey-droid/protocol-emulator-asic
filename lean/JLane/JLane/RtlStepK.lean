import JLane.RtlStep
import JLane.FlushHeld
/-!
# The RTL's flush step and rule 1, without the renaming (S5a, 11-29)

Moved unchanged (every name kept) out of the renaming files, so K6's step and its library build
on the RTL's step alone:

* from `SwapRenK`: RTL rule 1 (the edge-tagged fetch / capture / load never into the head), the
  ghost tags, agent 1's `ft_k6` (`EngBK.ftk6`), the RTL's flush step `stepBKKR` (K5 per path),
  `rule1_quiet`, `EngBK.ext'` / `EngBA.ext'`, `winA_not_armed`;
* from `ArmA`: `ArmNCA` (an armed lane is not in its own dispatch), `armNCA_of_unarmed`,
  `disp_ne_armed`, `arms_wb`, `baseA_*`;
* from `ArmW`: `rel_eq`.

Must-fire `M_LEAN_K6_UNTAGGED` (gate_lean_build) plants here: `ft_k6` without the spare's tag.
-/
namespace JLane

/-! ### RTL rule 1 (Wilson / agent 1 11-24): an FT ARM's edge word is never filed into the head

The RTL tags the fetch that carries an FT ARM's edge word (`pedge`): issued, it latches the spare
(`cix = pedge ? six`); captured as a second fetch (`pb`), it goes to the spare if empty, else the
buffer (`cap_tobuf = pb & cap_sv & (cap_hv | pedge)`); buffered, it loads into the spare only.
BufEng's rules pick an EMPTY head first. On the RTL-side step the tag is the run input `pet` (the
fetch issued this cycle carries the edge word -- read off the trace by piece 5's replay), kept in
`EngBK.pedge` while in flight and `EngBK.bedge l` while buffered; `rule1` corrects the buffered
step's result exactly where a tagged filing differs, so an untagged cycle is unchanged. -/

/-- This cycle issues a fetch (the port leaves the scan). -/
def EngBK.iss (X : EngBK) (y : EngB) : Bool := decide (X.x.e.pst = .scan) && !decide (y.e.pst = .scan)

/-- BufEng's capture this cycle targets the capturing lane's head slot: a second fetch (`pb`) into
an empty head (`capSlot`), or a latched fetch whose slot is the head (`pslot`). -/
def EngBK.tgtHead (X : EngBK) : Bool :=
  if X.x.pb = true then !X.x.e.headValid X.x.e.pl else decide (X.x.e.pslot = X.x.e.sel X.x.e.pl)

/-- A tagged, unkilled capture BufEng would file into the head, with the spare empty: rule 1
files it into the spare (the RTL's `cix = pedge ? six`, at the capture). -/
def EngBK.tcS (X : EngBK) : Bool :=
  decide (X.x.e.pst = .cap) && X.pedge && !X.pkill && X.tgtHead && !X.x.e.spareValid X.x.e.pl

/-- ...with the spare full: rule 1 files it into the buffer (`cap_tobuf`). -/
def EngBK.tcB (X : EngBK) : Bool :=
  decide (X.x.e.pst = .cap) && X.pedge && !X.pkill && X.tgtHead && X.x.e.spareValid X.x.e.pl

/-- A tagged buffered word BufEng would load into the empty head, with the spare empty: rule 1
loads it into the spare. -/
def EngBK.tlS (X : EngBK) (l : Lane) : Bool :=
  X.bedge l && X.x.buf l && !X.x.e.headValid l && !X.x.e.spareValid l

/-- ...with the spare full: rule 1 holds it in the buffer. -/
def EngBK.tlH (X : EngBK) (l : Lane) : Bool :=
  X.bedge l && X.x.buf l && !X.x.e.headValid l && X.x.e.spareValid l

/-- A capture rule 1 moves off the head slot (into the spare or the buffer). -/
def EngBK.capR (X : EngBK) (l : Lane) (s : Slot) : Bool :=
  decide (l = X.x.e.pl) && (X.tcS || X.tcB) && decide (s = X.x.e.sel l)

/-- A capture rule 1 files into the spare. -/
def EngBK.capS (X : EngBK) (l : Lane) (s : Slot) : Bool :=
  decide (l = X.x.e.pl) && X.tcS && decide (s = !X.x.e.sel l)

/-- A buffer load rule 1 moves off the head slot. -/
def EngBK.ldR (X : EngBK) (l : Lane) (s : Slot) : Bool :=
  (X.tlS l || X.tlH l) && decide (s = X.x.e.sel l)

/-- A buffer load rule 1 makes into the spare. -/
def EngBK.ldS (X : EngBK) (l : Lane) (s : Slot) : Bool :=
  X.tlS l && decide (s = !X.x.e.sel l)

/-- **Rule 1 on the buffered step's result `y`** (`y` = `stepBR … X.base`): the slots, the npf
flags, the indices and the buffer recomputed from the base state as `actvR` / `npfR` / `sqR` /
`bufR` do, with the capture and the buffer load rule 1 moves off the head redirected (`capR` /
`capS`, `ldR` / `ldS`); the issue latch where the issued fetch is tagged. -/
def rule1 (P : Program) (X : EngBK) (pet : Bool) (y : EngB) : EngB :=
  { y with
    e := { y.e with
      actv := fun l s =>
        if X.base.e.st = .wb ∧ l = X.base.e.cur ∧ s = X.base.e.sel X.base.e.cur ∧
            P.ret X.base.e.now X.base.e.cur = true then false
        else if ((capTo X.base l s && !X.capR l s) || X.capS l s ||
            (loadToR X.base l s && !X.ldR l s) || X.ldS l s) = true then true
        else X.base.e.actv l s
      npf := fun l s =>
        if (X.capS l s || (capTo X.base l s && !X.capR l s)) = true then P.fnpf X.base.e
        else if (X.ldS l s || (loadToR X.base l s && !X.ldR l s)) = true then X.base.bnpf l
        else X.base.e.npf l s
      pslot := if (X.iss y && pet) = true then !X.x.e.sel y.e.pl else y.e.pslot }
    buf := fun l =>
      if (capBuf X.base l || (decide (l = X.x.e.pl) && X.tcB)) = true then true
      else if ((loadToR X.base l true || loadToR X.base l false) && !X.tlH l) = true then false
      else X.base.buf l
    bnpf := fun l => if (decide (l = X.x.e.pl) && X.tcB) = true then P.fnpf X.base.e else y.bnpf l
    sq := fun l s =>
      if (X.capS l s || (capTo X.base l s && !X.capR l s)) = true then X.base.psq
      else if (X.ldS l s || (loadToR X.base l s && !X.ldR l s)) = true then X.base.bsq l
      else X.base.sq l s
    bsq := fun l => if (decide (l = X.x.e.pl) && X.tcB) = true then X.base.psq else y.bsq l }

/-- No tagged filing differs from BufEng's this cycle (the simulation's premise). -/
def EngBK.R1Quiet (X : EngBK) (pet : Bool) (y : EngB) : Prop :=
  X.tcS = false ∧ X.tcB = false ∧ (∀ l, X.tlS l = false ∧ X.tlH l = false) ∧
    ((X.iss y && pet) = true → (!X.x.e.sel y.e.pl) = y.e.pslot)

theorem rule1_quiet (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
    (sreq : EngB → Option Lane) (nw : Lane → Bool) (X : EngBK) (pet : Bool)
    (h : X.R1Quiet pet (stepBR P win usb sreq nw X.base)) :
    rule1 P X pet (stepBR P win usb sreq nw X.base) = stepBR P win usb sreq nw X.base := by
  obtain ⟨hS, hB, hL, hI⟩ := h
  have hcR : ∀ l s, X.capR l s = false := fun l s => by simp [EngBK.capR, hS, hB]
  have hcS : ∀ l s, X.capS l s = false := fun l s => by simp [EngBK.capS, hS]
  have hlR : ∀ l s, X.ldR l s = false := fun l s => by simp [EngBK.ldR, (hL l).1, (hL l).2]
  have hlS : ∀ l s, X.ldS l s = false := fun l s => by simp [EngBK.ldS, (hL l).1]
  apply EngB.ext'
  · apply Engine.ext'
    · rfl
    · funext l s
      show (if X.base.e.st = .wb ∧ l = X.base.e.cur ∧ s = X.base.e.sel X.base.e.cur ∧
            P.ret X.base.e.now X.base.e.cur = true then false
          else if ((capTo X.base l s && !X.capR l s) || X.capS l s ||
            (loadToR X.base l s && !X.ldR l s) || X.ldS l s) = true then true
          else X.base.e.actv l s) = actvR P X.base l s
      unfold actvR
      simp only [hcR, hcS, hlR, hlS, Bool.not_false, Bool.and_true, Bool.or_false]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · show (if (X.iss (stepBR P win usb sreq nw X.base) && pet) = true
          then !X.x.e.sel (stepBR P win usb sreq nw X.base).e.pl
          else (stepBR P win usb sreq nw X.base).e.pslot) = _
      cases hc : (X.iss (stepBR P win usb sreq nw X.base) && pet)
      · rfl
      · exact hI hc
    · rfl
    · rfl
    · rfl
    · funext l s
      show (if (X.capS l s || (capTo X.base l s && !X.capR l s)) = true then P.fnpf X.base.e
          else if (X.ldS l s || (loadToR X.base l s && !X.ldR l s)) = true then X.base.bnpf l
          else X.base.e.npf l s) = npfR P X.base l s
      unfold npfR
      simp only [hcR, hcS, hlR, hlS, Bool.not_false, Bool.and_true, Bool.false_or]
  · funext l
    show (if (capBuf X.base l || (decide (l = X.x.e.pl) && X.tcB)) = true then true
      else if ((loadToR X.base l true || loadToR X.base l false) && !X.tlH l) = true then false
      else X.base.buf l) = bufR X.base l
    unfold bufR
    simp only [hB, (hL l).2, Bool.and_false, Bool.or_false, Bool.not_false, Bool.and_true]
  · funext l
    show (if (decide (l = X.x.e.pl) && X.tcB) = true then P.fnpf X.base.e
      else (stepBR P win usb sreq nw X.base).bnpf l) = _
    rw [hB]
    simp
  · rfl
  · funext l s
    show (if (X.capS l s || (capTo X.base l s && !X.capR l s)) = true then X.base.psq
      else if (X.ldS l s || (loadToR X.base l s && !X.ldR l s)) = true then X.base.bsq l
      else X.base.sq l s) = sqR X.base l s
    unfold sqR
    simp only [hcR, hcS, hlR, hlS, Bool.not_false, Bool.and_true, Bool.false_or]
  · funext l
    show (if (decide (l = X.x.e.pl) && X.tcB) = true then X.base.psq
      else (stepBR P win usb sreq nw X.base).bsq l) = _
    rw [hB]
    simp
  · rfl
  · rfl

/-- The state with the ghost tags cleared (the simulation compares the rest). -/
def EngBK.untag (X : EngBK) : EngBK :=
  { X with pedge := false, bedge := fun _ => false, sedge := fun _ _ => false }

/-- **Agent 1's `ft_k6` on the state** (11-24): at an FT ARM's writeback of `l` the select does
NOT flip unless `ft_spt` -- the spare holds an untagged word, or a non-edge first fetch (`pb =
false`, untagged) is in flight into it. True = the no-swap writeback. -/
def EngBK.ftk6 (X : EngBK) (l : Lane) : Bool :=
  !((X.x.e.actv l (!X.x.e.sel l) && !X.sedge l (!X.x.e.sel l)) ||
    (!decide (X.x.e.pst = .scan) && decide (X.x.e.pl = l) && !X.pedge && !X.x.pb &&
      decide (X.x.e.pslot = !X.x.e.sel l)))

/-- **The RTL's flush step**: `stepBKK` with the RTL's buffered step (`stepBR`, the no-swap `nw`)
and K5 per path (Wilson 11-24, agent 1's reading of 07a1150): `tm l` marks `l`'s flush a
FALLTHROUGH timeout. At an edge (`tm l = false`) a fetch of the flushed lane in P_REQ / P_WAIT is
killed whatever word it carries; at a timeout it is killed only when it is not the kept word
(PC+1, index `k l`): the edge word's fetch is killed, an in-flight PC+1 refill survives. -/
def stepBKKR (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
    (sreq : EngB → Option Lane) (nw : Lane → Bool) (fl : Lane → Bool) (tm : Lane → Bool)
    (pet : Bool) (k : Lane → Nat) (X : EngBK) : EngBK :=
  let b := X.base
  let y := rule1 P X pet (stepBR P win usb sreq nw b)
  { x := { y with
      e := { y.e with
        actv := fun l s => if fl l = true then b.hasEdge l (k l) && decide (s = keepSlot b l (k l))
          else if (X.kc && decide (l = b.e.pl) && capTo b l s) = true then false
          else y.e.actv l s
        sel := fun l => if fl l = true then keepSlot b l (k l) else y.e.sel l
        ts := fun l => if fl l = true then b.e.now else y.e.ts l }
      buf := fun l => if fl l = true then false
        else if (X.kc && decide (l = b.e.pl)) = true then false else y.buf l
      sq := fun l s => if fl l = true ∧ s = keepSlot b l (k l) then y.nr l else y.sq l s }
    pkill := if X.x.e.pst = .cap then false
      else X.pkill || (fl X.x.e.pl && (decide (X.x.e.pst = .req) || decide (X.x.e.pst = .wait))
        && !(tm X.x.e.pl && decide (X.x.psq = k X.x.e.pl)))
    reb := fun l => if fl l = true then true
      else if X.x.e.st = .wb ∧ l = X.x.e.cur ∧ 0 < P.dly l + P.ext X.x.e.now l then false
      else X.reb l
    -- rule 1's tags: set at a tagged issue, cleared at the capture; the buffer's while it holds
    -- a tagged capture
    pedge := if X.x.e.pst = .cap then false
      else if X.iss (stepBR P win usb sreq nw b) = true then pet else X.pedge
    bedge := fun l =>
      if ((decide (l = X.x.e.pl) && X.tcB) || capBuf b l) = true then X.pedge
      else if (rule1 P X pet (stepBR P win usb sreq nw b)).buf l = true then X.bedge l else false
    -- the slots' tags: a valid slot's word written this cycle takes its source's tag (the
    -- capture's pedge, the load's bedge), else keeps its own; at a flush the kept word is the edge
    -- word at an edge (tagged) and PC+1 at a timeout (untagged)
    sedge := fun l s =>
      if fl l = true then b.hasEdge l (k l) && decide (s = keepSlot b l (k l)) && !tm l
      else if (X.kc && decide (l = b.e.pl) && capTo b l s) = true then false
      else if (rule1 P X pet (stepBR P win usb sreq nw b)).e.actv l s = true then
        (if (X.capS l s || (capTo b l s && !X.capR l s)) = true then X.pedge
         else if (X.ldS l s || (loadToR b l s && !X.ldR l s)) = true then X.bedge l
         else X.sedge l s)
      else false }

theorem EngBK.ext' (a b : EngBK) (hx : a.x = b.x) (hk : a.pkill = b.pkill) (hr : a.reb = b.reb)
    (hp : a.pedge = b.pedge) (hb : a.bedge = b.bedge) (hs : a.sedge = b.sedge) :
    a = b := by
  cases a; cases b; simp_all

theorem EngBA.ext' (a b : EngBA) (hX : a.X = b.X) (ha : a.armed = b.armed) (he : a.armE = b.armE) :
    a = b := by
  cases a; cases b; simp_all

/-- The masked dispatcher never names an armed lane. -/
theorem winA_not_armed (win : Engine → Option Lane) (armed : Lane → Bool) (e : Engine) (l : Lane)
    (h : armed l = true) : winA win armed e ≠ some l := by
  unfold winA
  cases hw : win e with
  | none => simp
  | some v =>
    simp only []
    by_cases hv : armed v = true
    · rw [if_pos hv]; simp
    · rw [if_neg hv]
      intro hvl
      cases hvl
      exact hv h


/-! ### Armed-run basics (from `ArmA`, `ArmW`) -/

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

/-- Arming happens only at a writeback. -/
theorem arms_wb (P : Program) (isArm : EngB → Bool) (A : EngBA) (l : Lane) (h : A.X.x.e.st ≠ .wb) : A.arms P isArm l = false := by
  unfold EngBA.arms; simp [h]

theorem baseA_psq (X : EngBK) : X.base.psq = X.x.psq := by unfold EngBK.base; split <;> rfl
theorem baseA_bsq (X : EngBK) : X.base.bsq = X.x.bsq := by unfold EngBK.base; split <;> rfl
theorem baseA_sq (X : EngBK) : X.base.sq = X.x.sq := by unfold EngBK.base; split <;> rfl
theorem baseA_nokill (X : EngBK) (h : X.pkill = false) : X.base = X.x := by
  unfold EngBK.base; rw [if_neg (by rw [h]; decide)]

theorem rel_eq (X : EngBK) (l : Lane) : X.rel l = X.x.e.ts l + (if X.reb l = true then 1 else 0) :=
  rfl

end JLane
