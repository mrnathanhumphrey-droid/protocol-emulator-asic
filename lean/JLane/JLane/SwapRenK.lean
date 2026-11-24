import JLane.SwapRen
import JLane.FlushHeld
/-!
# Brick K12c — the renaming through the flush and the armed step (11-22, Part A lift: L1 + L2)

`SwapRen.sim_step` relates the RTL's buffered step to BufEng's on the renamed state. Here the same
relation is carried through the flush-and-kill step (`FlushKill.stepBKK`, L1) and the armed step
(`FlushHeld.stepBA`, L2).

* **L1, `simK_step`.** The RTL's flush step `stepBKKR` is `stepBKK` with the RTL's buffered step.
  A flush on lane `l` keeps the edge word where K3 puts it: in its slot if it is in one, else the
  lane's current head slot. `hasEdge` does not read the select. If the edge word is in a slot the
  kept slot is the same physical slot in both, and the flush ENDS the renaming on that lane (the
  select is that slot in both). Premise (`hkeep`): every flushed renamed lane holds its edge word
  in a slot. The edge word arriving in the edge's own capture or from the buffer is filed into the
  current head slot, which differs physically between the two: that case is a slot swap, not a
  renaming, and is L3 (owed).
* **L2, `simA_step`.** The RTL's armed step `stepBAR`: the armed registers and the edge do not read
  the select (`isArm` premised not to, like `win`); the dispatcher is masked by `armed`
  (`winA`), so "the dispatcher never picks a renamed lane" follows from "every renamed lane is
  armed" (`hns_armed`), here discharged rather than premised.

The renamed set after a cycle: the old one with the new no-swap lanes, less the flushed lanes.
-/
namespace JLane

/-- The renaming on the flush run's state. -/
def renK (ns : Lane → Bool) (X : EngBK) : EngBK := { X with x := ren ns X.x }

theorem renK_base (ns : Lane → Bool) (X : EngBK) : (renK ns X).base = ren ns X.base := by
  unfold renK EngBK.base
  cases X.pkill <;> rfl

/-- `hasEdge` reads the slots' words, never the select. -/
theorem ren_hasEdge (ns : Lane → Bool) (x : EngB) (l : Lane) (k : Nat) :
    (ren ns x).hasEdge l k = x.hasEdge l k := rfl

theorem ren_inSlot (ns : Lane → Bool) (x : EngB) (l : Lane) (k : Nat) (s : Slot) :
    (ren ns x).inSlot l k s = x.inSlot l k s := rfl

/-- The kept slot is the same physical slot when the edge word is in a slot, or the lane is not
renamed. -/
theorem ren_keepSlot (ns : Lane → Bool) (x : EngB) (l : Lane) (k : Nat)
    (h : ns l = false ∨ x.inSlot l k true = true ∨ x.inSlot l k false = true) :
    keepSlot (ren ns x) l k = keepSlot x l k := by
  unfold keepSlot
  rw [ren_inSlot, ren_inSlot]
  rcases h with hn | ht | hf
  · rw [show (ren ns x).e.sel l = x.e.sel l from renE_sel_off ns x.e l hn]
  · rw [if_pos ht, if_pos ht]
  · by_cases ht : x.inSlot l k true = true
    · rw [if_pos ht, if_pos ht]
    · rw [if_neg ht, if_neg ht, if_pos hf, if_pos hf]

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

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane)

/-- **L1: the simulation through the flush.** `hsurv` (K5 per path, 11-24): no timeout flush
meets its kept word in flight -- there the RTL lets PC+1 survive while `stepBKK` kills every
in-flight fetch of a flushed lane (probe point 4141; owed on the spec engine). `hq` (rule 1,
11-24): no tagged filing differs from BufEng's this cycle; the ghost tags are not compared. -/
theorem simK_step (ns nw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat) (X : EngBK)
    (hW : WfBK X)
    (hhead : ∀ l, ns l = true → X.base.e.headValid l = true ∨
      (X.base.e.pst ≠ .scan ∧ X.base.e.pl = l ∧ X.base.pb = false))
    (hdisp : ∀ l, ns l = true → ¬(X.base.e.st ≠ .idle ∧ X.base.e.cur = l))
    (hnw : ∀ l, nw l = true → X.base.e.st = .wb ∧ l = X.base.e.cur ∧
      P.ret X.base.e.now X.base.e.cur = true ∧ ns l = false ∧ fl l = false)
    (hnpf : ∀ l, ns l = true → X.base.e.npf l (X.base.e.sel l) = false)
    (hwinq : ∀ l, ns l = true → X.base.e.winq ≠ some l)
    (hsr : sreq (ren ns X.base) = sreq X.base) (hsrn : ∀ l, ns l = true → sreq X.base ≠ some l)
    (hwin : win (renE ns X.base.e) = win X.base.e)
    (hwinn : ∀ l, ns l = true → win X.base.e ≠ some l)
    (hpick : ∀ f, P.pick = some f → f (renE ns X.base.e) = f X.base.e ∧
      ∀ l, ns l = true → f X.base.e ≠ some l)
    (hfnpf : P.fnpf (renE ns X.base.e) = P.fnpf X.base.e)
    (hkeep : ∀ l, fl l = true → ns l = true →
      X.base.inSlot l (k l) true = true ∨ X.base.inSlot l (k l) false = true)
    (hsurv : ∀ l, fl l = true → tm l = true → X.x.e.pl = l →
      (X.x.e.pst = .req ∨ X.x.e.pst = .wait) → X.x.psq ≠ k l)
    (hq : (renK ns X).R1Quiet pet (stepBR P win usb sreq nw (renK ns X).base)) :
    (stepBKKR P win usb sreq nw fl tm pet k (renK ns X)).untag
      = (renK (fun l => (ns l || nw l) && !fl l) (stepBKK P win usb sreq fl k X)).untag := by
  have hr : rule1 P (renK ns X) pet (stepBR P win usb sreq nw (ren ns X.base))
      = stepBR P win usb sreq nw (ren ns X.base) := by
    rw [← renK_base]
    exact rule1_quiet P win usb sreq nw _ _ hq
  have hs := sim_step P win usb sreq ns nw X.base hW.wf hhead hdisp
    (fun l h => let ⟨a, b, c, d, _⟩ := hnw l h; ⟨a, b, c, d⟩) hnpf hwinq hsr hsrn hwin hwinn
    hpick hfnpf
  have hks : ∀ l, fl l = true → keepSlot (ren ns X.base) l (k l) = keepSlot X.base l (k l) :=
    fun l hf => ren_keepSlot ns X.base l (k l) (by
      cases hn : ns l
      · exact Or.inl rfl
      · exact Or.inr (hkeep l hf hn))
  have hcap := fun l s => ren_capTo ns X.base l s hhead
  -- the same facts with `ren` written out, as the unfolded steps show it
  have hksE := hks
  have hcapE := hcap
  simp only [ren] at hksE hcapE
  apply EngBK.ext'
  · show (stepBKKR P win usb sreq nw fl tm pet k (renK ns X)).x
        = ren (fun l => (ns l || nw l) && !fl l) (stepBKK P win usb sreq fl k X).x
    unfold stepBKKR stepBKK
    simp only [renK_base]
    rw [hr, hs]
    apply EngB.ext'
    · apply Engine.ext'
      · rfl
      · funext l s
        simp only [ren, renE_actv, renE_pl]
        by_cases hf : fl l = true
        · rw [if_pos hf, if_pos hf]
          simp only [hksE l hf]
          all_goals rfl
        · rw [if_neg hf, if_neg hf]
          simp only [hcapE l s]
          all_goals rfl
      · funext l
        show (if fl l = true then keepSlot (ren ns X.base) l (k l)
            else (ren (fun l => ns l || nw l) (stepB P win usb sreq X.base)).e.sel l)
          = (renE (fun l => (ns l || nw l) && !fl l) _).sel l
        rw [renE_sel]
        by_cases hf : fl l = true
        · rw [if_pos hf, hks l hf]
          simp [hf]
        · rw [if_neg hf, ren_e, renE_sel]
          simp [hf]
      · funext l
        simp only [ren, renE_ts, renE_now]
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    · funext l
      simp only [ren, renE_pl]
      rfl
    · rfl
    · rfl
    · funext l s
      simp only [ren]
      by_cases hf : fl l = true
      · simp only [hksE l hf]
      · simp [hf]
    · rfl
    · rfl
    · rfl
  · show (if X.x.e.pst = .cap then false
        else X.pkill || (fl X.x.e.pl && (decide (X.x.e.pst = .req) || decide (X.x.e.pst = .wait))
          && !(tm X.x.e.pl && decide (X.x.psq = k X.x.e.pl))))
      = (if X.x.e.pst = .cap then false
        else X.pkill || (fl X.x.e.pl && (decide (X.x.e.pst = .req) || decide (X.x.e.pst = .wait))))
    by_cases hc : X.x.e.pst = .cap
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
      cases hfl : fl X.x.e.pl
      · simp
      · cases htm : tm X.x.e.pl
        · simp
        · by_cases hrw : X.x.e.pst = .req ∨ X.x.e.pst = .wait
          · have hne := hsurv _ hfl htm rfl hrw
            simp [hne]
          · have h1 : X.x.e.pst ≠ .req := fun h => hrw (Or.inl h)
            have h2 : X.x.e.pst ≠ .wait := fun h => hrw (Or.inr h)
            simp [h1, h2]
  · rfl
  · rfl
  · rfl
  · rfl

end

/-! ### L2: the armed step -/

/-- The renaming on the armed run's state. -/
def renA (ns : Lane → Bool) (A : EngBA) : EngBA := { A with X := renK ns A.X }

/-- The armed state with the ghost tags cleared. -/
def EngBA.untagA (A : EngBA) : EngBA := { A with X := A.X.untag }

/-- **The RTL's armed step**: `stepBA` with the RTL's flush step. -/
def stepBAR (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
    (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
    (nw : Lane → Bool) (k : Lane → Nat) (A : EngBA) : EngBA :=
  { X := stepBKKR P (winA win A.armed) usb sreq nw A.hit (fun _ => false) false k A.X
    armed := fun l => if A.hit l = true then false
      else if A.arms P isArm l = true then true else A.armed l
    armE := fun l => if A.arms P isArm l = true then edge A.X.x.e.now l else A.armE l }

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

theorem winA_ren (win : Engine → Option Lane) (armed : Lane → Bool) (ns : Lane → Bool) (e : Engine)
    (hwin : win (renE ns e) = win e) : winA win armed (renE ns e) = winA win armed e := by
  unfold winA; rw [hwin]

theorem renA_arms (P : Program) (isArm : EngB → Bool) (ns : Lane → Bool) (A : EngBA) (l : Lane)
    (hisArm : isArm (ren ns A.X.base) = isArm A.X.base) :
    (renA ns A).arms P isArm l = A.arms P isArm l := by
  unfold EngBA.arms
  rw [show (renA ns A).X.base = ren ns A.X.base from renK_base ns A.X, hisArm]
  rfl

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane)

/-- **L2: the simulation through the armed step.** Every renamed lane armed (`hns_armed`) makes the
dispatcher's "never a renamed lane" a consequence of `winA`'s mask, not a premise. -/
theorem simA_step (isArm : EngB → Bool) (edge : Nat → Lane → Nat) (ns nw : Lane → Bool)
    (k : Lane → Nat) (A : EngBA) (hW : WfBK A.X)
    (hns_armed : ∀ l, ns l = true → A.armed l = true)
    (hhead : ∀ l, ns l = true → A.X.base.e.headValid l = true ∨
      (A.X.base.e.pst ≠ .scan ∧ A.X.base.e.pl = l ∧ A.X.base.pb = false))
    (hdisp : ∀ l, ns l = true → ¬(A.X.base.e.st ≠ .idle ∧ A.X.base.e.cur = l))
    (hnw : ∀ l, nw l = true → A.X.base.e.st = .wb ∧ l = A.X.base.e.cur ∧
      P.ret A.X.base.e.now A.X.base.e.cur = true ∧ ns l = false ∧ A.hit l = false)
    (hnpf : ∀ l, ns l = true → A.X.base.e.npf l (A.X.base.e.sel l) = false)
    (hwinq : ∀ l, ns l = true → A.X.base.e.winq ≠ some l)
    (hsr : sreq (ren ns A.X.base) = sreq A.X.base)
    (hsrn : ∀ l, ns l = true → sreq A.X.base ≠ some l)
    (hwin : win (renE ns A.X.base.e) = win A.X.base.e)
    (hpick : ∀ f, P.pick = some f → f (renE ns A.X.base.e) = f A.X.base.e ∧
      ∀ l, ns l = true → f A.X.base.e ≠ some l)
    (hfnpf : P.fnpf (renE ns A.X.base.e) = P.fnpf A.X.base.e)
    (hisArm : isArm (ren ns A.X.base) = isArm A.X.base)
    (hkeep : ∀ l, A.hit l = true → ns l = true →
      A.X.base.inSlot l (k l) true = true ∨ A.X.base.inSlot l (k l) false = true)
    (hq : (renK ns A.X).R1Quiet false
      (stepBR P (winA win A.armed) usb sreq nw (renK ns A.X).base)) :
    (stepBAR P win usb sreq isArm edge nw k (renA ns A)).untagA
      = (renA (fun l => (ns l || nw l) && !A.hit l) (stepBA P win usb sreq isArm edge k A)).untagA := by
  have hK := simK_step P (winA win A.armed) usb sreq ns nw A.hit (fun _ => false) false k A.X hW
    hhead hdisp hnw hnpf hwinq hsr hsrn (winA_ren win A.armed ns _ hwin)
    (fun l h => winA_not_armed win A.armed _ l (hns_armed l h)) hpick hfnpf hkeep
    (fun _ _ h => by simp at h) hq
  apply EngBA.ext'
  · show (stepBKKR P (winA win A.armed) usb sreq nw A.hit (fun _ => false) false k (renK ns A.X)).untag
      = (renK (fun l => (ns l || nw l) && !A.hit l)
          (stepBKK P (winA win A.armed) usb sreq A.hit k A.X)).untag
    exact hK
  · funext l
    show (if A.hit l = true then false
        else if (renA ns A).arms P isArm l = true then true else A.armed l)
      = (if A.hit l = true then false else if A.arms P isArm l = true then true else A.armed l)
    rw [renA_arms P isArm ns A l hisArm]
  · funext l
    show (if (renA ns A).arms P isArm l = true then edge A.X.x.e.now l else A.armE l)
      = (if A.arms P isArm l = true then edge A.X.x.e.now l else A.armE l)
    rw [renA_arms P isArm ns A l hisArm]

end

end JLane
