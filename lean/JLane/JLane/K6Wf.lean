import JLane.K6Spec
/-!
# Option 2, stage S1a -- well-formedness on K6's placement (`Wf6`)

The spec step on K6's placement (`K6Spec.stepBK6`) keeps a weakened well-formedness, `Wf6`. It
differs from BufEng's `WfB` (on the flush run, `WfBK`) exactly where the RTL's no-swap writeback
(`ft_k6`) leaves an FT-armed lane with its head empty (agent 1, 11-24, pe_engine.v 3261-3269):
* **HeadFirst** -- an empty head with a valid spare only when the spare holds a TAGGED word (the
  edge word, `sedge`);
* **the buffer** -- a buffered word sits behind a valid spare, or behind a valid head in the cycle
  after a retirement (dispatch idle): the buffered PC+1 behind the edge word in the spare, the head
  empty, loads head-first the next cycle (3954);
* **SpareFill** -- a first fetch in flight into the spare with the head empty only when it is
  tagged (`pedge`: the edge word's fetch, in flight at the no-swap writeback).

Premises of the step (`Ok6`), each with the RTL fact it stands for:
* `ftw` -- an FT ARM's writeback is a retiring writeback of the dispatched lane;
* `flok` -- the flush conditions (`FlushOk`, as on the flush run);
* `br1` -- branch 1 never targets a lane holding a buffered word (it serves the registered
  dispatch winner; an armed lane is not picked before its deadline, K11);
* `tgi` -- a TAGGED first-fetch issue targets an empty spare (the edge word is fetched into the
  spare, `cix = pedge ? six`);
* `scap`, `siss` -- **same cycle as the no-swap writeback**: a capture into that lane's spare, and
  a first-fetch issue for that lane, are the edge word's (tagged). `ft_spt` reads the registered
  spare and the registered in-flight fetch, so a word filed into, or issued for, the spare in the
  writeback's own cycle is not seen by it (asked of agent 1, 11-24);
* `surv` -- K5's survive (a timeout meets its kept word, PC+1, in flight): the kept word is not
  held, and the surviving fetch lands in the head slot (a second fetch, or latched into the head:
  the round robin's refill of an empty head, 3611 / 4032) or is tagged. Discharged by S1b
  (`K6Ord.surv_of_ord`) from the order invariant and K6's timeout keep.
* `hok` -- the requester's contract `SReqB`, unchanged: the RTL's requester needs a valid head
  (`sq_ok`, `hv_q`, 3184; probe SLOTNPF).
-/
namespace JLane

/-- Rule 1's fills this cycle (the slots `rule1` makes valid): an untagged or unredirected capture,
a redirected capture into the spare, a buffer load not held off the head, a redirected load into
the spare. -/
def EngBK.fill6 (X : EngBK) (l : Lane) (s : Slot) : Bool :=
  (capTo X.base l s && !X.capR l s) || X.capS l s || (loadToR X.base l s && !X.ldR l s) ||
    X.ldS l s

/-- **Well-formedness on K6's placement.** -/
structure Wf6 (X : EngBK) : Prop where
  disp : DispHeadValid X.x.e
  hf   : ∀ l, X.x.e.headValid l = false → X.x.e.spareValid l = true →
    X.sedge l (!X.x.e.sel l) = true
  fe   : X.base.e.pst ≠ .scan → X.base.pb = false →
    X.base.e.actv X.base.e.pl X.base.e.pslot = false
  fnb  : X.x.e.pst ≠ .scan → X.x.buf X.x.e.pl = false
  bh   : ∀ l, X.x.buf l = true →
    X.x.e.spareValid l = true ∨ (X.x.e.headValid l = true ∧ X.x.e.st = .idle)
  sf   : X.base.e.pst ≠ .scan → X.base.pb = false → X.x.e.pslot ≠ X.x.e.sel X.x.e.pl →
    X.x.e.headValid X.x.e.pl = true ∨ X.pedge = true
  ki   : X.pkill = true → X.x.e.pst = .wait ∨ X.x.e.pst = .cap

theorem base_pst (X : EngBK) : X.base.e.pst = X.x.e.pst := by rw [base_e]

theorem base_pb_nokill (X : EngBK) (h : X.pkill = false) : X.base.pb = X.x.pb := by
  rw [base_nokill X h]

/-! ### Fills land in empty slots -/

theorem capTo_empty6 (X : EngBK) (hW : Wf6 X) (l : Lane) (s : Slot)
    (h : capTo X.base l s = true) : X.base.e.actv l s = false := by
  obtain ⟨hpc, hlp⟩ := capTo_cap X.base l s h
  cases hpb : X.base.pb
  · have hs := capTo_first X.base l s h hpb
    rw [hlp, hs]
    exact hW.fe (by rw [hpc]; decide) hpb
  · exact capSlot_some_empty X.base.e l s (capTo_second X.base l s h hpb)

theorem fill6_empty (X : EngBK) (hW : Wf6 X) (l : Lane) (s : Slot) (h : X.fill6 l s = true) :
    X.base.e.actv l s = false := by
  unfold EngBK.fill6 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((⟨hc, -⟩ | hs) | ⟨hl, -⟩) | hd
  · exact capTo_empty6 X hW l s hc
  · unfold EngBK.capS EngBK.tcS at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
    obtain ⟨⟨hlp, ⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hsv⟩⟩, hss⟩ := hs
    rw [base_e, hss, hlp]
    exact hsv
  · unfold loadToR at hl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
    exact hl.1.2
  · unfold EngBK.ldS EngBK.tlS at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hd
    obtain ⟨⟨⟨-, -⟩, -⟩, hsv⟩ := hd.1
    rw [base_e, hd.2]
    exact hsv

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat)

/-! ### The step, field by field -/

/-- This cycle retires lane `l`'s head (BufEng's retire clause). -/
def RetL (P : Program) (x : EngB) (l : Lane) : Prop :=
  x.e.st = .wb ∧ l = x.e.cur ∧ P.ret x.e.now x.e.cur = true

instance (P : Program) (x : EngB) (l : Lane) : Decidable (RetL P x l) := by
  unfold RetL; infer_instance

theorem z_actv (X : EngBK) (l : Lane) (s : Slot) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l s =
      (if fl l = true then X.base.hasEdge l (k l) && decide (s = keepSlot X.base l (k l))
       else if (X.kc && decide (l = X.base.e.pl) && capTo X.base l s) = true then false
       else if X.base.e.st = .wb ∧ l = X.base.e.cur ∧ s = X.base.e.sel X.base.e.cur ∧
          P.ret X.base.e.now X.base.e.cur = true then false
       else if X.fill6 l s = true then true
       else X.base.e.actv l s) := rfl

theorem z_sel (X : EngBK) (l : Lane) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel l =
      (if fl l = true then keepSlot X.base l (k l) else selR P (nwK ftw X) X.base l) := rfl

theorem z_buf (X : EngBK) (l : Lane) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.buf l =
      (if fl l = true then false
       else if (X.kc && decide (l = X.base.e.pl)) = true then false
       else if (capBuf X.base l || (decide (l = X.x.e.pl) && X.tcB)) = true then true
       else if ((loadToR X.base l true || loadToR X.base l false) && !X.tlH l) = true then false
       else X.base.buf l) := rfl

theorem z_st (X : EngBK) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.st = (dispNext win X.base.e).st := rfl
theorem z_cur (X : EngBK) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.cur = (dispNext win X.base.e).cur := rfl
theorem z_pst (X : EngBK) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pst = (portNextB P usb sreq X.base).pst := rfl
theorem z_pl (X : EngBK) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pl = (portNextB P usb sreq X.base).pl := rfl
theorem z_pb (X : EngBK) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.pb = pbNext P usb sreq X.base := rfl

/-- The issue this cycle (the port leaves the scan). -/
theorem iss_eq (X : EngBK) (nw : Lane → Bool) :
    X.iss (stepBR P win usb sreq nw X.base) =
      (decide (X.x.e.pst = .scan) && !decide ((portNextB P usb sreq X.base).pst = .scan)) := rfl

theorem z_pslot (X : EngBK) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pslot =
      (if (decide (X.x.e.pst = .scan) && !decide ((portNextB P usb sreq X.base).pst = .scan) &&
          pet) = true
        then !X.x.e.sel (portNextB P usb sreq X.base).pl
        else (portNextB P usb sreq X.base).pslot) := rfl

theorem z_pkill (X : EngBK) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).pkill =
      (if X.x.e.pst = .cap then false
       else X.pkill || (fl X.x.e.pl && (decide (X.x.e.pst = .req) || decide (X.x.e.pst = .wait))
        && !(tm X.x.e.pl && decide (X.x.psq = k X.x.e.pl)))) := rfl

theorem z_pedge (X : EngBK) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).pedge =
      (if X.x.e.pst = .cap then false
       else if (decide (X.x.e.pst = .scan) && !decide ((portNextB P usb sreq X.base).pst = .scan))
          = true then pet
       else X.pedge) := rfl

theorem z_sedge (X : EngBK) (l : Lane) (s : Slot) (hfl : fl l = false)
    (ha : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l s = true) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).sedge l s =
      (if (X.capS l s || (capTo X.base l s && !X.capR l s)) = true then X.pedge
       else if (X.ldS l s || (loadToR X.base l s && !X.ldR l s)) = true then X.bedge l
       else X.sedge l s) := by
  rw [z_actv, hfl] at ha
  simp only [Bool.false_eq_true, ↓reduceIte] at ha
  show (if fl l = true then _ else if (X.kc && decide (l = X.base.e.pl) && capTo X.base l s) = true
      then false else if (rule1 P X pet (stepBR P win usb sreq (nwK ftw X) X.base)).e.actv l s = true
      then _ else false) = _
  rw [hfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hk : (X.kc && decide (l = X.base.e.pl) && capTo X.base l s) = true
  · rw [if_pos hk] at ha; cases ha
  · rw [if_neg hk] at ha ⊢
    have hy : (rule1 P X pet (stepBR P win usb sreq (nwK ftw X) X.base)).e.actv l s = true := ha
    rw [if_pos hy]


/-! ### The premises -/

/-- **The step's premises** (see the header for the RTL fact behind each). -/
structure Ok6 (X : EngBK) : Prop where
  hok  : SReqB P sreq
  hftw : ∀ l, ftw l = true → X.x.e.st = .wb ∧ l = X.x.e.cur ∧ P.ret X.x.e.now X.x.e.cur = true
  flok : FlushOk P win usb sreq fl X
  hbr1 : ∀ w, br1 P X.x.e = some w → X.x.buf w = false
  tgi  : X.x.e.pst = .scan → (portNextB P usb sreq X.base).pst ≠ .scan → pet = true →
    pbNext P usb sreq X.base = false →
    X.x.e.actv (portNextB P usb sreq X.base).pl (!X.x.e.sel (portNextB P usb sreq X.base).pl)
      = false
  scap : ∀ l, nwK ftw X l = true → capTo X.base l (!X.x.e.sel l) = true → X.pedge = true
  siss : ∀ l, nwK ftw X l = true → X.x.e.pst = .scan → (portNextB P usb sreq X.base).pst ≠ .scan →
    (portNextB P usb sreq X.base).pl = l → pbNext P usb sreq X.base = false → pet = true
  surv : ∀ l, fl l = true → tm l = true → X.x.e.pl = l →
    (X.x.e.pst = .req ∨ X.x.e.pst = .wait) → X.x.psq = k l → X.pkill = false →
    X.base.hasEdge l (k l) = false ∧
      (X.x.pb = true ∨ X.x.e.pslot = X.x.e.sel l ∨ X.pedge = true)

/-! ### Slots after the cycle -/

theorem fill6_AB (X : EngBK) (l : Lane) (s : Slot) :
    X.fill6 l s = ((X.capS l s || (capTo X.base l s && !X.capR l s)) ||
      (X.ldS l s || (loadToR X.base l s && !X.ldR l s))) := by
  unfold EngBK.fill6
  cases capTo X.base l s <;> cases X.capR l s <;> cases X.capS l s <;>
    cases loadToR X.base l s <;> cases X.ldR l s <;> cases X.ldS l s <;> rfl

theorem zact_new (X : EngBK) (l : Lane) (s : Slot) (hfl : fl l = false)
    (h : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l s = true) :
    X.fill6 l s = true ∨ X.x.e.actv l s = true := by
  rw [z_actv, hfl] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hf; exact Or.inl hf
      · rw [base_e] at h; exact Or.inr h

theorem zact_old (X : EngBK) (hW : Wf6 X) (l : Lane) (s : Slot) (hfl : fl l = false)
    (hnr : ¬(X.x.e.st = .wb ∧ l = X.x.e.cur ∧ s = X.x.e.sel X.x.e.cur ∧
      P.ret X.x.e.now X.x.e.cur = true))
    (h : X.x.e.actv l s = true) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l s = true := by
  rw [z_actv, hfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : ¬(X.kc && decide (l = X.base.e.pl) && capTo X.base l s) = true := by
    intro hk
    simp only [Bool.and_eq_true] at hk
    have := capTo_empty6 X hW l s hk.2
    rw [base_e, h] at this
    cases this
  rw [if_neg hk, if_neg (by rw [base_e]; exact hnr)]
  split
  · rfl
  · rw [base_e]; exact h

theorem zact_ret (X : EngBK) (l : Lane) (s : Slot) (hfl : fl l = false)
    (hr : X.x.e.st = .wb ∧ l = X.x.e.cur ∧ s = X.x.e.sel X.x.e.cur ∧
      P.ret X.x.e.now X.x.e.cur = true) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l s = false := by
  rw [z_actv, hfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rw [if_pos (by rw [base_e]; exact hr)]

theorem nwK_spec (X : EngBK) (l : Lane) (h : nwK ftw X l = true) :
    ftw l = true ∧ X.ftk6 l = true := by
  unfold nwK at h
  simpa using h

/-- A tagged capture into the spare (`capS`) carries the in-flight tag. -/
theorem capS_pedge (X : EngBK) (l : Lane) (s : Slot) (h : X.capS l s = true) : X.pedge = true := by
  unfold EngBK.capS EngBK.tcS at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2.1.1.1.2

theorem ldS_bedge (X : EngBK) (l : Lane) (s : Slot) (h : X.ldS l s = true) : X.bedge l = true := by
  unfold EngBK.ldS EngBK.tlS at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem ldS_head (X : EngBK) (l : Lane) (s : Slot) (h : X.ldS l s = true) :
    X.x.e.headValid l = false := by
  unfold EngBK.ldS EngBK.tlS at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.2

/-- A buffer load into the spare happens only behind a valid head (the RTL loads head-first). -/
theorem loadToR_spare (X : EngBK) (l : Lane) (h : loadToR X.base l (!X.x.e.sel l) = true) :
    X.x.e.headValid l = true ∧ X.x.buf l = true ∧ X.x.e.actv l (!X.x.e.sel l) = false := by
  unfold loadToR at h
  rw [base_e, base_buf] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨?_, h.1.1, h.1.2⟩
  cases hv : X.x.e.headValid l
  · rw [hv] at h
    simp at h
  · rfl

/-- A capture lands in the spare with the head empty only as a first fetch (a second fetch fills an
empty head first). -/
theorem capTo_spare_first (X : EngBK) (l : Lane) (hv : X.x.e.headValid l = false)
    (h : capTo X.base l (!X.x.e.sel l) = true) : X.base.pb = false := by
  cases hpb : X.base.pb
  · rfl
  · exfalso
    have hc := capTo_second X.base l _ h hpb
    rw [base_e] at hc
    unfold capSlot at hc
    rw [hv] at hc
    simp at hc

/-! ### HeadFirst on K6's placement -/

theorem hf6_step (X : EngBK) (hW : Wf6 X) (hO : Ok6 P win usb sreq ftw fl tm pet k X) (l : Lane)
    (hh : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.headValid l = false)
    (hs : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.spareValid l = true) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).sedge l
      (!(stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel l) = true := by
  unfold Engine.headValid at hh
  unfold Engine.spareValid at hs
  cases hfl : fl l
  case true =>
    exfalso
    rw [z_sel, hfl, z_actv, hfl] at hs
    simp at hs
  case false =>
    have hsel : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel l = selR P (nwK ftw X) X.base l := by
      rw [z_sel, hfl]; rfl
    rw [hsel] at hh hs ⊢
    rw [z_sedge P win usb sreq ftw fl tm pet k X l _ hfl hs]
    cases hnw : nwK ftw X l
    case true =>
      obtain ⟨hf, hk6⟩ := nwK_spec ftw X l hnw
      obtain ⟨hst, hcur, hret⟩ := hO.hftw l hf
      have hsl : selR P (nwK ftw X) X.base l = X.x.e.sel l := by
        unfold selR; rw [if_pos hnw, base_e]
      rw [hsl] at hs ⊢
      have hhd : X.x.e.headValid l = true := by
        have := hW.disp (by rw [hst]; decide)
        rw [← hcur] at this
        exact this
      split
      · rename_i hA
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hA
        rcases hA with hA | ⟨hc, -⟩
        · exact capS_pedge X l _ hA
        · exact hO.scap l hnw hc
      · rename_i hA
        split
        · rename_i hB
          exfalso
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hB
          rcases hB with hB | ⟨hB, -⟩
          · have := ldS_head X l _ hB
            rw [hhd] at this; cases this
          · obtain ⟨-, hb, hsv⟩ := loadToR_spare X l hB
            rcases hW.bh l hb with h1 | ⟨-, h2⟩
            · unfold Engine.spareValid at h1; rw [hsv] at h1; cases h1
            · rw [hst] at h2; cases h2
        · rename_i hB
          have hnf : X.fill6 l (!X.x.e.sel l) = false := by
            rw [fill6_AB]
            simp only [Bool.not_eq_true] at hA hB
            rw [hA, hB]; rfl
          rcases zact_new P win usb sreq ftw fl tm pet k X l _ hfl hs with h | h
          · rw [hnf] at h; cases h
          · unfold EngBK.ftk6 at hk6
            simp only [h, Bool.true_and, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true',
              Bool.not_eq_false'] at hk6
            exact hk6.1
    case false =>
      have hsl : selR P (nwK ftw X) X.base l = selNext P X.x.e l := by
        unfold selR; rw [if_neg (by rw [hnw]; decide), base_e]
      rw [hsl] at hh hs ⊢
      by_cases hR : X.x.e.st = .wb ∧ l = X.x.e.cur ∧ P.ret X.x.e.now X.x.e.cur = true
      · exfalso
        have hsn : selNext P X.x.e l = !X.x.e.sel l := by unfold selNext; rw [if_pos hR]
        rw [hsn, Bool.not_not] at hs
        rw [zact_ret P win usb sreq ftw fl tm pet k X l _ hfl
          ⟨hR.1, hR.2.1, by rw [← hR.2.1], hR.2.2⟩] at hs
        cases hs
      · have hsn : selNext P X.x.e l = X.x.e.sel l := selNext_noret P X.x.e l hR
        rw [hsn] at hh hs ⊢
        have hnr : ∀ s, ¬(X.x.e.st = .wb ∧ l = X.x.e.cur ∧ s = X.x.e.sel X.x.e.cur ∧
            P.ret X.x.e.now X.x.e.cur = true) := fun _ h => hR ⟨h.1, h.2.1, h.2.2.2⟩
        have hho : X.x.e.headValid l = false := by
          cases h : X.x.e.headValid l
          · rfl
          · have := zact_old P win usb sreq ftw fl tm pet k X hW l _ hfl (hnr _) h
            rw [hh] at this; cases this
        rcases zact_new P win usb sreq ftw fl tm pet k X l _ hfl hs with hfi | hold
        · -- the spare filled this cycle behind the empty head
          split
          · rename_i hA
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hA
            rcases hA with hA | ⟨hc, -⟩
            · exact capS_pedge X l _ hA
            · have hpb := capTo_spare_first X l hho hc
              obtain ⟨hpc, hlp⟩ := capTo_cap X.base l _ hc
              have hps := capTo_first X.base l _ hc hpb
              rw [base_e] at hpc hlp hps
              have hne : X.x.e.pslot ≠ X.x.e.sel X.x.e.pl := by
                rw [← hps, ← hlp]; cases X.x.e.sel l <;> decide
              rcases hW.sf (by rw [base_pst, hpc]; decide) hpb hne with h | h
              · rw [← hlp, hho] at h; cases h
              · exact h
          · rename_i hA
            split
            · rename_i hB
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hB
              rcases hB with hB | ⟨hB, -⟩
              · exact ldS_bedge X l _ hB
              · have := (loadToR_spare X l hB).1
                rw [hho] at this; cases this
            · rename_i hB
              exfalso
              rw [fill6_AB] at hfi
              simp only [Bool.not_eq_true] at hA hB
              rw [hA, hB] at hfi; cases hfi
        · have hnf : X.fill6 l (!X.x.e.sel l) = false := by
            cases h : X.fill6 l (!X.x.e.sel l)
            · rfl
            · have := fill6_empty X hW l _ h
              rw [base_e, hold] at this; cases this
          rw [fill6_AB] at hnf
          simp only [Bool.or_eq_false_iff] at hnf
          rw [if_neg (by rw [Bool.or_eq_false_iff.mpr hnf.1]; decide),
            if_neg (by rw [Bool.or_eq_false_iff.mpr hnf.2]; decide)]
          exact hW.hf l hho hold


/-! ### The scan's issues on K6's placement -/

/-- **What a scan issues** (BufEng's `issueB` with `hbr1` for the buffer behind an empty head). -/
theorem issue6 (X : EngBK) (hO : Ok6 P win usb sreq ftw fl tm pet k X) (hp : X.x.e.pst = .scan)
    (hne : (portNextB P usb sreq X.base).pst ≠ .scan) :
    X.x.buf (portNextB P usb sreq X.base).pl = false ∧
    (pbNext P usb sreq X.base = false →
      X.x.e.actv (portNextB P usb sreq X.base).pl (portNextB P usb sreq X.base).pslot = false ∧
      ((portNextB P usb sreq X.base).pslot ≠ X.x.e.sel (portNextB P usb sreq X.base).pl →
        X.x.e.headValid (portNextB P usb sreq X.base).pl = true)) := by
  have hp' : X.base.e.pst = .scan := by rw [base_e]; exact hp
  have hM : (portNextM P X.base).pst ≠ .scan → X.x.buf (portNextM P X.base).pl = false ∧
      X.x.e.actv (portNextM P X.base).pl (portNextM P X.base).pslot = false ∧
      ((portNextM P X.base).pslot ≠ X.x.e.sel (portNextM P X.base).pl →
        X.x.e.headValid (portNextM P X.base).pl = true) := by
    intro hne'
    cases hb : br1 P X.base.e with
    | some w =>
      rw [portNextM_br1 P X.base hp' hb]
      dsimp only
      have hb' : br1 P X.x.e = some w := by rw [← base_e]; exact hb
      have hv := (br1_spec P X.x.e w hb').2
      rw [base_e]
      exact ⟨hO.hbr1 w hb', hv, fun h => absurd rfl h⟩
    | none =>
      by_cases hc : (P.live X.base.e.prr && X.base.wantM X.base.e.prr) = true
      · rw [portNextM_br2 P X.base hp' hb hc]
        dsimp only
        simp only [EngB.wantM, Bool.and_eq_true, Bool.not_eq_true'] at hc
        rw [base_e, base_buf] at hc
        rw [base_e]
        refine ⟨hc.2.2, fetchSlot_invalid X.x.e _ hc.2.1, ?_⟩
        · intro hne2
          cases hh : X.x.e.headValid X.x.e.prr
          · exfalso
            apply hne2
            show X.x.e.fetchSlot X.x.e.prr = X.x.e.sel X.x.e.prr
            simp [Engine.fetchSlot, hh]
          · rfl
      · rw [portNextM_skip P X.base hp' hb hc] at hne'
        exact absurd rfl hne'
  cases hu : usbFirst P usb X.base.e with
  | true =>
    obtain ⟨h1, _⟩ := portNextB_usb P usb sreq X.base hp' hu
    rw [h1] at hne ⊢
    have := hM hne
    exact ⟨this.1, fun _ => this.2⟩
  | false =>
    cases hs : sreq X.base with
    | none =>
      obtain ⟨h1, _⟩ := portNextB_none P usb sreq X.base hp' hu hs
      rw [h1] at hne ⊢
      have := hM hne
      exact ⟨this.1, fun _ => this.2⟩
    | some w =>
      obtain ⟨h1, h2⟩ := portNextB_slot P usb sreq X.base hp' hu hs
      rw [h1, h2]
      obtain ⟨_, hv, hbw, _⟩ := hO.hok X.base w hs
      rw [base_e] at hv
      rw [base_buf] at hbw
      refine ⟨hbw, fun hsp => ⟨?_, fun _ => hv⟩⟩
      show X.x.e.actv w (X.base.e.fetchSlot w) = false
      rw [base_e] at hsp ⊢
      simp [Engine.fetchSlot, hv]
      exact hsp

/-! ### The other fields -/

theorem fill6_off (X : EngBK) (l : Lane) (s : Slot) (hc : X.x.e.pst ≠ .cap)
    (hb : X.x.buf l = false) : X.fill6 l s = false := by
  have hcb : X.base.e.pst ≠ .cap := by rw [base_e]; exact hc
  have h1 : capTo X.base l s = false := capTo_off X.base l s hcb
  have h2 : X.capS l s = false := by
    unfold EngBK.capS EngBK.tcS
    simp [hc]
  have h3 : loadToR X.base l s = false := by
    unfold loadToR; rw [base_buf, hb]; simp
  have h4 : X.ldS l s = false := by
    unfold EngBK.ldS EngBK.tlS
    simp [show X.x.buf l = false from hb]
  unfold EngBK.fill6
  rw [h1, h2, h3, h4]
  rfl

/-- Off a capture, on a lane with an empty buffer, an empty slot stays empty (no flush). -/
theorem zact_false (X : EngBK) (l : Lane) (s : Slot) (hfl : fl l = false) (hc : X.x.e.pst ≠ .cap)
    (hb : X.x.buf l = false) (ha : X.x.e.actv l s = false) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l s = false := by
  rw [z_actv, hfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [fill6_off X l s hc hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · rw [base_e]; exact ha

theorem zbuf_false (X : EngBK) (l : Lane) (hc : X.x.e.pst ≠ .cap) (hb : X.x.buf l = false) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.buf l = false := by
  have hcb : X.base.e.pst ≠ .cap := by rw [base_e]; exact hc
  rw [z_buf]
  split
  · rfl
  · split
    · rfl
    · have h1 : capBuf X.base l = false := capBuf_off X.base l (fun h => hcb h.1)
      have h2 : X.tcB = false := by unfold EngBK.tcB; simp [hc]
      rw [h1, h2]
      simp only [Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · rw [base_buf]; exact hb

/-- Off a writeback, a lane not flushed keeps its select. -/
theorem zsel_nowb (X : EngBK) (hO : Ok6 P win usb sreq ftw fl tm pet k X) (l : Lane)
    (hfl : fl l = false) (hw : X.x.e.st ≠ .wb) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel l = X.x.e.sel l := by
  rw [z_sel, hfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold selR
  split
  · rw [base_e]
  · rw [base_e]; exact selNext_of_not_wb P X.x.e l hw

/-- The select after the cycle, on a lane not flushed: flipped exactly at a swapping retirement. -/
theorem zsel_cases (X : EngBK) (hO : Ok6 P win usb sreq ftw fl tm pet k X) (l : Lane)
    (hfl : fl l = false) :
    (nwK ftw X l = true ∧ RetL P X.x l ∧
      (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel l = X.x.e.sel l) ∨
    (nwK ftw X l = false ∧ RetL P X.x l ∧
      (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel l = !X.x.e.sel l) ∨
    (nwK ftw X l = false ∧ ¬RetL P X.x l ∧
      (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel l = X.x.e.sel l) := by
  rw [z_sel, hfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold selR
  cases hnw : nwK ftw X l
  · by_cases hR : RetL P X.x l
    · right; left
      refine ⟨rfl, hR, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [base_e]; unfold selNext
      rw [if_pos (show X.x.e.st = .wb ∧ l = X.x.e.cur ∧ P.ret X.x.e.now X.x.e.cur = true from hR)]
    · right; right
      refine ⟨rfl, hR, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [base_e]; exact selNext_noret P X.x.e l hR
  · left
    exact ⟨rfl, hO.hftw l (nwK_spec ftw X l hnw).1, by simp only [↓reduceIte]; rw [base_e]⟩

theorem disp6_step (X : EngBK) (hW : Wf6 X) (hO : Ok6 P win usb sreq ftw fl tm pet k X) :
    DispHeadValid (stepBK6 P win usb sreq ftw fl tm pet k X).x.e := by
  intro hne
  rw [z_st] at hne
  have hne' : (stepB P win usb sreq X.base).e.st ≠ .idle := hne
  have hfl : fl (dispNext win X.base.e).cur = false := by
    cases h : fl (dispNext win X.base.e).cur
    · rfl
    · exact absurd rfl (hO.flok.1 _ h hne')
  unfold Engine.headValid
  rw [z_cur]
  rw [base_e] at hne hfl ⊢
  cases hs : X.x.e.st with
  | wb =>
    have : (dispNext win X.x.e).st = .idle := by simp [dispNext, hs]
    exact absurd this hne
  | drive =>
    have hd : (dispNext win X.x.e).cur = X.x.e.cur := by simp [dispNext, hs]
    have hw : X.x.e.st ≠ .wb := by rw [hs]; decide
    rw [hd] at hfl ⊢
    rw [zsel_nowb P win usb sreq ftw fl tm pet k X hO _ hfl hw]
    exact zact_old P win usb sreq ftw fl tm pet k X hW _ _ hfl (fun h => hw h.1)
      (hW.disp (by rw [hs]; decide))
  | idle =>
    have hw : X.x.e.st ≠ .wb := by rw [hs]; decide
    revert hne hfl
    unfold dispNext
    rw [hs]
    dsimp only
    cases hwin : win X.x.e with
    | none =>
      dsimp only
      intro h
      exact (h (by simp)).elim
    | some w =>
      dsimp only
      by_cases hv : X.x.e.headValid w = true
      · rw [if_pos hv]
        intro _ hfl
        dsimp only at hfl ⊢
        rw [zsel_nowb P win usb sreq ftw fl tm pet k X hO _ hfl hw]
        exact zact_old P win usb sreq ftw fl tm pet k X hW _ _ hfl (fun h => hw h.1) hv
      · rw [if_neg hv]
        intro h
        exact (h (by simp)).elim

theorem cap_scan6 (X : EngBK) (hc : X.x.e.pst = .cap) :
    (portNextB P usb sreq X.base).pst = .scan :=
  cap_to_scan P usb sreq X.base (by rw [base_e]; exact hc)

theorem keep_ne (X : EngBK) (h : X.x.e.pst ≠ .scan) :
    (portNextB P usb sreq X.base).pl = X.x.e.pl ∧
      (portNextB P usb sreq X.base).pslot = X.x.e.pslot ∧
      pbNext P usb sreq X.base = X.base.pb := by
  have := portNextB_keeps P usb sreq X.base (by rw [base_e]; exact h)
  rw [base_e] at this
  exact this

/-- The new kill register clear: the old one was, and a flush of the in-flight lane in REQ / WAIT
was K5's survive. -/
theorem nokill_src (X : EngBK) (hk : (stepBK6 P win usb sreq ftw fl tm pet k X).pkill = false)
    (hc : X.x.e.pst ≠ .cap) :
    X.pkill = false ∧ (fl X.x.e.pl = true → (X.x.e.pst = .req ∨ X.x.e.pst = .wait) →
      tm X.x.e.pl = true ∧ X.x.psq = k X.x.e.pl) := by
  rw [z_pkill, if_neg hc] at hk
  simp only [Bool.or_eq_false_iff] at hk
  refine ⟨hk.1, fun hf hrw => ?_⟩
  have h2 := hk.2
  rw [hf] at h2
  rcases hrw with hr | hr <;>
  · simp [hr] at h2
    exact h2

theorem keepSlot_noEdge (x : EngB) (l : Lane) (kk : Nat) (h : x.hasEdge l kk = false) :
    keepSlot x l kk = x.e.sel l := by
  unfold EngB.hasEdge at h
  simp only [Bool.or_eq_false_iff] at h
  unfold keepSlot
  rw [h.1.1.1, h.1.1.2]
  rfl

theorem fe6_step (X : EngBK) (hW : Wf6 X) (hO : Ok6 P win usb sreq ftw fl tm pet k X) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).base.e.pst ≠ .scan →
    (stepBK6 P win usb sreq ftw fl tm pet k X).base.pb = false →
    (stepBK6 P win usb sreq ftw fl tm pet k X).base.e.actv
      (stepBK6 P win usb sreq ftw fl tm pet k X).base.e.pl
      (stepBK6 P win usb sreq ftw fl tm pet k X).base.e.pslot = false := by
  intro hne hpb
  cases hk : (stepBK6 P win usb sreq ftw fl tm pet k X).pkill
  case true =>
    rw [base_pb_kill _ hk] at hpb; cases hpb
  case false =>
    rw [base_nokill _ hk] at hne hpb ⊢
    rw [z_pst] at hne
    rw [z_pb] at hpb
    cases hp : X.x.e.pst with
    | cap => exact absurd (cap_scan6 P usb sreq X hp) hne
    | scan =>
      have hi := issue6 P win usb sreq ftw fl tm pet k X hO hp hne
      have hfl : fl (portNextB P usb sreq X.base).pl = false := by
        cases h : fl (portNextB P usb sreq X.base).pl
        · rfl
        · exact absurd rfl (hO.flok.2 _ h hp hne)
      rw [z_pl, z_pslot]
      have hc : X.x.e.pst ≠ .cap := by rw [hp]; decide
      apply zact_false P win usb sreq ftw fl tm pet k X _ _ hfl hc hi.1
      split
      · rename_i ht
        simp only [Bool.and_eq_true] at ht
        exact hO.tgi hp hne ht.2 hpb
      · exact (hi.2 hpb).1
    | req | wait =>
      have hns : X.x.e.pst ≠ .scan := by rw [hp]; decide
      have hc : X.x.e.pst ≠ .cap := by rw [hp]; decide
      obtain ⟨hl, hsl, hb⟩ := keep_ne P usb sreq X hns
      obtain ⟨hk0, hsv⟩ := nokill_src P win usb sreq ftw fl tm pet k X hk hc
      have hb' : pbNext P usb sreq X.base = X.x.pb := by rw [hb, base_pb_nokill X hk0]
      rw [hb'] at hpb
      have hpsl : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pslot = X.x.e.pslot := by
        rw [z_pslot]
        rw [if_neg (by simp [hp])]
        exact hsl
      rw [z_pl, hl, hpsl]
      have hold : X.x.e.actv X.x.e.pl X.x.e.pslot = false := by
        have := hW.fe (by rw [base_pst, hp]; decide) (by rw [base_nokill X hk0]; exact hpb)
        rw [base_e] at this
        exact this
      cases hfl : fl X.x.e.pl
      · exact zact_false P win usb sreq ftw fl tm pet k X _ _ hfl hc
          (hW.fnb hns) hold
      · obtain ⟨htm, hpsq⟩ := hsv hfl (by rw [hp]; simp)
        have hs := hO.surv _ hfl htm rfl (by rw [hp]; simp) hpsq hk0
        rw [z_actv, hfl]
        simp [hs.1]

theorem fnb6_step (X : EngBK) (hW : Wf6 X) (hO : Ok6 P win usb sreq ftw fl tm pet k X) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pst ≠ .scan →
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.buf
      (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pl = false := by
  intro hne
  rw [z_pst] at hne
  rw [z_pl]
  cases hp : X.x.e.pst with
  | cap => exact absurd (cap_scan6 P usb sreq X hp) hne
  | scan =>
    exact zbuf_false P win usb sreq ftw fl tm pet k X _ (by rw [hp]; decide)
      (issue6 P win usb sreq ftw fl tm pet k X hO hp hne).1
  | req | wait =>
    have hns : X.x.e.pst ≠ .scan := by rw [hp]; decide
    rw [(keep_ne P usb sreq X hns).1]
    exact zbuf_false P win usb sreq ftw fl tm pet k X _ (by rw [hp]; decide) (hW.fnb hns)

theorem bh6_step (X : EngBK) (hW : Wf6 X) (hO : Ok6 P win usb sreq ftw fl tm pet k X) (l : Lane)
    (hb : (stepBK6 P win usb sreq ftw fl tm pet k X).x.buf l = true) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.spareValid l = true ∨
      ((stepBK6 P win usb sreq ftw fl tm pet k X).x.e.headValid l = true ∧
        (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.st = .idle) := by
  cases hfl : fl l
  case true => rw [z_buf, hfl] at hb; cases hb
  case false =>
    -- the old spare is valid
    have hsp : X.x.e.actv l (!X.x.e.sel l) = true := by
      rw [z_buf, hfl] at hb
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      split at hb
      · cases hb
      · split at hb
        · rename_i hcb
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcb
          rcases hcb with hcb | ⟨hlp, htc⟩
          · have := (capSlot_none X.base.e l (capBuf_spec X.base l hcb).2.2.2).2
            rw [base_e] at this; exact this
          · unfold EngBK.tcB at htc
            simp only [Bool.and_eq_true] at htc
            have h2 := htc.2
            rw [← hlp] at h2
            exact h2
        · split at hb
          · cases hb
          · rename_i hld
            rw [base_buf] at hb
            rcases hW.bh l hb with h1 | ⟨h1, -⟩
            · exact h1
            · cases hs : X.x.e.actv l (!X.x.e.sel l)
              · exfalso
                apply hld
                have hl : loadToR X.base l (!X.x.e.sel l) = true := by
                  unfold loadToR
                  rw [base_e, base_buf, hb, hs, h1]
                  simp
                have ht : X.tlH l = false := by
                  unfold EngBK.tlH; rw [h1]; simp
                rw [ht]
                cases hq : X.x.e.sel l <;> rw [hq] at hl <;> simp at hl <;> simp [hl]
              · rfl
    rcases zsel_cases P win usb sreq ftw fl tm pet k X hO l hfl with
      ⟨-, -, hs⟩ | ⟨-, hR, hs⟩ | ⟨-, hR, hs⟩
    · left
      unfold Engine.spareValid
      rw [hs]
      apply zact_old P win usb sreq ftw fl tm pet k X hW l _ hfl _ hsp
      rintro ⟨-, hc, hss, -⟩
      rw [← hc] at hss
      cases hq : X.x.e.sel l <;> rw [hq] at hss <;> cases hss
    · right
      refine ⟨?_, ?_⟩
      · unfold Engine.headValid
        rw [hs]
        apply zact_old P win usb sreq ftw fl tm pet k X hW l _ hfl _ hsp
        rintro ⟨-, hc, hss, -⟩
        rw [← hc] at hss
        cases hq : X.x.e.sel l <;> rw [hq] at hss <;> cases hss
      · rw [z_st, base_e]
        simp [dispNext, hR.1]
    · left
      unfold Engine.spareValid
      rw [hs]
      exact zact_old P win usb sreq ftw fl tm pet k X hW l _ hfl
        (fun h => hR ⟨h.1, h.2.1, h.2.2.2⟩) hsp


theorem head_ret (X : EngBK) (hW : Wf6 X) (l : Lane) (hR : RetL P X.x l) :
    X.x.e.actv l (X.x.e.sel l) = true := by
  have := hW.disp (by rw [hR.1]; decide)
  rw [← hR.2.1] at this
  exact this

theorem sf6_step (X : EngBK) (hW : Wf6 X) (hO : Ok6 P win usb sreq ftw fl tm pet k X) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).base.e.pst ≠ .scan →
    (stepBK6 P win usb sreq ftw fl tm pet k X).base.pb = false →
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pslot ≠
      (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel
        (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pl →
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.headValid
        (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pl = true ∨
      (stepBK6 P win usb sreq ftw fl tm pet k X).pedge = true := by
  intro hne hpb hsp
  cases hk : (stepBK6 P win usb sreq ftw fl tm pet k X).pkill
  case true =>
    rw [base_pb_kill _ hk] at hpb; cases hpb
  case false =>
    rw [base_nokill _ hk] at hne hpb
    rw [z_pst] at hne
    rw [z_pb] at hpb
    unfold Engine.headValid
    rw [z_pl] at hsp ⊢
    cases hp : X.x.e.pst with
    | cap => exact absurd (cap_scan6 P usb sreq X hp) hne
    | scan =>
      have hi := issue6 P win usb sreq ftw fl tm pet k X hO hp hne
      have hfl : fl (portNextB P usb sreq X.base).pl = false := by
        cases h : fl (portNextB P usb sreq X.base).pl
        · rfl
        · exact absurd rfl (hO.flok.2 _ h hp hne)
      rw [z_pedge, if_neg (by rw [hp]; decide), if_pos (by simp [hp, hne])]
      by_cases hpt : pet = true
      · exact Or.inr hpt
      · have hpet : pet = false := by simpa using hpt
        left
        rw [z_pslot, if_neg (by simp [hpet])] at hsp
        rcases zsel_cases P win usb sreq ftw fl tm pet k X hO _ hfl with
          ⟨hnw, -, -⟩ | ⟨-, hR, hs⟩ | ⟨-, hR, hs⟩
        · have := hO.siss _ hnw hp hne rfl hpb
          rw [hpet] at this; cases this
        · exfalso
          rw [hs] at hsp
          have hps : (portNextB P usb sreq X.base).pslot = X.x.e.sel (portNextB P usb sreq X.base).pl := by
            revert hsp
            cases (portNextB P usb sreq X.base).pslot <;>
              cases X.x.e.sel (portNextB P usb sreq X.base).pl <;> decide
          have h1 := (hi.2 hpb).1
          rw [hps, head_ret P X hW _ hR] at h1
          cases h1
        · rw [hs] at hsp ⊢
          exact zact_old P win usb sreq ftw fl tm pet k X hW _ _ hfl
            (fun h => hR ⟨h.1, h.2.1, h.2.2.2⟩) ((hi.2 hpb).2 hsp)
    | req | wait =>
      have hns : X.x.e.pst ≠ .scan := by rw [hp]; decide
      have hc : X.x.e.pst ≠ .cap := by rw [hp]; decide
      obtain ⟨hl, hsl, hb⟩ := keep_ne P usb sreq X hns
      obtain ⟨hk0, hsv⟩ := nokill_src P win usb sreq ftw fl tm pet k X hk hc
      have hb' : pbNext P usb sreq X.base = X.x.pb := by rw [hb, base_pb_nokill X hk0]
      rw [hb'] at hpb
      have hpsl : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pslot = X.x.e.pslot := by
        rw [z_pslot]
        rw [if_neg (by simp [hp])]
        exact hsl
      have hped : (stepBK6 P win usb sreq ftw fl tm pet k X).pedge = X.pedge := by
        rw [z_pedge, if_neg hc, if_neg (by simp [hp])]
      rw [hl] at hsp ⊢
      rw [hpsl] at hsp
      rw [hped]
      cases hfl : fl X.x.e.pl
      · rcases zsel_cases P win usb sreq ftw fl tm pet k X hO _ hfl with
          ⟨hnw, -, hs⟩ | ⟨-, hR, hs⟩ | ⟨-, hR, hs⟩
        · rw [hs] at hsp
          cases hpe : X.pedge
          · exfalso
            have hk6 := (nwK_spec ftw X _ hnw).2
            unfold EngBK.ftk6 at hk6
            have hps : X.x.e.pslot = !X.x.e.sel X.x.e.pl := by
              revert hsp
              cases X.x.e.pslot <;> cases X.x.e.sel X.x.e.pl <;> decide
            simp [hns, hpe, hpb, hps] at hk6
          · exact Or.inr rfl
        · exfalso
          rw [hs] at hsp
          have hps : X.x.e.pslot = X.x.e.sel X.x.e.pl := by
            revert hsp
            cases X.x.e.pslot <;> cases X.x.e.sel X.x.e.pl <;> decide
          have h1 := hW.fe (by rw [base_pst]; exact hns) (by rw [base_pb_nokill X hk0]; exact hpb)
          rw [base_e, hps, head_ret P X hW _ hR] at h1
          cases h1
        · rw [hs] at hsp ⊢
          rcases hW.sf (by rw [base_pst]; exact hns) (by rw [base_pb_nokill X hk0]; exact hpb) hsp
            with h | h
          · exact Or.inl (zact_old P win usb sreq ftw fl tm pet k X hW _ _ hfl
              (fun h' => hR ⟨h'.1, h'.2.1, h'.2.2.2⟩) h)
          · exact Or.inr h
      · obtain ⟨htm, hpsq⟩ := hsv hfl (by rw [hp]; simp)
        have hs := hO.surv _ hfl htm rfl (by rw [hp]; simp) hpsq hk0
        rcases hs.2 with h | h | h
        · rw [h] at hpb; cases hpb
        · exfalso
          rw [z_sel, hfl] at hsp
          simp only [↓reduceIte] at hsp
          rw [keepSlot_noEdge _ _ _ hs.1, base_e] at hsp
          exact hsp h
        · exact Or.inr h

theorem ki6_step (X : EngBK) (hW : Wf6 X) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).pkill = true →
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pst = .wait ∨
      (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pst = .cap := by
  intro hk
  rw [z_pkill] at hk
  rw [z_pst]
  split at hk
  · cases hk
  · rename_i hnc
    rcases (Bool.or_eq_true _ _).mp hk with hq | hr
    · rcases hW.ki hq with hw | hc
      · exact Or.inr (stepB_wait_cap P win usb sreq X.base (by rw [base_e]; exact hw))
      · exact absurd hc hnc
    · cases hp : X.x.e.pst with
      | req => exact Or.inl (stepB_req_wait P win usb sreq X.base (by rw [base_e]; exact hp))
      | wait => exact Or.inr (stepB_wait_cap P win usb sreq X.base (by rw [base_e]; exact hp))
      | scan => rw [hp] at hr; simp at hr
      | cap => exact absurd hp hnc

/-- **Well-formedness on K6's placement survives a cycle of the new step.** -/
theorem wf6_step (X : EngBK) (hW : Wf6 X) (hO : Ok6 P win usb sreq ftw fl tm pet k X) :
    Wf6 (stepBK6 P win usb sreq ftw fl tm pet k X) where
  disp := disp6_step P win usb sreq ftw fl tm pet k X hW hO
  hf := fun l hh hs => hf6_step P win usb sreq ftw fl tm pet k X hW hO l hh hs
  fe := fe6_step P win usb sreq ftw fl tm pet k X hW hO
  fnb := fnb6_step P win usb sreq ftw fl tm pet k X hW hO
  bh := bh6_step P win usb sreq ftw fl tm pet k X hW hO
  sf := sf6_step P win usb sreq ftw fl tm pet k X hW hO
  ki := ki6_step P win usb sreq ftw fl tm pet k X hW

end

/-- A flush-run state with BufEng's invariant and an empty buffer is well-formed on K6's placement
(a run starts primed: nothing buffered). -/
theorem wf6_of_wfBK (X : EngBK) (hW : WfBK X) (hb : ∀ l, X.x.buf l = false) : Wf6 X where
  disp := by have := hW.wf.disp; rw [base_e] at this; exact this
  hf := fun l hh hs => by
    have := hW.wf.hf l (by rw [base_e]; exact hh)
    rw [base_e] at this
    rw [this] at hs; cases hs
  fe := hW.wf.fe
  fnb := fun h => hb _
  bh := fun l h => by rw [hb l] at h; cases h
  sf := fun hne hpb hsp => by
    have := hW.wf.sf hne hpb (by rw [base_e]; exact hsp)
    rw [base_e] at this
    exact Or.inl this
  ki := hW.ki

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane)

/-- `n` cycles of the new step, its inputs read by time. -/
def runBK6 (ftwt flt tmt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) :
    Nat → EngBK → EngBK
  | 0, X => X
  | n + 1, X => runBK6 ftwt flt tmt pett kt n
      (stepBK6 P win usb sreq (ftwt X.x.e.now) (flt X.x.e.now) (tmt X.x.e.now) (pett X.x.e.now)
        (kt X.x.e.now) X)

/-- **The invariant along a run**, given the step's premises at every cycle of it. -/
theorem wf6_run (ftwt flt tmt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) :
    ∀ (n : Nat) (X : EngBK), Wf6 X →
      (∀ j, j < n → Ok6 P win usb sreq (ftwt (runBK6 P win usb sreq ftwt flt tmt pett kt j X).x.e.now)
        (flt (runBK6 P win usb sreq ftwt flt tmt pett kt j X).x.e.now)
        (tmt (runBK6 P win usb sreq ftwt flt tmt pett kt j X).x.e.now)
        (pett (runBK6 P win usb sreq ftwt flt tmt pett kt j X).x.e.now)
        (kt (runBK6 P win usb sreq ftwt flt tmt pett kt j X).x.e.now)
        (runBK6 P win usb sreq ftwt flt tmt pett kt j X)) →
      Wf6 (runBK6 P win usb sreq ftwt flt tmt pett kt n X)
  | 0, _, h, _ => h
  | n + 1, X, h, hO => by
    have h1 := wf6_step P win usb sreq (ftwt X.x.e.now) (flt X.x.e.now) (tmt X.x.e.now)
      (pett X.x.e.now) (kt X.x.e.now) X h (hO 0 (Nat.succ_pos n))
    exact wf6_run ftwt flt tmt pett kt n _ h1 (fun j hj => hO (j + 1) (Nat.succ_lt_succ hj))

end

#print axioms wf6_step
#print axioms wf6_run

end JLane
