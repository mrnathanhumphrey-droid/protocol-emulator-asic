import JLane.K6Wf
/-!
# Option 2, stage S1b -- fetch order on K6's placement (`Ord6`)

BufEng's order invariant (`OrdB` / `OrderK.OrdBK`) says the head holds the lane's oldest unretired
word (fetch index `nr`) and the spare the next. On K6's placement that fails exactly in the
edge-first window: the edge word, fetched first, waits in the spare while PC+1 takes the head
(agent 1 11-24, pe_engine.v 3261-3269, 3954). Per lane, `OrdLane` is one of two shapes:
* **(A)** a valid head holds `nr`; a valid spare holds `nr` + (1 if the head is valid) -- BufEng's
  order, with the edge-first window before PC+1 lands (head empty, the edge word `nr` in the spare)
  and case C (PC+1 first into the head, the edge word after into the spare) both in it;
* **(B)** the edge-first window after PC+1 lands: both slots valid, the spare TAGGED, the head
  `nr + 1` (PC+1), the spare `nr` (the edge word).
A buffered word is the newest held (`nr + nslots`); an unkilled in-flight fetch carries the next
index (`nr + nslots` of its lane); the dispatched lane's head is `nr` (`o5`).

Kept by the new step (`ord6_step`) under `Ok6` and two premises (`OkOrd`):
* `disp` -- the dispatcher never names a lane in shape (B) (the edge-first window after PC+1
  lands: an FT-armed lane, K11 / the armed mask `winA`; discharged on the armed run by
  `K6Arm`). NOT "never a lane with a tagged spare": the ARM's own dispatch has the edge word,
  fetched at the ARM's capture, already in its spare (narrowed 11-24, S2);
* `keepT` -- **K6 at a timeout**: the kept word (index `k`) is the head if the head is valid ("at
  a timeout nothing moves: the head already holds PC+1").

`surv_of_ord` discharges `Ok6.surv` (K5's survive) from `Wf6`, `Ord6` and `keepT`: the surviving
fetch's index is `nr + nslots`, so the kept word is not also held, and the head is empty (it
would hold `k`), so a first fetch into the spare is tagged (SpareFill on K6's placement).
`inv6_step` / `inv6_run`: `Wf6` and `Ord6` together, `surv` no longer a premise.
-/
namespace JLane

/-- The lane's slots in fetch order on K6's placement: shape (A) or the edge-first window (B). -/
def OrdLane (X : EngBK) (l : Lane) : Prop :=
  ((X.x.e.headValid l = true → X.x.sq l (X.x.e.sel l) = X.x.nr l) ∧
   (X.x.e.spareValid l = true →
      X.x.sq l (!X.x.e.sel l) = X.x.nr l + bnum (X.x.e.headValid l))) ∨
  (X.x.e.headValid l = true ∧ X.x.e.spareValid l = true ∧ X.sedge l (!X.x.e.sel l) = true ∧
    X.x.sq l (X.x.e.sel l) = X.x.nr l + 1 ∧ X.x.sq l (!X.x.e.sel l) = X.x.nr l)

/-- **Fetch order on K6's placement.** -/
structure Ord6 (X : EngBK) : Prop where
  ol : ∀ l, OrdLane X l
  o3 : ∀ l, X.x.buf l = true → X.x.bsq l = X.x.nr l + nslots X.x.e l
  o4 : X.pkill = false → X.x.e.pst ≠ .scan →
    X.x.psq = X.x.nr X.x.e.pl + nslots X.x.e X.x.e.pl
  o5 : X.x.e.st ≠ .idle → X.x.sq X.x.e.cur (X.x.e.sel X.x.e.cur) = X.x.nr X.x.e.cur

theorem base_sq6 (X : EngBK) : X.base.sq = X.x.sq := by unfold EngBK.base; split <;> rfl
theorem base_bsq6 (X : EngBK) : X.base.bsq = X.x.bsq := by unfold EngBK.base; split <;> rfl
theorem base_psq6 (X : EngBK) : X.base.psq = X.x.psq := by unfold EngBK.base; split <;> rfl
theorem base_nr6 (X : EngBK) : X.base.nr = X.x.nr := by unfold EngBK.base; split <;> rfl

theorem nslots_eq (e : Engine) (l : Lane) :
    nslots e l = bnum (e.headValid l) + bnum (e.spareValid l) := by
  unfold nslots Engine.headValid Engine.spareValid
  cases e.sel l <;> simp [bnum] <;> omega

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat)

/-- Shape (B): the edge-first window after PC+1 lands. -/
def ShapeB (X : EngBK) (l : Lane) : Prop :=
  X.x.e.headValid l = true ∧ X.x.e.spareValid l = true ∧ X.sedge l (!X.x.e.sel l) = true ∧
    X.x.sq l (X.x.e.sel l) = X.x.nr l + 1 ∧ X.x.sq l (!X.x.e.sel l) = X.x.nr l

/-- **The order invariant's premises** (see the header). -/
structure OkOrd (X : EngBK) : Prop where
  disp  : ∀ w, win X.x.e = some w → ¬ShapeB X w
  keepT : ∀ l, fl l = true → tm l = true → X.x.e.headValid l = true →
    X.x.sq l (X.x.e.sel l) = k l

/-! ### The step's indices -/

theorem z_sq (X : EngBK) (l : Lane) (s : Slot) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.sq l s =
      (if fl l = true ∧ s = keepSlot X.base l (k l) then nrB P X.base l
       else if (X.capS l s || (capTo X.base l s && !X.capR l s)) = true then X.base.psq
       else if (X.ldS l s || (loadToR X.base l s && !X.ldR l s)) = true then X.base.bsq l
       else X.base.sq l s) := rfl

theorem z_nr (X : EngBK) : (stepBK6 P win usb sreq ftw fl tm pet k X).x.nr = nrB P X.base := rfl

theorem z_bsq (X : EngBK) (l : Lane) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.bsq l =
      (if (decide (l = X.x.e.pl) && X.tcB) = true then X.base.psq
       else if capBuf X.base l = true then X.base.psq else X.base.bsq l) := rfl

theorem z_psq (X : EngBK) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.psq =
      (if X.survK fl tm k = true then nrB P X.base X.x.e.pl else psqB P usb sreq X.base) := rfl

theorem nrB_val (X : EngBK) (l : Lane) :
    nrB P X.base l = X.x.nr l + (if RetL P X.x l then 1 else 0) := by
  unfold nrB
  rw [base_e, base_nr6]
  by_cases h : RetL P X.x l
  · have h' : X.x.e.st = .wb ∧ l = X.x.e.cur ∧ P.ret X.x.e.now X.x.e.cur = true := h
    rw [if_pos h', if_pos h]
  · have h' : ¬(X.x.e.st = .wb ∧ l = X.x.e.cur ∧ P.ret X.x.e.now X.x.e.cur = true) := h
    rw [if_neg h', if_neg h]; rfl

end

/-! ### At most one fill per lane per cycle -/

theorem capTo_unique (x : EngB) (l : Lane) (s1 s2 : Slot) (h1 : capTo x l s1 = true)
    (h2 : capTo x l s2 = true) : s1 = s2 := by
  cases hpb : x.pb
  · rw [capTo_first x l s1 h1 hpb, capTo_first x l s2 h2 hpb]
  · have a := capTo_second x l s1 h1 hpb
    have b := capTo_second x l s2 h2 hpb
    rw [a] at b; cases b; rfl

theorem loadToR_unique (x : EngB) (l : Lane) (s1 s2 : Slot) (h1 : loadToR x l s1 = true)
    (h2 : loadToR x l s2 = true) : s1 = s2 := by
  unfold loadToR at h1 h2
  simp only [Bool.and_eq_true] at h1 h2
  cases hv : x.e.headValid l
  · rw [hv] at h1 h2
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2
    rw [h1.2, h2.2]
  · rw [hv] at h1 h2
    simp only [↓reduceIte, decide_eq_true_eq] at h1 h2
    rw [h1.2, h2.2]

theorem not_slot_eq_neg (s : Slot) : s ≠ !s := by cases s <;> decide

/-- A capture lane's buffer is empty (`Wf6.fnb`), so a lane is filled by a capture or by a buffer
load, never both; and by at most one of each. -/
theorem fill_one (X : EngBK) (hW : Wf6 X) (l : Lane) (s : Slot) (h1 : X.fill6 l s = true)
    (h2 : X.fill6 l (!s) = true) : False := by
  -- the sources
  have cap_src : ∀ t, (capTo X.base l t || X.capS l t) = true →
      X.x.e.pst = .cap ∧ l = X.x.e.pl := by
    intro t h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · have := capTo_cap X.base l t h; rw [base_e] at this; exact this
    · unfold EngBK.capS EngBK.tcS at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.2.1.1.1.1, h.1.1⟩
  have ld_src : ∀ t, (loadToR X.base l t || X.ldS l t) = true → X.x.buf l = true := by
    intro t h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · unfold loadToR at h; simp only [Bool.and_eq_true] at h; rw [base_buf] at h; exact h.1.1
    · unfold EngBK.ldS EngBK.tlS at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.2
  have excl : ∀ t u, (capTo X.base l t || X.capS l t) = true →
      (loadToR X.base l u || X.ldS l u) = true → False := by
    intro t u hc hl
    obtain ⟨hp, hlp⟩ := cap_src t hc
    have := hW.fnb (by rw [hp]; decide)
    rw [← hlp, ld_src u hl] at this
    cases this
  unfold EngBK.fill6 at h1 h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
  -- capS / capR / ldS / ldR name their slot
  have capS_slot : ∀ t, X.capS l t = true → t = !X.x.e.sel l ∧ X.tcS = true := by
    intro t h; unfold EngBK.capS at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by rw [h.2, h.1.1], h.1.2⟩
  have ldS_slot : ∀ t, X.ldS l t = true → t = !X.x.e.sel l ∧ X.tlS l = true := by
    intro t h; unfold EngBK.ldS at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.2, h.1⟩
  have capR_of : ∀ t, l = X.x.e.pl → t = X.x.e.sel l → X.tcS = true → X.capR l t = true := by
    intro t hl ht hs; unfold EngBK.capR; simp [hl.symm, ht, hs]
  have ldR_of : ∀ t, t = X.x.e.sel l → X.tlS l = true → X.ldR l t = true := by
    intro t ht hs; unfold EngBK.ldR; simp [ht, hs]
  rcases h1 with ((⟨c1, r1⟩ | c1) | ⟨d1, e1⟩) | d1 <;>
    rcases h2 with ((⟨c2, r2⟩ | c2) | ⟨d2, e2⟩) | d2
  -- capture / capture
  · exact not_slot_eq_neg s (capTo_unique _ _ _ _ c1 c2)
  · obtain ⟨hs2, ht⟩ := capS_slot _ c2
    have hs : s = X.x.e.sel l := by
      have := congrArg (fun b => !b) hs2; simpa using this
    have := capR_of s (cap_src s (by simp [c1])).2 hs ht
    rw [this] at r1; cases r1
  · exact excl s (!s) (by simp [c1]) (by simp [d2])
  · exact excl s (!s) (by simp [c1]) (by simp [d2])
  · obtain ⟨hs1, ht⟩ := capS_slot _ c1
    have := capR_of (!s) (cap_src (!s) (by simp [c2])).2 (by rw [hs1]; simp) ht
    rw [this] at r2; cases r2
  · obtain ⟨hs1, -⟩ := capS_slot _ c1
    obtain ⟨hs2, -⟩ := capS_slot _ c2
    rw [← hs2] at hs1
    exact not_slot_eq_neg s hs1
  · exact excl s (!s) (by simp [c1]) (by simp [d2])
  · exact excl s (!s) (by simp [c1]) (by simp [d2])
  -- load / *
  · exact excl (!s) s (by simp [c2]) (by simp [d1])
  · exact excl (!s) s (by simp [c2]) (by simp [d1])
  · exact not_slot_eq_neg s (loadToR_unique _ _ _ _ d1 d2)
  · obtain ⟨hs2, ht⟩ := ldS_slot _ d2
    have hs : s = X.x.e.sel l := by
      have := congrArg (fun b => !b) hs2; simpa using this
    have := ldR_of s hs ht
    rw [this] at e1; cases e1
  · exact excl (!s) s (by simp [c2]) (by simp [d1])
  · exact excl (!s) s (by simp [c2]) (by simp [d1])
  · obtain ⟨hs1, ht⟩ := ldS_slot _ d1
    have := ldR_of (!s) (by rw [hs1]; simp) ht
    rw [this] at e2; cases e2
  · obtain ⟨hs1, -⟩ := ldS_slot _ d1
    obtain ⟨hs2, -⟩ := ldS_slot _ d2
    rw [← hs2] at hs1
    exact not_slot_eq_neg s hs1


section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat)

/-! ### Slot values after the cycle -/

/-- A slot valid before and after the cycle keeps its index. -/
theorem zsq_keep (X : EngBK) (hW : Wf6 X) (l : Lane) (s : Slot) (hfl : fl l = false)
    (h : X.x.e.actv l s = true) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.sq l s = X.x.sq l s := by
  have hnf : X.fill6 l s = false := by
    cases hf : X.fill6 l s
    · rfl
    · have := fill6_empty X hW l s hf
      rw [base_e, h] at this; cases this
  rw [fill6_AB] at hnf
  simp only [Bool.or_eq_false_iff] at hnf
  rw [z_sq, if_neg (by rw [hfl]; simp), if_neg (by simp [hnf]),
    if_neg (by simp [hnf]), base_sq6]

/-- ... and its tag. -/
theorem zsedge_keep (X : EngBK) (hW : Wf6 X) (l : Lane) (s : Slot) (hfl : fl l = false)
    (hz : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l s = true)
    (h : X.x.e.actv l s = true) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).sedge l s = X.sedge l s := by
  have hnf : X.fill6 l s = false := by
    cases hf : X.fill6 l s
    · rfl
    · have := fill6_empty X hW l s hf
      rw [base_e, h] at this; cases this
  rw [fill6_AB] at hnf
  simp only [Bool.or_eq_false_iff] at hnf
  rw [z_sedge P win usb sreq ftw fl tm pet k X l s hfl hz, if_neg (by simp [hnf]),
    if_neg (by simp [hnf])]

/-- **A slot filled this cycle holds the lane's next index** (`nr + nslots` before the cycle): a
capture carries the in-flight index (`o4`, unkilled), a load the buffer's (`o3`). -/
theorem zsq_fill (X : EngBK) (hW : Wf6 X) (hR : Ord6 X) (l : Lane) (s : Slot)
    (hfl : fl l = false)
    (hz : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l s = true)
    (h0 : X.x.e.actv l s = false) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.sq l s = X.x.nr l + nslots X.x.e l := by
  have hfi : X.fill6 l s = true := by
    rcases zact_new P win usb sreq ftw fl tm pet k X l s hfl hz with h | h
    · exact h
    · rw [h0] at h; cases h
  rw [z_sq, if_neg (by rw [hfl]; simp)]
  split
  · rename_i hA
    rw [base_psq6]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hA
    have hcap : X.x.e.pst = .cap ∧ l = X.x.e.pl ∧ X.pkill = false := by
      rcases hA with hA | ⟨hc, -⟩
      · unfold EngBK.capS EngBK.tcS at hA
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hA
        exact ⟨hA.1.2.1.1.1.1, hA.1.1, hA.1.2.1.1.2⟩
      · obtain ⟨hp, hlp⟩ := capTo_cap X.base l s hc
        rw [base_e] at hp hlp
        refine ⟨hp, hlp, ?_⟩
        cases hk : X.pkill
        · rfl
        · exfalso
          rw [z_actv, hfl] at hz
          simp only [Bool.false_eq_true, ↓reduceIte] at hz
          rw [if_pos (by
            unfold EngBK.kc
            rw [hp, hk, hc, base_e, ← hlp]
            simp)] at hz
          cases hz
    obtain ⟨hp, hlp, hk⟩ := hcap
    rw [hR.o4 hk (by rw [hp]; decide), ← hlp]
  · split
    · rename_i _ hB
      rw [base_bsq6]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hB
      have hb : X.x.buf l = true := by
        rcases hB with hB | ⟨hB, -⟩
        · unfold EngBK.ldS EngBK.tlS at hB
          simp only [Bool.and_eq_true] at hB
          exact hB.1.1.1.2
        · unfold loadToR at hB
          simp only [Bool.and_eq_true] at hB
          rw [base_buf] at hB
          exact hB.1.1
      exact hR.o3 l hb
    · rename_i hA hB
      exfalso
      rw [fill6_AB] at hfi
      simp only [Bool.not_eq_true] at hA hB
      rw [hA, hB] at hfi; cases hfi

/-- With no fill for the lane this cycle, its slots change only by its retirement. -/
theorem zact_nofill (X : EngBK) (hW : Wf6 X) (l : Lane) (hfl : fl l = false)
    (hnf : ∀ s, X.fill6 l s = false) (s : Slot) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l s =
      (if X.x.e.st = .wb ∧ l = X.x.e.cur ∧ s = X.x.e.sel X.x.e.cur ∧
          P.ret X.x.e.now X.x.e.cur = true then false else X.x.e.actv l s) := by
  have hk : (X.kc && decide (l = X.base.e.pl) && capTo X.base l s) = false := by
    cases hc : capTo X.base l s
    · simp
    · have h1 := hnf s
      unfold EngBK.fill6 at h1
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h1
      have hR : X.capR l s = true := by
        rcases h1.1.1.1 with h | h
        · rw [hc] at h; cases h
        · simpa using h
      unfold EngBK.capR at hR
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hR
      have hnk : X.pkill = false := by
        rcases hR.1.2 with h | h
        · unfold EngBK.tcS at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          exact h.1.1.2
        · unfold EngBK.tcB at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          exact h.1.1.2
      unfold EngBK.kc; rw [hnk]; simp
  rw [z_actv, hfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by rw [hk]; simp), hnf s]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [base_e]

theorem zcount_nofill (X : EngBK) (hW : Wf6 X) (l : Lane) (hfl : fl l = false)
    (hnf : ∀ s, X.fill6 l s = false) :
    nslots (stepBK6 P win usb sreq ftw fl tm pet k X).x.e l + nrB P X.base l
      = nslots X.x.e l + X.x.nr l := by
  have hz := zact_nofill P win usb sreq ftw fl tm pet k X hW l hfl hnf
  unfold nslots
  rw [hz false, hz true, nrB_val]
  by_cases hR : RetL P X.x l
  · obtain ⟨hst, hcur, hret⟩ := hR
    have hv : X.x.e.actv l (X.x.e.sel l) = true := by
      have := hW.disp (by rw [hst]; decide); rw [← hcur] at this; exact this
    rw [if_pos (show RetL P X.x l from ⟨hst, hcur, hret⟩)]
    rw [← hcur] at hret ⊢
    cases hS : X.x.e.sel l
    · rw [hS] at hv
      simp [hst, hret, hv, bnum]
      omega
    · rw [hS] at hv
      simp [hst, hret, hv, bnum]
      omega
  · rw [if_neg hR]
    have h1 : ∀ s, ¬(X.x.e.st = .wb ∧ l = X.x.e.cur ∧ s = X.x.e.sel X.x.e.cur ∧
        P.ret X.x.e.now X.x.e.cur = true) := fun _ h => hR ⟨h.1, h.2.1, h.2.2.2⟩
    rw [if_neg (h1 false), if_neg (h1 true)]
    rfl

/-! ### The lane's shape after the cycle -/

theorem retslot (X : EngBK) (l : Lane) (s : Slot) (hR : RetL P X.x l) (hs : s = X.x.e.sel l) :
    X.x.e.st = .wb ∧ l = X.x.e.cur ∧ s = X.x.e.sel X.x.e.cur ∧
      P.ret X.x.e.now X.x.e.cur = true :=
  ⟨hR.1, hR.2.1, by rw [hs, ← hR.2.1], hR.2.2⟩

theorem not_retslot_neg (X : EngBK) (l : Lane) (hR : RetL P X.x l) :
    ¬(X.x.e.st = .wb ∧ l = X.x.e.cur ∧ (!X.x.e.sel l) = X.x.e.sel X.x.e.cur ∧
      P.ret X.x.e.now X.x.e.cur = true) := by
  rintro ⟨-, hc, hs, -⟩
  rw [← hR.2.1] at hs
  exact not_slot_eq_neg _ hs.symm

/-- The retiring lane's spare after the cycle (the old spare, kept or filled) holds `nr + 1`. -/
theorem spare_at_ret (X : EngBK) (hW : Wf6 X) (hR : Ord6 X) (l : Lane) (hfl : fl l = false)
    (hRt : RetL P X.x l)
    (hz : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l (!X.x.e.sel l) = true) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.sq l (!X.x.e.sel l) = X.x.nr l + 1 := by
  have hcur : l = X.x.e.cur := hRt.2.1
  have hH : X.x.sq l (X.x.e.sel l) = X.x.nr l := by
    have := hR.o5 (by rw [hRt.1]; decide); rw [← hcur] at this; exact this
  have hv := head_ret P X hW l hRt
  cases hs : X.x.e.actv l (!X.x.e.sel l)
  · rw [zsq_fill P win usb sreq ftw fl tm pet k X hW hR l _ hfl hz hs, nslots_eq]
    unfold Engine.headValid Engine.spareValid
    rw [hv, hs]; rfl
  · rw [zsq_keep P win usb sreq ftw fl tm pet k X hW l _ hfl hs]
    rcases hR.ol l with ⟨-, h2⟩ | ⟨-, -, -, h4, -⟩
    · rw [h2 hs]
      unfold Engine.headValid; rw [hv]; rfl
    · rw [hH] at h4; omega

theorem ol_step (X : EngBK) (hW : Wf6 X) (hR : Ord6 X)
    (hO : Ok6 P win usb sreq ftw fl tm pet k X) (l : Lane) :
    OrdLane (stepBK6 P win usb sreq ftw fl tm pet k X) l := by
  unfold OrdLane Engine.headValid Engine.spareValid
  rw [z_nr]
  cases hfl : fl l
  case true =>
    left
    have hsel : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel l = keepSlot X.base l (k l) := by
      rw [z_sel, hfl]; rfl
    rw [hsel]
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · rw [z_sq, if_pos ⟨hfl, rfl⟩]
    · exfalso
      rw [z_actv, hfl] at h
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      exact not_slot_eq_neg _ h.2.symm
  case false =>
    rw [nrB_val]
    rcases zsel_cases P win usb sreq ftw fl tm pet k X hO l hfl with
      ⟨-, hRt, hs⟩ | ⟨-, hRt, hs⟩ | ⟨-, hRt, hs⟩
    · -- the no-swap writeback: the head freed, the spare holds nr + 1
      left
      rw [hs, if_pos hRt]
      have hh : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l (X.x.e.sel l) = false :=
        zact_ret P win usb sreq ftw fl tm pet k X l _ hfl (retslot P X l _ hRt rfl)
      refine ⟨(fun h => by rw [hh] at h; cases h), fun h => ?_⟩
      rw [spare_at_ret P win usb sreq ftw fl tm pet k X hW hR l hfl hRt h, hh]
      rfl
    · -- the swapping writeback: the old spare is the head, nr + 1
      left
      rw [hs, if_pos hRt, Bool.not_not]
      have hh : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l (X.x.e.sel l) = false :=
        zact_ret P win usb sreq ftw fl tm pet k X l _ hfl (retslot P X l _ hRt rfl)
      refine ⟨fun h => ?_, (fun h => by rw [hh] at h; cases h)⟩
      exact spare_at_ret P win usb sreq ftw fl tm pet k X hW hR l hfl hRt h
    · -- no retirement: fills only
      rw [hs, if_neg hRt, Nat.add_zero]
      have hnr : ∀ s, ¬(X.x.e.st = .wb ∧ l = X.x.e.cur ∧ s = X.x.e.sel X.x.e.cur ∧
          P.ret X.x.e.now X.x.e.cur = true) := fun _ h => hRt ⟨h.1, h.2.1, h.2.2.2⟩
      have kp := fun s (h : X.x.e.actv l s = true) =>
        zact_old P win usb sreq ftw fl tm pet k X hW l s hfl (hnr s) h
      have kv := fun s (h : X.x.e.actv l s = true) =>
        zsq_keep P win usb sreq ftw fl tm pet k X hW l s hfl h
      have fv := fun s hz (h0 : X.x.e.actv l s = false) =>
        zsq_fill P win usb sreq ftw fl tm pet k X hW hR l s hfl hz h0
      have src := fun s hz => zact_new P win usb sreq ftw fl tm pet k X l s hfl hz
      rcases hR.ol l with ⟨hA1, hA2⟩ | ⟨hB1, hB2, hB3, hB4, hB5⟩
      · cases hh : X.x.e.actv l (X.x.e.sel l)
        · -- the head empty
          cases hsp : X.x.e.actv l (!X.x.e.sel l)
          · -- both empty: at most one fill, holding nr
            have hns : nslots X.x.e l = 0 := by
              rw [nslots_eq]; unfold Engine.headValid Engine.spareValid; rw [hh, hsp]; rfl
            left
            refine ⟨(fun h => by rw [fv _ h hh, hns, Nat.add_zero]), fun h => ?_⟩
            cases h2 : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l (X.x.e.sel l)
            · rw [fv _ h hsp, hns]; rfl
            · exfalso
              have a := src _ h2
              have b := src _ h
              rw [hh] at a; rw [hsp] at b
              simp only [Bool.false_eq_true, or_false] at a b
              exact fill_one X hW l _ a b
          · -- the edge word (nr) in the spare: PC+1 landing makes shape (B)
            have hSp : X.x.sq l (!X.x.e.sel l) = X.x.nr l := by
              have := hA2 hsp; unfold Engine.headValid at this; rw [hh] at this; simpa using this
            have hz2 := kp _ hsp
            cases h2 : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l (X.x.e.sel l)
            · left
              refine ⟨(fun h => by cases h), fun _ => ?_⟩
              rw [kv _ hsp, hSp]; rfl
            · right
              have hns : nslots X.x.e l = 1 := by
                rw [nslots_eq]; unfold Engine.headValid Engine.spareValid; rw [hh, hsp]; rfl
              refine ⟨rfl, hz2, ?_, by rw [fv _ h2 hh, hns], by rw [kv _ hsp, hSp]⟩
              rw [zsedge_keep P win usb sreq ftw fl tm pet k X hW l _ hfl hz2 hsp]
              exact hW.hf l hh hsp
        · -- the head valid (nr): kept; a spare kept or filled holds nr + 1
          have hH : X.x.sq l (X.x.e.sel l) = X.x.nr l := hA1 hh
          left
          refine ⟨(fun _ => by rw [kv _ hh, hH]), fun h => ?_⟩
          rw [kp _ hh]
          cases hsp : X.x.e.actv l (!X.x.e.sel l)
          · rw [fv _ h hsp, nslots_eq]
            unfold Engine.headValid Engine.spareValid; rw [hh, hsp]; rfl
          · rw [kv _ hsp, hA2 hsp]
            unfold Engine.headValid; rw [hh]
      · -- shape (B): both valid, nothing moves
        right
        refine ⟨kp _ hB1, kp _ hB2, ?_, by rw [kv _ hB1, hB4], by rw [kv _ hB2, hB5]⟩
        rw [zsedge_keep P win usb sreq ftw fl tm pet k X hW l _ hfl (kp _ hB2) hB2]
        exact hB3

end


section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat)

/-! ### No fill for a lane whose buffer is written or kept -/

theorem capTo_lane (X : EngBK) (l : Lane) (s : Slot) (h : capTo X.base l s = true) :
    X.x.e.pst = .cap ∧ l = X.x.e.pl := by
  have := capTo_cap X.base l s h; rw [base_e] at this; exact this

theorem capS_lane (X : EngBK) (l : Lane) (s : Slot) (h : X.capS l s = true) :
    X.x.e.pst = .cap ∧ l = X.x.e.pl ∧ X.tcS = true := by
  unfold EngBK.capS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1.1, h.1.2⟩
  have := h.1.2
  unfold EngBK.tcS at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1

/-- A capture into the buffer (both slots full, or rule 1's tagged capture behind a full spare)
fills no slot. -/
theorem nofill_bufcap (X : EngBK) (hW : Wf6 X) (l : Lane)
    (hc : (capBuf X.base l || (decide (l = X.x.e.pl) && X.tcB)) = true) (s : Slot) :
    X.fill6 l s = false := by
  have hpl : X.x.e.pst = .cap ∧ l = X.x.e.pl := by
    rcases (Bool.or_eq_true _ _).mp hc with h | h
    · have := capBuf_spec X.base l h; rw [base_e] at this; exact ⟨this.1, this.2.1⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      unfold EngBK.tcB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.2.1.1.1.1, h.1⟩
  have hb : X.x.buf l = false := by
    have := hW.fnb (by rw [hpl.1]; decide); rw [← hpl.2] at this; exact this
  have hsv : X.x.e.spareValid l = true := by
    rcases (Bool.or_eq_true _ _).mp hc with h | h
    · have := (capSlot_none X.base.e l (capBuf_spec X.base l h).2.2.2).2
      rw [base_e] at this; exact this
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 := h.2
      unfold EngBK.tcB at h2; simp only [Bool.and_eq_true] at h2
      rw [h.1]; exact h2.2
  have hS : X.capS l s = false := by
    cases h : X.capS l s
    · rfl
    · obtain ⟨-, hl, ht⟩ := capS_lane X l s h
      unfold EngBK.tcS at ht; simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht
      rw [← hl, hsv] at ht; cases ht.2
  have hC : (capTo X.base l s && !X.capR l s) = false := by
    rcases (Bool.or_eq_true _ _).mp hc with h | h
    · obtain ⟨-, -, hpb, hcs⟩ := capBuf_spec X.base l h
      have : capTo X.base l s = false := by
        cases h' : capTo X.base l s
        · rfl
        · have := capTo_second X.base l s h' hpb; rw [hcs] at this; cases this
      rw [this]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      cases h' : capTo X.base l s
      · rfl
      · -- the capture targets the head slot (tgtHead), which rule 1 redirects (capR)
        have hR : X.capR l s = true := by
          have ht := h.2
          unfold EngBK.tcB at ht; simp only [Bool.and_eq_true] at ht
          have htg := ht.1.2
          have hnk := ht.1.1.2
          simp only [Bool.not_eq_true'] at hnk
          unfold EngBK.tgtHead at htg
          have hbase := base_nokill X hnk
          have hss : s = X.x.e.sel l := by
            rw [hbase] at h'
            cases hpb : X.x.pb
            · rw [hpb] at htg; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at htg
              rw [capTo_first X.x l s h' hpb, htg, ← h.1]
            · rw [hpb] at htg; simp only [↓reduceIte, Bool.not_eq_true'] at htg
              have := capTo_second X.x l s h' hpb
              rw [← h.1] at htg
              unfold capSlot at this; rw [htg] at this; simp at this; exact this.symm
          unfold EngBK.capR; simp [h.1, h.2, hss]
        rw [hR]; rfl
  have hL : loadToR X.base l s = false := by unfold loadToR; rw [base_buf, hb]; simp
  have hD : X.ldS l s = false := by unfold EngBK.ldS EngBK.tlS; simp [hb]
  rw [fill6_AB, hS, hC, hL, hD]; rfl

/-- A buffered word kept through the cycle: no slot of its lane is filled (it is no capture's
lane, and it loads nowhere or is held off the head by rule 1). -/
theorem nofill_kept (X : EngBK) (hW : Wf6 X) (l : Lane) (hb : X.x.buf l = true)
    (hk : ¬((loadToR X.base l true || loadToR X.base l false) && !X.tlH l) = true) (s : Slot) :
    X.fill6 l s = false := by
  have hnc : ¬(X.x.e.pst = .cap ∧ l = X.x.e.pl) := by
    rintro ⟨hp, hl⟩
    have := hW.fnb (by rw [hp]; decide); rw [← hl, hb] at this; cases this
  have hC : capTo X.base l s = false := by
    cases h : capTo X.base l s
    · rfl
    · exact absurd (capTo_lane X l s h) hnc
  have hS : X.capS l s = false := by
    cases h : X.capS l s
    · rfl
    · exact absurd ⟨(capS_lane X l s h).1, (capS_lane X l s h).2.1⟩ hnc
  have hdS : X.ldS l s = false := by
    cases h : X.ldS l s
    · rfl
    · exfalso
      apply hk
      unfold EngBK.ldS EngBK.tlS at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have hlt : loadToR X.base l (X.x.e.sel l) = true := by
        have hhv : X.x.e.headValid l = false := h.1.1.2
        have ha : X.x.e.actv l (X.x.e.sel l) = false := hhv
        unfold loadToR
        rw [base_e, base_buf, hb, hhv, ha]
        simp
      have ht : X.tlH l = false := by
        unfold EngBK.tlH; simp [h.1.2]
      rw [ht]
      cases hq : X.x.e.sel l <;> rw [hq] at hlt <;> simp [hlt]
  have hL : (loadToR X.base l s && !X.ldR l s) = false := by
    cases h : loadToR X.base l s
    · rfl
    · by_cases hH : X.tlH l = true
      · -- held off the head: the load would target the head (head empty), which ldR blocks
        have hhv : X.x.e.headValid l = false := by
          unfold EngBK.tlH at hH; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hH
          exact hH.1.2
        have hss : s = X.x.e.sel l := by
          unfold loadToR at h; rw [base_e, hhv] at h
          simp at h; exact h.2
        unfold EngBK.ldR; simp [hH, hss]
      · exfalso
        apply hk
        simp only [Bool.not_eq_true] at hH
        rw [hH]
        cases s <;> simp [h]
  rw [fill6_AB, hS, hC, hdS, hL]; rfl

/-! ### The buffer, the flight, the dispatched head -/

theorem o3_step (X : EngBK) (hW : Wf6 X) (hR : Ord6 X) (l : Lane)
    (hb : (stepBK6 P win usb sreq ftw fl tm pet k X).x.buf l = true) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.bsq l
      = (stepBK6 P win usb sreq ftw fl tm pet k X).x.nr l
        + nslots (stepBK6 P win usb sreq ftw fl tm pet k X).x.e l := by
  cases hfl : fl l
  case true => rw [z_buf, hfl] at hb; cases hb
  case false =>
    have hc := zcount_nofill P win usb sreq ftw fl tm pet k X hW l hfl
    rw [z_nr]
    rw [z_buf, hfl] at hb
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    split at hb
    · cases hb
    · rename_i hkc
      split at hb
      · rename_i hC
        have hnf := nofill_bufcap X hW l hC
        have hpl : X.x.e.pst = .cap ∧ l = X.x.e.pl := by
          rcases (Bool.or_eq_true _ _).mp hC with h | h
          · have := capBuf_spec X.base l h; rw [base_e] at this; exact ⟨this.1, this.2.1⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            unfold EngBK.tcB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact ⟨h.2.1.1.1.1, h.1⟩
        have hk : X.pkill = false := by
          cases h : X.pkill
          · rfl
          · exfalso; apply hkc; unfold EngBK.kc; rw [hpl.1, h, base_e, ← hpl.2]; simp
        have hv : (stepBK6 P win usb sreq ftw fl tm pet k X).x.bsq l = X.x.psq := by
          rw [z_bsq]; split
          · rw [base_psq6]
          · split
            · rw [base_psq6]
            · exfalso
              rename_i h1 h2
              rcases (Bool.or_eq_true _ _).mp hC with h | h
              · exact h2 h
              · exact h1 h
        rw [hv, hR.o4 hk (by rw [hpl.1]; decide), ← hpl.2]
        have := hc hnf; omega
      · rename_i hC
        split at hb
        · cases hb
        · rename_i hld
          rw [base_buf] at hb
          have hnf := nofill_kept X hW l hb hld
          have hv : (stepBK6 P win usb sreq ftw fl tm pet k X).x.bsq l = X.x.bsq l := by
            rw [z_bsq]
            simp only [Bool.or_eq_true, not_or] at hC
            rw [if_neg hC.2, if_neg hC.1, base_bsq6]
          rw [hv, hR.o3 l hb]
          have := hc hnf; omega

/-- From the scan the port either stays or issues (P_REQ). -/
theorem scan_req (x : EngB) (hp : x.e.pst = .scan) (hne : (portNextB P usb sreq x).pst ≠ .scan) :
    (portNextB P usb sreq x).pst = .req := by
  have hM : (portNextM P x).pst ≠ .scan → (portNextM P x).pst = .req := by
    intro h
    cases hb : br1 P x.e with
    | some w => rw [portNextM_br1 P x hp hb]
    | none =>
      by_cases hc : (P.live x.e.prr && x.wantM x.e.prr) = true
      · rw [portNextM_br2 P x hp hb hc]
      · rw [portNextM_skip P x hp hb hc] at h; exact absurd rfl h
  cases hu : usbFirst P usb x.e with
  | true => rw [(portNextB_usb P usb sreq x hp hu).1] at hne ⊢; exact hM hne
  | false =>
    cases hs : sreq x with
    | none => rw [(portNextB_none P usb sreq x hp hu hs).1] at hne ⊢; exact hM hne
    | some w => rw [(portNextB_slot P usb sreq x hp hu hs).1]

theorem o4_step (X : EngBK) (hW : Wf6 X) (hR : Ord6 X)
    (hO : Ok6 P win usb sreq ftw fl tm pet k X)
    (hk0 : (stepBK6 P win usb sreq ftw fl tm pet k X).pkill = false)
    (hne : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pst ≠ .scan) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.psq
      = (stepBK6 P win usb sreq ftw fl tm pet k X).x.nr
          (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pl
        + nslots (stepBK6 P win usb sreq ftw fl tm pet k X).x.e
          (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pl := by
  rw [z_pst] at hne
  rw [z_psq, z_nr, z_pl]
  cases hp : X.x.e.pst with
  | cap => exact absurd (cap_scan6 P usb sreq X hp) hne
  | scan =>
    have hi := issue6 P win usb sreq ftw fl tm pet k X hO hp hne
    have hfl : fl (portNextB P usb sreq X.base).pl = false := by
      cases h : fl (portNextB P usb sreq X.base).pl
      · rfl
      · exact absurd rfl (hO.flok.2 _ h hp hne)
    have hsv : X.survK fl tm k = false := by unfold EngBK.survK; simp [hp]
    rw [if_neg (by rw [hsv]; decide)]
    have hq : psqB P usb sreq X.base = X.x.nr (portNextB P usb sreq X.base).pl
        + nslots X.x.e (portNextB P usb sreq X.base).pl := by
      unfold psqB
      rw [if_pos ⟨by rw [base_e]; exact hp, scan_req P usb sreq X.base (by rw [base_e]; exact hp) hne⟩]
      unfold EngB.held
      rw [base_nr6, base_e, base_buf, hi.1]; rfl
    rw [hq]
    have := zcount_nofill P win usb sreq ftw fl tm pet k X hW _ hfl
      (fun s => fill6_off X _ s (by rw [hp]; decide) hi.1)
    omega
  | req | wait =>
    have hns : X.x.e.pst ≠ .scan := by rw [hp]; decide
    have hc : X.x.e.pst ≠ .cap := by rw [hp]; decide
    obtain ⟨hl, -, -⟩ := keep_ne P usb sreq X hns
    obtain ⟨hk, hsv⟩ := nokill_src P win usb sreq ftw fl tm pet k X hk0 hc
    rw [hl]
    cases hfl : fl X.x.e.pl
    · have hs : X.survK fl tm k = false := by unfold EngBK.survK; simp [hfl]
      rw [if_neg (by rw [hs]; decide)]
      have hq : psqB P usb sreq X.base = X.x.psq := by
        unfold psqB; rw [if_neg (by rw [base_e]; exact fun h => hns h.1), base_psq6]
      rw [hq, hR.o4 hk hns]
      have := zcount_nofill P win usb sreq ftw fl tm pet k X hW _ hfl
        (fun s => fill6_off X _ s hc (hW.fnb hns))
      omega
    · obtain ⟨htm, hpsq⟩ := hsv hfl (by rw [hp]; simp)
      have hs : X.survK fl tm k = true := by unfold EngBK.survK; simp [hfl, hp, htm, hpsq]
      rw [if_pos hs]
      have he := (hO.surv _ hfl htm rfl (by rw [hp]; simp) hpsq hk).1
      have h0 : nslots (stepBK6 P win usb sreq ftw fl tm pet k X).x.e X.x.e.pl = 0 := by
        unfold nslots
        rw [z_actv, z_actv, hfl]
        simp [he, bnum]
      rw [h0]; rfl

theorem o5_step (X : EngBK) (hW : Wf6 X) (hR : Ord6 X)
    (hO : Ok6 P win usb sreq ftw fl tm pet k X) (hD : OkOrd win fl tm k X)
    (hne : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.st ≠ .idle) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.sq
        (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.cur
        ((stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel
          (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.cur)
      = (stepBK6 P win usb sreq ftw fl tm pet k X).x.nr
          (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.cur := by
  rw [z_st] at hne
  have hne' : (stepB P win usb sreq X.base).e.st ≠ .idle := hne
  have hfl : fl (dispNext win X.base.e).cur = false := by
    cases h : fl (dispNext win X.base.e).cur
    · rfl
    · exact absurd rfl (hO.flok.1 _ h hne')
  rw [z_cur, z_nr]
  rw [base_e] at hne hfl ⊢
  -- the dispatched lane's head was valid and held nr; no retirement this cycle
  have key : ∀ w, X.x.e.st ≠ .wb → fl w = false → X.x.e.headValid w = true →
      X.x.sq w (X.x.e.sel w) = X.x.nr w →
      (stepBK6 P win usb sreq ftw fl tm pet k X).x.sq w
        ((stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel w) = nrB P X.base w := by
    intro w hw hf hv hH
    rw [zsel_nowb P win usb sreq ftw fl tm pet k X hO w hf hw,
      zsq_keep P win usb sreq ftw fl tm pet k X hW w _ hf hv, hH, nrB_val,
      if_neg (fun h => hw h.1)]
    rfl
  cases hs : X.x.e.st with
  | wb =>
    have : (dispNext win X.x.e).st = .idle := by simp [dispNext, hs]
    exact absurd this hne
  | drive =>
    have hd : (dispNext win X.x.e).cur = X.x.e.cur := by simp [dispNext, hs]
    rw [hd] at hfl ⊢
    exact key _ (by rw [hs]; decide) hfl (hW.disp (by rw [hs]; decide)) (hR.o5 (by rw [hs]; decide))
  | idle =>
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
        intro _ hf
        dsimp only at hf ⊢
        have hH : X.x.sq w (X.x.e.sel w) = X.x.nr w := by
          rcases hR.ol w with ⟨h1, -⟩ | hB
          · exact h1 hv
          · exact absurd hB (hD.disp w hwin)
        exact key w (by rw [hs]; decide) hf hv hH
      · rw [if_neg hv]
        intro h
        exact (h (by simp)).elim

/-- **Fetch order on K6's placement survives a cycle of the new step.** -/
theorem ord6_step (X : EngBK) (hW : Wf6 X) (hR : Ord6 X)
    (hO : Ok6 P win usb sreq ftw fl tm pet k X) (hD : OkOrd win fl tm k X) :
    Ord6 (stepBK6 P win usb sreq ftw fl tm pet k X) where
  ol := ol_step P win usb sreq ftw fl tm pet k X hW hR hO
  o3 := o3_step P win usb sreq ftw fl tm pet k X hW hR
  o4 := o4_step P win usb sreq ftw fl tm pet k X hW hR hO
  o5 := o5_step P win usb sreq ftw fl tm pet k X hW hR hO hD

end

/-! ### K5's survive, discharged -/

/-- A valid slot's index is below the lane's next index `nr + nslots`. -/
theorem slot_ne_next (X : EngBK) (hR : Ord6 X) (l : Lane) (s : Slot)
    (ha : X.x.e.actv l s = true) : X.x.sq l s ≠ X.x.nr l + nslots X.x.e l := by
  rw [nslots_eq]
  unfold Engine.headValid Engine.spareValid
  have hsel : s = X.x.e.sel l ∨ s = !X.x.e.sel l := by
    cases s <;> cases X.x.e.sel l <;> decide
  rcases hR.ol l with ⟨h1, h2⟩ | ⟨b1, b2, -, b4, b5⟩
  · unfold Engine.headValid at h1 h2
    unfold Engine.spareValid at h2
    rcases hsel with rfl | rfl
    · rw [h1 ha, ha]
      cases X.x.e.actv l (!X.x.e.sel l) <;>
        simp only [bnum, Bool.false_eq_true, ↓reduceIte] <;> omega
    · rw [h2 ha, ha]
      cases X.x.e.actv l (X.x.e.sel l) <;>
        simp only [bnum, Bool.false_eq_true, ↓reduceIte] <;> omega
  · unfold Engine.headValid at b1
    unfold Engine.spareValid at b2
    rw [b1, b2]
    simp only [bnum, ↓reduceIte]
    rcases hsel with rfl | rfl
    · rw [b4]; omega
    · rw [b5]; omega

/-- **`Ok6.surv` from the order** (S1b): at K5's survive the kept word, in flight, is not also
held, and its fetch lands in the head or is tagged -- given K6's timeout keep (`keepT`). -/
theorem surv_of_ord (fl tm : Lane → Bool) (k : Lane → Nat) (X : EngBK) (hW : Wf6 X) (hR : Ord6 X)
    (hK : ∀ l, fl l = true → tm l = true → X.x.e.headValid l = true →
      X.x.sq l (X.x.e.sel l) = k l) :
    ∀ l, fl l = true → tm l = true → X.x.e.pl = l →
      (X.x.e.pst = .req ∨ X.x.e.pst = .wait) → X.x.psq = k l → X.pkill = false →
      X.base.hasEdge l (k l) = false ∧
        (X.x.pb = true ∨ X.x.e.pslot = X.x.e.sel l ∨ X.pedge = true) := by
  intro l hf ht hl hrw hpsq hk
  have hns : X.x.e.pst ≠ .scan := by rcases hrw with h | h <;> rw [h] <;> decide
  have hnc : X.x.e.pst ≠ .cap := by rcases hrw with h | h <;> rw [h] <;> decide
  have h4 := hR.o4 hk hns
  rw [hl] at h4
  have hkv : k l = X.x.nr l + nslots X.x.e l := by rw [← hpsq, h4]
  refine ⟨?_, ?_⟩
  · have hin : ∀ s, X.base.inSlot l (k l) s = false := by
      intro s
      unfold EngB.inSlot
      rw [base_e, base_sq6]
      cases ha : X.x.e.actv l s
      · rfl
      · simp only [Bool.true_and, decide_eq_false_iff_not]
        rw [hkv]; exact slot_ne_next X hR l s ha
    have hbf : X.base.inBuf l (k l) = false := by
      unfold EngB.inBuf
      rw [base_buf]
      have := hW.fnb hns; rw [hl] at this; rw [this]; rfl
    have hcp : X.base.inCap l (k l) = false := by
      unfold EngB.inCap; rw [base_e]; simp [hnc]
    unfold EngB.hasEdge
    rw [hin, hin, hbf, hcp]; rfl
  · cases hpb : X.x.pb
    · by_cases hps : X.x.e.pslot = X.x.e.sel l
      · exact Or.inr (Or.inl hps)
      · have hb := base_nokill X hk
        rcases hW.sf (by rw [base_pst]; exact hns) (by rw [hb]; exact hpb)
            (by rw [hl]; exact hps) with h | h
        · exfalso
          rw [hl] at h
          have := hK l hf ht h
          exact slot_ne_next X hR l _ h (by rw [this, hkv])
        · exact Or.inr (Or.inr h)
    · exact Or.inl rfl

/-! ### Both invariants together, `surv` discharged -/

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat)

/-- `Ok6` without `surv` (S1b proves it). -/
structure Ok6B (X : EngBK) : Prop where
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

/-- **Well-formedness and fetch order on K6's placement, one cycle** -- K5's survive discharged. -/
theorem inv6_step (X : EngBK) (hW : Wf6 X) (hR : Ord6 X)
    (hB : Ok6B P win usb sreq ftw fl pet X) (hD : OkOrd win fl tm k X) :
    Wf6 (stepBK6 P win usb sreq ftw fl tm pet k X) ∧
      Ord6 (stepBK6 P win usb sreq ftw fl tm pet k X) := by
  have hO : Ok6 P win usb sreq ftw fl tm pet k X :=
    ⟨hB.hok, hB.hftw, hB.flok, hB.hbr1, hB.tgi, hB.scap, hB.siss,
     surv_of_ord fl tm k X hW hR hD.keepT⟩
  exact ⟨wf6_step P win usb sreq ftw fl tm pet k X hW hO,
    ord6_step P win usb sreq ftw fl tm pet k X hW hR hO hD⟩

/-- **Along a run.** -/
theorem inv6_run (ftwt flt tmt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) :
    ∀ (n : Nat) (X : EngBK), Wf6 X → Ord6 X →
      (∀ j, j < n →
        Ok6B P win usb sreq (ftwt (runBK6 P win usb sreq ftwt flt tmt pett kt j X).x.e.now)
          (flt (runBK6 P win usb sreq ftwt flt tmt pett kt j X).x.e.now)
          (pett (runBK6 P win usb sreq ftwt flt tmt pett kt j X).x.e.now)
          (runBK6 P win usb sreq ftwt flt tmt pett kt j X) ∧
        OkOrd win (flt (runBK6 P win usb sreq ftwt flt tmt pett kt j X).x.e.now)
          (tmt (runBK6 P win usb sreq ftwt flt tmt pett kt j X).x.e.now)
          (kt (runBK6 P win usb sreq ftwt flt tmt pett kt j X).x.e.now)
          (runBK6 P win usb sreq ftwt flt tmt pett kt j X)) →
      Wf6 (runBK6 P win usb sreq ftwt flt tmt pett kt n X) ∧
        Ord6 (runBK6 P win usb sreq ftwt flt tmt pett kt n X)
  | 0, _, hW, hR, _ => ⟨hW, hR⟩
  | n + 1, X, hW, hR, hO => by
    have h0 := hO 0 (Nat.succ_pos n)
    have h1 := inv6_step P win usb sreq (ftwt X.x.e.now) (flt X.x.e.now) (tmt X.x.e.now)
      (pett X.x.e.now) (kt X.x.e.now) X hW hR h0.1 h0.2
    exact inv6_run ftwt flt tmt pett kt n _ h1.1 h1.2
      (fun j hj => hO (j + 1) (Nat.succ_lt_succ hj))

end

#print axioms inv6_step
#print axioms inv6_run
#print axioms surv_of_ord

end JLane
