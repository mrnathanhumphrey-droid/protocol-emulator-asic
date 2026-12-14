import JLane.K6Tag
import JLane.K6Keep
/-!
# A lane holds at most one tagged word (item 4, 12-07)

`K6Keep` asks, at an edge, for a tagged slot word holding the kept index ("the premise asks for one,
not the only one"). Here: on the RTL's flush step `stepBKKR` -- and so on the step of record
`stepBT6`, whose slots, tags, buffer and port are `stepBKKR`'s -- a lane's tagged words number at
most one. Counted (`EngBK.tagN`): each valid tagged slot, a tagged buffered word, and a tagged,
unkilled fetch in flight for the lane.

The step never makes a second tag. A capture carries the fetch's tag into exactly one slot or the
buffer (rule 1 redirects, never duplicates); a load carries the buffer's tag into exactly one slot
and empties the buffer (or rule 1 holds it there); a retire or an overwrite only drops a tag; a
flush keeps at most one slot word, tagged only at an edge, empties the buffer, and at an edge kills
the lane's fetch in flight. The one way a tag is made is the run input `pet` at an issue, and the
premise `PetFresh` asks that a tagged issue goes to a lane that holds no tagged word after the step
(`TagProv.iss` already asks that it is not the cycle the lane is flushed).

**Measured on the chip (12-07).** Over the RTL-6 traces (58 files under `rtl6/`, 701,073 rows):
no row has a lane holding two tagged words, counting slots, buffer and the fetch in flight (33,756
lane-rows with a tagged slot, 1,412 with a tagged buffer, 3,465 with a tagged fetch in flight).
-/
namespace JLane

/-- Slot `s` of `l` holds a tagged word. -/
def EngBK.slotT (X : EngBK) (l : Lane) (s : Slot) : Bool := X.x.e.actv l s && X.sedge l s

/-- `l`'s buffer holds a tagged word. -/
def EngBK.bufT (X : EngBK) (l : Lane) : Bool := X.x.buf l && X.bedge l

/-- A tagged, unkilled fetch of `l` is in flight. -/
def EngBK.fltT (X : EngBK) (l : Lane) : Bool := X.pedge && !X.pkill && decide (X.x.e.pl = l)

/-- `l`'s tagged words at rest (slots and buffer). -/
def EngBK.restN (X : EngBK) (l : Lane) : Nat :=
  (X.slotT l true).toNat + (X.slotT l false).toNat + (X.bufT l).toNat

/-- `l`'s tagged words, the fetch in flight included. -/
def EngBK.tagN (X : EngBK) (l : Lane) : Nat := X.restN l + (X.fltT l).toNat

/-- **The invariant**: no tag on an idle port, and at most one tagged word per lane. -/
def TagU (X : EngBK) : Prop := (X.x.e.pst = .scan → X.pedge = false) ∧ ∀ l, X.tagN l ≤ 1

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (nw : Lane → Bool) (fl tm : Lane → Bool) (pet : Bool)
  (k : Lane → Nat) (X : EngBK)

local notation "𝒁" => stepBKKR P win usb sreq nw fl tm pet k X
local notation "𝒚" => rule1 P X pet (stepBR P win usb sreq nw X.base)

/-- The capture writes slot `s` of `l` (rule 1's redirect included). -/
def EngBK.capW (l : Lane) (s : Slot) : Bool := X.capS l s || (capTo X.base l s && !X.capR l s)

/-- A load writes slot `s` of `l` (rule 1's redirect included). -/
def EngBK.ldW (l : Lane) (s : Slot) : Bool := X.ldS l s || (loadToR X.base l s && !X.ldR l s)

/-- The capture writes `l`'s buffer. -/
def EngBK.capB (l : Lane) : Bool := (decide (l = X.x.e.pl) && X.tcB) || capBuf X.base l

theorem kkr_pst : (𝒁).x.e.pst = (portNextB P usb sreq X.base).pst := rfl
theorem kkr_pl : (𝒁).x.e.pl = (portNextB P usb sreq X.base).pl := rfl

theorem kkr_pedge : (𝒁).pedge = (if X.x.e.pst = .cap then false
    else if X.iss (stepBR P win usb sreq nw X.base) = true then pet else X.pedge) := rfl

theorem kkr_pkill : (𝒁).pkill = (if X.x.e.pst = .cap then false
    else X.pkill || (fl X.x.e.pl && (decide (X.x.e.pst = .req) || decide (X.x.e.pst = .wait))
      && !(tm X.x.e.pl && decide (X.x.psq = k X.x.e.pl)))) := rfl

/-- A slot of a lane not flushed: tagged after the step iff not a killed capture's target, valid
after rule 1, and its source tagged. -/
theorem kkr_slotT (l : Lane) (s : Slot) (hfl : fl l = false) :
    (𝒁).slotT l s = (!(X.kc && decide (l = X.base.e.pl) && capTo X.base l s) && (𝒚).e.actv l s &&
      (if X.capW l s = true then X.pedge else if X.ldW l s = true then X.bedge l
       else X.sedge l s)) := by
  unfold EngBK.slotT EngBK.capW EngBK.ldW
  show ((if fl l = true then _ else _) && (if fl l = true then _ else _)) = _
  simp only [hfl, Bool.false_eq_true, if_false]
  cases hk : (X.kc && decide (l = X.base.e.pl) && capTo X.base l s)
  · simp only [if_neg (by decide : ¬(false = true)), Bool.not_false, Bool.true_and]
    cases (𝒚).e.actv l s <;> simp
  · simp

/-- The buffer of a lane not flushed. -/
theorem kkr_bufT (l : Lane) (hfl : fl l = false) :
    (𝒁).bufT l = (!(X.kc && decide (l = X.base.e.pl)) && (𝒚).buf l &&
      (if X.capB l = true then X.pedge else X.bedge l)) := by
  unfold EngBK.bufT EngBK.capB
  show ((if fl l = true then _ else _) && (if _ then _ else _)) = _
  simp only [hfl, Bool.false_eq_true, if_false]
  cases hk : (X.kc && decide (l = X.base.e.pl))
  · simp only [if_neg (by decide : ¬(false = true)), Bool.not_false, Bool.true_and]
    cases hb : ((decide (l = X.x.e.pl) && X.tcB) || capBuf X.base l)
    · simp only [if_neg (by decide : ¬(false = true))]
      cases (𝒚).buf l <;> simp
    · simp
  · simp

/-! ### Where each tag after the step comes from -/

theorem toNat_le_of_imp {a b : Bool} (h : a = true → b = true) : a.toNat ≤ b.toNat := by
  cases a <;> cases b <;> simp_all

theorem toNat_and_le (a b : Bool) : (a && b).toNat ≤ b.toNat := by
  cases a <;> cases b <;> simp

/-- Three pairwise-exclusive routes of one source carry it at most once. -/
theorem three_excl (a b c f : Bool) (hab : a = true → b = true → False)
    (hac : a = true → c = true → False) (hbc : b = true → c = true → False) :
    (a && f).toNat + (b && f).toNat + (c && f).toNat ≤ f.toNat := by
  cases a <;> cases b <;> cases c <;> cases f <;> simp_all

theorem capW_lane (l : Lane) (s : Slot) (h : X.capW l s = true) :
    X.x.e.pst = .cap ∧ l = X.x.e.pl := by
  unfold EngBK.capW at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h, -⟩
  · unfold EngBK.capS EngBK.tcS at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.2.1.1.1.1, h.1.1⟩
  · exact capTo_lane X l s h

/-- A capture of a killed fetch is the killed capture `stepBKKR` drops. -/
theorem capW_kill (l : Lane) (s : Slot) (h : X.capW l s = true) (hk : X.pkill = true) :
    (X.kc && decide (l = X.base.e.pl) && capTo X.base l s) = true := by
  obtain ⟨hc, hl⟩ := capW_lane X l s h
  unfold EngBK.capW at h
  have hS : X.capS l s = false := by
    unfold EngBK.capS EngBK.tcS; simp [hk]
  rw [hS, Bool.false_or, Bool.and_eq_true] at h
  unfold EngBK.kc
  rw [base_e, h.1]
  simp [hc, hk, hl]

theorem ldW_buf (l : Lane) (s : Slot) (h : X.ldW l s = true) : X.x.buf l = true := by
  unfold EngBK.ldW at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h, -⟩
  · unfold EngBK.ldS EngBK.tlS at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1.2
  · unfold loadToR at h
    simp only [Bool.and_eq_true] at h
    rw [base_buf] at h
    exact h.1.1

/-- Rule 1's slot, written by neither the capture nor a load, is the old slot (or retired). -/
theorem y_actv_own (l : Lane) (s : Slot) (hc : X.capW l s = false) (hd : X.ldW l s = false)
    (h : (𝒚).e.actv l s = true) : X.x.e.actv l s = true := by
  have h2 : (if X.base.e.st = .wb ∧ l = X.base.e.cur ∧ s = X.base.e.sel X.base.e.cur ∧
        P.ret X.base.e.now X.base.e.cur = true then false
      else if ((capTo X.base l s && !X.capR l s) || X.capS l s ||
          (loadToR X.base l s && !X.ldR l s) || X.ldS l s) = true then true
      else X.base.e.actv l s) = true := h
  unfold EngBK.capW at hc
  unfold EngBK.ldW at hd
  simp only [Bool.or_eq_false_iff] at hc hd
  rw [hc.1, hc.2, hd.1, hd.2] at h2
  simp only [Bool.or_self, Bool.false_eq_true, if_false] at h2
  split at h2
  · exact absurd h2 (by decide)
  · rw [base_e] at h2; exact h2

/-- **A tagged slot after the step** came from the fetch (a capture), the buffer (a load), or is
the slot's own tag. -/
theorem src_slot (l : Lane) (s : Slot) (hfl : fl l = false) :
    ((𝒁).slotT l s).toNat ≤ (X.capW l s && X.fltT l).toNat +
      (!X.capW l s && X.ldW l s && X.bufT l).toNat +
      (!X.capW l s && !X.ldW l s && X.slotT l s).toNat := by
  rw [kkr_slotT P win usb sreq nw fl tm pet k X l s hfl]
  cases hc : X.capW l s
  · cases hd : X.ldW l s
    · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false,
        Bool.toNat_false, Nat.zero_add]
      apply toNat_le_of_imp
      intro h
      simp only [Bool.and_eq_true] at h
      unfold EngBK.slotT
      rw [y_actv_own P win usb sreq nw pet X l s hc hd h.1.2, h.2]; rfl
    · simp only [Bool.false_and, Bool.not_false, Bool.true_and, if_true, if_false,
        Bool.false_eq_true, Bool.toNat_false, Nat.zero_add, Bool.not_true, Bool.and_false,
        Nat.add_zero]
      apply toNat_le_of_imp
      intro h
      simp only [Bool.and_eq_true] at h
      unfold EngBK.bufT
      rw [ldW_buf X l s hd, h.2]; rfl
  · simp only [if_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.toNat_false,
      Nat.add_zero]
    apply toNat_le_of_imp
    intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hnk, -⟩, hp⟩ := h
    obtain ⟨-, hl⟩ := capW_lane X l s hc
    cases hk : X.pkill
    · unfold EngBK.fltT; simp [hp, hk, hl]
    · rw [capW_kill X l s hc hk] at hnk; exact absurd hnk (by decide)

/-- A load empties `l`'s buffer this cycle (rule 1 not holding it). -/
def EngBK.ldAny (l : Lane) : Bool :=
  (loadToR X.base l true || loadToR X.base l false) && !X.tlH l

theorem capB_lane (l : Lane) (h : X.capB l = true) : X.x.e.pst = .cap ∧ l = X.x.e.pl := by
  unfold EngBK.capB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hl, h⟩ | h
  · unfold EngBK.tcB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1, hl⟩
  · unfold capBuf at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [base_e] at h
    exact ⟨h.1.1.1, h.1.1.2⟩

/-- **The buffer after the step** holds the fetch's tag (a capture into it) or its own (kept). -/
theorem src_buf (l : Lane) (hfl : fl l = false) :
    ((𝒁).bufT l).toNat ≤ (X.capB l && X.fltT l).toNat +
      (!X.capB l && !X.ldAny l && X.bufT l).toNat := by
  rw [kkr_bufT P win usb sreq nw fl tm pet k X l hfl]
  have hy : (𝒚).buf l = (if (capBuf X.base l || (decide (l = X.x.e.pl) && X.tcB)) = true then true
      else if ((loadToR X.base l true || loadToR X.base l false) && !X.tlH l) = true then false
      else X.base.buf l) := rfl
  cases hc : X.capB l
  · have hc' : (capBuf X.base l || (decide (l = X.x.e.pl) && X.tcB)) = false := by
      unfold EngBK.capB at hc; rw [Bool.or_comm]; exact hc
    rw [hy, hc']
    unfold EngBK.ldAny
    cases hd : ((loadToR X.base l true || loadToR X.base l false) && !X.tlH l)
    · simp only [Bool.false_eq_true, if_false, Bool.false_and, Bool.toNat_false, Nat.zero_add,
        Bool.not_false, Bool.true_and]
      apply toNat_le_of_imp
      intro h
      simp only [Bool.and_eq_true] at h
      unfold EngBK.bufT
      rw [← base_buf X, h.1.2, h.2]; rfl
    · simp
  · simp only [if_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.toNat_false,
      Nat.add_zero]
    apply toNat_le_of_imp
    intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hnk, -⟩, hp⟩ := h
    obtain ⟨hcap, hl⟩ := capB_lane X l hc
    cases hk : X.pkill
    · unfold EngBK.fltT; simp [hp, hk, hl]
    · unfold EngBK.kc at hnk
      rw [base_e] at hnk
      simp [hcap, hk, hl] at hnk

/-! ### One route per source -/

theorem slot_ne (s t : Slot) (h : ¬s = t) : s = !t := by
  cases s <;> cases t <;> simp_all

/-- A capture behind a head-targeting tagged capture (rule 1's case) is the head's slot. -/
theorem capTo_tgt (s : Slot) (ht : X.tgtHead = true) (hk : X.pkill = false)
    (h : capTo X.base X.x.e.pl s = true) : s = X.x.e.sel X.x.e.pl := by
  rw [base_nokill X hk] at h
  unfold EngBK.tgtHead at ht
  unfold capTo at h
  cases hpb : X.x.pb
  · rw [hpb] at ht h
    simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at ht
    simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.2, ht]
  · rw [hpb] at ht h
    simp only [if_true, Bool.not_eq_true'] at ht
    simp only [if_true, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold capSlot at h
    rw [ht] at h
    simp only [if_true, Option.some.injEq] at h
    exact h.2.symm

theorem capS_spec (l : Lane) (s : Slot) (h : X.capS l s = true) :
    l = X.x.e.pl ∧ X.tcS = true ∧ s = !X.x.e.sel l := by
  unfold EngBK.capS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem tcS_spec (h : X.tcS = true) : X.x.e.pst = .cap ∧ X.pkill = false ∧ X.tgtHead = true ∧
    X.x.e.spareValid X.x.e.pl = false := by
  unfold EngBK.tcS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem tcB_spec (h : X.tcB = true) : X.x.e.pst = .cap ∧ X.pkill = false ∧ X.tgtHead = true ∧
    X.x.e.spareValid X.x.e.pl = true := by
  unfold EngBK.tcB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem capR_of (l : Lane) (hl : l = X.x.e.pl) (h : (X.tcS || X.tcB) = true) :
    X.capR l (X.x.e.sel l) = true := by
  unfold EngBK.capR; simp [hl, h]

/-- **The capture writes one slot.** -/
theorem capW_uniq (l : Lane) (s1 s2 : Slot) (h1 : X.capW l s1 = true) (h2 : X.capW l s2 = true) :
    s1 = s2 := by
  have side : ∀ a b, X.capS l a = true → (capTo X.base l b && !X.capR l b) = true → a = b := by
    intro a b ha hb
    obtain ⟨hl, ht, hs⟩ := capS_spec X l a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    by_cases hbs : b = X.x.e.sel l
    · rw [hbs, capR_of X l hl (by rw [ht]; rfl)] at hb; exact absurd hb.2 (by decide)
    · rw [hs, slot_ne _ _ hbs]
  unfold EngBK.capW at h1 h2
  simp only [Bool.or_eq_true] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [(capS_spec X l s1 h1).2.2, (capS_spec X l s2 h2).2.2]
  · exact side s1 s2 h1 h2
  · exact (side s2 s1 h2 h1).symm
  · simp only [Bool.and_eq_true] at h1 h2
    exact capTo_unique X.base l s1 s2 h1.1 h2.1

/-- **The capture writes a slot or the buffer, not both.** -/
theorem capW_capB (l : Lane) (s : Slot) (h1 : X.capW l s = true) (h2 : X.capB l = true) : False := by
  unfold EngBK.capW at h1
  unfold EngBK.capB at h2
  simp only [Bool.or_eq_true] at h1 h2
  rcases h2 with h2 | h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨hl, hB⟩ := h2
    obtain ⟨-, hk, ht, hsv⟩ := tcB_spec X hB
    rcases h1 with h1 | h1
    · obtain ⟨-, hS, -⟩ := capS_spec X l s h1
      rw [(tcS_spec X hS).2.2.2] at hsv; exact absurd hsv (by decide)
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      have hs := capTo_tgt X s ht hk (by rw [← hl]; exact h1.1)
      rw [hs, ← hl, capR_of X l hl (by rw [hB, Bool.or_true])] at h1
      exact absurd h1.2 (by decide)
  · unfold capBuf at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨⟨-, hl⟩, hpb⟩, hn⟩ := h2
    rw [base_e] at hl hn
    rcases h1 with h1 | h1
    · obtain ⟨-, hS, -⟩ := capS_spec X l s h1
      have := (capSlot_none X.x.e l hn).2
      rw [hl, (tcS_spec X hS).2.2.2] at this; exact absurd this (by decide)
    · simp only [Bool.and_eq_true] at h1
      have := capTo_second X.base l s h1.1 hpb
      rw [base_e, hn] at this; exact absurd this (by simp)

theorem ldS_spec (l : Lane) (s : Slot) (h : X.ldS l s = true) : X.tlS l = true ∧ s = !X.x.e.sel l := by
  unfold EngBK.ldS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem loadToR_head (l : Lane) (s : Slot) (hv : X.x.e.headValid l = false)
    (h : loadToR X.base l s = true) : s = X.x.e.sel l := by
  unfold loadToR at h
  rw [base_e, hv] at h
  simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem tlS_spec (l : Lane) (h : X.tlS l = true) : X.x.buf l = true ∧
    X.x.e.headValid l = false ∧ X.x.e.spareValid l = false := by
  unfold EngBK.tlS at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem tlH_spec (l : Lane) (h : X.tlH l = true) : X.x.buf l = true ∧
    X.x.e.headValid l = false ∧ X.x.e.spareValid l = true := by
  unfold EngBK.tlH at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem ldR_of (l : Lane) (h : (X.tlS l || X.tlH l) = true) : X.ldR l (X.x.e.sel l) = true := by
  unfold EngBK.ldR; simp [h]

/-- **A load writes one slot.** -/
theorem ldW_uniq (l : Lane) (s1 s2 : Slot) (h1 : X.ldW l s1 = true) (h2 : X.ldW l s2 = true) :
    s1 = s2 := by
  have side : ∀ a b, X.ldS l a = true → (loadToR X.base l b && !X.ldR l b) = true → False := by
    intro a b ha hb
    obtain ⟨ht, -⟩ := ldS_spec X l a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    have hs := loadToR_head X l b (tlS_spec X l ht).2.1 hb.1
    rw [hs, ldR_of X l (by rw [ht, Bool.true_or])] at hb
    exact absurd hb.2 (by decide)
  unfold EngBK.ldW at h1 h2
  simp only [Bool.or_eq_true] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [(ldS_spec X l s1 h1).2, (ldS_spec X l s2 h2).2]
  · exact absurd (side s1 s2 h1 h2) id
  · exact absurd (side s2 s1 h2 h1) id
  · simp only [Bool.and_eq_true] at h1 h2
    exact loadToR_unique X.base l s1 s2 h1.1 h2.1

/-- **A load into a slot empties the buffer** (so the buffer does not also keep the tag). -/
theorem ldW_ldAny (l : Lane) (s : Slot) (h : X.ldW l s = true) : X.ldAny l = true := by
  unfold EngBK.ldW at h
  unfold EngBK.ldAny
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨ht, -⟩ := ldS_spec X l s h
    obtain ⟨hb, hv, hsv⟩ := tlS_spec X l ht
    have hld : loadToR X.base l (X.x.e.sel l) = true := by
      unfold loadToR
      rw [base_e, base_buf, hv, hb]
      unfold Engine.headValid at hv
      simp [hv]
    have hH : X.tlH l = false := by
      unfold EngBK.tlH; simp [hsv]
    rw [hH]
    cases hs : X.x.e.sel l <;> rw [hs] at hld <;> simp [hld]
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    cases hH : X.tlH l
    · cases s <;> simp [h.1]
    · obtain ⟨-, hv, -⟩ := tlH_spec X l hH
      have hs := loadToR_head X l s hv h.1
      rw [hs, ldR_of X l (by rw [hH, Bool.or_true])] at h
      exact absurd h.2 (by decide)

/-! ### A lane not flushed: no tag is made -/

theorem capW_off (hc : X.x.e.pst ≠ .cap) (l : Lane) (s : Slot) : X.capW l s = false := by
  cases h : X.capW l s
  · rfl
  · exact absurd (capW_lane X l s h).1 hc

theorem capB_off (hc : X.x.e.pst ≠ .cap) (l : Lane) : X.capB l = false := by
  cases h : X.capB l
  · rfl
  · exact absurd (capB_lane X l h).1 hc

/-- **Not flushed: at most the old tags, rest + the fetch's, end at rest.** -/
theorem rest_le (l : Lane) (hfl : fl l = false) : (𝒁).restN l ≤ X.tagN l := by
  have h1 := src_slot P win usb sreq nw fl tm pet k X l true hfl
  have h0 := src_slot P win usb sreq nw fl tm pet k X l false hfl
  have hb := src_buf P win usb sreq nw fl tm pet k X l hfl
  have hc := three_excl (X.capW l true) (X.capW l false) (X.capB l) (X.fltT l)
    (fun a b => absurd (capW_uniq X l _ _ a b) (by decide))
    (fun a b => capW_capB X l true a b) (fun a b => capW_capB X l false a b)
  have hl := three_excl (!X.capW l true && X.ldW l true) (!X.capW l false && X.ldW l false)
    (!X.capB l && !X.ldAny l) (X.bufT l)
    (fun a b => by
      simp only [Bool.and_eq_true] at a b
      exact absurd (ldW_uniq X l _ _ a.2 b.2) (by decide))
    (fun a c => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at a c
      rw [ldW_ldAny X l true a.2] at c; exact absurd c.2 (by decide))
    (fun b c => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at b c
      rw [ldW_ldAny X l false b.2] at c; exact absurd c.2 (by decide))
  have o1 := toNat_and_le (!X.capW l true && !X.ldW l true) (X.slotT l true)
  have o0 := toNat_and_le (!X.capW l false && !X.ldW l false) (X.slotT l false)
  unfold EngBK.restN EngBK.tagN EngBK.restN
  omega

/-- **Not flushed, no capture this cycle: at rest, at most the old tags at rest.** -/
theorem rest_le_rest (l : Lane) (hfl : fl l = false) (hcap : X.x.e.pst ≠ .cap) :
    (𝒁).restN l ≤ X.restN l := by
  have h1 := src_slot P win usb sreq nw fl tm pet k X l true hfl
  have h0 := src_slot P win usb sreq nw fl tm pet k X l false hfl
  have hb := src_buf P win usb sreq nw fl tm pet k X l hfl
  have z1 : (X.capW l true && X.fltT l).toNat = 0 := by rw [capW_off X hcap]; rfl
  have z0 : (X.capW l false && X.fltT l).toNat = 0 := by rw [capW_off X hcap]; rfl
  have zb : (X.capB l && X.fltT l).toNat = 0 := by rw [capB_off X hcap]; rfl
  have hl := three_excl (!X.capW l true && X.ldW l true) (!X.capW l false && X.ldW l false)
    (!X.capB l && !X.ldAny l) (X.bufT l)
    (fun a b => by
      simp only [Bool.and_eq_true] at a b
      exact absurd (ldW_uniq X l _ _ a.2 b.2) (by decide))
    (fun a c => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at a c
      rw [ldW_ldAny X l true a.2] at c; exact absurd c.2 (by decide))
    (fun b c => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at b c
      rw [ldW_ldAny X l false b.2] at c; exact absurd c.2 (by decide))
  have o1 := toNat_and_le (!X.capW l true && !X.ldW l true) (X.slotT l true)
  have o0 := toNat_and_le (!X.capW l false && !X.ldW l false) (X.slotT l false)
  unfold EngBK.restN
  omega

/-! ### A flushed lane: at most the kept word, tagged only at an edge -/

theorem kkr_slotT_fl (l : Lane) (s : Slot) (hfl : fl l = true) :
    (𝒁).slotT l s = (X.base.hasEdge l (k l) && decide (s = keepSlot X.base l (k l)) && !tm l) := by
  unfold EngBK.slotT
  show ((if fl l = true then _ else _) && (if fl l = true then _ else _)) = _
  simp only [hfl, if_true]
  cases X.base.hasEdge l (k l) <;> cases decide (s = keepSlot X.base l (k l)) <;> cases tm l <;> rfl

theorem kkr_bufT_fl (l : Lane) (hfl : fl l = true) : (𝒁).bufT l = false := by
  unfold EngBK.bufT
  show ((if fl l = true then false else _) && _) = false
  simp [hfl]

theorem rest_fl (l : Lane) (hfl : fl l = true) :
    (𝒁).restN l ≤ 1 ∧ (tm l = true → (𝒁).restN l = 0) := by
  unfold EngBK.restN
  rw [kkr_slotT_fl P win usb sreq nw fl tm pet k X l true hfl,
    kkr_slotT_fl P win usb sreq nw fl tm pet k X l false hfl,
    kkr_bufT_fl P win usb sreq nw fl tm pet k X l hfl]
  cases X.base.hasEdge l (k l) <;> cases keepSlot X.base l (k l) <;> cases tm l <;> decide

/-! ### The invariant -/

/-- **The run input's contract** (the RTL's `pedge`): a tagged issue goes to a lane that holds no
tagged word after the step. -/
def PetFresh : Prop :=
  (X.iss (stepBR P win usb sreq nw X.base) && pet) = true →
    (𝒁).restN (portNextB P usb sreq X.base).pl = 0

theorem port_busy (h : X.x.e.pst = .req ∨ X.x.e.pst = .wait) :
    (portNextB P usb sreq X.base).pst ≠ .scan ∧
      (portNextB P usb sreq X.base).pl = X.x.e.pl := by
  have hne : X.base.e.pst ≠ .scan := by
    rw [base_e]; rcases h with h | h <;> rw [h] <;> decide
  refine ⟨?_, by rw [(portNextB_keeps P usb sreq X.base hne).1, base_e]⟩
  rw [(portNextB_of_ne P usb sreq X.base hne).1]
  unfold portNext
  rw [base_e]
  rcases h with h | h <;> simp [h]

theorem tu_iss_eq : X.iss (stepBR P win usb sreq nw X.base) =
    (decide (X.x.e.pst = .scan) && !decide ((portNextB P usb sreq X.base).pst = .scan)) := rfl

theorem kkr_fltT (l : Lane) : (𝒁).fltT l = ((𝒁).pedge && !(𝒁).pkill &&
    decide ((portNextB P usb sreq X.base).pl = l)) := rfl

/-- **A lane holds at most one tagged word, after every step** (item 4): from the invariant and
the run input's contract. -/
theorem tagU_step (hU : TagU X) (hP : PetFresh P win usb sreq nw fl tm pet k X) : TagU (𝒁) := by
  constructor
  · intro hs
    rw [kkr_pst] at hs
    rw [kkr_pedge]
    by_cases hc : X.x.e.pst = .cap
    · rw [if_pos hc]
    · rw [if_neg hc, tu_iss_eq, hs]
      simp only [decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
      by_cases hsc : X.x.e.pst = .scan
      · exact hU.1 hsc
      · have hrw : X.x.e.pst = .req ∨ X.x.e.pst = .wait := by
          cases hp : X.x.e.pst <;> simp_all
        exact absurd hs (port_busy P usb sreq X hrw).1
  · intro l
    have hX := hU.2 l
    unfold EngBK.tagN at hX ⊢
    -- the fetch in flight after the step is new (a tagged issue) or the old one, still unkilled
    have hnew : (𝒁).fltT l = true → X.x.e.pst = .scan →
        (X.iss (stepBR P win usb sreq nw X.base) && pet) = true ∧
          (portNextB P usb sreq X.base).pl = l := by
      intro hf hsc
      rw [kkr_fltT, kkr_pedge, if_neg (by rw [hsc]; decide)] at hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨hp, -⟩, hl⟩ := hf
      refine ⟨?_, hl⟩
      cases hi : X.iss (stepBR P win usb sreq nw X.base)
      · rw [hi] at hp; simp only [Bool.false_eq_true, if_false] at hp
        rw [hU.1 hsc] at hp; exact absurd hp (by decide)
      · rw [hi] at hp; simp only [if_true] at hp; rw [hp]; rfl
    have hcapf : X.x.e.pst = .cap → (𝒁).fltT l = false := by
      intro hc
      rw [kkr_fltT, kkr_pedge, if_pos hc]; rfl
    cases hfl : fl l
    · cases hp : X.x.e.pst
      · -- scan
        have hr := rest_le_rest P win usb sreq nw fl tm pet k X l hfl (by rw [hp]; decide)
        unfold EngBK.restN at hX hr
        cases hf : (𝒁).fltT l
        · simp only [Bool.toNat_false, Nat.add_zero]; unfold EngBK.restN; omega
        · obtain ⟨hi, hl⟩ := hnew hf hp
          have h0 := hP hi
          rw [hl] at h0
          rw [h0]; simp
      · -- req
        have hr := rest_le_rest P win usb sreq nw fl tm pet k X l hfl (by rw [hp]; decide)
        have hf : ((𝒁).fltT l).toNat ≤ (X.fltT l).toNat := by
          apply toNat_le_of_imp
          intro h
          rw [kkr_fltT, kkr_pedge, kkr_pkill, if_neg (by rw [hp]; decide), tu_iss_eq, hp,
            (port_busy P usb sreq X (Or.inl hp)).2] at h
          unfold EngBK.fltT
          revert h
          cases X.pedge <;> cases X.pkill <;> simp
        unfold EngBK.restN at hX hr ⊢
        omega
      · -- wait
        have hr := rest_le_rest P win usb sreq nw fl tm pet k X l hfl (by rw [hp]; decide)
        have hf : ((𝒁).fltT l).toNat ≤ (X.fltT l).toNat := by
          apply toNat_le_of_imp
          intro h
          rw [kkr_fltT, kkr_pedge, kkr_pkill, if_neg (by rw [hp]; decide), tu_iss_eq, hp,
            (port_busy P usb sreq X (Or.inr hp)).2] at h
          unfold EngBK.fltT
          revert h
          cases X.pedge <;> cases X.pkill <;> simp
        unfold EngBK.restN at hX hr ⊢
        omega
      · -- cap
        have hr := rest_le P win usb sreq nw fl tm pet k X l hfl
        rw [hcapf hp]
        unfold EngBK.tagN at hr
        simp only [Bool.toNat_false, Nat.add_zero]
        omega
    · obtain ⟨h1, htm⟩ := rest_fl P win usb sreq nw fl tm pet k X l hfl
      cases hf : (𝒁).fltT l
      · simp only [Bool.toNat_false, Nat.add_zero]; exact h1
      · -- a tagged fetch of a flushed lane after the step: the lane holds nothing at rest
        have h0 : (𝒁).restN l = 0 := by
          cases hp : X.x.e.pst
          · obtain ⟨hi, hl⟩ := hnew hf hp
            have h0 := hP hi
            rw [hl] at h0; exact h0
          · apply htm
            have h := hf
            rw [kkr_fltT, kkr_pkill, if_neg (by rw [hp]; decide), hp,
              (port_busy P usb sreq X (Or.inl hp)).2] at h
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
              Bool.or_eq_false_iff] at h
            obtain ⟨⟨-, -, hk⟩, hl⟩ := h
            rw [hl, hfl] at hk
            cases ht : tm l
            · rw [ht] at hk; simp at hk
            · rfl
          · apply htm
            have h := hf
            rw [kkr_fltT, kkr_pkill, if_neg (by rw [hp]; decide), hp,
              (port_busy P usb sreq X (Or.inr hp)).2] at h
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
              Bool.or_eq_false_iff] at h
            obtain ⟨⟨-, -, hk⟩, hl⟩ := h
            rw [hl, hfl] at hk
            cases ht : tm l
            · rw [ht] at hk; simp at hk
            · rfl
          · rw [hcapf hp] at hf; exact absurd hf (by decide)
        rw [h0]; simp

end

/-! ### On the step of record and the run; what K6Keep reads -/

/-- No tag anywhere (the reset state): the invariant holds. -/
theorem tagU_untagged (X : EngBK) (hp : X.pedge = false) (hb : ∀ l, X.bedge l = false)
    (hs : ∀ l s, X.sedge l s = false) : TagU X := by
  refine ⟨fun _ => hp, fun l => ?_⟩
  unfold EngBK.tagN EngBK.restN EngBK.slotT EngBK.bufT EngBK.fltT
  simp [hp, hb, hs]

/-- **At most one tagged slot word per lane** (the statement `K6Keep` notes it does not ask for). -/
theorem slot_tag_unique (X : EngBK) (hU : TagU X) (l : Lane) :
    ¬(X.slotT l true = true ∧ X.slotT l false = true) := by
  rintro ⟨h1, h0⟩
  have := hU.2 l
  unfold EngBK.tagN EngBK.restN at this
  rw [h1, h0] at this
  simp only [Bool.toNat_true] at this
  omega

/-- **The kept index a tagged slot names is unique**: `KeepTagAt` names one word. -/
theorem keepTagAt_unique (A : EngBA) (hU : TagU A.X) (y : Lane) (kk kk' : Nat)
    (h : KeepTagAt A y kk) (h' : KeepTagAt A y kk') : kk = kk' := by
  obtain ⟨s, hv, he, hq⟩ := h
  obtain ⟨s', hv', he', hq'⟩ := h'
  by_cases hss : s = s'
  · subst hss; rw [← hq, ← hq']
  · exfalso
    have ht : A.X.slotT y s = true := by unfold EngBK.slotT; rw [hv, he]; rfl
    have ht' : A.X.slotT y s' = true := by unfold EngBK.slotT; rw [hv', he']; rfl
    apply slot_tag_unique A.X hU y
    cases s <;> cases s' <;> simp_all

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- The run input's contract at the step of record. -/
def PetFresh6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) : Prop :=
  PetFresh P (winA win A.armed) usb sreq (nwK ftw A.X) (A.ends win) (A.tmo win) pet k A.X

/-- **The invariant across the step of record** (`stepBT6`: its tags, slots, buffer and port are
`stepBKKR`'s; `keepTs` moves `ts` / `reb`, K5's survive moves `psq`). -/
theorem tagU_T6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (hU : TagU A.X)
    (hP : PetFresh6 P win usb sreq ftw pet k A) :
    TagU (stepBT6 P win usb sreq isArm edge ftw pet k A).X :=
  tagU_step P (winA win A.armed) usb sreq (nwK ftw A.X) (A.ends win) (A.tmo win) pet k A.X hU hP

/-- **Along the run**: from an invariant start (e.g. `tagU_untagged`), with the run input's
contract at every step. -/
theorem tagU_run (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (hU : TagU A0.X) :
    ∀ n, (∀ j, j < n → PetFresh6 P win usb sreq
        (ftwt (runBT6 P win usb sreq isArm edge ftwt pett kt j A0).X.x.e.now)
        (pett (runBT6 P win usb sreq isArm edge ftwt pett kt j A0).X.x.e.now)
        (kt (runBT6 P win usb sreq isArm edge ftwt pett kt j A0).X.x.e.now)
        (runBT6 P win usb sreq isArm edge ftwt pett kt j A0)) →
      TagU (runBT6 P win usb sreq isArm edge ftwt pett kt n A0).X
  | 0, _ => hU
  | n + 1, hP => by
    rw [runBT6_succ]
    exact tagU_T6 P win usb sreq isArm edge _ _ _ _
      (tagU_run ftwt pett kt A0 hU n (fun j hj => hP j (by omega))) (hP n (by omega))

end

end JLane

#print axioms JLane.tagU_step
#print axioms JLane.rest_le
#print axioms JLane.rest_le_rest
#print axioms JLane.rest_fl
#print axioms JLane.capW_uniq
#print axioms JLane.capW_capB
#print axioms JLane.ldW_uniq
#print axioms JLane.ldW_ldAny
#print axioms JLane.tagU_untagged
#print axioms JLane.slot_tag_unique
#print axioms JLane.keepTagAt_unique
#print axioms JLane.tagU_T6
#print axioms JLane.tagU_run