import JLane.RtlStepK
import JLane.FlushHeld
/-!
# Lemma (b) restated: what a FALLTHROUGH timeout leaves (11-24, agent 1's probe; K5 per path)

Lemma (b) as first worded -- "at an FT timeout the winner has no fetch of its own in flight" --
is false: agent 1's 11-24 probe met 462 runs with the winner's own PC+2 fetch in P_CAP filing
into a slot at the timeout (probe point 4142). Restated on the state AFTER the cycle, which covers
whatever lands that cycle, on the RTL-side step `stepBKKR` (the flush is its `fl`, `tm` marks a
timeout's, the kept index `k` is PC+1's at a timeout):

1. `ft_tmo_one_word` -- the lane holds at most one valid word: at the head, the kept one. Whether
   PC+2 sat in a slot, in the buffer, or arrives this cycle by a capture into a slot (4142) or the
   buffer (4143) or by the buffer's load into an emptied slot (V2E1, agent 1's 07a1150), it is
   gone: the flushed lane's slots are rebuilt from the state at the START of the cycle, so the
   drop wins over the load and the capture by construction;
2. `ft_tmo_buf_empty` -- its buffer is empty;
3. K5 per path (Wilson 11-24, agent 1's reading of 07a1150), for a fetch of the lane in P_REQ /
   P_WAIT (4141): at a timeout `ft_tmo_kill` -- the edge word's (PC+2, not the kept index) is
   killed -- and `ft_tmo_spare` -- an in-flight PC+1 refill (the kept index) survives; at an edge
   `ft_edge_kill` -- killed whatever word it carries. `kill_files_nothingR`: a killed capture
   files nothing, in a slot or the buffer.

`ft_tmo_drop` bundles 1-3 for the timeout.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (nw : Lane → Bool) (fl tm : Lane → Bool) (pet : Bool)
  (k : Lane → Nat)

/-- **1. At most one valid word, the kept one, at the head** (4142, 4143, V2E1 included). -/
theorem ft_tmo_one_word (X : EngBK) (l : Lane) (hf : fl l = true) (s : Slot)
    (h : (stepBKKR P win usb sreq nw fl tm pet k X).x.e.actv l s = true) :
    s = (stepBKKR P win usb sreq nw fl tm pet k X).x.e.sel l ∧
      (stepBKKR P win usb sreq nw fl tm pet k X).x.sq l s
        = (stepBKKR P win usb sreq nw fl tm pet k X).x.nr l := by
  change (if fl l = true then X.base.hasEdge l (k l) && decide (s = keepSlot X.base l (k l))
      else if (X.kc && decide (l = X.base.e.pl) && capTo X.base l s) = true then false
      else (rule1 P X pet (stepBR P win usb sreq nw X.base)).e.actv l s) = true at h
  simp only [hf, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · show s = (if fl l = true then keepSlot X.base l (k l) else (stepBR P win usb sreq nw X.base).e.sel l)
    simp [hf, h.2]
  · show (if fl l = true ∧ s = keepSlot X.base l (k l)
        then (stepBR P win usb sreq nw X.base).nr l else (rule1 P X pet (stepBR P win usb sreq nw X.base)).sq l s)
      = (stepBR P win usb sreq nw X.base).nr l
    simp [hf, h.2]

/-- **2. The buffer is empty.** -/
theorem ft_tmo_buf_empty (X : EngBK) (l : Lane) (hf : fl l = true) :
    (stepBKKR P win usb sreq nw fl tm pet k X).x.buf l = false := by
  show (if fl l = true then false
    else if (X.kc && decide (l = X.base.e.pl)) = true then false
    else (rule1 P X pet (stepBR P win usb sreq nw X.base)).buf l) = false
  simp [hf]

/-- The kill register after the cycle, as `stepBKKR` sets it. -/
theorem pkillR (X : EngBK) :
    (stepBKKR P win usb sreq nw fl tm pet k X).pkill =
      (if X.x.e.pst = .cap then false
       else X.pkill || (fl X.x.e.pl && (decide (X.x.e.pst = .req) || decide (X.x.e.pst = .wait))
         && !(tm X.x.e.pl && decide (X.x.psq = k X.x.e.pl)))) := rfl

/-- **3a. At a timeout, the edge word's fetch in P_REQ / P_WAIT is killed** (4141, PC+2: not the
kept index). -/
theorem ft_tmo_kill (X : EngBK) (l : Lane) (hf : fl l = true) (hpl : X.x.e.pl = l)
    (hp : X.x.e.pst = .req ∨ X.x.e.pst = .wait) (hne : X.x.psq ≠ k l) :
    (stepBKKR P win usb sreq nw fl tm pet k X).pkill = true := by
  rw [pkillR]
  have hnc : X.x.e.pst ≠ .cap := by rcases hp with h | h <;> rw [h] <;> decide
  rw [if_neg hnc, hpl, hf]
  rcases hp with h | h <;> simp [h, hne]

/-- **3b. At a timeout, an in-flight PC+1 refill survives** (4141, the kept index): no kill is
set for it. -/
theorem ft_tmo_spare (X : EngBK) (l : Lane) (hf : fl l = true) (ht : tm l = true)
    (hpl : X.x.e.pl = l) (hp : X.x.e.pst = .req ∨ X.x.e.pst = .wait) (heq : X.x.psq = k l)
    (hk0 : X.pkill = false) :
    (stepBKKR P win usb sreq nw fl tm pet k X).pkill = false := by
  rw [pkillR]
  have hnc : X.x.e.pst ≠ .cap := by rcases hp with h | h <;> rw [h] <;> decide
  rw [if_neg hnc, hpl, hf, ht, hk0, heq]
  simp

/-- **3c. At an edge, a fetch of the lane in P_REQ / P_WAIT is killed whatever word it
carries.** -/
theorem ft_edge_kill (X : EngBK) (l : Lane) (hf : fl l = true) (ht : tm l = false)
    (hpl : X.x.e.pl = l) (hp : X.x.e.pst = .req ∨ X.x.e.pst = .wait) :
    (stepBKKR P win usb sreq nw fl tm pet k X).pkill = true := by
  rw [pkillR]
  have hnc : X.x.e.pst ≠ .cap := by rcases hp with h | h <;> rw [h] <;> decide
  rw [if_neg hnc, hpl, hf, ht]
  rcases hp with h | h <;> simp [h]

/-- **...and a killed capture files nothing** (`kill_files_nothing` on the RTL-side step). -/
theorem kill_files_nothingR (X : EngBK) (hkc : X.kc = true) (hf : fl X.x.e.pl = false) (s : Slot)
    (hc : capTo X.base X.x.e.pl s = true) :
    (stepBKKR P win usb sreq nw fl tm pet k X).x.e.actv X.x.e.pl s = false ∧
      (stepBKKR P win usb sreq nw fl tm pet k X).x.buf X.x.e.pl = false := by
  have hbe := base_e X
  constructor
  · show (if fl X.x.e.pl = true then X.base.hasEdge X.x.e.pl (k X.x.e.pl)
          && decide (s = keepSlot X.base X.x.e.pl (k X.x.e.pl))
        else if (X.kc && decide (X.x.e.pl = X.base.e.pl) && capTo X.base X.x.e.pl s) = true
          then false
        else (rule1 P X pet (stepBR P win usb sreq nw X.base)).e.actv X.x.e.pl s) = false
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_pos]
    rw [hkc, hbe, hc]
    simp
  · show (if fl X.x.e.pl = true then false
        else if (X.kc && decide (X.x.e.pl = X.base.e.pl)) = true then false
        else (rule1 P X pet (stepBR P win usb sreq nw X.base)).buf X.x.e.pl) = false
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_pos]
    rw [hkc, hbe]
    simp

/-- **Lemma (b), restated, K5 per path.** At a FALLTHROUGH timeout of `l` (`fl l`, `tm l`, kept
index PC+1's): after the cycle `l` holds at most its kept word, at the head; its buffer is empty;
a fetch of `l` in P_REQ / P_WAIT is killed when it is the edge word and survives when it is the
PC+1 refill. -/
theorem ft_tmo_drop (X : EngBK) (l : Lane) (hf : fl l = true) (ht : tm l = true) :
    (∀ s, (stepBKKR P win usb sreq nw fl tm pet k X).x.e.actv l s = true →
      s = (stepBKKR P win usb sreq nw fl tm pet k X).x.e.sel l ∧
      (stepBKKR P win usb sreq nw fl tm pet k X).x.sq l s
        = (stepBKKR P win usb sreq nw fl tm pet k X).x.nr l) ∧
    (stepBKKR P win usb sreq nw fl tm pet k X).x.buf l = false ∧
    (X.x.e.pl = l → (X.x.e.pst = .req ∨ X.x.e.pst = .wait) →
      (X.x.psq ≠ k l → (stepBKKR P win usb sreq nw fl tm pet k X).pkill = true) ∧
      (X.x.psq = k l → X.pkill = false → (stepBKKR P win usb sreq nw fl tm pet k X).pkill = false)) :=
  ⟨fun s h => ft_tmo_one_word P win usb sreq nw fl tm pet k X l hf s h,
   ft_tmo_buf_empty P win usb sreq nw fl tm pet k X l hf,
   fun hpl hp => ⟨fun hne => ft_tmo_kill P win usb sreq nw fl tm pet k X l hf hpl hp hne,
     fun heq hk0 => ft_tmo_spare P win usb sreq nw fl tm pet k X l hf ht hpl hp heq hk0⟩⟩

end

end JLane
