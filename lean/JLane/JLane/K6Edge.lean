import JLane.K6Rdy
/-!
# Option 2, S4c (2) -- ft_edge on K6's placement

On K6's placement the edge flips the select to the spare-held edge word (`K6Arm.edge_flip`):
the flush step is still the keep-flush -- the select moves to the slot holding the kept word,
that word is the head, every other word is dropped -- so the edge word heads the lane the cycle
after the edge exactly as on the old spec engine. Here, on K6's armed run:

* `inSlot_keep6` / `inSlot_keepT6` -- a word held in a slot of `y` keeps its slot and its index
  for a cycle in which `y` is neither flushed nor at its own writeback: a fill lands only in an
  empty slot (`capTo_empty6`, rule 1's redirect only into an empty spare), a load only into an
  empty slot, a retirement only of the dispatched lane's head;
* `ready_ft_edge_K6` -- if the edge word (index `kt` of the edge cycle) is in a slot of `y` at a
  cycle `c` before the edge `f`, and `y` is armed and its arming does not end in `[c, f)`, then at
  `f + 1` `y`'s head is valid, holds the lane's retirement index, and is released that cycle
  (`ts + 1 = now`): the conclusion `OrderH.ready_ft_edge_head` gives on the old engine.

The certificate's `ft_edge` rule prices the edge word's capture before the edge (the port's
timing, `FlushKeep.ft_edge_margin_scan`; K6 leaves the port untouched, `K6Wait.phi_step6`) and the
head at the release `f + 1`; on K6's run that head and release are the same cycle, so the
margin does not move.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat)

/-- **A word in a slot of `y` stays, with its index**, on a cycle where `y` is not flushed and not
at its own writeback. -/
theorem inSlot_keep6 (X : EngBK) (hW : Wf6 X) (y : Lane) (kk : Nat) (s : Slot)
    (hin : X.x.e.actv y s = true ∧ X.x.sq y s = kk) (hfl : fl y = false)
    (hnr : ¬(X.x.e.st = .wb ∧ X.x.e.cur = y)) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv y s = true ∧
      (stepBK6 P win usb sreq ftw fl tm pet k X).x.sq y s = kk := by
  obtain ⟨hv, hq⟩ := hin
  have hcap : capTo X.base y s = false := by
    cases h : capTo X.base y s
    · rfl
    · exfalso
      have := capTo_empty6 X hW y s h
      rw [base_e, hv] at this
      exact Bool.noConfusion this
  have hcS : X.capS y s = false := by
    cases h : X.capS y s
    · rfl
    · exfalso
      unfold EngBK.capS EngBK.tcS at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨hl, ⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hsv⟩⟩, hss⟩ := h
      unfold Engine.spareValid at hsv
      rw [← hl, ← hss, hv] at hsv
      exact Bool.noConfusion hsv
  have hld : loadToR X.base y s = false := by
    unfold loadToR
    rw [base_e, hv]
    simp
  have hlS : X.ldS y s = false := by
    cases h : X.ldS y s
    · rfl
    · exfalso
      unfold EngBK.ldS EngBK.tlS at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨-, -⟩, -⟩, hsv⟩, hss⟩ := h
      unfold Engine.spareValid at hsv
      rw [← hss, hv] at hsv
      exact Bool.noConfusion hsv
  refine ⟨?_, ?_⟩
  · rw [z_actv, hfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcap]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg (retire_no P X y s hnr)]
    split
    · rfl
    · rw [base_e]; exact hv
  · rw [z_sq, hfl]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    rw [hcS, hcap, hld, hlS]
    simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [baseA_sq]
    exact hq

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

theorem inSlot_keepT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hW : Wf6 A.X) (y : Lane) (kk : Nat) (s : Slot)
    (hin : A.X.x.e.actv y s = true ∧ A.X.x.sq y s = kk) (hfl : A.ends win y = false)
    (hnr : ¬(A.X.x.e.st = .wb ∧ A.X.x.e.cur = y)) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.actv y s = true ∧
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.sq y s = kk :=
  inSlot_keep6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X hW y kk s hin
    hfl hnr

/-- At an edge of `y` (its arming ends by its hit), `y`'s timestamp is the edge cycle: the flush
rebases it, and an edge is not a timeout, so the keep does not restore it. -/
theorem ts_at_edgeT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hhit : A.hit y = true) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.ts y + 1
      = (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.now := by
  have ht : A.tmo win y = false := hit_tmo_excl A win y hhit
  have he : A.ends win y = true := by simp [EngBA.ends, hhit]
  have h1 : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.ts y
      = (if A.tmo win y = true then A.X.x.e.ts y
         else if A.ends win y = true then A.X.base.e.now
         else tsNext P A.X.base.e y) := rfl
  rw [h1, ht, he, stepBT6_now, base_e]
  rfl

/-- **ft_edge on K6's armed run** (S4c item 2). The edge word -- index `kt` of the edge cycle `f`
-- in a slot of `y` at `c ≤ f`, `y` armed and its arming not ending on `[c, f)`, the arming ending
at `f` by its edge: at `f + 1` the edge word is `y`'s valid head, it holds the lane's retirement
index, and `y` is released that cycle. -/
theorem ready_ft_edge_K6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (c f : Nat) (s : Slot) (hcf : c ≤ f)
    (hW : ∀ j, c ≤ j → j ≤ f → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A0).X)
    (hnc : ArmNCA (runBT6 P win usb sreq isArm edge ftwt pett kt c A0))
    (harm : (runBT6 P win usb sreq isArm edge ftwt pett kt c A0).armed y = true)
    (hfl : ∀ j, c ≤ j → j < f → (runBT6 P win usb sreq isArm edge ftwt pett kt j A0).ends win y = false)
    (hhit : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).hit y = true)
    (hin : (runBT6 P win usb sreq isArm edge ftwt pett kt c A0).X.x.e.actv y s = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt c A0).X.x.sq y s
        = kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y) :
    (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.headValid y = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.sel y)
        = (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.nr y ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.ts y + 1
        = (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.now := by
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  have hshift := runBT6_add P win usb sreq isArm edge ftwt pett kt
  -- armed and out of its own dispatch through [c, f]
  have harmj : ∀ i, c + i ≤ f →
      (runBT6 P win usb sreq isArm edge ftwt pett kt (c + i) A0).armed y = true := by
    intro i
    induction i with
    | zero => intro _; exact harm
    | succ i ih =>
      intro hi
      rw [show c + (i + 1) = (c + i) + 1 by omega, hR (c + i)]
      exact armed_step6 P win usb sreq isArm edge _ _ _ _ y (ih (by omega)) (hfl (c + i) (by omega)
        (by omega))
  have hncj : ∀ i, ArmNCA (runBT6 P win usb sreq isArm edge ftwt pett kt (c + i) A0) := by
    intro i
    rw [hshift c i]
    exact armNCA_run6 P win usb sreq isArm edge ftwt pett kt i _ hnc
  have hnr : ∀ i, c + i ≤ f →
      ¬((runBT6 P win usb sreq isArm edge ftwt pett kt (c + i) A0).X.x.e.st = .wb ∧
        (runBT6 P win usb sreq isArm edge ftwt pett kt (c + i) A0).X.x.e.cur = y) :=
    fun i hi h => hncj i y (harmj i hi) ⟨by rw [h.1]; decide, h.2⟩
  -- the edge word kept in its slot to f
  have hkeep : ∀ i, c + i ≤ f →
      (runBT6 P win usb sreq isArm edge ftwt pett kt (c + i) A0).X.x.e.actv y s = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt (c + i) A0).X.x.sq y s
        = kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y := by
    intro i
    induction i with
    | zero => intro _; exact hin
    | succ i ih =>
      intro hi
      rw [show c + (i + 1) = (c + i) + 1 by omega, hR (c + i)]
      exact inSlot_keepT6 P win usb sreq isArm edge _ _ _ _ (hW (c + i) (by omega) (by omega)) y _ s
        (ih (by omega)) (hfl (c + i) (by omega) (by omega)) (hnr i (by omega))
  obtain ⟨hv, hq⟩ := hkeep (f - c) (by omega)
  rw [show c + (f - c) = f by omega] at hv hq
  have hE : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.base.hasEdge y
      (kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y) = true := by
    have hin' : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.base.inSlot y
        (kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y) s = true := by
      unfold EngB.inSlot
      rw [base_e, baseA_sq, hv, hq]
      simp
    unfold EngB.hasEdge
    cases s <;> simp [hin']
  have hend : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).ends win y = true := by
    simp [EngBA.ends, hhit]
  have hs := edge_survives6 P (winA win (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).armed)
    usb sreq (ftwt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now)
    ((runBT6 P win usb sreq isArm edge ftwt pett kt f A0).ends win)
    ((runBT6 P win usb sreq isArm edge ftwt pett kt f A0).tmo win)
    (pett (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now)
    (kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now)
    (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X y hend hE
  have hts := ts_at_edgeT6 P win usb sreq isArm edge
    (ftwt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now)
    (pett (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now)
    (kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now)
    (runBT6 P win usb sreq isArm edge ftwt pett kt f A0) y hhit
  rw [hR f]
  exact ⟨hs.1, hs.2, hts⟩

end

#print axioms inSlot_keep6
#print axioms ts_at_edgeT6
#print axioms ready_ft_edge_K6

end JLane
