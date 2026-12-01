import JLane.NpfB
/-!
# Option 2, S4a -- lane-local well-formedness (`WfY`, Nate 11-29: S4 option 1)

The composition reads the engine through lane `y`'s trajectory (`TrajB.TrajY`) and BufEng's
well-formedness at every cycle (`WfB`). `WfB` is global, and K6's placement breaks three of its
fields on an FT-armed no-swap lane (head empty, edge word in the spare: `HeadFirst`, the buffer
behind the head, SpareFill -- `K6Wf.Wf6`). The trajectory layer only ever reads those three of
lane `y` itself, and the other three (`disp`, `fe`, `fnb`) globally, which `Wf6` keeps verbatim.

`WfY y` is that bundle: `disp`, `fe`, `fnb` global; `HeadFirst` and buffer-behind-head of `y`.
`WfB.toY` gives it from `WfB`, so every existing result is a special case; the trajectory layer
(TrajB, SlotReadyB, SpareB, GapRunT) is restated on it, and S4b supplies it on K6's armed run from
`Wf6` for a lane not in its no-swap window.

Here: `WfY`, `WfB.toY`, and BufEng / NpfB's lemmas the trajectory layer calls, on `WfY` --
`fill_emptyY`, `cap_load_exclY`, `slot_balanceY`, `buf_balanceY`, `held_stepY`, `head_of_heldY`,
`want_stepY`, `held_le_oneY` (each BufEng's proof, reading only `y`'s `hf` / `bh`).
-/
namespace JLane

/-- **Lane-local well-formedness.** -/
structure WfY (y : Lane) (x : EngB) : Prop where
  disp : DispHeadValid x.e
  /-- a first fetch in flight targets an empty slot -/
  fe   : x.e.pst ≠ .scan → x.pb = false → x.e.actv x.e.pl x.e.pslot = false
  /-- a lane with a fetch in flight has an empty buffer -/
  fnb  : x.e.pst ≠ .scan → x.buf x.e.pl = false
  /-- HeadFirst, of `y` -/
  hf   : x.e.headValid y = false → x.e.spareValid y = false
  /-- a buffered word of `y` sits behind its valid head -/
  bh   : x.buf y = true → x.e.headValid y = true

theorem WfB.toY {x : EngB} (h : WfB x) (y : Lane) : WfY y x :=
  ⟨h.disp, h.fe, h.fnb, h.hf y, h.bh y⟩

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane)

theorem fill_emptyY (x : EngB) (y : Lane) (hW : WfY y x) (l : Lane) (s : Slot)
    (h : (capTo x l s || loadTo x l s) = true) : x.e.actv l s = false := by
  rcases (Bool.or_eq_true _ _).mp h with hc | hl
  · obtain ⟨hpc, hlp⟩ := capTo_cap x l s hc
    cases hpb : x.pb
    · have hs := capTo_first x l s hc hpb
      rw [hlp, hs]
      exact hW.fe (by rw [hpc]; decide) hpb
    · exact capSlot_some_empty x.e l s (capTo_second x l s hc hpb)
  · exact (loadTo_spec x l s hl).2.2

theorem cap_load_exclY (x : EngB) (y : Lane) (hW : WfY y x) (l : Lane) (s t : Slot)
    (hc : capTo x l s = true) : loadTo x l t = false := by
  obtain ⟨hpc, hlp⟩ := capTo_cap x l s hc
  apply loadTo_off
  rw [hlp]
  exact hW.fnb (by rw [hpc]; decide)

theorem slot_balanceY (x : EngB) (y : Lane) (hW : WfY y x) (s : Slot) :
    (if actvB P x y s = true then 1 else 0)
        + (if x.e.st = .wb ∧ y = x.e.cur ∧ s = x.e.sel x.e.cur ∧ P.ret x.e.now x.e.cur = true
            then 1 else 0)
      = (if x.e.actv y s = true then 1 else 0) + (if capTo x y s = true then 1 else 0)
          + (if loadTo x y s = true then 1 else 0) := by
  by_cases hr : x.e.st = .wb ∧ y = x.e.cur ∧ s = x.e.sel x.e.cur ∧ P.ret x.e.now x.e.cur = true
  · have hv : x.e.actv y s = true := by
      have := hW.disp (by rw [hr.1]; decide)
      unfold Engine.headValid at this
      rw [hr.2.1, hr.2.2.1]
      exact this
    have hc : capTo x y s = false := by
      cases h : capTo x y s
      · rfl
      · have := fill_emptyY x y hW y s (by rw [h]; rfl)
        rw [hv] at this
        cases this
    have hl : loadTo x y s = false := by
      cases h : loadTo x y s
      · rfl
      · have := fill_emptyY x y hW y s (by rw [h]; simp)
        rw [hv] at this
        cases this
    have ha : actvB P x y s = false := by
      unfold actvB
      rw [if_pos hr]
    rw [if_pos hr, ha, hv, hc, hl]
    simp
  · rw [if_neg hr]
    have ha : actvB P x y s = (capTo x y s || loadTo x y s || x.e.actv y s) := by
      unfold actvB
      rw [if_neg hr]
      by_cases hf : (capTo x y s || loadTo x y s) = true
      · rw [if_pos hf, hf]
        rfl
      · rw [if_neg hf]
        simp only [Bool.not_eq_true] at hf
        rw [hf]
        rfl
    rw [ha]
    cases hc : capTo x y s
    · cases hl : loadTo x y s
      · simp
      · have he := fill_emptyY x y hW y s (by rw [hc, hl]; rfl)
        rw [he]
        simp
    · have hl := cap_load_exclY x y hW y s s hc
      have he := fill_emptyY x y hW y s (by rw [hc]; rfl)
      rw [hl, he]
      simp

theorem buf_balanceY (x : EngB) (y : Lane) (hW : WfY y x) :
    bnum (bufB x y) + (if (x.buf y && !x.e.spareValid y) = true then 1 else 0)
      = bnum (x.buf y) + (if capBuf x y = true then 1 else 0) := by
  unfold bufB
  cases hc : capBuf x y
  · simp only [Bool.false_eq_true, if_false]
    cases hl : (x.buf y && !x.e.spareValid y)
    · simp only [Bool.false_eq_true, if_false]
    · simp only [if_true]
      have hb : x.buf y = true := by
        simp only [Bool.and_eq_true] at hl
        exact hl.1
      rw [hb]
      rfl
  · obtain ⟨hpc, hlp, _, _⟩ := capBuf_spec x y hc
    have hb : x.buf y = false := by
      rw [hlp]
      exact hW.fnb (by rw [hpc]; decide)
    rw [hb]
    rfl

/-- **Conservation, one cycle**, on `WfY`. -/
theorem held_stepY (x : EngB) (y : Lane) (hW : WfY y x) :
    (stepB P win usb sreq x).held y + (if IsRet P y x.e then 1 else 0)
      = x.held y + (if Hit y x.e then 1 else 0) := by
  have h0 := slot_balanceY P x y hW false
  have h1 := slot_balanceY P x y hW true
  have hc := cap_sum x y
  have hl := load_sum x y
  have hb := buf_balanceY x y hW
  have hr := ret_split P x y
  rw [stepB_held, held_def]
  omega

/-- **The head bridge**, on `WfY`. -/
theorem head_of_heldY (x : EngB) (y : Lane) (hW : WfY y x) (h : 1 ≤ x.held y) :
    x.e.headValid y = true := by
  cases hh : x.e.headValid y
  · exfalso
    have hs := hW.hf hh
    have hb : x.buf y = false := by
      cases hb : x.buf y
      · rfl
      · have := hW.bh hb
        rw [hh] at this
        cases this
    rw [held_def, hb] at h
    unfold Engine.headValid at hh
    unfold Engine.spareValid at hs
    cases hsel : x.e.sel y
    · rw [hsel] at hh hs
      have hs' : x.e.actv y true = false := by simpa using hs
      rw [hh, hs'] at h
      simp [bnum] at h
    · rw [hsel] at hh hs
      have hs' : x.e.actv y false = false := by simpa using hs
      rw [hh, hs'] at h
      simp [bnum] at h
  · rfl

/-- **The want survives until served**, on `WfY` (BufEng's `want_stepB` reads `disp` only). -/
theorem want_stepY (y : Lane) (x : EngB) (hW : WfY y x) (hw : x.e.wantFetch y = true)
    (hb : x.buf y = false) (hn : ¬Hit y x.e) :
    (stepB P win usb sreq x).e.wantFetch y = true ∧ (stepB P win usb sreq x).buf y = false := by
  have hn' : ¬(x.e.pst = .cap ∧ y = x.e.pl) := fun h => hn ⟨h.1, h.2.symm⟩
  have hcap : ∀ s, capTo x y s = false := fun s => by
    cases h : capTo x y s
    · rfl
    · exact absurd (capTo_cap x y s h) hn'
  have hld : ∀ s, loadTo x y s = false := fun s => loadTo_off x y s hb
  refine ⟨?_, ?_⟩
  · have hact : ∀ s, actvB P x y s = actvNext P x.e y s := fun s => by
      unfold actvB actvNext
      rw [hcap, hld]
      by_cases hr : x.e.st = .wb ∧ y = x.e.cur ∧ s = x.e.sel x.e.cur ∧ P.ret x.e.now x.e.cur = true
      · rw [if_pos hr, if_pos hr]
      · rw [if_neg hr, if_neg hr, if_neg (show ¬((false || false) = true) by decide),
          if_neg (fun h' => hn' ⟨h'.1, h'.2.1⟩)]
    have hnpf : ∀ s, npfB P x y s = x.e.npf y s := fun s => by
      unfold npfB
      rw [hcap, hld]
      simp
    show (!actvB P x y (selNext P x.e y) ||
          (!actvB P x y (!selNext P x.e y) && !npfB P x y (selNext P x.e y))) = true
    by_cases hr : x.e.st = .wb ∧ y = x.e.cur ∧ P.ret x.e.now x.e.cur = true
    · have hv : x.e.headValid y = true := by
        have := hW.disp (by rw [hr.1]; decide)
        rw [← hr.2.1] at this
        exact this
      have hsel : selNext P x.e y = !x.e.sel y := by
        unfold selNext
        rw [if_pos hr]
      have hsp : x.e.actv y (!x.e.sel y) = false := by
        unfold Engine.wantFetch Engine.headValid Engine.spareValid at hw
        unfold Engine.headValid at hv
        rw [hv] at hw
        cases h1 : x.e.actv y (!x.e.sel y)
        · rfl
        · rw [h1] at hw
          simp at hw
      have hnew : actvB P x y (!x.e.sel y) = false := by
        rw [hact]
        unfold actvNext
        rw [if_neg (fun h' => by
          have := h'.2.2.1
          rw [← hr.2.1] at this
          cases hs : x.e.sel y <;> rw [hs] at this <;> cases this),
          if_neg (fun h' => hn' ⟨h'.1, h'.2.1⟩), hsp]
      rw [hsel, hnew]
      rfl
    · have hsel : selNext P x.e y = x.e.sel y := by
        unfold selNext
        rw [if_neg hr]
      have hsame : ∀ s, actvB P x y s = x.e.actv y s := fun s => by
        rw [hact]
        unfold actvNext
        rw [if_neg (fun h' => hr ⟨h'.1, h'.2.1, h'.2.2.2⟩),
          if_neg (fun h' => hn' ⟨h'.1, h'.2.1⟩)]
      rw [hsel, hsame, hsame, hnpf]
      exact hw
  · show bufB x y = false
    unfold bufB
    rw [capBuf_off x y hn', hb]
    simp

/-- **The bridge into the hold**, on `WfY`. -/
theorem held_le_oneY (x : EngB) (y : Lane) (hW : WfY y x) (h : x.held y ≤ 1) :
    x.buf y = false ∧ 1 ≤ x.e.owed y := by
  have hb : x.buf y = false := by
    cases hb : x.buf y
    · rfl
    · exfalso
      have hv := hW.bh hb
      rw [held_def, hb] at h
      unfold Engine.headValid at hv
      cases hs : x.e.sel y <;> rw [hs] at hv <;> rw [hv] at h <;> simp [bnum] at h
  refine ⟨hb, ?_⟩
  rw [held_def, hb] at h
  unfold Engine.owed
  cases h0 : x.e.actv y false <;> cases h1 : x.e.actv y true <;> simp [h0, h1, bnum] at h ⊢

end

#print axioms WfB.toY
#print axioms held_stepY
#print axioms head_of_heldY
#print axioms want_stepY
#print axioms held_le_oneY

end JLane
