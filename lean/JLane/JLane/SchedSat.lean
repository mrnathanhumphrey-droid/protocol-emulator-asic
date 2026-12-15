import JLane.BPrime
/-!
# The scheduler contract, stated so it can hold

The (b′) scheduler (`BPrimeWin`) only ever picks a lane whose head is valid. So the contract
"an idle cycle with a ready lane names a winner" can only be asked for when some ready lane
**has a valid head**; a released lane whose next word is still being fetched is waiting on its
own refill, not on the scheduler.

* `global_names_ready_unsat`: the unrestricted form (`∀ y e, idle → Ready P y e → win e ≠ none`)
  together with `BPrimeWin` has **no** model once any lane is live. Any theorem that takes both
  holds vacuously. This file is the must-fire for that mistake.
* `NamesReadyValid`: the restricted form (ready **and head valid** → a winner), the contract
  of record.
* `winSat`: a concrete scheduler meeting `BPrimeWin`, `NamesReadyValid`, and "names only live,
  released lanes" at once, so the corrected premises are satisfiable.
-/
namespace JLane

/-- The scheduler names a winner in an idle cycle where some lane is ready **with a valid
head**. Under `BPrimeWin` this is the strongest form that can hold (`global_names_ready_unsat`). -/
def NamesReadyValid (P : Program) (win : Engine → Option Lane) : Prop :=
  ∀ y e, e.st = .idle → Ready P y e → e.headValid y = true → win e ≠ none

/-- An idle engine with every slot empty and every lane released at cycle 0. -/
def emptyEngine (l : Lane) : Engine where
  now := 0
  actv := fun _ _ => false
  sel := fun _ => false
  ts := fun _ => 0
  pst := .scan
  pl := l
  prr := l
  pbr1 := false
  pslot := false
  winq := none
  st := .idle
  cur := l
  npf := fun _ _ => false

/-- **The unrestricted contract cannot hold together with (b′).** With a live lane `l`, the
empty engine has `l` ready, so the unrestricted contract demands a winner, and (b′) demands
that winner's head be valid; every head is empty. -/
theorem global_names_ready_unsat (P : Program) (l : Lane) (hl : P.live l = true)
    (win : Engine → Option Lane)
    (hws : ∀ y e, e.st = .idle → Ready P y e → win e ≠ none) (hb : BPrimeWin win) : False := by
  have hne := hws l (emptyEngine l) rfl ⟨hl, Nat.le_refl 0⟩
  cases hw : win (emptyEngine l) with
  | none => exact hne hw
  | some w =>
    have hv := hb (emptyEngine l) w hw
    simp [Engine.headValid, emptyEngine] at hv

/-- The candidate test: live, released, head valid. -/
def satCand (P : Program) (e : Engine) (l : Lane) : Bool :=
  P.live l && decide (e.ts l ≤ e.now) && e.headValid l

/-- A concrete (b′) scheduler: in an idle cycle, the first candidate lane; otherwise none. -/
def winSat (P : Program) (e : Engine) : Option Lane :=
  if e.st = .idle then (List.finRange K).find? (satCand P e) else none

theorem winSat_cand (P : Program) (e : Engine) (w : Lane) (h : winSat P e = some w) :
    satCand P e w = true := by
  unfold winSat at h
  split at h
  · exact List.find?_some h
  · cases h

/-- `winSat` meets (b′). -/
theorem winSat_bprime (P : Program) : BPrimeWin (winSat P) := by
  intro e w h
  have hc := winSat_cand P e w h
  simp [satCand] at hc
  exact hc.2

/-- `winSat` names only live, released lanes (the `hwin` premise). -/
theorem winSat_released (P : Program) (e : Engine) (w : Lane) (h : winSat P e = some w) :
    P.live w = true ∧ e.ts w ≤ e.now := by
  have hc := winSat_cand P e w h
  simp [satCand] at hc
  exact ⟨hc.1.1, hc.1.2⟩

/-- `winSat` meets the restricted contract. -/
theorem winSat_names (P : Program) : NamesReadyValid P (winSat P) := by
  intro y e hst hr hv h
  unfold winSat at h
  rw [if_pos hst] at h
  have hy : satCand P e y = true := by
    simp [satCand, hr.1, hr.2, hv]
  have hnone := List.find?_eq_none.mp h y (List.mem_finRange y)
  rw [hy] at hnone
  exact absurd rfl hnone

/-- **The corrected premises are satisfiable**: one scheduler meets all three at once. -/
theorem sched_contract_sat (P : Program) :
    ∃ win : Engine → Option Lane, BPrimeWin win ∧ NamesReadyValid P win ∧
      ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now :=
  ⟨winSat P, winSat_bprime P, winSat_names P, winSat_released P⟩

#print axioms global_names_ready_unsat
#print axioms sched_contract_sat

end JLane
