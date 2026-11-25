import JLane.RtlRun
/-!
# Option 2, stage S0 -- the spec engine on K6's placement (Wilson 11-24, item 4)

Wilson 11-24 (option 2, deadline: before the buffer is the configuration of record, with L3): the
spec engine moves to K6's placement and the renaming (`SwapRen.ren`) retires. S0 is the new step
and its quiet lemma; nothing downstream is re-pointed yet (S1-S5).

* **The step.** `stepBK6` is the RTL's flush step `SwapRenK.stepBKKR` -- BufEng's buffered step
  with the RTL's corrections: the head-first load and refill on the physical head (`stepBR`), rule
  1's tagged filing (`rule1`), K5 per path (`tm`) -- with the no-swap decision no longer a free run
  input: `nwK ftw X l = ftw l && X.ftk6 l`, agent 1's `ft_k6` computed on the state at an FT ARM's
  writeback (`ftw`, abstract like `isArm`). `stepBT6` is the same on the armed run (`stepBTR`).
* **The quiet lemma.** Where nothing K6-specific fires this cycle -- no FT writeback chooses the
  no-swap (`nwK` all false), no timeout meets its kept word in flight (K5's survive case), no
  tagged filing differs from BufEng's (`R1Quiet`) -- on a well-formed state (`WfBK`: in particular
  a buffered word only behind a valid head) the new step IS BufEng's flush step `stepBKK` (resp.
  `stepBT`), the ghost tags aside. Proofs about the spec engine's non-FT behaviour carry over
  through this one lemma: `stepBK6_quiet`, `stepBT6_quiet`. They are the simulations
  `simK_step` / `simT_step` at the empty renaming, where every renaming premise is vacuous.

What is NOT quiet -- an armed no-swap lane (its head empty while the spare holds the edge word),
2b's refill past it, 3b's requester on it, K5's survive -- is S1's invariants and S2's layers.
-/
namespace JLane

/-! ### The empty renaming is the identity -/

theorem renE_of_false (ns : Lane → Bool) (e : Engine) (h : ∀ l, ns l = false) : renE ns e = e := by
  cases e
  unfold renE
  congr
  funext l
  simp [h l]

theorem ren_of_false (ns : Lane → Bool) (x : EngB) (h : ∀ l, ns l = false) : ren ns x = x := by
  unfold ren
  rw [renE_of_false ns x.e h]

theorem renK_of_false (ns : Lane → Bool) (X : EngBK) (h : ∀ l, ns l = false) : renK ns X = X := by
  unfold renK
  rw [ren_of_false ns X.x h]

theorem renA_of_false (ns : Lane → Bool) (A : EngBA) (h : ∀ l, ns l = false) : renA ns A = A := by
  unfold renA
  rw [renK_of_false ns A.X h]

/-! ### The step on K6's placement -/

/-- **The no-swap decision on the state**: at an FT ARM's writeback of `l` (`ftw l`), agent 1's
`ft_k6` (`EngBK.ftk6`: the spare neither holds nor is receiving an untagged word). -/
def nwK (ftw : Lane → Bool) (X : EngBK) (l : Lane) : Bool := ftw l && X.ftk6 l

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane)

/-- **The flush step on K6's placement**: the RTL's flush step with `nw` = `nwK`. -/
def stepBK6 (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat) (X : EngBK) : EngBK :=
  stepBKKR P win usb sreq (nwK ftw X) fl tm pet k X

/-- Nothing K6-specific fires this cycle. -/
def EngBK.Quiet6 (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat) (X : EngBK) : Prop :=
  (∀ l, nwK ftw X l = false) ∧
    (∀ l, fl l = true → tm l = true → X.x.e.pl = l →
      (X.x.e.pst = .req ∨ X.x.e.pst = .wait) → X.x.psq ≠ k l) ∧
    X.R1Quiet pet (stepBR P win usb sreq (fun _ => false) X.base)

theorem nwK_false (ftw : Lane → Bool) (X : EngBK) (h : ∀ l, nwK ftw X l = false) :
    nwK ftw X = fun _ => false := funext h

/-- **The quiet lemma, flush level**: off K6's cases the new step is BufEng's flush step. -/
theorem stepBK6_quiet (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat) (X : EngBK)
    (hW : WfBK X) (hQ : X.Quiet6 P win usb sreq ftw fl tm pet k) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).untag = (stepBKK P win usb sreq fl k X).untag := by
  obtain ⟨hn, hsurv, hq⟩ := hQ
  have hns : ∀ l, (fun _ : Lane => false) l = false := fun _ => rfl
  have hK := simK_step P win usb sreq (fun _ => false) (fun _ => false) fl tm pet k X hW
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h)
    (by rw [ren_of_false _ _ hns]) (fun _ h => by simp at h)
    (by rw [renE_of_false _ _ hns]) (fun _ h => by simp at h)
    (fun f _ => ⟨by rw [renE_of_false _ _ hns], fun _ h => by simp at h⟩)
    (by rw [renE_of_false _ _ hns]) (fun _ _ h => by simp at h) hsurv
    (by rw [renK_of_false _ _ hns]; exact hq)
  rw [renK_of_false _ _ hns] at hK
  have hns' : ∀ l, (((fun _ : Lane => false) l || (fun _ : Lane => false) l) && !fl l) = false :=
    fun _ => by simp
  rw [renK_of_false _ _ hns'] at hK
  unfold stepBK6
  rw [nwK_false ftw X hn]
  exact hK

variable (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **The armed step on K6's placement** (both FT paths): `stepBTR` with `nw` = `nwK`. -/
def stepBT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) : EngBA :=
  stepBTR P win usb sreq isArm edge (nwK ftw A.X) pet k A

/-- **The quiet lemma, armed level**: off K6's cases the new armed step is `stepBT`. -/
theorem stepBT6_quiet (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hW : WfBK A.X)
    (hQ : A.X.Quiet6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).untagA
      = (stepBT P win usb sreq isArm edge k A).untagA := by
  obtain ⟨hn, hsurv, hq⟩ := hQ
  have hns : ∀ l, (fun _ : Lane => false) l = false := fun _ => rfl
  have hT := simT_step P win usb sreq isArm edge (fun _ => false) (fun _ => false) pet k A hW
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (by rw [ren_of_false _ _ hns]) (fun _ h => by simp at h)
    (by rw [renE_of_false _ _ hns])
    (fun f _ => ⟨by rw [renE_of_false _ _ hns], fun _ h => by simp at h⟩)
    (by rw [renE_of_false _ _ hns]) (by rw [ren_of_false _ _ hns])
    (fun _ _ h => by simp at h) hsurv
    (by rw [renK_of_false _ _ hns]; exact hq)
  rw [renA_of_false _ _ hns] at hT
  have hns' : ∀ l, (((fun _ : Lane => false) l || (fun _ : Lane => false) l) && !A.ends win l) = false :=
    fun _ => by simp
  rw [renA_of_false _ _ hns'] at hT
  unfold stepBT6
  rw [nwK_false ftw A.X hn]
  exact hT

end

end JLane
