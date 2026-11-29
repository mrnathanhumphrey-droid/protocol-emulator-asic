import JLane.K6Spec
import JLane.RtlRun
/-!
# K6's quiet lemmas (S0), apart from K6's step (S5a, 11-29)

Where nothing K6-specific fires, K6's step is BufEng's flush step (`stepBK6_quiet`) and armed step
(`stepBT6_quiet`) -- the simulations `simK_step` / `simT_step` at the empty renaming. They are the
only K6 results that go through the renaming, so they sit here and the rest of K6 imports the
RTL's step alone (`RtlStepK`).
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

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane)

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
  have hs : X.survK fl tm k = false := by
    cases h : X.survK fl tm k
    · rfl
    · exfalso
      unfold EngBK.survK at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      exact hsurv _ h.1.1.1 h.1.2 rfl h.1.1.2 h.2
  have hZ : stepBK6 P win usb sreq ftw fl tm pet k X
      = stepBKKR P win usb sreq (nwK ftw X) fl tm pet k X := by
    unfold stepBK6
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
  rw [hZ, nwK_false ftw X hn]
  exact hK

variable (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

theorem keepTs_untag (keep : Lane → Bool) (X0 X : EngBK) :
    (EngBK.keepTs keep X0 X).untag = EngBK.keepTs keep X0 X.untag := rfl

/-- **The quiet lemma, armed level**: off K6's cases the new armed step is `stepBT`. -/
theorem stepBT6_quiet (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hW : WfBK A.X)
    (hQ : A.X.Quiet6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).untagA
      = (stepBT P win usb sreq isArm edge k A).untagA := by
  have hK := stepBK6_quiet P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X
    hW hQ
  apply EngBA.ext'
  · show (EngBK.keepTs (A.tmo win) A.X
        (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X)).untag
      = (EngBK.keepTs (A.tmo win) A.X
        (stepBKK P (winA win A.armed) usb sreq (A.ends win) k A.X)).untag
    rw [keepTs_untag, keepTs_untag, hK]
  · rfl
  · rfl

end

end JLane
