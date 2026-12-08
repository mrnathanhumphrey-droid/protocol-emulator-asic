import JLane.K6Spec
/-!
# K6's quiet lemmas (S0), apart from K6's step (S5a, 11-29)

Where nothing K6-specific fires, K6's step is BufEng's flush step (`stepBK6_quiet`) and armed step
(`stepBT6_quiet`). Until 12-08 these went through the renaming's simulations (`SwapRen.sim_step`,
`SwapRenK.simK_step`) at the empty renaming; the renaming is retired (stage 2, Nathan's go), and
they rest on `stepBR_none` here: with no no-swap writeback the RTL's buffered step IS BufEng's
(`sim_step`'s content at the empty renaming, the renaming taken out).
-/
namespace JLane

/-- The armed state with the ghost tags cleared. -/
def EngBA.untagA (A : EngBA) : EngBA := { A with X := A.X.untag }

/-! ### With no no-swap, the RTL's step is BufEng's -/

/-- The RTL's head-first load is BufEng's spare load: a buffered word sits behind a valid head
(`WfB.bh`), so the empty slot it loads into is the spare. -/
theorem loadToR_none (x : EngB) (hW : WfB x) (l : Lane) (s : Slot) :
    loadToR x l s = loadTo x l s := by
  unfold loadToR loadTo
  cases hb : x.buf l with
  | false => simp
  | true =>
    have hv : x.e.headValid l = true := hW.bh l hb
    rw [hv]
    cases hs : decide (s = !x.e.sel l) <;> simp_all

/-- **The RTL's step with no no-swap writeback is BufEng's step.** -/
theorem stepBR_none (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
    (sreq : EngB → Option Lane) (x : EngB) (hW : WfB x) :
    stepBR P win usb sreq (fun _ => false) x = stepB P win usb sreq x := by
  have hld := fun l s => loadToR_none x hW l s
  apply EngB.ext'
  · apply Engine.ext'
    · rfl
    · funext l s
      show actvR P x l s = actvB P x l s
      unfold actvR actvB
      rw [hld l s]
    · funext l
      show selR P (fun _ => false) x l = selNext P x.e l
      simp [selR]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · funext l s
      show npfR P x l s = npfB P x l s
      unfold npfR npfB
      rw [hld l s]
  · funext l
    show bufR x l = bufB x l
    unfold bufR bufB
    rw [hld l true, hld l false]
    congr 1
    unfold loadTo Engine.spareValid
    cases hq : x.e.sel l <;> cases x.buf l <;> simp
  · rfl
  · rfl
  · funext l s
    show sqR x l s = sqB x l s
    unfold sqR sqB
    rw [hld l s]
  · rfl
  · rfl
  · rfl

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
  have hr := rule1_quiet P win usb sreq (fun _ => false) X pet hq
  have hb := stepBR_none P win usb sreq X.base hW.wf
  have hK : (stepBKKR P win usb sreq (fun _ => false) fl tm pet k X).untag
      = (stepBKK P win usb sreq fl k X).untag := by
    apply EngBK.ext'
    · show (stepBKKR P win usb sreq (fun _ => false) fl tm pet k X).x
          = (stepBKK P win usb sreq fl k X).x
      unfold stepBKKR stepBKK
      simp only []
      rw [hr, hb]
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
