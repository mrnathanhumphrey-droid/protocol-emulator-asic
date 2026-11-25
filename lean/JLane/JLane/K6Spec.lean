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

/-- **K5's survive this cycle**: a timeout flush of the in-flight lane whose fetch carries the
kept word (index `k`) in P_REQ / P_WAIT -- the RTL lets it land (4141). -/
def EngBK.survK (fl tm : Lane → Bool) (k : Lane → Nat) (X : EngBK) : Bool :=
  fl X.x.e.pl && (decide (X.x.e.pst = .req) || decide (X.x.e.pst = .wait)) && tm X.x.e.pl &&
    decide (X.x.psq = k X.x.e.pl)

/-- **The flush step on K6's placement**: the RTL's flush step with `nw` = `nwK`. At K5's survive
the in-flight fetch's GHOST index is relabelled the lane's next retirement index, as the flush
relabels a kept word in a slot (`sq := nr`); the RTL carries no index, so its behaviour is
unchanged (S1b, the order invariant). -/
def stepBK6 (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat) (X : EngBK) : EngBK :=
  let Z := stepBKKR P win usb sreq (nwK ftw X) fl tm pet k X
  { Z with x := { Z.x with
      psq := if X.survK fl tm k = true then Z.x.nr X.x.e.pl else Z.x.psq } }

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

/-- **The armed step on K6's placement** (both FT paths): `ArmT.stepBT`'s shape -- the dispatcher
masked by `armed`, the flush set the arming ends (edge or timeout), a timeout keeping `ts` /
`reb` -- with the flush step `stepBK6` (the RTL's flush step, no-swap = `nwK`, K5's survive
relabelled). S2 (11-24): it replaced the alias of `RtlRun.stepBTR` so the armed run carries the
relabel. -/
def stepBT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) : EngBA :=
  { X := EngBK.keepTs (A.tmo win) A.X
      (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X)
    armed := fun l => if A.ends win l = true then false
      else if A.arms P isArm l = true then true else A.armed l
    armE := fun l => if A.arms P isArm l = true then edge A.X.x.e.now l else A.armE l }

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
