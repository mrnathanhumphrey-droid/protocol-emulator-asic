import JLane.K6Ord
/-!
# Option 2, stage S2 -- the flush and armed layers on K6's placement

The armed run on the new step (`K6Spec.stepBT6`: `ArmT.stepBT`'s shape -- the armed mask, the
flush set the arming ends, a timeout keeping `ts` / `reb` -- over `stepBK6`). Here:

* **the timeout's `ts` keep is neutral**: `Wf6` and `Ord6` read neither `ts` nor `reb`
  (`wf6_keepTs`, `ord6_keepTs`);
* **`ArmB`**, an invariant of the armed run: a lane with an empty head behind a valid spare is
  armed (`w1`: the no-swap writeback arms it), and a lane in shape (B) is armed (`w2`) -- so
  the order's dispatch premise `OkOrd.disp` is DISCHARGED by the armed mask (`okOrd_of_armB`:
  `winA` never names an armed lane);
* **K3 on K6's placement, the edge**: when the kept word is the spare-held edge word, the select
  flips to it (`edge_flip`, `edge_flip_ord`: in the edge-first window the edge word, index `nr`,
  is the spare);
* `invA_step` / `invA_run`: `Wf6`, `Ord6` and `ArmB` together on the armed run.

Premises (`OkA`): `Ok6B` under the armed mask with the arming ends as the flush set; K6's
timeout keep (`keepT`); an FT ARM writeback (`ftw`) is an arming (`armft`: `ft_k6` reads the
ARM's opcode, `a_mod[1]`); and `fillE` -- **a word filed into the spare behind an empty head is
for an armed lane** (the edge word reaches the spare behind an empty head only after its ARM's
writeback has armed the lane; before it, the ARM itself is the head; K6's placement, agent 1
11-24).
-/
namespace JLane

theorem wf6_keepTs (keep : Lane → Bool) (X0 X : EngBK) (h : Wf6 X) :
    Wf6 (EngBK.keepTs keep X0 X) := by
  have hb : (EngBK.keepTs keep X0 X).base.e.pst = X.base.e.pst ∧
      (EngBK.keepTs keep X0 X).base.pb = X.base.pb ∧
      (EngBK.keepTs keep X0 X).base.e.actv = X.base.e.actv ∧
      (EngBK.keepTs keep X0 X).base.e.pl = X.base.e.pl ∧
      (EngBK.keepTs keep X0 X).base.e.pslot = X.base.e.pslot := by
    unfold EngBK.base EngBK.keepTs
    cases X.pkill <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  exact { disp := h.disp, hf := h.hf
          fe := fun hne hpb => by
            rw [b1] at hne; rw [b2] at hpb; rw [b3, b4, b5]; exact h.fe hne hpb
          fnb := h.fnb, bh := h.bh
          sf := fun hne hpb hsp => by
            rw [b1] at hne; rw [b2] at hpb; exact h.sf hne hpb hsp
          ki := h.ki }

theorem ord6_keepTs (keep : Lane → Bool) (X0 X : EngBK) (h : Ord6 X) :
    Ord6 (EngBK.keepTs keep X0 X) :=
  ⟨h.ol, h.o3, h.o4, h.o5⟩

/-- **The armed run's window invariant.** -/
structure ArmB (A : EngBA) : Prop where
  w1 : ∀ l, A.X.x.e.headValid l = false → A.X.x.e.spareValid l = true → A.armed l = true
  w2 : ∀ l, ShapeB A.X l → A.armed l = true

/-- **The dispatch premise, discharged**: the masked dispatcher never names an armed lane, and a
lane in shape (B) is armed. -/
theorem okOrd_disp_of_armB (win : Engine → Option Lane) (A : EngBA) (hA : ArmB A) :
    ∀ w, winA win A.armed A.X.x.e = some w → ¬ShapeB A.X w :=
  fun w hw hB => winA_not_armed win A.armed _ w (hA.w2 w hB) hw

/-! ### K3 on K6's placement: the edge flips the select to the spare-held edge word -/

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat)

theorem edge_flip (X : EngBK) (l : Lane) (hfl : fl l = true)
    (hs : X.base.inSlot l (k l) (!X.x.e.sel l) = true)
    (hh : X.base.inSlot l (k l) (X.x.e.sel l) = false) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel l = !X.x.e.sel l := by
  rw [z_sel, hfl]
  simp only [↓reduceIte]
  unfold keepSlot
  cases hS : X.x.e.sel l
  · rw [hS] at hs; simp only [Bool.not_false] at hs; rw [if_pos hs]; rfl
  · rw [hS] at hs hh; simp only [Bool.not_true] at hs
    rw [if_neg (by rw [hh]; decide), if_pos hs]; rfl

/-- **In the edge-first window the edge flips the select**: a lane whose spare holds its oldest
unretired word (`nr`: shape (B), or shape (A) with the head empty) and whose kept index is `nr`
(K3(a), `KeepOk`) has the spare-held edge word as its head after the edge. -/
theorem edge_flip_ord (X : EngBK) (hR : Ord6 X) (l : Lane) (hfl : fl l = true)
    (hsp : X.x.e.spareValid l = true)
    (hwin : X.x.e.headValid l = false ∨ ShapeB X l) (hk : k l = X.x.nr l) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel l = !X.x.e.sel l := by
  have hSp : X.x.sq l (!X.x.e.sel l) = X.x.nr l := by
    rcases hwin with hh | hB
    · rcases hR.ol l with ⟨-, h2⟩ | hB
      · rw [h2 hsp, hh]; rfl
      · rw [hB.1] at hh; cases hh
    · exact hB.2.2.2.2
  apply edge_flip P win usb sreq ftw fl tm pet k X l hfl
  · unfold EngB.inSlot; rw [base_e, base_sq6, hk, hSp]
    have : X.x.e.actv l (!X.x.e.sel l) = true := hsp
    rw [this, Bool.true_and]
    exact decide_eq_true rfl
  · unfold EngB.inSlot; rw [base_e, base_sq6, hk]
    rcases hwin with hh | hB
    · have : X.x.e.actv l (X.x.e.sel l) = false := hh
      rw [this, Bool.false_and]
    · rw [hB.2.2.2.1]
      have : decide (X.x.nr l + 1 = X.x.nr l) = false := decide_eq_false (by omega)
      rw [this, Bool.and_false]

end

/-! ### The armed run -/

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat)

/-- **The armed run's premises.** -/
structure OkA (A : EngBA) : Prop where
  base  : Ok6B P (winA win A.armed) usb sreq ftw (A.ends win) pet A.X
  keepT : ∀ l, A.ends win l = true → A.tmo win l = true → A.X.x.e.headValid l = true →
    A.X.x.sq l (A.X.x.e.sel l) = k l
  armft : ∀ l, ftw l = true → A.arms P isArm l = true
  fillE : ∀ l, A.X.x.e.headValid l = false → A.X.fill6 l (!A.X.x.e.sel l) = true →
    A.armed l = true

theorem stepBT6_X (A : EngBA) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X = EngBK.keepTs (A.tmo win) A.X
      (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X) := rfl

theorem stepBT6_armed (A : EngBA) (l : Lane) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).armed l =
      (if A.ends win l = true then false
       else if A.arms P isArm l = true then true else A.armed l) := rfl

/-- `ArmB` survives a cycle of the armed run. -/
theorem armB_step (A : EngBA) (hW : Wf6 A.X) (hR : Ord6 A.X) (hA : ArmB A)
    (hO : OkA P win usb sreq isArm ftw pet k A) :
    ArmB (stepBT6 P win usb sreq isArm edge ftw pet k A) := by
  have hO6 : Ok6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X :=
    ⟨hO.base.hok, hO.base.hftw, hO.base.flok, hO.base.hbr1, hO.base.tgi, hO.base.scap,
     hO.base.siss, surv_of_ord (A.ends win) (A.tmo win) k A.X hW hR hO.keepT⟩
  -- the armed flag after the cycle, for a lane whose arming does not end
  have harm : ∀ l, A.ends win l = false → (A.armed l = true ∨ A.arms P isArm l = true) →
      (stepBT6 P win usb sreq isArm edge ftw pet k A).armed l = true := by
    intro l he h
    rw [stepBT6_armed, he]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h with h | h
    · split <;> simp_all
    · rw [if_pos h]
  -- an ending lane keeps one slot at most: its spare is empty after the cycle
  have hend : ∀ l, A.ends win l = true →
      (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.actv l
        (!(stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.sel l)
        = false := by
    intro l he
    rw [z_sel, he, z_actv, he]
    simp
  constructor
  · intro l hh hs
    have hh' := hh; have hs' := hs
    rw [stepBT6_X] at hh' hs'
    unfold Engine.headValid at hh'
    unfold Engine.spareValid at hs'
    change (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.actv l
      ((stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.sel l)
      = false at hh'
    change (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.actv l
      (!(stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.sel l)
      = true at hs'
    cases he : A.ends win l
    case true => rw [hend l he] at hs'; cases hs'
    case false =>
      apply harm l he
      rcases zsel_cases P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X hO6 l
          he with ⟨hnw, -, -⟩ | ⟨-, hRt, hsl⟩ | ⟨-, hRt, hsl⟩
      · exact Or.inr (hO.armft l (nwK_spec ftw A.X l hnw).1)
      · exfalso
        rw [hsl, Bool.not_not, zact_ret _ _ _ _ _ _ _ _ _ A.X l _ he
          (retslot P A.X l _ hRt rfl)] at hs'
        cases hs'
      · rw [hsl] at hh' hs'
        have hnr : ∀ s, ¬(A.X.x.e.st = .wb ∧ l = A.X.x.e.cur ∧ s = A.X.x.e.sel A.X.x.e.cur ∧
            P.ret A.X.x.e.now A.X.x.e.cur = true) := fun _ h => hRt ⟨h.1, h.2.1, h.2.2.2⟩
        have hho : A.X.x.e.headValid l = false := by
          cases h : A.X.x.e.headValid l
          · rfl
          · rw [zact_old _ _ _ _ _ _ _ _ _ A.X hW l _ he (hnr _) h] at hh'; cases hh'
        rcases zact_new _ _ _ _ _ _ _ _ _ A.X l _ he hs' with hf | hold
        · exact Or.inl (hO.fillE l hho hf)
        · exact Or.inl (hA.w1 l hho hold)
  · intro l hB
    have hB' := hB
    unfold ShapeB at hB'
    rw [stepBT6_X] at hB'
    obtain ⟨hh', hs', -, hq1, hq2⟩ := hB'
    unfold Engine.headValid at hh'
    unfold Engine.spareValid at hs'
    change (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.actv l
      ((stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.sel l)
      = true at hh'
    change (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.actv l
      (!(stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.sel l)
      = true at hs'
    change (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.sq l
      ((stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.e.sel l)
      = (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.nr l + 1
      at hq1
    cases he : A.ends win l
    case true => rw [hend l he] at hs'; cases hs'
    case false =>
      apply harm l he
      rcases zsel_cases P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X hO6 l
          he with ⟨-, hRt, hsl⟩ | ⟨-, hRt, hsl⟩ | ⟨-, hRt, hsl⟩
      · exfalso
        rw [hsl, zact_ret _ _ _ _ _ _ _ _ _ A.X l _ he (retslot P A.X l _ hRt rfl)] at hh'
        cases hh'
      · exfalso
        rw [hsl, Bool.not_not, zact_ret _ _ _ _ _ _ _ _ _ A.X l _ he
          (retslot P A.X l _ hRt rfl)] at hs'
        cases hs'
      · rw [hsl] at hh' hs' hq1
        rw [z_nr, nrB_val, if_neg hRt, Nat.add_zero] at hq1
        rcases hR.ol l with ⟨hA1, -⟩ | hBo
        · cases hho : A.X.x.e.actv l (A.X.x.e.sel l)
          · cases hso : A.X.x.e.actv l (!A.X.x.e.sel l)
            · exfalso
              have a := zact_new _ _ _ _ _ _ _ _ _ A.X l _ he hh'
              have b := zact_new _ _ _ _ _ _ _ _ _ A.X l _ he hs'
              rw [hho] at a; rw [hso] at b
              simp only [Bool.false_eq_true, or_false] at a b
              exact fill_one A.X hW l _ a b
            · exact Or.inl (hA.w1 l hho hso)
          · exfalso
            rw [zsq_keep _ _ _ _ _ _ _ _ _ A.X hW l _ he hho, hA1 hho] at hq1
            omega
        · exact Or.inl (hA.w2 l hBo)

/-- **Well-formedness, fetch order and the window invariant on the armed run, one cycle.** -/
theorem invA_step (A : EngBA) (hW : Wf6 A.X) (hR : Ord6 A.X) (hA : ArmB A)
    (hO : OkA P win usb sreq isArm ftw pet k A) :
    Wf6 (stepBT6 P win usb sreq isArm edge ftw pet k A).X ∧
      Ord6 (stepBT6 P win usb sreq isArm edge ftw pet k A).X ∧
      ArmB (stepBT6 P win usb sreq isArm edge ftw pet k A) := by
  have hD : OkOrd (winA win A.armed) (A.ends win) (A.tmo win) k A.X :=
    ⟨okOrd_disp_of_armB win A hA, hO.keepT⟩
  have h := inv6_step P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X hW hR
    hO.base hD
  rw [stepBT6_X]
  exact ⟨wf6_keepTs _ _ _ h.1, ord6_keepTs _ _ _ h.2,
    armB_step P win usb sreq isArm edge ftw pet k A hW hR hA hO⟩

/-- `n` cycles of the armed run on K6's placement, its inputs read by time. -/
def runBT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) :
    Nat → EngBA → EngBA
  | 0, A => A
  | n + 1, A => runBT6 ftwt pett kt n
      (stepBT6 P win usb sreq isArm edge (ftwt A.X.x.e.now) (pett A.X.x.e.now) (kt A.X.x.e.now) A)

/-- **Along the armed run.** -/
theorem invA_run (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) :
    ∀ (n : Nat) (A : EngBA), Wf6 A.X → Ord6 A.X → ArmB A →
      (∀ j, j < n → OkA P win usb sreq isArm
        (ftwt (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.now)
        (pett (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.now)
        (kt (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.now)
        (runBT6 P win usb sreq isArm edge ftwt pett kt j A)) →
      Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt n A).X ∧
        Ord6 (runBT6 P win usb sreq isArm edge ftwt pett kt n A).X ∧
        ArmB (runBT6 P win usb sreq isArm edge ftwt pett kt n A)
  | 0, _, hW, hR, hA, _ => ⟨hW, hR, hA⟩
  | n + 1, A, hW, hR, hA, hO => by
    have h1 := invA_step P win usb sreq isArm edge (ftwt A.X.x.e.now) (pett A.X.x.e.now)
      (kt A.X.x.e.now) A hW hR hA (hO 0 (Nat.succ_pos n))
    exact invA_run ftwt pett kt n _ h1.1 h1.2.1 h1.2.2
      (fun j hj => hO (j + 1) (Nat.succ_lt_succ hj))

/-- A run starts in the window invariant: primed (HeadFirst), each head the lane's oldest word
(BufEng's order at the start), nothing in the window. -/
theorem armB_init (A : EngBA)
    (hHF : ∀ l, A.X.x.e.headValid l = false → A.X.x.e.spareValid l = false)
    (hH : ∀ l, A.X.x.e.headValid l = true → A.X.x.sq l (A.X.x.e.sel l) = A.X.x.nr l) :
    ArmB A := by
  constructor
  · intro l hh hs; rw [hHF l hh] at hs; cases hs
  · intro l hB
    exfalso
    have h1 := hH l hB.1
    have h2 := hB.2.2.2.1
    omega

end

#print axioms invA_step
#print axioms invA_run
#print axioms edge_flip_ord
#print axioms edge_flip
#print axioms armB_step

end JLane
