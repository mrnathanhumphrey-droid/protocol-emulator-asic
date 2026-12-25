import JLane.K6Wait
/-!
# Option 2, stage S3b -- PC+1 ready by the deadline on K6's run (Wilson 11-25)

S3a (`K6Wait`) bounds the port's wait for lane `y` from an empty head. Here the capture is shown
to be PC+1 landing in the head, held to the timeout, and the valid head after the timeout's keep
-- `ready_ft_timeout_T`'s conclusion on the armed run of record, with S3a's bound in place of the
requester premises `hq2` / `hold2`.

The window starts at the cycle after the FT ARM's no-swap writeback (`y`'s head empty) and runs
to the timeout at cycle `d`. Within `N = 23 + B` cycles of its start `y`'s head is valid
(`pc1_headT6`): one capture of `y` may be spent first on a fetch already in flight at the start
that is the edge word's (tagged: rule 1 files it into the spare) or killed -- it lands within the
in-flight fetch's remaining cycles (the rank `rem - 1 ≤ 2`); the port is then back at the scan
(rank ≤ 19, `Pass.phi_le_19`), and every later fetch of `y` in the window is untagged and unkilled
(`Clean`), so the next capture fills the head. 2 + 1 + 19 + 1 + B = 23 + B. A buffered untagged
word at the start loads head-first the next cycle (`buf_load6`; agent 1's one-cycle case). The
head then holds to the deadline (the lane is armed: never dispatched, `ArmNCA`), and the
timeout's keep of it (`OkA.keepT`, contract `k6_timeout_keep`) leaves it the valid head with the
kept index (`pc1_readyT6`).

Premises of the window, with what they stand for:
* `hpet` -- no fetch issued for `y` in the window carries the edge word's tag: after the no-swap
  writeback PC+1 is fetched before the edge word (agent 1 11-24, case C: PC+1 first by the round
  robin, the edge word after into the spare) -- contract `k6_pc1_first`;
* `hsp` -- a tagged capture of `y` finds the spare empty (one edge word per arming: rule 1 never
  files a second tagged word behind it) -- contract `edge_tag`;
* `hB` -- the charges to `y` over the window, `L_REFILL` per fetch for another lane in the three
  named kinds (`K6Wait.chargeB_split`): the certificate's price;
* the run's invariants (`Wf6`, `ArmNCA`), the lane armed, no flush of `y` before the deadline.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat)

theorem no_wb_of_empty (X : EngBK) (hW : Wf6 X) (y : Lane) (hh : X.x.e.headValid y = false) :
    ¬(X.x.e.st = .wb ∧ X.x.e.cur = y) := by
  intro h
  have := hW.disp (by rw [h.1]; decide)
  rw [h.2, hh] at this
  exact Bool.noConfusion this

/-- The select of a lane not flushed and not at its own writeback does not move. -/
theorem sel_keep6 (X : EngBK) (y : Lane) (hfl : fl y = false)
    (hnr : ¬(X.x.e.st = .wb ∧ X.x.e.cur = y)) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel y = X.x.e.sel y := by
  rw [z_sel, hfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold selR
  split
  · rw [base_e]
  · unfold selNext
    rw [base_e, if_neg (fun h => hnr ⟨h.1, h.2.1.symm⟩)]

theorem retire_no (X : EngBK) (y : Lane) (s : Slot) (hnr : ¬(X.x.e.st = .wb ∧ X.x.e.cur = y)) :
    ¬(X.base.e.st = .wb ∧ y = X.base.e.cur ∧ s = X.base.e.sel X.base.e.cur ∧
      P.ret X.base.e.now X.base.e.cur = true) := by
  rw [base_e]
  exact fun h => hnr ⟨h.1, h.2.1.symm⟩

/-- **An untagged, unkilled capture of `y` into its empty head fills the head**: a second fetch
lands in the first free place (the head), a first fetch where it was latched -- the head, since
a first fetch in flight into the spare behind an empty head is tagged (`Wf6.sf`). -/
theorem good_hit6 (X : EngBK) (hW : Wf6 X) (y : Lane) (hh : X.x.e.headValid y = false)
    (hfl : fl y = false) (hH : Hit y X.x.e) (hk : X.pkill = false) (hpe : X.pedge = false) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.headValid y = true := by
  have hnr := no_wb_of_empty X hW y hh
  have hsel := sel_keep6 P win usb sreq ftw fl tm pet k X y hfl hnr
  have hkc : X.kc = false := by simp [EngBK.kc, hk]
  have hcR : X.capR y (X.x.e.sel y) = false := by
    simp [EngBK.capR, EngBK.tcS, EngBK.tcB, hpe]
  have hcap : capTo X.base y (X.x.e.sel y) = true := by
    rw [base_nokill X hk]
    unfold capTo
    have hp : X.x.e.pst = .cap := hH.1
    have hl : y = X.x.e.pl := hH.2.symm
    cases hpb : X.x.pb
    · have hps : X.x.e.sel y = X.x.e.pslot := by
        by_cases hq : X.x.e.pslot = X.x.e.sel X.x.e.pl
        · rw [hq, ← hl]
        · exfalso
          have := hW.sf (by rw [base_e, hp]; decide) (by rw [base_nokill X hk]; exact hpb) hq
          rw [← hl, hh, hpe] at this
          simp at this
      simp [hp, ← hl, hps]
    · have hcs : capSlot X.x.e y = some (X.x.e.sel y) := by
        unfold capSlot; rw [hh]; rfl
      simp [hp, ← hl, hcs]
  have hf : X.fill6 y (X.x.e.sel y) = true := by
    unfold EngBK.fill6; rw [hcap, hcR]; simp
  show (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv y
    ((stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel y) = true
  rw [hsel, z_actv, hfl, hkc]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  rw [if_neg (retire_no P X y _ hnr), if_pos hf]

/-- **A buffered untagged word of `y` behind an empty head loads into the head** (the RTL's
head-first load, `loadToR`; agent 1's one-cycle case: PC+1 buffered behind the spare-held edge
word). -/
theorem buf_load6 (X : EngBK) (hW : Wf6 X) (y : Lane) (hh : X.x.e.headValid y = false)
    (hbf : X.x.buf y = true) (hbe : X.bedge y = false) (hfl : fl y = false) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.headValid y = true := by
  have hnr := no_wb_of_empty X hW y hh
  have hsel := sel_keep6 P win usb sreq ftw fl tm pet k X y hfl hnr
  have hcap : capTo X.base y (X.x.e.sel y) = false := by
    cases h : capTo X.base y (X.x.e.sel y)
    · rfl
    · exfalso
      have hc := capTo_cap X.base y _ h
      rw [base_e] at hc
      have := hW.fnb (by rw [hc.1]; decide)
      rw [← hc.2, hbf] at this
      exact Bool.noConfusion this
  have hld : loadToR X.base y (X.x.e.sel y) = true := by
    unfold loadToR
    rw [base_buf, base_e, hbf]
    unfold Engine.headValid at hh
    simp [Engine.headValid, hh]
  have hlR : X.ldR y (X.x.e.sel y) = false := by
    simp [EngBK.ldR, EngBK.tlS, EngBK.tlH, hbe]
  have hf : X.fill6 y (X.x.e.sel y) = true := by
    unfold EngBK.fill6; rw [hld, hlR]; simp
  show (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv y
    ((stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel y) = true
  rw [hsel, z_actv, hfl, hcap]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
  rw [if_neg (retire_no P X y _ hnr), if_pos hf]

/-- **A valid head of a lane not flushed and not at its own writeback stays valid.** -/
theorem head_keep6 (X : EngBK) (hW : Wf6 X) (y : Lane) (hv : X.x.e.headValid y = true)
    (hfl : fl y = false) (hnr : ¬(X.x.e.st = .wb ∧ X.x.e.cur = y)) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.headValid y = true := by
  have hsel := sel_keep6 P win usb sreq ftw fl tm pet k X y hfl hnr
  have hcap : capTo X.base y (X.x.e.sel y) = false := by
    cases h : capTo X.base y (X.x.e.sel y)
    · rfl
    · exfalso
      have := capTo_empty6 X hW y _ h
      rw [base_e] at this
      unfold Engine.headValid at hv
      rw [hv] at this
      exact Bool.noConfusion this
  show (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv y
    ((stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel y) = true
  rw [hsel, z_actv, hfl, hcap]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
  rw [if_neg (retire_no P X y _ hnr)]
  split
  · rfl
  · rw [base_e]; exact hv

/-- **No buffered word appears for `y` behind its empty head**: a second fetch finds the head
free (so not the buffer), and a tagged capture finds the spare empty (`hsp`), so rule 1 files it
into the spare, not the buffer. -/
theorem buf_bad6 (X : EngBK) (y : Lane) (hh : X.x.e.headValid y = false)
    (hb : X.x.buf y = false) (hfl : fl y = false)
    (hsp : X.pedge = true → X.pkill = false → Hit y X.x.e → X.x.e.spareValid y = false) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.buf y = false := by
  rw [z_buf, hfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcb : capBuf X.base y = false := by
    unfold capBuf capSlot
    rw [base_e, hh]
    simp
  have htb : (decide (y = X.x.e.pl) && X.tcB) = false := by
    cases h : (decide (y = X.x.e.pl) && X.tcB)
    · rfl
    · exfalso
      simp only [EngBK.tcB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hl, ⟨⟨⟨⟨hc, hpe⟩, hk⟩, -⟩, hs⟩⟩ := h
      have := hsp hpe (by simpa using hk) ⟨hc, hl.symm⟩
      rw [← hl, this] at hs
      exact Bool.noConfusion hs
  rw [hcb, htb]
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · rw [base_buf]; exact hb

/-- `y`'s fetch in flight, if any, is untagged and unkilled. -/
def Clean (X : EngBK) (y : Lane) : Prop :=
  X.x.e.pst ≠ .scan → X.x.e.pl = y → X.pedge = false ∧ X.pkill = false

/-- **`Clean` is kept** while `y` is not flushed and no fetch issued for `y` is tagged. -/
theorem clean_step6 (X : EngBK) (hW : Wf6 X) (y : Lane) (hfl : fl y = false) (hC : Clean X y)
    (hpet : X.x.e.pst = .scan → (portNextB P usb sreq X.base).pst ≠ .scan →
      (portNextB P usb sreq X.base).pl = y → pet = false) :
    Clean (stepBK6 P win usb sreq ftw fl tm pet k X) y := by
  intro hne hpl
  rw [z_pst] at hne
  rw [z_pl] at hpl
  by_cases hs : X.x.e.pst = .scan
  · have hp := hpet hs hne hpl
    have hk0 : X.pkill = false := by
      cases h : X.pkill
      · rfl
      · rcases hW.ki h with h' | h' <;> rw [hs] at h' <;> cases h'
    refine ⟨?_, ?_⟩
    · rw [z_pedge]
      rw [if_neg (by rw [hs]; decide)]
      rw [if_pos (by simp [hs, hne])]
      exact hp
    · rw [z_pkill, if_neg (by rw [hs]; decide), hk0]
      simp [hs]
  · by_cases hc : X.x.e.pst = .cap
    · exfalso
      exact hne (cap_to_scan P usb sreq X.base (by rw [base_e]; exact hc))
    · have hkp := (portNextB_keeps P usb sreq X.base (by rw [base_e]; exact hs)).1
      rw [base_e] at hkp
      rw [hkp] at hpl
      obtain ⟨hpe, hk0⟩ := hC hs hpl
      refine ⟨?_, ?_⟩
      · rw [z_pedge, if_neg hc, if_neg (by simp [hs]), hpe]
      · rw [z_pkill, if_neg hc, hk0, hpl, hfl]
        simp

/-- **The kept word after a keep-flush on K6's step**: held (or arriving) now, it is the valid
head after the flush with the lane's retirement index. -/
theorem edge_survives6 (X : EngBK) (y : Lane) (hf : fl y = true)
    (hk : X.base.hasEdge y (k y) = true) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.headValid y = true ∧
      (stepBK6 P win usb sreq ftw fl tm pet k X).x.sq y
        ((stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel y)
        = (stepBK6 P win usb sreq ftw fl tm pet k X).x.nr y := by
  refine ⟨?_, ?_⟩
  · show (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv y
      ((stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel y) = true
    rw [z_actv, z_sel, hf]
    simp [hk]
  · rw [z_sq, z_sel, z_nr, hf]
    simp

theorem hasEdge_of_head6 (X : EngBK) (y : Lane) (kk : Nat) (hv : X.x.e.headValid y = true)
    (hs : X.x.sq y (X.x.e.sel y) = kk) : X.base.hasEdge y kk = true := by
  have hin : X.base.inSlot y kk (X.x.e.sel y) = true := by
    unfold EngB.inSlot
    rw [base_e, baseA_sq]
    unfold Engine.headValid at hv
    simp [hv, hs]
  unfold EngB.hasEdge
  cases h : X.x.e.sel y <;> rw [h] at hin <;> simp [hin]

end

/-! ### The armed run -/

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

theorem runBT6_add (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) :
    ∀ (a b : Nat) (A : EngBA), runBT6 P win usb sreq isArm edge ftwt pett kt (a + b) A
      = runBT6 P win usb sreq isArm edge ftwt pett kt b
          (runBT6 P win usb sreq isArm edge ftwt pett kt a A)
  | 0, b, A => by rw [Nat.zero_add]; rfl
  | a + 1, b, A => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact runBT6_add ftwt pett kt a b _

theorem runBT6_succ (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (n : Nat) (A : EngBA) :
    runBT6 P win usb sreq isArm edge ftwt pett kt (n + 1) A
      = stepBT6 P win usb sreq isArm edge
          (ftwt (runBT6 P win usb sreq isArm edge ftwt pett kt n A).X.x.e.now)
          (pett (runBT6 P win usb sreq isArm edge ftwt pett kt n A).X.x.e.now)
          (kt (runBT6 P win usb sreq isArm edge ftwt pett kt n A).X.x.e.now)
          (runBT6 P win usb sreq isArm edge ftwt pett kt n A) := by
  rw [runBT6_add P win usb sreq isArm edge ftwt pett kt n 1 A]
  rfl

theorem chargeSumT6_add (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) : ∀ (a b : Nat) (A : EngBA),
    chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (a + b) A
      = chargeSumT6 P win usb sreq isArm edge ftwt pett kt y a A
        + chargeSumT6 P win usb sreq isArm edge ftwt pett kt y b
            (runBT6 P win usb sreq isArm edge ftwt pett kt a A)
  | 0, b, A => by rw [Nat.zero_add]; simp [chargeSumT6, runBT6]
  | a + 1, b, A => by
    have ih := chargeSumT6_add ftwt pett kt y a b
      (stepBT6 P win usb sreq isArm edge (ftwt A.X.x.e.now) (pett A.X.x.e.now) (kt A.X.x.e.now) A)
    have e1 : chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (a + 1 + b) A
        = chargeB P usb sreq y A.X.base + chargeSumT6 P win usb sreq isArm edge ftwt pett kt y
          (a + b) (stepBT6 P win usb sreq isArm edge (ftwt A.X.x.e.now) (pett A.X.x.e.now)
            (kt A.X.x.e.now) A) := by
      rw [show a + 1 + b = (a + b) + 1 by omega]; rfl
    have e2 : chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (a + 1) A
        = chargeB P usb sreq y A.X.base + chargeSumT6 P win usb sreq isArm edge ftwt pett kt y a
          (stepBT6 P win usb sreq isArm edge (ftwt A.X.x.e.now) (pett A.X.x.e.now)
            (kt A.X.x.e.now) A) := rfl
    have e3 : runBT6 P win usb sreq isArm edge ftwt pett kt (a + 1) A
        = runBT6 P win usb sreq isArm edge ftwt pett kt a
          (stepBT6 P win usb sreq isArm edge (ftwt A.X.x.e.now) (pett A.X.x.e.now)
            (kt A.X.x.e.now) A) := rfl
    rw [e1, e2, e3, ih, Nat.add_assoc]

theorem stepBT6_disp (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.st
        = (dispNext (winA win A.armed) A.X.x.e).st ∧
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.cur
        = (dispNext (winA win A.armed) A.X.x.e).cur := by
  have h1 : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.st
      = (dispNext (winA win A.armed) A.X.base.e).st := rfl
  have h2 : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.cur
      = (dispNext (winA win A.armed) A.X.base.e).cur := rfl
  rw [h1, h2, base_e]
  exact ⟨rfl, rfl⟩

/-- **`ArmNCA` on K6's armed step** (as `ArmA.armNCA_step`). -/
theorem armNCA_step6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hA : ArmNCA A) : ArmNCA (stepBT6 P win usb sreq isArm edge ftw pet k A) := by
  intro l ha
  obtain ⟨hst, hcur⟩ := stepBT6_disp P win usb sreq isArm edge ftw pet k A
  rw [hst, hcur]
  have ha' : (if A.ends win l = true then false
      else if A.arms P isArm l = true then true else A.armed l) = true := ha
  by_cases hw : A.X.x.e.st = .wb
  · rintro ⟨hne, -⟩
    apply hne
    simp [dispNext, hw]
  · rw [arms_wb P isArm A l hw] at ha'
    have hal : A.armed l = true := by
      revert ha'
      split
      · intro h; cases h
      · simp
    rintro ⟨hne, hc⟩
    exact disp_ne_armed win A.armed A.X.x.e l hal (hA l hal) hne hc

theorem armNCA_run6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) :
    ∀ (n : Nat) (A : EngBA), ArmNCA A →
      ArmNCA (runBT6 P win usb sreq isArm edge ftwt pett kt n A)
  | 0, _, h => h
  | n + 1, A, h => armNCA_run6 ftwt pett kt n _ (armNCA_step6 P win usb sreq isArm edge _ _ _ A h)

theorem armed_step6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (ha : A.armed y = true) (he : A.ends win y = false) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).armed y = true := by
  rw [stepBT6_armed, he]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · exact ha

instance (X : EngBK) (y : Lane) : Decidable (Clean X y) := by unfold Clean; infer_instance

/-- The least `i ≤ N` with `Q`, constructively. -/
theorem bounded_least (Q : Nat → Prop) [DecidablePred Q] (N : Nat) (h : ∃ i, i ≤ N ∧ Q i) :
    ∃ i, i ≤ N ∧ Q i ∧ ∀ j, j < i → ¬Q j := by
  induction N with
  | zero =>
    obtain ⟨i, hi, hq⟩ := h
    have h0 : i = 0 := Nat.le_zero.mp hi
    rw [h0] at hq
    exact ⟨0, Nat.le_refl _, hq, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ N ih =>
    cases bounded_dec Q N with
    | inl hx =>
      obtain ⟨i', hi', hq', hm⟩ := ih hx
      exact ⟨i', Nat.le_succ_of_le hi', hq', hm⟩
    | inr hn =>
      obtain ⟨i, hi, hq⟩ := h
      have hiN : i = N + 1 := by
        cases Nat.lt_or_ge i (N + 1) with
        | inl hl => exact absurd hq (hn i (Nat.le_of_lt_succ hl))
        | inr hg => exact Nat.le_antisymm hi hg
      rw [hiN] at hq
      exact ⟨N + 1, Nat.le_refl _, hq, fun j hj => hn j (Nat.le_of_lt_succ hj)⟩

/-! #### The step lemmas on the armed step -/

theorem good_hitT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hW : Wf6 A.X) (y : Lane) (hh : A.X.x.e.headValid y = false) (hfl : A.ends win y = false)
    (hH : Hit y A.X.x.e) (hk : A.X.pkill = false) (hpe : A.X.pedge = false) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.headValid y = true := by
  rw [stepBT6_head]
  exact good_hit6 P _ usb sreq _ _ _ _ _ A.X hW y hh hfl hH hk hpe

theorem buf_loadT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hW : Wf6 A.X) (y : Lane) (hh : A.X.x.e.headValid y = false) (hbf : A.X.x.buf y = true)
    (hbe : A.X.bedge y = false) (hfl : A.ends win y = false) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.headValid y = true := by
  rw [stepBT6_head]
  exact buf_load6 P _ usb sreq _ _ _ _ _ A.X hW y hh hbf hbe hfl

theorem head_keepT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hW : Wf6 A.X) (y : Lane) (hv : A.X.x.e.headValid y = true) (hfl : A.ends win y = false)
    (hnr : ¬(A.X.x.e.st = .wb ∧ A.X.x.e.cur = y)) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.headValid y = true := by
  rw [stepBT6_head]
  exact head_keep6 P _ usb sreq _ _ _ _ _ A.X hW y hv hfl hnr

theorem buf_badT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hh : A.X.x.e.headValid y = false) (hb : A.X.x.buf y = false) (hfl : A.ends win y = false)
    (hsp : A.X.pedge = true → Hit y A.X.x.e → A.X.x.e.spareValid y = false) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.buf y = false := by
  rw [stepBT6_buf]
  exact buf_bad6 P _ usb sreq _ _ _ _ _ A.X y hh hb hfl (fun hp _ hH => hsp hp hH)

theorem cleanT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (hW : Wf6 A.X)
    (y : Lane) (hfl : A.ends win y = false) (hC : Clean A.X y)
    (hpet : A.X.x.e.pst = .scan → (portNextB P usb sreq A.X.base).pst ≠ .scan →
      (portNextB P usb sreq A.X.base).pl = y → pet = false) :
    Clean (stepBT6 P win usb sreq isArm edge ftw pet k A).X y :=
  clean_step6 P _ usb sreq _ _ _ _ _ A.X hW y hfl hC hpet

theorem scan_after_capT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hc : A.X.x.e.pst = .cap) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.pst = .scan :=
  cap_to_scan P usb sreq A.X.base (by rw [base_e]; exact hc)

theorem charge_stepT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (m : Nat) (A : EngBA) :
    chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (m + 1) A
      = chargeB P usb sreq y A.X.base + chargeSumT6 P win usb sreq isArm edge ftwt pett kt y m
          (runBT6 P win usb sreq isArm edge ftwt pett kt 1 A) := rfl

/-- **PC+1 in the head within `23 + B`** of the window's start (S3b). -/
theorem pc1_headT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (hy : P.live y = true) (A : EngBA) (B : Nat)
    (hW : ∀ j, j ≤ 23 + B → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X)
    (hfl : ∀ j, j ≤ 23 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).ends win y = false)
    (hh : A.X.x.e.headValid y = false)
    (hb0 : A.X.x.buf y = true → A.X.bedge y = false)
    (hpet : ∀ j, j < 23 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.headValid y = false →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.pst = .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.base).pst
        ≠ .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.base).pl = y →
      pett (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.now = false)
    (hsp : ∀ j, j < 23 + B → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.pedge = true →
      Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.spareValid y = false)
    (hB : chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (23 + B) A ≤ B) :
    ∃ c, c ≤ 23 + B ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt c A).X.x.e.headValid y = true := by
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  have hshift := runBT6_add P win usb sreq isArm edge ftwt pett kt
  rcases bounded_dec (fun c =>
      (runBT6 P win usb sreq isArm edge ftwt pett kt c A).X.x.e.headValid y = true) (23 + B)
    with hx | hE
  · exact hx
  exfalso
  have hE' : ∀ c, c ≤ 23 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt c A).X.x.e.headValid y = false :=
    fun c hc => by
      cases h : (runBT6 P win usb sreq isArm edge ftwt pett kt c A).X.x.e.headValid y
      · rfl
      · exact absurd h (hE c hc)
  -- the buffer is empty at the start (a buffered untagged word would load at once) and stays so
  have hb0' : A.X.x.buf y = false := by
    cases h : A.X.x.buf y
    · rfl
    · exfalso
      have h1 := hE' 1 (by omega)
      rw [hR 0] at h1
      rw [buf_loadT6 P win usb sreq isArm edge _ _ _ _ (hW 0 (by omega)) y hh h (hb0 h)
        (hfl 0 (by omega))] at h1
      exact Bool.noConfusion h1
  have hbuf : ∀ c, c ≤ 23 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt c A).X.x.buf y = false := by
    intro c
    induction c with
    | zero => intro _; exact hb0'
    | succ c ih =>
      intro hc
      rw [hR c]
      exact buf_badT6 P win usb sreq isArm edge _ _ _ _ y (hE' c (by omega)) (ih (by omega))
        (hfl c (by omega)) (hsp c (by omega))
  -- a capture of `y` while clean fills the head: so none happens in the window
  have hgood : ∀ c, c < 23 + B →
      Clean (runBT6 P win usb sreq isArm edge ftwt pett kt c A).X y →
      ¬Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt c A).X.x.e := by
    intro c hc hC hH
    obtain ⟨hpe, hk0⟩ := hC (by rw [hH.1]; decide) hH.2
    have h1 := hE' (c + 1) (by omega)
    rw [hR c, good_hitT6 P win usb sreq isArm edge _ _ _ _ (hW c (by omega)) y (hE' c (by omega))
      (hfl c (by omega)) hH hk0 hpe] at h1
    exact Bool.noConfusion h1
  have hcl : ∀ a, Clean (runBT6 P win usb sreq isArm edge ftwt pett kt a A).X y →
      ∀ c, a ≤ c → c ≤ 23 + B → Clean (runBT6 P win usb sreq isArm edge ftwt pett kt c A).X y := by
    intro a hCa c hac hc
    induction c with
    | zero =>
      have : a = 0 := by omega
      subst this; exact hCa
    | succ c ih =>
      rcases Nat.lt_or_ge a (c + 1) with hlt | hge
      · have hCc := ih (by omega) (by omega)
        rw [hR c]
        exact cleanT6 P win usb sreq isArm edge _ _ _ _ (hW c (by omega)) y (hfl c (by omega)) hCc
          (hpet c (by omega) (hE' c (by omega)))
      · have : a = c + 1 := by omega
        subst this; exact hCa
  have hrem : ∀ (p : Port), p.pst ≠ .scan → p.pl = y → phi y p ≤ 2 := by
    intro p hs hl
    unfold phi
    rw [if_pos ⟨hs, hl⟩]
    cases h : p.pst <;> simp [rem]
  by_cases hC0 : Clean A.X y
  · -- clean from the start: no capture of `y` in the window; the wait bound is violated
    have hnh : ∀ i, i < 23 + B → ¬Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt i A).X.x.e :=
      fun i hi => hgood i hi (hcl 0 hC0 i (by omega) (by omega))
    have := pc1_wait_boundT6 P win usb sreq isArm edge ftwt pett kt y hy (23 + B) A
      (fun j hj => hW j (by omega)) (fun j hj => hfl j (by omega)) hh hb0' hnh
    omega
  · -- a tagged or killed fetch of `y` in flight at the start: its capture comes first, then the
    -- port is at the scan and every later fetch of `y` is clean
    have hfly : A.X.x.e.pst ≠ .scan ∧ A.X.x.e.pl = y := by
      by_cases hs : A.X.x.e.pst = .scan
      · exact absurd (fun h _ => absurd hs h) hC0
      · by_cases hl : A.X.x.e.pl = y
        · exact ⟨hs, hl⟩
        · exact absurd (fun _ h => absurd h hl) hC0
    have hp1 := hrem (portOf A.X.x.e) hfly.1 hfly.2
    rcases bounded_dec (fun i => Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt i A).X.x.e)
      (22 + B) with hx | hno
    · -- the first capture of `y`
      obtain ⟨i1, hi1, hH1, hmin⟩ := bounded_least
        (fun i => Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt i A).X.x.e) (22 + B) hx
      -- (an ∃ left in context sends omega classical: drop it once consumed)
      clear hx
      -- before it: the wait from the start, rank ≤ 2
      have h2223 : 22 + B ≤ 23 + B := Nat.add_le_add_right (by decide) B
      have hlt1 : ∀ j, j < i1 → j ≤ 23 + B := fun j hj =>
        Nat.le_trans (Nat.le_of_lt hj) (Nat.le_trans hi1 h2223)
      have hw1 := port_waitT6 P win usb sreq isArm edge ftwt pett kt y hy i1 A
        (fun j hj => hW j (hlt1 j hj)) (fun j hj => hfl j (hlt1 j hj)) hh hb0' hmin
      -- after it: the scan, clean, no capture to the window's end
      have hsc : (runBT6 P win usb sreq isArm edge ftwt pett kt (i1 + 1) A).X.x.e.pst = .scan := by
        rw [hR i1]
        exact scan_after_capT6 P win usb sreq isArm edge _ _ _ _ hH1.1
      have hC1 : Clean (runBT6 P win usb sreq isArm edge ftwt pett kt (i1 + 1) A).X y :=
        fun hs => absurd hsc hs
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show i1 + 1 ≤ 23 + B by omega)
      have hnh2 : ∀ i, i < m → ¬Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt i
          (runBT6 P win usb sreq isArm edge ftwt pett kt (i1 + 1) A)).X.x.e := fun i hi => by
        rw [← hshift]
        exact hgood (i1 + 1 + i) (by omega) (hcl (i1 + 1) hC1 _ (by omega) (by omega))
      have hw2 := port_waitT6 P win usb sreq isArm edge ftwt pett kt y hy m
        (runBT6 P win usb sreq isArm edge ftwt pett kt (i1 + 1) A)
        (fun j hj => by rw [← hshift]; exact hW _ (by omega))
        (fun j hj => by rw [← hshift]; exact hfl _ (by omega))
        (hE' (i1 + 1) (by omega)) (hbuf (i1 + 1) (by omega)) hnh2
      have hp2 := phi_le_19 y (portOf (runBT6 P win usb sreq isArm edge ftwt pett kt (i1 + 1) A).X.x.e)
        (Or.inl hsc)
      -- the charges of the two stretches are within the window's
      have hsplit := chargeSumT6_add P win usb sreq isArm edge ftwt pett kt y i1 (m + 1) A
      have hsplit2 := charge_stepT6 P win usb sreq isArm edge ftwt pett kt y m
        (runBT6 P win usb sreq isArm edge ftwt pett kt i1 A)
      rw [← hshift i1 1] at hsplit2
      rw [show i1 + (m + 1) = 23 + B by omega] at hsplit
      omega
    · -- no capture at all: the wait bound from the start is violated
      have hnh : ∀ i, i < 23 + B → ¬Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt i A).X.x.e :=
        fun i hi => hno i (by omega)
      have := port_waitT6 P win usb sreq isArm edge ftwt pett kt y hy (23 + B) A
        (fun j hj => hW j (by omega)) (fun j hj => hfl j (by omega)) hh hb0' hnh
      omega

/-- **PC+1 ready after the timeout** (S3b; `ready_ft_timeout_T` on K6's armed run). From the
window's start (the cycle after the no-swap writeback, `y` armed, its head empty) to the timeout
at cycle `d > 23 + B`: `y`'s head is valid by `23 + B` (`pc1_headT6`), stays valid while armed
(never dispatched), and the timeout's keep of it (`hkeep`, contract `k6_timeout_keep`) leaves it
the valid head with the lane's retirement index the cycle after. -/
theorem pc1_readyT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (hy : P.live y = true) (A : EngBA) (B d : Nat) (hd : 23 + B < d)
    (hW : ∀ j, j ≤ d → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X)
    (hnc : ArmNCA A) (harm : A.armed y = true)
    (hfl : ∀ j, j < d → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).ends win y = false)
    (hend : (runBT6 P win usb sreq isArm edge ftwt pett kt d A).ends win y = true)
    (hh : A.X.x.e.headValid y = false)
    (hb0 : A.X.x.buf y = true → A.X.bedge y = false)
    (hpet : ∀ j, j < 23 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.headValid y = false →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.pst = .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.base).pst
        ≠ .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.base).pl = y →
      pett (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.now = false)
    (hsp : ∀ j, j < 23 + B → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.pedge = true →
      Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.spareValid y = false)
    (hB : chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (23 + B) A ≤ B)
    (hkeep : (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.headValid y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now y) :
    (runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) A).X.x.e.headValid y = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) A).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) A).X.x.e.sel y)
      = (runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) A).X.x.nr y := by
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  obtain ⟨c, hc, hv⟩ := pc1_headT6 P win usb sreq isArm edge ftwt pett kt y hy A B
    (fun j hj => hW j (by omega)) (fun j hj => hfl j (by omega)) hh hb0 hpet hsp hB
  -- armed through the window, so never in its own dispatch
  have harmj : ∀ j, j ≤ d → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).armed y = true := by
    intro j
    induction j with
    | zero => intro _; exact harm
    | succ j ih =>
      intro hj
      rw [hR j]
      exact armed_step6 P win usb sreq isArm edge _ _ _ _ y (ih (by omega)) (hfl j (by omega))
  have hnr : ∀ j, j ≤ d → ¬((runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.st = .wb ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.cur = y) := fun j hj h =>
    armNCA_run6 P win usb sreq isArm edge ftwt pett kt j A hnc y (harmj j hj)
      ⟨by rw [h.1]; decide, h.2⟩
  -- the head held from `c` to `d`
  have hheld : ∀ j, c ≤ j → j ≤ d →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.headValid y = true := by
    intro j hcj hjd
    induction j with
    | zero =>
      have : c = 0 := by omega
      subst this; exact hv
    | succ j ih =>
      rcases Nat.lt_or_ge c (j + 1) with hlt | hge
      · have hj := ih (by omega) (by omega)
        rw [hR j]
        exact head_keepT6 P win usb sreq isArm edge _ _ _ _ (hW j (by omega)) y hj
          (hfl j (by omega)) (hnr j (by omega))
      · have : c = j + 1 := by omega
        subst this; exact hv
  have hvd := hheld d (by omega) (Nat.le_refl d)
  -- the timeout's keep of the head
  have hE := hasEdge_of_head6 (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X y _ hvd
    (hkeep hvd)
  have hs := edge_survives6 P (winA win (runBT6 P win usb sreq isArm edge ftwt pett kt d A).armed) usb sreq (ftwt (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now)
    ((runBT6 P win usb sreq isArm edge ftwt pett kt d A).ends win) ((runBT6 P win usb sreq isArm edge ftwt pett kt d A).tmo win) (pett (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now) (kt (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now) (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X y hend hE
  rw [hR d]
  exact hs

/-- **PC+1 ready after the timeout when the writeback swapped** (option-3 check, 11-29). The
swap case of `pc1_readyT6`: at the window's start `y` is armed and its head is already valid (the
FT ARM's writeback flipped the select onto the spare's untagged word -- `ftk6` false: the lane's
offset-0 `ft_timeout` rule, and an offset-1 arming whose spare holds PC+1). Held while armed
(never dispatched), the timeout's keep (`hkeep`, contract `k6_timeout_keep`, as in
`pc1_readyT6`) leaves it the valid head with the lane's retirement index the cycle after. No
refill, so none of `pc1_readyT6`'s window premises (`hh`, `hb0`, `hpet`, `hsp`, `hB`, `23 + B < d`). -/
theorem pc1_heldT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (A : EngBA) (d : Nat)
    (hW : ∀ j, j ≤ d → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X)
    (hnc : ArmNCA A) (harm : A.armed y = true)
    (hfl : ∀ j, j < d → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).ends win y = false)
    (hend : (runBT6 P win usb sreq isArm edge ftwt pett kt d A).ends win y = true)
    (hv : A.X.x.e.headValid y = true)
    (hkeep : (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.headValid y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.sel y)
      = kt (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now y) :
    (runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) A).X.x.e.headValid y = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) A).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) A).X.x.e.sel y)
      = (runBT6 P win usb sreq isArm edge ftwt pett kt (d + 1) A).X.x.nr y := by
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  -- armed through the window, so never in its own dispatch
  have harmj : ∀ j, j ≤ d → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).armed y = true := by
    intro j
    induction j with
    | zero => intro _; exact harm
    | succ j ih =>
      intro hj
      rw [hR j]
      exact armed_step6 P win usb sreq isArm edge _ _ _ _ y (ih (by omega)) (hfl j (by omega))
  have hnr : ∀ j, j ≤ d → ¬((runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.st = .wb ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.cur = y) := fun j hj h =>
    armNCA_run6 P win usb sreq isArm edge ftwt pett kt j A hnc y (harmj j hj)
      ⟨by rw [h.1]; decide, h.2⟩
  -- the head held from the start to `d`
  have hheld : ∀ j, j ≤ d →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X.x.e.headValid y = true := by
    intro j hjd
    induction j with
    | zero => exact hv
    | succ j ih =>
      rw [hR j]
      exact head_keepT6 P win usb sreq isArm edge _ _ _ _ (hW j (by omega)) y (ih (by omega))
        (hfl j (by omega)) (hnr j (by omega))
  have hvd := hheld d (Nat.le_refl d)
  -- the timeout's keep of the head
  have hE := hasEdge_of_head6 (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X y _ hvd
    (hkeep hvd)
  have hs := edge_survives6 P (winA win (runBT6 P win usb sreq isArm edge ftwt pett kt d A).armed) usb sreq (ftwt (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now)
    ((runBT6 P win usb sreq isArm edge ftwt pett kt d A).ends win) ((runBT6 P win usb sreq isArm edge ftwt pett kt d A).tmo win) (pett (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now) (kt (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X.x.e.now) (runBT6 P win usb sreq isArm edge ftwt pett kt d A).X y hend hE
  rw [hR d]
  exact hs

end

#print axioms good_hit6
#print axioms buf_load6
#print axioms head_keep6
#print axioms buf_bad6
#print axioms clean_step6
#print axioms edge_survives6
#print axioms armNCA_run6
#print axioms bounded_least
#print axioms pc1_headT6
#print axioms pc1_readyT6
#print axioms pc1_heldT6

end JLane
