import JLane.K6Arm
/-!
# Option 2, stage S3a -- PC+1 by the round robin after the no-swap writeback (Wilson 11-25)

The S3 ruling (11-25, option 2): `OrderT.ready_ft_timeout_T` premises `hq2` / `hold2` -- the slot
requester asks for PC+1 through its wait. The requester's contract `SReqB` (the RTL's `sq_ok`)
needs a valid head, and an FT ARM's no-swap writeback on K6's placement leaves the head EMPTY
(the edge word in the spare). From then on PC+1 is not the requester's: it comes by the port's
own refill of the empty head (branch 2, the round robin -- or branch 1 if the lane is the
registered dispatch winner). This file bounds that wait on the armed run of record
(`K6Arm.runBT6`), with the bound's terms named so the certificate can price them.

* **The charge, split** (`chargeB_split`): each scan cycle a fetch issued for another lane
  costs `y` `L_REFILL` cycles, in three named kinds --
  - `usbChargeB`: USB receive's branch 1 (K13: USB receive goes first, `usbFirst`);
  - `slotChargeB`: a slot fetch (first or second) for another lane -- port contention;
  - `br1ChargeB`: another lane's branch-1 refill (the registered dispatch winner's empty head).
* **The port's rank on K6's step** (`phi_step6`): the K6 step leaves the port registers exactly
  as BufEng's step does (rule 1 rewrites only `pslot`, which the rank does not read), so BufEng's
  one-cycle rank bound `phi_stepB` holds on it unchanged.
* **The empty head persists** (`empty_step6`): an empty head with an empty buffer stays so
  until the lane's own capture or its flush -- nothing else fills it, and no writeback retires
  it (the dispatched head is valid, `Wf6.disp`).
* **The wait** (`port_waitT6`, `pc1_wait_boundT6`, `pc1_capturedT6`): on the armed run, from a
  cycle with `y`'s head and buffer empty and no flush of `y`, `y`'s capture comes within
  **22 + the charges** -- the round-robin rank (at most 22: the in-flight fetch's remaining
  cycles, then `L_REFILL` per lane of round-robin distance, `Port.phi_le`) plus `L_REFILL` per
  fetch issued for another lane in the window (the three kinds above).

S3b (next): the captured word lands in the head as PC+1 (its index), is held to the deadline,
and is the valid head after the timeout's keep -- `ready_ft_timeout_T` on K6's run.
-/
namespace JLane

/-! ### The three named terms of the charge -/

section
variable (P : Program) (usb : Option Lane) (sreq : EngB → Option Lane)

/-- K13: USB receive's branch-1 refill served first, for a lane other than `y`. -/
def usbChargeB (y : Lane) (x : EngB) : Nat :=
  if x.e.pst = .scan ∧ usbFirst P usb x.e = true then charge P y x.e else 0

/-- Port contention: a slot fetch (first or second) issued for another lane. -/
def slotChargeB (y : Lane) (x : EngB) : Nat :=
  if x.e.pst = .scan ∧ usbFirst P usb x.e = false then
    (match sreq x with
     | some w => if w ≠ y then L_REFILL else 0
     | none   => 0)
  else 0

/-- Another lane's branch-1 refill (the registered dispatch winner's empty head), no slot fetch
that cycle. -/
def br1ChargeB (y : Lane) (x : EngB) : Nat :=
  if x.e.pst = .scan ∧ usbFirst P usb x.e = false ∧ sreq x = none then charge P y x.e else 0

theorem charge_off_scan (y : Lane) (e : Engine) (hp : e.pst ≠ .scan) : charge P y e = 0 := by
  unfold charge
  split
  · rw [if_neg (fun h => hp h.1)]
  · rfl

/-- **The charge is the three named terms.** -/
theorem chargeB_split (y : Lane) (x : EngB) :
    chargeB P usb sreq y x = usbChargeB P usb y x + slotChargeB P usb sreq y x
      + br1ChargeB P usb sreq y x := by
  unfold chargeB usbChargeB slotChargeB br1ChargeB
  by_cases hp : x.e.pst = .scan
  · by_cases hu : usbFirst P usb x.e = true
    · have hu' : ¬(x.e.pst = .scan ∧ usbFirst P usb x.e = false) := fun h => by
        rw [hu] at h; exact Bool.noConfusion h.2
      rw [if_neg hu', if_pos ⟨hp, hu⟩, if_neg hu', if_neg (fun h => hu' ⟨h.1, h.2.1⟩)]
      omega
    · have hu' : usbFirst P usb x.e = false := by simpa using hu
      rw [if_pos ⟨hp, hu'⟩, if_neg (fun h => hu h.2), if_pos ⟨hp, hu'⟩]
      cases hs : sreq x with
      | some w =>
        rw [if_neg (fun h => by cases h.2.2)]
        simp only [Nat.zero_add, Nat.add_zero]
      | none =>
        rw [if_pos ⟨hp, hu', rfl⟩]
        simp only [Nat.zero_add]
  · rw [if_neg (fun h => hp h.1), if_neg (fun h => hp h.1), if_neg (fun h => hp h.1),
      if_neg (fun h => hp h.1), charge_off_scan P y x.e hp]

end

/-! ### The port's rank on K6's step -/

theorem phi_congr (y : Lane) (p q : Port) (h1 : p.pst = q.pst) (h2 : p.pl = q.pl)
    (h3 : p.prr = q.prr) (h4 : p.pbr1 = q.pbr1) : phi y p = phi y q := by
  unfold phi ptr
  rw [h1, h2, h3, h4]

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat)

theorem z_prr (X : EngBK) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.prr = (portNextB P usb sreq X.base).prr := rfl
theorem z_pbr1 (X : EngBK) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.pbr1 = (portNextB P usb sreq X.base).pbr1 := rfl

/-- **One cycle of the rank on K6's step**: BufEng's `phi_stepB`, unchanged. -/
theorem phi_step6 (X : EngBK) (y : Lane) (hy : P.live y = true)
    (hw : X.x.e.wantFetch y = true) (hb : X.x.buf y = false) (hn : ¬Hit y X.x.e) :
    phi y (portOf (stepBK6 P win usb sreq ftw fl tm pet k X).x.e) + 1
      ≤ phi y (portOf X.x.e) + chargeB P usb sreq y X.base := by
  have h := phi_stepB P win usb sreq y X.base hy (by rw [base_e]; exact hw)
    (by rw [base_buf]; exact hb) (by rw [base_e]; exact hn)
  rw [stepB_port, base_e] at h
  have hp : phi y (portOf (stepBK6 P win usb sreq ftw fl tm pet k X).x.e)
      = phi y (portNextB P usb sreq X.base) :=
    phi_congr y _ _ (z_pst P win usb sreq ftw fl tm pet k X) (z_pl P win usb sreq ftw fl tm pet k X)
      (z_prr P win usb sreq ftw fl tm pet k X) (z_pbr1 P win usb sreq ftw fl tm pet k X)
  omega

/-! ### The empty head persists -/

/-- No fill of `y` this cycle without `y`'s own capture or a buffered word of `y`. -/
theorem fill6_noHit (X : EngBK) (y : Lane) (s : Slot) (hb : X.x.buf y = false)
    (hn : ¬Hit y X.x.e) : X.fill6 y s = false := by
  have h1 : capTo X.base y s = false := by
    cases h : capTo X.base y s
    · rfl
    · exfalso
      have hc := capTo_cap X.base y s h
      rw [base_e] at hc
      exact hn ⟨hc.1, hc.2.symm⟩
  have h2 : X.capS y s = false := by
    by_cases hc : X.x.e.pst = .cap
    · have hpl : y ≠ X.x.e.pl := fun h => hn ⟨hc, h.symm⟩
      simp [EngBK.capS, hpl]
    · have : X.tcS = false := by simp [EngBK.tcS, hc]
      simp [EngBK.capS, this]
  have h3 : loadToR X.base y s = false := by simp [loadToR, base_buf, hb]
  have h4 : X.ldS y s = false := by simp [EngBK.ldS, EngBK.tlS, hb]
  simp [EngBK.fill6, h1, h2, h3, h4]

/-- **The empty head persists**: with `y`'s head and buffer empty, no capture of `y` and no
flush of `y`, they stay empty -- the select does not move (no writeback retires an empty head,
`Wf6.disp`), no fill reaches `y`, nothing loads. -/
theorem empty_step6 (X : EngBK) (hW : Wf6 X) (y : Lane) (hh : X.x.e.headValid y = false)
    (hb : X.x.buf y = false) (hfl : fl y = false) (hn : ¬Hit y X.x.e) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.headValid y = false ∧
      (stepBK6 P win usb sreq ftw fl tm pet k X).x.buf y = false := by
  -- no writeback of `y`: the dispatched head is valid
  have hnr : ¬(X.base.e.st = .wb ∧ y = X.base.e.cur) := by
    rw [base_e]
    intro h
    have := hW.disp (by rw [h.1]; decide)
    rw [← h.2] at this
    rw [hh] at this
    exact Bool.noConfusion this
  have hsel : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel y = X.x.e.sel y := by
    rw [z_sel, hfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold selR
    split
    · rw [base_e]
    · unfold selNext
      rw [if_neg (fun h => hnr ⟨h.1, h.2.1⟩), base_e]
  refine ⟨?_, ?_⟩
  · show (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv y
      ((stepBK6 P win usb sreq ftw fl tm pet k X).x.e.sel y) = false
    rw [hsel, z_actv, hfl, fill6_noHit X y _ hb hn]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · rfl
      · rw [base_e]
        exact hh
  · rw [z_buf, hfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcb : capBuf X.base y = false := by
      cases h : capBuf X.base y
      · rfl
      · exfalso
        unfold capBuf at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [base_e] at h
        exact hn ⟨h.1.1.1, h.1.1.2.symm⟩
    have htb : (decide (y = X.x.e.pl) && X.tcB) = false := by
      by_cases hc : X.x.e.pst = .cap
      · have hpl : y ≠ X.x.e.pl := fun h => hn ⟨hc, h.symm⟩
        simp [hpl]
      · have : X.tcB = false := by simp [EngBK.tcB, hc]
        simp [this]
    rw [hcb, htb]
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · rfl
      · rw [base_buf]
        exact hb

end

/-- A bounded search, constructively (no choice): some `i ≤ N` has `Q`, or none does. -/
theorem bounded_dec (Q : Nat → Prop) [DecidablePred Q] :
    ∀ N, (∃ i, i ≤ N ∧ Q i) ∨ (∀ i, i ≤ N → ¬Q i)
  | 0 => if h : Q 0 then Or.inl ⟨0, Nat.le_refl _, h⟩
    else Or.inr (fun i hi => by
      have : i = 0 := by omega
      subst this; exact h)
  | N + 1 =>
    match bounded_dec Q N with
    | Or.inl ⟨i, hi, hq⟩ => Or.inl ⟨i, by omega, hq⟩
    | Or.inr hn =>
      if h : Q (N + 1) then Or.inl ⟨N + 1, Nat.le_refl _, h⟩
      else Or.inr (fun i hi => by
        rcases Nat.lt_or_ge i (N + 1) with hl | hg
        · exact hn i (by omega)
        · have : i = N + 1 := by omega
          subst this; exact h)

/-! ### On the armed run -/

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

theorem stepBT6_port (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    portOf (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e
      = portOf (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k
          A.X).x.e := rfl

theorem stepBT6_head (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (l : Lane) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.headValid l
      = (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k
          A.X).x.e.headValid l := rfl

theorem stepBT6_buf (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (l : Lane) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.buf l
      = (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k
          A.X).x.buf l := rfl

/-- The charge to `y` over `n` cycles of the armed run. -/
def chargeSumT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) : Nat → EngBA → Nat
  | 0, _ => 0
  | n + 1, A => chargeB P usb sreq y A.X.base + chargeSumT6 ftwt pett kt y n
      (stepBT6 P win usb sreq isArm edge (ftwt A.X.x.e.now) (pett A.X.x.e.now) (kt A.X.x.e.now) A)

/-- **The rank along the armed run** while `y`'s head and buffer stay empty. -/
theorem port_waitT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (hy : P.live y = true) :
    ∀ (n : Nat) (A : EngBA),
      (∀ j, j < n → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X) →
      (∀ j, j < n → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).ends win y = false) →
      A.X.x.e.headValid y = false → A.X.x.buf y = false →
      (∀ i, i < n → ¬Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt i A).X.x.e) →
      phi y (portOf (runBT6 P win usb sreq isArm edge ftwt pett kt n A).X.x.e) + n
        ≤ phi y (portOf A.X.x.e) + chargeSumT6 P win usb sreq isArm edge ftwt pett kt y n A
  | 0, _, _, _, _, _, _ => by simp [runBT6, chargeSumT6]
  | n + 1, A, hW, hfl, hh, hb, hnh => by
    have hW0 : Wf6 A.X := hW 0 (Nat.succ_pos n)
    have hf0 : A.ends win y = false := hfl 0 (Nat.succ_pos n)
    have hn0 : ¬Hit y A.X.x.e := hnh 0 (Nat.succ_pos n)
    have hstep := phi_step6 P (winA win A.armed) usb sreq (ftwt A.X.x.e.now) (A.ends win)
      (A.tmo win) (pett A.X.x.e.now) (kt A.X.x.e.now) A.X y hy (Engine.want_of_head _ _ hh) hb hn0
    have he := empty_step6 P (winA win A.armed) usb sreq (ftwt A.X.x.e.now) (A.ends win)
      (A.tmo win) (pett A.X.x.e.now) (kt A.X.x.e.now) A.X hW0 y hh hb hf0 hn0
    rw [← stepBT6_port P win usb sreq isArm edge] at hstep
    have ih := port_waitT6 ftwt pett kt y hy n
      (stepBT6 P win usb sreq isArm edge (ftwt A.X.x.e.now) (pett A.X.x.e.now) (kt A.X.x.e.now) A)
      (fun j hj => hW (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj => hfl (j + 1) (Nat.succ_lt_succ hj))
      (by rw [stepBT6_head]; exact he.1) (by rw [stepBT6_buf]; exact he.2)
      (fun i hi => hnh (i + 1) (Nat.succ_lt_succ hi))
    show phi y (portOf (runBT6 P win usb sreq isArm edge ftwt pett kt n
        (stepBT6 P win usb sreq isArm edge (ftwt A.X.x.e.now) (pett A.X.x.e.now) (kt A.X.x.e.now)
          A)).X.x.e) + (n + 1)
      ≤ phi y (portOf A.X.x.e) + (chargeB P usb sreq y A.X.base + chargeSumT6 P win usb sreq
          isArm edge ftwt pett kt y n (stepBT6 P win usb sreq isArm edge (ftwt A.X.x.e.now)
            (pett A.X.x.e.now) (kt A.X.x.e.now) A))
    omega

/-- **The wait bound**: no capture of `y` for `n` cycles forces `n ≤ 22 + the charges`. -/
theorem pc1_wait_boundT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (hy : P.live y = true) (n : Nat) (A : EngBA)
    (hW : ∀ j, j < n → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X)
    (hfl : ∀ j, j < n → (runBT6 P win usb sreq isArm edge ftwt pett kt j A).ends win y = false)
    (hh : A.X.x.e.headValid y = false) (hb : A.X.x.buf y = false)
    (hnh : ∀ i, i < n → ¬Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt i A).X.x.e) :
    n ≤ 22 + chargeSumT6 P win usb sreq isArm edge ftwt pett kt y n A := by
  have h := port_waitT6 P win usb sreq isArm edge ftwt pett kt y hy n A hW hfl hh hb hnh
  have h2 := phi_le y (portOf A.X.x.e)
  omega

/-- **PC+1 is captured within the bound** (S3a). From a cycle of the armed run with `y`'s head
and buffer empty (the no-swap writeback's state), if the charges to `y` over any prefix of the
window stay within `B` and `y` is not flushed in it, `y`'s capture comes at some cycle
`i ≤ 22 + B`: the round-robin rank (≤ 22) plus `B`, where `B` prices the three named kinds
(`chargeB_split`: K13's USB receive first, slot fetches for other lanes, other lanes' branch 1),
`L_REFILL` each. -/
theorem pc1_capturedT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (hy : P.live y = true) (A : EngBA) (B : Nat)
    (hW : ∀ j, j ≤ 22 + B → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A).X)
    (hfl : ∀ j, j ≤ 22 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A).ends win y = false)
    (hh : A.X.x.e.headValid y = false) (hb : A.X.x.buf y = false)
    (hB : chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (23 + B) A ≤ B) :
    ∃ i, i ≤ 22 + B ∧ Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt i A).X.x.e := by
  rcases bounded_dec (fun i => Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt i A).X.x.e)
    (22 + B) with hx | hno
  · exact hx
  · exfalso
    have hnh : ∀ i, i < 23 + B →
        ¬Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt i A).X.x.e :=
      fun i hi => hno i (by omega)
    have := pc1_wait_boundT6 P win usb sreq isArm edge ftwt pett kt y hy (23 + B) A
      (fun j hj => hW j (by omega)) (fun j hj => hfl j (by omega)) hh hb hnh
    omega

end

#print axioms chargeB_split
#print axioms phi_step6
#print axioms empty_step6
#print axioms port_waitT6
#print axioms pc1_wait_boundT6
#print axioms pc1_capturedT6

end JLane
