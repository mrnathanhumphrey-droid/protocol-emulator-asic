import JLane.K6TrajW
/-!
# S6 L1 / L2, step 2 -- `QuietW`'s run-invariant fields on K6's armed run (11-29)

Three of `K6TrajW.QuietW`'s fields come from invariants of the run, not from the stretch's choice
(`fl`, `nw`) or the tag's provenance (`cap`, `iss`; step 3):

* **`sedge` only on a valid slot** (`sedge_actv_step6`): after any cycle a slot's tag is set only
  where the slot is valid -- the flush's kept edge word, a filled slot taking its source's tag, a
  held slot keeping its own; every other branch of the step clears it. No hypothesis. Along the run
  from a start where it holds: `sedge_actv_run6`.
* **`ns` and `bh` outside the edge-first window** (`bh_of_nef`, `nef_of_unarmed`): `bh` follows from
  `ns` under `Wf6` (a buffered word sits behind a valid spare or a valid head, and an empty head
  with a valid spare means a tagged spare); for an unarmed lane `ns` holds (an empty head with a
  valid spare means armed, `ArmB.w1`, and a tagged spare is a valid one).
* **`kc`: the kill's provenance** (`kill_prov6`, K6's form of `RestartB.kill_prov_runBK`): the port
  runs P_REQ -> P_WAIT -> P_CAP on one lane, and a kill is set only by a flush of the port's lane in
  P_REQ / P_WAIT (`Wf6.ki`: a pending kill is in P_WAIT or P_CAP), so a killed capture of `y` at
  cycle `n` follows an end of `y`'s arming at `n - 1` or `n - 2`. On a stretch with no such end
  from two cycles before its start, `kc` holds every cycle (`kc_stretch6`).
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (ftw fl tm : Lane → Bool) (pet : Bool) (k : Lane → Nat)

/-- **A slot's tag is set only where the slot is valid**, after any cycle of K6's step. -/
theorem sedge_actv_step6 (X : EngBK) (l : Lane) (s : Slot)
    (h : (stepBK6 P win usb sreq ftw fl tm pet k X).sedge l s = true) :
    (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l s = true := by
  have hs : (stepBK6 P win usb sreq ftw fl tm pet k X).sedge l s =
      (if fl l = true then X.base.hasEdge l (k l) && decide (s = keepSlot X.base l (k l)) && !tm l
       else if (X.kc && decide (l = X.base.e.pl) && capTo X.base l s) = true then false
       else if (rule1 P X pet (stepBR P win usb sreq (nwK ftw X) X.base)).e.actv l s = true then
        (if (X.capS l s || (capTo X.base l s && !X.capR l s)) = true then X.pedge
         else if (X.ldS l s || (loadToR X.base l s && !X.ldR l s)) = true then X.bedge l
         else X.sedge l s)
       else false) := rfl
  have ha : (stepBK6 P win usb sreq ftw fl tm pet k X).x.e.actv l s =
      (if fl l = true then X.base.hasEdge l (k l) && decide (s = keepSlot X.base l (k l))
       else if (X.kc && decide (l = X.base.e.pl) && capTo X.base l s) = true then false
       else (rule1 P X pet (stepBR P win usb sreq (nwK ftw X) X.base)).e.actv l s) := rfl
  rw [hs] at h
  rw [ha]
  by_cases hf : fl l = true
  · rw [if_pos hf] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact h.1
  · rw [if_neg hf] at h ⊢
    by_cases hk : (X.kc && decide (l = X.base.e.pl) && capTo X.base l s) = true
    · rw [if_pos hk] at h; exact absurd h (by decide)
    · rw [if_neg hk] at h ⊢
      by_cases hr : (rule1 P X pet (stepBR P win usb sreq (nwK ftw X) X.base)).e.actv l s = true
      · exact hr
      · rw [if_neg hr] at h; exact absurd h (by decide)

/-- **`bh` from `ns`** under `Wf6`: outside the edge-first window a buffered word sits behind a
valid head. -/
theorem bh_of_nef (X : EngBK) (hW : Wf6 X) (y : Lane)
    (hn : X.x.e.headValid y = false → X.sedge y (!X.x.e.sel y) = false) :
    X.x.buf y = true → X.x.e.headValid y = true := by
  intro hb
  cases hh : X.x.e.headValid y
  · rcases hW.bh y hb with hs | ⟨hv, _⟩
    · have := hW.hf y hh hs
      rw [hn hh] at this
      exact absurd this (by decide)
    · rw [hh] at hv; exact absurd hv (by decide)
  · rfl

end

/-- **`ns` for an unarmed lane**: an empty head with a valid spare means armed (`ArmB.w1`), and a
tagged spare is a valid one. -/
theorem nef_of_unarmed (A : EngBA) (hA : ArmB A)
    (hSV : ∀ l s, A.X.sedge l s = true → A.X.x.e.actv l s = true) (y : Lane)
    (ha : A.armed y = false) :
    A.X.x.e.headValid y = false → A.X.sedge y (!A.X.x.e.sel y) = false := by
  intro hh
  cases hs : A.X.sedge y (!A.X.x.e.sel y)
  · rfl
  · have hsv : A.X.x.e.spareValid y = true := hSV y _ hs
    have := hA.w1 y hh hsv
    rw [ha] at this
    exact absurd this (by decide)

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

theorem stT6_pst (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.pst = (portNextB P usb sreq A.X.base).pst :=
  rfl

theorem stT6_pl (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.pl = (portNextB P usb sreq A.X.base).pl :=
  rfl

theorem stT6_pkill (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.pkill =
      (if A.X.x.e.pst = .cap then false
       else A.X.pkill || (A.ends win A.X.x.e.pl &&
         (decide (A.X.x.e.pst = .req) || decide (A.X.x.e.pst = .wait))
         && !(A.tmo win A.X.x.e.pl && decide (A.X.x.psq = k A.X.x.e.pl)))) := rfl

/-- A tag's slot after a cycle of the armed run is valid (`sedge_actv_step6` through the keep). -/
theorem sedge_actvT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (l : Lane)
    (s : Slot) (h : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.sedge l s = true) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.actv l s = true :=
  sedge_actv_step6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X l s h

/-- A pending kill after a cycle not in P_CAP was pending before, or set by the end of the port
lane's arming. -/
theorem pkill_srcT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hc : A.X.x.e.pst ≠ .cap)
    (h : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.pkill = true) :
    A.X.pkill = true ∨ A.ends win A.X.x.e.pl = true := by
  rw [stT6_pkill, if_neg hc] at h
  cases hp : A.X.pkill
  · right
    rw [hp, Bool.false_or] at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1
  · left; rfl

variable (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)

/-- **`sedge` only on a valid slot, along the run.** -/
theorem sedge_actv_run6 (A0 : EngBA)
    (h0 : ∀ l s, A0.X.sedge l s = true → A0.X.x.e.actv l s = true) :
    ∀ n l s, (runBT6 P win usb sreq isArm edge ftwt pett kt n A0).X.sedge l s = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt n A0).X.x.e.actv l s = true
  | 0, l, s, h => h0 l s h
  | n + 1, l, s, h => by
    rw [runBT6_succ P win usb sreq isArm edge ftwt pett kt n A0] at h ⊢
    exact sedge_actvT6 P win usb sreq isArm edge _ _ _ _ l s h

/-- **The kill's provenance on K6's armed run**: a killed capture of `y` at cycle `n` follows an end
of `y`'s arming at `n - 1` or `n - 2`, from a start with no kill pending. -/
theorem kill_prov6 (A0 : EngBA) (h0 : A0.X.pkill = false) (y : Lane) (n : Nat)
    (hW : ∀ j, j < n → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A0).X)
    (hkc : (runBT6 P win usb sreq isArm edge ftwt pett kt n A0).X.kc = true)
    (hp : (runBT6 P win usb sreq isArm edge ftwt pett kt n A0).X.x.e.pl = y) :
    ∃ j, j < n ∧ n ≤ j + 2 ∧ (runBT6 P win usb sreq isArm edge ftwt pett kt j A0).ends win y = true := by
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  unfold EngBK.kc at hkc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkc
  obtain ⟨hc, hk⟩ := hkc
  cases n with
  | zero =>
    have h0' : (runBT6 P win usb sreq isArm edge ftwt pett kt 0 A0).X.pkill = false := h0
    rw [h0'] at hk; exact absurd hk (by decide)
  | succ m =>
    rw [hR m] at hc hk hp
    rw [stT6_pst] at hc
    rw [stT6_pl] at hp
    obtain ⟨hwt, hpl⟩ := portNextB_cap_from P usb sreq _ hc
    rw [base_e] at hwt hpl
    have hp' := hpl.symm.trans hp
    rcases pkill_srcT6 P win usb sreq isArm edge _ _ _ _ (by rw [hwt]; decide) hk with hk1 | he
    · cases m with
      | zero =>
        have h0' : (runBT6 P win usb sreq isArm edge ftwt pett kt 0 A0).X.pkill = false := h0
        rw [h0'] at hk1; exact absurd hk1 (by decide)
      | succ m' =>
        rw [hR m'] at hwt hp' hk1
        rw [stT6_pst] at hwt
        rw [stT6_pl] at hp'
        obtain ⟨hrq, hpl0⟩ := portNextB_wait_from P usb sreq _ hwt
        rw [base_e] at hrq hpl0
        have hp0 := hpl0.symm.trans hp'
        rcases pkill_srcT6 P win usb sreq isArm edge _ _ _ _ (by rw [hrq]; decide) hk1 with
          hk0 | he0
        · rcases (hW m' (by omega)).ki hk0 with h | h <;> rw [hrq] at h <;>
            exact absurd h (by decide)
        · exact ⟨m', by omega, by omega, by rw [hp0] at he0; exact he0⟩
    · exact ⟨m, by omega, by omega, by rw [hp'] at he; exact he⟩

/-- **`kc` on a stretch**: from cycle `s`, over `T` cycles, no killed capture lands on `y` when `y`'s
arming does not end from two cycles before the stretch to its end. -/
theorem kc_stretch6 (A0 : EngBA) (h0 : A0.X.pkill = false) (y : Lane) (s T : Nat)
    (hW : ∀ j, j < s + T → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j A0).X)
    (hnf : ∀ j, s ≤ j + 2 → j < s + T →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j A0).ends win y = false) :
    ∀ n, n < T → ¬((runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.kc = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt (s + n) A0).X.x.e.pl = y) := by
  rintro n hn ⟨hkc, hp⟩
  obtain ⟨j, hj, hj2, he⟩ := kill_prov6 P win usb sreq isArm edge ftwt pett kt A0 h0 y (s + n)
    (fun j hj => hW j (by omega)) hkc hp
  rw [hnf j (by omega) (by omega)] at he
  exact absurd he (by decide)

end

#print axioms sedge_actv_step6
#print axioms bh_of_nef
#print axioms nef_of_unarmed
#print axioms sedge_actvT6
#print axioms pkill_srcT6
#print axioms sedge_actv_run6
#print axioms kill_prov6
#print axioms kc_stretch6

end JLane
