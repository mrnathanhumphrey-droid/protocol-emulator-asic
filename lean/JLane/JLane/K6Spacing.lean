import JLane.K6Head
/-!
# S6 K8, batch B1 -- flush spacing on K6's armed run (12-01)

K6's counterpart of `ComposeB.flush_spacing_runBA` / `flush_spacing_runBK` (K8): after an end of
`y`'s arming at `n` -- its edge or its timeout -- no end at `n + 1` or `n + 2`. The end disarms `y`;
an end needs the lane armed (`unarmed_ends`); re-arming needs `y`'s own arming writeback, and the
cycle after the end `y` is not in the dispatcher (`K6Head.no_disp_flush1`: armed at the end, so
neither current nor picked). No `ScanOk` bridge: on K6 the run of record is the armed run itself.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **No arming writeback of `y` the cycle after its end.** -/
theorem no_arms_flush1 (hnc : ArmNCA A0) (y : Lane) (n : Nat) (he : (𝓡 n).ends win y = true) :
    (𝓡 (n + 1)).arms P isArm y = false := by
  have h1 := no_disp_flush1 P win usb sreq isArm edge ftwt pett kt A0 hnc y n he
  cases ha : (𝓡 (n + 1)).arms P isArm y
  · rfl
  · exfalso
    unfold EngBA.arms at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact h1 ⟨by rw [ha.1.1.1]; decide, ha.1.1.2.symm⟩

/-- **K8 on K6's armed run**: an end of `y`'s arming at `n` is followed by none at `n + 1`, `n + 2`. -/
theorem spacing_runBT6 (hnc : ArmNCA A0) (y : Lane) (n : Nat) (he : (𝓡 n).ends win y = true) :
    (𝓡 (n + 1)).ends win y = false ∧ (𝓡 (n + 2)).ends win y = false := by
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  have ha1 : (𝓡 (n + 1)).armed y = false := by
    rw [hR n, stepBT6_armed, if_pos he]
  have he1 := (unarmed_ends win (𝓡 (n + 1)) y ha1).2
  have hna := no_arms_flush1 P win usb sreq isArm edge ftwt pett kt A0 hnc y n he
  have ha2 : (𝓡 (n + 2)).armed y = false := by
    rw [show n + 2 = n + 1 + 1 by omega, hR (n + 1), stepBT6_armed, he1, hna]
    simp [ha1]
  exact ⟨he1, (unarmed_ends win (𝓡 (n + 2)) y ha2).2⟩

/-- **K8 at an edge** (`flush_spacing_runBA`'s form): an edge of `y` at `n` is followed by no end
of its arming at `n + 1`, `n + 2`. -/
theorem hit_spacing_runBT6 (hnc : ArmNCA A0) (y : Lane) (n : Nat) (hh : (𝓡 n).hit y = true) :
    (𝓡 (n + 1)).ends win y = false ∧ (𝓡 (n + 2)).ends win y = false :=
  spacing_runBT6 P win usb sreq isArm edge ftwt pett kt A0 hnc y n (by simp [EngBA.ends, hh])

end

#print axioms no_arms_flush1
#print axioms spacing_runBT6
#print axioms hit_spacing_runBT6

end JLane
