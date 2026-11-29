import JLane.RtlStepK
import JLane.ArmT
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
* **The quiet lemma** (in `K6Quiet` since S5a, 11-29: it goes through the renaming's
  simulations; nothing else in K6 imports the renaming). Where nothing K6-specific fires this cycle -- no FT writeback chooses the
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

end

end JLane
