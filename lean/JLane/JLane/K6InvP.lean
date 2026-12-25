import JLane.K6RunP
import JLane.K6Fire
/-!
# a2/dstar re-host, stage R1 -- the run invariants across a plain edge and a plain timeout

`K6Wf.Wf6` (the slots, buffer and port well-formed) and `K6Ord.Ord6` (words in fetch order) are
the run invariants every K6 closure takes (`hW`). On the RTL-side step (`K6P.stepBPR6`) the state
is K6's flush step `stepBK6` -- on the halted-lanes program, under the mask, with the flush set the
FALLTHROUGH ends only -- followed by two maps that touch only `ts` and the rebase bit: the
timeout's `keepTs` and the plain edge's `rebase`. Neither invariant reads `ts` or `reb`, so:

* `wf6_keepTsP`, `wf6_rebase`, `ord6_keepTsP`, `ord6_rebase` -- the two maps keep both invariants
  (the `K6Fire.wf6_fireTs` pattern);
* **`wf6_stepP`**, **`ord6_stepP`** -- the RTL-side step keeps `Wf6` / `Ord6` given `stepBK6`'s own
  step premises (`Ok6`, `OkOrd`) for the call it makes. A plain edge (no flush: `fl` is false on a
  non-FT lane, `K6P` / `ArmP.fl_of_not_ft`) and a plain timeout (the lane halts: `P.haltP`) are
  inside `wf6_step` / `ord6_step` as stated: both are generic in the program, the winner and the
  flush set.

So R1 adds no new premise class: the RTL-side run's invariants are K6's, with K6's `Ok6` / `OkOrd`
asked of the RTL-side call.
-/
namespace JLane

theorem wf6_keepTsP (keep : Lane → Bool) (X0 X : EngBK) (h : Wf6 X) :
    Wf6 (EngBK.keepTs keep X0 X) := by
  cases X with
  | mk x pkill reb pedge bedge sedge =>
    cases pkill <;> exact ⟨h.disp, h.hf, h.fe, h.fnb, h.bh, h.sf, h.ki⟩

theorem wf6_rebase (pe : Lane → Bool) (now : Nat) (off : Lane → Nat) (X : EngBK) (h : Wf6 X) :
    Wf6 (EngBK.rebase pe now off X) := by
  cases X with
  | mk x pkill reb pedge bedge sedge =>
    cases pkill <;> exact ⟨h.disp, h.hf, h.fe, h.fnb, h.bh, h.sf, h.ki⟩

theorem ord6_keepTsP (keep : Lane → Bool) (X0 X : EngBK) (h : Ord6 X) :
    Ord6 (EngBK.keepTs keep X0 X) :=
  ⟨h.ol, h.o3, h.o4, h.o5⟩

theorem ord6_rebase (pe : Lane → Bool) (now : Nat) (off : Lane → Nat) (X : EngBK) (h : Ord6 X) :
    Ord6 (EngBK.rebase pe now off X) :=
  ⟨h.ol, h.o3, h.o4, h.o5⟩

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- **`Wf6` across the RTL-side step**, given `stepBK6`'s `Ok6` for the call it makes. -/
theorem wf6_stepP (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)
    (hW : Wf6 B.A.X)
    (hO : Ok6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X) :
    Wf6 (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X :=
  wf6_rebase _ _ _ _ (wf6_keepTsP _ _ _
    (wf6_step (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X
      hW hO))

/-- **`Ord6` across the RTL-side step**, given `stepBK6`'s `Ok6` / `OkOrd` for its call. -/
theorem ord6_stepP (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)
    (hW : Wf6 B.A.X) (hR : Ord6 B.A.X)
    (hO : Ok6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X)
    (hD : OkOrd (winA win B.mask) (B.fl win) (B.tmo win) k B.A.X) :
    Ord6 (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X :=
  ord6_rebase _ _ _ _ (ord6_keepTsP _ _ _
    (ord6_step (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X
      hW hR hO hD))

end

#print axioms wf6_stepP
#print axioms ord6_stepP

end JLane
