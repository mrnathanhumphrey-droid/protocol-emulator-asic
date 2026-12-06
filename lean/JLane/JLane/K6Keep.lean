import JLane.K6Edge
/-!
# S6 B4 -- the kept index on K6's armed run (`hidxA`'s K6 form, 12-06)

On the old engine `OrderH.hidxA` fixed the kept index by POSITION: the word fetched immediately
after the ARM (`nr + 1` at the arming), the edge word under edge-first order. On K6 that position
is not fixed: the edge word is fetched at the FT ARM's capture, before or after PC+1 (`K6Ord`'s
shapes A and B), so "ARM + 1" can name PC+1. What K6 keeps is the edge word, and the edge word
is the TAGGED word (`TagProv`, the converse of contract `edge_tag`).

So the K6 form names the kept word by its TAG:

* `KeepTagAt A y kk` -- `y` holds a tagged word with index `kk` in a valid slot;
* `ready_ft_edge_tag6` -- at an edge `f` of `y` (its hit), if the kept index `kt` of that cycle
  names a tagged slot word, then at `f + 1` that word is `y`'s valid head, holds the lane's
  retirement index, and `y` is released that cycle: `K6Edge.ready_ft_edge_K6` at `c = f`, the
  conclusion `OrderH.ready_ft_edge_head` gave on the old engine;
* `ready_ft_edge_tagRun6` -- the same at every edge of a run whose `kt` meets `KeepTag`.

**Measured on the chip (RTL-6).** The replay of agent 1's `quick_b7` trace (20,000 rows, 222
flushes) computes the kept index by exactly this rule (`model/step_b.k_kept`: the tagged word at
an edge, the head at a timeout, Lean `keepT`) and matches the RTL on every field.

Not here: that the tagged word is in a SLOT by the edge (rather than in the buffer or in flight)
is the certificate's `ft_edge` timing (`FlushKeep.ft_edge_margin_scan`); that a lane holds at most
one tagged slot word is not stated (the premise asks for one, not the only one).
-/
namespace JLane

/-- `y` holds a TAGGED word with index `kk` in a valid slot. -/
def KeepTagAt (A : EngBA) (y : Lane) (kk : Nat) : Prop :=
  ∃ s, A.X.x.e.actv y s = true ∧ A.X.sedge y s = true ∧ A.X.x.sq y s = kk

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **The kept index names the tagged slot word, at every edge** (K6's `hidxA`). -/
def KeepTag (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) : Prop :=
  ∀ f y, (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).hit y = true →
    KeepTagAt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0) y
      (kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y)

/-- **ft_edge from the tag** (S6 B4): at an edge `f` of `y` whose kept index names a tagged slot
word, at `f + 1` that word is `y`'s valid head, holds the lane's retirement index, and `y` is
released that cycle. -/
theorem ready_ft_edge_tag6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (f : Nat)
    (hW : Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X)
    (hnc : ArmNCA (runBT6 P win usb sreq isArm edge ftwt pett kt f A0))
    (hhit : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).hit y = true)
    (hk : KeepTagAt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0) y
      (kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y)) :
    (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.headValid y = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.sel y)
        = (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.nr y ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.ts y + 1
        = (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.now := by
  obtain ⟨s, hv, -, hq⟩ := hk
  have harm : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).armed y = true := by
    unfold EngBA.hit at hhit
    simp only [Bool.and_eq_true] at hhit
    exact hhit.1
  exact ready_ft_edge_K6 P win usb sreq isArm edge ftwt pett kt A0 y f f s (Nat.le_refl f)
    (fun j h1 h2 => by rw [show j = f by omega]; exact hW) hnc harm
    (fun j h1 h2 => absurd h2 (by omega)) hhit ⟨hv, hq⟩

/-- **ft_edge at every edge of a run whose kept index names the tagged word** (`KeepTag`). -/
theorem ready_ft_edge_tagRun6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool)
    (kt : Nat → Lane → Nat) (A0 : EngBA)
    (hK : KeepTag P win usb sreq isArm edge ftwt pett kt A0) (y : Lane) (f : Nat)
    (hW : Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X)
    (hnc : ArmNCA (runBT6 P win usb sreq isArm edge ftwt pett kt f A0))
    (hhit : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).hit y = true) :
    (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.headValid y = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.sel y)
        = (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.nr y ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.ts y + 1
        = (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.now :=
  ready_ft_edge_tag6 P win usb sreq isArm edge ftwt pett kt A0 y f hW hnc hhit (hK f y hhit)

end

end JLane

#print axioms JLane.ready_ft_edge_tag6
#print axioms JLane.ready_ft_edge_tagRun6
