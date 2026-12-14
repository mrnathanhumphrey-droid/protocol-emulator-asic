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
is the certificate's `ft_edge` timing (`FlushKeep.ft_edge_margin_scan`). That a lane holds at
most one tagged word -- so the premise's tagged slot word is the only one, and `KeepTagAt` names one
index -- is `TagUniq` (item 4, 12-07): `tagU_run`, `slot_tag_unique`, `keepTagAt_unique`.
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

/-! ### The keep premise from the tag and the head (S6 check row "keep premise", 12-06)

`K6Head.head_valid_runBT6` asks, at every end of `y`'s arming, that the kept word is present
(`hasEdge y kt`). At an EDGE that is `KeepTagAt` (a tagged slot word); at a TIMEOUT it is the
head (`OkA.keepT`: the kept index is the head's), given the head is valid there. A timeout with an
empty head is K5's survive -- not seen on the chip (agent 1, 12-06: 0 of ~1,900 FT timeouts over
the quick_b7 sweep and all 16 run_ftflush images) -- and stays a premise here. -/

/-- **The kept word is present at an end**: at an edge from `KeepTagAt`, at a timeout from a
valid head holding the kept index. -/
theorem hasEdge_of_keep6 (win : Engine → Option Lane) (A : EngBA) (y : Lane) (kk : Nat)
    (he : A.ends win y = true)
    (hhit : A.hit y = true → KeepTagAt A y kk)
    (htmo : A.tmo win y = true →
      A.X.x.e.headValid y = true ∧ A.X.x.sq y (A.X.x.e.sel y) = kk) :
    A.X.base.hasEdge y kk = true := by
  have hslot : ∀ s, A.X.x.e.actv y s = true → A.X.x.sq y s = kk →
      A.X.base.hasEdge y kk = true := by
    intro s hv hq
    have hin : A.X.base.inSlot y kk s = true := by
      unfold EngB.inSlot
      rw [base_e, baseA_sq, hv, hq]
      simp
    unfold EngB.hasEdge
    cases s <;> simp [hin]
  unfold EngBA.ends at he
  cases hh : A.hit y with
  | true =>
    obtain ⟨s, hv, -, hq⟩ := hhit hh
    exact hslot s hv hq
  | false =>
    rw [hh, Bool.false_or] at he
    obtain ⟨hv, hq⟩ := htmo he
    exact hslot (A.X.x.e.sel y) hv hq

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **`head_valid_runBT6`'s `hedge` from the keep** (S6 check row): `KeepTag` at every edge before
`t`, and a valid head holding the kept index at every timeout before `t`. -/
theorem hedge_of_keep6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (A0 : EngBA) (y : Lane) (t : Nat)
    (hK : KeepTag P win usb sreq isArm edge ftwt pett kt A0)
    (hT : ∀ f, f < t → (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).tmo win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.headValid y = true ∧
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.sq y
        ((runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.sel y)
        = kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y) :
    ∀ f, f < t → (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).ends win y = true →
      (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.base.hasEdge y
        (kt (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now y) = true :=
  fun f hf he => hasEdge_of_keep6 win _ y _ he (fun hh => hK f y hh) (hT f hf)

end

end JLane

#print axioms JLane.ready_ft_edge_tag6
#print axioms JLane.ready_ft_edge_tagRun6
#print axioms JLane.hasEdge_of_keep6
#print axioms JLane.hedge_of_keep6
