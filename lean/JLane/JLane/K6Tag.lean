import JLane.K6QInv
/-!
# S6 L1 / L2, step 3 -- the tag's provenance, and `K6StretchW` from the run (11-29)

`K6TrajW.QuietW`'s `cap` and `iss` fields say a TAGGED fetch of `y` agrees with BufEng: its issue
latches the spare (`!sel y`), and its capture does not target `y`'s head. The model's tag is the run
input `pett` (the RTL's `pedge`, checked against the trace by piece 5's replay). Contract
`edge_tag` says one direction: a fetch carrying the edge word issues tagged. What `cap` / `iss`
need is the converse -- a tagged fetch of `y` IS the edge word of the FT ARM `y` holds, the newest
word it holds -- read here at the step, as the named premise `TagProv` (owed: the converse of
`edge_tag`, Wilson's ruling; it stays a premise until then):

* `TagProv.iss` -- at a tagged issue for `y`: `y`'s head is valid (the ARM, or the word ahead of it,
  is held), the issue is not branch 1's (branch 1 refetches a branch target, never an edge word),
  `y` is not retiring that cycle -- or, retiring, its spare is valid with no no-swap writeback
  (12-07, measured: dwrace2 row 3005, the word ahead of the FT ARM retires as the slot issues the
  ARM's edge word; the issue is then a second fetch, `pbNext_full`) -- and `y`'s arming does not
  end that cycle (an edge word is not fetched in the cycle its lane is flushed);
* `TagProv.ret` -- at a retiring writeback of `y` that is NOT the FT ARM's own (`ftw y = false`)
  while its tagged, unkilled fetch is in flight (P_REQ / P_WAIT): the fetch is a second fetch
  (`pb`, the ARM in the spare behind the word ahead), the spare is valid, and the writeback swaps
  (the retiring word is the word ahead). The FT ARM's own writeback is exempt (12-06, RTL-6
  replay of quick_b7: there the edge word's first fetch is in flight, the spare empty, no swap --
  K6's edge-first window, at 222 of 223 FT writebacks; restricted, `ret` held at every firing).
  `capW_run` reads it only on flight cycles with no FT writeback of `y` (its `hnw`);
* `TagProv.surv` -- at a timeout of `y` that meets its kept word in flight (K5's survive), the
  surviving fetch is untagged: it is the PC+1 refill, never the edge word (`k6_pc1_first`'s reading
  in the no-swap window).

From these: `issW_of_head` (BufEng's latch for an issue is the fetch slot, the spare behind a
valid head, unless branch 1) gives `iss`; `capW_run` traces a capture of `y` back through the port's
fixed P_REQ -> P_WAIT -> P_CAP to its issue three cycles earlier and follows `y`'s select and head
through the flight (`head_flightT6`) -- a first fetch still latches the spare at its capture, a
second fetch finds the head valid -- which gives `cap`. `k6StretchW_run` assembles `K6StretchW`
(every field of `QuietW`, `Wf6`, `ns` / `bh`) from the run: `fl` and `kc` from no end of `y`'s
arming from three cycles before the stretch (`kc_stretch6`), `nw` from no FT writeback of `y` on
it, `bh` from `ns` (`bh_of_nef`), `ns` itself a premise here (`nef_of_unarmed` gives it for an
unarmed lane).
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **An issue to a full lane is a second fetch** (12-07, item 7b): from the scan, an issue to `y`
(not branch 1's) whose head and spare are both valid is the slot's -- the round robin wants no fetch
for a full lane -- so it is filed as a second fetch. -/
theorem pbNext_full (x : EngB) (y : Lane) (hp : x.e.pst = .scan)
    (hne : (portNextB P usb sreq x).pst ≠ .scan) (hy : (portNextB P usb sreq x).pl = y)
    (hb : br1 P x.e ≠ some y) (hh : x.e.headValid y = true) (hs : x.e.spareValid y = true) :
    pbNext P usb sreq x = true := by
  have hwf : x.e.wantFetch y = false := by
    unfold Engine.wantFetch; rw [hh, hs]; rfl
  unfold portNextB at hne hy
  unfold pbNext
  rw [hp] at hne hy ⊢
  simp only at hne hy ⊢
  cases hu : usbFirst P usb x.e with
  | true =>
    rw [if_pos hu] at hy
    unfold usbFirst at hu
    cases hbr : br1 P x.e with
    | none => rw [hbr] at hu; simp at hu
    | some w =>
      rw [portNextM_br1 P x hp hbr] at hy
      exact absurd (hbr.trans (congrArg some hy)) hb
  | false =>
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at hne hy ⊢
    cases hsr : sreq x with
    | some w =>
      rw [hsr] at hy
      simp only at hy ⊢
      rw [hy]; exact hs
    | none =>
      rw [hsr] at hne hy
      simp only at hne hy
      cases hbr : br1 P x.e with
      | some w =>
        rw [portNextM_br1 P x hp hbr] at hy
        exact absurd (hbr.trans (congrArg some hy)) hb
      | none =>
        by_cases hc : (P.live x.e.prr && x.wantM x.e.prr) = true
        · rw [portNextM_br2 P x hp hbr hc] at hy
          simp only at hy
          unfold EngB.wantM at hc
          rw [hy, hwf] at hc
          simp at hc
        · rw [portNextM_skip P x hp hbr hc] at hne
          exact absurd rfl hne

/-- A P_REQ port came from the scan. -/
theorem portNextB_req_from (x : EngB) (h : (portNextB P usb sreq x).pst = .req) :
    x.e.pst = .scan := by
  by_cases hs : x.e.pst = .scan
  · exact hs
  · rw [(portNextB_of_ne P usb sreq x hs).1] at h
    cases hp : x.e.pst with
    | scan => exact absurd hp hs
    | req => simp [portNext, hp] at h
    | wait => simp [portNext, hp] at h
    | cap => simp [portNext, hp] at h

/-- **BufEng's latch at an issue**: the issued lane's fetch slot, unless the issue is branch 1's. -/
theorem issue_slot (x : EngB) (hp : x.e.pst = .scan) (hne : (portNextB P usb sreq x).pst ≠ .scan) :
    (portNextB P usb sreq x).pslot = x.e.fetchSlot (portNextB P usb sreq x).pl ∨
      br1 P x.e = some (portNextB P usb sreq x).pl := by
  have hM : (portNextM P x).pst ≠ .scan →
      (portNextM P x).pslot = x.e.fetchSlot (portNextM P x).pl ∨
        br1 P x.e = some (portNextM P x).pl := by
    intro hn
    cases hb : br1 P x.e with
    | some w => right; rw [portNextM_br1 P x hp hb]
    | none =>
      by_cases hc : (P.live x.e.prr && x.wantM x.e.prr) = true
      · left; rw [portNextM_br2 P x hp hb hc]
      · rw [portNextM_skip P x hp hb hc] at hn; exact absurd rfl hn
  cases hu : usbFirst P usb x.e with
  | true => rw [(portNextB_usb P usb sreq x hp hu).1] at hne ⊢; exact hM hne
  | false =>
    cases hs : sreq x with
    | none => rw [(portNextB_none P usb sreq x hp hu hs).1] at hne ⊢; exact hM hne
    | some w => left; rw [(portNextB_slot P usb sreq x hp hu hs).1]

/-- **`QuietW.iss` from the issue's provenance**: an issue for `y` behind a valid head, not branch
1's, latches the spare in BufEng too. -/
theorem issW_of_head (x : EngB) (y : Lane) (hp : x.e.pst = .scan)
    (hne : (portNextB P usb sreq x).pst ≠ .scan) (hpl : (portNextB P usb sreq x).pl = y)
    (hv : x.e.headValid y = true) (hb : br1 P x.e ≠ some y) :
    (portNextB P usb sreq x).pslot = !x.e.sel y := by
  rcases issue_slot P usb sreq x hp hne with h | h
  · rw [h, hpl]; unfold Engine.fetchSlot; rw [if_pos hv]
  · rw [hpl] at h; exact absurd h hb

/-- **The tag's provenance at a cycle** (the converse of contract `edge_tag`, read at the step; see
the header). -/
structure TagProv (y : Lane) (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    Prop where
  iss : pet = true → A.X.x.e.pst = .scan → (portNextB P usb sreq A.X.base).pst ≠ .scan →
    (portNextB P usb sreq A.X.base).pl = y →
    A.X.x.e.headValid y = true ∧ br1 P A.X.x.e ≠ some y ∧
      (¬RetL P A.X.x y ∨ (A.X.x.e.spareValid y = true ∧ nwK ftw A.X y = false)) ∧
      A.ends win y = false
  ret : A.X.pedge = true → (A.X.x.e.pst = .req ∨ A.X.x.e.pst = .wait) → A.X.pkill = false →
    A.X.x.e.pl = y → RetL P A.X.x y → ftw y = false →
    A.X.x.pb = true ∧ A.X.x.e.spareValid y = true ∧ nwK ftw A.X y = false
  surv : A.ends win y = true → A.tmo win y = true → A.X.x.e.pl = y →
    (A.X.x.e.pst = .req ∨ A.X.x.e.pst = .wait) → A.X.x.psq = k y → A.X.pedge = false

/-! ### One cycle of the armed run, read for the port and `y`'s head -/

theorem stT6_pedge (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.pedge =
      (if A.X.x.e.pst = .cap then false
       else if (decide (A.X.x.e.pst = .scan) &&
          !decide ((portNextB P usb sreq A.X.base).pst = .scan)) = true then pet
       else A.X.pedge) := rfl

theorem stT6_pb (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.pb = pbNext P usb sreq A.X.base := rfl

theorem stT6_pslot (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.pslot =
      (if (decide (A.X.x.e.pst = .scan) && !decide ((portNextB P usb sreq A.X.base).pst = .scan) &&
          pet) = true
        then !A.X.x.e.sel (portNextB P usb sreq A.X.base).pl
        else (portNextB P usb sreq A.X.base).pslot) := rfl

theorem stT6_sel (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (l : Lane) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel l =
      (if A.ends win l = true then keepSlot A.X.base l (k l)
       else selR P (nwK ftw A.X) A.X.base l) := rfl

theorem stT6_actv (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (l : Lane)
    (s : Slot) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.actv l s =
      (if A.ends win l = true then A.X.base.hasEdge l (k l) && decide (s = keepSlot A.X.base l (k l))
       else if (A.X.kc && decide (l = A.X.base.e.pl) && capTo A.X.base l s) = true then false
       else if A.X.base.e.st = .wb ∧ l = A.X.base.e.cur ∧ s = A.X.base.e.sel A.X.base.e.cur ∧
          P.ret A.X.base.e.now A.X.base.e.cur = true then false
       else if A.X.fill6 l s = true then true
       else A.X.base.e.actv l s) := rfl

/-- A cycle in P_REQ / P_WAIT with no kill pending: the port's lane, second-fetch flag, latched
slot and tag carry over. -/
theorem flight_stepT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hs : A.X.x.e.pst ≠ .scan) (hc : A.X.x.e.pst ≠ .cap) (hk : A.X.pkill = false) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.pl = A.X.x.e.pl ∧
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.pb = A.X.x.pb ∧
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.pslot = A.X.x.e.pslot ∧
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.pedge = A.X.pedge := by
  have hb := baseA_nokill A.X hk
  have hpn := portNextB_of_ne P usb sreq A.X.base (by rw [base_e]; exact hs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stT6_pl, hpn.1, base_e]
    cases hp : A.X.x.e.pst with
    | scan => exact absurd hp hs
    | req => simp [portNext, hp]
    | wait => simp [portNext, hp]
    | cap => exact absurd hp hc
  · rw [stT6_pb, hpn.2, hb]
  · rw [stT6_pslot, if_neg (by simp [hs]), hpn.1, base_e]
    cases hp : A.X.x.e.pst with
    | scan => exact absurd hp hs
    | req => simp [portNext, hp]
    | wait => simp [portNext, hp]
    | cap => exact absurd hp hc
  · rw [stT6_pedge, if_neg hc, if_neg (by simp [hs])]

/-- No kill pending after a cycle not in P_CAP: none before. -/
theorem pkill_prevT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hc : A.X.x.e.pst ≠ .cap)
    (h : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.pkill = false) : A.X.pkill = false := by
  rw [stT6_pkill, if_neg hc] at h
  cases hp : A.X.pkill
  · rfl
  · rw [hp, Bool.true_or] at h; exact absurd h (by decide)

/-- An issue: the tag is the cycle's input; a tagged issue latches the spare of the issued lane. -/
theorem issue_stepT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA)
    (hs : A.X.x.e.pst = .scan) (hne : (portNextB P usb sreq A.X.base).pst ≠ .scan) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.pedge = pet ∧
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.pl = (portNextB P usb sreq A.X.base).pl ∧
      (pet = true → (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.pslot =
        !A.X.x.e.sel (portNextB P usb sreq A.X.base).pl) := by
  refine ⟨?_, rfl, fun hp => ?_⟩
  · rw [stT6_pedge, if_neg (by rw [hs]; decide), if_pos (by simp [hs, hne])]
  · rw [stT6_pslot, if_pos (by simp [hs, hne, hp])]

/-- **`y`'s select and head through a cycle** not in P_CAP, `y` not flushed: not retiring, both
carry over; retiring with a swap and a valid spare, the head is the spare's word. -/
theorem head_flightT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hc : A.X.x.e.pst ≠ .cap) (hfl : A.ends win y = false) :
    (¬RetL P A.X.x y →
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y = A.X.x.e.sel y ∧
      (A.X.x.e.headValid y = true →
        (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.headValid y = true)) ∧
    (RetL P A.X.x y → nwK ftw A.X y = false → A.X.x.e.spareValid y = true →
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.headValid y = true) := by
  have hkc : A.X.kc = false := by
    unfold EngBK.kc
    cases h : decide (A.X.x.e.pst = .cap)
    · rfl
    · exact absurd (of_decide_eq_true h) hc
  have hsel : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y
      = selR P (nwK ftw A.X) A.X.base y := by
    rw [stT6_sel, if_neg (by rw [hfl]; decide)]
  have hact : ∀ s, (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.actv y s =
      (if A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ s = A.X.x.e.sel A.X.x.e.cur ∧
          P.ret A.X.x.e.now A.X.x.e.cur = true then false
       else if A.X.fill6 y s = true then true else A.X.x.e.actv y s) := by
    intro s
    rw [stT6_actv, if_neg (by rw [hfl]; decide), hkc, Bool.false_and, Bool.false_and,
      if_neg (by decide), base_e]
  constructor
  · intro hnr
    have hnr' : ¬(A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ P.ret A.X.x.e.now A.X.x.e.cur = true) :=
      hnr
    have hs' : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y = A.X.x.e.sel y := by
      rw [hsel]
      unfold selR
      split
      · rw [base_e]
      · unfold selNext; rw [base_e, if_neg hnr']
    refine ⟨hs', fun hv => ?_⟩
    unfold Engine.headValid
    rw [hs', hact, if_neg (fun h => hnr' ⟨h.1, h.2.1, h.2.2.2⟩)]
    split
    · rfl
    · exact hv
  · intro hr hnw hsv
    have hr' : A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ P.ret A.X.x.e.now A.X.x.e.cur = true := hr
    have hs' : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y = !A.X.x.e.sel y := by
      rw [hsel]
      unfold selR
      rw [hnw]
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold selNext
      rw [base_e, if_pos hr']
    unfold Engine.headValid
    rw [hs', hact]
    rw [if_neg ?_]
    · split
      · rfl
      · exact hsv
    · intro h
      have h2 := h.2.2.1
      rw [← h.2.1] at h2
      cases hh : A.X.x.e.sel y <;> rw [hh] at h2 <;> exact absurd h2 (by decide)

variable (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

theorem cap_backT6 (j : Nat) (h : (𝓡 (j + 1)).X.x.e.pst = .cap) :
    (𝓡 j).X.x.e.pst = .wait ∧ (𝓡 (j + 1)).X.x.e.pl = (𝓡 j).X.x.e.pl := by
  rw [runBT6_succ P win usb sreq isArm edge ftwt pett kt j A0, stT6_pst] at h
  rw [runBT6_succ P win usb sreq isArm edge ftwt pett kt j A0, stT6_pl]
  obtain ⟨a, b⟩ := portNextB_cap_from P usb sreq _ h
  rw [base_e] at a b
  exact ⟨a, b⟩

theorem wait_backT6 (j : Nat) (h : (𝓡 (j + 1)).X.x.e.pst = .wait) :
    (𝓡 j).X.x.e.pst = .req ∧ (𝓡 (j + 1)).X.x.e.pl = (𝓡 j).X.x.e.pl := by
  rw [runBT6_succ P win usb sreq isArm edge ftwt pett kt j A0, stT6_pst] at h
  rw [runBT6_succ P win usb sreq isArm edge ftwt pett kt j A0, stT6_pl]
  obtain ⟨a, b⟩ := portNextB_wait_from P usb sreq _ h
  rw [base_e] at a b
  exact ⟨a, b⟩

theorem req_backT6 (j : Nat) (h : (𝓡 (j + 1)).X.x.e.pst = .req) :
    (𝓡 j).X.x.e.pst = .scan ∧ (portNextB P usb sreq (𝓡 j).X.base).pst ≠ .scan ∧
      (𝓡 (j + 1)).X.x.e.pl = (portNextB P usb sreq (𝓡 j).X.base).pl := by
  rw [runBT6_succ P win usb sreq isArm edge ftwt pett kt j A0, stT6_pst] at h
  have a := portNextB_req_from P usb sreq _ h
  rw [base_e] at a
  refine ⟨a, by rw [h]; decide, ?_⟩
  rw [runBT6_succ P win usb sreq isArm edge ftwt pett kt j A0, stT6_pl]

/-- **`QuietW.cap` from the tag's provenance**: a tagged, unkilled capture of `y` at cycle `n` does
not target `y`'s head, and finds it valid, given `TagProv` on the issue and flight cycles and no end
of `y`'s arming on the two flight cycles (at the issue `TagProv.iss` excludes it), from a start
with the port scanning. -/
theorem capW_run (h0 : A0.X.x.e.pst = .scan) (y : Lane) (n : Nat)
    (hT : ∀ j, j < n → n ≤ j + 3 →
      TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now) (kt (𝓡 j).X.x.e.now)
        (𝓡 j))
    (hnf : ∀ j, j < n → n ≤ j + 2 → (𝓡 j).ends win y = false)
    (hnw : ∀ j, j < n → n ≤ j + 2 → ftwt (𝓡 j).X.x.e.now y = false) :
    (𝓡 n).X.x.e.pst = .cap → (𝓡 n).X.x.e.pl = y → (𝓡 n).X.pedge = true →
      (𝓡 n).X.pkill = false → (𝓡 n).X.tgtHead = false ∧ (𝓡 n).X.x.e.headValid y = true := by
  intro hc hpl hpe hpk
  have h0' : (𝓡 0).X.x.e.pst = .scan := h0
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  rcases n with _ | _ | _ | i
  · rw [h0'] at hc; exact absurd hc (by decide)
  · obtain ⟨hw, _⟩ := cap_backT6 P win usb sreq isArm edge ftwt pett kt A0 0 hc
    rw [h0'] at hw; exact absurd hw (by decide)
  · obtain ⟨hw, _⟩ := cap_backT6 P win usb sreq isArm edge ftwt pett kt A0 1 hc
    obtain ⟨hq, _⟩ := wait_backT6 P win usb sreq isArm edge ftwt pett kt A0 0 hw
    rw [h0'] at hq; exact absurd hq (by decide)
  · -- the port's history: P_CAP at i + 3, P_WAIT at i + 2, P_REQ at i + 1, the issue at i
    obtain ⟨hw2, hl32⟩ := cap_backT6 P win usb sreq isArm edge ftwt pett kt A0 (i + 2) hc
    obtain ⟨hq1, hl21⟩ := wait_backT6 P win usb sreq isArm edge ftwt pett kt A0 (i + 1) hw2
    obtain ⟨hs0, hne0, hl10⟩ := req_backT6 P win usb sreq isArm edge ftwt pett kt A0 i hq1
    have hy2 : (𝓡 (i + 2)).X.x.e.pl = y := hl32.symm.trans hpl
    have hy1 : (𝓡 (i + 1)).X.x.e.pl = y := hl21.symm.trans hy2
    have hy0 : (portNextB P usb sreq (𝓡 i).X.base).pl = y := hl10.symm.trans hy1
    -- no kill pending in flight
    have hk2 : (𝓡 (i + 2)).X.pkill = false := by
      have h := hpk
      rw [show i + 1 + 1 + 1 = (i + 2) + 1 by omega, hR (i + 2)] at h
      exact pkill_prevT6 P win usb sreq isArm edge _ _ _ _ (by rw [hw2]; decide) h
    have hk1 : (𝓡 (i + 1)).X.pkill = false := by
      have h := hk2
      rw [show i + 2 = (i + 1) + 1 by omega, hR (i + 1)] at h
      exact pkill_prevT6 P win usb sreq isArm edge _ _ _ _ (by rw [hq1]; decide) h
    -- the flight: lane, second-fetch flag, latched slot and tag carry over
    have f2 := flight_stepT6 P win usb sreq isArm edge (ftwt (𝓡 (i + 2)).X.x.e.now)
      (pett (𝓡 (i + 2)).X.x.e.now) (kt (𝓡 (i + 2)).X.x.e.now) (𝓡 (i + 2))
      (by rw [hw2]; decide) (by rw [hw2]; decide) hk2
    rw [← hR (i + 2)] at f2
    have f1 := flight_stepT6 P win usb sreq isArm edge (ftwt (𝓡 (i + 1)).X.x.e.now)
      (pett (𝓡 (i + 1)).X.x.e.now) (kt (𝓡 (i + 1)).X.x.e.now) (𝓡 (i + 1))
      (by rw [hq1]; decide) (by rw [hq1]; decide) hk1
    rw [← hR (i + 1)] at f1
    -- the issue
    have is0 := issue_stepT6 P win usb sreq isArm edge (ftwt (𝓡 i).X.x.e.now)
      (pett (𝓡 i).X.x.e.now) (kt (𝓡 i).X.x.e.now) (𝓡 i) hs0 hne0
    rw [← hR i] at is0
    have hpe2 : (𝓡 (i + 2)).X.pedge = true := f2.2.2.2.symm.trans hpe
    have hpe1 : (𝓡 (i + 1)).X.pedge = true := f1.2.2.2.symm.trans hpe2
    have hpet : pett (𝓡 i).X.x.e.now = true := is0.1.symm.trans hpe1
    obtain ⟨hv0, hbr0, hnr0, hf0⟩ := (hT i (by omega) (by omega)).iss hpet hs0 hne0 hy0
    have hps1 : (𝓡 (i + 1)).X.x.e.pslot = !(𝓡 i).X.x.e.sel y := by
      rw [is0.2.2 hpet, hy0]
    -- y's select and head through the flight
    have hd0 := head_flightT6 P win usb sreq isArm edge (ftwt (𝓡 i).X.x.e.now)
      (pett (𝓡 i).X.x.e.now) (kt (𝓡 i).X.x.e.now) (𝓡 i) y (by rw [hs0]; decide) hf0
    rw [← hR i] at hd0
    have hd1 := head_flightT6 P win usb sreq isArm edge (ftwt (𝓡 (i + 1)).X.x.e.now)
      (pett (𝓡 (i + 1)).X.x.e.now) (kt (𝓡 (i + 1)).X.x.e.now) (𝓡 (i + 1)) y
      (by rw [hq1]; decide) (hnf (i + 1) (by omega) (by omega))
    rw [← hR (i + 1)] at hd1
    have hd2 := head_flightT6 P win usb sreq isArm edge (ftwt (𝓡 (i + 2)).X.x.e.now)
      (pett (𝓡 (i + 2)).X.x.e.now) (kt (𝓡 (i + 2)).X.x.e.now) (𝓡 (i + 2)) y
      (by rw [hw2]; decide) (hnf (i + 2) (by omega) (by omega))
    rw [← hR (i + 2)] at hd2
    have hT1 := hT (i + 1) (by omega) (by omega)
    have hT2 := hT (i + 2) (by omega) (by omega)
    -- y's head after the issue cycle: kept (not retiring), or the spare's word (12-07: the word
    -- ahead of the FT ARM retiring at the issue, the ARM in the spare -- dwrace2 row 3005)
    have hv1 : (𝓡 (i + 1)).X.x.e.headValid y = true := by
      by_cases hr : RetL P (𝓡 i).X.x y
      · rcases hnr0 with hn | ⟨hsv, hnwk⟩
        · exact absurd hr hn
        · exact hd0.2 hr hnwk hsv
      · exact (hd0.1 hr).2 hv0
    -- the capture's target, and the head at it
    cases hb : (𝓡 (i + 1)).X.x.pb with
    | false =>
      -- a first fetch: the head did not retire at the issue (retiring with the spare valid
      -- makes the issue a second fetch, pbNext_full)
      have hnr0' : ¬RetL P (𝓡 i).X.x y := fun hr => by
        rcases hnr0 with hn | ⟨hsv, -⟩
        · exact hn hr
        · have hpb : (𝓡 (i + 1)).X.x.pb = true := by
            rw [hR i, stT6_pb]
            exact pbNext_full P usb sreq (𝓡 i).X.base y (by rw [base_e]; exact hs0) hne0 hy0
              (by rw [base_e]; exact hbr0) (by rw [base_e]; exact hv0)
              (by rw [base_e]; exact hsv)
          rw [hb] at hpb; exact absurd hpb (by decide)
      have hsel1 := (hd0.1 hnr0').1
      have hb3 : (𝓡 (i + 1 + 1 + 1)).X.x.pb = false := f2.2.1.trans (f1.2.1.trans hb)
      have hnr1 : ¬RetL P (𝓡 (i + 1)).X.x y := fun hr => by
        have h := (hT1.ret hpe1 (Or.inl hq1) hk1 hy1 hr (hnw (i + 1) (by omega) (by omega))).1
        rw [hb] at h; exact absurd h (by decide)
      have hnr2 : ¬RetL P (𝓡 (i + 2)).X.x y := fun hr => by
        have h : (𝓡 (i + 1)).X.x.pb = true :=
          f1.2.1.symm.trans (hT2.ret hpe2 (Or.inr hw2) hk2 hy2 hr
            (hnw (i + 2) (by omega) (by omega))).1
        rw [hb] at h; exact absurd h (by decide)
      have hs3 : (𝓡 (i + 1 + 1 + 1)).X.x.e.sel y = (𝓡 i).X.x.e.sel y :=
        ((hd2.1 hnr2).1.trans (hd1.1 hnr1).1).trans hsel1
      have hp3 : (𝓡 (i + 1 + 1 + 1)).X.x.e.pslot = !(𝓡 i).X.x.e.sel y :=
        f2.2.2.1.trans (f1.2.2.1.trans hps1)
      have hv2 : (𝓡 (i + 2)).X.x.e.headValid y = true := (hd1.1 hnr1).2 hv1
      have hv3 : (𝓡 (i + 1 + 1 + 1)).X.x.e.headValid y = true := (hd2.1 hnr2).2 hv2
      refine ⟨?_, hv3⟩
      unfold EngBK.tgtHead
      rw [hpl, hb3]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hs3, hp3]
      cases (𝓡 i).X.x.e.sel y <;> rfl
    | true =>
      have hb3 : (𝓡 (i + 1 + 1 + 1)).X.x.pb = true := f2.2.1.trans (f1.2.1.trans hb)
      have hv2 : (𝓡 (i + 2)).X.x.e.headValid y = true := by
        by_cases hr : RetL P (𝓡 (i + 1)).X.x y
        · obtain ⟨-, hsv, hnwk⟩ := hT1.ret hpe1 (Or.inl hq1) hk1 hy1 hr
            (hnw (i + 1) (by omega) (by omega))
          exact hd1.2 hr hnwk hsv
        · exact (hd1.1 hr).2 hv1
      have hv3 : (𝓡 (i + 1 + 1 + 1)).X.x.e.headValid y = true := by
        by_cases hr : RetL P (𝓡 (i + 2)).X.x y
        · obtain ⟨-, hsv, hnwk⟩ := hT2.ret hpe2 (Or.inr hw2) hk2 hy2 hr
            (hnw (i + 2) (by omega) (by omega))
          exact hd2.2 hr hnwk hsv
        · exact (hd2.1 hr).2 hv2
      refine ⟨?_, hv3⟩
      unfold EngBK.tgtHead
      rw [hpl, hb3]
      simp only [↓reduceIte]
      rw [hv3]
      rfl

/-- **`K6StretchW` from the run** (S6 L1 / L2): a stretch from cycle `s` over `T` cycles meets
`QuietW` every cycle, `Wf6` and `ns` / `bh` throughout, given `Wf6` along it, a start with the port
scanning and no kill pending, the tag's provenance from three cycles before the stretch and no end
of `y`'s arming from two, no FT writeback of `y` on it, and `y` outside the edge-first window (`ns`;
`nef_of_unarmed` gives it for an unarmed lane). -/
theorem k6StretchW_run (h0 : A0.X.x.e.pst = .scan) (hk0 : A0.X.pkill = false) (y : Lane)
    (s T : Nat)
    (hW : ∀ j, j ≤ s + T → Wf6 (𝓡 j).X)
    (hT : ∀ j, s ≤ j + 3 → j < s + T →
      TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now) (kt (𝓡 j).X.x.e.now)
        (𝓡 j))
    (hnf : ∀ j, s ≤ j + 2 → j < s + T → (𝓡 j).ends win y = false)
    (hnw : ∀ n, n < T → ftwt (𝓡 (s + n)).X.x.e.now y = false)
    (hnef : ∀ n, n ≤ T → (𝓡 (s + n)).X.x.e.headValid y = false →
      (𝓡 (s + n)).X.sedge y (!(𝓡 (s + n)).X.x.e.sel y) = false)
    (hnwF : ∀ j, s ≤ j + 2 → j < s + T → ftwt (𝓡 j).X.x.e.now y = false) :
    K6StretchW P win usb sreq isArm edge ftwt pett kt A0 y s T := by
  have hkc := kc_stretch6 P win usb sreq isArm edge ftwt pett kt A0 hk0 y s T
    (fun j hj => hW j (by omega)) (fun j h1 h2 => hnf j (by omega) h2)
  refine ⟨fun n hn => ?_, fun n hn => hW (s + n) (by omega),
    fun n hn => ⟨hnef n hn, bh_of_nef (𝓡 (s + n)).X (hW (s + n) (by omega)) y (hnef n hn)⟩⟩
  refine ⟨hnf (s + n) (by omega) (by omega), hkc n hn, ?_, ?_, hnw n hn,
    bh_of_nef _ (hW (s + n) (by omega)) y (hnef n (by omega)), hnef n (by omega)⟩
  · exact fun hc hl hp hk => (capW_run P win usb sreq isArm edge ftwt pett kt A0 h0 y (s + n)
      (fun j h1 h2 => hT j (by omega) (by omega)) (fun j h1 h2 => hnf j (by omega) (by omega))
      (fun j h1 h2 => hnwF j (by omega) (by omega)) hc hl hp hk).1
  · intro hp hs hne hpl
    obtain ⟨hv, hb, -, -⟩ := (hT (s + n) (by omega) (by omega)).iss hp hs hne hpl
    have h := issW_of_head P usb sreq (𝓡 (s + n)).X.base y (by rw [base_e]; exact hs) hne hpl
      (by rw [base_e]; exact hv) (by rw [base_e]; exact hb)
    rw [base_e] at h
    exact h

end

#print axioms portNextB_req_from
#print axioms issue_slot
#print axioms issW_of_head
#print axioms flight_stepT6
#print axioms pkill_prevT6
#print axioms issue_stepT6
#print axioms head_flightT6
#print axioms cap_backT6
#print axioms wait_backT6
#print axioms req_backT6
#print axioms capW_run
#print axioms k6StretchW_run

end JLane
