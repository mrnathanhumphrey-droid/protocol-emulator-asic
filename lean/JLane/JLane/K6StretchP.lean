import JLane.K6HeadP
/-!
# a2/dstar re-host, R3 (e) -- the stretch conditions on the RTL-side run (`hS0` / `hSf` / `hSp`)

`hhead_P` premises `StretchR` (K6StretchW's `kc` / `cap` / `iss`, `Wf6`, `ns` / `bh` on the RTL
states) at its three restart points. K6 proves them from the tag's provenance (`K6Tag.TagProv`,
`capW_run`; `K6StretchRun.nef_stepT6`, `cap_after_flush1/2`). Here the same on `runBPR6`:

* `TagProvP` -- `TagProv` read on the RTL state. Its one change: at a tagged issue for `y` the
  RTL needs no FLUSH of `y` that cycle (`B.fl`), where K6 needed no END (`A.ends`); a plain edge
  does not flush. `surv` is read at a flushing timeout (`fl ∧ tmo`): a plain timeout halts.
  So `TagProvP` asks no more than `TagProv` does.
* the step facts (`stP_pst` ... `stP_sedgeZ`): the RTL step's port and slot fields are
  `stepBK6`'s for the RTL's call (rebase / keepTs touch `ts` and `reb` only);
* `head_flightP`, `nef_stepP`, `nef_flushP`, `flush_tagP` -- K6's step lemmas with the flush set
  `B.fl` in place of the arming ends;
* `capW_runP`, `cap_after_flush1P/2P`, `kill_provP`, `kc_stretchP`, `stretchR_run` -- the run
  lemmas and the assembly of `StretchR`;
* **`stretchR_firstP`** (`hS0`), **`stretchR_flushP`** (`hSf`), **`stretchR_plainP_ns`** (`hSp`;
  `stretchR_plainP` = the same with `ns` at `f + 1` from `hK1`).

The plain edge (restart at `f + 1`, no flush): `ns` at `f + 1` is the premise `hnsE` (it holds
trivially where the head is valid at `f + 1`, i.e. under `hK1` -- which the sim found FALSE on the
RTL, 12-24; `hnsE` asks less: an empty head at `f + 1` with an untagged spare). A capture of `y` at `f + 1` or `f + 2` was issued at `f - 2 .. f - 1` and flies through
the edge cycle `f` and `f - 1`: no flush there (`f`: plain; `f - 1`: `y` armed at `f`), and no FT
writeback of `y` there (`f`: armed, so not at its own writeback; `f - 1`: an FT writeback would
latch the arming FALLTHROUGH -- `hftFT`, no park -- but a plain edge has `ft = false`).
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane)

/-- **The tag's provenance on the RTL state** (`K6Tag.TagProv` with the RTL's flush set). -/
structure TagProvP (y : Lane) (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP) :
    Prop where
  iss : pet = true → B.A.X.x.e.pst = .scan →
    (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pst ≠ .scan →
    (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pl = y →
    B.A.X.x.e.headValid y = true ∧ br1 (P.haltP B.halt) B.A.X.x.e ≠ some y ∧
      (¬RetL P B.A.X.x y ∨ (B.A.X.x.e.spareValid y = true ∧ nwK ftw B.A.X y = false)) ∧
      B.fl win y = false
  ret : B.A.X.pedge = true → (B.A.X.x.e.pst = .req ∨ B.A.X.x.e.pst = .wait) →
    B.A.X.pkill = false → B.A.X.x.e.pl = y → RetL P B.A.X.x y → ftw y = false →
    B.A.X.x.pb = true ∧ B.A.X.x.e.spareValid y = true ∧ nwK ftw B.A.X y = false
  surv : B.fl win y = true → B.tmo win y = true → B.A.X.x.e.pl = y →
    (B.A.X.x.e.pst = .req ∨ B.A.X.x.e.pst = .wait) → B.A.X.x.psq = k y → B.A.X.pedge = false

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

local notation "𝓢" => stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW

/-! ### The RTL step, field by field (halts or not: the port fields on the RTL's program `P.haltP halt`) -/

theorem stP_eqK (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)
    (hnh : ∀ l, B.halt l = false) :
    (𝓢 wd ftw pet k B).A.X = EngBK.rebase B.pe6 B.A.X.x.e.now B.off
      (EngBK.keepTs (B.tmo win) B.A.X
        (stepBK6 P (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X)) := by
  show EngBK.rebase _ _ _ (EngBK.keepTs _ _ (stepBK6 (P.haltP B.halt) _ _ _ _ _ _ _ _ _)) = _
  rw [haltP_none P B.halt hnh]

variable (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)

theorem stP_pst :
    (𝓢 wd ftw pet k B).A.X.x.e.pst = (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pst := by
  rfl

theorem stP_pl :
    (𝓢 wd ftw pet k B).A.X.x.e.pl = (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pl := by
  rfl

theorem stP_pb :
    (𝓢 wd ftw pet k B).A.X.x.pb = pbNext (P.haltP B.halt) usb sreq B.A.X.base := by
  rfl

theorem stP_pslot :
    (𝓢 wd ftw pet k B).A.X.x.e.pslot =
      (if (decide (B.A.X.x.e.pst = .scan) &&
          !decide ((portNextB (P.haltP B.halt) usb sreq B.A.X.base).pst = .scan) && pet) = true
        then !B.A.X.x.e.sel (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pl
        else (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pslot) := by
  rfl

theorem stP_pkill :
    (𝓢 wd ftw pet k B).A.X.pkill =
      (if B.A.X.x.e.pst = .cap then false
       else B.A.X.pkill || (B.fl win B.A.X.x.e.pl &&
         (decide (B.A.X.x.e.pst = .req) || decide (B.A.X.x.e.pst = .wait))
         && !(B.tmo win B.A.X.x.e.pl && decide (B.A.X.x.psq = k B.A.X.x.e.pl)))) := by
  rfl

theorem stP_pedge :
    (𝓢 wd ftw pet k B).A.X.pedge =
      (if B.A.X.x.e.pst = .cap then false
       else if (decide (B.A.X.x.e.pst = .scan) &&
          !decide ((portNextB (P.haltP B.halt) usb sreq B.A.X.base).pst = .scan)) = true then pet
       else B.A.X.pedge) := by
  rfl

theorem stP_sedgeZ (l : Lane) (s : Slot) :
    (𝓢 wd ftw pet k B).A.X.sedge l s =
      (stepBK6 P (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).sedge l s := by
  rfl

theorem stP_actvZ (l : Lane) (s : Slot) :
    (𝓢 wd ftw pet k B).A.X.x.e.actv l s =
      (stepBK6 P (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.e.actv l s := by
  rfl

/-- A tag's slot after an RTL cycle is valid. -/
theorem sedge_actvP (l : Lane) (s : Slot) (h : (𝓢 wd ftw pet k B).A.X.sedge l s = true) :
    (𝓢 wd ftw pet k B).A.X.x.e.actv l s = true := by
  rw [stP_sedgeZ P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B] at h
  rw [stP_actvZ P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B]
  exact sedge_actv_step6 P _ usb sreq ftw _ _ pet k B.A.X l s h

/-- An RTL cycle in P_REQ / P_WAIT with no kill pending: lane, second-fetch flag, latched slot and
tag carry over. -/
theorem flight_stepP (hs : B.A.X.x.e.pst ≠ .scan) (hc : B.A.X.x.e.pst ≠ .cap)
    (hk : B.A.X.pkill = false) :
    (𝓢 wd ftw pet k B).A.X.x.e.pl = B.A.X.x.e.pl ∧
      (𝓢 wd ftw pet k B).A.X.x.pb = B.A.X.x.pb ∧
      (𝓢 wd ftw pet k B).A.X.x.e.pslot = B.A.X.x.e.pslot ∧
      (𝓢 wd ftw pet k B).A.X.pedge = B.A.X.pedge := by
  have hb := baseA_nokill B.A.X hk
  have hpn := portNextB_of_ne (P.haltP B.halt) usb sreq B.A.X.base (by rw [base_e]; exact hs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stP_pl P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B, hpn.1, base_e]
    cases hp : B.A.X.x.e.pst with
    | scan => exact absurd hp hs
    | req => simp [portNext, hp]
    | wait => simp [portNext, hp]
    | cap => exact absurd hp hc
  · rw [stP_pb P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B, hpn.2, hb]
  · rw [stP_pslot P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B,
      if_neg (by simp [hs]), hpn.1, base_e]
    cases hp : B.A.X.x.e.pst with
    | scan => exact absurd hp hs
    | req => simp [portNext, hp]
    | wait => simp [portNext, hp]
    | cap => exact absurd hp hc
  · rw [stP_pedge P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B, if_neg hc,
      if_neg (by simp [hs])]

/-- No kill pending after an RTL cycle not in P_CAP: none before. -/
theorem pkill_prevP (hc : B.A.X.x.e.pst ≠ .cap) (h : (𝓢 wd ftw pet k B).A.X.pkill = false) :
    B.A.X.pkill = false := by
  rw [stP_pkill P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B, if_neg hc] at h
  cases hp : B.A.X.pkill
  · rfl
  · rw [hp, Bool.true_or] at h; exact absurd h (by decide)

/-- A pending kill after an RTL cycle not in P_CAP: pending before, or set by a FLUSH of the port
lane (a plain end never kills). -/
theorem pkill_srcP (hc : B.A.X.x.e.pst ≠ .cap) (h : (𝓢 wd ftw pet k B).A.X.pkill = true) :
    B.A.X.pkill = true ∨ B.fl win B.A.X.x.e.pl = true := by
  rw [stP_pkill P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B, if_neg hc] at h
  cases hp : B.A.X.pkill
  · right
    rw [hp, Bool.false_or] at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1
  · left; rfl

/-- An RTL issue: the tag is the cycle's input; a tagged issue latches the issued lane's spare. -/
theorem issue_stepP (hs : B.A.X.x.e.pst = .scan)
    (hne : (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pst ≠ .scan) :
    (𝓢 wd ftw pet k B).A.X.pedge = pet ∧
      (𝓢 wd ftw pet k B).A.X.x.e.pl = (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pl ∧
      (pet = true → (𝓢 wd ftw pet k B).A.X.x.e.pslot =
        !B.A.X.x.e.sel (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pl) := by
  refine ⟨?_, stP_pl P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B,
    fun hp => ?_⟩
  · rw [stP_pedge P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B,
      if_neg (by rw [hs]; decide), if_pos (by simp [hs, hne])]
  · rw [stP_pslot P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B,
      if_pos (by simp [hs, hne, hp])]

/-- **`y`'s select and head through an RTL cycle** not in P_CAP, `y` not flushed
(`K6Tag.head_flightT6` with the RTL's flush set). -/
theorem head_flightP (y : Lane) (hc : B.A.X.x.e.pst ≠ .cap) (hfl : B.fl win y = false) :
    (¬RetL P B.A.X.x y →
      (𝓢 wd ftw pet k B).A.X.x.e.sel y = B.A.X.x.e.sel y ∧
      (B.A.X.x.e.headValid y = true → (𝓢 wd ftw pet k B).A.X.x.e.headValid y = true)) ∧
    (RetL P B.A.X.x y → nwK ftw B.A.X y = false → B.A.X.x.e.spareValid y = true →
      (𝓢 wd ftw pet k B).A.X.x.e.headValid y = true) := by
  have hkc : B.A.X.kc = false := by
    unfold EngBK.kc
    cases h : decide (B.A.X.x.e.pst = .cap)
    · rfl
    · exact absurd (of_decide_eq_true h) hc
  have hsel : (𝓢 wd ftw pet k B).A.X.x.e.sel y = selR P (nwK ftw B.A.X) B.A.X.base y := by
    rw [stP_sel P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y,
      if_neg (by rw [hfl]; decide)]
  have hact : ∀ s, (𝓢 wd ftw pet k B).A.X.x.e.actv y s =
      (if B.A.X.x.e.st = .wb ∧ y = B.A.X.x.e.cur ∧ s = B.A.X.x.e.sel B.A.X.x.e.cur ∧
          P.ret B.A.X.x.e.now B.A.X.x.e.cur = true then false
       else if B.A.X.fill6 y s = true then true else B.A.X.x.e.actv y s) := by
    intro s
    rw [stP_actv P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y s,
      if_neg (by rw [hfl]; decide), hkc, Bool.false_and, Bool.false_and, if_neg (by decide), base_e]
  constructor
  · intro hnr
    have hnr' : ¬(B.A.X.x.e.st = .wb ∧ y = B.A.X.x.e.cur ∧
        P.ret B.A.X.x.e.now B.A.X.x.e.cur = true) := hnr
    have hs' : (𝓢 wd ftw pet k B).A.X.x.e.sel y = B.A.X.x.e.sel y := by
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
    have hr' : B.A.X.x.e.st = .wb ∧ y = B.A.X.x.e.cur ∧ P.ret B.A.X.x.e.now B.A.X.x.e.cur = true :=
      hr
    have hs' : (𝓢 wd ftw pet k B).A.X.x.e.sel y = !B.A.X.x.e.sel y := by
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
      cases hh : B.A.X.x.e.sel y <;> rw [hh] at h2 <;> exact absurd h2 (by decide)

/-- **Outside the edge-first window after a flush** on the RTL step: the flush keeps at most the
head. -/
theorem nef_flushP (y : Lane) (hfl : B.fl win y = true) :
    (𝓢 wd ftw pet k B).A.X.x.e.headValid y = false →
      (𝓢 wd ftw pet k B).A.X.sedge y (!(𝓢 wd ftw pet k B).A.X.x.e.sel y) = false := by
  intro _
  cases hs : (𝓢 wd ftw pet k B).A.X.sedge y (!(𝓢 wd ftw pet k B).A.X.x.e.sel y)
  · rfl
  · have ha := sedge_actvP P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y _ hs
    rw [stP_actv P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y _,
      if_pos hfl, stP_sel P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y,
      if_pos hfl] at ha
    cases hk : keepSlot B.A.X.base y (k y) <;> rw [hk] at ha <;> simp at ha

/-- **Outside the edge-first window, kept by an RTL cycle** with `y` not flushed, no FT writeback
of `y`, and a tagged, unkilled capture of `y` only behind a valid head (`nef_stepT6`). -/
theorem nef_stepP (y : Lane) (hW : Wf6 B.A.X) (hfl : B.fl win y = false) (hnw : ftw y = false)
    (hn : B.A.X.x.e.headValid y = false → B.A.X.sedge y (!B.A.X.x.e.sel y) = false)
    (hcq : B.A.X.x.e.pst = .cap → B.A.X.x.e.pl = y → B.A.X.pedge = true → B.A.X.pkill = false →
      B.A.X.x.e.headValid y = true) :
    (𝓢 wd ftw pet k B).A.X.x.e.headValid y = false →
      (𝓢 wd ftw pet k B).A.X.sedge y (!(𝓢 wd ftw pet k B).A.X.x.e.sel y) = false := by
  intro hh'
  have hnwK : nwK ftw B.A.X y = false := by simp [nwK, hnw]
  have hsel : (𝓢 wd ftw pet k B).A.X.x.e.sel y = selR P (nwK ftw B.A.X) B.A.X.base y := by
    rw [stP_sel P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y,
      if_neg (by rw [hfl]; decide)]
  cases hs : (𝓢 wd ftw pet k B).A.X.sedge y (!(𝓢 wd ftw pet k B).A.X.x.e.sel y)
  · rfl
  · exfalso
    have ha := sedge_actvP P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y _ hs
    by_cases hr : RetL P B.A.X.x y
    · have hr' : B.A.X.x.e.st = .wb ∧ y = B.A.X.x.e.cur ∧
          P.ret B.A.X.x.e.now B.A.X.x.e.cur = true := hr
      have hs' : (𝓢 wd ftw pet k B).A.X.x.e.sel y = !B.A.X.x.e.sel y := by
        rw [hsel]
        unfold selR
        rw [hnwK]
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold selNext
        rw [base_e, if_pos hr']
      rw [hs', Bool.not_not, stP_actv P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k
        B y _, if_neg (by rw [hfl]; decide)] at ha
      split at ha
      · exact absurd ha (by decide)
      · split at ha
        · exact absurd ha (by decide)
        · rename_i h2
          exact h2 ⟨by rw [base_e]; exact hr'.1, by rw [base_e]; exact hr'.2.1,
            by rw [base_e, ← hr'.2.1], by rw [base_e]; exact hr'.2.2⟩
    · have hnr' : ¬(B.A.X.x.e.st = .wb ∧ y = B.A.X.x.e.cur ∧
          P.ret B.A.X.x.e.now B.A.X.x.e.cur = true) := hr
      have hs' : (𝓢 wd ftw pet k B).A.X.x.e.sel y = B.A.X.x.e.sel y := by
        rw [hsel]
        unfold selR
        split
        · rw [base_e]
        · unfold selNext; rw [base_e, if_neg hnr']
      have hh0 : B.A.X.x.e.headValid y = false := by
        cases hv : B.A.X.x.e.headValid y
        · rfl
        · have h := (head_stayP P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y
            hfl hr hv).2
          rw [hh'] at h; exact absurd h (by decide)
      have hbh := bh_of_nef B.A.X hW y hn
      have hbuf : B.A.X.x.buf y = false := by
        cases hb : B.A.X.x.buf y
        · rfl
        · have h := hbh hb; rw [hh0] at h; exact absurd h (by decide)
      have hS0 := hn hh0
      rw [hs'] at hs ha
      have hcapS : B.A.X.capS y (!B.A.X.x.e.sel y) = false := by
        cases h : B.A.X.capS y (!B.A.X.x.e.sel y)
        · rfl
        · exfalso
          unfold EngBK.capS at h
          rw [Bool.and_eq_true, Bool.and_eq_true] at h
          have hl : y = B.A.X.x.e.pl := of_decide_eq_true h.1.1
          have ht := h.1.2
          simp only [EngBK.tcS, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht
          have h' := hcq ht.1.1.1.1 hl.symm ht.1.1.1.2 ht.1.1.2
          rw [hh0] at h'; exact absurd h' (by decide)
      have hldS : B.A.X.ldS y (!B.A.X.x.e.sel y) = false := by
        unfold EngBK.ldS EngBK.tlS; rw [hbuf]; simp
      have hlt : loadToR B.A.X.base y (!B.A.X.x.e.sel y) = false := by
        unfold loadToR; rw [base_buf, hbuf]; rfl
      have haZ : (stepBK6 P (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k
          B.A.X).x.e.actv y (!B.A.X.x.e.sel y) = true := by
        rw [← stP_actvZ P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B]
        exact ha
      have hz := z_sedge P (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X y
        (!B.A.X.x.e.sel y) hfl haZ
      have hs2 : (stepBK6 P (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k
          B.A.X).sedge y (!B.A.X.x.e.sel y) = true := by
        rw [← stP_sedgeZ P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B]
        exact hs
      rw [hz, hcapS, Bool.false_or, hldS, hlt, Bool.false_and, Bool.false_or] at hs2
      split at hs2
      · rename_i hct
        have hct' : capTo B.A.X.base y (!B.A.X.x.e.sel y) = true := by
          rw [Bool.and_eq_true] at hct; exact hct.1
        have hct2 := hct'
        unfold capTo at hct2
        rw [Bool.and_eq_true, Bool.and_eq_true] at hct2
        have hc := of_decide_eq_true hct2.1.1
        have hl := of_decide_eq_true hct2.1.2
        rw [base_e] at hc hl
        cases hk : B.A.X.pkill
        · have h := hcq hc hl.symm hs2 hk
          rw [hh0] at h; exact absurd h (by decide)
        · have hkc : (B.A.X.kc && decide (y = B.A.X.base.e.pl) &&
              capTo B.A.X.base y (!B.A.X.x.e.sel y)) = true := by
            unfold EngBK.kc
            rw [base_e, hct']
            simp [hc, hk, hl]
          rw [stP_actv P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y _,
            if_neg (by rw [hfl]; decide), if_pos hkc] at ha
          exact absurd ha (by decide)
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        rw [hS0] at hs2; exact absurd hs2 (by decide)

/-- **At a flush of `y` with its fetch in flight** (RTL step), an unkilled fetch after it is
untagged (`TagProvP.surv`). -/
theorem flush_tagP (y : Lane) (hfl : B.fl win y = true)
    (hsurv : B.tmo win y = true → B.A.X.x.e.pl = y →
      (B.A.X.x.e.pst = .req ∨ B.A.X.x.e.pst = .wait) → B.A.X.x.psq = k y → B.A.X.pedge = false)
    (hpst : B.A.X.x.e.pst = .req ∨ B.A.X.x.e.pst = .wait) (hpl : B.A.X.x.e.pl = y)
    (hk' : (𝓢 wd ftw pet k B).A.X.pkill = false) :
    (𝓢 wd ftw pet k B).A.X.pedge = false := by
  have hnc : B.A.X.x.e.pst ≠ .cap := by rcases hpst with h | h <;> rw [h] <;> decide
  have hns : B.A.X.x.e.pst ≠ .scan := by rcases hpst with h | h <;> rw [h] <;> decide
  have hrw : (decide (B.A.X.x.e.pst = .req) || decide (B.A.X.x.e.pst = .wait)) = true := by
    rcases hpst with h | h <;> simp [h]
  rw [stP_pkill P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B, if_neg hnc,
    hpl, hfl, hrw] at hk'
  cases ht : B.tmo win y
  · rw [ht] at hk'; simp at hk'
  · by_cases hq : B.A.X.x.psq = k y
    · rw [stP_pedge P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B, if_neg hnc,
        if_neg (by simp [hns])]
      exact hsurv ht hpl hpst hq
    · rw [ht] at hk'; simp [hq] at hk'

end

/-! ### The run -/

section run
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)
  (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)

local notation "𝓟" j:max =>
  runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B0

/-- `TagProvP` at the run's cycle `j` (its inputs read by time). -/
abbrev TagRun (y : Lane) (j : Nat) : Prop :=
  TagProvP P win usb sreq y (ftwt (𝓟 j).A.X.x.e.now) (pett (𝓟 j).A.X.x.e.now)
    (kt (𝓟 j).A.X.x.e.now) (𝓟 j)

theorem cap_backP (j : Nat) (h : (𝓟 (j + 1)).A.X.x.e.pst = .cap) :
    (𝓟 j).A.X.x.e.pst = .wait ∧ (𝓟 (j + 1)).A.X.x.e.pl = (𝓟 j).A.X.x.e.pl := by
  rw [runBPR6_succ, stP_pst P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ] at h
  rw [runBPR6_succ, stP_pl P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ]
  obtain ⟨a, b⟩ := portNextB_cap_from _ usb sreq _ h
  rw [base_e] at a b
  exact ⟨a, b⟩

theorem wait_backP (j : Nat) (h : (𝓟 (j + 1)).A.X.x.e.pst = .wait) :
    (𝓟 j).A.X.x.e.pst = .req ∧ (𝓟 (j + 1)).A.X.x.e.pl = (𝓟 j).A.X.x.e.pl := by
  rw [runBPR6_succ, stP_pst P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ] at h
  rw [runBPR6_succ, stP_pl P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ]
  obtain ⟨a, b⟩ := portNextB_wait_from _ usb sreq _ h
  rw [base_e] at a b
  exact ⟨a, b⟩

theorem req_backP (j : Nat) (h : (𝓟 (j + 1)).A.X.x.e.pst = .req) :
    (𝓟 j).A.X.x.e.pst = .scan ∧ (portNextB (P.haltP (𝓟 j).halt) usb sreq (𝓟 j).A.X.base).pst ≠ .scan ∧
      (𝓟 (j + 1)).A.X.x.e.pl = (portNextB (P.haltP (𝓟 j).halt) usb sreq (𝓟 j).A.X.base).pl := by
  rw [runBPR6_succ, stP_pst P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ] at h
  have a := portNextB_req_from _ usb sreq _ h
  rw [base_e] at a
  refine ⟨a, by rw [h]; decide, ?_⟩
  rw [runBPR6_succ, stP_pl P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ]

/-- **`StretchR.cap` from the tag's provenance on the RTL run** (`K6Tag.capW_run`): a tagged,
unkilled capture of `y` at `n` does not target `y`'s head and finds it valid, given `TagProvP` on
the issue and flight cycles, no flush of `y` and no FT writeback of `y` on the two flight cycles. -/
theorem capW_runP (h0 : B0.A.X.x.e.pst = .scan) (y : Lane) (n : Nat)
    (hT : ∀ j, j < n → n ≤ j + 3 →
      TagRun P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y j)
    (hnf : ∀ j, j < n → n ≤ j + 2 → (𝓟 j).fl win y = false)
    (hnw : ∀ j, j < n → n ≤ j + 2 → ftwt (𝓟 j).A.X.x.e.now y = false) :
    (𝓟 n).A.X.x.e.pst = .cap → (𝓟 n).A.X.x.e.pl = y → (𝓟 n).A.X.pedge = true →
      (𝓟 n).A.X.pkill = false → (𝓟 n).A.X.tgtHead = false ∧ (𝓟 n).A.X.x.e.headValid y = true := by
  intro hc hpl hpe hpk
  have h0' : (𝓟 0).A.X.x.e.pst = .scan := h0
  have hR := runBPR6_succ P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
  rcases n with _ | _ | _ | i
  · rw [h0'] at hc; exact absurd hc (by decide)
  · obtain ⟨hw, _⟩ := cap_backP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
      B0 0 hc
    rw [h0'] at hw; exact absurd hw (by decide)
  · obtain ⟨hw, _⟩ := cap_backP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
      B0 1 hc
    obtain ⟨hq, _⟩ := wait_backP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
      B0 0 hw
    rw [h0'] at hq; exact absurd hq (by decide)
  · obtain ⟨hw2, hl32⟩ := cap_backP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett
      kt B0 (i + 2) hc
    obtain ⟨hq1, hl21⟩ := wait_backP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett
      kt B0 (i + 1) hw2
    obtain ⟨hs0, hne0, hl10⟩ := req_backP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt
      pett kt B0 i hq1
    have hy2 : (𝓟 (i + 2)).A.X.x.e.pl = y := hl32.symm.trans hpl
    have hy1 : (𝓟 (i + 1)).A.X.x.e.pl = y := hl21.symm.trans hy2
    have hy0 : (portNextB (P.haltP (𝓟 i).halt) usb sreq (𝓟 i).A.X.base).pl = y := hl10.symm.trans hy1
    have hk2 : (𝓟 (i + 2)).A.X.pkill = false := by
      have h := hpk
      rw [show i + 1 + 1 + 1 = (i + 2) + 1 by omega, hR (i + 2)] at h
      exact pkill_prevP P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ 
        (by rw [hw2]; decide) h
    have hk1 : (𝓟 (i + 1)).A.X.pkill = false := by
      have h := hk2
      rw [show i + 2 = (i + 1) + 1 by omega, hR (i + 1)] at h
      exact pkill_prevP P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ 
        (by rw [hq1]; decide) h
    have f2 := flight_stepP P win usb sreq isArm edge isFT offW ntW isPark hdW
      (wdt (𝓟 (i + 2)).A.X.x.e.now) (ftwt (𝓟 (i + 2)).A.X.x.e.now) (pett (𝓟 (i + 2)).A.X.x.e.now)
      (kt (𝓟 (i + 2)).A.X.x.e.now) (𝓟 (i + 2))  (by rw [hw2]; decide)
      (by rw [hw2]; decide) hk2
    rw [← hR (i + 2)] at f2
    have f1 := flight_stepP P win usb sreq isArm edge isFT offW ntW isPark hdW
      (wdt (𝓟 (i + 1)).A.X.x.e.now) (ftwt (𝓟 (i + 1)).A.X.x.e.now) (pett (𝓟 (i + 1)).A.X.x.e.now)
      (kt (𝓟 (i + 1)).A.X.x.e.now) (𝓟 (i + 1))  (by rw [hq1]; decide)
      (by rw [hq1]; decide) hk1
    rw [← hR (i + 1)] at f1
    have is0 := issue_stepP P win usb sreq isArm edge isFT offW ntW isPark hdW
      (wdt (𝓟 i).A.X.x.e.now) (ftwt (𝓟 i).A.X.x.e.now) (pett (𝓟 i).A.X.x.e.now)
      (kt (𝓟 i).A.X.x.e.now) (𝓟 i)  hs0 hne0
    rw [← hR i] at is0
    have hpe2 : (𝓟 (i + 2)).A.X.pedge = true := f2.2.2.2.symm.trans hpe
    have hpe1 : (𝓟 (i + 1)).A.X.pedge = true := f1.2.2.2.symm.trans hpe2
    have hpet : pett (𝓟 i).A.X.x.e.now = true := is0.1.symm.trans hpe1
    obtain ⟨hv0, hbr0, hnr0, hf0⟩ := (hT i (by omega) (by omega)).iss hpet hs0 hne0 hy0
    have hps1 : (𝓟 (i + 1)).A.X.x.e.pslot = !(𝓟 i).A.X.x.e.sel y := by
      rw [is0.2.2 hpet, hy0]
    have hd0 := head_flightP P win usb sreq isArm edge isFT offW ntW isPark hdW
      (wdt (𝓟 i).A.X.x.e.now) (ftwt (𝓟 i).A.X.x.e.now) (pett (𝓟 i).A.X.x.e.now)
      (kt (𝓟 i).A.X.x.e.now) (𝓟 i)  y (by rw [hs0]; decide) hf0
    rw [← hR i] at hd0
    have hd1 := head_flightP P win usb sreq isArm edge isFT offW ntW isPark hdW
      (wdt (𝓟 (i + 1)).A.X.x.e.now) (ftwt (𝓟 (i + 1)).A.X.x.e.now) (pett (𝓟 (i + 1)).A.X.x.e.now)
      (kt (𝓟 (i + 1)).A.X.x.e.now) (𝓟 (i + 1))  y (by rw [hq1]; decide)
      (hnf (i + 1) (by omega) (by omega))
    rw [← hR (i + 1)] at hd1
    have hd2 := head_flightP P win usb sreq isArm edge isFT offW ntW isPark hdW
      (wdt (𝓟 (i + 2)).A.X.x.e.now) (ftwt (𝓟 (i + 2)).A.X.x.e.now) (pett (𝓟 (i + 2)).A.X.x.e.now)
      (kt (𝓟 (i + 2)).A.X.x.e.now) (𝓟 (i + 2))  y (by rw [hw2]; decide)
      (hnf (i + 2) (by omega) (by omega))
    rw [← hR (i + 2)] at hd2
    have hT1 := hT (i + 1) (by omega) (by omega)
    have hT2 := hT (i + 2) (by omega) (by omega)
    have hv1 : (𝓟 (i + 1)).A.X.x.e.headValid y = true := by
      by_cases hr : RetL P (𝓟 i).A.X.x y
      · rcases hnr0 with hn | ⟨hsv, hnwk⟩
        · exact absurd hr hn
        · exact hd0.2 hr hnwk hsv
      · exact (hd0.1 hr).2 hv0
    cases hb : (𝓟 (i + 1)).A.X.x.pb with
    | false =>
      have hnr0' : ¬RetL P (𝓟 i).A.X.x y := fun hr => by
        rcases hnr0 with hn | ⟨hsv, -⟩
        · exact hn hr
        · have hpb : (𝓟 (i + 1)).A.X.x.pb = true := by
            rw [hR i, stP_pb P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ]
            exact pbNext_full _ usb sreq (𝓟 i).A.X.base y (by rw [base_e]; exact hs0) hne0 hy0
              (by rw [base_e]; exact hbr0) (by rw [base_e]; exact hv0)
              (by rw [base_e]; exact hsv)
          rw [hb] at hpb; exact absurd hpb (by decide)
      have hsel1 := (hd0.1 hnr0').1
      have hb3 : (𝓟 (i + 1 + 1 + 1)).A.X.x.pb = false := f2.2.1.trans (f1.2.1.trans hb)
      have hnr1 : ¬RetL P (𝓟 (i + 1)).A.X.x y := fun hr => by
        have h := (hT1.ret hpe1 (Or.inl hq1) hk1 hy1 hr (hnw (i + 1) (by omega) (by omega))).1
        rw [hb] at h; exact absurd h (by decide)
      have hnr2 : ¬RetL P (𝓟 (i + 2)).A.X.x y := fun hr => by
        have h : (𝓟 (i + 1)).A.X.x.pb = true :=
          f1.2.1.symm.trans (hT2.ret hpe2 (Or.inr hw2) hk2 hy2 hr
            (hnw (i + 2) (by omega) (by omega))).1
        rw [hb] at h; exact absurd h (by decide)
      have hs3 : (𝓟 (i + 1 + 1 + 1)).A.X.x.e.sel y = (𝓟 i).A.X.x.e.sel y :=
        ((hd2.1 hnr2).1.trans (hd1.1 hnr1).1).trans hsel1
      have hp3 : (𝓟 (i + 1 + 1 + 1)).A.X.x.e.pslot = !(𝓟 i).A.X.x.e.sel y :=
        f2.2.2.1.trans (f1.2.2.1.trans hps1)
      have hv2 : (𝓟 (i + 2)).A.X.x.e.headValid y = true := (hd1.1 hnr1).2 hv1
      have hv3 : (𝓟 (i + 1 + 1 + 1)).A.X.x.e.headValid y = true := (hd2.1 hnr2).2 hv2
      refine ⟨?_, hv3⟩
      unfold EngBK.tgtHead
      rw [hpl, hb3]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hs3, hp3]
      cases (𝓟 i).A.X.x.e.sel y <;> rfl
    | true =>
      have hb3 : (𝓟 (i + 1 + 1 + 1)).A.X.x.pb = true := f2.2.1.trans (f1.2.1.trans hb)
      have hv2 : (𝓟 (i + 2)).A.X.x.e.headValid y = true := by
        by_cases hr : RetL P (𝓟 (i + 1)).A.X.x y
        · obtain ⟨-, hsv, hnwk⟩ := hT1.ret hpe1 (Or.inl hq1) hk1 hy1 hr
            (hnw (i + 1) (by omega) (by omega))
          exact hd1.2 hr hnwk hsv
        · exact (hd1.1 hr).2 hv1
      have hv3 : (𝓟 (i + 1 + 1 + 1)).A.X.x.e.headValid y = true := by
        by_cases hr : RetL P (𝓟 (i + 2)).A.X.x y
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

/-- **No tagged, unkilled capture of `y` the cycle after its flush** (RTL run). -/
theorem cap_after_flush1P (y : Lane) (f : Nat) (hfl : (𝓟 f).fl win y = true)
    (hT : TagRun P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y f) :
    ¬((𝓟 (f + 1)).A.X.x.e.pst = .cap ∧ (𝓟 (f + 1)).A.X.x.e.pl = y ∧
      (𝓟 (f + 1)).A.X.pedge = true ∧ (𝓟 (f + 1)).A.X.pkill = false) := by
  rintro ⟨hc, hl, hp, hk⟩
  have hR := runBPR6_succ P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
  obtain ⟨hw, hl0⟩ := cap_backP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
    B0 f hc
  have hpl0 : (𝓟 f).A.X.x.e.pl = y := hl0.symm.trans hl
  rw [hR f] at hp hk
  have h := flush_tagP P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ (𝓟 f)  y hfl
    (hT.surv hfl) (Or.inr hw) hpl0 hk
  rw [h] at hp; exact absurd hp (by decide)

/-- **No tagged, unkilled capture of `y` two cycles after its flush** (RTL run). -/
theorem cap_after_flush2P (y : Lane) (f : Nat) (hfl : (𝓟 f).fl win y = true)
    (hT : TagRun P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y f) :
    ¬((𝓟 (f + 2)).A.X.x.e.pst = .cap ∧ (𝓟 (f + 2)).A.X.x.e.pl = y ∧
      (𝓟 (f + 2)).A.X.pedge = true ∧ (𝓟 (f + 2)).A.X.pkill = false) := by
  rintro ⟨hc, hl, hp, hk⟩
  have hR := runBPR6_succ P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
  obtain ⟨hw, hl1⟩ := cap_backP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
    B0 (f + 1) hc
  obtain ⟨hq, hl0⟩ := wait_backP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
    B0 f hw
  have hpl1 : (𝓟 (f + 1)).A.X.x.e.pl = y := hl1.symm.trans hl
  have hpl0 : (𝓟 f).A.X.x.e.pl = y := hl0.symm.trans hpl1
  have hk1 : (𝓟 (f + 1)).A.X.pkill = false := by
    have h := hk
    rw [show f + 2 = (f + 1) + 1 by omega, hR (f + 1)] at h
    exact pkill_prevP P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ 
      (by rw [hw]; decide) h
  have hpe1 : (𝓟 (f + 1)).A.X.pedge = false := by
    have h := hk1
    rw [hR f] at h
    rw [hR f]
    exact flush_tagP P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ (𝓟 f)  y hfl
      (hT.surv hfl) (Or.inl hq) hpl0 h
  have f1 := flight_stepP P win usb sreq isArm edge isFT offW ntW isPark hdW
    (wdt (𝓟 (f + 1)).A.X.x.e.now) (ftwt (𝓟 (f + 1)).A.X.x.e.now) (pett (𝓟 (f + 1)).A.X.x.e.now)
    (kt (𝓟 (f + 1)).A.X.x.e.now) (𝓟 (f + 1))  (by rw [hw]; decide) (by rw [hw]; decide) hk1
  rw [← hR (f + 1)] at f1
  have h2 : (𝓟 (f + 2)).A.X.pedge = false := f1.2.2.2.trans hpe1
  rw [h2] at hp; exact absurd hp (by decide)

/-- **The kill's provenance on the RTL run**: a killed capture of `y` at `n` follows a FLUSH of
`y` at `n - 1` or `n - 2` (a plain end kills nothing). -/
theorem kill_provP (hk0 : B0.A.X.pkill = false) (y : Lane) (n : Nat)
    (hW : ∀ j, j < n → Wf6 (𝓟 j).A.X)
    (hkc : (𝓟 n).A.X.kc = true) (hp : (𝓟 n).A.X.x.e.pl = y) :
    ∃ j, j < n ∧ n ≤ j + 2 ∧ (𝓟 j).fl win y = true := by
  have hR := runBPR6_succ P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
  unfold EngBK.kc at hkc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkc
  obtain ⟨hc, hk⟩ := hkc
  have h0' : (𝓟 0).A.X.pkill = false := hk0
  cases n with
  | zero => rw [h0'] at hk; exact absurd hk (by decide)
  | succ m =>
    obtain ⟨hwt, hpl⟩ := cap_backP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett
      kt B0 m hc
    have hp' := hpl.symm.trans hp
    rw [hR m] at hk
    rcases pkill_srcP P win usb sreq isArm edge isFT offW ntW isPark hdW
          (wdt (𝓟 m).A.X.x.e.now) (ftwt (𝓟 m).A.X.x.e.now) (pett (𝓟 m).A.X.x.e.now) (kt (𝓟 m).A.X.x.e.now) (𝓟 m) 
        (by rw [hwt]; decide) hk with hk1 | he
    · cases m with
      | zero => rw [h0'] at hk1; exact absurd hk1 (by decide)
      | succ m' =>
        obtain ⟨hrq, hpl0⟩ := wait_backP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt
          pett kt B0 m' hwt
        have hp0 := hpl0.symm.trans hp'
        rw [hR m'] at hk1
        rcases pkill_srcP P win usb sreq isArm edge isFT offW ntW isPark hdW
          (wdt (𝓟 m').A.X.x.e.now) (ftwt (𝓟 m').A.X.x.e.now) (pett (𝓟 m').A.X.x.e.now) (kt (𝓟 m').A.X.x.e.now) (𝓟 m') 
            (by rw [hrq]; decide) hk1 with hk0' | he0
        · rcases (hW m' (by omega)).ki hk0' with h | h <;> rw [hrq] at h <;>
            exact absurd h (by decide)
        · exact ⟨m', by omega, by omega, by rw [hp0] at he0; exact he0⟩
    · exact ⟨m, by omega, by omega, by rw [hp'] at he; exact he⟩

/-- **`StretchR` from the run** (`K6Tag.k6StretchW_run` on the RTL run): from `s` over `T` cycles,
given `Wf6`, a start with the port scanning and no kill pending, `TagProvP` from three cycles
before the stretch, no flush and no FT writeback of `y` from two, and `ns` along it. -/
theorem stretchR_run (h0 : B0.A.X.x.e.pst = .scan) (hk0 : B0.A.X.pkill = false) (y : Lane)
    (s T : Nat) (hW : ∀ j, Wf6 (𝓟 j).A.X)
    (hT : ∀ j, s ≤ j + 3 → j < s + T →
      TagRun P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y j)
    (hnf : ∀ j, s ≤ j + 2 → j < s + T → (𝓟 j).fl win y = false)
    (hnwF : ∀ j, s ≤ j + 2 → j < s + T → ftwt (𝓟 j).A.X.x.e.now y = false)
    (hnef : ∀ n, n ≤ T → (𝓟 (s + n)).A.X.x.e.headValid y = false →
      (𝓟 (s + n)).A.X.sedge y (!(𝓟 (s + n)).A.X.x.e.sel y) = false) :
    StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y s T := by
  refine ⟨fun n hn => ⟨?_, ?_, ?_⟩, fun n _ => hW (s + n),
    fun n hn => ⟨hnef n hn, bh_of_nef _ (hW (s + n)) y (hnef n hn)⟩⟩
  · rintro ⟨hkc, hp⟩
    obtain ⟨j, hj, hj2, he⟩ := kill_provP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt
      pett kt B0 hk0 y (s + n) (fun j _ => hW j) hkc hp
    rw [hnf j (by omega) (by omega)] at he
    exact absurd he (by decide)
  · exact fun hc hl hp hk => (capW_runP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt
      pett kt B0 h0 y (s + n) (fun j h1 h2 => hT j (by omega) (by omega))
      (fun j h1 h2 => hnf j (by omega) (by omega)) (fun j h1 h2 => hnwF j (by omega) (by omega))
      hc hl hp hk).1
  · intro hp hs hne hpl
    obtain ⟨hv, hb, -, -⟩ := (hT (s + n) (by omega) (by omega)).iss hp hs hne hpl
    have h := issW_of_head _ usb sreq (𝓟 (s + n)).A.X.base y (by rw [base_e]; exact hs) hne hpl
      (by rw [base_e]; exact hv) (by rw [base_e]; exact hb)
    rw [base_e] at h
    exact h

/-- **`ns` carried along the RTL run** from `s` over `m` cycles, each with `Wf6`, no flush and no
FT writeback of `y`, and a tagged, unkilled capture of `y` only behind a valid head. -/
theorem nef_runP (y : Lane) (s : Nat)
    (hs : (𝓟 s).A.X.x.e.headValid y = false → (𝓟 s).A.X.sedge y (!(𝓟 s).A.X.x.e.sel y) = false)
    (m : Nat)
    (hstep : ∀ j, s ≤ j → j < s + m → Wf6 (𝓟 j).A.X ∧ (𝓟 j).fl win y = false ∧
      ftwt (𝓟 j).A.X.x.e.now y = false ∧
      ((𝓟 j).A.X.x.e.pst = .cap → (𝓟 j).A.X.x.e.pl = y → (𝓟 j).A.X.pedge = true →
        (𝓟 j).A.X.pkill = false → (𝓟 j).A.X.x.e.headValid y = true)) :
    (𝓟 (s + m)).A.X.x.e.headValid y = false →
      (𝓟 (s + m)).A.X.sedge y (!(𝓟 (s + m)).A.X.x.e.sel y) = false := by
  induction m with
  | zero => exact hs
  | succ m ih =>
    have ih' := ih (fun j h1 h2 => hstep j h1 (by omega))
    obtain ⟨hW, hfl, hnw, hcq⟩ := hstep (s + m) (by omega) (by omega)
    rw [show s + (m + 1) = s + m + 1 by omega, runBPR6_succ]
    exact nef_stepP P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ (𝓟 (s + m))
       y hW hfl hnw ih' hcq

/-- **`hS0` discharged**: the stretch from 0 meets `StretchR` (`K6StretchRun.stretch_firstA` on
the RTL run), from `TagProvP`, `Wf6` along the run, the port scanning with no kill pending at 0,
and `ns` at 0. -/
theorem stretchR_firstP (h0p : B0.A.X.x.e.pst = .scan) (hk0 : B0.A.X.pkill = false)
    (hW : ∀ j, Wf6 (𝓟 j).A.X)
    (hT : ∀ y j, P.live y = true →
      TagRun P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y j)
    (hn0 : ∀ y, P.live y = true →
      B0.A.X.x.e.headValid y = false → B0.A.X.sedge y (!B0.A.X.x.e.sel y) = false) :
    ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y 0 t := by
  intro y t hy hq
  have hnf : ∀ j, j < t → (𝓟 j).fl win y = false := fun j hj => flP_of_ends _ win y (hq j hj).1
  have hcq : ∀ j, j < t → ((𝓟 j).A.X.x.e.pst = .cap → (𝓟 j).A.X.x.e.pl = y →
      (𝓟 j).A.X.pedge = true → (𝓟 j).A.X.pkill = false → (𝓟 j).A.X.x.e.headValid y = true) :=
    fun j hj hc hl hp hk => (capW_runP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt
      pett kt B0 h0p y j (fun i _ _ => hT y i hy) (fun i h1 _ => hnf i (by omega))
      (fun i h1 _ => (hq i (by omega)).2) hc hl hp hk).2
  refine stretchR_run P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0p
    hk0 y 0 t hW (fun j _ _ => hT y j hy) (fun j _ h2 => hnf j (by omega))
    (fun j _ h2 => (hq j (by omega)).2) (fun n hn => ?_)
  have h := nef_runP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y 0
    (hn0 y hy) n (fun j _ h2 => ⟨hW j, hnf j (by omega), (hq j (by omega)).2, hcq j (by omega)⟩)
  exact h

/-- **`hSf` discharged**: the stretch from `f + 3` after a flush of `y` at `f` meets `StretchR`
(`K6StretchRun.stretch_after_flushA` on the RTL run). -/
theorem stretchR_flushP (h0p : B0.A.X.x.e.pst = .scan) (hk0 : B0.A.X.pkill = false)
    (hW : ∀ j, Wf6 (𝓟 j).A.X)
    (hT : ∀ y j, P.live y = true →
      TagRun P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y j) :
    ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓟 f).fl win y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 3)
        (t - (f + 3)) := by
  intro y t f hy hft hfl hq
  have hnf : ∀ j, f < j → j < t → (𝓟 j).fl win y = false :=
    fun j h1 h2 => flP_of_ends _ win y (hq j h1 h2).1
  have hcq : ∀ j, f < j → j < t → ((𝓟 j).A.X.x.e.pst = .cap → (𝓟 j).A.X.x.e.pl = y →
      (𝓟 j).A.X.pedge = true → (𝓟 j).A.X.pkill = false → (𝓟 j).A.X.x.e.headValid y = true) := by
    intro j h1 h2 hc hl hp hk
    by_cases e1 : j = f + 1
    · subst e1
      exact ((cap_after_flush1P P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
        B0 y f hfl (hT y f hy)) ⟨hc, hl, hp, hk⟩).elim
    by_cases e2 : j = f + 2
    · subst e2
      exact ((cap_after_flush2P P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
        B0 y f hfl (hT y f hy)) ⟨hc, hl, hp, hk⟩).elim
    exact (capW_runP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0p
      y j (fun i _ _ => hT y i hy) (fun i h3 h4 => hnf i (by omega) (by omega))
      (fun i h3 h4 => (hq i (by omega) (by omega)).2) hc hl hp hk).2
  have hns1 : (𝓟 (f + 1)).A.X.x.e.headValid y = false →
      (𝓟 (f + 1)).A.X.sedge y (!(𝓟 (f + 1)).A.X.x.e.sel y) = false := by
    rw [runBPR6_succ]
    exact nef_flushP P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ (𝓟 f)  y hfl
  refine stretchR_run P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0p
    hk0 y (f + 3) (t - (f + 3)) hW (fun j h1 _ => hT y j hy)
    (fun j h1 h2 => hnf j (by omega) (by omega))
    (fun j h1 h2 => (hq j (by omega) (by omega)).2) (fun n hn => ?_)
  have h := nef_runP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y
    (f + 1) hns1 (n + 2) (fun j h1 h2 => ⟨hW j, hnf j (by omega) (by omega),
      (hq j (by omega) (by omega)).2, hcq j (by omega) (by omega)⟩)
  rwa [show f + 1 + (n + 2) = f + 3 + n by omega] at h

/-- **`hSp` discharged**: the stretch from `f + 1` after a plain edge of `y` at `f` meets
`StretchR`. Beyond `TagProvP` / `Wf6`: `ns` at `f + 1` (`hnsE`: with the head empty, the spare
carries no tag; no `hK1`), no park, `hftA` (an FT writeback arms) and `hftFT` (an FT writeback
is an FT ARM's: `isFT` on its word) -- the last two rule out an FT writeback of `y` on the two
cycles a capture at `f + 1`/`f + 2` flies through the edge. -/
theorem stretchR_plainP_ns (h0 : (𝓟 0).A.X.x.e.st = .idle) (h0p : B0.A.X.x.e.pst = .scan)
    (hk0 : B0.A.X.pkill = false) (hW : ∀ j, Wf6 (𝓟 j).A.X)
    (hT : ∀ y j, P.live y = true →
      TagRun P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y j)
    (hpk : ∀ n l, (𝓟 n).parks isPark l = false)
    (hftA : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      (𝓟 j).A.arms P isArm y = true)
    (hftFT : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      isFT (𝓟 j).A.X.base = true)
    (hnsE : ∀ y f, P.live y = true → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = false →
        (𝓟 (f + 1)).A.X.sedge y (!(𝓟 (f + 1)).A.X.x.e.sel y) = false) :
    ∀ y t f, P.live y = true → f + 1 ≤ t → (𝓟 f).pe y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
        (t - (f + 1)) := by
  intro y t f hy hft hpe hq
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  have ha : (𝓟 f).A.armed y = true := by
    have h := hpe
    unfold EngBP.pe EngBA.hit at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1
  have hft0 : (𝓟 f).ft y = false := by
    have h := hpe
    unfold EngBP.pe at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2
  -- the edge cycle and the one before: no flush, no FT writeback of `y`
  have hnfE : ∀ j, f ≤ j + 1 → j < t → (𝓟 j).fl win y = false := by
    intro j h1 h2
    rcases Nat.lt_or_ge j f with hl | hl
    · obtain rfl : f = j + 1 := by omega
      obtain ⟨hh, htm⟩ := runP_ends_false P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y
        j ha
      apply flP_of_ends
      unfold EngBP.ends
      rw [hh, htm]
      rfl
    · rcases Nat.eq_or_lt_of_le hl with he | hl
      · subst he; exact pe_not_fl _ win y hpe
      · exact flP_of_ends _ win y (hq j hl h2).1
  have hnwE : ∀ j, f ≤ j + 1 → j < t → ftwt (𝓟 j).A.X.x.e.now y = false := by
    intro j h1 h2
    rcases Nat.lt_or_ge j f with hl | hl
    · obtain rfl : f = j + 1 := by omega
      cases hw : ftwt (𝓟 j).A.X.x.e.now y
      · rfl
      · exfalso
        have hm := hftA y j hy hw
        have hF := hftFT y j hy hw
        have h1 : (𝓟 (j + 1)).ft y = isFT (𝓟 j).A.X.base := by
          rw [runBPR6_succ]
          show (if (𝓟 j).parks isPark y = true then false
            else if (𝓟 j).A.arms P isArm y = true then isFT (𝓟 j).A.X.base else (𝓟 j).ft y) = _
          rw [hpk j y, hm]
          rfl
        rw [h1, hF] at hft0
        cases hft0
    · rcases Nat.eq_or_lt_of_le hl with he | hl
      · subst he
        cases hw : ftwt (𝓟 f).A.X.x.e.now y
        · rfl
        · exfalso
          have hm := hftA y f hy hw
          unfold EngBA.arms at hm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          have := runP_armed_wb P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun h0 y f
            ⟨hm.1.1.1, hm.1.1.2.symm⟩
          rw [ha] at this
          cases this
      · exact (hq j hl h2).2
  have hcq : ∀ j, f < j → j < t → ((𝓟 j).A.X.x.e.pst = .cap → (𝓟 j).A.X.x.e.pl = y →
      (𝓟 j).A.X.pedge = true → (𝓟 j).A.X.pkill = false → (𝓟 j).A.X.x.e.headValid y = true) :=
    fun j h1 h2 hc hl hp hk => (capW_runP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt
      ftwt pett kt B0 h0p y j (fun i _ _ => hT y i hy)
      (fun i h3 h4 => hnfE i (by omega) (by omega)) (fun i h3 h4 => hnwE i (by omega) (by omega))
      hc hl hp hk).2
  have hns1 := hnsE y f hy hpe
  refine stretchR_run P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0p
    hk0 y (f + 1) (t - (f + 1)) hW (fun j h1 _ => hT y j hy)
    (fun j h1 h2 => hnfE j (by omega) (by omega))
    (fun j h1 h2 => hnwE j (by omega) (by omega)) (fun n hn => ?_)
  exact nef_runP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y
    (f + 1) hns1 n (fun j h1 h2 => ⟨hW j, hnfE j (by omega) (by omega),
      hnwE j (by omega) (by omega), hcq j (by omega) (by omega)⟩)

/-- **A tagged, unkilled capture of `y` after its plain edge finds `y`'s head valid** (the `hcq`
of `stretchR_plainP_ns`, standing alone): after a plain edge of `y` at `f`, with no event of `y` on
`(f, t)`, a capture of `y` at `j ∈ (f, t)` that carries the edge tag and is not killed has `y`'s
head valid (`capW_runP`; the edge cycle and the one before it carry no flush and no FT writeback
of `y`: `hpk`, `hftA`, `hftFT`). Used for RefillWinP's field (iii) (12-25), which therefore holds
vacuously under an empty head. -/
theorem plain_capP (h0 : (𝓟 0).A.X.x.e.st = .idle) (h0p : B0.A.X.x.e.pst = .scan)
    (hT : ∀ y j, P.live y = true →
      TagRun P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y j)
    (hpk : ∀ n l, (𝓟 n).parks isPark l = false)
    (hftA : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      (𝓟 j).A.arms P isArm y = true)
    (hftFT : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      isFT (𝓟 j).A.X.base = true) :
    ∀ y t f, P.live y = true → (𝓟 f).pe y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      ∀ j, f < j → j < t → (𝓟 j).A.X.x.e.pst = .cap → (𝓟 j).A.X.x.e.pl = y →
        (𝓟 j).A.X.pedge = true → (𝓟 j).A.X.pkill = false →
        (𝓟 j).A.X.x.e.headValid y = true := by
  intro y t f hy hpe hq
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  have ha : (𝓟 f).A.armed y = true := by
    have h := hpe
    unfold EngBP.pe EngBA.hit at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1
  have hft0 : (𝓟 f).ft y = false := by
    have h := hpe
    unfold EngBP.pe at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2
  have hnfE : ∀ j, f ≤ j + 1 → j < t → (𝓟 j).fl win y = false := by
    intro j h1 h2
    rcases Nat.lt_or_ge j f with hl | hl
    · obtain rfl : f = j + 1 := by omega
      obtain ⟨hh, htm⟩ := runP_ends_false P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y
        j ha
      apply flP_of_ends
      unfold EngBP.ends
      rw [hh, htm]
      rfl
    · rcases Nat.eq_or_lt_of_le hl with he | hl
      · subst he; exact pe_not_fl _ win y hpe
      · exact flP_of_ends _ win y (hq j hl h2).1
  have hnwE : ∀ j, f ≤ j + 1 → j < t → ftwt (𝓟 j).A.X.x.e.now y = false := by
    intro j h1 h2
    rcases Nat.lt_or_ge j f with hl | hl
    · obtain rfl : f = j + 1 := by omega
      cases hw : ftwt (𝓟 j).A.X.x.e.now y
      · rfl
      · exfalso
        have hm := hftA y j hy hw
        have hF := hftFT y j hy hw
        have h1 : (𝓟 (j + 1)).ft y = isFT (𝓟 j).A.X.base := by
          rw [runBPR6_succ]
          show (if (𝓟 j).parks isPark y = true then false
            else if (𝓟 j).A.arms P isArm y = true then isFT (𝓟 j).A.X.base else (𝓟 j).ft y) = _
          rw [hpk j y, hm]
          rfl
        rw [h1, hF] at hft0
        cases hft0
    · rcases Nat.eq_or_lt_of_le hl with he | hl
      · subst he
        cases hw : ftwt (𝓟 f).A.X.x.e.now y
        · rfl
        · exfalso
          have hm := hftA y f hy hw
          unfold EngBA.arms at hm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          have := runP_armed_wb P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun h0 y f
            ⟨hm.1.1.1, hm.1.1.2.symm⟩
          rw [ha] at this
          cases this
      · exact (hq j hl h2).2
  exact fun j h1 h2 hc hl hp hk => (capW_runP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt
    ftwt pett kt B0 h0p y j (fun i _ _ => hT y i hy)
    (fun i h3 h4 => hnfE i (by omega) (by omega)) (fun i h3 h4 => hnwE i (by omega) (by omega))
    hc hl hp hk).2

/-- **`hSp` discharged with `hK1`**: `stretchR_plainP_ns` with `ns` at `f + 1` from the head
valid there (`head_plain_edge1` from `hK1`). NOTE (sim, 12-24): `hK1` is FALSE on the RTL by two
mechanisms (post-ARM word captured on the edge's own clock; FT-timeout fallthrough to a plain ARM
clears `sq_n`) -- use `stretchR_plainP_ns`, whose `hnsE` asks only that the spare carries no tag
while the head is empty at `f + 1`. -/
theorem stretchR_plainP (h0 : (𝓟 0).A.X.x.e.st = .idle)
    (h0p : B0.A.X.x.e.pst = .scan)
    (hk0 : B0.A.X.pkill = false) (hW : ∀ j, Wf6 (𝓟 j).A.X)
    (hT : ∀ y j, P.live y = true →
      TagRun P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y j)
    (hpk : ∀ n l, (𝓟 n).parks isPark l = false)
    (hftA : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      (𝓟 j).A.arms P isArm y = true)
    (hftFT : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      isFT (𝓟 j).A.X.base = true)
    (hK1 : ∀ y f, P.live y = true → (𝓟 f).pe y = true → (𝓟 f).A.X.x.e.headValid y = true) :
    ∀ y t f, P.live y = true → f + 1 ≤ t → (𝓟 f).pe y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
        (t - (f + 1)) :=
  stretchR_plainP_ns P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0
    h0p hk0 hW hT hpk hftA hftFT (fun y f hy hpe h => by
      have hv1 := head_plain_edge1 P win usb sreq isArm edge isFT offW ntW isPark hdW _
        (isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0) h0
        y f hpe (hK1 y f hy hpe)
      have h' : (𝓟 (f + 1)).A.X.x.e.headValid y = true := hv1
      rw [h'] at h
      cases h)

end run

#print axioms stP_eqK
#print axioms sedge_actvP
#print axioms flight_stepP
#print axioms pkill_srcP
#print axioms head_flightP
#print axioms nef_flushP
#print axioms nef_stepP
#print axioms flush_tagP
#print axioms capW_runP
#print axioms cap_after_flush1P
#print axioms cap_after_flush2P
#print axioms kill_provP
#print axioms stretchR_run
#print axioms nef_runP
#print axioms stretchR_firstP
#print axioms stretchR_flushP
#print axioms stretchR_plainP_ns
#print axioms plain_capP
#print axioms stretchR_plainP

end JLane
