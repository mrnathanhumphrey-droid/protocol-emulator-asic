import JLane.K6TrajP
import JLane.GapRunT1
/-!
# a2/dstar re-host, stage R3 (c) -- the restart at a plain ARM's edge on the RTL-side run

K6 flushes at every arming end and restarts `y`'s trajectory at `f + 3` holding the edge word
(`K6Head.head_valid_runBT6`). The RTL flushes only at a FALLTHROUGH end (pe_engine.v:6088 guards
the slot clears with `l_armft`; `ft_edge_flush` 2197); a **plain** ARM's edge only rebases
(`l_timestamp <= ck_rebase`, 6159) and disarms (6151), the slots and the buffer kept. `ts y`
changes at the edge, so the trajectory (`AgreeY` reads `ts y`) ends there, and a new one starts
the cycle after with the slots **as held**:

* `stP_sel`, `stP_actv` -- the RTL step's slot fields are `stepBK6`'s (rebase / keepTs touch `ts`
  and the rebase bit only);
* `head_stayP` -- `y`'s head carries over a cycle in which `y` is not flushed and not retiring;
* `head_plain_edge1` -- **the head at `f + 1`** after a plain edge at `f`, given the head at `f`
  (the counterpart of K1, `hedge`: K6's flush keeps the edge word; with no flush, the edge word is
  the head the lane armed behind). `y` is armed at `f`, so not at its own writeback
  (`runP_armed_wb`);
* `runP_ts_plain` -- `ts y` at `f + 1` is `now f + off` (`ck_rebase`);
* `head_after_plain_edgeP` -- **the restart**: the stretch from `f + 1` (a trajectory by
  `trajY_runBPR6W`), its start holding `held ≥ 1` words (`GapRunT1`: up to three, both slots and
  the buffer), the certificate on the stretch gives the head at its end;
* `plain_start_terms` -- **the certificate's start terms at `f + 1`**, the counterparts of K6's
  `f + 3`, `Z ≥ 19 + B`, `lat ≥ 26 + B - gp` (the first retirement `w0`, `held (f+1) = 1` only):
    `DSTAR + B ≤ off + rb w0 + Z w0 + 2`        (`Z ≥ 18 + B - off - rb`)
    `HEAD_SLACK + B ≤ off + gp w0 + L w0 + 2`   (`L ≥ 24 + B - off - gp`)
  give `CertCR.hZS0` / `hHS0` on the stretch from `f + 1`. At `off = 0` (`rb = 1` until the
  first writeback with a positive gap): `Z ≥ 17 + B`, `L ≥ 24 + B - gp` -- two below K6's on each,
  so K6's start terms are conservative for the RTL's plain edge;
* `head_after_plain_edge_certR` -- the restart in the release-term certificate's form
  (`CertCR` + the run-side fields, as `K6Rel.head_wait_certR`'s `hCf`).
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- The RTL step's slot select is `stepBK6`'s (no lane halted). -/
theorem stP_sel (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP) (l : Lane)
    (hnh : ∀ l, B.halt l = false) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.sel l =
      (if B.fl win l = true then keepSlot B.A.X.base l (k l)
       else selR P (nwK ftw B.A.X) B.A.X.base l) := by
  show (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k
    B.A.X).x.e.sel l = _
  rw [z_sel, haltP_none P B.halt hnh]

/-- The RTL step's slot valid bits are `stepBK6`'s (no lane halted). -/
theorem stP_actv (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP) (l : Lane)
    (s : Slot) (hnh : ∀ l, B.halt l = false) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.actv l s =
      (if B.fl win l = true then
          B.A.X.base.hasEdge l (k l) && decide (s = keepSlot B.A.X.base l (k l))
       else if (B.A.X.kc && decide (l = B.A.X.base.e.pl) && capTo B.A.X.base l s) = true then false
       else if B.A.X.base.e.st = .wb ∧ l = B.A.X.base.e.cur ∧ s = B.A.X.base.e.sel B.A.X.base.e.cur ∧
          P.ret B.A.X.base.e.now B.A.X.base.e.cur = true then false
       else if B.A.X.fill6 l s = true then true
       else B.A.X.base.e.actv l s) := by
  show (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k
    B.A.X).x.e.actv l s = _
  rw [z_actv, haltP_none P B.halt hnh]

/-- **`y`'s head carries over an RTL cycle** in which `y` is not flushed and not retiring
(`K6StretchRun.head_stayT6` on `stepBPR6`): a plain edge of `y` included. -/
theorem head_stayP (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP) (y : Lane)
    (hnh : ∀ l, B.halt l = false) (hfl : B.fl win y = false) (hnr : ¬RetL P B.A.X.x y)
    (hv : B.A.X.x.e.headValid y = true) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.sel y
        = B.A.X.x.e.sel y ∧
      (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.headValid y
        = true := by
  have hnr' : ¬(B.A.X.x.e.st = .wb ∧ y = B.A.X.x.e.cur ∧
      P.ret B.A.X.x.e.now B.A.X.x.e.cur = true) := hnr
  have hs' : (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.sel y
      = B.A.X.x.e.sel y := by
    rw [stP_sel P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y hnh,
      if_neg (by rw [hfl]; decide)]
    unfold selR
    split
    · rw [base_e]
    · unfold selNext; rw [base_e, if_neg hnr']
  have hct : capTo B.A.X.base y (B.A.X.x.e.sel y) = false ∨ B.A.X.kc = false := by
    cases hk : B.A.X.pkill
    · right; unfold EngBK.kc; rw [hk]; simp
    · left
      have hb : B.A.X.base = { B.A.X.x with pb := true } := by unfold EngBK.base; rw [if_pos hk]
      have hcs : capSlot B.A.X.x.e y ≠ some (B.A.X.x.e.sel y) := by
        unfold capSlot
        rw [if_neg (by rw [hv]; decide)]
        split
        · intro h
          injection h with h'
          cases hsl : B.A.X.x.e.sel y <;> rw [hsl] at h' <;> cases h'
        · intro h; cases h
      rw [hb]
      show (decide (B.A.X.x.e.pst = .cap) && decide (y = B.A.X.x.e.pl) &&
        decide (capSlot B.A.X.x.e y = some (B.A.X.x.e.sel y))) = false
      rw [decide_eq_false hcs]; simp
  have hk0 : (B.A.X.kc && decide (y = B.A.X.base.e.pl) && capTo B.A.X.base y (B.A.X.x.e.sel y))
      = false := by
    rcases hct with h | h <;> rw [h] <;> simp
  refine ⟨hs', ?_⟩
  unfold Engine.headValid
  rw [hs', stP_actv P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B y _ hnh,
    if_neg (by rw [hfl]; decide), hk0, if_neg (by decide),
    if_neg (by rw [base_e]; exact fun h => hnr' ⟨h.1, h.2.1, h.2.2.2⟩)]
  split
  · rfl
  · rw [base_e]; exact hv

/-- A valid head is at least one word held. -/
theorem held_pos_of_head (x : EngB) (y : Lane) (hv : x.e.headValid y = true) : 1 ≤ x.held y := by
  unfold EngB.held nslots
  unfold Engine.headValid at hv
  cases hs : x.e.sel y
  · rw [hs] at hv
    rw [hv]
    cases x.e.actv y true <;> cases x.buf y <;> simp [bnum]
  · rw [hs] at hv
    rw [hv]
    cases x.e.actv y false <;> cases x.buf y <;> simp [bnum]

section run
variable (R : Nat → EngBP) (hR : IsRunBP6 P win usb sreq isArm edge isFT offW ntW isPark hdW R)
include hR

/-- **The head the cycle after a plain edge**: kept from the edge cycle (no flush, and `y`,
armed, is not at its own writeback). -/
theorem head_plain_edge1 (h0 : (R 0).A.X.x.e.st = .idle) (hnh : ∀ n l, (R n).halt l = false)
    (y : Lane) (f : Nat) (hpe : (R f).pe y = true) (hv : (R f).A.X.x.e.headValid y = true) :
    (R (f + 1)).A.X.x.e.headValid y = true := by
  obtain ⟨wd, ftw, pet, k, h⟩ := hR f
  have hfl := pe_not_fl (R f) win y hpe
  have ha : (R f).A.armed y = true := by
    unfold EngBP.pe EngBA.hit at hpe
    simp only [Bool.and_eq_true] at hpe
    exact hpe.1.1
  have hnr : ¬RetL P (R f).A.X.x y := fun hr => by
    have := runP_armed_wb P win usb sreq isArm edge isFT offW ntW isPark hdW R hR h0 y f
      ⟨hr.1, hr.2.1.symm⟩
    rw [ha] at this
    cases this
  rw [h]
  exact (head_stayP P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R f) y
    (hnh f) hfl hnr hv).2

/-- **`ts y` after a plain edge** is the edge cycle plus the latched offset (`ck_rebase`). -/
theorem runP_ts_plain (y : Lane) (f : Nat) (hpe : (R f).pe y = true) :
    (R (f + 1)).A.X.x.e.ts y = (R f).A.X.x.e.now + (R f).off y := by
  obtain ⟨wd, ftw, pet, k, h⟩ := hR f
  have hp6 : (R f).pe6 y = true := by
    unfold EngBP.pe at hpe
    unfold EngBP.pe6
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpe
    rw [hpe.1, hpe.2]
    rfl
  rw [h, stepBPR6_ts_gen, if_pos hp6]

/-- **The restart at a plain edge.** `y`'s plain edge at `f` with its head valid there; from
`f + 1`, over `T` cycles, the stretch's conditions (`trajY_runBPR6W`'s per-cycle `hq`, `Wf6` and
`y` outside the edge-first window -- K6StretchW's three, on the RTL states) and the certificate on
the stretch: the head is valid at `f + 1 + T`. The start holds the slots as kept (one to three
words), so `GapRunT1`. -/
theorem head_after_plain_edgeP (h0 : (R 0).A.X.x.e.st = .idle) (hnh : ∀ n l, (R n).halt l = false)
    (hok : SReqB P sreq) (y : Lane) (hy : P.live y = true) (f T B : Nat) (Rr Z L : Nat → Nat)
    (hpe : (R f).pe y = true) (hv : (R f).A.X.x.e.headValid y = true)
    (hq : ∀ n, n < T → ∃ ftw pet, (∃ wd k, R (f + 1 + n + 1) =
        stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R (f + 1 + n))) ∧
      (R (f + 1 + n)).ends win y = false ∧
      ¬((R (f + 1 + n)).A.X.kc = true ∧ (R (f + 1 + n)).A.X.x.e.pl = y) ∧
      ((R (f + 1 + n)).A.X.x.e.pst = .cap → (R (f + 1 + n)).A.X.x.e.pl = y →
        (R (f + 1 + n)).A.X.pedge = true → (R (f + 1 + n)).A.X.pkill = false →
        (R (f + 1 + n)).A.X.tgtHead = false) ∧
      (pet = true → (R (f + 1 + n)).A.X.x.e.pst = .scan →
        (portNextB P usb sreq (R (f + 1 + n)).A.X.base).pst ≠ .scan →
        (portNextB P usb sreq (R (f + 1 + n)).A.X.base).pl = y →
        (portNextB P usb sreq (R (f + 1 + n)).A.X.base).pslot = !(R (f + 1 + n)).A.X.x.e.sel y) ∧
      ftw y = false ∧
      ((R (f + 1 + n)).A.X.x.buf y = true → (R (f + 1 + n)).A.X.x.e.headValid y = true))
    (hW : ∀ n, n ≤ T → Wf6 (R (f + 1 + n)).A.X)
    (hns : ∀ n, n ≤ T →
      ((R (f + 1 + n)).A.X.x.e.headValid y = false →
        (R (f + 1 + n)).A.X.sedge y (!(R (f + 1 + n)).A.X.x.e.sel y) = false) ∧
      ((R (f + 1 + n)).A.X.x.buf y = true → (R (f + 1 + n)).A.X.x.e.headValid y = true))
    (hC : CertT P (winS6 win (fun n => (R n).A)) usb sreq y (fun n => (R (f + 1 + n)).A.X.base)
      T B Rr Z L) :
    (R (f + 1 + T)).A.X.x.e.headValid y = true := by
  have hT := trajY_runBPR6W P win usb sreq isArm edge isFT offW ntW isPark hdW R hR hnh y (f + 1) T hq
  have hWf : ∀ n, n ≤ T → WfY y ((fun n => (R (f + 1 + n)).A.X.base) n) := fun n hn =>
    wfY_of_wf6 _ (hW n hn) y (hns n hn).1 (hns n hn).2
  have hv1 := head_plain_edge1 P win usb sreq isArm edge isFT offW ntW isPark hdW R hR h0 hnh y f hpe hv
  have hH : 1 ≤ ((fun n => (R (f + 1 + n)).A.X.base) 0).held y := by
    show 1 ≤ (R (f + 1 + 0)).A.X.base.held y
    apply held_pos_of_head
    rw [base_e]
    exact hv1
  have h := head_of_cert1 P _ usb sreq hok y hy _ T B Rr Z L hT hWf hH hC
  simp only [base_e] at h
  exact h

/-- **The certificate's start terms at a plain edge.** On the stretch from `f + 1` (a trajectory
for `T` cycles), the sufficient numeric conditions at the first retirement `w0` (start holding one
word) give `CertCR.hZS0` / `hHS0` in release terms with rebase bit `rb`:
`DSTAR + B ≤ off + rb w0 + Z w0 + 2` and `HEAD_SLACK + B ≤ off + gp w0 + L w0 + 2`, where `off`
is the plain ARM's latched offset (`ts (f + 1) = now f + off`). -/
theorem plain_start_terms (y : Lane) (f T B : Nat) (Z L rb : Nat → Nat)
    (hpe : (R f).pe y = true)
    (hT : TrajY P (winS6 win (fun n => (R n).A)) usb sreq y (fun n => (R (f + 1 + n)).A.X.base) T)
    (hZp : ∀ w0, w0 < T → IsRet P y (R (f + 1 + w0)).A.X.base.e →
      cntT (fun n => (R (f + 1 + n)).A.X.base) (fun z => IsRet P y z.e) w0 = 0 →
      (R (f + 1)).A.X.base.held y = 1 →
      DSTAR + B ≤ (R f).off y + rb w0 + Z w0 + 2)
    (hHp : ∀ w0, w0 < T → IsRet P y (R (f + 1 + w0)).A.X.base.e →
      cntT (fun n => (R (f + 1 + n)).A.X.base) (fun z => IsRet P y z.e) w0 = 0 →
      (R (f + 1)).A.X.base.held y = 1 →
      HEAD_SLACK + B ≤ (R f).off y + gpT P y (fun n => (R (f + 1 + n)).A.X.base) w0 + L w0 + 2) :
    (∀ w0, w0 < T → IsRet P y ((fun n => (R (f + 1 + n)).A.X.base) w0).e →
      cntT (fun n => (R (f + 1 + n)).A.X.base) (fun z => IsRet P y z.e) w0 = 0 →
      ((fun n => (R (f + 1 + n)).A.X.base) 0).held y = 1 →
      ((fun n => (R (f + 1 + n)).A.X.base) 0).e.now + DSTAR + B ≤
        (((fun n => (R (f + 1 + n)).A.X.base) w0).e.ts y + rb w0) + Z w0 + 3) ∧
    (∀ w0, w0 < T → IsRet P y ((fun n => (R (f + 1 + n)).A.X.base) w0).e →
      cntT (fun n => (R (f + 1 + n)).A.X.base) (fun z => IsRet P y z.e) w0 = 0 →
      ((fun n => (R (f + 1 + n)).A.X.base) 0).held y = 1 →
      ((fun n => (R (f + 1 + n)).A.X.base) 0).e.now + HEAD_SLACK + B + rb w0 ≤
        (((fun n => (R (f + 1 + n)).A.X.base) w0).e.ts y + rb w0) +
          gpT P y (fun n => (R (f + 1 + n)).A.X.base) w0 + L w0 + 3) := by
  have hts := runP_ts_plain P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y f hpe
  have hn1 := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW R hR (f + 1)
  have hnf := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW R hR f
  have hmono : ∀ w0, w0 ≤ T →
      (R (f + 1)).A.X.x.e.ts y ≤ (R (f + 1 + w0)).A.X.x.e.ts y := by
    intro w0 hw
    have h := ts_monoT P _ usb sreq y _ T hT 0 w0 (by omega)
    simp only [base_e, Nat.add_zero, Nat.zero_add] at h
    exact h
  refine ⟨fun w0 hw hr hc hh => ?_, fun w0 hw hr hc hh => ?_⟩
  · have h1 := hZp w0 hw hr hc (by simpa using hh)
    have h2 := hmono w0 (by omega)
    simp only [base_e, Nat.add_zero]
    omega
  · have h1 := hHp w0 hw hr hc (by simpa using hh)
    have h2 := hmono w0 (by omega)
    simp only [base_e, Nat.add_zero]
    omega

/-- **The restart at a plain edge, release-term certificate** (`CertCR`, as `head_wait_certR`'s
`hCf` at `f + 3`): the response bound at the stretch's retirements and the lateness at its end are
the run-side fields. -/
theorem head_after_plain_edge_certR (h0 : (R 0).A.X.x.e.st = .idle)
    (hnh : ∀ n l, (R n).halt l = false)
    (hok : SReqB P sreq) (y : Lane) (hy : P.live y = true) (f T B : Nat) (Rr Z L rb : Nat → Nat)
    (hpe : (R f).pe y = true) (hv : (R f).A.X.x.e.headValid y = true)
    (hq : ∀ n, n < T → ∃ ftw pet, (∃ wd k, R (f + 1 + n + 1) =
        stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R (f + 1 + n))) ∧
      (R (f + 1 + n)).ends win y = false ∧
      ¬((R (f + 1 + n)).A.X.kc = true ∧ (R (f + 1 + n)).A.X.x.e.pl = y) ∧
      ((R (f + 1 + n)).A.X.x.e.pst = .cap → (R (f + 1 + n)).A.X.x.e.pl = y →
        (R (f + 1 + n)).A.X.pedge = true → (R (f + 1 + n)).A.X.pkill = false →
        (R (f + 1 + n)).A.X.tgtHead = false) ∧
      (pet = true → (R (f + 1 + n)).A.X.x.e.pst = .scan →
        (portNextB P usb sreq (R (f + 1 + n)).A.X.base).pst ≠ .scan →
        (portNextB P usb sreq (R (f + 1 + n)).A.X.base).pl = y →
        (portNextB P usb sreq (R (f + 1 + n)).A.X.base).pslot = !(R (f + 1 + n)).A.X.x.e.sel y) ∧
      ftw y = false ∧
      ((R (f + 1 + n)).A.X.x.buf y = true → (R (f + 1 + n)).A.X.x.e.headValid y = true))
    (hW : ∀ n, n ≤ T → Wf6 (R (f + 1 + n)).A.X)
    (hns : ∀ n, n ≤ T →
      ((R (f + 1 + n)).A.X.x.e.headValid y = false →
        (R (f + 1 + n)).A.X.sedge y (!(R (f + 1 + n)).A.X.x.e.sel y) = false) ∧
      ((R (f + 1 + n)).A.X.x.buf y = true → (R (f + 1 + n)).A.X.x.e.headValid y = true))
    (hC : CertCR P (winS6 win (fun n => (R n).A)) usb sreq y (fun n => (R (f + 1 + n)).A.X.base)
      T B Rr Z L rb)
    (hRs : ∀ x, x < T → IsRet P y (R (f + 1 + x)).A.X.base.e →
      (R (f + 1 + x)).A.X.base.e.now ≤ (R (f + 1 + x)).A.X.base.e.ts y + rb x + Rr x + 2)
    (hlate : ∀ x, x < T → IsRet P y (R (f + 1 + x)).A.X.base.e →
      cntT (fun n => (R (f + 1 + n)).A.X.base) (fun z => IsRet P y z.e) (x + 1) =
        cntT (fun n => (R (f + 1 + n)).A.X.base) (fun z => IsRet P y z.e) T →
      (R (f + 1 + T)).A.X.base.e.ts y + L x ≤ (R (f + 1 + T)).A.X.base.e.now) :
    (R (f + 1 + T)).A.X.x.e.headValid y = true :=
  head_after_plain_edgeP P win usb sreq isArm edge isFT offW ntW isPark hdW R hR h0 hnh hok y hy
    f T B (fun x => Rr x + rb x) (fun x => Z x + rb x) L hpe hv hq hW hns (hC.toCertT hRs hlate)

end run

end

#print axioms stP_sel
#print axioms stP_actv
#print axioms head_stayP
#print axioms held_pos_of_head
#print axioms head_plain_edge1
#print axioms runP_ts_plain
#print axioms head_after_plain_edgeP
#print axioms plain_start_terms
#print axioms head_after_plain_edge_certR

end JLane
