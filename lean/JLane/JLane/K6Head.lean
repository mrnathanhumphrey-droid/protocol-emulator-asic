import JLane.K6StretchRun
import JLane.ComposeB
/-!
# S6 L3 + the restart, step 5 -- the head over K6's armed run (11-29)

K6's counterpart of `ComposeB.head_valid_runBK` (L3) and of the restart facts it uses
(`RestartB.restart_runBK`, `ComposeB.restart_head_runBK`). The run is cut at the last cycle before
`t` with an **event** of `y` -- an end of its arming (`ends`) or an FT writeback (`ftw`); the old
run's cut was at the last flush alone, but on K6 a stretch also excludes FT writebacks
(`K6StretchW`'s `nw`). Three cases:

* **no event before `t`**: the first stretch (`stretch_firstA`), and the certificate on it gives the
  head (`head_of_cert` through `k6_liftW`);
* **the last event is an end at `f`**: in the restart window `f + 1`, `f + 2` the head is the edge
  word (K1, `edge_survives6`) held frozen (`head_stayT6`: `y` is not retiring -- it was armed at the
  flush, so not in the dispatcher (`ArmNCA`), not picked at the flush (`winA` masks it), and WB
  follows DRIVE); from `f + 3` the stretch after the flush (`stretch_after_flushA`), whose start
  holds one or two words (`held12_of_head`: the head valid, the buffer empty -- the flush empties it
  and the only capture for `y` in the two cycles after is the fetch in flight at the flush, which
  never files into the buffer: at `f + 1` the spare is empty, at `f + 2` it is still empty when the
  capture lands then);
* **the last event is an FT writeback at `f`** with no end after it: `y` is armed from `f + 1`
  (`OkA.armft`: an FT writeback is an arming writeback) through `t` -- not released, so the
  conclusion is the disjunction `headValid ∨ armed`. (The swap case keeps the head valid besides,
  `K6Ready.pc1_heldT6`; the no-swap case is the edge-first window.)

The restart's `held y = 1` (old `restart_three`) is weakened to `held y = 1 ∨ held y = 2`, which is
what `head_of_cert` asks: on K6 a timeout-surviving untagged fetch (`TagProv.surv`) may land in the
spare within the two cycles.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **One or two words** when the head is valid and the buffer empty. -/
theorem held12_of_head (x : EngB) (y : Lane) (hv : x.e.headValid y = true) (hb : x.buf y = false) :
    x.held y = 1 ∨ x.held y = 2 := by
  unfold EngB.held nslots
  rw [hb]
  unfold Engine.headValid at hv
  cases hs : x.e.sel y
  · rw [hs] at hv
    rw [hv]
    cases x.e.actv y true <;> simp [bnum]
  · rw [hs] at hv
    rw [hv]
    cases x.e.actv y false <;> simp [bnum]

/-- An arming that ends was armed. -/
theorem ends_armed (A : EngBA) (y : Lane) (he : A.ends win y = true) : A.armed y = true := by
  cases ha : A.armed y
  · rw [(unarmed_ends win A y ha).2] at he; exact absurd he (by decide)
  · rfl

/-- **The flush empties the buffer.** -/
theorem buf_flushT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (he : A.ends win y = true) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.buf y = false := by
  show (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.buf y
    = false
  rw [z_buf, if_pos he]

/-- **The flush empties the spare** (it keeps at most the head). -/
theorem spare_flushT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (he : A.ends win y = true) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.spareValid y = false := by
  unfold Engine.spareValid
  rw [stT6_actv, if_pos he, stT6_sel, if_pos he]
  cases keepSlot A.X.base y (k y) <;> simp

/-- **The head after the flush is the edge word** (K1, `edge_survives6`). -/
theorem head_flushT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (he : A.ends win y = true) (hk : A.X.base.hasEdge y (k y) = true) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.headValid y = true :=
  (edge_survives6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X y he hk).1

/-- **The buffer stays empty** over a cycle with `y` not flushed and no capture for `y` that could
file into it (a buffered capture, plain or tagged, needs the spare full). -/
theorem buf_stayT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hfl : A.ends win y = false) (hb : A.X.x.buf y = false)
    (hc : A.X.x.e.spareValid y = false ∨ ¬(A.X.x.e.pst = .cap ∧ A.X.x.e.pl = y)) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.buf y = false := by
  have hcb : (capBuf A.X.base y || (decide (y = A.X.x.e.pl) && A.X.tcB)) = false := by
    rcases hc with hs | hnc
    · have h1 : capBuf A.X.base y = false := by
        unfold capBuf
        simp only [base_e]
        cases hh : A.X.x.e.headValid y <;> simp [capSlot, hh, hs]
      have h2 : (decide (y = A.X.x.e.pl) && A.X.tcB) = false := by
        cases hl : decide (y = A.X.x.e.pl)
        · rfl
        · have hl' := of_decide_eq_true hl
          unfold EngBK.tcB
          rw [← hl', hs]; simp
      rw [h1, h2]; rfl
    · by_cases hp : A.X.x.e.pst = .cap
      · have hl : y ≠ A.X.x.e.pl := fun h => hnc ⟨hp, h.symm⟩
        have h1 : capBuf A.X.base y = false := by
          unfold capBuf; simp only [base_e]; simp [hl]
        rw [h1]; simp [hl]
      · have h1 : capBuf A.X.base y = false := by
          unfold capBuf; simp only [base_e]; simp [hp]
        have h2 : A.X.tcB = false := by
          unfold EngBK.tcB; simp [hp]
        rw [h1, h2]; simp
  show (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X).x.buf y
    = false
  rw [z_buf, if_neg (by rw [hfl]; decide)]
  split
  · rfl
  · rw [hcb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rw [base_buf]; exact hb

/-- **The spare stays empty** over a cycle with `y` not flushed, not retiring, its buffer empty and
no capture landing. -/
theorem spare_stayT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hfl : A.ends win y = false) (hnr : ¬RetL P A.X.x y) (hb : A.X.x.buf y = false)
    (hs : A.X.x.e.spareValid y = false) (hp : A.X.x.e.pst ≠ .cap) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.spareValid y = false := by
  have hnr' : ¬(A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ P.ret A.X.x.e.now A.X.x.e.cur = true) := hnr
  have hs' : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y = A.X.x.e.sel y := by
    rw [stT6_sel, if_neg (by rw [hfl]; decide)]
    unfold selR
    split
    · rw [base_e]
    · unfold selNext; rw [base_e, if_neg hnr']
  have hf6 : A.X.fill6 y (!A.X.x.e.sel y) = false := by
    unfold EngBK.fill6 capTo EngBK.capS EngBK.tcS loadToR EngBK.ldS EngBK.tlS
    simp [base_e, base_buf, hb, hp]
  unfold Engine.spareValid at hs ⊢
  rw [hs', stT6_actv, if_neg (by rw [hfl]; decide)]
  split
  · rfl
  · split
    · rfl
    · rw [if_neg (by rw [hf6]; decide), base_e]; exact hs

variable (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **Not in the dispatcher the cycle after its flush**: armed at the flush, so not current
(`ArmNCA`) and not picked (`winA`). -/
theorem no_disp_flush1 (hnc : ArmNCA A0) (y : Lane) (f : Nat) (he : (𝓡 f).ends win y = true) :
    ¬((𝓡 (f + 1)).X.x.e.st ≠ .idle ∧ (𝓡 (f + 1)).X.x.e.cur = y) := by
  have ha := ends_armed win (𝓡 f) y he
  have hn := armNCA_run6 P win usb sreq isArm edge ftwt pett kt f A0 hnc y ha
  obtain ⟨hst, hcur⟩ := stepBT6_disp P win usb sreq isArm edge (ftwt (𝓡 f).X.x.e.now)
    (pett (𝓡 f).X.x.e.now) (kt (𝓡 f).X.x.e.now) (𝓡 f)
  rw [runBT6_succ P win usb sreq isArm edge ftwt pett kt f A0, hst, hcur]
  rintro ⟨hne, hc⟩
  exact disp_ne_armed win (𝓡 f).armed (𝓡 f).X.x.e y ha hn hne hc

/-- **Not writing back two cycles after its flush** (WB follows DRIVE). -/
theorem no_wb_flush2 (hnc : ArmNCA A0) (y : Lane) (f : Nat) (he : (𝓡 f).ends win y = true) :
    ¬((𝓡 (f + 2)).X.x.e.st = .wb ∧ (𝓡 (f + 2)).X.x.e.cur = y) := by
  rintro ⟨hw, hc⟩
  have h1 := no_disp_flush1 P win usb sreq isArm edge ftwt pett kt A0 hnc y f he
  obtain ⟨hst, hcur⟩ := stepBT6_disp P win usb sreq isArm edge (ftwt (𝓡 (f + 1)).X.x.e.now)
    (pett (𝓡 (f + 1)).X.x.e.now) (kt (𝓡 (f + 1)).X.x.e.now) (𝓡 (f + 1))
  have e2 := runBT6_succ P win usb sreq isArm edge ftwt pett kt (f + 1) A0
  rw [show f + 2 = f + 1 + 1 by omega, e2] at hw hc
  rw [hst] at hw
  rw [hcur] at hc
  have hd : (𝓡 (f + 1)).X.x.e.st = .drive := by
    by_cases hs : (𝓡 (f + 1)).X.x.e.st = .drive
    · exact hs
    · exact absurd hw (dispNext_not_wb _ _ hs)
  simp only [dispNext, hd] at hc
  exact h1 ⟨by rw [hd]; decide, hc⟩

/-- **L3: the head over K6's armed run** (`ComposeB.head_valid_runBK` on K6). At any cycle `t`,
`y`'s head is valid or `y` is armed, given `Wf6` and the tag's provenance along the run, the
arming of an FT writeback (`OkA.armft`), the edge word at each end of `y`'s arming (K1), the start's
words and window, and the certificate on the stretch that holds `t`: from 0 when `y` has no event
before `t` (`hC0`), from `f + 3` when `f` is its last event, an end, and `t ≥ f + 3` (`hCf`). -/
theorem head_valid_runBT6 (hok : SReqB P sreq) (h0 : A0.X.x.e.pst = .scan)
    (hk0 : A0.X.pkill = false) (hnc : ArmNCA A0) (y : Lane) (hy : P.live y = true)
    (t B : Nat) (Rr Z L : Nat → Nat)
    (hW : ∀ j, j ≤ t → Wf6 (𝓡 j).X)
    (hT : ∀ j, j < t → TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
      (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ j, j < t → ftwt (𝓡 j).X.x.e.now y = true → (𝓡 j).arms P isArm y = true)
    (hedge : ∀ f, f < t → (𝓡 f).ends win y = true →
      (𝓡 f).X.base.hasEdge y (kt (𝓡 f).X.x.e.now y) = true)
    (hn0 : A0.X.x.e.headValid y = false → A0.X.sedge y (!A0.X.x.e.sel y) = false)
    (hH0 : A0.X.base.held y = 1 ∨ A0.X.base.held y = 2)
    (hC0 : (∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertT P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t B Rr Z L)
    (hCf : ∀ f, f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertT P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) B (fun n => Rr (f + 3 + n)) (fun n => Z (f + 3 + n))
        (fun n => L (f + 3 + n))) :
    (𝓡 t).X.x.e.headValid y = true ∨ (𝓡 t).armed y = true := by
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  rcases last_true (fun j => ((𝓡 j).ends win y || ftwt (𝓡 j).X.x.e.now y)) t with
    hnone | ⟨f, hft', hfe, hlast⟩
  · -- the first stretch
    have hq : ∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false := by
      intro j hj
      have h : ((𝓡 j).ends win y || ftwt (𝓡 j).X.x.e.now y) = false := hnone j hj
      exact Bool.or_eq_false_iff.mp h
    left
    have hS := stretch_firstA P win usb sreq isArm edge ftwt pett kt A0 h0 hk0 y t hW hT
      (fun j hj => (hq j hj).1) (fun j hj => (hq j hj).2) hn0
    have h := k6_liftW P win usb sreq isArm edge ftwt pett kt A0 y 0 t hS
      (fun τ T' => (τ 0).held y = 1 ∨ (τ 0).held y = 2 →
        CertT P (winS6 win (fun n => 𝓡 n)) usb sreq y τ T' B Rr Z L →
        (τ T').e.headValid y = true)
      (fun τ T' hTr hWf hH hC => head_of_cert P _ usb sreq hok y hy τ T' B Rr Z L hTr hWf hH hC)
      hH0 (hC0 hq)
    have e : (𝓡 (0 + t)) = 𝓡 t := by rw [Nat.zero_add]
    simp only [e, base_e] at h
    exact h
  · have hq : ∀ j, f < j → j < t →
        (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false := by
      intro j h1 h2
      have h : ((𝓡 j).ends win y || ftwt (𝓡 j).X.x.e.now y) = false := hlast j h1 h2
      exact Bool.or_eq_false_iff.mp h
    have hfe' : ((𝓡 f).ends win y || ftwt (𝓡 f).X.x.e.now y) = true := hfe
    cases hend : (𝓡 f).ends win y
    · -- an FT writeback at `f`, no end after it: armed from `f + 1` through `t`
      right
      have hw : ftwt (𝓡 f).X.x.e.now y = true := by
        rw [hend] at hfe'; simpa using hfe'
      have harms := hft f hft' hw
      have ha1 : (𝓡 (f + 1)).armed y = true := by
        rw [hR f, stepBT6_armed, hend]; simp [harms]
      have hm : ∀ m, f + 1 + m ≤ t → (𝓡 (f + 1 + m)).armed y = true := by
        intro m
        induction m with
        | zero => intro _; exact ha1
        | succ m ih =>
          intro hm
          rw [show f + 1 + (m + 1) = f + 1 + m + 1 by omega, hR (f + 1 + m)]
          exact armed_step6 P win usb sreq isArm edge _ _ _ _ y (ih (by omega))
            (hq _ (by omega) (by omega)).1
      have h := hm (t - (f + 1)) (by omega)
      rwa [show f + 1 + (t - (f + 1)) = t by omega] at h
    · -- an end at `f`
      left
      have hv1 : (𝓡 (f + 1)).X.x.e.headValid y = true := by
        rw [hR f]
        exact head_flushT6 P win usb sreq isArm edge _ _ _ (𝓡 f) y hend (hedge f hft' hend)
      by_cases h1 : t = f + 1
      · rw [h1]; exact hv1
      have hnr1 : ¬RetL P (𝓡 (f + 1)).X.x y := fun h =>
        no_disp_flush1 P win usb sreq isArm edge ftwt pett kt A0 hnc y f hend
          ⟨by rw [h.1]; decide, h.2.1.symm⟩
      have hf1 := (hq (f + 1) (by omega) (by omega)).1
      have hv2 : (𝓡 (f + 2)).X.x.e.headValid y = true := by
        rw [show f + 2 = f + 1 + 1 by omega, hR (f + 1)]
        exact (head_stayT6 P win usb sreq isArm edge _ _ _ (𝓡 (f + 1)) y hf1 hnr1 hv1).2
      by_cases h2 : t = f + 2
      · rw [h2]; exact hv2
      have hnr2 : ¬RetL P (𝓡 (f + 2)).X.x y := fun h =>
        no_wb_flush2 P win usb sreq isArm edge ftwt pett kt A0 hnc y f hend ⟨h.1, h.2.1.symm⟩
      have hf2 := (hq (f + 2) (by omega) (by omega)).1
      have hv3 : (𝓡 (f + 3)).X.x.e.headValid y = true := by
        rw [show f + 3 = f + 2 + 1 by omega, hR (f + 2)]
        exact (head_stayT6 P win usb sreq isArm edge _ _ _ (𝓡 (f + 2)) y hf2 hnr2 hv2).2
      -- the buffer is empty at `f + 3`
      have hb1 : (𝓡 (f + 1)).X.x.buf y = false := by
        rw [hR f]; exact buf_flushT6 P win usb sreq isArm edge _ _ _ (𝓡 f) y hend
      have hs1 : (𝓡 (f + 1)).X.x.e.spareValid y = false := by
        rw [hR f]; exact spare_flushT6 P win usb sreq isArm edge _ _ _ (𝓡 f) y hend
      have hb2 : (𝓡 (f + 2)).X.x.buf y = false := by
        rw [show f + 2 = f + 1 + 1 by omega, hR (f + 1)]
        exact buf_stayT6 P win usb sreq isArm edge _ _ _ (𝓡 (f + 1)) y hf1 hb1 (Or.inl hs1)
      have hb3 : (𝓡 (f + 3)).X.x.buf y = false := by
        have hc : (𝓡 (f + 2)).X.x.e.spareValid y = false ∨
            ¬((𝓡 (f + 2)).X.x.e.pst = .cap ∧ (𝓡 (f + 2)).X.x.e.pl = y) := by
          by_cases hcap : (𝓡 (f + 2)).X.x.e.pst = .cap ∧ (𝓡 (f + 2)).X.x.e.pl = y
          · left
            obtain ⟨hw1, -⟩ := cap_backT6 P win usb sreq isArm edge ftwt pett kt A0 (f + 1) hcap.1
            rw [show f + 2 = f + 1 + 1 by omega, hR (f + 1)]
            exact spare_stayT6 P win usb sreq isArm edge _ _ _ (𝓡 (f + 1)) y hf1 hnr1 hb1 hs1
              (by rw [hw1]; decide)
          · right; exact hcap
        rw [show f + 3 = f + 2 + 1 by omega, hR (f + 2)]
        exact buf_stayT6 P win usb sreq isArm edge _ _ _ (𝓡 (f + 2)) y hf2 hb2 hc
      have hH : (𝓡 (f + 3)).X.base.held y = 1 ∨ (𝓡 (f + 3)).X.base.held y = 2 := by
        have h := held12_of_head (𝓡 (f + 3)).X.x y hv3 hb3
        unfold EngB.held at h ⊢
        rw [base_e, base_buf]
        exact h
      -- the stretch from `f + 3`
      have hS := stretch_after_flushA P win usb sreq isArm edge ftwt pett kt A0 h0 hk0 y f
        (t - (f + 3)) hend (fun j hj => hW j (by omega)) (fun j _ h2 => hT j (by omega))
        (fun j h1 h2 => (hq j h1 (by omega)).1) (fun j h1 h2 => (hq j h1 (by omega)).2)
      have h := k6_liftW P win usb sreq isArm edge ftwt pett kt A0 y (f + 3) (t - (f + 3)) hS
        (fun τ T' => (τ 0).held y = 1 ∨ (τ 0).held y = 2 →
          CertT P (winS6 win (fun n => 𝓡 n)) usb sreq y τ T' B (fun n => Rr (f + 3 + n))
            (fun n => Z (f + 3 + n)) (fun n => L (f + 3 + n)) →
          (τ T').e.headValid y = true)
        (fun τ T' hTr hWf hHh hC => head_of_cert P _ usb sreq hok y hy τ T' B _ _ _ hTr hWf hHh hC)
        hH (hCf f (by omega) hend hq)
      have e : (𝓡 (f + 3 + (t - (f + 3)))) = 𝓡 t := by
        rw [show f + 3 + (t - (f + 3)) = t by omega]
      simp only [e, base_e] at h
      exact h

end

#print axioms held12_of_head
#print axioms ends_armed
#print axioms buf_flushT6
#print axioms spare_flushT6
#print axioms head_flushT6
#print axioms buf_stayT6
#print axioms spare_stayT6
#print axioms no_disp_flush1
#print axioms no_wb_flush2
#print axioms head_valid_runBT6

end JLane
