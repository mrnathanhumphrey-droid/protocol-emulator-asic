import JLane.K6Tag
/-!
# S6 L1 / L2, step 4 -- the stretches of K6's armed run (11-29)

K6's counterparts of `ComposeB.stretch_first` and `stretch_after_flush` (L1 / L2): `K6StretchW` --
every trajectory-layer theorem through `K6TrajW.k6_liftW` -- on

* **the first stretch** (`stretch_firstA`), from the run's start over `T` cycles with no end of
  `y`'s arming and no FT writeback of `y`;
* **the stretch after a flush** (`stretch_after_flushA`), from `f + 3` after an end of `y`'s arming
  at `f` (the old run's restart point) over `T` cycles with no further end and no FT writeback of
  `y` after `f`.

Both take the tag's provenance (`K6Tag.TagProv`, the converse of contract `edge_tag`; a premise
until ruled) and `Wf6` along the run (`K6Arm.invA_run`). The stretch's `ns` (`y` outside the
edge-first window) is no longer a premise: it holds after a flush (`nef_flushT6`: the flush keeps
at most the head) and is kept by every cycle of the stretch (`nef_stepT6`: an edge-first window
opens only by an FT ARM's no-swap writeback, a tagged capture behind an empty head, or a tagged
load behind one -- excluded by no FT writeback, the capture's provenance (`capW_run` finds the head
valid) and `bh`). In the two cycles after a flush no tagged, unkilled capture of `y` lands
(`cap_after_flush1` / `2`): the fetch in flight at the flush is killed, or survives a timeout as the
untagged PC+1 refill (`TagProv.surv`).
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **`y`'s head carries over a cycle** in which `y` is not retiring and not flushed (in any port
state: a killed capture never targets a valid head, it is a second fetch to `capSlot`). -/
theorem head_stayT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hfl : A.ends win y = false) (hnr : ¬RetL P A.X.x y) (hv : A.X.x.e.headValid y = true) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y = A.X.x.e.sel y ∧
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.headValid y = true := by
  have hnr' : ¬(A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ P.ret A.X.x.e.now A.X.x.e.cur = true) := hnr
  have hs' : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y = A.X.x.e.sel y := by
    rw [stT6_sel, if_neg (by rw [hfl]; decide)]
    unfold selR
    split
    · rw [base_e]
    · unfold selNext; rw [base_e, if_neg hnr']
  have hct : capTo A.X.base y (A.X.x.e.sel y) = false ∨ A.X.kc = false := by
    cases hk : A.X.pkill
    · right; unfold EngBK.kc; rw [hk]; simp
    · left
      have hb : A.X.base = { A.X.x with pb := true } := by unfold EngBK.base; rw [if_pos hk]
      have hcs : capSlot A.X.x.e y ≠ some (A.X.x.e.sel y) := by
        unfold capSlot
        rw [if_neg (by rw [hv]; decide)]
        split
        · intro h
          injection h with h'
          cases hsl : A.X.x.e.sel y <;> rw [hsl] at h' <;> cases h'
        · intro h; cases h
      rw [hb]
      show (decide (A.X.x.e.pst = .cap) && decide (y = A.X.x.e.pl) &&
        decide (capSlot A.X.x.e y = some (A.X.x.e.sel y))) = false
      rw [decide_eq_false hcs]; simp
  have hk0 : (A.X.kc && decide (y = A.X.base.e.pl) && capTo A.X.base y (A.X.x.e.sel y)) = false := by
    rcases hct with h | h <;> rw [h] <;> simp
  refine ⟨hs', ?_⟩
  unfold Engine.headValid
  rw [hs', stT6_actv, if_neg (by rw [hfl]; decide), hk0, if_neg (by decide),
    if_neg (by rw [base_e]; exact fun h => hnr' ⟨h.1, h.2.1, h.2.2.2⟩)]
  split
  · rfl
  · rw [base_e]; exact hv

/-- **Outside the edge-first window after a flush**: the flush keeps at most the head. -/
theorem nef_flushT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (he : A.ends win y = true) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.headValid y = false →
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.sedge y
        (!(stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y) = false := by
  intro _
  cases hs : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.sedge y
      (!(stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y)
  · rfl
  · have ha := sedge_actvT6 P win usb sreq isArm edge ftw pet k A y _ hs
    rw [stT6_actv, if_pos he, stT6_sel, if_pos he] at ha
    cases hk : keepSlot A.X.base y (k y) <;> rw [hk] at ha <;> simp at ha

/-- **Outside the edge-first window, kept by a cycle** with `y` not flushed, no FT writeback of `y`,
and a tagged, unkilled capture of `y` only behind a valid head. -/
theorem nef_stepT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (hW : Wf6 A.X) (hfl : A.ends win y = false) (hnw : ftw y = false)
    (hn : A.X.x.e.headValid y = false → A.X.sedge y (!A.X.x.e.sel y) = false)
    (hcq : A.X.x.e.pst = .cap → A.X.x.e.pl = y → A.X.pedge = true → A.X.pkill = false →
      A.X.x.e.headValid y = true) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.headValid y = false →
      (stepBT6 P win usb sreq isArm edge ftw pet k A).X.sedge y
        (!(stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y) = false := by
  intro hh'
  have hnwK : nwK ftw A.X y = false := by simp [nwK, hnw]
  have hsel : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y
      = selR P (nwK ftw A.X) A.X.base y := by
    rw [stT6_sel, if_neg (by rw [hfl]; decide)]
  cases hs : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.sedge y
      (!(stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y)
  · rfl
  · exfalso
    have ha := sedge_actvT6 P win usb sreq isArm edge ftw pet k A y _ hs
    by_cases hr : RetL P A.X.x y
    · -- retiring (a swap): the spare after is the head slot the retirement clears
      have hr' : A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ P.ret A.X.x.e.now A.X.x.e.cur = true := hr
      have hs' : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y = !A.X.x.e.sel y := by
        rw [hsel]
        unfold selR
        rw [hnwK]
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold selNext
        rw [base_e, if_pos hr']
      rw [hs', Bool.not_not, stT6_actv, if_neg (by rw [hfl]; decide)] at ha
      split at ha
      · exact absurd ha (by decide)
      · split at ha
        · exact absurd ha (by decide)
        · rename_i h2
          exact h2 ⟨by rw [base_e]; exact hr'.1, by rw [base_e]; exact hr'.2.1,
            by rw [base_e, ← hr'.2.1], by rw [base_e]; exact hr'.2.2⟩
    · -- not retiring: the head was empty, so nothing tagged reaches the spare
      have hnr' : ¬(A.X.x.e.st = .wb ∧ y = A.X.x.e.cur ∧ P.ret A.X.x.e.now A.X.x.e.cur = true) :=
        hr
      have hs' : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.x.e.sel y = A.X.x.e.sel y := by
        rw [hsel]
        unfold selR
        split
        · rw [base_e]
        · unfold selNext; rw [base_e, if_neg hnr']
      have hh0 : A.X.x.e.headValid y = false := by
        cases hv : A.X.x.e.headValid y
        · rfl
        · have h := (head_stayT6 P win usb sreq isArm edge ftw pet k A y hfl hr hv).2
          rw [hh'] at h; exact absurd h (by decide)
      have hbh := bh_of_nef A.X hW y hn
      have hbuf : A.X.x.buf y = false := by
        cases hb : A.X.x.buf y
        · rfl
        · have h := hbh hb; rw [hh0] at h; exact absurd h (by decide)
      have hS0 := hn hh0
      rw [hs'] at hs ha
      have hcapS : A.X.capS y (!A.X.x.e.sel y) = false := by
        cases h : A.X.capS y (!A.X.x.e.sel y)
        · rfl
        · exfalso
          unfold EngBK.capS at h
          rw [Bool.and_eq_true, Bool.and_eq_true] at h
          have hl : y = A.X.x.e.pl := of_decide_eq_true h.1.1
          have ht := h.1.2
          simp only [EngBK.tcS, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht
          have h' := hcq ht.1.1.1.1 hl.symm ht.1.1.1.2 ht.1.1.2
          rw [hh0] at h'; exact absurd h' (by decide)
      have hldS : A.X.ldS y (!A.X.x.e.sel y) = false := by
        unfold EngBK.ldS EngBK.tlS; rw [hbuf]; simp
      have hlt : loadToR A.X.base y (!A.X.x.e.sel y) = false := by
        unfold loadToR; rw [base_buf, hbuf]; rfl
      have hz := z_sedge P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k A.X y
        (!A.X.x.e.sel y) hfl ha
      have hs2 : (stepBK6 P (winA win A.armed) usb sreq ftw (A.ends win) (A.tmo win) pet k
          A.X).sedge y (!A.X.x.e.sel y) = true := hs
      rw [hz, hcapS, Bool.false_or, hldS, hlt, Bool.false_and, Bool.false_or] at hs2
      split at hs2
      · rename_i hct
        have hct' : capTo A.X.base y (!A.X.x.e.sel y) = true := by
          rw [Bool.and_eq_true] at hct; exact hct.1
        have hct2 := hct'
        unfold capTo at hct2
        rw [Bool.and_eq_true, Bool.and_eq_true] at hct2
        have hc := of_decide_eq_true hct2.1.1
        have hl := of_decide_eq_true hct2.1.2
        rw [base_e] at hc hl
        cases hk : A.X.pkill
        · have h := hcq hc hl.symm hs2 hk
          rw [hh0] at h; exact absurd h (by decide)
        · -- a killed capture clears the slot it targets
          have hkc : (A.X.kc && decide (y = A.X.base.e.pl) &&
              capTo A.X.base y (!A.X.x.e.sel y)) = true := by
            unfold EngBK.kc
            rw [base_e, hct']
            simp [hc, hk, hl]
          rw [stT6_actv, if_neg (by rw [hfl]; decide), if_pos hkc] at ha
          exact absurd ha (by decide)
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        rw [hS0] at hs2; exact absurd hs2 (by decide)

/-- **At a flush of `y` with its fetch in flight**, an unkilled fetch after it is untagged: it
survived as the kept word, which `TagProv.surv` says is untagged. -/
theorem flush_tagT6 (ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (A : EngBA) (y : Lane)
    (he : A.ends win y = true)
    (hsurv : A.tmo win y = true → A.X.x.e.pl = y → (A.X.x.e.pst = .req ∨ A.X.x.e.pst = .wait) →
      A.X.x.psq = k y → A.X.pedge = false)
    (hpst : A.X.x.e.pst = .req ∨ A.X.x.e.pst = .wait) (hpl : A.X.x.e.pl = y)
    (hk' : (stepBT6 P win usb sreq isArm edge ftw pet k A).X.pkill = false) :
    (stepBT6 P win usb sreq isArm edge ftw pet k A).X.pedge = false := by
  have hnc : A.X.x.e.pst ≠ .cap := by rcases hpst with h | h <;> rw [h] <;> decide
  have hns : A.X.x.e.pst ≠ .scan := by rcases hpst with h | h <;> rw [h] <;> decide
  have hrw : (decide (A.X.x.e.pst = .req) || decide (A.X.x.e.pst = .wait)) = true := by
    rcases hpst with h | h <;> simp [h]
  rw [stT6_pkill, if_neg hnc, hpl, he, hrw] at hk'
  cases ht : A.tmo win y
  · rw [ht] at hk'; simp at hk'
  · by_cases hq : A.X.x.psq = k y
    · rw [stT6_pedge, if_neg hnc, if_neg (by simp [hns])]
      exact hsurv ht hpl hpst hq
    · rw [ht] at hk'; simp [hq] at hk'

variable (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **No tagged, unkilled capture of `y` the cycle after its flush.** -/
theorem cap_after_flush1 (y : Lane) (f : Nat) (he : (𝓡 f).ends win y = true)
    (hT : TagProv P win usb sreq y (ftwt (𝓡 f).X.x.e.now) (pett (𝓡 f).X.x.e.now)
      (kt (𝓡 f).X.x.e.now) (𝓡 f)) :
    ¬((𝓡 (f + 1)).X.x.e.pst = .cap ∧ (𝓡 (f + 1)).X.x.e.pl = y ∧ (𝓡 (f + 1)).X.pedge = true ∧
      (𝓡 (f + 1)).X.pkill = false) := by
  rintro ⟨hc, hl, hp, hk⟩
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  obtain ⟨hw, hl0⟩ := cap_backT6 P win usb sreq isArm edge ftwt pett kt A0 f hc
  have hpl0 : (𝓡 f).X.x.e.pl = y := hl0.symm.trans hl
  rw [hR f] at hp hk
  have h := flush_tagT6 P win usb sreq isArm edge _ _ _ (𝓡 f) y he (hT.surv he) (Or.inr hw) hpl0 hk
  rw [h] at hp; exact absurd hp (by decide)

/-- **No tagged, unkilled capture of `y` two cycles after its flush.** -/
theorem cap_after_flush2 (y : Lane) (f : Nat) (he : (𝓡 f).ends win y = true)
    (hT : TagProv P win usb sreq y (ftwt (𝓡 f).X.x.e.now) (pett (𝓡 f).X.x.e.now)
      (kt (𝓡 f).X.x.e.now) (𝓡 f)) :
    ¬((𝓡 (f + 2)).X.x.e.pst = .cap ∧ (𝓡 (f + 2)).X.x.e.pl = y ∧ (𝓡 (f + 2)).X.pedge = true ∧
      (𝓡 (f + 2)).X.pkill = false) := by
  rintro ⟨hc, hl, hp, hk⟩
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  obtain ⟨hw, hl1⟩ := cap_backT6 P win usb sreq isArm edge ftwt pett kt A0 (f + 1) hc
  obtain ⟨hq, hl0⟩ := wait_backT6 P win usb sreq isArm edge ftwt pett kt A0 f hw
  have hpl1 : (𝓡 (f + 1)).X.x.e.pl = y := hl1.symm.trans hl
  have hpl0 : (𝓡 f).X.x.e.pl = y := hl0.symm.trans hpl1
  have hk1 : (𝓡 (f + 1)).X.pkill = false := by
    have h := hk
    rw [show f + 2 = (f + 1) + 1 by omega, hR (f + 1)] at h
    exact pkill_prevT6 P win usb sreq isArm edge _ _ _ _ (by rw [hw]; decide) h
  have hpe1 : (𝓡 (f + 1)).X.pedge = false := by
    have h := hk1
    rw [hR f] at h
    rw [hR f]
    exact flush_tagT6 P win usb sreq isArm edge _ _ _ (𝓡 f) y he (hT.surv he) (Or.inl hq) hpl0 h
  have f1 := flight_stepT6 P win usb sreq isArm edge (ftwt (𝓡 (f + 1)).X.x.e.now)
    (pett (𝓡 (f + 1)).X.x.e.now) (kt (𝓡 (f + 1)).X.x.e.now) (𝓡 (f + 1))
    (by rw [hw]; decide) (by rw [hw]; decide) hk1
  rw [← hR (f + 1)] at f1
  have h2 : (𝓡 (f + 2)).X.pedge = false := f1.2.2.2.trans hpe1
  rw [h2] at hp; exact absurd hp (by decide)

/-- **The first stretch** (`ComposeB.stretch_first` on K6's armed run): from the run's start, over
`T` cycles with no end of `y`'s arming and no FT writeback of `y`, `y` starting outside the
edge-first window (for an unarmed start, `nef_of_unarmed`). -/
theorem stretch_firstA (h0 : A0.X.x.e.pst = .scan) (hk0 : A0.X.pkill = false) (y : Lane) (T : Nat)
    (hW : ∀ j, j ≤ T → Wf6 (𝓡 j).X)
    (hT : ∀ j, j < T → TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
      (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hnf : ∀ j, j < T → (𝓡 j).ends win y = false)
    (hnw : ∀ j, j < T → ftwt (𝓡 j).X.x.e.now y = false)
    (hn0 : A0.X.x.e.headValid y = false → A0.X.sedge y (!A0.X.x.e.sel y) = false) :
    K6StretchW P win usb sreq isArm edge ftwt pett kt A0 y 0 T := by
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  have hN : ∀ n, n ≤ T →
      ((𝓡 n).X.x.e.headValid y = false → (𝓡 n).X.sedge y (!(𝓡 n).X.x.e.sel y) = false) := by
    intro n
    induction n with
    | zero => intro _; exact hn0
    | succ n ih =>
      intro hn
      rw [hR n]
      exact nef_stepT6 P win usb sreq isArm edge _ _ _ (𝓡 n) y (hW n (by omega)) (hnf n (by omega))
        (hnw n (by omega)) (ih (by omega))
        (fun hc hl hp hk => (capW_run P win usb sreq isArm edge ftwt pett kt A0 h0 y n
          (fun j h1 _ => hT j (by omega)) (fun j h1 _ => hnf j (by omega))
          (fun j h1 _ => hnw j (by omega)) hc hl hp hk).2)
  exact k6StretchW_run P win usb sreq isArm edge ftwt pett kt A0 h0 hk0 y 0 T
    (fun j hj => hW j (by omega)) (fun j _ h2 => hT j (by omega)) (fun j _ h2 => hnf j (by omega))
    (fun n hn => by rw [Nat.zero_add]; exact hnw n hn)
    (fun n hn => by rw [Nat.zero_add]; exact hN n hn)
    (fun j _ h2 => hnw j (by omega))

/-- **The stretch after a flush** (`ComposeB.stretch_after_flush` on K6's armed run): `y`'s arming
ends at `f`; from `f + 3`, over `T` cycles with no further end and no FT writeback of `y` after
`f`, the stretch meets `K6StretchW`. -/
theorem stretch_after_flushA (h0 : A0.X.x.e.pst = .scan) (hk0 : A0.X.pkill = false) (y : Lane)
    (f T : Nat) (he : (𝓡 f).ends win y = true)
    (hW : ∀ j, j ≤ f + 3 + T → Wf6 (𝓡 j).X)
    (hT : ∀ j, f ≤ j → j < f + 3 + T → TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now)
      (pett (𝓡 j).X.x.e.now) (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hnf : ∀ j, f < j → j < f + 3 + T → (𝓡 j).ends win y = false)
    (hnw : ∀ j, f < j → j < f + 3 + T → ftwt (𝓡 j).X.x.e.now y = false) :
    K6StretchW P win usb sreq isArm edge ftwt pett kt A0 y (f + 3) T := by
  have hR := runBT6_succ P win usb sreq isArm edge ftwt pett kt
  have hN : ∀ m, m ≤ T + 2 →
      ((𝓡 (f + 1 + m)).X.x.e.headValid y = false →
        (𝓡 (f + 1 + m)).X.sedge y (!(𝓡 (f + 1 + m)).X.x.e.sel y) = false) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.add_zero, hR f]
      exact nef_flushT6 P win usb sreq isArm edge _ _ _ (𝓡 f) y he
    | succ m ih =>
      intro hm
      rw [show f + 1 + (m + 1) = f + 1 + m + 1 by omega, hR (f + 1 + m)]
      refine nef_stepT6 P win usb sreq isArm edge _ _ _ (𝓡 (f + 1 + m)) y (hW _ (by omega))
        (hnf _ (by omega) (by omega)) (hnw _ (by omega) (by omega)) (ih (by omega)) ?_
      intro hc hl hp hk
      rcases m with _ | _ | m
      · exact ((cap_after_flush1 P win usb sreq isArm edge ftwt pett kt A0 y f he
          (hT f (Nat.le_refl f) (by omega))) ⟨hc, hl, hp, hk⟩).elim
      · exact ((cap_after_flush2 P win usb sreq isArm edge ftwt pett kt A0 y f he
          (hT f (Nat.le_refl f) (by omega))) ⟨hc, hl, hp, hk⟩).elim
      · exact (capW_run P win usb sreq isArm edge ftwt pett kt A0 h0 y (f + 1 + (m + 1 + 1))
          (fun j h1 h2 => hT j (by omega) (by omega)) (fun j h1 h2 => hnf j (by omega) (by omega))
          (fun j h1 h2 => hnw j (by omega) (by omega)) hc hl hp hk).2
  exact k6StretchW_run P win usb sreq isArm edge ftwt pett kt A0 h0 hk0 y (f + 3) T hW
    (fun j h1 h2 => hT j (by omega) h2) (fun j h1 h2 => hnf j (by omega) h2)
    (fun n hn => hnw _ (by omega) (by omega))
    (fun n hn => by
      have h := hN (n + 2) (by omega)
      rwa [show f + 1 + (n + 2) = f + 3 + n by omega] at h)
    (fun j h1 h2 => hnw j (by omega) h2)

end

#print axioms head_stayT6
#print axioms nef_flushT6
#print axioms nef_stepT6
#print axioms flush_tagT6
#print axioms cap_after_flush1
#print axioms cap_after_flush2
#print axioms stretch_firstA
#print axioms stretch_after_flushA

end JLane
