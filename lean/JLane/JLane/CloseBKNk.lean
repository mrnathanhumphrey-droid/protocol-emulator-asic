import JLane.CloseBKSpan
/-!
# Step 2e (12-15, Lean audit) -- the bridged-run closures without K11

`CloseBK.wb_closeBK_K11` and `CloseBKSpan.wb_closeBK_span_K11` (the superseded engine) discharge
the window bound's no-decision count with `S = 0` (`noDec_zero_K11`): under K11 at every cycle,
the masked dispatcher chooses as `win` while `y` waits, so no idle cycle goes undecided. Without
K11 an idle cycle can go undecided while `y` waits, and only one way (`noDec_maskPickS`): `y` is
ready with its head valid, so `hws` makes `win` name a lane; (b′) makes the mask the only drop, so
that lane is armed -- and it is not `y`, which is unarmed in the window (`unarmed_in_window`, no
K11). That is the masked pick of another armed lane (`maskPickS`), the FALLTHROUGH disarm stall
the checker charges (`branch_budget._disarm_S`).

`wb_closeBK_K11_nk` / `wb_closeBK_span_K11_nk` are the originals with K11 dropped and `S = 0`
replaced by a budget `S` on the masked picks in each window where `y` waits (`hD`); every other
premise unchanged. Under K11 that count is 0 (`maskPickS_K11`), so the originals are the `S = 0`
case. The scheduler premises left (`hwin`, (b′), `hws`) are met together by
`SchedSat.sched_contract_sat`.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane)

/-- A predicate implied by another over the window counts no less, along `runBK`. -/
theorem cntBK_le_of_imp (fl : Nat → Lane → Bool) (k : Nat → Lane → Nat) (Q Q2 : Engine → Prop)
    [DecidablePred Q] [DecidablePred Q2] (X : EngBK) :
    ∀ n, (∀ s, s < n → Q (runBK P win usb sreq fl k s X).x.e →
        Q2 (runBK P win usb sreq fl k s X).x.e) →
      cntBK P win usb sreq fl k Q n X ≤ cntBK P win usb sreq fl k Q2 n X
  | 0, _ => by simp [cntBK]
  | n + 1, h => by
    have ih := cntBK_le_of_imp fl k Q Q2 X n (fun s hs => h s (by omega))
    rw [cntBK_succ_back P win usb sreq fl k Q, cntBK_succ_back P win usb sreq fl k Q2]
    by_cases h1 : Q (runBK P win usb sreq fl k n X).x.e
    · rw [if_pos h1, if_pos (h n (by omega) h1)]; omega
    · rw [if_neg h1]
      by_cases h2 : Q2 (runBK P win usb sreq fl k n X).x.e
      · rw [if_pos h2]; omega
      · rw [if_neg h2]; omega

end

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓑" n:max => runBK P (winS P win usb sreq isArm edge kt A0) usb sreq
  (flS P win usb sreq isArm edge kt A0) kt n A0.X

/-- **The masked pick of another armed lane** on the bridged run: idle, `win` naming a lane other
than `y` that is armed at this cycle of the armed run (the mask then drops it). -/
def maskPickS (y : Lane) (e : Engine) : Bool :=
  decide (e.st = .idle) &&
    (match win e with
     | some v => decide (v ≠ y) &&
         (runBA P win usb sreq isArm edge kt (e.now - A0.X.x.e.now) A0).armed v
     | none => false)

/-- **An undecided idle cycle where an unarmed `y` waits is a masked pick of another armed lane**
-- with no K11: `y` is ready with its head valid, so `hws` makes `win` name a lane; (b′) makes the
mask the only drop, so that lane is armed, hence not `y`. -/
theorem noDec_maskPickS (hb : BPrimeWin win) (hws : NamesReadyValid P win) (n : Nat) (y : Lane)
    (hu : (runBA P win usb sreq isArm edge kt n A0).armed y = false)
    (hr : Ready P y (𝓑 n).x.e)
    (hv : (𝓑 n).x.e.st = .idle → (𝓑 n).x.e.headValid y = true)
    (hn : noDecB (winS P win usb sreq isArm edge kt A0) (𝓑 n).x.e = true) :
    maskPickS P win usb sreq isArm edge kt A0 y (𝓑 n).x.e = true := by
  rw [← runBA_proj P win usb sreq isArm edge kt A0 n] at hr hv hn ⊢
  have hnow := now_runBA P win usb sreq isArm edge kt A0 n
  unfold maskPickS
  unfold noDecB at hn
  simp only [winS, hnow, Nat.add_sub_cancel_left] at hn ⊢
  generalize runBA P win usb sreq isArm edge kt n A0 = A at hu hr hv hn ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨hst, hn⟩ := hn
  have hne := hws y _ hst hr (hv hst)
  cases hw : win A.X.x.e with
  | none => exact absurd hw hne
  | some v =>
    cases ha : A.armed v with
    | false =>
      exfalso
      have hwA : winA win A.armed A.X.x.e = some v := by simp [winA, hw, ha]
      rw [hwA] at hn
      have := hb _ v hw
      simp [this] at hn
    | true =>
      have hvy : v ≠ y := fun h => by
        rw [h] at ha
        rw [ha] at hu
        cases hu
      simp [hst, hvy, ha]

/-- **Under K11 there is no masked pick while an unarmed `y` is ready** -- so the `S = 0` of
`noDec_zero_K11` is the K11 case of the budget `hD` below. -/
theorem maskPickS_K11 (n : Nat)
    (hK : K11At P win (runBA P win usb sreq isArm edge kt n A0).armed
      (runBA P win usb sreq isArm edge kt n A0).X.x.e) (y : Lane)
    (hu : (runBA P win usb sreq isArm edge kt n A0).armed y = false)
    (hr : Ready P y (𝓑 n).x.e) :
    maskPickS P win usb sreq isArm edge kt A0 y (𝓑 n).x.e = false := by
  rw [← runBA_proj P win usb sreq isArm edge kt A0 n] at hr ⊢
  have hnow := now_runBA P win usb sreq isArm edge kt A0 n
  unfold maskPickS
  simp only [hnow, Nat.add_sub_cancel_left]
  generalize runBA P win usb sreq isArm edge kt n A0 = A at hK hu hr ⊢
  cases hw : win A.X.x.e with
  | none => simp
  | some v =>
    cases ha : A.armed v with
    | false => simp [ha]
    | true => exact absurd hr (hK v hw ha y hu)

/-- **The no-decision count in a waiting window, bounded by the masked picks** (no K11). -/
theorem noDec_le_maskPickS (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hhead : ∀ y n, (𝓑 n).x.e.st = .idle → Ready P y (𝓑 n).x.e →
      ¬Dec (winS P win usb sreq isArm edge kt A0) y (𝓑 n).x.e → (𝓑 n).x.e.headValid y = true)
    (y : Lane) (c K : Nat)
    (hw : ∀ i, i < K → Ready P y (𝓑 (c + i)).x.e ∧
      ¬Dec (winS P win usb sreq isArm edge kt A0) y (𝓑 (c + i)).x.e)
    (hdec : Dec (winS P win usb sreq isArm edge kt A0) y (𝓑 (c + K)).x.e)
    (hnf : ∀ i, i ≤ K → flS P win usb sreq isArm edge kt A0 (𝓑 (c + i)).x.e.now y = false) :
    cntBK P (winS P win usb sreq isArm edge kt A0) usb sreq (flS P win usb sreq isArm edge kt A0) kt
      (fun e => noDecB (winS P win usb sreq isArm edge kt A0) e = true) K (𝓑 c)
      ≤ cntBK P (winS P win usb sreq isArm edge kt A0) usb sreq
        (flS P win usb sreq isArm edge kt A0) kt
        (fun e => maskPickS P win usb sreq isArm edge kt A0 y e = true) K (𝓑 c) :=
  cntBK_le_of_imp P (winS P win usb sreq isArm edge kt A0) usb sreq
    (flS P win usb sreq isArm edge kt A0) kt _ _ (𝓑 c) K (fun s hs hq => by
      rw [← runBK_add] at hq ⊢
      exact noDec_maskPickS P win usb sreq isArm edge kt A0 hb hws (c + s) y
        (unarmed_in_window P win usb sreq isArm edge kt A0 y c K hdec hnf s hs)
        (hw s hs).1 (fun hst => hhead y (c + s) hst (hw s hs).1 (hw s hs).2) hq)

/-- `CloseBK.wb_closeBK_K11` with no K11: `S = 0` replaced by the budget `S` on the masked picks
of other armed lanes in each window where `y` waits (`hD`). -/
theorem wb_closeBK_K11_nk (hedge : ∀ t l, t + 1 ≤ edge t l) (hA : ArmInvB A0)
    (h0 : A0.X.x.e.st = .idle) (h0a : ∀ l, A0.armed l = false)
    (h0ts : ∀ l, A0.X.x.e.now ≤ A0.X.x.e.ts l)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hhead : ∀ y n, (𝓑 n).x.e.st = .idle → Ready P y (𝓑 n).x.e →
      ¬Dec (winS P win usb sreq isArm edge kt A0) y (𝓑 n).x.e → (𝓑 n).x.e.headValid y = true)
    (T S : Nat) (R m σ : Lane → Nat) (hσ : ∀ z, 1 ≤ σ z) (hσ4 : ∀ z, σ z ≤ 4)
    (hD : ∀ y c, P.live y = true → c + (R y + 1) + 2 ≤ T →
      (∀ i, i < R y + 1 → Ready P y (𝓑 (c + i)).x.e ∧
        ¬Dec (winS P win usb sreq isArm edge kt A0) y (𝓑 (c + i)).x.e) →
      Dec (winS P win usb sreq isArm edge kt A0) y (𝓑 (c + (R y + 1))).x.e →
      (∀ i, i ≤ R y + 1 → flS P win usb sreq isArm edge kt A0 (𝓑 (c + i)).x.e.now y = false) →
      cntBK P (winS P win usb sreq isArm edge kt A0) usb sreq
        (flS P win usb sreq isArm edge kt A0) kt
        (fun e => maskPickS P win usb sreq isArm edge kt A0 y e = true) (R y + 1) (𝓑 c) ≤ S)
    (hgap : ∀ z x, IsWB z (𝓑 x).x.e →
      (runBA P win usb sreq isArm edge kt x A0).arms P isArm z = false →
      σ z + R z + (if (𝓑 x).reb z = true then 1 else 0) ≤ P.dly z + P.ext (𝓑 x).x.e.now z ∧
        R z + 3 + (if (𝓑 x).reb z = true then 1 else 0) ≤ P.dly z + P.ext (𝓑 x).x.e.now z)
    (hmul : ∀ y z, z ≠ y → R y + 1 ≤ σ z * m z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S + 3 ≤ R y + 1) :
    ∀ t, t < T → ∀ y, P.live y = true → IsWB y (𝓑 t).x.e →
      (𝓑 t).x.e.now ≤ (𝓑 t).rel y + R y + 2 :=
  wb_closeBK P (winS P win usb sreq isArm edge kt A0) usb sreq
    (flS P win usb sreq isArm edge kt A0) kt A0.X T S R m σ h0 h0ts
    (fun e w h => (hwin e w (winA_some win _ e w h)).1) hσ
    (fun y c hy hc hrd hd hf => Nat.le_trans
      (noDec_le_maskPickS P win usb sreq isArm edge kt A0 hb hws hhead y c (R y + 1) hrd hd hf)
      (hD y c hy hc hrd hd hf))
    (fun z a b hab hda hdb hr => hsep_bridged P win usb sreq isArm edge kt A0 hedge hA h0 h0a
      (fun e w h => (hwin e w h).2) z (σ z) (R z) (hσ4 z)
      (fun x hx ha => (hgap z x hx ha).1) b a hab hda hdb hr)
    (fun y => hrelR_bridged P win usb sreq isArm edge kt A0 hedge hA h0 y (R y + 1)
      (fun x hx ha => by
        have := (hgap y x hx ha).2
        omega))
    hmul hK

/-- `CloseBKSpan.wb_closeBK_span_K11` with no K11: `S = 0` replaced by the budget `S` on the
masked picks of other armed lanes in each window where `y` waits (`hD`). -/
theorem wb_closeBK_span_K11_nk (hedge : ∀ t l, t + 1 ≤ edge t l) (hA : ArmInvB A0)
    (h0 : A0.X.x.e.st = .idle)
    (h0ts : ∀ l, A0.X.x.e.now ≤ A0.X.x.e.ts l)
    (h0reb : ∀ l, A0.X.reb l = true → A0.X.x.e.ts l < A0.X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (hhead : ∀ y n, (𝓑 n).x.e.st = .idle → Ready P y (𝓑 n).x.e →
      ¬Dec (winS P win usb sreq isArm edge kt A0) y (𝓑 n).x.e → (𝓑 n).x.e.headValid y = true)
    (T S : Nat) (R m G : Lane → Nat) (hm1 : ∀ z, 1 ≤ m z)
    (hD : ∀ y c, P.live y = true → c + (R y + 1) + 2 ≤ T →
      (∀ i, i < R y + 1 → Ready P y (𝓑 (c + i)).x.e ∧
        ¬Dec (winS P win usb sreq isArm edge kt A0) y (𝓑 (c + i)).x.e) →
      Dec (winS P win usb sreq isArm edge kt A0) y (𝓑 (c + (R y + 1))).x.e →
      (∀ i, i ≤ R y + 1 → flS P win usb sreq isArm edge kt A0 (𝓑 (c + i)).x.e.now y = false) →
      cntBK P (winS P win usb sreq isArm edge kt A0) usb sreq
        (flS P win usb sreq isArm edge kt A0) kt
        (fun e => maskPickS P win usb sreq isArm edge kt A0 y e = true) (R y + 1) (𝓑 c) ≤ S)
    (hgap : ∀ z x, IsWB z (𝓑 x).x.e →
      (runBA P win usb sreq isArm edge kt x A0).arms P isArm z = false →
      R z + 3 + (if (𝓑 x).reb z = true then 1 else 0) ≤ P.dly z + P.ext (𝓑 x).x.e.now z)
    (hspan : ∀ z x1 n, IsWB z (𝓑 x1).x.e →
      cntBK P (winS P win usb sreq isArm edge kt A0) usb sreq (flS P win usb sreq isArm edge kt A0)
        kt (IsWB z) n (𝓑 x1) = m z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓑 x).x.e → (𝓑 x).x.e.now ≤ (𝓑 x).rel z + R z + 2) →
      (𝓑 x1).rel z + G z ≤ (𝓑 (x1 + n)).rel z)
    (hG : ∀ y z, z ≠ y → R y + 1 + R z ≤ G z)
    (hK : ∀ y, 3 * (m L0 + m L1 + m L2 + m L3 + m L4 - m y) + S + 3 ≤ R y + 1) :
    ∀ t, t < T → ∀ y, P.live y = true → IsWB y (𝓑 t).x.e →
      (𝓑 t).x.e.now ≤ (𝓑 t).rel y + R y + 2 :=
  wb_closeBK_span P (winS P win usb sreq isArm edge kt A0) usb sreq
    (flS P win usb sreq isArm edge kt A0) kt A0.X T S R m G h0 h0ts h0reb
    (fun e w h => hwin e w (winA_some win _ e w h)) hm1
    (fun y c hy hc hrd hd hf => Nat.le_trans
      (noDec_le_maskPickS P win usb sreq isArm edge kt A0 hb hws hhead y c (R y + 1) hrd hd hf)
      (hD y c hy hc hrd hd hf))
    hspan
    (fun y => hrelR_bridged P win usb sreq isArm edge kt A0 hedge hA h0 y (R y + 1)
      (fun x hx ha => by
        have := hgap y x hx ha
        omega))
    hG hK

end

#print axioms cntBK_le_of_imp
#print axioms noDec_maskPickS
#print axioms maskPickS_K11
#print axioms noDec_le_maskPickS
#print axioms wb_closeBK_K11_nk
#print axioms wb_closeBK_span_K11_nk

end JLane
