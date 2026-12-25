import JLane.K6P
import JLane.K6Resp
/-!
# a2/dstar re-host, stage R0 -- the RTL-side run's dispatch view (`K6P.runBPR6`)

The closures of record live on K6's armed run (`runBT6`), which flushes at every arming end; the
RTL flushes only at a FALLTHROUGH end (`pe_engine.v` 6088): a plain edge rebases (6159), a plain
timeout halts. The re-host moves the closures onto `K6P.stepBPR6`, the step the Python twin
replays against the RTL (`gate_replay_k6`). R0 is its base layer, the analogue of `K6Resp`'s:

* `IsRunBP6` -- a run of `stepBPR6`, each cycle with its own inputs (watchdog, FT writebacks, tag,
  kept index); `isRun_runBPR6`;
* `stepBPR6_disp`, `stepBPR6_now` -- the dispatch FSM is `step`'s under the mask (armed OR halted)
  on the halted-lanes program, and the clock advances by one;
* `stepBPR6_ts_reb` -- a lane that is not armed moves its `ts` / rebase bit exactly as `step`'s:
  it is not flushed, not rebased (a rebase needs an edge, an edge needs the lane armed), not kept;
* `runP_st`, `runP_now`, `runP_rel_step`, `runP_rel_mono2` -- the run forms.

Everything in R0 is the RTL-side counterpart of a `K6Resp` lemma; the proofs follow those.
-/
namespace JLane

/-- The halted-lanes program keeps every delay: `tsNext` reads only `dly` / `ext`. -/
theorem tsNext_haltP (P : Program) (h : Lane → Bool) (e : Engine) (y : Lane) :
    tsNext (P.haltP h) e y = tsNext P e y := rfl

/-- An unarmed lane has no edge and no timeout on the RTL-side run, so no flush and no rebase. -/
theorem unarmedP (win : Engine → Option Lane) (B : EngBP) (y : Lane) (ha : B.A.armed y = false) :
    B.pe6 y = false ∧ B.tmo win y = false ∧ B.fl win y = false := by
  have hh : B.A.hit y = false := by simp [EngBA.hit, ha]
  have ht : B.tmo win y = false := by simp [EngBP.tmo, EngBA.tmo, ha]
  refine ⟨by simp [EngBP.pe6, hh], ht, ?_⟩
  simp [EngBP.fl, EngBP.ends, hh, ht]

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- `R` is a run of the RTL-side step, each cycle with its own inputs. -/
def IsRunBP6 (R : Nat → EngBP) : Prop :=
  ∀ n, ∃ wd ftw pet k,
    R (n + 1) = stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R n)

theorem isRun_runBPR6 (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (B : EngBP) :
    IsRunBP6 P win usb sreq isArm edge isFT offW ntW isPark hdW
      (fun n => runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt n B) :=
  fun n => ⟨_, _, _, _, runBPR6_succ P win usb sreq isArm edge isFT offW ntW isPark hdW
    wdt ftwt pett kt n B⟩

/-- **The dispatch view**: `step`'s FSM under the mask (armed or halted). -/
theorem stepBPR6_disp (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.st
        = (dispNext (winA win B.mask) B.A.X.x.e).st ∧
      (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.cur
        = (dispNext (winA win B.mask) B.A.X.x.e).cur := by
  have h1 : (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.st
      = (dispNext (winA win B.mask) B.A.X.base.e).st := rfl
  have h2 : (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.cur
      = (dispNext (winA win B.mask) B.A.X.base.e).cur := rfl
  rw [h1, h2, base_e]
  exact ⟨rfl, rfl⟩

theorem stepBPR6_now (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.now
      = B.A.X.x.e.now + 1 := by
  have h : (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.now
      = B.A.X.base.e.now + 1 := rfl
  rw [h, base_e]

/-- **An unarmed lane's timestamp and rebase bit** move as `step`'s on the RTL-side step. -/
theorem stepBPR6_ts_reb (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP) (y : Lane)
    (ha : B.A.armed y = false) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.ts y
        = tsNext P B.A.X.x.e y ∧
      (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.reb y
        = (if B.A.X.x.e.st = .wb ∧ y = B.A.X.x.e.cur ∧ 0 < P.dly y + P.ext B.A.X.x.e.now y
           then false else B.A.X.reb y) := by
  obtain ⟨hp, ht, hf⟩ := unarmedP win B y ha
  have h1 : (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.ts y
      = (if B.pe6 y = true then B.A.X.x.e.now + B.off y
         else if B.tmo win y = true then B.A.X.x.e.ts y
         else if B.fl win y = true then B.A.X.base.e.now
         else tsNext (P.haltP B.halt) B.A.X.base.e y) := rfl
  have h2 : (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.reb y
      = (if B.pe6 y = true then decide (B.off y = 0)
         else if B.tmo win y = true then B.A.X.reb y
         else if B.fl win y = true then true
         else if B.A.X.x.e.st = .wb ∧ y = B.A.X.x.e.cur ∧
             0 < (P.haltP B.halt).dly y + (P.haltP B.halt).ext B.A.X.x.e.now y then false
         else B.A.X.reb y) := rfl
  rw [h1, h2, hp, ht, hf, base_e, tsNext_haltP]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor <;> first | trivial | rfl

section run
variable (R : Nat → EngBP) (hR : IsRunBP6 P win usb sreq isArm edge isFT offW ntW isPark hdW R)
include hR

theorem runP_st (n : Nat) :
    (R (n + 1)).A.X.x.e.st = (dispNext (winA win (R n).mask) (R n).A.X.x.e).st ∧
      (R (n + 1)).A.X.x.e.cur = (dispNext (winA win (R n).mask) (R n).A.X.x.e).cur := by
  obtain ⟨wd, ftw, pet, k, h⟩ := hR n
  rw [h]
  exact stepBPR6_disp P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R n)

theorem runP_now : ∀ n, (R n).A.X.x.e.now = (R 0).A.X.x.e.now + n
  | 0 => rfl
  | n + 1 => by
    obtain ⟨wd, ftw, pet, k, h⟩ := hR n
    rw [h, stepBPR6_now, runP_now n]
    omega

/-- An unarmed lane's release on the RTL-side run: never decreases, flat off its writeback. -/
theorem runP_rel_step (y : Lane) (n : Nat) (ha : (R n).A.armed y = false) :
    (R n).A.X.rel y ≤ (R (n + 1)).A.X.rel y ∧
      (¬IsWB y (R n).A.X.x.e → (R (n + 1)).A.X.rel y = (R n).A.X.rel y) := by
  obtain ⟨wd, ftw, pet, k, h⟩ := hR n
  rw [h]
  obtain ⟨hts, hrb⟩ := stepBPR6_ts_reb P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k
    (R n) y ha
  unfold tsNext at hts
  generalize (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k (R n)).A
    = A' at hts hrb ⊢
  have hr0 := rel_eq (R n).A.X y
  have hr1 := rel_eq A'.X y
  by_cases hw : (R n).A.X.x.e.st = .wb ∧ y = (R n).A.X.x.e.cur
  · have hw' : IsWB y (R n).A.X.x.e := ⟨hw.1, hw.2.symm⟩
    have hts' : A'.X.x.e.ts y = (R n).A.X.x.e.ts y + P.dly y + P.ext (R n).A.X.x.e.now y := by
      rw [hts, if_pos hw]
    by_cases hd : 0 < P.dly y + P.ext (R n).A.X.x.e.now y
    · have hrb' : A'.X.reb y = false := by rw [hrb, if_pos ⟨hw.1, hw.2, hd⟩]
      rw [hrb'] at hr1
      have hb := rbit_le ((R n).A.X.reb y)
      refine ⟨?_, fun h' => absurd hw' h'⟩
      simp only [Bool.false_eq_true, if_false] at hr1; omega
    · have hrb' : A'.X.reb y = (R n).A.X.reb y := by
        rw [hrb, if_neg (fun h' => hd h'.2.2)]
      rw [hrb'] at hr1
      exact ⟨by omega, fun h' => absurd hw' h'⟩
  · have hts' : A'.X.x.e.ts y = (R n).A.X.x.e.ts y := by rw [hts, if_neg hw]
    have hrb' : A'.X.reb y = (R n).A.X.reb y := by
      rw [hrb, if_neg (fun h' => hw ⟨h'.1, h'.2.1⟩)]
    rw [hrb'] at hr1
    exact ⟨by omega, fun _ => by omega⟩

theorem runP_rel_mono2 (y : Lane) (a : Nat) :
    ∀ j, (∀ n, n < j → (R (a + n)).A.armed y = false) → (R a).A.X.rel y ≤ (R (a + j)).A.X.rel y
  | 0, _ => Nat.le_refl _
  | j + 1, ha => Nat.le_trans (runP_rel_mono2 y a j (fun n hn => ha n (by omega)))
      (runP_rel_step P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y (a + j)
        (ha j (by omega))).1

/-- `y` is decided on the RTL-side run: by the cycle's winner under the mask (armed or halted). -/
def DecBP (y : Lane) (B : EngBP) : Prop := Dec (winA win B.mask) y B.A.X.x.e

theorem runP_dec_wb (y : Lane) (a : Nat) (h : DecBP win y (R a)) :
    (R (a + 1)).A.X.x.e.st = .drive ∧ IsWB y (R (a + 2)).A.X.x.e := by
  obtain ⟨h1, h2⟩ := step_of_dec P (winA win (R a).mask) (R a).A.X.x.e y h
  obtain ⟨s1, c1⟩ := runP_st P win usb sreq isArm edge isFT offW ntW isPark hdW R hR a
  have hd : (R (a + 1)).A.X.x.e.st = .drive := s1.trans h1
  obtain ⟨h3, h4⟩ := step_drive P (winA win (R (a + 1)).mask) (R (a + 1)).A.X.x.e hd
  obtain ⟨s2, c2⟩ := runP_st P win usb sreq isArm edge isFT offW ntW isPark hdW R hR (a + 1)
  exact ⟨hd, s2.trans h3, (c2.trans h4).trans (c1.trans h2)⟩

theorem runP_wb_prev (y : Lane) (a : Nat) (hw : IsWB y (R (a + 1)).A.X.x.e) :
    (R a).A.X.x.e.st = .drive ∧ (R a).A.X.x.e.cur = y := by
  obtain ⟨s1, c1⟩ := runP_st P win usb sreq isArm edge isFT offW ntW isPark hdW R hR a
  obtain ⟨hst, hcur⟩ := hw
  rw [s1] at hst
  obtain ⟨hd, hc⟩ := back_wb P _ _ hst
  exact ⟨hd, hc.symm.trans (c1.symm.trans hcur)⟩

theorem runP_wb_dec (y : Lane) (a : Nat) (hw : IsWB y (R (a + 2)).A.X.x.e) : DecBP win y (R a) := by
  obtain ⟨hd, hc⟩ := runP_wb_prev P win usb sreq isArm edge isFT offW ntW isPark hdW R hR y (a + 1) hw
  obtain ⟨s1, c1⟩ := runP_st P win usb sreq isArm edge isFT offW ntW isPark hdW R hR a
  rw [s1] at hd
  have hdec := back_drive P _ _ hd
  unfold DecBP
  rw [← hc, c1]
  exact hdec

/-- The arming latch on the RTL-side run: cleared by an end or the watchdog, set by an ARM's
writeback or a park. -/
theorem runP_armed_succ (l : Lane) (n : Nat) :
    ∃ wd : Lane → Bool, (R (n + 1)).A.armed l =
      if ((R n).ends win l || wd l) = true then false
      else if ((R n).A.arms P isArm l || (R n).parks isPark l) = true then true
      else (R n).A.armed l := by
  obtain ⟨wd, ftw, pet, k, h⟩ := hR n
  exact ⟨wd, by rw [h]; rfl⟩

end run

end

#print axioms runP_dec_wb
#print axioms runP_wb_dec
#print axioms stepBPR6_disp
#print axioms stepBPR6_ts_reb
#print axioms runP_rel_step

end JLane
