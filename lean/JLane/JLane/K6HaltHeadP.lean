import JLane.K6PlainEmptyP
import JLane.K6HaltP
/-!
# a2/dstar re-host, stage R4 (head side) -- `hhead` on the RTL-side run with lanes halting

`hhead_PE` (and the trajectory lift under it, `K6TrajP.trajY_runBPR6W`) asks `hnh`: no lane ever
halted. On the RTL a lane halts at a plain ARM's timeout (`ph`, pe_engine.v:4722 `live_n[winner] = 0`)
or at the stretch watchdog (`wd`, 6047). After a halt the RTL step is `stepBK6 (P.haltP halt)`:
its port reads `l_live` (round robin 4528 `l_live[prr] && want_fetch(prr)`, branch 1 4509
`l_live[pf_q]`, the slot requester 3592 `sq_ok ... && l_live[gi]`), and `want_fetch` (4081-4109)
does NOT read `l_live`; a plain timeout's halt clears `live_n` / `armed_n` only (4722-4723), the
slots are kept. So a halted lane with an empty spare still "wants" a refill, and the RTL's round
robin skips it where BufEng's `stepB P` (the trajectory's step, `TrajB.TrajY`) would serve it.
Option (b) of the R4 brief -- "halted lanes never want a fetch" -- is FALSE on the RTL.

Option (a), done here without re-proving the trajectory layer (GapRunT / GapRunT1 are reused as
they are): **lane `y`'s trajectory is read through a mask** that makes every halted lane's buffer
look full at a scan (`maskB`), so BufEng's masked round robin (`EngB.wantM`) skips it exactly as
the RTL's `l_live` gate does. The mask touches only `buf` (an `EngB` field), so the engine `e`
-- what the scheduler `win` and `P.fnpf` read -- is unchanged; the slot requester is read by time
(`sreqR`, as `winS6` reads the scheduler), guarded so that it meets `SReqB` everywhere. Branch 1
needs no mask: the registered target `winq` never names a halted lane on the RTL run
(`winq_not_halted`: the scheduler never names a halted lane, and a plain timeout's pick has a
valid head, so the registered pick (b') -- an empty-head lane -- is never the lane halting).

* `maskB`, `sreqG` / `sreqR`, `portNextB_maskB`, `agreeY_maskB` -- the masked BufEng step agrees
  with the RTL program's step `stepB (P.haltP h)` for `y`;
* `agree_stepBPR6H`, `trajY_runBPR6M` -- `K6TrajP`'s lift with no `hnh`;
* `certT_maskB` -- the certificate on the RTL states is the certificate on the masked view (the
  charge is the same: `chargeB` reads the engine and the requester only);
* `halt_succP`, `halted_noWB`, `armed_not_halted`, `winq_not_halted`, `br1_haltP` -- the halt
  facts on the RTL run (from the scheduler premise `hwinH`, `hb`, and `hwd0`: no watchdog fire);
* `head_restartPM` ... `hhead_PEH` -- the head chain of `K6PlainEmptyP` with no `hnh`, plus the
  halted lane's case (`head_haltedP`: a plain timeout's pick has a valid head, nothing removes it);
* **`closeA_joint_rel_t_PSH`** -- the closure on the RTL run with NO `hnh` anywhere: timing by
  `closeA_joint_rel_t_PR4`, the head by `hhead_PEH`.
-/
namespace JLane

/-! ### The mask and the requester read by time -/

/-- **Halted lanes' buffers read as full at a scan** (BufEng's round robin then skips them, as the
RTL's `l_live` gate does). Off a scan the state is unchanged (a fetch in flight is not masked). -/
def maskB (h : Lane → Bool) (x : EngB) : EngB :=
  { x with buf := fun l => x.buf l || (h l && decide (x.e.pst = .scan)) }

theorem maskB_buf_of (h : Lane → Bool) (x : EngB) (l : Lane) (hl : h l = false) :
    (maskB h x).buf l = x.buf l := by
  show (x.buf l || (h l && decide (x.e.pst = .scan))) = x.buf l
  rw [hl]; simp

theorem maskB_held (h : Lane → Bool) (x : EngB) (y : Lane) (hy : h y = false) :
    (maskB h x).held y = x.held y := by
  unfold EngB.held
  rw [maskB_buf_of h x y hy]
  rfl

theorem maskB_wfY (h : Lane → Bool) (x : EngB) (y : Lane) (hy : h y = false) (hW : WfY y x) :
    WfY y (maskB h x) where
  disp := hW.disp
  fe := hW.fe
  fnb := fun hs => by
    show (x.buf x.e.pl || (h x.e.pl && decide (x.e.pst = .scan))) = false
    have hs' : x.e.pst ≠ .scan := hs
    rw [decide_eq_false hs', Bool.and_false, Bool.or_false]
    exact hW.fnb hs
  hf := hW.hf
  bh := fun hb => hW.bh (by rw [maskB_buf_of h x y hy] at hb; exact hb)

/-- The requester's contract, as a test on the state. -/
def sreqOK (P : Program) (x : EngB) (w : Lane) : Bool :=
  P.live w && x.e.headValid w && !x.buf w && !x.e.npf w (x.e.sel w) &&
    (!x.e.spareValid w || !x.e.npf w (!x.e.sel w))

/-- A requester guarded by its contract: it meets `SReqB` on every state. -/
def sreqG (P : Program) (f : EngB → Option Lane) : EngB → Option Lane := fun x =>
  match f x with
  | some w => if sreqOK P x w = true then some w else none
  | none => none

theorem sreqG_ok (P : Program) (f : EngB → Option Lane) : SReqB P (sreqG P f) := by
  intro x w h
  unfold sreqG at h
  cases hf : f x with
  | none => rw [hf] at h; cases h
  | some v =>
    rw [hf] at h
    dsimp only at h
    by_cases hc : sreqOK P x v = true
    · rw [if_pos hc] at h
      cases h
      unfold sreqOK at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      refine ⟨h1, h2, h3, h4, fun hs => ?_⟩
      rcases h5 with h5 | h5
      · rw [hs] at h5; cases h5
      · exact h5
    · rw [if_neg hc] at h; cases h

theorem sreqG_eq (P : Program) (f : EngB → Option Lane) (x : EngB)
    (h : ∀ w, f x = some w → sreqOK P x w = true) : sreqG P f x = f x := by
  unfold sreqG
  cases hf : f x with
  | none => rfl
  | some w => dsimp only; rw [if_pos (h w hf)]

/-- `SReqB`'s fields, plus the lane not masked, pass the guard on the masked state. -/
theorem sreqOK_maskB (P : Program) (sreq : EngB → Option Lane) (hok : SReqB P sreq)
    (h : Lane → Bool) (x : EngB) (w : Lane) (hs : sreq x = some w) (hw : h w = false) :
    sreqOK P (maskB h x) w = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hok x w hs
  unfold sreqOK
  rw [maskB_buf_of h x w hw]
  show (P.live w && x.e.headValid w && !x.buf w && !x.e.npf w (x.e.sel w) &&
    (!x.e.spareValid w || !x.e.npf w (!x.e.sel w))) = true
  rw [h1, h2, h3, h4]
  cases hsv : x.e.spareValid w
  · rfl
  · rw [h5 hsv]; rfl

/-! ### The masked step agrees with the RTL program's step -/

section
variable (P : Program) (usb : Option Lane)

/-- **The port with the halted lanes masked out is the RTL program's port** (`P.haltP h`), given
branch 1 agrees (no halted lane in the registered target with an empty head) and the requester
reads the same on both states. -/
theorem portNextB_maskB (sreq sreq2 : EngB → Option Lane) (h : Lane → Bool) (x : EngB)
    (hbr : br1 (P.haltP h) x.e = br1 P x.e) (hsq : sreq2 (maskB h x) = sreq x) :
    portNextB (P.haltP h) usb sreq x = portNextB P usb sreq2 (maskB h x) := by
  have hu : usbFirst (P.haltP h) usb x.e = usbFirst P usb x.e := by
    unfold usbFirst; rw [hbr]
  have hM : portNextM (P.haltP h) x = portNextM P (maskB h x) := by
    unfold portNextM
    show (match x.e.pst with
      | .scan =>
        match br1 (P.haltP h) x.e with
        | some w => (⟨.req, w, x.e.prr, true, x.e.sel w⟩ : Port)
        | none =>
          if ((P.haltP h).live x.e.prr && x.wantM x.e.prr) = true then
            ⟨.req, x.e.prr, x.e.prr, false, x.e.fetchSlot x.e.prr⟩
          else ⟨.scan, x.e.pl, nextLane x.e.prr, x.e.pbr1, x.e.pslot⟩
      | _ => portNext (P.haltP h) x.e) =
      (match x.e.pst with
      | .scan =>
        match br1 P x.e with
        | some w => (⟨.req, w, x.e.prr, true, x.e.sel w⟩ : Port)
        | none =>
          if (P.live x.e.prr && (maskB h x).wantM x.e.prr) = true then
            ⟨.req, x.e.prr, x.e.prr, false, x.e.fetchSlot x.e.prr⟩
          else ⟨.scan, x.e.pl, nextLane x.e.prr, x.e.pbr1, x.e.pslot⟩
      | _ => portNext P x.e)
    cases hp : x.e.pst with
    | scan =>
      simp only
      rw [hbr]
      cases hb : br1 P x.e with
      | some w => rfl
      | none =>
        have hc : ((P.haltP h).live x.e.prr && x.wantM x.e.prr) =
            (P.live x.e.prr && (maskB h x).wantM x.e.prr) := by
          show (P.live x.e.prr && !h x.e.prr && (x.e.wantFetch x.e.prr && !x.buf x.e.prr)) =
            (P.live x.e.prr && (x.e.wantFetch x.e.prr &&
              !(x.buf x.e.prr || (h x.e.prr && decide (x.e.pst = .scan)))))
          rw [hp]
          cases P.live x.e.prr <;> cases h x.e.prr <;> cases x.e.wantFetch x.e.prr <;>
            cases x.buf x.e.prr <;> rfl
        simp only
        rw [hc]
    | req => simp only [portNext, hp]
    | wait => simp only [portNext, hp]
    | cap => simp only [portNext, hp]
  unfold portNextB
  show (match x.e.pst with
    | .scan =>
      if usbFirst (P.haltP h) usb x.e = true then portNextM (P.haltP h) x
      else
        match sreq x with
        | some w => (⟨.req, w, x.e.prr, true, x.e.fetchSlot w⟩ : Port)
        | none   => portNextM (P.haltP h) x
    | _ => portNext (P.haltP h) x.e) =
    (match x.e.pst with
    | .scan =>
      if usbFirst P usb x.e = true then portNextM P (maskB h x)
      else
        match sreq2 (maskB h x) with
        | some w => (⟨.req, w, x.e.prr, true, x.e.fetchSlot w⟩ : Port)
        | none   => portNextM P (maskB h x)
    | _ => portNext P x.e)
  rw [hu, hsq, hM]
  cases hp : x.e.pst with
  | scan => rfl
  | req => simp only [portNext, hp]
  | wait => simp only [portNext, hp]
  | cap => simp only [portNext, hp]

/-- `AgreeY` is transitive. -/
theorem agreeY_trans (y : Lane) {a b c : EngB} (h1 : AgreeY y a b) (h2 : AgreeY y b c) :
    AgreeY y a c := by
  obtain ⟨⟨p1, p2, p3, p4, p5⟩, n1, s1, c1, t1, l1, a1, f1, b1⟩ := h1
  obtain ⟨⟨q1, q2, q3, q4, q5⟩, n2, s2, c2, t2, l2, a2, f2, b2⟩ := h2
  exact ⟨⟨p1.trans q1, p2.trans q2, p3.trans q3, p4.trans q4,
      fun hy => (p5 hy).trans (q5 (p2 ▸ hy))⟩,
    n1.trans n2, s1.trans s2, c1.trans c2, t1.trans t2, l1.trans l2,
    fun s => (a1 s).trans (a2 s), fun s => (f1 s).trans (f2 s), b1.trans b2⟩

/-- A mask that spares `y` does not move `AgreeY`'s reading of `y`. -/
theorem agreeY_maskB_left (y : Lane) (h : Lane → Bool) (hy : h y = false) {a b : EngB}
    (hab : AgreeY y a b) : AgreeY y (maskB h a) b := by
  obtain ⟨hp, n1, s1, c1, t1, l1, a1, f1, b1⟩ := hab
  exact ⟨hp, n1, s1, c1, t1, l1, a1, f1, by rw [maskB_buf_of h a y hy]; exact b1⟩

/-- **The masked BufEng step agrees, for `y`, with the RTL program's step.** -/
theorem agreeY_maskB (win : Engine → Option Lane) (sreq sreq2 : EngB → Option Lane)
    (h : Lane → Bool) (x : EngB) (y : Lane) (hy : h y = false)
    (hbr : br1 (P.haltP h) x.e = br1 P x.e) (hsq : sreq2 (maskB h x) = sreq x) :
    AgreeY y (stepB (P.haltP h) win usb sreq x) (stepB P win usb sreq2 (maskB h x)) := by
  have hp := portNextB_maskB P usb sreq sreq2 h x hbr hsq
  have hb : (maskB h x).buf y = x.buf y := maskB_buf_of h x y hy
  refine ⟨⟨?_, ?_, ?_, ?_, fun _ => ?_⟩, rfl, rfl, rfl, rfl, rfl, fun s => ?_, fun s => ?_, ?_⟩
  · show (portNextB (P.haltP h) usb sreq x).pst = (portNextB P usb sreq2 (maskB h x)).pst
    rw [hp]
  · show (portNextB (P.haltP h) usb sreq x).pl = (portNextB P usb sreq2 (maskB h x)).pl
    rw [hp]
  · show (portNextB (P.haltP h) usb sreq x).prr = (portNextB P usb sreq2 (maskB h x)).prr
    rw [hp]
  · show (portNextB (P.haltP h) usb sreq x).pbr1 = (portNextB P usb sreq2 (maskB h x)).pbr1
    rw [hp]
  · show (portNextB (P.haltP h) usb sreq x).pslot = (portNextB P usb sreq2 (maskB h x)).pslot
    rw [hp]
  · show actvB (P.haltP h) x y s = actvB P (maskB h x) y s
    unfold actvB loadTo
    rw [hb]
    rfl
  · show npfB (P.haltP h) x y s = npfB P (maskB h x) y s
    unfold npfB loadTo
    rw [hb]
    rfl
  · show bufB x y = bufB (maskB h x) y
    unfold bufB
    rw [hb]
    rfl

end

/-! ### The RTL step for `y` with lanes halting -/

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)

/-- **`K6TrajP.agree_stepBPR6W` with lanes halting**: the RTL step agrees, for a quiet `y`, with
BufEng's step under the RTL's program `P.haltP halt` and the RTL's dispatcher mask. -/
theorem agree_stepBPR6H (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)
    (y : Lane)
    (hfl : B.ends win y = false)
    (hkc : ¬(B.A.X.kc = true ∧ B.A.X.x.e.pl = y))
    (hcap : B.A.X.x.e.pst = .cap → B.A.X.x.e.pl = y → B.A.X.pedge = true → B.A.X.pkill = false →
      B.A.X.tgtHead = false)
    (hiss : pet = true → B.A.X.x.e.pst = .scan →
      (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pst ≠ .scan → (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pl = y →
      (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pslot = !B.A.X.x.e.sel y)
    (hnw : ftw y = false)
    (hbh : B.A.X.x.buf y = true → B.A.X.x.e.headValid y = true) :
    AgreeY y (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x
      (stepB (P.haltP B.halt) (winA win B.mask) usb sreq B.A.X.base) := by
  obtain ⟨hp, ht, hf, _⟩ := noendP B win y hfl
  have hX : (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X
      = EngBK.rebase B.pe6 B.A.X.x.e.now B.off (EngBK.keepTs (B.tmo win) B.A.X
          (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k
            B.A.X)) := rfl
  rw [hX]
  obtain ⟨hcR, hcS, hlR, hlS, htH⟩ := rule1_quiet_yW B.A.X y hcap hbh
  have hbh' : B.A.X.base.buf y = true → B.A.X.base.e.headValid y = true := by
    rw [base_buf, base_e]; exact hbh
  have hLd : ∀ s, loadToR B.A.X.base y s = loadTo B.A.X.base y s :=
    loadToR_eq B.A.X.base y hbh'
  have hnr : ¬(B.A.X.kc && decide (y = B.A.X.base.e.pl)) = true := by
    rw [base_e]
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact hkc ⟨h.1, h.2.symm⟩
  have hnwK : nwK ftw B.A.X y = false := by simp [nwK, hnw]
  unfold AgreeY
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpl
    have hpl' : (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pl = y := hpl
    show (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.e.pslot
      = (portNextB (P.haltP B.halt) usb sreq B.A.X.base).pslot
    rw [z_pslot]
    by_cases hc : (decide (B.A.X.x.e.pst = .scan) &&
        !decide ((portNextB (P.haltP B.halt) usb sreq B.A.X.base).pst = .scan) && pet) = true
    · rw [if_pos hc, hpl']
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        at hc
      exact (hiss hc.2 hc.1.1 hc.1.2 hpl').symm
    · rw [if_neg hc]
  · show (if B.pe6 y = true then B.A.X.x.e.now + B.off y
        else if B.tmo win y = true then B.A.X.x.e.ts y
        else if B.fl win y = true then B.A.X.base.e.now
        else (step (P.haltP B.halt) (winA win B.mask) B.A.X.base.e).ts y)
      = (step (P.haltP B.halt) (winA win B.mask) B.A.X.base.e).ts y
    rw [hp, ht, hf]
    rfl
  · show (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.e.sel y
      = selNext (P.haltP B.halt) B.A.X.base.e y
    rw [z_sel, hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold selR
    rw [hnwK]
    rfl
  · intro s
    show (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.e.actv y s
      = actvB (P.haltP B.halt) B.A.X.base y s
    rw [z_actv, hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hkc' : ¬(B.A.X.kc && decide (y = B.A.X.base.e.pl) && capTo B.A.X.base y s) = true := by
      intro h
      simp only [Bool.and_eq_true] at h
      exact hnr (by simp [h.1.1, h.1.2])
    rw [if_neg hkc']
    have hf6 : B.A.X.fill6 y s = (capTo B.A.X.base y s || loadTo B.A.X.base y s) := by
      unfold EngBK.fill6
      rw [hcR, hcS, hlR, hlS, hLd]
      simp
    rw [hf6]
    unfold actvB
    rfl
  · intro s
    show (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.e.npf y s
      = npfB (P.haltP B.halt) B.A.X.base y s
    rw [z_npf, hcR, hcS, hlR, hlS, hLd]
    unfold npfB
    simp
  · show (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.buf y
      = bufB B.A.X.base y
    rw [z_buf, hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_neg hnr]
    have htB : (decide (y = B.A.X.x.e.pl) && B.A.X.tcB) = false := by
      have h := tc_y_false B.A.X y hcap
      cases h1 : decide (y = B.A.X.x.e.pl)
      · rfl
      · rw [h1] at h
        cases h2 : B.A.X.tcB
        · rfl
        · rw [h2] at h; simp at h
    rw [htB, htH, hLd, hLd]
    have hl : (loadTo B.A.X.base y true || loadTo B.A.X.base y false)
        = (B.A.X.base.buf y && !B.A.X.base.e.spareValid y) := by
      unfold loadTo Engine.spareValid
      cases hb : B.A.X.base.buf y <;> cases hs : B.A.X.base.e.sel y <;>
        cases h1 : B.A.X.base.e.actv y true <;> cases h0 : B.A.X.base.e.actv y false <;>
          simp [h0, h1]
    rw [hl]
    unfold bufB
    simp


/-- The registered branch-1 target after an RTL cycle is `winqNext` of the RTL's call. -/
theorem stP_winq (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP) :
    (stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wd ftw pet k B).A.X.x.e.winq =
      winqNext (P.haltP B.halt) (winA win B.mask) B.A.X.base.e := rfl

end

section run
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)
  (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)

local notation "𝓟" j:max =>
  runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B0

/-- The halt latch over an RTL cycle: kept, or set by a plain timeout or a watchdog fire. -/
theorem halt_succP (n : Nat) (l : Lane) :
    (𝓟 (n + 1)).halt l = ((𝓟 n).halt l || (𝓟 n).ph win l || wdt (𝓟 n).A.X.x.e.now l) := by
  rw [runBPR6_succ]; rfl

theorem halt_monoP (l : Lane) (a : Nat) : ∀ i, (𝓟 a).halt l = true → (𝓟 (a + i)).halt l = true
  | 0, h => h
  | i + 1, h => by
    rw [show a + (i + 1) = a + i + 1 by omega, halt_succP, halt_monoP l a i h]
    rfl

/-- A lane not halted at `b` was not halted at any `a ≤ b`. -/
theorem not_halted_before (l : Lane) (a b : Nat) (hab : a ≤ b) (h : (𝓟 b).halt l = false) :
    (𝓟 a).halt l = false := by
  cases ha : (𝓟 a).halt l
  · rfl
  · have := halt_monoP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 l a
      (b - a) ha
    rw [show a + (b - a) = b by omega, h] at this
    cases this

/-- No plain-timeout halt for an unarmed lane. -/
theorem ph_of_unarmed (B : EngBP) (l : Lane) (ha : B.A.armed l = false) : B.ph win l = false := by
  unfold EngBP.ph EngBP.tmo EngBA.tmo
  rw [ha]
  rfl

/-- **A halted lane never writes back** (no watchdog fire): a writeback needs a decision two
cycles before, which names an unmasked -- unhalted, unarmed -- lane; an unarmed lane cannot time
out in those two cycles. -/
theorem halted_noWB (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false)
    (h0 : (𝓟 0).A.X.x.e.st = .idle) (y : Lane) (n : Nat) (hw : IsWB y (𝓟 n).A.X.x.e) :
    (𝓟 n).halt y = false := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  obtain ⟨D, rfl, hdec⟩ := runP_wb_back2 P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun
    y (fun h => h.1 h0) n hw
  have hm := mask_false _ y (winA_unarmed win _ _ y hdec.2.1)
  have hidle : (𝓟 D).A.X.x.e.st = .idle := hdec.1
  have hh1 : (𝓟 (D + 1)).halt y = false := by
    rw [halt_succP, hm.2, ph_of_unarmed win _ y hm.1, hwd0]; rfl
  have hma : (𝓟 D).A.arms P isArm y = false := by
    unfold EngBA.arms; rw [hidle]; rfl
  have hmp : (𝓟 D).parks isPark y = false := by
    unfold EngBP.parks; rw [hidle]; rfl
  have ha1 := runP_armed_succ_false P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y D
    hm.1 hma hmp
  rw [show D + 2 = D + 1 + 1 from rfl, halt_succP, hh1, ph_of_unarmed win _ y ha1, hwd0]
  rfl

/-- **An armed lane is not halted** (no watchdog fire, nothing halted at 0): a halt disarms, and a
halted lane never writes back, so never re-arms. -/
theorem armed_not_halted (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false)
    (h0 : (𝓟 0).A.X.x.e.st = .idle) (h0h : ∀ l, (𝓟 0).halt l = false) :
    ∀ n l, (𝓟 n).A.armed l = true → (𝓟 n).halt l = false
  | 0, l, _ => h0h l
  | n + 1, l, ha => by
    have ha' : (if ((𝓟 n).ends win l || wdt (𝓟 n).A.X.x.e.now l) = true then false
        else if ((𝓟 n).A.arms P isArm l || (𝓟 n).parks isPark l) = true then true
        else (𝓟 n).A.armed l) = true := by
      rw [runBPR6_succ] at ha; exact ha
    rw [hwd0, Bool.or_false] at ha'
    cases he : (𝓟 n).ends win l with
    | true => rw [he] at ha'; simp at ha'
    | false =>
      rw [he] at ha'
      simp only [Bool.false_eq_true, ↓reduceIte] at ha'
      have hph : (𝓟 n).ph win l = false := by
        unfold EngBP.ends at he
        simp only [Bool.or_eq_false_iff] at he
        unfold EngBP.ph; rw [he.2]; rfl
      rw [halt_succP, hph, hwd0]
      simp only [Bool.or_false]
      by_cases hm : ((𝓟 n).A.arms P isArm l || (𝓟 n).parks isPark l) = true
      · have hwb : IsWB l (𝓟 n).A.X.x.e := by
          simp only [Bool.or_eq_true] at hm
          rcases hm with hm | hm
          · unfold EngBA.arms at hm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
            exact ⟨hm.1.1.1, hm.1.1.2.symm⟩
          · unfold EngBP.parks at hm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
            exact ⟨hm.1.1, hm.1.2.symm⟩
        exact halted_noWB P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwd0
          h0 l n hwb
      · rw [if_neg hm] at ha'
        exact armed_not_halted hwd0 h0 h0h n l ha'

/-- **The registered branch-1 target never names a halted lane** on the RTL run: the shipped rule
registers the dispatch winner (unmasked: neither armed nor halted, so it cannot time out); the
pick (b′) registers a live lane with an EMPTY head, while a plain timeout's pick has a VALID head
(`hb`, the scheduler names only valid heads) -- so the pick is never the lane halting. -/
theorem winq_not_halted (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false) (hb : BPrimeWin win)
    (h0h : ∀ l, (𝓟 0).halt l = false) :
    ∀ n w, (𝓟 n).A.X.x.e.winq = some w → (𝓟 n).halt w = false
  | 0, w, _ => h0h w
  | n + 1, w, hq => by
    have hwq : (𝓟 (n + 1)).A.X.x.e.winq =
        winqNext (P.haltP (𝓟 n).halt) (winA win (𝓟 n).mask) (𝓟 n).A.X.base.e := by
      rw [runBPR6_succ]; rfl
    rw [hwq] at hq
    rw [halt_succP, hwd0, Bool.or_false]
    unfold winqNext at hq
    cases hp : P.pick with
    | none =>
      have hq' : winA win (𝓟 n).mask (𝓟 n).A.X.base.e = some w := by
        have : (P.haltP (𝓟 n).halt).pick = P.pick := rfl
        rw [this, hp] at hq; exact hq
      have hm := mask_false _ w (winA_unarmed win _ _ w hq')
      rw [hm.2, ph_of_unarmed win _ w hm.1]; rfl
    | some f =>
      have hq' : pfPick (P.haltP (𝓟 n).halt) f (𝓟 n).A.X.base.e = some w := by
        have : (P.haltP (𝓟 n).halt).pick = P.pick := rfl
        rw [this, hp] at hq; exact hq
      unfold pfPick at hq'
      cases hf : f (𝓟 n).A.X.base.e with
      | none => rw [hf] at hq'; cases hq'
      | some v =>
        rw [hf] at hq'
        dsimp only at hq'
        by_cases hc : ((P.haltP (𝓟 n).halt).live v && decide ((𝓟 n).A.X.base.e.ts v ≤
            (𝓟 n).A.X.base.e.now) && !(𝓟 n).A.X.base.e.headValid v) = true
        · rw [if_pos hc] at hq'
          cases hq'
          have hc' : (P.live w && !(𝓟 n).halt w && decide ((𝓟 n).A.X.base.e.ts w ≤
              (𝓟 n).A.X.base.e.now) && !(𝓟 n).A.X.base.e.headValid w) = true := hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc'
          have hph : (𝓟 n).ph win w = false := by
            cases hph : (𝓟 n).ph win w
            · rfl
            · exfalso
              unfold EngBP.ph EngBP.tmo EngBA.tmo at hph
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hph
              have hv := hb _ w hph.1.1.1.2
              rw [base_e] at hc'
              rw [hc'.2] at hv
              cases hv
          rw [hc'.1.1.2, hph]; rfl
        · rw [if_neg hc] at hq'; cases hq'

/-- Branch 1 of the RTL's program is branch 1 of `P` on the RTL run. -/
theorem br1_haltP (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false) (hb : BPrimeWin win)
    (h0h : ∀ l, (𝓟 0).halt l = false) (n : Nat) :
    br1 (P.haltP (𝓟 n).halt) (𝓟 n).A.X.x.e = br1 P (𝓟 n).A.X.x.e := by
  unfold br1
  cases hq : (𝓟 n).A.X.x.e.winq with
  | none => rfl
  | some w =>
    have h := winq_not_halted P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
      hwd0 hb h0h n w hq
    show (if (P.live w && !(𝓟 n).halt w && !(𝓟 n).A.X.x.e.headValid w) = true then some w
      else none) = (if (P.live w && !(𝓟 n).A.X.x.e.headValid w) = true then some w else none)
    rw [h, Bool.not_false, Bool.and_true]

end run

/-! ### Counts and charges read through the mask -/

theorem chargeB_congr (P : Program) (usb : Option Lane) (s1 s2 : EngB → Option Lane) (y : Lane)
    (x1 x2 : EngB) (he : x2.e = x1.e) (hs : s2 x2 = s1 x1) :
    chargeB P usb s2 y x2 = chargeB P usb s1 y x1 := by
  unfold chargeB
  rw [he, hs]

theorem chargeSumT_congr (P : Program) (usb : Option Lane) (s1 s2 : EngB → Option Lane) (y : Lane)
    (τ1 τ2 : Nat → EngB) : ∀ (m a : Nat),
    (∀ i, a ≤ i → i < a + m → chargeB P usb s2 y (τ2 i) = chargeB P usb s1 y (τ1 i)) →
    chargeSumT P usb s2 y τ2 a m = chargeSumT P usb s1 y τ1 a m
  | 0, _, _ => rfl
  | m + 1, a, h => by
    show chargeB P usb s2 y (τ2 a) + chargeSumT P usb s2 y τ2 (a + 1) m =
      chargeB P usb s1 y (τ1 a) + chargeSumT P usb s1 y τ1 (a + 1) m
    rw [h a (Nat.le_refl a) (by omega),
      chargeSumT_congr P usb s1 s2 y τ1 τ2 m (a + 1) (fun i h1 h2 => h i (by omega) (by omega))]

theorem cntT_congr (Q : EngB → Prop) [DecidablePred Q] (τ1 τ2 : Nat → EngB)
    (h : ∀ i, Q (τ2 i) ↔ Q (τ1 i)) : ∀ n, cntT τ2 Q n = cntT τ1 Q n
  | 0 => rfl
  | n + 1 => by
    rw [cntT_succ, cntT_succ, cntT_congr Q τ1 τ2 h n]
    by_cases hq : Q (τ1 n)
    · rw [if_pos hq, if_pos ((h n).mpr hq)]
    · rw [if_neg hq, if_neg (fun h2 => hq ((h n).mp h2))]

/-- **The certificate read through a view** with the same engines, the same buffer of `y` and the
same charges: `CertT` carries over (every field reads `y`'s engine fields, `y`'s word count and the
charge). -/
theorem certT_congr {P : Program} {win : Engine → Option Lane} {usb : Option Lane}
    {s1 s2 : EngB → Option Lane} {y : Lane} {τ1 τ2 : Nat → EngB} {T B : Nat} {Rr Z L : Nat → Nat}
    (he : ∀ n, (τ2 n).e = (τ1 n).e) (hb : (τ2 0).buf y = (τ1 0).buf y)
    (hc : ∀ i, i < T → chargeB P usb s2 y (τ2 i) = chargeB P usb s1 y (τ1 i))
    (hC : CertT P win usb s1 y τ1 T B Rr Z L) : CertT P win usb s2 y τ2 T B Rr Z L := by
  have hcnt : ∀ n, cntT τ2 (fun z => IsRet P y z.e) n = cntT τ1 (fun z => IsRet P y z.e) n :=
    cntT_congr (fun z => IsRet P y z.e) τ1 τ2 (fun i => by
      show IsRet P y (τ2 i).e ↔ IsRet P y (τ1 i).e
      rw [he i])
  have hheld : (τ2 0).held y = (τ1 0).held y := by
    unfold EngB.held; rw [he 0, hb]
  have hcons : ∀ x x2, ConsecT P y τ2 x x2 → ConsecT P y τ1 x x2 := by
    intro x x2 hc'
    obtain ⟨h1, h2, h3, h4⟩ := hc'
    rw [he] at h2 h3
    rw [hcnt, hcnt] at h4
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨fun x hx hr => ?_, fun a m ham hm => ?_, fun x hx hr => ?_, fun x hx hr hn => ?_,
    fun x x2 hx hc' => ?_, fun w0 hw hr hc' hh => ?_, fun x hx hr hn => ?_, fun x x2 hx hc' => ?_,
    fun w0 hw hr hc' hh => ?_, fun x hx hr hc' => ?_⟩
  · rw [he x] at hr ⊢; exact hC.hR x hx hr
  · rw [chargeSumT_congr P usb s1 s2 y τ1 τ2 m a (fun i _ h2 => hc i (by omega))]
    exact hC.hB a m ham hm
  · exact hC.hZ0 x hx (by rw [he x] at hr; exact hr)
  · exact hC.hZF x hx (by rw [he x] at hr; exact hr) (by unfold NpfAt at hn ⊢; rw [he x] at hn; exact hn)
  · have h := hC.hZC x x2 hx (hcons x x2 hc')
    unfold rdT at h ⊢
    rw [he x, he x2]; exact h
  · have h := hC.hZS0 w0 hw (by rw [he w0] at hr; exact hr) (by rw [hcnt] at hc'; exact hc')
      (by rw [hheld] at hh; exact hh)
    rw [he 0, he w0]; exact h
  · have h := hC.hHD x hx (by rw [he x] at hr; exact hr) (by unfold NpfAt at hn ⊢; rw [he x] at hn; exact hn)
    unfold gpT at h ⊢
    rw [he x]; exact h
  · have h := hC.hHN x x2 hx (hcons x x2 hc')
    unfold rdT gpT at h ⊢
    rw [he x, he x2]; exact h
  · have h := hC.hHS0 w0 hw (by rw [he w0] at hr; exact hr) (by rw [hcnt] at hc'; exact hc')
      (by rw [hheld] at hh; exact hh)
    unfold gpT at h ⊢
    rw [he 0, he w0]; exact h
  · have h := hC.hlate x hx (by rw [he x] at hr; exact hr) (by rw [hcnt, hcnt] at hc'; exact hc')
    rw [he T]; exact h

/-- The slot requester read by time on a run `R` (as `winS6` reads the scheduler), guarded. -/
def sreqR (P : Program) (sreq : EngB → Option Lane) (R : Nat → EngBP) : EngB → Option Lane :=
  sreqG P (fun x => sreq (R (x.e.now - (R 0).A.X.x.e.now)).A.X.base)

theorem sreqR_ok (P : Program) (sreq : EngB → Option Lane) (R : Nat → EngBP) :
    SReqB P (sreqR P sreq R) := sreqG_ok P _

section run
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)
  (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)

local notation "𝓟" j:max =>
  runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B0

/-- On the masked view of the run's cycle `m`, the time-read requester is the RTL's requester
(it never names a halted lane: `hsqH`, the RTL's `sq_ok ... && l_live[gi]`). -/
theorem sreqR_maskB (hok : SReqB P sreq)
    (hsqH : ∀ n w, sreq (𝓟 n).A.X.base = some w → (𝓟 n).halt w = false) (m : Nat) :
    sreqR P sreq (fun n => 𝓟 n) (maskB (𝓟 m).halt (𝓟 m).A.X.base) = sreq (𝓟 m).A.X.base := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  have hnow := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun m
  have hidx : (maskB (𝓟 m).halt (𝓟 m).A.X.base).e.now - (𝓟 0).A.X.x.e.now = m := by
    show (𝓟 m).A.X.base.e.now - _ = _
    rw [base_e]
    simp only at hnow
    omega
  show sreqG P (fun x : EngB => sreq (𝓟 (x.e.now - (𝓟 0).A.X.x.e.now)).A.X.base)
    (maskB (𝓟 m).halt (𝓟 m).A.X.base) = _
  rw [sreqG_eq P _ _ (fun w hw => by
    have hw' : sreq (𝓟 m).A.X.base = some w := by
      have h := hw
      simp only [hidx] at h
      exact h
    exact sreqOK_maskB P sreq hok _ _ w hw' (hsqH m w hw'))]
  show sreq (𝓟 ((maskB (𝓟 m).halt (𝓟 m).A.X.base).e.now - (𝓟 0).A.X.x.e.now)).A.X.base = _
  rw [hidx]

/-- **A stretch of the RTL-side run, read through the mask, is a trajectory for `y`** -- with
lanes halting (`K6TrajP.trajY_runBPR6W` without `hnh`): `y` not halted on the stretch, the
scheduler and the requester never naming a halted lane, no watchdog fire. -/
theorem trajY_runBPR6M (hok : SReqB P sreq) (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false)
    (hb : BPrimeWin win) (h0h : ∀ l, (𝓟 0).halt l = false)
    (hwinH : ∀ n l, (𝓟 n).halt l = true → win (𝓟 n).A.X.x.e ≠ some l)
    (hsqH : ∀ n w, sreq (𝓟 n).A.X.base = some w → (𝓟 n).halt w = false)
    (y : Lane) (s T : Nat) (hyh : ∀ n, n ≤ T → (𝓟 (s + n)).halt y = false)
    (hq : ∀ n, n < T →
      (𝓟 (s + n)).ends win y = false ∧
      ¬((𝓟 (s + n)).A.X.kc = true ∧ (𝓟 (s + n)).A.X.x.e.pl = y) ∧
      ((𝓟 (s + n)).A.X.x.e.pst = .cap → (𝓟 (s + n)).A.X.x.e.pl = y →
        (𝓟 (s + n)).A.X.pedge = true → (𝓟 (s + n)).A.X.pkill = false →
        (𝓟 (s + n)).A.X.tgtHead = false) ∧
      (pett (𝓟 (s + n)).A.X.x.e.now = true → (𝓟 (s + n)).A.X.x.e.pst = .scan →
        (portNextB (P.haltP (𝓟 (s + n)).halt) usb sreq (𝓟 (s + n)).A.X.base).pst ≠ .scan →
        (portNextB (P.haltP (𝓟 (s + n)).halt) usb sreq (𝓟 (s + n)).A.X.base).pl = y →
        (portNextB (P.haltP (𝓟 (s + n)).halt) usb sreq (𝓟 (s + n)).A.X.base).pslot =
          !(𝓟 (s + n)).A.X.x.e.sel y) ∧
      ftwt (𝓟 (s + n)).A.X.x.e.now y = false ∧
      ((𝓟 (s + n)).A.X.x.buf y = true → (𝓟 (s + n)).A.X.x.e.headValid y = true)) :
    TrajY P (winS6 win (fun n => (𝓟 n).A)) usb (sreqR P sreq (fun n => 𝓟 n)) y
      (fun n => maskB (𝓟 (s + n)).halt (𝓟 (s + n)).A.X.base) T := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  intro n hn
  obtain ⟨hfl, hkc, hcap, hiss, hnw, hbh⟩ := hq n hn
  have hnow := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun (s + n)
  have h1 := agree_base y _ _ (agree_stepBPR6H P win usb sreq isArm edge isFT offW ntW isPark hdW
    (wdt (𝓟 (s + n)).A.X.x.e.now) (ftwt (𝓟 (s + n)).A.X.x.e.now) (pett (𝓟 (s + n)).A.X.x.e.now)
    (kt (𝓟 (s + n)).A.X.x.e.now) (𝓟 (s + n)) y hfl hkc hcap hiss hnw hbh)
  have hw1 : winA win (𝓟 (s + n)).mask (𝓟 (s + n)).A.X.base.e =
      winS6 win (fun n => (𝓟 n).A) (𝓟 (s + n)).A.X.base.e := by
    rw [base_e, winA_mask_eq win (𝓟 (s + n)) (hwinH (s + n))]
    unfold winS6
    simp only at hnow
    rw [hnow]
    simp only [Nat.add_sub_cancel_left]
  rw [stepB_win_congr (P.haltP (𝓟 (s + n)).halt) usb sreq _ _ _ hw1] at h1
  have hbr : br1 (P.haltP (𝓟 (s + n)).halt) (𝓟 (s + n)).A.X.base.e =
      br1 P (𝓟 (s + n)).A.X.base.e := by
    rw [base_e]
    exact br1_haltP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwd0 hb
      h0h (s + n)
  have h2 := agreeY_maskB P usb (winS6 win (fun n => (𝓟 n).A)) sreq (sreqR P sreq (fun n => 𝓟 n))
    (𝓟 (s + n)).halt (𝓟 (s + n)).A.X.base y (hyh n (by omega)) hbr
    (sreqR_maskB P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hok hsqH
      (s + n))
  have hy1 := hyh (n + 1) (by omega)
  rw [show s + (n + 1) = s + n + 1 by omega] at hy1
  show AgreeY y (maskB (𝓟 (s + (n + 1))).halt (𝓟 (s + (n + 1))).A.X.base) _
  rw [show s + (n + 1) = s + n + 1 by omega]
  apply agreeY_maskB_left y _ hy1
  rw [runBPR6_succ P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt (s + n) B0]
  exact agreeY_trans y h1 h2

/-- **A restart anywhere, with lanes halting** (`K6HeadP.head_restartP` without `hnh`): the head
valid at `s`, `y` not halted on the stretch, the stretch's conditions and the certificate on the
RTL states give the head at `s + T`. -/
theorem head_restartPM (hok : SReqB P sreq) (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false)
    (hb : BPrimeWin win) (h0h : ∀ l, (𝓟 0).halt l = false)
    (hwinH : ∀ n l, (𝓟 n).halt l = true → win (𝓟 n).A.X.x.e ≠ some l)
    (hsqH : ∀ n w, sreq (𝓟 n).A.X.base = some w → (𝓟 n).halt w = false)
    (y : Lane) (hy : P.live y = true) (s T B : Nat) (Rr Z L : Nat → Nat)
    (hv : (𝓟 s).A.X.x.e.headValid y = true)
    (hyh : ∀ n, n ≤ T → (𝓟 (s + n)).halt y = false)
    (hq : ∀ n, n < T →
      (𝓟 (s + n)).ends win y = false ∧
      ¬((𝓟 (s + n)).A.X.kc = true ∧ (𝓟 (s + n)).A.X.x.e.pl = y) ∧
      ((𝓟 (s + n)).A.X.x.e.pst = .cap → (𝓟 (s + n)).A.X.x.e.pl = y →
        (𝓟 (s + n)).A.X.pedge = true → (𝓟 (s + n)).A.X.pkill = false →
        (𝓟 (s + n)).A.X.tgtHead = false) ∧
      (pett (𝓟 (s + n)).A.X.x.e.now = true → (𝓟 (s + n)).A.X.x.e.pst = .scan →
        (portNextB (P.haltP (𝓟 (s + n)).halt) usb sreq (𝓟 (s + n)).A.X.base).pst ≠ .scan →
        (portNextB (P.haltP (𝓟 (s + n)).halt) usb sreq (𝓟 (s + n)).A.X.base).pl = y →
        (portNextB (P.haltP (𝓟 (s + n)).halt) usb sreq (𝓟 (s + n)).A.X.base).pslot =
          !(𝓟 (s + n)).A.X.x.e.sel y) ∧
      ftwt (𝓟 (s + n)).A.X.x.e.now y = false ∧
      ((𝓟 (s + n)).A.X.x.buf y = true → (𝓟 (s + n)).A.X.x.e.headValid y = true))
    (hW : ∀ n, n ≤ T → Wf6 (𝓟 (s + n)).A.X)
    (hns : ∀ n, n ≤ T →
      ((𝓟 (s + n)).A.X.x.e.headValid y = false →
        (𝓟 (s + n)).A.X.sedge y (!(𝓟 (s + n)).A.X.x.e.sel y) = false) ∧
      ((𝓟 (s + n)).A.X.x.buf y = true → (𝓟 (s + n)).A.X.x.e.headValid y = true))
    (hC : CertT P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (s + n)).A.X.base)
      T B Rr Z L) :
    (𝓟 (s + T)).A.X.x.e.headValid y = true := by
  have hT := trajY_runBPR6M P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
    hok hwd0 hb h0h hwinH hsqH y s T hyh hq
  have hWf : ∀ n, n ≤ T → WfY y ((fun n => maskB (𝓟 (s + n)).halt (𝓟 (s + n)).A.X.base) n) :=
    fun n hn => maskB_wfY _ _ y (hyh n hn) (wfY_of_wf6 _ (hW n hn) y (hns n hn).1 (hns n hn).2)
  have hH : 1 ≤ ((fun n => maskB (𝓟 (s + n)).halt (𝓟 (s + n)).A.X.base) 0).held y := by
    show 1 ≤ (maskB (𝓟 (s + 0)).halt (𝓟 (s + 0)).A.X.base).held y
    rw [maskB_held _ _ y (hyh 0 (Nat.zero_le _))]
    apply held_pos_of_head
    rw [base_e]
    exact hv
  have hC' : CertT P (winS6 win (fun n => (𝓟 n).A)) usb (sreqR P sreq (fun n => 𝓟 n)) y
      (fun n => maskB (𝓟 (s + n)).halt (𝓟 (s + n)).A.X.base) T B Rr Z L :=
    certT_congr (τ1 := fun n => (𝓟 (s + n)).A.X.base) (fun n => rfl)
      (maskB_buf_of _ _ y (hyh 0 (Nat.zero_le _)))
      (fun i hi => chargeB_congr P usb sreq (sreqR P sreq (fun n => 𝓟 n)) y (𝓟 (s + i)).A.X.base
        (maskB (𝓟 (s + i)).halt (𝓟 (s + i)).A.X.base) rfl
        (sreqR_maskB P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hok hsqH
          (s + i))) hC
  have h := head_of_cert1 P _ usb _ (sreqR_ok P sreq (fun n => 𝓟 n)) y hy _ T B Rr Z L hT hWf hH hC'
  have e : (maskB (𝓟 (s + T)).halt (𝓟 (s + T)).A.X.base).e = (𝓟 (s + T)).A.X.x.e := base_e _
  rw [e] at h
  exact h

end run

section run
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)
  (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)

local notation "𝓟" j:max =>
  runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B0

/-- **`K6HeadP.head_stretch_certR` with lanes halting** (`y` not halted at `t`):
the head at the end of a certified stretch from a restart `s` (release-term certificate,
`head_wait_certR`'s form): the response bound at the stretch's retirements from the closure's
earlier writebacks (`IHw`), the lateness at its end from `y`'s release (`hlate`). -/
theorem head_stretch_certRM (hok : SReqB P sreq) (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false)
    (hb : BPrimeWin win) (h0h : ∀ l, (𝓟 0).halt l = false)
    (hwinH : ∀ n l, (𝓟 n).halt l = true → win (𝓟 n).A.X.x.e ≠ some l)
    (hsqH : ∀ n w, sreq (𝓟 n).A.X.base = some w → (𝓟 n).halt w = false)
    (y : Lane) (hy : P.live y = true) (lat Rr Zc : Nat → Nat) (Bc : Nat)
    (hlat : ∀ n, ¬IsRet P y (𝓟 n).A.X.base.e → (𝓟 n).A.hit y = false → lat (n + 1) = lat n)
    (s t : Nat) (hst : s ≤ t) (hv : (𝓟 s).A.X.x.e.headValid y = true)
    (hev : ∀ j, s ≤ j → j < t →
      (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false)
    (hS : StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y s (t - s))
    (hC : CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (s + n)).A.X.base)
      (t - s) Bc (fun n => Rr (s + n)) (fun n => Zc (s + n)) (fun n => lat (s + n + 1))
      (fun n => rbitA (𝓟 (s + n)).A y))
    (IHw : ∀ t', t' < t → IsWB y (𝓟 t').A.X.x.e →
      (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel y + Rr t' + 2)
    (hlate : (𝓟 t).A.X.rel y + lat t ≤ (𝓟 t).A.X.x.e.now) (hyt : (𝓟 t).halt y = false) :
    (𝓟 t).A.X.x.e.headValid y = true := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  have hlt : (𝓟 t).A.X.x.e.ts y + lat t ≤ (𝓟 t).A.X.x.e.now := by
    have := EngBK.ts_le_rel (𝓟 t).A.X y
    omega
  have hCT := hC.toCertT
    (fun x hx hret => by
      simp only [base_e] at hret ⊢
      have h := IHw (s + x) (by omega) (isWB_of_ret P y _ hret)
      rw [rel_eq] at h
      unfold rbitA
      omega)
    (fun x hx _ hc => by
      have hL := lam_const lat (s + x + 1) (t - s - (x + 1)) (fun j hj => hlat _ (by
          have hn := no_event_betweenT (fun n => (𝓟 (s + n)).A.X.base) (fun z => IsRet P y z.e)
            (x + 1) (t - s) (x + 1 + j) (by omega) (by omega) hc
          dsimp only at hn
          rwa [show s + (x + 1 + j) = s + x + 1 + j by omega] at hn)
        (hitP_of_ends _ win y (hev _ (by omega) (by omega)).1))
      rw [show s + x + 1 + (t - s - (x + 1)) = t by omega] at hL
      show (𝓟 (s + (t - s))).A.X.base.e.ts y + lat (s + x + 1) ≤ (𝓟 (s + (t - s))).A.X.base.e.now
      rw [base_e, show s + (t - s) = t by omega]
      omega)
  have h := head_restartPM P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hok hwd0 hb h0h hwinH hsqH y hy s (t - s) Bc _ _ _ hv
    (fun n hn => not_halted_before P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (s + n) t (by omega) hyt)
    (fun n hn => ⟨(hev (s + n) (by omega) (by omega)).1, (hS.1 n hn).1, (hS.1 n hn).2.1,
      (hS.1 n hn).2.2, (hev (s + n) (by omega) (by omega)).2, (hS.2.2 n (by omega)).2⟩)
    (fun n hn => hS.2.1 n hn) (fun n hn => hS.2.2 n hn) hCT
  simp only [show s + (t - s) = t by omega] at h
  exact h

/-- **`K6PlainEmptyP.plain_restart_atP` with lanes halting.** The restart at any `s ∈ [f + 1, t]` with the head valid at `s`, the stretch conditions
from `f + 1` and the certificate from `s`. -/
theorem plain_restart_atPM (hok : SReqB P sreq) (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false)
    (hb : BPrimeWin win) (h0h : ∀ l, (𝓟 0).halt l = false)
    (hwinH : ∀ n l, (𝓟 n).halt l = true → win (𝓟 n).A.X.x.e ≠ some l)
    (hsqH : ∀ n w, sreq (𝓟 n).A.X.base = some w → (𝓟 n).halt w = false) (y : Lane) (hy : P.live y = true) (lat Rr Zc : Nat → Nat) (Bc : Nat)
    (hlat : ∀ n, ¬IsRet P y (𝓟 n).A.X.base.e → (𝓟 n).A.hit y = false → lat (n + 1) = lat n)
    (f t s : Nat) (hfs : f + 1 ≤ s) (hst : s ≤ t) (hv : (𝓟 s).A.X.x.e.headValid y = true)
    (hev : ∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false)
    (hS : StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
      (t - (f + 1)))
    (hC : CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (s + n)).A.X.base)
        (t - s) Bc (fun n => Rr (s + n)) (fun n => Zc (s + n)) (fun n => lat (s + n + 1))
        (fun n => rbitA (𝓟 (s + n)).A y))
    (IHw : ∀ t', t' < t → IsWB y (𝓟 t').A.X.x.e →
      (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel y + Rr t' + 2)
    (hlate : (𝓟 t).A.X.rel y + lat t ≤ (𝓟 t).A.X.x.e.now) (hyt : (𝓟 t).halt y = false) :
    (𝓟 t).A.X.x.e.headValid y = true := by
  have hS' := stretchR_shift P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
    B0 y (f + 1) (t - (f + 1)) s hS hfs (by omega)
  rw [show f + 1 + (t - (f + 1)) - s = t - s by omega] at hS'
  exact head_stretch_certRM P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
    hok hwd0 hb h0h hwinH hsqH y hy lat Rr Zc Bc hlat s t hst hv (fun j h1 h2 => hev j (by omega) h2) hS' hC IHw hlate
    hyt

/-- **`K6PlainEmptyP.head_plain_emptyP` with lanes halting.** The head after a plain edge with an
empty head (case (B)). `y`'s plain edge at `f`, its
head empty at `f + 1`, no event of `y` on `(f, t)`, waiting and late at `t`: the head is valid at
`t`. The refill window (`hwin`, asked only when it fits before `t`) refills the head by
`f + 1 + 23 + B` (`pc1_headP`); before that `y` is not late (`hLe`: the edge word's lateness covers
the window from the edge, release `now f + rOff`); from the first valid cycle `s` the certificate
`hCe` restarts the stretch. -/
theorem head_plain_emptyPM (h0 : (𝓟 0).A.X.x.e.st = .idle)
    (hok : SReqB P sreq) (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false)
    (hb : BPrimeWin win) (h0h : ∀ l, (𝓟 0).halt l = false)
    (hwinH : ∀ n l, (𝓟 n).halt l = true → win (𝓟 n).A.X.x.e ≠ some l)
    (hsqH : ∀ n w, sreq (𝓟 n).A.X.base = some w → (𝓟 n).halt w = false) (y : Lane) (hy : P.live y = true) (lat Rr Zc : Nat → Nat) (Bc : Nat)
    (hlat : ∀ n, ¬IsRet P y (𝓟 n).A.X.base.e → (𝓟 n).A.hit y = false → lat (n + 1) = lat n)
    (f t : Nat) (hft : f + 1 ≤ t) (hpe : (𝓟 f).pe y = true)
    (he1 : (𝓟 (f + 1)).A.X.x.e.headValid y = false)
    (hev : ∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false)
    (hS : StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
      (t - (f + 1)))
    (hwin : f + 1 + (23 + Bc) ≤ t →
      RefillWinP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1) Bc)
    (hLe : 24 + Bc ≤ (𝓟 f).rOff y + lat (f + 1))
    (hCe : ∀ s, f + 1 < s → s ≤ t → s ≤ f + 1 + (23 + Bc) →
      (∀ j, f + 1 ≤ j → j < s → (𝓟 j).A.X.x.e.headValid y = false) →
      (𝓟 s).A.X.x.e.headValid y = true →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (s + n)).A.X.base)
        (t - s) Bc (fun n => Rr (s + n)) (fun n => Zc (s + n)) (fun n => lat (s + n + 1))
        (fun n => rbitA (𝓟 (s + n)).A y))
    (IHw : ∀ t', t' < t → IsWB y (𝓟 t').A.X.x.e →
      (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel y + Rr t' + 2)
    (hlate : (𝓟 t).A.X.rel y + lat t ≤ (𝓟 t).A.X.x.e.now) (hyt : (𝓟 t).halt y = false) :
    (𝓟 t).A.X.x.e.headValid y = true := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  -- the refill: when the window fits before `t`, the head is valid inside it
  have hfill : f + 1 + (23 + Bc) ≤ t →
      ∃ c, c ≤ 23 + Bc ∧ (𝓟 (f + 1 + c)).A.X.x.e.headValid y = true := fun hfit =>
    plain_refillP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y hy
      Bc f t he1 hev hS (hwin hfit) hfit
      (fun j hj => not_halted_before P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y j t (by omega) hyt)
  rcases bounded_dec (fun c => (𝓟 (f + 1 + c)).A.X.x.e.headValid y = true) (t - (f + 1)) with
    hx | hE
  · -- the first valid cycle `s = f + 1 + c0`: restart there
    obtain ⟨c0, hc0, hv0, hmin⟩ := bounded_least
      (fun c => (𝓟 (f + 1 + c)).A.X.x.e.headValid y = true) (t - (f + 1)) hx
    have hc0p : 0 < c0 := Nat.pos_of_ne_zero (fun h => by
      rw [h, Nat.add_zero, he1] at hv0; cases hv0)
    have hemp : ∀ j, f + 1 ≤ j → j < f + 1 + c0 → (𝓟 j).A.X.x.e.headValid y = false :=
      before_first_false (fun n => (𝓟 n).A.X.x.e.headValid y) (f + 1) c0 hmin
    have hcb : f + 1 + c0 ≤ f + 1 + (23 + Bc) :=
      first_le_fill (fun n => (𝓟 n).A.X.x.e.headValid y) (f + 1) t (23 + Bc) c0 hc0 hmin hfill
    have hst : f + 1 + c0 ≤ t :=
      Nat.le_trans (Nat.add_le_add_left hc0 _) (Nat.le_of_eq (Nat.add_sub_of_le hft))
    exact plain_restart_atPM P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
      hok hwd0 hb h0h hwinH hsqH y hy lat Rr Zc Bc hlat f t (f + 1 + c0) (Nat.le_add_right _ _)
      hst hv0 hev hS (hCe (f + 1 + c0) (Nat.lt_add_of_pos_right hc0p) hst hcb hemp hv0)
      IHw hlate hyt
  · exact (plain_empty_noneP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
      h0 y lat Bc hlat f t hft hpe hev hfill hLe hE hlate).elim


/-- **A halted lane's head is valid** (no watchdog fire, nothing halted at 0): it halted at a plain
timeout's pick, which the scheduler made with the head valid (`hb`); a halted lane is never flushed
(disarmed: no end) and never retires (never written back), so the head stays (`head_stayP`). -/
theorem head_haltedP (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false) (hb : BPrimeWin win)
    (h0h : ∀ l, (𝓟 0).halt l = false) (h0 : (𝓟 0).A.X.x.e.st = .idle) (y : Lane) :
    ∀ t, (𝓟 t).halt y = true → (𝓟 t).A.X.x.e.headValid y = true
  | 0, h => by rw [h0h y] at h; cases h
  | t + 1, h => by
    rw [halt_succP] at h
    cases hp : (𝓟 t).halt y with
    | true =>
      have ih := head_haltedP hwd0 hb h0h h0 y t hp
      have ha : (𝓟 t).A.armed y = false := by
        cases ha : (𝓟 t).A.armed y
        · rfl
        · rw [armed_not_halted P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwd0 h0 h0h t y ha] at hp
          cases hp
      have hfl : (𝓟 t).fl win y = false := by
        simp [EngBP.fl, EngBP.ends, EngBP.tmo, EngBA.tmo, EngBA.hit, ha]
      have hnr : ¬RetL P (𝓟 t).A.X.x y := fun hr => by
        have := halted_noWB P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwd0 h0 y t ⟨hr.1, hr.2.1.symm⟩
        rw [hp] at this
        cases this
      rw [runBPR6_succ]
      exact (head_stayP P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ (𝓟 t) y hfl hnr
        ih).2
    | false =>
      rw [hp, hwd0, Bool.false_or, Bool.or_false] at h
      have hph := h
      unfold EngBP.ph EngBP.tmo EngBA.tmo at hph
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hph
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hid⟩, hw⟩, _⟩, _⟩, hft⟩ := hph
      have hv : (𝓟 t).A.X.x.e.headValid y = true := hb _ y hw
      have hfl : (𝓟 t).fl win y = false := by
        unfold EngBP.fl; rw [hft]; simp
      have hnr : ¬RetL P (𝓟 t).A.X.x y := fun hr => by
        rw [hr.1] at hid
        cases hid
      rw [runBPR6_succ]
      exact (head_stayP P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ (𝓟 t) y hfl hnr
        hv).2

/-- **`hhead_PE` with lanes halting** (no `hnh`): a lane halted at `t` by `head_haltedP`; a lane
not halted at `t` was not halted before, and the chain runs on the masked view (`head_stretch_certRM`,
`head_plain_emptyPM`); a plain timeout before `t` would halt it (excluded).
`hhead_PE`'s doc: `hhead_P` with the plain-edge
branch split on the head at `f + 1`: valid -- the restart at `f + 1` (`hCp`); empty --
`head_plain_emptyP` (`hwinE`, `hLe`, `hCe`). -/
theorem hhead_PEH (h0 : (𝓟 0).A.X.x.e.st = .idle)
    (hok : SReqB P sreq) (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false)
    (hb : BPrimeWin win) (h0h : ∀ l, (𝓟 0).halt l = false)
    (hwinH : ∀ n l, (𝓟 n).halt l = true → win (𝓟 n).A.X.x.e ≠ some l)
    (hsqH : ∀ n w, sreq (𝓟 n).A.X.base = some w → (𝓟 n).halt w = false) (lat Rr : Lane → Nat → Nat)
    (hlat : ∀ y n, ¬IsRet P y (𝓟 n).A.X.base.e → (𝓟 n).A.hit y = false → lat y (n + 1) = lat y n)
    (hftA : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      (𝓟 j).A.arms P isArm y = true)
    (hedge : ∀ y f, P.live y = true → (𝓟 f).fl win y = true →
      (𝓟 f).A.X.base.hasEdge y (kt (𝓟 f).A.X.x.e.now y) = true)
    (hH0 : ∀ y, P.live y = true → (𝓟 0).A.X.x.e.headValid y = true)
    (hS0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y 0 t)
    (hSf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓟 f).fl win y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 3)
        (t - (f + 3)))
    (hSp : ∀ y t f, P.live y = true → f + 1 ≤ t → (𝓟 f).pe y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
        (t - (f + 1)))
    (Bc : Lane → Nat) (Zc : Lane → Nat → Nat)
    (hC0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (0 + n)).A.X.base)
        (t - 0) (Bc y) (fun n => Rr y (0 + n)) (fun n => Zc y (0 + n)) (fun n => lat y (0 + n + 1))
        (fun n => rbitA (𝓟 (0 + n)).A y))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓟 f).fl win y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (f + 3 + n)).A.X.base)
        (t - (f + 3)) (Bc y) (fun n => Rr y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)) (fun n => rbitA (𝓟 (f + 3 + n)).A y))
    (hCp : ∀ y t f, P.live y = true → f + 1 ≤ t → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (f + 1 + n)).A.X.base)
        (t - (f + 1)) (Bc y) (fun n => Rr y (f + 1 + n)) (fun n => Zc y (f + 1 + n))
        (fun n => lat y (f + 1 + n + 1)) (fun n => rbitA (𝓟 (f + 1 + n)).A y))
    (hwinE : ∀ y t f, P.live y = true → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = false → f + 1 + (23 + Bc y) ≤ t →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      RefillWinP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
        (Bc y))
    (hLe : ∀ y f, P.live y = true → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = false → 24 + Bc y ≤ (𝓟 f).rOff y + lat y (f + 1))
    (hCe : ∀ y t f s, P.live y = true → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = false → f + 1 < s → s ≤ t → s ≤ f + 1 + (23 + Bc y) →
      (∀ j, f + 1 ≤ j → j < s → (𝓟 j).A.X.x.e.headValid y = false) →
      (𝓟 s).A.X.x.e.headValid y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (s + n)).A.X.base)
        (t - s) (Bc y) (fun n => Rr y (s + n)) (fun n => Zc y (s + n))
        (fun n => lat y (s + n + 1)) (fun n => rbitA (𝓟 (s + n)).A y))
    (hArm : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 t).A.X.x.e.st = .idle → WaitE win y (𝓟 t).A → (𝓟 t).A.armed y = true →
      (𝓟 t).A.X.x.e.headValid y = true) :
    ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 t).A.X.x.e.st = .idle → WaitE win y (𝓟 t).A →
      ((𝓟 t).A.armed y = true ∨ (𝓟 t).A.X.rel y + lat y t ≤ (𝓟 t).A.X.x.e.now) →
      (𝓟 t).A.X.x.e.headValid y = true := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  intro t y hy IHw hid hwt hl
  -- a halted lane: its head was valid at the halting pick and nothing removed it
  by_cases hht : (𝓟 t).halt y = true
  · exact head_haltedP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwd0 hb h0h h0 y t hht
  have hyt : (𝓟 t).halt y = false := by
    cases h : (𝓟 t).halt y
    · rfl
    · exact absurd h hht
  cases ha : (𝓟 t).A.armed y with
  | true => exact hArm t y hy IHw hid hwt ha
  | false =>
    have hlate : (𝓟 t).A.X.rel y + lat y t ≤ (𝓟 t).A.X.x.e.now := by
      rcases hl with h | h
      · rw [ha] at h; cases h
      · exact h
    have IHy : ∀ t', t' < t → IsWB y (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel y + Rr y t' + 2 :=
      fun t' h' hwb => IHw t' h' y hy hwb
    rcases last_true (fun j => ((𝓟 j).ends win y || ftwt (𝓟 j).A.X.x.e.now y)) t with
      hnone | ⟨f, hft', hfe, hlast⟩
    · have hq : ∀ j, j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false :=
        fun j hj => Bool.or_eq_false_iff.mp (hnone j hj)
      exact head_stretch_certRM P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
        hok hwd0 hb h0h hwinH hsqH y hy (lat y) (Rr y) (Zc y) (Bc y) (hlat y) 0 t (Nat.zero_le t) (hH0 y hy)
        (fun j _ h2 => hq j h2) (hS0 y t hy hq) (hC0 y t hy hq) IHy hlate hyt
    · have hq : ∀ j, f < j → j < t →
          (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false :=
        fun j h1 h2 => Bool.or_eq_false_iff.mp (hlast j h1 h2)
      have hfe' : ((𝓟 f).ends win y || ftwt (𝓟 f).A.X.x.e.now y) = true := hfe
      cases hend : (𝓟 f).ends win y with
      | false =>
        exfalso
        have hw : ftwt (𝓟 f).A.X.x.e.now y = true := by
          rw [hend] at hfe'; simpa using hfe'
        have ha1 := armedP_arm P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
          B0 y f (hftA y f hy hw) hend
          (not_halted_before P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1) t (by omega) hyt)
        have hm : ∀ m, f + 1 + m ≤ t → (𝓟 (f + 1 + m)).A.armed y = true := by
          intro m
          induction m with
          | zero => intro _; exact ha1
          | succ m ih =>
            intro hm
            rw [show f + 1 + (m + 1) = f + 1 + m + 1 by omega]
            exact armedP_keep P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
              B0 y (f + 1 + m) (ih (by omega)) (hq _ (by omega) (by omega)).1
              (not_halted_before P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y _ t (by omega) hyt)
        have h := hm (t - (f + 1)) (by omega)
        rw [show f + 1 + (t - (f + 1)) = t by omega, ha] at h
        cases h
      | true =>
        cases hfl : (𝓟 f).fl win y with
        | false =>
          have hft0 : (𝓟 f).ft y = false := by
            unfold EngBP.fl at hfl
            rw [hend] at hfl
            simpa using hfl
          have hpe : (𝓟 f).pe y = true := by
            cases hh : (𝓟 f).A.hit y with
            | true => unfold EngBP.pe; rw [hh, hft0]; rfl
            | false =>
              exfalso
              have htm : (𝓟 f).tmo win y = true := by
                unfold EngBP.ends at hend
                rw [hh] at hend
                simpa using hend
              have hph : (𝓟 f).ph win y = true := by
                unfold EngBP.ph; rw [htm, hft0]; rfl
              have h := runP_halt_ph P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y f hph
              have h2 := not_halted_before P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
                y (f + 1) t (by omega) hyt
              simp only at h
              rw [h2] at h
              cases h
          cases hv1 : (𝓟 (f + 1)).A.X.x.e.headValid y with
          | true =>
            -- (A): the head valid at `f + 1` -- the restart there
            exact head_stretch_certRM P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
              hok hwd0 hb h0h hwinH hsqH y hy (lat y) (Rr y) (Zc y) (Bc y) (hlat y) (f + 1) t (by omega) hv1
              (fun j h1 h2 => hq j (by omega) h2) (hSp y t f hy (by omega) hpe hq)
              (hCp y t f hy (by omega) hpe hv1 hq) IHy hlate hyt
          | false =>
            -- (B): the head empty at `f + 1` -- the refill window, then the restart
            exact head_plain_emptyPM P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
              h0 hok hwd0 hb h0h hwinH hsqH y hy (lat y) (Rr y) (Zc y) (Bc y) (hlat y) f t (by omega) hpe hv1 hq
              (hSp y t f hy (by omega) hpe hq) (fun hfit => hwinE y t f hy hpe hv1 hfit hq)
              (hLe y f hy hpe hv1)
              (fun s h1 h2 h3 h4 h5 => hCe y t f s hy hpe hv1 h1 h2 h3 h4 h5 hq) IHy hlate hyt
        | true =>
          obtain ⟨hv1, hv23⟩ := head_flushP123 P win usb sreq isArm edge isFT offW ntW isPark hdW
            wdt ftwt pett kt B0 h0 y f hend hfl (hedge y f hy hfl)
          by_cases h1 : t = f + 1
          · rw [h1]; exact hv1
          have hf1 := flP_of_ends _ win y (hq (f + 1) (by omega) (by omega)).1
          obtain ⟨hv2, hv3⟩ := hv23 hf1
          by_cases h2 : t = f + 2
          · rw [h2]; exact hv2
          have hf2 := flP_of_ends _ win y (hq (f + 2) (by omega) (by omega)).1
          exact head_stretch_certRM P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
            hok hwd0 hb h0h hwinH hsqH y hy (lat y) (Rr y) (Zc y) (Bc y) (hlat y) (f + 3) t (by omega) (hv3 hf2)
            (fun j h1 h2 => hq j (by omega) h2) (hSf y t f hy (by omega) hfl hq)
            (hCf y t f hy (by omega) hfl hq) IHy hlate hyt

/-- **THE CLOSURE ON THE RTL-SIDE RUN WITH NO `hnh`** (R4 done: timing and head): the three
conclusions of `closeA_joint_rel_t_PSE` -- the response bound, the timeout bound, the head at an
idle wait -- on `runBPR6` with lanes halting. Timing by `K6HaltP.closeA_joint_rel_t_PR4`; the head
by `hhead_PEH` (masked trajectory); the stretch conditions by `stretchR_firstP` / `stretchR_flushP` /
`stretchR_plainP_ns`; the armed half by `hArm_of_winP` with `armed_not_halted`. Against
`closeA_joint_rel_t_PSE`: `hnh` dropped; NEW `hwinH` (the scheduler never names a halted lane),
`hwd0` (no watchdog fire: the stretch watchdog runs only on a parked lane, and `hpk` has no parks),
`h0h` (nothing halted at 0), `hsqH` (the slot requester never names a halted lane); the port terms
in `TagRun` / `RefillWinP` / `NoSwapWinP` and the charge `chargeSumP` are on the RTL's program
`P.haltP halt` (equal to `P`'s with no halt). -/
theorem closeA_joint_rel_t_PSH (h0 : (𝓟 0).A.X.x.e.st = .idle)
    (hwinH : ∀ n l, (𝓟 n).halt l = true → win (𝓟 n).A.X.x.e ≠ some l)
    (hwd0 : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = false)
    (h0h : ∀ l, (𝓟 0).halt l = false)
    (hsqH : ∀ n w, sreq (𝓟 n).A.X.base = some w → (𝓟 n).halt w = false)
    (hpk : ∀ n l, (𝓟 n).parks isPark l = false)
    (hnt : ∀ n l, (𝓟 n).A.armed l = true → (𝓟 n).nt l = true →
      (𝓟 n).A.X.x.e.now < (𝓟 n).A.X.x.e.ts l)
    (h0rel : ∀ l, (𝓟 0).A.X.x.e.now ≤ (𝓟 0).A.X.rel l) (h0a : ∀ l, (𝓟 0).A.armed l = false)
    (h0reb : ∀ l, (𝓟 0).A.X.reb l = true → (𝓟 0).A.X.x.e.ts l < (𝓟 0).A.X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, ¬IsRet P y (𝓟 n).A.X.base.e → (𝓟 n).A.hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (𝓟 t).A.X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓟 f).A.tmo win y = true → f < t → IsWB y (𝓟 t).A.X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓟 j).A.X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓟 x).A.X.x.e →
      Rr y x + 3 + (if (𝓟 x).A.X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓟 x).A.X.x.e.now y ∨
      ((𝓟 x).A.arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓟 i).A.hit y = false) → (𝓟 j).A.tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (𝓟 x1).A.X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => (𝓟 n).A) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓟 x).A.X.x.e →
        (𝓟 x).A.X.x.e.now ≤ (𝓟 x).A.X.rel z + Rr z x + 2) →
      (𝓟 x1).A.X.rel z + G y z ≤ (𝓟 (x1 + n)).A.X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (𝓟 n).A.X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (𝓟 n).A.armed z = true → notmo (𝓟 n).A z = true →
      (𝓟 n).A.X.x.e.now < (𝓟 n).A.X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (𝓟 p1).A.endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => (𝓟 n).A) p1 n →
      (𝓟 (p1 + n)).A.endsT win notmo z = true →
      (𝓟 (p1 + 1)).A.X.rel z + GD y z ≤ (𝓟 (p1 + n)).A.X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
    (hok : SReqB P sreq)
    (hftA : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      (𝓟 j).A.arms P isArm y = true)
    (hedge : ∀ y f, P.live y = true → (𝓟 f).fl win y = true →
      (𝓟 f).A.X.base.hasEdge y (kt (𝓟 f).A.X.x.e.now y) = true)
    (hH0 : ∀ y, P.live y = true → (𝓟 0).A.X.x.e.headValid y = true)
    (Bc : Lane → Nat) (Zc : Lane → Nat → Nat)
    (hC0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (0 + n)).A.X.base)
        (t - 0) (Bc y) (fun n => Rr y (0 + n)) (fun n => Zc y (0 + n)) (fun n => lat y (0 + n + 1))
        (fun n => rbitA (𝓟 (0 + n)).A y))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓟 f).fl win y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (f + 3 + n)).A.X.base)
        (t - (f + 3)) (Bc y) (fun n => Rr y (f + 3 + n)) (fun n => Zc y (f + 3 + n))
        (fun n => lat y (f + 3 + n + 1)) (fun n => rbitA (𝓟 (f + 3 + n)).A y))
    (hCp : ∀ y t f, P.live y = true → f + 1 ≤ t → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (f + 1 + n)).A.X.base)
        (t - (f + 1)) (Bc y) (fun n => Rr y (f + 1 + n)) (fun n => Zc y (f + 1 + n))
        (fun n => lat y (f + 1 + n + 1)) (fun n => rbitA (𝓟 (f + 1 + n)).A y))
    (hwinE : ∀ y t f, P.live y = true → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = false → f + 1 + (23 + Bc y) ≤ t →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      RefillWin3P P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
        (Bc y))
    (hLe : ∀ y f, P.live y = true → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = false → 24 + Bc y ≤ (𝓟 f).rOff y + lat y (f + 1))
    (hCe : ∀ y t f s, P.live y = true → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = false → f + 1 < s → s ≤ t → s ≤ f + 1 + (23 + Bc y) →
      (∀ j, f + 1 ≤ j → j < s → (𝓟 j).A.X.x.e.headValid y = false) →
      (𝓟 s).A.X.x.e.headValid y = true →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (s + n)).A.X.base)
        (t - s) (Bc y) (fun n => Rr y (s + n)) (fun n => Zc y (s + n))
        (fun n => lat y (s + n + 1)) (fun n => rbitA (𝓟 (s + n)).A y))
    (h0p : B0.A.X.x.e.pst = .scan) (hk0 : B0.A.X.pkill = false) (hW : ∀ j, Wf6 (𝓟 j).A.X)
    (hT : ∀ y j, P.live y = true →
      TagRun P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y j)
    (hn0 : ∀ y, P.live y = true →
      B0.A.X.x.e.headValid y = false → B0.A.X.sedge y (!B0.A.X.x.e.sel y) = false)
    (hftFT : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      isFT (𝓟 j).A.X.base = true)
    (hnsE : ∀ y f, P.live y = true → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = false →
        (𝓟 (f + 1)).A.X.sedge y (!(𝓟 (f + 1)).A.X.x.e.sel y) = false)
    (hwinP : ∀ y x t, P.live y = true → x < t →
      ((𝓟 x).A.arms P isArm y || (𝓟 x).parks isPark y) = true →
      (∀ j, x < j → j ≤ t → (𝓟 j).A.armed y = true) → (𝓟 t).A.X.rel y ≤ (𝓟 t).A.X.x.e.now →
      (𝓟 (x + 1)).A.X.x.e.headValid y = true ∨
      ∃ B, NoSwapWinP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y
        (x + 1) B ((𝓟 (x + 1)).A.X.rel y - (𝓟 (x + 1)).A.X.x.e.now)) :
    (∀ t y, P.live y = true → IsWB y (𝓟 t).A.X.x.e →
      (𝓟 t).A.X.x.e.now ≤ (𝓟 t).A.X.rel y + Rr y t + 2) ∧
    (∀ p z, (𝓟 p).A.tmo win z = true → (𝓟 p).A.X.x.e.now + 1 ≤ (𝓟 p).A.X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A →
      ((𝓟 n).A.armed y = true ∨ (𝓟 n).A.X.rel y + lat y n ≤ (𝓟 n).A.X.x.e.now) →
      (𝓟 n).A.X.x.e.headValid y = true) :=
  closeA_joint_rel_t_PR4 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwinH
    (fun n l hw => absurd hw (by rw [hwd0]; decide)) hpk hnt h0 h0rel h0a h0reb hwin hb hws K S m G
    lat Rr hm1 hlat hRr hRrT hgap hspan hG hK notmo hut nD GD hspanD hGD hSD
    (hhead_PEH P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0 hok hwd0 hb h0h hwinH hsqH lat
      Rr hlat hftA hedge hH0
      (stretchR_firstP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0p hk0 hW hT hn0)
      (stretchR_flushP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0p hk0 hW hT)
      (stretchR_plainP_ns P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0 h0p hk0 hW hT hpk hftA
        hftFT hnsE)
      Bc Zc hC0 hCf hCp
      (hwinE_of3P P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0 h0p hT
        hpk hftA hftFT Bc hwinE) hLe hCe
      (hArm_of_winP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0 h0a hW
        (armed_not_halted P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwd0 h0 h0h) Rr hwinP))

end run

#print axioms maskB_wfY
#print axioms sreqG_ok
#print axioms portNextB_maskB
#print axioms agreeY_trans
#print axioms agreeY_maskB
#print axioms agree_stepBPR6H
#print axioms stP_winq
#print axioms halt_succP
#print axioms not_halted_before
#print axioms halted_noWB
#print axioms armed_not_halted
#print axioms winq_not_halted
#print axioms br1_haltP
#print axioms chargeSumT_congr
#print axioms cntT_congr
#print axioms certT_congr
#print axioms sreqR_maskB
#print axioms trajY_runBPR6M
#print axioms head_restartPM
#print axioms head_stretch_certRM
#print axioms plain_restart_atPM
#print axioms head_plain_emptyPM
#print axioms head_haltedP
#print axioms hhead_PEH
#print axioms closeA_joint_rel_t_PSH

end JLane
