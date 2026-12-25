import JLane.K6HaltHeadP
/-!
# FLAG_WAIT on the RTL-side run (12-24, a checker-side ask): the flag gate and its prefix lemma

**RTL (pe_engine.v, read-only).** Per flag `f` (8 flags, `FCW = 3`-bit counts, l.785) a POSTED
count `fl_post[f]` and a CONSUMED count `fl_cons[f]`; `fl_av[f] = (fl_post[f] != fl_cons[f])`
(l.1861, combinational: a POST is visible to the very next pick). A FLAG_SET (`OP_FLAG_SET` 16,
POST) adds one to `fl_post[pinb]` **at its writeback** (l.5588-5592); a FLAG_WAIT (`OP_FLAG_WAIT`
17) consumes one **when picked** at ST_IDLE (`w_hv` and the winner's head is a WAIT, l.4741-4743).
The hold is a READINESS gate, not a timeout: `fl_ok = ~fl_hw | fl_av[fl_hi]` on the lane's head
word (l.2025-2027) and `ready = ready_hd & fl_ok` (l.2034). FLAG_WAIT is not an ARM (`cap_isarm`:
opcode == OP_ARM, l.3659), raises no `sq_n`; its delay field is its release spacing, as any word's.
OBSERVE (23) writes the count into RX at writeback and consumes nothing (l.5605-5613).

**Model (no Engine change).** The flag counters are run observables over two abstract word reads,
as `isArm` is: `setF A = some f` -- the word written back at `A` (an `st = wb` state) is a POST on
`f`; `waitH e l = some f` -- lane `l`'s head word at `e` is a WAIT on `f`. `flPost` / `flCons` count
POST writebacks / WAIT picks on cycles `< n`; `flOk` is `fl_ok` with the mod-8 compare. The scheduler
stays abstract: on the RTL it is `win` with `ready` including `fl_ok`, so the closure's global
`NamesReadyValid` (`sched_names_ready`) FAILS for a lane held by its WAIT; its RTL form `hwsF` asks
the scheduler to name a lane only when the waiting lane's gate is open.

* `fcnt_ge` -- `k` distinct cycles `< n` on which `q` holds give `k ≤ fcnt q n`;
* `flOk_noWait` -- no head WAIT: the gate is open (so every existing closure specializes);
* **`flagWait_open_of_acks`** -- THE PREFIX LEMMA: at cycle `n`, a head WAIT on `f` is open if
  `D` lists distinct POST-on-`f` writebacks whose ack bound `bnd s` (the closure's
  `rel + Rr + 2`) holds and lands before `n`, with more of them than WAIT picks on `f` so far,
  and the lag `posted - consumed ≤ 7` (FLAG_LAG_MAX, pe_isa.flag_lag_problems: counts are mod 8);
* `closeA_joint_rel_t_iL` -- `K6CloseP.closeA_joint_rel_t_i` with `hws` taken in prefix form
  (`hwsP`: at `t`, given the closure's bounds before `t`), as `hhead` is;
* `closeA_joint_rel_t_PR4F`, **`closeA_joint_rel_t_PSHF`** -- the RTL closures with FLAG_WAIT:
  `hws` replaced by `hwsF` (RTL scheduler with the flag enable) + `hacks` (the acks).

**Counterexample to the bare statement (why `hlag` and `hcnt`):** (i) eight POSTs on `f` written back
before a WAIT's release with no WAIT consumed: `fl_post = 8 ≡ 0 = fl_cons` (mod 8), `fl_av = 0`, the
WAIT blocks with every ack in time -- the compiler refuses such images (lag ≤ 7); (ii) two WAITs on
`f` depending on one POST: the second blocks; `hcnt` is the matching (more acks than picks).
-/
namespace JLane

/-- Number of cycles `j < n` with `q j`. -/
def fcnt (q : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => fcnt q n + (if q n = true then 1 else 0)

theorem fcnt_mono (q : Nat → Bool) (n : Nat) : fcnt q n ≤ fcnt q (n + 1) := by
  show fcnt q n ≤ fcnt q n + (if q n = true then 1 else 0)
  exact Nat.le_add_right _ _

/-- **`k` distinct cycles before `n` on which `q` holds** (listed latest first) **give
`k ≤ fcnt q n`.** -/
theorem fcnt_ge (q : Nat → Bool) : ∀ (n : Nat) (D : List Nat), D.Pairwise (fun a b => b < a) →
    (∀ s ∈ D, s < n ∧ q s = true) → D.length ≤ fcnt q n
  | 0, [], _, _ => Nat.le_refl _
  | 0, s :: _, _, h => absurd (h s (List.mem_cons_self ..)).1 (Nat.not_lt_zero s)
  | _ + 1, [], _, _ => Nat.zero_le _
  | n + 1, s :: D', hD, h => by
    have hD' := List.pairwise_cons.mp hD
    have hs := h s (List.mem_cons_self ..)
    by_cases hsn : s = n
    · subst hsn
      have ih := fcnt_ge q s D' hD'.2 (fun s' hs' =>
        ⟨hD'.1 s' hs', (h s' (List.mem_cons_of_mem _ hs')).2⟩)
      show D'.length + 1 ≤ fcnt q s + (if q s = true then 1 else 0)
      rw [if_pos hs.2]
      exact Nat.add_le_add_right ih 1
    · have hlt : s < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hs.1) hsn
      have ih := fcnt_ge q n (s :: D') hD (fun s' hs' => by
        rcases List.mem_cons.mp hs' with e | e
        · exact ⟨e ▸ hlt, (h s' hs').2⟩
        · exact ⟨Nat.lt_trans (hD'.1 s' e) hlt, (h s' hs').2⟩)
      exact Nat.le_trans ih (fcnt_mono q n)

/-- One POST writeback on flag `f` this cycle (pe_engine.v:5588-5592: `fl_post[pinb] + 1` at
the writeback of an `OP_FLAG_SET` word). -/
def flPostB (setF : EngBA → Option Nat) (B : EngBP) (f : Nat) : Bool :=
  decide (B.A.X.x.e.st = .wb) && decide (setF B.A = some f)

/-- One WAIT consumed on flag `f` this cycle (pe_engine.v:4741-4743: at ST_IDLE, the dispatch
winner `winA win mask` with a valid head that is a WAIT on `f`). -/
def flConsB (win : Engine → Option Lane) (waitH : Engine → Lane → Option Nat) (B : EngBP)
    (f : Nat) : Bool :=
  decide (B.A.X.x.e.st = .idle) &&
    (match winA win B.mask B.A.X.x.e with
     | some w => B.A.X.x.e.headValid w && decide (waitH B.A.X.x.e w = some f)
     | none => false)

/-- `fl_post[f]` at cycle `n` (unwrapped): POSTs written back on cycles `< n`. -/
def flPost (setF : EngBA → Option Nat) (R : Nat → EngBP) (f n : Nat) : Nat :=
  fcnt (fun j => flPostB setF (R j) f) n

/-- `fl_cons[f]` at cycle `n` (unwrapped): WAITs on `f` picked on cycles `< n`. -/
def flCons (win : Engine → Option Lane) (waitH : Engine → Lane → Option Nat) (R : Nat → EngBP)
    (f n : Nat) : Nat :=
  fcnt (fun j => flConsB win waitH (R j) f) n

/-- **The flag enable `fl_ok`** of lane `y` at cycle `n` (pe_engine.v:2025-2027, `fl_av` l.1861,
counts mod 8 = `FCW` 3 bits): open unless the head is a WAIT on `f` and `posted ≡ consumed`. -/
def flOk (win : Engine → Option Lane) (setF : EngBA → Option Nat)
    (waitH : Engine → Lane → Option Nat) (R : Nat → EngBP) (n : Nat) (y : Lane) : Bool :=
  match waitH (R n).A.X.x.e y with
  | none => true
  | some f => decide (flPost setF R f n % 8 ≠ flCons win waitH R f n % 8)

/-- No head WAIT: the gate is open. With `waitH = fun _ _ => none` (a program with no FLAG_WAIT)
`flOk` is constantly `true`. -/
theorem flOk_noWait (win : Engine → Option Lane) (setF : EngBA → Option Nat)
    (waitH : Engine → Lane → Option Nat) (R : Nat → EngBP) (n : Nat) (y : Lane)
    (h : waitH (R n).A.X.x.e y = none) : flOk win setF waitH R n y = true := by
  unfold flOk; rw [h]

theorem mod8_ne_of_lag (c p k : Nat) (h1 : c < k) (h2 : k ≤ p) (h3 : p ≤ c + 7) :
    p % 8 ≠ c % 8 := by omega

theorem idx_lt_of_now (n0 s n x a b : Nat) (ha : a = n0 + s) (hb : b = n0 + n) (h1 : a ≤ x)
    (h2 : x < b) : s < n := by omega

/-- The acks a WAIT on `f` at cycle `n` depends on: distinct POST-on-`f` writebacks `D` (latest
first), each with its ack bound `bnd s` holding and landing before `n`; more acks than WAIT picks on
`f` so far; the lag at most 7. -/
def FlagAcks (win : Engine → Option Lane) (setF : EngBA → Option Nat)
    (waitH : Engine → Lane → Option Nat) (R : Nat → EngBP) (n f : Nat) : Prop :=
  ∃ (D : List Nat) (bnd : Nat → Nat), D.Pairwise (fun a b => b < a) ∧
    (∀ s ∈ D, flPostB setF (R s) f = true) ∧
    (∀ s ∈ D, (R s).A.X.x.e.now ≤ bnd s) ∧
    (∀ s ∈ D, bnd s < (R n).A.X.x.e.now) ∧
    flCons win waitH R f n < D.length ∧
    flPost setF R f n ≤ flCons win waitH R f n + 7

/-- **THE PREFIX LEMMA: FLAG_WAIT never blocks under the ack bounds.** At cycle `n` lane `y`'s
head is a WAIT on `f`. Each listed POST `s ∈ D` is a writeback on `f` (`hset`) whose ack bound
holds (`hack`: `now s ≤ bnd s`, the closure's `rel + Rr + 2` at `s`) and lands before the WAIT's
cycle (`hland`); there are more such acks than WAIT picks on `f` before `n` (`hcnt`); and the
lag is at most 7 (`hlag`). Then `fl_ok` is open at `n`. Only cycles `< n` are read: the acks
land at `s < n` (from `hack`, `hland` and `now` counting cycles), the counters count `j < n`. -/
theorem flagWait_open_of_acks (win : Engine → Option Lane) (setF : EngBA → Option Nat)
    (waitH : Engine → Lane → Option Nat) (R : Nat → EngBP)
    (hnow : ∀ j, (R j).A.X.x.e.now = (R 0).A.X.x.e.now + j)
    (n : Nat) (y : Lane) (f : Nat) (hwH : waitH (R n).A.X.x.e y = some f)
    (D : List Nat) (hD : D.Pairwise (fun a b => b < a)) (bnd : Nat → Nat)
    (hset : ∀ s ∈ D, flPostB setF (R s) f = true)
    (hack : ∀ s ∈ D, (R s).A.X.x.e.now ≤ bnd s)
    (hland : ∀ s ∈ D, bnd s < (R n).A.X.x.e.now)
    (hcnt : flCons win waitH R f n < D.length)
    (hlag : flPost setF R f n ≤ flCons win waitH R f n + 7) :
    flOk win setF waitH R n y = true := by
  have hlt : ∀ s ∈ D, s < n ∧ flPostB setF (R s) f = true := fun s hs =>
    ⟨idx_lt_of_now (R 0).A.X.x.e.now s n (bnd s) _ _ (hnow s) (hnow n) (hack s hs) (hland s hs),
      hset s hs⟩
  have hge : D.length ≤ flPost setF R f n := fcnt_ge (fun j => flPostB setF (R j) f) n D hD hlt
  unfold flOk
  rw [hwH]
  exact decide_eq_true (mod8_ne_of_lag _ _ _ hcnt hge hlag)

theorem flagWait_open_of_FlagAcks (win : Engine → Option Lane) (setF : EngBA → Option Nat)
    (waitH : Engine → Lane → Option Nat) (R : Nat → EngBP)
    (hnow : ∀ j, (R j).A.X.x.e.now = (R 0).A.X.x.e.now + j)
    (n : Nat) (y : Lane) (f : Nat) (hwH : waitH (R n).A.X.x.e y = some f)
    (hA : FlagAcks win setF waitH R n f) : flOk win setF waitH R n y = true := by
  obtain ⟨D, bnd, hD, hset, hack, hland, hcnt, hlag⟩ := hA
  exact flagWait_open_of_acks win setF waitH R hnow n y f hwH D hD bnd hset hack hland hcnt hlag

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

/-- **`closeA_joint_rel_t_i` with the scheduler premise in prefix form** (`hwsP`, as `hhead`). -/
theorem closeA_joint_rel_t_iL (R : Nat → EngBA) (hR : RunI P win usb sreq isArm edge R)
    (h0 : (R 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (R 0).X.x.e.now ≤ (R 0).X.rel l) (h0a : ∀ l, (R 0).armed l = false)
    (h0reb : ∀ l, (R 0).X.reb l = true → (R 0).X.x.e.ts l < (R 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hlat : ∀ y n, ¬IsRet P y (R n).X.base.e → (R n).hit y = false → lat y (n + 1) = lat y n)
    (hRr : ∀ y t, IsWB y (R t).X.x.e → K y + lat y t ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (R f).tmo win y = true → f < t → IsWB y (R t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (R j).X.x.e) → K y + lat y t ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (R x).X.x.e →
      Rr y x + 3 + (if (R x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (R x).X.x.e.now y ∨
      ((R x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (R i).hit y = false) → (R j).tmo win y = false))
    (hspan : ∀ y z x1 n, IsWB z (R x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) R x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (R x).X.x.e →
        (R x).X.x.e.now ≤ (R x).X.rel z + Rr z x + 2) →
      (R x1).X.rel z + G y z ≤ (R (x1 + n)).X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (R n).X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (R n).armed z = true → notmo (R n) z = true →
      (R n).X.x.e.now < (R n).X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (R p1).endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) R p1 n →
      (R (p1 + n)).endsT win notmo z = true →
      (R (p1 + 1)).X.rel z + GD y z ≤ (R (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
    (hhead : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
        (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2) →
      (R t).X.x.e.st = .idle → WaitE win y (R t) →
      ((R t).armed y = true ∨ (R t).X.rel y + lat y t ≤ (R t).X.x.e.now) →
      (R t).X.x.e.headValid y = true)
    (hwsP : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
        (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2) →
      (R t).X.x.e.st = .idle → WaitE win y (R t) → (R t).X.x.e.headValid y = true →
      win (R t).X.x.e ≠ none) :
    (∀ t y, P.live y = true → IsWB y (R t).X.x.e →
      (R t).X.x.e.now ≤ (R t).X.rel y + Rr y t + 2) ∧
    (∀ p z, (R p).tmo win z = true → (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (R n).X.x.e.st = .idle → WaitE win y (R n) →
      ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
      (R n).X.x.e.headValid y = true) := by
  have hlatw : ∀ y n, (R n).hit y = false → ¬IsWB y (R n).X.x.e → lat y (n + 1) = lat y n :=
    fun y n hh hw => hlat y n (fun hr => hw (by
      have h := isWB_of_ret P y _ hr
      rwa [base_e] at h)) hh
  have key : ∀ N t, t < N →
      (∀ y, P.live y = true → IsWB y (R t).X.x.e →
        (R t).X.x.e.now ≤ (R t).X.rel y + Rr y t + 2) ∧
      (∀ z, (R t).tmo win z = true → (R t).X.x.e.now + 1 ≤ (R t).X.x.e.ts z + K z) := by
    intro N
    induction N with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
    | succ N ih =>
      intro t ht
      rcases Nat.lt_or_ge t N with htn | htn
      · exact ih t htn
      have IHw : ∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
          (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2 :=
        fun t' h' => (ih t' (by omega)).1
      have IHp : ∀ p, p < t → ∀ z, (R p).tmo win z = true →
          (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z := fun p h' => (ih p (by omega)).2
      have IHh : ∀ y n, n < t → P.live y = true → (R n).X.x.e.st = .idle →
          WaitE win y (R n) →
          ((R n).armed y = true ∨ (R n).X.rel y + lat y n ≤ (R n).X.x.e.now) →
          (R n).X.x.e.headValid y = true :=
        fun y n hn hy => hhead n y hy (fun t' h' => IHw t' (by omega))
      have IHs : ∀ y n, n < t → P.live y = true → (R n).X.x.e.st = .idle →
          WaitE win y (R n) → (R n).X.x.e.headValid y = true → win (R n).X.x.e ≠ none :=
        fun y n hn hy => hwsP n y hy (fun t' h' => IHw t' (by omega))
      refine ⟨fun y hy hwb => ?_, fun z htm => ?_⟩
      · exact wb_stepAR_nk_iL P win usb sreq isArm edge R hR h0 h0rel h0a h0reb hwin hb
          K S m G lat Rr hm1 hlatw hRr hRrT hgap hspan hG hK t IHw IHh y hy hwb IHs
          (fun c hc => by
            have h1 := disarmAU_t_i P win usb sreq isArm edge R hR hwin notmo hut K
              (nD y) (GD y) (hspanD y) y (K y) c (fun z hzy => hGD y z hzy)
              (fun p hp z ht => IHp p (by omega) z ht)
            have h2 := hSD y
            omega)
      · exact pick_boundAR_nk_iL P win usb sreq isArm edge R hR h0 h0a h0reb hwin hb
          K S m G lat Rr hm1 hgap hspan hG hK z t IHw IHh (fun c hc => by
            have h1 := disarmAU_t_i P win usb sreq isArm edge R hR hwin notmo hut K
              (nD z) (GD z) (hspanD z) z (K z) c (fun l hl => hGD z l hl)
              (fun p hp l ht => IHp p (by omega) l ht)
            have h2 := hSD z
            omega) IHs htm
  refine ⟨fun t y hy hwb => (key (t + 1) t (by omega)).1 y hy hwb,
    fun p z htm => (key (p + 1) p (by omega)).2 z htm,
    fun y n hy hst hwt hl => hhead n y hy (fun t' h' => (key (t' + 1) t' (by omega)).1) hst hwt hl⟩

/-- The global `NamesReadyValid` gives `hwsP` (so `closeA_joint_rel_t_iL` covers `_i`). -/
theorem hwsP_of_global (R : Nat → EngBA) (Rr : Lane → Nat → Nat) (hws : NamesReadyValid P win) :
    ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
        (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2) →
      (R t).X.x.e.st = .idle → WaitE win y (R t) → (R t).X.x.e.headValid y = true →
      win (R t).X.x.e ≠ none :=
  fun t y hy _ hst hwt hv => namesReady_at P win y (R t) hy hws hwt hst hv

end

section run
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)
  (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)

local notation "𝓟" j:max =>
  runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B0

/-- **`hwsP` on the RTL run from the flag gate**: the RTL scheduler names a lane when the waiting
lane's gate is open (`hwsF`: `ready = ready_hd & fl_ok`, pe_engine.v:2034), and the gate is open
at every idle wait of a head WAIT by the prefix lemma, the acks (`hacks`) read with the closure's
bounds before that cycle. -/
theorem hwsP_of_flags (Rr : Lane → Nat → Nat)
    (setF : EngBA → Option Nat) (waitH : Engine → Lane → Option Nat)
    (hwsF : ∀ n y, P.live y = true → (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A →
      (𝓟 n).A.X.x.e.headValid y = true → flOk win setF waitH (fun j => 𝓟 j) n y = true →
      win (𝓟 n).A.X.x.e ≠ none)
    (hacks : ∀ n y f, P.live y = true →
      (∀ t', t' < n → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A → (𝓟 n).A.X.x.e.headValid y = true →
      waitH (𝓟 n).A.X.x.e y = some f → FlagAcks win setF waitH (fun j => 𝓟 j) n f) :
    ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 t).A.X.x.e.st = .idle → WaitE win y (𝓟 t).A → (𝓟 t).A.X.x.e.headValid y = true →
      win (𝓟 t).A.X.x.e ≠ none := by
  intro t y hy IH hst hwt hv
  apply hwsF t y hy hst hwt hv
  cases hw : waitH (𝓟 t).A.X.x.e y with
  | none => exact flOk_noWait win setF waitH (fun j => 𝓟 j) t y hw
  | some f =>
    exact flagWait_open_of_FlagAcks win setF waitH (fun j => 𝓟 j)
      (runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW (fun j => 𝓟 j)
        (isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0))
      t y f hw (hacks t y f hy IH hst hwt hv hw)

/-- **No FLAG_WAIT: the flag premises hold from the old ones.** With `waitH = fun _ _ => none`
`hacks` is vacuous and `hwsF` follows from `NamesReadyValid`, so `closeA_joint_rel_t_PSHF`
specializes to `closeA_joint_rel_t_PSH`'s statement. -/
theorem flags_trivial (setF : EngBA → Option Nat) (Rr : Lane → Nat → Nat)
    (hws : NamesReadyValid P win) :
    (∀ n y, P.live y = true → (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A →
      (𝓟 n).A.X.x.e.headValid y = true →
      flOk win setF (fun _ _ => none) (fun j => 𝓟 j) n y = true →
      win (𝓟 n).A.X.x.e ≠ none) ∧
    (∀ n y f, P.live y = true →
      (∀ t', t' < n → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A → (𝓟 n).A.X.x.e.headValid y = true →
      (fun (_ : Engine) (_ : Lane) => (none : Option Nat)) (𝓟 n).A.X.x.e y = some f →
      FlagAcks win setF (fun _ _ => none) (fun j => 𝓟 j) n f) :=
  ⟨fun n y hy hst hwt hv _ => namesReady_at P win y (𝓟 n).A hy hws hwt hst hv,
   fun _ _ _ _ _ _ _ _ h => nomatch h⟩

/-- **`closeA_joint_rel_t_PR4` with `hws` in prefix form.** -/
theorem closeA_joint_rel_t_PR4F
    (hwinH : ∀ n l, (𝓟 n).halt l = true → win (𝓟 n).A.X.x.e ≠ some l)
    (hwd : ∀ n l, wdt (𝓟 n).A.X.x.e.now l = true →
      (𝓟 n).A.armed l = false ∧ (𝓟 n).A.arms P isArm l = false)
    (hpk : ∀ n l, (𝓟 n).parks isPark l = false)
    (hnt : ∀ n l, (𝓟 n).A.armed l = true → (𝓟 n).nt l = true →
      (𝓟 n).A.X.x.e.now < (𝓟 n).A.X.x.e.ts l)
    (h0 : (𝓟 0).A.X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓟 0).A.X.x.e.now ≤ (𝓟 0).A.X.rel l) (h0a : ∀ l, (𝓟 0).A.armed l = false)
    (h0reb : ∀ l, (𝓟 0).A.X.reb l = true → (𝓟 0).A.X.x.e.ts l < (𝓟 0).A.X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win)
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
    (hhead : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 t).A.X.x.e.st = .idle → WaitE win y (𝓟 t).A →
      ((𝓟 t).A.armed y = true ∨ (𝓟 t).A.X.rel y + lat y t ≤ (𝓟 t).A.X.x.e.now) →
      (𝓟 t).A.X.x.e.headValid y = true)
    (hwsP : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 t).A.X.x.e.st = .idle → WaitE win y (𝓟 t).A → (𝓟 t).A.X.x.e.headValid y = true →
      win (𝓟 t).A.X.x.e ≠ none) :
    (∀ t y, P.live y = true → IsWB y (𝓟 t).A.X.x.e →
      (𝓟 t).A.X.x.e.now ≤ (𝓟 t).A.X.rel y + Rr y t + 2) ∧
    (∀ p z, (𝓟 p).A.tmo win z = true → (𝓟 p).A.X.x.e.now + 1 ≤ (𝓟 p).A.X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A →
      ((𝓟 n).A.armed y = true ∨ (𝓟 n).A.X.rel y + lat y n ≤ (𝓟 n).A.X.x.e.now) →
      (𝓟 n).A.X.x.e.headValid y = true) :=
  closeA_joint_rel_t_iL P win usb sreq isArm edge (fun n => (𝓟 n).A)
    (runI_of_PH P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwinH hwd hpk
      hnt)
    h0 h0rel h0a h0reb hwin hb K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK notmo hut nD
    GD hspanD hGD hSD hhead hwsP

/-- **THE CLOSURE ON THE RTL RUN, PROGRAMS WITH FLAG_WAIT** (`closeA_joint_rel_t_PSH` extended):
`hws` (global `NamesReadyValid`, false on the RTL for a lane held by its WAIT) replaced by
`hwsF` -- the RTL scheduler with the flag enable -- and `hacks` -- every head WAIT, at an idle wait
cycle, has its acks (`FlagAcks`: POST writebacks whose ack bounds land before that cycle, more of
them than WAIT picks so far, lag ≤ 7), read with the closure's bounds BEFORE that cycle only.
Every other premise is `closeA_joint_rel_t_PSH`'s verbatim. With no FLAG_WAIT (`waitH = none`)
the two new premises follow from `hws` (`flags_trivial`). -/
theorem closeA_joint_rel_t_PSHF (h0 : (𝓟 0).A.X.x.e.st = .idle)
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
    (hb : BPrimeWin win)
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
        (x + 1) B ((𝓟 (x + 1)).A.X.rel y - (𝓟 (x + 1)).A.X.x.e.now))
    (setF : EngBA → Option Nat) (waitH : Engine → Lane → Option Nat)
    (hwsF : ∀ n y, P.live y = true → (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A →
      (𝓟 n).A.X.x.e.headValid y = true → flOk win setF waitH (fun j => 𝓟 j) n y = true →
      win (𝓟 n).A.X.x.e ≠ none)
    (hacks : ∀ n y f, P.live y = true →
      (∀ t', t' < n → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A → (𝓟 n).A.X.x.e.headValid y = true →
      waitH (𝓟 n).A.X.x.e y = some f → FlagAcks win setF waitH (fun j => 𝓟 j) n f) :
    (∀ t y, P.live y = true → IsWB y (𝓟 t).A.X.x.e →
      (𝓟 t).A.X.x.e.now ≤ (𝓟 t).A.X.rel y + Rr y t + 2) ∧
    (∀ p z, (𝓟 p).A.tmo win z = true → (𝓟 p).A.X.x.e.now + 1 ≤ (𝓟 p).A.X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A →
      ((𝓟 n).A.armed y = true ∨ (𝓟 n).A.X.rel y + lat y n ≤ (𝓟 n).A.X.x.e.now) →
      (𝓟 n).A.X.x.e.headValid y = true) :=
  closeA_joint_rel_t_PR4F P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwinH
    (fun n l hw => absurd hw (by rw [hwd0]; decide)) hpk hnt h0 h0rel h0a h0reb hwin hb K S m G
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
    (hwsP_of_flags P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 Rr setF
      waitH hwsF hacks)

end run

#print axioms fcnt_ge
#print axioms flOk_noWait
#print axioms flagWait_open_of_acks
#print axioms flagWait_open_of_FlagAcks
#print axioms closeA_joint_rel_t_iL
#print axioms hwsP_of_global
#print axioms hwsP_of_flags
#print axioms flags_trivial
#print axioms closeA_joint_rel_t_PR4F
#print axioms closeA_joint_rel_t_PSHF

end JLane
