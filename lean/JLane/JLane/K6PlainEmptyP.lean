import JLane.K6NoSwapP
/-!
# a2/dstar re-host, R3 (g) -- a plain ARM edge with an EMPTY head (hK1 dropped)

`hhead_P` took `hK1`: the head is valid at a plain ARM's edge cycle `f`. The sim (contracts lane,
TASK 4, 12-24) shows it FALSE on the clean RTL, two ways:

* (A) the post-ARM word is captured on the edge's own clock: head invalid at `f`, valid at `f + 1`;
* (B) an FT ARM times out and falls through to a plain ARM: `sq_n` is cleared, the capture is
  dropped, the post-ARM fetch waits on the port round robin -- the head is still empty at `f + 1`.

The plain-edge branch is split on the head at `f + 1`:

* **valid at `f + 1`** (covers (A)): the restart at `f + 1` as before (`hCp`), now without `hK1`;
* **empty at `f + 1`** (covers (B)), `head_plain_emptyP`: the refill window (`RefillWinP`, the
  fields of `NoSwapWinP` without the release distance) bounds the wait by `pc1_headP`: the head
  is valid at some `s ≤ f + 1 + 23 + B`. Before `s` the lane is not late (`hLe`: the edge word's
  lateness covers the window from the edge). From the first such `s` the stretch restarts with
  the certificate `hCe` (start at `s`, holding at least one word).

`plain_start_terms_at`: the certificate's start terms at a restart `s ≥ f + 1` after a plain edge
at `f`, `s = f + 1` being the held case (`K6PlainP.plain_start_terms`).

`hhead_PE` / `closeA_joint_rel_t_PSE` are `hhead_P` / `closeA_joint_rel_t_PS` with `hK1` replaced
by `hwinE`, `hLe`, `hCe`. `pc1_headP`'s flush premise now reads `j < 23 + B` (it never used the
last index), so the window fits inside a no-event stretch ending at `f + 1 + 23 + B`.
-/
namespace JLane

/-- Below the least index where a Boolean holds, it is false. -/
theorem before_first_false (g : Nat → Bool) (a c0 : Nat)
    (hmin : ∀ j, j < c0 → ¬g (a + j) = true) : ∀ j, a ≤ j → j < a + c0 → g j = false := by
  intro j h1 h2
  have h3 := hmin (j - a) (Nat.sub_lt_left_of_lt_add h1 h2)
  rw [Nat.add_sub_of_le h1] at h3
  cases h : g j
  · rfl
  · exact absurd h h3

/-- The least valid index is no later than any valid index the refill gives. -/
theorem first_le_fill (g : Nat → Bool) (a t W c0 : Nat) (hc0 : c0 ≤ t - a)
    (hmin : ∀ j, j < c0 → ¬g (a + j) = true)
    (hfill : a + W ≤ t → ∃ c, c ≤ W ∧ g (a + c) = true) : a + c0 ≤ a + W := by
  rcases Nat.lt_or_ge t (a + W) with hsm | hfit
  · clear hmin hfill
    omega
  · obtain ⟨c, hc, hv⟩ := hfill hfit
    rcases Nat.lt_or_ge c c0 with hlt | hge
    · exact absurd hv (hmin c hlt)
    · clear hmin hfill hv
      omega

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)
  (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)

local notation "𝓟" j:max =>
  runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B0

/-- `ts` never drops off an end (RTL-side run). -/
theorem runP_ts_step_q (y : Lane) (n : Nat) (he : (𝓟 n).ends win y = false) :
    (𝓟 n).A.X.x.e.ts y ≤ (𝓟 (n + 1)).A.X.x.e.ts y := by
  obtain ⟨hp, ht, hf, _⟩ := noendP (𝓟 n) win y he
  rw [runBPR6_succ, stepBPR6_ts_gen]
  simp only [hp, ht, hf, Bool.false_eq_true, ↓reduceIte]
  exact tsNext_ge P _ y

/-- **No writeback of `y` while its head stays empty after a plain edge**: at `f + 1` and
`f + 2` the lane, armed at `f`, is not mid-dispatch; later a writeback needs a decision two cycles
before, which needs a valid head. -/
theorem noWB_plain_empty (h0 : (𝓟 0).A.X.x.e.st = .idle) (y : Lane) (f : Nat)
    (hpe : (𝓟 f).pe y = true) (n : Nat) (hn1 : f + 1 ≤ n)
    (hemp : ∀ j, f + 1 ≤ j → j + 2 ≤ n → (𝓟 j).A.X.x.e.headValid y = false) :
    ¬IsWB y (𝓟 n).A.X.x.e := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  have ha : (𝓟 f).A.armed y = true := by
    have h := hpe
    unfold EngBP.pe EngBA.hit at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1
  have hnm := runP_notmid P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun h0 y f ha
  intro hw
  by_cases h1 : n = f + 1
  · subst h1
    exact hnm ⟨by rw [hw.1]; decide, hw.2⟩
  by_cases h2 : n = f + 2
  · subst h2
    have hp := runP_wb_prev P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y (f + 1) hw
    exact hnm ⟨by rw [hp.1]; decide, hp.2⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hd := runP_wb_dec P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y m hw
  have hv : (𝓟 m).A.X.x.e.headValid y = true := hd.2.2
  rw [hemp m (by omega) (by omega)] at hv
  cases hv

/-- **A stretch's conditions hold on any later sub-stretch.** -/
theorem stretchR_shift (y : Lane) (a T s : Nat)
    (h : StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y a T)
    (has : a ≤ s) (hsT : s ≤ a + T) :
    StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y s
      (a + T - s) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · have := h1 (s - a + n) (by omega)
    rwa [show a + (s - a + n) = s + n by omega] at this
  · have := h2 (s - a + n) (by omega)
    rwa [show a + (s - a + n) = s + n by omega] at this
  · have := h3 (s - a + n) (by omega)
    rwa [show a + (s - a + n) = s + n by omega] at this

/-- **The refill window after a plain edge** from cycle `a` (= edge + 1) with budget `B`:
`NoSwapWinP`'s fields without the release distance -- a buffered word is not an edge word
(`bedge`), no issue for `y` while its head is empty carries the edge tag (`pett` = the RTL's
`pedge`), a tagged, unkilled capture of `y` **while its head is empty** meets an empty spare, and
the charge over `23 + B` cycles is at most `B` (branch_budget's B, slot charge included).

Field (iii) is asked only while `y`'s head is empty, as (ii) is (12-25): once the head has
refilled, the lane runs on and may loop back to an FT ARM whose edge word is captured tagged into
the buffer behind a full spare (sim: plain1_t2, B ≥ 13, window index 35) -- normal operation, and
the refill argument (`pc1_headP`'s `hbuf`) only reads the field under an empty head. It is asked
only of unkilled captures: the buffer step (`buf_bad6`) reads it only through `tcB`, which is
unkilled. In that form it is a THEOREM after a plain edge (`plain_capP`: a tagged unkilled capture
of `y` finds `y`'s head valid), so the closures ask only `RefillWin3P` (fields (i), (ii), (iv)) and
build the rest with `hwinE_of3P`. -/
def RefillWinP (y : Lane) (a B : Nat) : Prop :=
  ((𝓟 a).A.X.x.buf y = true → (𝓟 a).A.X.bedge y = false) ∧
  (∀ j, j < 23 + B → (𝓟 (a + j)).A.X.x.e.headValid y = false →
      (𝓟 (a + j)).A.X.x.e.pst = .scan →
      (portNextB (P.haltP (𝓟 (a + j)).halt) usb sreq (𝓟 (a + j)).A.X.base).pst ≠ .scan →
      (portNextB (P.haltP (𝓟 (a + j)).halt) usb sreq (𝓟 (a + j)).A.X.base).pl = y →
      pett (𝓟 (a + j)).A.X.x.e.now = false) ∧
  (∀ j, j < 23 + B → (𝓟 (a + j)).A.X.x.e.headValid y = false →
      (𝓟 (a + j)).A.X.pedge = true → (𝓟 (a + j)).A.X.pkill = false →
      Hit y (𝓟 (a + j)).A.X.x.e → (𝓟 (a + j)).A.X.x.e.spareValid y = false) ∧
  chargeSumP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y a (23 + B) ≤ B

/-- **The refill window's asked fields**: `RefillWinP` less field (iii), which `hwinE_of3P`
proves (12-25). (i) a buffered word is not an edge word, (ii) no tagged issue for `y` while its
head is empty, (iv) the charge over `23 + B` cycles is at most `B`. -/
def RefillWin3P (y : Lane) (a B : Nat) : Prop :=
  ((𝓟 a).A.X.x.buf y = true → (𝓟 a).A.X.bedge y = false) ∧
  (∀ j, j < 23 + B → (𝓟 (a + j)).A.X.x.e.headValid y = false →
      (𝓟 (a + j)).A.X.x.e.pst = .scan →
      (portNextB (P.haltP (𝓟 (a + j)).halt) usb sreq (𝓟 (a + j)).A.X.base).pst ≠ .scan →
      (portNextB (P.haltP (𝓟 (a + j)).halt) usb sreq (𝓟 (a + j)).A.X.base).pl = y →
      pett (𝓟 (a + j)).A.X.x.e.now = false) ∧
  chargeSumP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y a (23 + B) ≤ B

/-- **RefillWinP's field (iii) proved** (12-25): after a plain edge of `y` at `f` with no event of
`y` on `(f, t)`, a tagged, unkilled capture of `y` finds `y`'s head valid (`plain_capP`), so under
an empty head there is none, and the field holds vacuously. The closures' `hwinE` is built from
`RefillWin3P`. -/
theorem hwinE_of3P (h0 : (𝓟 0).A.X.x.e.st = .idle) (h0p : B0.A.X.x.e.pst = .scan)
    (hT : ∀ y j, P.live y = true →
      TagRun P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y j)
    (hpk : ∀ n l, (𝓟 n).parks isPark l = false)
    (hftA : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      (𝓟 j).A.arms P isArm y = true)
    (hftFT : ∀ y j, P.live y = true → ftwt (𝓟 j).A.X.x.e.now y = true →
      isFT (𝓟 j).A.X.base = true)
    (Bc : Lane → Nat)
    (hwinE3 : ∀ y t f, P.live y = true → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = false → f + 1 + (23 + Bc y) ≤ t →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      RefillWin3P P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
        (Bc y)) :
    ∀ y t f, P.live y = true → (𝓟 f).pe y = true →
      (𝓟 (f + 1)).A.X.x.e.headValid y = false → f + 1 + (23 + Bc y) ≤ t →
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      RefillWinP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
        (Bc y) := by
  intro y t f hy hpe he1 hfit hev
  obtain ⟨h1, h2, h4⟩ := hwinE3 y t f hy hpe he1 hfit hev
  refine ⟨h1, h2, fun j hj hh hp hk hH => ?_, h4⟩
  have hv := plain_capP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
    h0 h0p hT hpk hftA hftFT y t f hy hpe hev (f + 1 + j) (by omega) (by omega) hH.1 hH.2 hp hk
  rw [hh] at hv
  cases hv

/-- **The refill after an empty-head plain edge**: the refill window from `f + 1`, inside a
no-event stretch, puts a valid head at some `f + 1 + c`, `c ≤ 23 + B` (`pc1_headP`). -/
theorem plain_refillP (y : Lane) (hy : P.live y = true)
    (Bc f t : Nat) (he1 : (𝓟 (f + 1)).A.X.x.e.headValid y = false)
    (hev : ∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false)
    (hS : StretchR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (f + 1)
      (t - (f + 1)))
    (hwin : RefillWinP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y
      (f + 1) Bc)
    (hfit : f + 1 + (23 + Bc) ≤ t) (hyh : ∀ j, j < t → (𝓟 j).halt y = false) :
    ∃ c, c ≤ 23 + Bc ∧ (𝓟 (f + 1 + c)).A.X.x.e.headValid y = true :=
  pc1_headP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y hy
    (f + 1) Bc (fun j hj => hyh _ (by omega)) (fun j hj => hS.2.1 j (by omega))
    (fun j hj => flP_of_ends _ win y (hev _ (by omega) (by omega)).1) he1 hwin.1 hwin.2.1
    hwin.2.2.1 hwin.2.2.2

/-- **Never late before the refill**: after an empty-head plain edge, a head empty on all of
`[f + 1, t]` with no event of `y` on `(f, t)` leaves `y` not yet late at `t`, given the edge
word's lateness `hLe` and the refill (`hfill`, when the window fits). -/
theorem plain_empty_noneP (h0 : (𝓟 0).A.X.x.e.st = .idle) (y : Lane) (lat : Nat → Nat) (Bc : Nat)
    (hlat : ∀ n, ¬IsRet P y (𝓟 n).A.X.base.e → (𝓟 n).A.hit y = false → lat (n + 1) = lat n)
    (f t : Nat) (hft : f + 1 ≤ t) (hpe : (𝓟 f).pe y = true)
    (hev : ∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false)
    (hfill : f + 1 + (23 + Bc) ≤ t →
      ∃ c, c ≤ 23 + Bc ∧ (𝓟 (f + 1 + c)).A.X.x.e.headValid y = true)
    (hLe : 24 + Bc ≤ (𝓟 f).rOff y + lat (f + 1))
    (hE : ∀ i, i ≤ t - (f + 1) → ¬(𝓟 (f + 1 + i)).A.X.x.e.headValid y = true)
    (hlate : (𝓟 t).A.X.rel y + lat t ≤ (𝓟 t).A.X.x.e.now) : False := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  have hE' : ∀ j, f + 1 ≤ j → j ≤ t → (𝓟 j).A.X.x.e.headValid y = false := by
    intro j h1 h2
    have := hE (j - (f + 1)) (by omega)
    rw [show f + 1 + (j - (f + 1)) = j by omega] at this
    cases h : (𝓟 j).A.X.x.e.headValid y
    · rfl
    · exact absurd h this
  have hnf : ¬(f + 1 + (23 + Bc) ≤ t) := by
    intro hfit
    obtain ⟨c, hc, hv⟩ := hfill hfit
    rw [hE' (f + 1 + c) (by omega) (by omega)] at hv
    cases hv
  -- the release and the lateness are carried from `f + 1` to `t`
  have hcarry : ∀ i, f + 1 + i ≤ t →
      (𝓟 (f + 1)).A.X.rel y ≤ (𝓟 (f + 1 + i)).A.X.rel y ∧ lat (f + 1 + i) = lat (f + 1) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨Nat.le_refl _, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have he := (hev (f + 1 + i) (by omega) (by omega)).1
      have hr := (runP_rel_step_q P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y
        (f + 1 + i) he).1
      have hnw := noWB_plain_empty P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett
        kt B0 h0 y f hpe (f + 1 + i) (by omega) (fun j h1 h2 => hE' j h1 (by omega))
      have hnr : ¬IsRet P y (𝓟 (f + 1 + i)).A.X.base.e := fun h => by
        have := isWB_of_ret P y _ h
        rw [base_e] at this
        exact hnw this
      have hl := hlat (f + 1 + i) hnr (hitP_of_ends _ win y he)
      rw [show f + 1 + (i + 1) = f + 1 + i + 1 by omega]
      exact ⟨Nat.le_trans ih1 hr, hl.trans ih2⟩
  obtain ⟨hrel, hlt⟩ := hcarry (t - (f + 1)) (by omega)
  rw [show f + 1 + (t - (f + 1)) = t by omega] at hrel hlt
  have hhit : (𝓟 f).A.hit y = true := by
    have h := hpe
    unfold EngBP.pe at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  have hr1 := runP_rel_hit P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y f hhit
  have hnt := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun t
  have hnf' := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun f
  simp only at hr1 hnt hnf'
  omega

/-- **The restart at any `s ∈ [f + 1, t]`** with the head valid at `s`, the stretch conditions
from `f + 1` and the certificate from `s`. -/
theorem plain_restart_atP (hnh : ∀ n l, (𝓟 n).halt l = false)
    (hok : SReqB P sreq) (y : Lane) (hy : P.live y = true) (lat Rr Zc : Nat → Nat) (Bc : Nat)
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
    (hlate : (𝓟 t).A.X.rel y + lat t ≤ (𝓟 t).A.X.x.e.now) :
    (𝓟 t).A.X.x.e.headValid y = true := by
  have hS' := stretchR_shift P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
    B0 y (f + 1) (t - (f + 1)) s hS hfs (by omega)
  rw [show f + 1 + (t - (f + 1)) - s = t - s by omega] at hS'
  exact head_stretch_certR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
    hnh hok y hy lat Rr Zc Bc hlat s t hst hv (fun j h1 h2 => hev j (by omega) h2) hS' hC IHw hlate

/-- **The head after a plain edge with an empty head** (case (B)). `y`'s plain edge at `f`, its
head empty at `f + 1`, no event of `y` on `(f, t)`, waiting and late at `t`: the head is valid at
`t`. The refill window (`hwin`, asked only when it fits before `t`) refills the head by
`f + 1 + 23 + B` (`pc1_headP`); before that `y` is not late (`hLe`: the edge word's lateness covers
the window from the edge, release `now f + rOff`); from the first valid cycle `s` the certificate
`hCe` restarts the stretch. -/
theorem head_plain_emptyP (h0 : (𝓟 0).A.X.x.e.st = .idle) (hnh : ∀ n l, (𝓟 n).halt l = false)
    (hok : SReqB P sreq) (y : Lane) (hy : P.live y = true) (lat Rr Zc : Nat → Nat) (Bc : Nat)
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
    (hlate : (𝓟 t).A.X.rel y + lat t ≤ (𝓟 t).A.X.x.e.now) :
    (𝓟 t).A.X.x.e.headValid y = true := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  -- the refill: when the window fits before `t`, the head is valid inside it
  have hfill : f + 1 + (23 + Bc) ≤ t →
      ∃ c, c ≤ 23 + Bc ∧ (𝓟 (f + 1 + c)).A.X.x.e.headValid y = true := fun hfit =>
    plain_refillP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y hy
      Bc f t he1 hev hS (hwin hfit) hfit (fun j _ => hnh j y)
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
    exact plain_restart_atP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
      hnh hok y hy lat Rr Zc Bc hlat f t (f + 1 + c0) (Nat.le_add_right _ _)
      hst hv0 hev hS (hCe (f + 1 + c0) (Nat.lt_add_of_pos_right hc0p) hst hcb hemp hv0)
      IHw hlate
  · exact (plain_empty_noneP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
      h0 y lat Bc hlat f t hft hpe hev hfill hLe hE hlate).elim

/-- **The certificate's start terms at a restart `s ≥ f + 1` after a plain edge at `f`** (no end
of `y` on `(f, s + T)`): the sufficient conditions at the first retirement `w0` (start holding
one word) give `CertCR.hZS0` / `hHS0` on the stretch from `s`:
`DSTAR + B + (s - (f + 1)) ≤ off + rb w0 + Z w0 + 2` and
`HEAD_SLACK + B + (s - (f + 1)) ≤ off + gp w0 + L w0 + 2`. At `s = f + 1` (the held case) these
are `K6PlainP.plain_start_terms`'; after an empty-head edge `s - (f + 1) ≤ 23 + B`. -/
theorem plain_start_terms_at (y : Lane) (f s T B : Nat) (Z L rb : Nat → Nat)
    (hpe : (𝓟 f).pe y = true) (hfs : f + 1 ≤ s)
    (hev : ∀ j, f < j → j < s + T → (𝓟 j).ends win y = false)
    (hZp : ∀ w0, w0 < T → IsRet P y (𝓟 (s + w0)).A.X.base.e →
      cntT (fun n => (𝓟 (s + n)).A.X.base) (fun z => IsRet P y z.e) w0 = 0 →
      (𝓟 s).A.X.base.held y = 1 →
      DSTAR + B + (s - (f + 1)) ≤ (𝓟 f).off y + rb w0 + Z w0 + 2)
    (hHp : ∀ w0, w0 < T → IsRet P y (𝓟 (s + w0)).A.X.base.e →
      cntT (fun n => (𝓟 (s + n)).A.X.base) (fun z => IsRet P y z.e) w0 = 0 →
      (𝓟 s).A.X.base.held y = 1 →
      HEAD_SLACK + B + (s - (f + 1)) ≤
        (𝓟 f).off y + gpT P y (fun n => (𝓟 (s + n)).A.X.base) w0 + L w0 + 2) :
    (∀ w0, w0 < T → IsRet P y ((fun n => (𝓟 (s + n)).A.X.base) w0).e →
      cntT (fun n => (𝓟 (s + n)).A.X.base) (fun z => IsRet P y z.e) w0 = 0 →
      ((fun n => (𝓟 (s + n)).A.X.base) 0).held y = 1 →
      ((fun n => (𝓟 (s + n)).A.X.base) 0).e.now + DSTAR + B ≤
        (((fun n => (𝓟 (s + n)).A.X.base) w0).e.ts y + rb w0) + Z w0 + 3) ∧
    (∀ w0, w0 < T → IsRet P y ((fun n => (𝓟 (s + n)).A.X.base) w0).e →
      cntT (fun n => (𝓟 (s + n)).A.X.base) (fun z => IsRet P y z.e) w0 = 0 →
      ((fun n => (𝓟 (s + n)).A.X.base) 0).held y = 1 →
      ((fun n => (𝓟 (s + n)).A.X.base) 0).e.now + HEAD_SLACK + B + rb w0 ≤
        (((fun n => (𝓟 (s + n)).A.X.base) w0).e.ts y + rb w0) +
          gpT P y (fun n => (𝓟 (s + n)).A.X.base) w0 + L w0 + 3) := by
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  have hts := runP_ts_plain P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y f hpe
  have hns := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun s
  have hnf := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun f
  simp only at hts hns hnf
  have hmono : ∀ i, f + 1 + i < s + T →
      (𝓟 (f + 1)).A.X.x.e.ts y ≤ (𝓟 (f + 1 + i)).A.X.x.e.ts y := by
    intro i
    induction i with
    | zero => intro _; exact Nat.le_refl _
    | succ i ih =>
      intro hi
      have := runP_ts_step_q P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
        y (f + 1 + i) (hev _ (by omega) (by omega))
      rw [show f + 1 + (i + 1) = f + 1 + i + 1 by omega]
      exact Nat.le_trans (ih (by omega)) this
  refine ⟨fun w0 hw hr hc hh => ?_, fun w0 hw hr hc hh => ?_⟩
  · have h1 := hZp w0 hw hr hc (by simpa using hh)
    have h2 := hmono (s + w0 - (f + 1)) (by omega)
    rw [show f + 1 + (s + w0 - (f + 1)) = s + w0 by omega] at h2
    simp only [base_e, Nat.add_zero]
    omega
  · have h1 := hHp w0 hw hr hc (by simpa using hh)
    have h2 := hmono (s + w0 - (f + 1)) (by omega)
    rw [show f + 1 + (s + w0 - (f + 1)) = s + w0 by omega] at h2
    simp only [base_e, Nat.add_zero]
    omega

/-- **`hhead`'s unarmed half on the RTL-side run without `hK1`.** `hhead_P` with the plain-edge
branch split on the head at `f + 1`: valid -- the restart at `f + 1` (`hCp`); empty --
`head_plain_emptyP` (`hwinE`, `hLe`, `hCe`). -/
theorem hhead_PE (h0 : (𝓟 0).A.X.x.e.st = .idle) (hnh : ∀ n l, (𝓟 n).halt l = false)
    (hok : SReqB P sreq) (lat Rr : Lane → Nat → Nat)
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
      exact head_stretch_certR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
        B0 hnh hok y hy (lat y) (Rr y) (Zc y) (Bc y) (hlat y) 0 t (Nat.zero_le t) (hH0 y hy)
        (fun j _ h2 => hq j h2) (hS0 y t hy hq) (hC0 y t hy hq) IHy hlate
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
          B0 y f (hftA y f hy hw) hend (hnh (f + 1) y)
        have hm : ∀ m, f + 1 + m ≤ t → (𝓟 (f + 1 + m)).A.armed y = true := by
          intro m
          induction m with
          | zero => intro _; exact ha1
          | succ m ih =>
            intro hm
            rw [show f + 1 + (m + 1) = f + 1 + m + 1 by omega]
            exact armedP_keep P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
              B0 y (f + 1 + m) (ih (by omega)) (hq _ (by omega) (by omega)).1 (hnh _ y)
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
              have h2 := hnh (f + 1) y
              simp only at h
              rw [h2] at h
              cases h
          cases hv1 : (𝓟 (f + 1)).A.X.x.e.headValid y with
          | true =>
            -- (A): the head valid at `f + 1` -- the restart there
            exact head_stretch_certR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett
              kt B0 hnh hok y hy (lat y) (Rr y) (Zc y) (Bc y) (hlat y) (f + 1) t (by omega) hv1
              (fun j h1 h2 => hq j (by omega) h2) (hSp y t f hy (by omega) hpe hq)
              (hCp y t f hy (by omega) hpe hv1 hq) IHy hlate
          | false =>
            -- (B): the head empty at `f + 1` -- the refill window, then the restart
            exact head_plain_emptyP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett
              kt B0 h0 hnh hok y hy (lat y) (Rr y) (Zc y) (Bc y) (hlat y) f t (by omega) hpe hv1 hq
              (hSp y t f hy (by omega) hpe hq) (fun hfit => hwinE y t f hy hpe hv1 hfit hq)
              (hLe y f hy hpe hv1)
              (fun s h1 h2 h3 h4 h5 => hCe y t f s hy hpe hv1 h1 h2 h3 h4 h5 hq) IHy hlate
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
          exact head_stretch_certR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett
            kt B0 hnh hok y hy (lat y) (Rr y) (Zc y) (Bc y) (hlat y) (f + 3) t (by omega) (hv3 hf2)
            (fun j h1 h2 => hq j (by omega) h2) (hSf y t f hy (by omega) hfl hq)
            (hCf y t f hy (by omega) hfl hq) IHy hlate

/-- **`closeA_joint_rel_t_PS` without `hK1`**: the closure's three conclusions on the RTL-side
run, `hhead` by `hhead_PE` (the plain-edge branch split on the head at `f + 1`), the stretch
conditions by `stretchR_firstP` / `stretchR_flushP` / `stretchR_plainP_ns`, the armed half by
`hArm_of_winP`. New premises against `closeA_joint_rel_t_PS`: `hwinE` (the refill window after an
empty-head plain edge), `hLe` (the edge word's lateness covers it), `hCe` (the certificate from
the first valid cycle); `hCp` now asked only when the head is valid at `f + 1`. -/
theorem closeA_joint_rel_t_PSE (h0 : (𝓟 0).A.X.x.e.st = .idle)
    (hnh : ∀ n l, (𝓟 n).halt l = false)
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
  closeA_joint_rel_t_P P win usb sreq isArm edge isFT offW ntW isPark hdW (fun n => 𝓟 n)
    (isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0)
    hnh hpk hnt h0 h0rel h0a h0reb hwin hb hws K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK
    notmo hut nD GD hspanD hGD hSD
    (hhead_PE P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0 hnh hok lat
      Rr hlat hftA hedge hH0
      (stretchR_firstP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0p
        hk0 hW hT hn0)
      (stretchR_flushP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0p
        hk0 hW hT)
      (stretchR_plainP_ns P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
        h0 h0p hk0 hW hT hpk hftA hftFT hnsE)
      Bc Zc hC0 hCf hCp
      (hwinE_of3P P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0 h0p hT
        hpk hftA hftFT Bc hwinE) hLe hCe
      (hArm_of_winP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0 h0a
        hW (fun n l _ => hnh n l) Rr hwinP))

end

#print axioms before_first_false
#print axioms first_le_fill
#print axioms runP_ts_step_q
#print axioms noWB_plain_empty
#print axioms stretchR_shift
#print axioms hwinE_of3P
#print axioms plain_refillP
#print axioms plain_empty_noneP
#print axioms plain_restart_atP
#print axioms head_plain_emptyP
#print axioms plain_start_terms_at
#print axioms hhead_PE
#print axioms closeA_joint_rel_t_PSE

end JLane
