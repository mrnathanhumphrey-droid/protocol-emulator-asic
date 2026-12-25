import JLane.K6StretchP
import JLane.K6ArmHeadP
/-!
# a2/dstar re-host, R3 (f) -- the armed window's refill on the RTL-side run (`hNS`)

`K6ArmHeadP.hArm_of_NS` reduces `hhead_P`'s armed half to one premise per arming, `hNS`: by the
release, the head was valid at some cycle of the armed window. K6 proves it from the arming
writeback `x` behind the armed cycle: swapped (head valid at `x + 1`) or S3b's no-swap window
(`K6KeepTmo.NoSwapWin6`), where `K6Ready.pc1_headT6` refills the head within `23 + B`
(`K6Wait.port_waitT6`: the round-robin rank plus the charges). Here the same on `runBPR6`:

* `stP_head` / `stP_buf` / `stP_portOf` / `stP_clean` -- the RTL step's head, buffer, port and the
  `Clean` predicate are `stepBK6`'s for the RTL's call;
* run-indexed one-step lemmas (`good_hitR`, `buf_loadR`, `buf_badR`, `cleanR`, `scan_after_capR`,
  `phi_stepR`, `empty_stepR`) -- K6Ready's / K6Wait's, the flush set `B.fl`;
* `chargeSumP` -- the charge to `y` over `n` RTL cycles from `a` (`chargeB` per cycle on the RTL's
  program `P.haltP halt`, as `chargeSumT6`; R4: no `hnh` here -- `port_waitP` / `pc1_headP` ask `y`
  not halted on the window, `hNS_of_winP` / `hArm_of_winP` ask `hah`, armed lanes not halted); `port_waitP`, `pc1_wait_boundP`, **`pc1_headP`** -- S3a / S3b on the RTL run;
* `NoSwapWinP` -- `NoSwapWin6` on the RTL run; **`hNS_of_winP`** -- `hNS` from each arming
  window: swapped (head valid at `x + 1`) or `NoSwapWinP` to the release (the release is flat
  while armed, `runP_rel_step_q`, so `t - (x + 1)` is past `23 + B`).

A plain arming and a park are windows like an FT arming here: the window premise is asked per
arming of any kind (`arms || parks`), as `hNS` is.
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)
  (wd ftw : Lane → Bool) (pet : Bool) (k : Lane → Nat) (B : EngBP)

local notation "𝓢" => stepBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW

theorem stP_head (l : Lane) :
    (𝓢 wd ftw pet k B).A.X.x.e.headValid l =
      (stepBK6 P (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k
        B.A.X).x.e.headValid l := by
  rfl

theorem stP_buf (l : Lane) :
    (𝓢 wd ftw pet k B).A.X.x.buf l =
      (stepBK6 P (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.buf l := by
  rfl

theorem stP_portOf :
    portOf (𝓢 wd ftw pet k B).A.X.x.e =
      portOf (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X).x.e := by
  rfl

theorem stP_clean (y : Lane) :
    Clean (𝓢 wd ftw pet k B).A.X y =
      Clean (stepBK6 (P.haltP B.halt) (winA win B.mask) usb sreq ftw (B.fl win) (B.tmo win) pet k B.A.X) y := by
  rfl

end

section run
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)
  (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)

local notation "𝓟" j:max =>
  runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B0

/-- **The charge to `y` over `n` RTL cycles from `a`.** -/
def chargeSumP (y : Lane) : Nat → Nat → Nat
  | _, 0 => 0
  | a, n + 1 => chargeB (P.haltP (𝓟 a).halt) usb sreq y (𝓟 a).A.X.base + chargeSumP y (a + 1) n

theorem chargeSumP_add (y : Lane) : ∀ (i a m : Nat),
    chargeSumP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y a (i + m)
      = chargeSumP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y a i
        + chargeSumP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y
          (a + i) m
  | 0, a, m => by simp [chargeSumP]
  | i + 1, a, m => by
    rw [show i + 1 + m = (i + m) + 1 by omega]
    show chargeB (P.haltP (𝓟 a).halt) usb sreq y (𝓟 a).A.X.base + chargeSumP P win usb sreq isArm edge isFT offW ntW
        isPark hdW wdt ftwt pett kt B0 y (a + 1) (i + m) =
      (chargeB (P.haltP (𝓟 a).halt) usb sreq y (𝓟 a).A.X.base + chargeSumP P win usb sreq isArm
        edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y (a + 1) i) + _
    rw [chargeSumP_add y i (a + 1) m, show a + 1 + i = a + (i + 1) by omega]
    omega

theorem good_hitR (n : Nat) (hW : Wf6 (𝓟 n).A.X) (y : Lane)
    (hh : (𝓟 n).A.X.x.e.headValid y = false) (hfl : (𝓟 n).fl win y = false)
    (hH : Hit y (𝓟 n).A.X.x.e) (hk : (𝓟 n).A.X.pkill = false) (hpe : (𝓟 n).A.X.pedge = false) :
    (𝓟 (n + 1)).A.X.x.e.headValid y = true := by
  rw [runBPR6_succ, stP_head P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ]
  exact good_hit6 P _ usb sreq _ _ _ _ _ _ hW y hh hfl hH hk hpe

theorem buf_loadR (n : Nat) (hW : Wf6 (𝓟 n).A.X) (y : Lane)
    (hh : (𝓟 n).A.X.x.e.headValid y = false) (hbf : (𝓟 n).A.X.x.buf y = true)
    (hbe : (𝓟 n).A.X.bedge y = false) (hfl : (𝓟 n).fl win y = false) :
    (𝓟 (n + 1)).A.X.x.e.headValid y = true := by
  rw [runBPR6_succ, stP_head P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ]
  exact buf_load6 P _ usb sreq _ _ _ _ _ _ hW y hh hbf hbe hfl

theorem buf_badR (n : Nat) (y : Lane) (hh : (𝓟 n).A.X.x.e.headValid y = false)
    (hb : (𝓟 n).A.X.x.buf y = false) (hfl : (𝓟 n).fl win y = false)
    (hsp : (𝓟 n).A.X.pedge = true → (𝓟 n).A.X.pkill = false → Hit y (𝓟 n).A.X.x.e →
      (𝓟 n).A.X.x.e.spareValid y = false) :
    (𝓟 (n + 1)).A.X.x.buf y = false := by
  rw [runBPR6_succ, stP_buf P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ]
  exact buf_bad6 P _ usb sreq _ _ _ _ _ _ y hh hb hfl hsp

theorem cleanR (n : Nat) (hW : Wf6 (𝓟 n).A.X) (y : Lane) (hfl : (𝓟 n).fl win y = false)
    (hC : Clean (𝓟 n).A.X y)
    (hpet : (𝓟 n).A.X.x.e.pst = .scan →
      (portNextB (P.haltP (𝓟 n).halt) usb sreq (𝓟 n).A.X.base).pst ≠ .scan →
      (portNextB (P.haltP (𝓟 n).halt) usb sreq (𝓟 n).A.X.base).pl = y →
      pett (𝓟 n).A.X.x.e.now = false) :
    Clean (𝓟 (n + 1)).A.X y := by
  rw [runBPR6_succ, stP_clean P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ]
  exact clean_step6 (P.haltP (𝓟 n).halt) _ usb sreq _ _ _ _ _ _ hW y hfl hC hpet

theorem scan_after_capR (n : Nat) (hc : (𝓟 n).A.X.x.e.pst = .cap) :
    (𝓟 (n + 1)).A.X.x.e.pst = .scan := by
  rw [runBPR6_succ, stP_pst P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ]
  exact cap_to_scan _ usb sreq _ (by rw [base_e]; exact hc)

/-- **The rank along the RTL run** while `y`'s head and buffer stay empty (`port_waitT6`). -/
theorem port_waitP (y : Lane) (hy : P.live y = true) : ∀ (n a : Nat),
    (∀ j, j < n → (𝓟 (a + j)).halt y = false) →
    (∀ j, j < n → Wf6 (𝓟 (a + j)).A.X) →
    (∀ j, j < n → (𝓟 (a + j)).fl win y = false) →
    (𝓟 a).A.X.x.e.headValid y = false → (𝓟 a).A.X.x.buf y = false →
    (∀ i, i < n → ¬Hit y (𝓟 (a + i)).A.X.x.e) →
    phi y (portOf (𝓟 (a + n)).A.X.x.e) + n
      ≤ phi y (portOf (𝓟 a).A.X.x.e)
        + chargeSumP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y a n
  | 0, a, _, _, _, _, _, _ => by simp [chargeSumP]
  | n + 1, a, hyh, hW, hfl, hh, hb, hnH => by
    have hW0 : Wf6 (𝓟 a).A.X := hW 0 (Nat.succ_pos n)
    have hf0 : (𝓟 a).fl win y = false := hfl 0 (Nat.succ_pos n)
    have hn0 : ¬Hit y (𝓟 a).A.X.x.e := hnH 0 (Nat.succ_pos n)
    have hS := runBPR6_succ P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt a B0
    have hy' : (P.haltP (𝓟 a).halt).live y = true := by
      show (P.live y && !(𝓟 a).halt y) = true
      have h0h : (𝓟 a).halt y = false := hyh 0 (Nat.succ_pos n)
      rw [hy, h0h]; rfl
    have hstep := phi_step6 (P.haltP (𝓟 a).halt) (winA win (𝓟 a).mask) usb sreq
      (ftwt (𝓟 a).A.X.x.e.now) ((𝓟 a).fl win) ((𝓟 a).tmo win) (pett (𝓟 a).A.X.x.e.now)
      (kt (𝓟 a).A.X.x.e.now) (𝓟 a).A.X y hy' (Engine.want_of_head _ _ hh) hb hn0
    have he := empty_step6 P (winA win (𝓟 a).mask) usb sreq (ftwt (𝓟 a).A.X.x.e.now)
      ((𝓟 a).fl win) ((𝓟 a).tmo win) (pett (𝓟 a).A.X.x.e.now) (kt (𝓟 a).A.X.x.e.now) (𝓟 a).A.X hW0
      y hh hb hf0 hn0
    have hp1 : portOf (𝓟 (a + 1)).A.X.x.e = portOf (stepBK6 (P.haltP (𝓟 a).halt) (winA win (𝓟 a).mask) usb sreq
        (ftwt (𝓟 a).A.X.x.e.now) ((𝓟 a).fl win) ((𝓟 a).tmo win) (pett (𝓟 a).A.X.x.e.now)
        (kt (𝓟 a).A.X.x.e.now) (𝓟 a).A.X).x.e := by
      rw [hS]; exact stP_portOf P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ 
    have hh1 : (𝓟 (a + 1)).A.X.x.e.headValid y = false := by
      rw [hS, stP_head P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ]
      exact he.1
    have hb1 : (𝓟 (a + 1)).A.X.x.buf y = false := by
      rw [hS, stP_buf P win usb sreq isArm edge isFT offW ntW isPark hdW _ _ _ _ _ ]
      exact he.2
    have ih := port_waitP y hy n (a + 1)
      (fun j hj => by rw [show a + 1 + j = a + (j + 1) by omega]; exact hyh (j + 1) (by omega))
      (fun j hj => by rw [show a + 1 + j = a + (j + 1) by omega]; exact hW (j + 1) (by omega))
      (fun j hj => by rw [show a + 1 + j = a + (j + 1) by omega]; exact hfl (j + 1) (by omega))
      hh1 hb1
      (fun i hi => by rw [show a + 1 + i = a + (i + 1) by omega]; exact hnH (i + 1) (by omega))
    rw [show a + 1 + n = a + (n + 1) by omega, hp1] at ih
    show _ ≤ _ + (chargeB (P.haltP (𝓟 a).halt) usb sreq y (𝓟 a).A.X.base + chargeSumP P win usb sreq isArm edge isFT
      offW ntW isPark hdW wdt ftwt pett kt B0 y (a + 1) n)
    omega

/-- **The wait bound** on the RTL run: no capture of `y` for `n` cycles forces
`n ≤ 22 + the charges`. -/
theorem pc1_wait_boundP (y : Lane) (hy : P.live y = true) (n a : Nat)
    (hyh : ∀ j, j < n → (𝓟 (a + j)).halt y = false)
    (hW : ∀ j, j < n → Wf6 (𝓟 (a + j)).A.X)
    (hfl : ∀ j, j < n → (𝓟 (a + j)).fl win y = false)
    (hh : (𝓟 a).A.X.x.e.headValid y = false) (hb : (𝓟 a).A.X.x.buf y = false)
    (hnH : ∀ i, i < n → ¬Hit y (𝓟 (a + i)).A.X.x.e) :
    n ≤ 22 + chargeSumP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y a n := by
  have h := port_waitP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y hy
    n a hyh hW hfl hh hb hnH
  have h2 := phi_le y (portOf (𝓟 a).A.X.x.e)
  omega

/-- **PC+1 in the head within `23 + B`** of the window's start on the RTL run (`pc1_headT6`). -/
theorem pc1_headP (y : Lane) (hy : P.live y = true) (a B : Nat)
    (hyh : ∀ j, j < 23 + B → (𝓟 (a + j)).halt y = false)
    (hW : ∀ j, j ≤ 23 + B → Wf6 (𝓟 (a + j)).A.X)
    (hfl : ∀ j, j < 23 + B → (𝓟 (a + j)).fl win y = false)
    (hh : (𝓟 a).A.X.x.e.headValid y = false)
    (hb0 : (𝓟 a).A.X.x.buf y = true → (𝓟 a).A.X.bedge y = false)
    (hpet : ∀ j, j < 23 + B → (𝓟 (a + j)).A.X.x.e.headValid y = false →
      (𝓟 (a + j)).A.X.x.e.pst = .scan →
      (portNextB (P.haltP (𝓟 (a + j)).halt) usb sreq (𝓟 (a + j)).A.X.base).pst ≠ .scan →
      (portNextB (P.haltP (𝓟 (a + j)).halt) usb sreq (𝓟 (a + j)).A.X.base).pl = y →
      pett (𝓟 (a + j)).A.X.x.e.now = false)
    (hsp : ∀ j, j < 23 + B → (𝓟 (a + j)).A.X.x.e.headValid y = false →
      (𝓟 (a + j)).A.X.pedge = true → (𝓟 (a + j)).A.X.pkill = false → Hit y (𝓟 (a + j)).A.X.x.e →
      (𝓟 (a + j)).A.X.x.e.spareValid y = false)
    (hB : chargeSumP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y a
      (23 + B) ≤ B) :
    ∃ c, c ≤ 23 + B ∧ (𝓟 (a + c)).A.X.x.e.headValid y = true := by
  rcases bounded_dec (fun c => (𝓟 (a + c)).A.X.x.e.headValid y = true) (23 + B) with hx | hE
  · exact hx
  exfalso
  have hE' : ∀ c, c ≤ 23 + B → (𝓟 (a + c)).A.X.x.e.headValid y = false := fun c hc => by
    cases h : (𝓟 (a + c)).A.X.x.e.headValid y
    · rfl
    · exact absurd h (hE c hc)
  have hb0' : (𝓟 a).A.X.x.buf y = false := by
    cases h : (𝓟 a).A.X.x.buf y
    · rfl
    · exfalso
      have h1 : (𝓟 (a + 1)).A.X.x.e.headValid y = false := hE' 1 (by omega)
      rw [buf_loadR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 a
        (hW 0 (by omega)) y hh h (hb0 h) (hfl 0 (by omega))] at h1
      exact Bool.noConfusion h1
  have hbuf : ∀ c, c ≤ 23 + B → (𝓟 (a + c)).A.X.x.buf y = false := by
    intro c
    induction c with
    | zero => intro _; exact hb0'
    | succ c ih =>
      intro hc
      exact buf_badR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
        (a + c) y (hE' c (by omega)) (ih (by omega)) (hfl c (by omega)) (hsp c (by omega) (hE' c (by omega)))
  have hgood : ∀ c, c < 23 + B → Clean (𝓟 (a + c)).A.X y → ¬Hit y (𝓟 (a + c)).A.X.x.e := by
    intro c hc hC hH
    obtain ⟨hpe, hk0⟩ := hC (by rw [hH.1]; decide) hH.2
    have h1 : (𝓟 (a + c + 1)).A.X.x.e.headValid y = false := hE' (c + 1) (by omega)
    rw [good_hitR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 (a + c)
      (hW c (by omega)) y (hE' c (by omega)) (hfl c (by omega)) hH hk0 hpe] at h1
    exact Bool.noConfusion h1
  have hcl : ∀ b, Clean (𝓟 (a + b)).A.X y →
      ∀ c, b ≤ c → c ≤ 23 + B → Clean (𝓟 (a + c)).A.X y := by
    intro b hCb c hbc hc
    induction c with
    | zero =>
      have : b = 0 := by omega
      subst this; exact hCb
    | succ c ih =>
      rcases Nat.lt_or_ge b (c + 1) with hlt | hge
      · have hCc := ih (by omega) (by omega)
        exact cleanR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
          (a + c) (hW c (by omega)) y (hfl c (by omega)) hCc (hpet c (by omega) (hE' c (by omega)))
      · have : b = c + 1 := by omega
        subst this; exact hCb
  have hrem : ∀ (p : Port), p.pst ≠ .scan → p.pl = y → phi y p ≤ 2 := by
    intro p hs hl
    unfold phi
    rw [if_pos ⟨hs, hl⟩]
    cases h : p.pst <;> simp [rem]
  by_cases hC0 : Clean (𝓟 a).A.X y
  · have hnH : ∀ i, i < 23 + B → ¬Hit y (𝓟 (a + i)).A.X.x.e :=
      fun i hi => hgood i hi (hcl 0 hC0 i (by omega) (by omega))
    have := pc1_wait_boundP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
      y hy (23 + B) a hyh (fun j hj => hW j (by omega)) (fun j hj => hfl j (by omega)) hh hb0' hnH
    omega
  · have hfly : (𝓟 a).A.X.x.e.pst ≠ .scan ∧ (𝓟 a).A.X.x.e.pl = y := by
      by_cases hs : (𝓟 a).A.X.x.e.pst = .scan
      · exact absurd (fun h _ => absurd hs h) hC0
      · by_cases hl : (𝓟 a).A.X.x.e.pl = y
        · exact ⟨hs, hl⟩
        · exact absurd (fun _ h => absurd h hl) hC0
    have hp1 := hrem (portOf (𝓟 a).A.X.x.e) hfly.1 hfly.2
    rcases bounded_dec (fun i => Hit y (𝓟 (a + i)).A.X.x.e) (22 + B) with hx | hno
    · obtain ⟨i1, hi1, hH1, hmin⟩ := bounded_least (fun i => Hit y (𝓟 (a + i)).A.X.x.e) (22 + B) hx
      clear hx
      have hw1 := port_waitP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
        y hy i1 a (fun j hj => hyh j (by omega)) (fun j hj => hW j (by omega)) (fun j hj => hfl j (by omega)) hh hb0' hmin
      have hsc : (𝓟 (a + i1 + 1)).A.X.x.e.pst = .scan :=
        scan_after_capR P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
          (a + i1) hH1.1
      have hC1 : Clean (𝓟 (a + (i1 + 1))).A.X y := fun hs => absurd hsc hs
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show i1 + 1 ≤ 23 + B by omega)
      have hnH2 : ∀ i, i < m → ¬Hit y (𝓟 (a + i1 + 1 + i)).A.X.x.e := fun i hi => by
        rw [show a + i1 + 1 + i = a + (i1 + 1 + i) by omega]
        exact hgood (i1 + 1 + i) (by omega) (hcl (i1 + 1) hC1 _ (by omega) (by omega))
      have hw2 := port_waitP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
        y hy m (a + i1 + 1)
        (fun j hj => by rw [show a + i1 + 1 + j = a + (i1 + 1 + j) by omega]; exact hyh _ (by omega))
        (fun j hj => by rw [show a + i1 + 1 + j = a + (i1 + 1 + j) by omega]; exact hW _ (by omega))
        (fun j hj => by rw [show a + i1 + 1 + j = a + (i1 + 1 + j) by omega]; exact hfl _ (by omega))
        (hE' (i1 + 1) (by omega)) (hbuf (i1 + 1) (by omega)) hnH2
      have hp2 := phi_le_19 y (portOf (𝓟 (a + i1 + 1)).A.X.x.e) (Or.inl hsc)
      have hsplit := chargeSumP_add P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett
        kt B0 y i1 a (m + 1)
      have hsplit2 : chargeSumP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt
          B0 y (a + i1) (m + 1) = chargeB (P.haltP (𝓟 (a + i1)).halt) usb sreq y (𝓟 (a + i1)).A.X.base
            + chargeSumP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y
              (a + i1 + 1) m := rfl
      rw [show i1 + (m + 1) = 23 + B by omega] at hsplit
      omega
    · have hnH : ∀ i, i < 23 + B → ¬Hit y (𝓟 (a + i)).A.X.x.e := fun i hi => hno i (by omega)
      have := port_waitP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
        y hy (23 + B) a hyh (fun j hj => hW j (by omega)) (fun j hj => hfl j (by omega)) hh hb0' hnH
      omega

/-- **S3b's no-swap window on the RTL run** from cycle `a`, `d` cycles to the release:
`NoSwapWin6`'s fields with the RTL run's states and charge. -/
def NoSwapWinP (y : Lane) (a B d : Nat) : Prop :=
  23 + B < d ∧ (𝓟 a).A.X.x.e.headValid y = false ∧
  ((𝓟 a).A.X.x.buf y = true → (𝓟 a).A.X.bedge y = false) ∧
  (∀ j, j < 23 + B → (𝓟 (a + j)).A.X.x.e.headValid y = false →
      (𝓟 (a + j)).A.X.x.e.pst = .scan →
      (portNextB (P.haltP (𝓟 (a + j)).halt) usb sreq (𝓟 (a + j)).A.X.base).pst ≠ .scan →
      (portNextB (P.haltP (𝓟 (a + j)).halt) usb sreq (𝓟 (a + j)).A.X.base).pl = y →
      pett (𝓟 (a + j)).A.X.x.e.now = false) ∧
  (∀ j, j < 23 + B → (𝓟 (a + j)).A.X.pedge = true → Hit y (𝓟 (a + j)).A.X.x.e →
      (𝓟 (a + j)).A.X.x.e.spareValid y = false) ∧
  chargeSumP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y a (23 + B) ≤ B

/-- **`hNS` from each arming window** on the RTL run (`head_armed_wait6`'s window step): the
arming at `x` (an ARM's writeback or a park) swapped -- the head valid at `x + 1` -- or met the
no-swap window to the release (`NoSwapWinP` with `d = rel - now` at `x + 1`). The release is flat
while armed, so a released cycle `t` of the window is past `x + 1 + 23 + B`, and `pc1_headP`'s
refill lands inside the window. Plug into `hArm_of_NS`. -/
theorem hNS_of_winP (h0 : (𝓟 0).A.X.x.e.st = .idle) (hW : ∀ j, Wf6 (𝓟 j).A.X)
    (hah : ∀ n l, (𝓟 n).A.armed l = true → (𝓟 n).halt l = false)
    (hwinP : ∀ y x t, P.live y = true → x < t →
      ((𝓟 x).A.arms P isArm y || (𝓟 x).parks isPark y) = true →
      (∀ j, x < j → j ≤ t → (𝓟 j).A.armed y = true) → (𝓟 t).A.X.rel y ≤ (𝓟 t).A.X.x.e.now →
      (𝓟 (x + 1)).A.X.x.e.headValid y = true ∨
      ∃ B, NoSwapWinP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y
        (x + 1) B ((𝓟 (x + 1)).A.X.rel y - (𝓟 (x + 1)).A.X.x.e.now)) :
    ∀ y x t, P.live y = true → x < t →
      ((𝓟 x).A.arms P isArm y || (𝓟 x).parks isPark y) = true →
      (∀ j, x < j → j ≤ t → (𝓟 j).A.armed y = true) → (𝓟 t).A.X.rel y ≤ (𝓟 t).A.X.x.e.now →
      ∃ c, x < c ∧ c ≤ t ∧ (𝓟 c).A.X.x.e.headValid y = true := by
  intro y x t hy hxt hm harm hrel
  have hRun := isRun_runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0
  rcases hwinP y x t hy hxt hm harm hrel with hv | ⟨B, hd, hh, hb0, hpet, hsp, hB⟩
  · exact ⟨x + 1, by omega, by omega, hv⟩
  · -- no end of `y` on `[x + 1, t)`: armed at the next cycle
    have hend : ∀ n, x < n → n < t → (𝓟 n).ends win y = false := fun n h1 h2 => by
      obtain ⟨hh', ht'⟩ := runP_ends_false P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun
        y n (harm (n + 1) (by omega) (by omega))
      unfold EngBP.ends
      rw [hh', ht']
      rfl
    -- the release is flat over the window
    have hflat : ∀ i, x + 1 + i ≤ t → (𝓟 (x + 1 + i)).A.X.rel y = (𝓟 (x + 1)).A.X.rel y := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have he := hend (x + 1 + i) (by omega) (by omega)
        have hnw : ¬IsWB y (𝓟 (x + 1 + i)).A.X.x.e := fun hw => by
          have := runP_armed_wb P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun h0 y
            (x + 1 + i) hw
          rw [harm (x + 1 + i) (by omega) (by omega)] at this
          cases this
        have hq := (runP_rel_step_q P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun y
          (x + 1 + i) he).2 hnw
        rw [show x + 1 + (i + 1) = x + 1 + i + 1 by omega]
        exact hq.trans (ih (by omega))
    have hr := hflat (t - (x + 1)) (by omega)
    rw [show x + 1 + (t - (x + 1)) = t by omega] at hr
    have hnt := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun t
    have hnx := runP_now P win usb sreq isArm edge isFT offW ntW isPark hdW _ hRun (x + 1)
    have hd' : 23 + B < t - (x + 1) := by
      simp only at hnt hnx
      omega
    obtain ⟨c, hc, hv⟩ := pc1_headP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett
      kt B0 y hy (x + 1) B (fun j hj => hah _ y (harm _ (by omega) (by omega))) (fun j _ => hW _)
      (fun j hj => flP_of_ends _ win y (hend _ (by omega) (by omega))) hh hb0 hpet (fun j hj _ hp _ hH => hsp j hj hp hH) hB
    exact ⟨x + 1 + c, by omega, by omega, hv⟩

/-- **`hhead_P`'s armed half from the arming windows** on the RTL run: `hArm_of_NS` with `hNS`
from `hNS_of_winP`. -/
theorem hArm_of_winP (h0 : (𝓟 0).A.X.x.e.st = .idle) (h0a : ∀ l, (𝓟 0).A.armed l = false)
    (hW : ∀ j, Wf6 (𝓟 j).A.X) (hah : ∀ n l, (𝓟 n).A.armed l = true → (𝓟 n).halt l = false)
    (Rr : Lane → Nat → Nat)
    (hwinP : ∀ y x t, P.live y = true → x < t →
      ((𝓟 x).A.arms P isArm y || (𝓟 x).parks isPark y) = true →
      (∀ j, x < j → j ≤ t → (𝓟 j).A.armed y = true) → (𝓟 t).A.X.rel y ≤ (𝓟 t).A.X.x.e.now →
      (𝓟 (x + 1)).A.X.x.e.headValid y = true ∨
      ∃ B, NoSwapWinP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 y
        (x + 1) B ((𝓟 (x + 1)).A.X.rel y - (𝓟 (x + 1)).A.X.x.e.now)) :
    ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 t).A.X.x.e.st = .idle → WaitE win y (𝓟 t).A → (𝓟 t).A.armed y = true →
      (𝓟 t).A.X.x.e.headValid y = true :=
  hArm_of_NS P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0 h0a Rr
    (hNS_of_winP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0 hW hah
      hwinP)

/-- **`closeA_joint_rel_t_PH` with the stretch conditions and the armed half discharged**: `hS0`
/ `hSf` / `hSp` by `stretchR_firstP` / `stretchR_flushP` / `stretchR_plainP_ns` (from `TagProvP`,
`Wf6`, the start, `hftFT`, `hnsE`), `hArm` by `hArm_of_winP` (from the per-arming window `hwinP`).
Still premised: `hK1` (head at a plain edge -- FALSE on the RTL per sim 12-24; superseded by
`K6PlainEmptyP.closeA_joint_rel_t_PSE`, which drops it),
`hedge`, `hH0`, `hftA`, the certificates `hC0` / `hCf` / `hCp`, `runI_of_P`'s `hnh` / `hpk` /
`hnt`, and the closure's numeric premises. -/
theorem closeA_joint_rel_t_PS (h0 : (𝓟 0).A.X.x.e.st = .idle)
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
    (hK1 : ∀ y f, P.live y = true → (𝓟 f).pe y = true → (𝓟 f).A.X.x.e.headValid y = true)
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
      (∀ j, f < j → j < t → (𝓟 j).ends win y = false ∧ ftwt (𝓟 j).A.X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => (𝓟 n).A)) usb sreq y (fun n => (𝓟 (f + 1 + n)).A.X.base)
        (t - (f + 1)) (Bc y) (fun n => Rr y (f + 1 + n)) (fun n => Zc y (f + 1 + n))
        (fun n => lat y (f + 1 + n + 1)) (fun n => rbitA (𝓟 (f + 1 + n)).A y))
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
  closeA_joint_rel_t_PH P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0
    hnh hpk hnt h0rel h0a h0reb hwin hb hws K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK notmo hut
    nD GD hspanD hGD hSD hok hftA hedge hK1 hH0
    (stretchR_firstP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0p
      hk0 hW hT hn0)
    (stretchR_flushP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0p
      hk0 hW hT)
    (stretchR_plainP_ns P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0
      h0p hk0 hW hT hpk hftA hftFT hnsE)
    Bc Zc hC0 hCf hCp
    (hArm_of_winP P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 h0 h0a hW
      (fun n l _ => hnh n l) Rr hwinP)

end run

#print axioms stP_head
#print axioms stP_portOf
#print axioms stP_clean
#print axioms chargeSumP_add
#print axioms good_hitR
#print axioms buf_loadR
#print axioms buf_badR
#print axioms cleanR
#print axioms scan_after_capR
#print axioms port_waitP
#print axioms pc1_wait_boundP
#print axioms pc1_headP
#print axioms hNS_of_winP
#print axioms hArm_of_winP
#print axioms closeA_joint_rel_t_PS

end JLane
