import JLane.K6Edf
/-!
# a2/dstar (12-24) -- D* on the shipped (v2) dispatcher, on K6's armed run

`DStar.dstar` / `DStar39.dstar39` are about the earlier dispatcher model (a winner with an empty
head stalls every lane; the prefetch serves the winner). On v2 the dispatcher never picks a lane
whose head is empty (`pe_engine.v` `ready_hd = rdy_rel & l_actv[hix]`), so a missing word delays
only its own lane, and **J = 1 means: whenever the lane waits released, its head is valid**.

This file states that on K6's armed run (`runBT6`, the model of record), with the response bound
PROVED in the same induction (`K6Edf.closeA_joint_rel_edf`), not assumed:

* **`certCR_on_time`** -- the stretch certificate `CertCR` with lateness 0 and chain value `Z = Rr`
  holds as soon as, between consecutive retirements, the release moves by `Rr x - Rr x2 + D* + B`
  (throughput, `hthr`) and the next gap covers `Rr + 26 + B` (latency, `hlat2`), the stretch
  holds no no-prefetch (branch) word and starts with both slots full.
* **`certCR_two_part`** -- the same from the two-part rule in closed form: a constant response
  `R0`, no rebase, consecutive retirements at least `d` apart and every gap at least `d`, with
  `d ≥ D* + B` and `2d ≥ R0 + 26 + B`. `B` is the certificate's per-victim port charge
  (`chargeSumT`: other lanes' slot fetches -- an ARM's next two words -- and branch-1 refills,
  `L_REFILL` each, per `23 + B` window); it is a premise (`hB`), as in every closure of record.
* **`dstar_k6`** -- the two-part rule on the run: every live lane whose certificate is on time
  (lateness 0) has its head valid whenever it waits released. Premises: `closeA_joint_rel_edf`'s
  with `lat = 0` and `Zc = Rr`.
* **`dstar20_k6`** -- the numbers: equal relative deadlines, every delay `≥ 20`, no
  arming (no edge, no timeout): `K = 15`, `S = 0`, `m = 1`, `Rr = 14`, `G = 20`, and the EDF span
  rule `ds + 14 + 2 ≤ ds + 20` holds. With `B = 0` the two-part rule is `20 ≥ 20`, `40 ≥ 40`.
  The span fact (`hspan`, `G = 20`) and the on-time certificate (`hC0` / `hCf`) are premises.
* **`edf_sched_sat`** -- one concrete scheduler (EDF over live, released, head-valid lanes)
  meets `hwin`, (b′), `NamesReadyValid` and `EdfLe` together: the scheduler premises are not
  vacuous.

What is NOT discharged here, stated: the certificate's run-side fields (`hB`, the spacing facts
`hrd` / `hgp` of `certCR_two_part` on each stretch) and the run invariants the closure of record
also takes (`hW`, `hT`, `hC0` / `hCf`, `hwinA`, `hspan`, `hspanD`). See README "D* on v2".
-/
namespace JLane

section cert
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (y : Lane) (τ : Nat → EngB)

/-- **The on-time certificate.** `CertCR` with chain value `Z = Rr` and lateness `L = 0`, from the
D* conditions between consecutive retirements. -/
theorem certCR_on_time (T B : Nat) (Rr L rb : Nat → Nat) (hL0 : ∀ x, L x = 0)
    (hB : ∀ a m, a + m ≤ T → m ≤ 23 + B → chargeSumT P usb sreq y τ a m ≤ B)
    (hnpf : ∀ x, x < T → IsRet P y (τ x).e → ¬NpfAt y (τ x).e)
    (hfull : (τ 0).held y = 2)
    (hthr : ∀ x x2, x2 < T → ConsecT P y τ x x2 →
      Rr x + DSTAR + B + ((τ x).e.ts y + rb x) ≤ ((τ x2).e.ts y + rb x2) + Rr x2)
    (hlat2 : ∀ x x2, x2 < T → ConsecT P y τ x x2 →
      Rr x + HEAD_SLACK + B + ((τ x).e.ts y + rb x) + rb x2
        ≤ ((τ x2).e.ts y + rb x2) + gpT P y τ x2) :
    CertCR P win usb sreq y τ T B Rr Rr L rb where
  hB := hB
  hZ0 := fun _ _ _ => Nat.le_refl _
  hZF := fun x hx hr hn => absurd hn (hnpf x hx hr)
  hZC := fun x x2 hx hc => hthr x x2 hx hc
  hZS0 := fun _ _ _ _ h1 => by omega
  hHD := fun x hx hr hn => absurd hn (hnpf x hx hr)
  hHN := fun x x2 hx hc => by
    have h1 := hlat2 x x2 hx hc
    have h2 := hL0 x2
    omega
  hHS0 := fun _ _ _ _ h1 => by omega

/-- **The two-part rule, closed form.** Constant response `R0`, no rebase, consecutive
retirements at least `d` apart in release, every gap at least `d`: `d ≥ D* + B` and
`2d ≥ R0 + 26 + B` give the on-time certificate. Also taken: the port budget `hB` (at most `B`
charged in every `23 + B` window), no branch word retiring on the stretch (`hnpf`) and both
slots full at its start (`hfull`). -/
theorem certCR_two_part (T B R0 d : Nat) (Rr L rb : Nat → Nat) (hL0 : ∀ x, L x = 0)
    (hR : ∀ x, Rr x = R0) (hrb : ∀ x, rb x = 0)
    (hB : ∀ a m, a + m ≤ T → m ≤ 23 + B → chargeSumT P usb sreq y τ a m ≤ B)
    (hnpf : ∀ x, x < T → IsRet P y (τ x).e → ¬NpfAt y (τ x).e)
    (hfull : (τ 0).held y = 2)
    (hrd : ∀ x x2, x2 < T → ConsecT P y τ x x2 → (τ x).e.ts y + d ≤ (τ x2).e.ts y)
    (hgp : ∀ x, x < T → d ≤ gpT P y τ x)
    (hd : DSTAR + B ≤ d) (hl : R0 + HEAD_SLACK + B ≤ 2 * d) :
    CertCR P win usb sreq y τ T B Rr Rr L rb :=
  certCR_on_time P win usb sreq y τ T B Rr L rb hL0 hB hnpf hfull
    (fun x x2 hx hc => by
      have h1 := hrd x x2 hx hc
      have h2 := hR x
      have h3 := hR x2
      have h4 := hrb x
      have h5 := hrb x2
      omega)
    (fun x x2 hx hc => by
      have h1 := hrd x x2 hx hc
      have h2 := hR x
      have h4 := hrb x
      have h5 := hrb x2
      have h6 := hgp x2 hx
      have h7 : DSTAR = 20 := dstar_val
      have h8 : HEAD_SLACK = 26 := head_slack_val
      omega)

/-- The two-part rule's arithmetic at D* = 20: `B = 0`, `R0 = 14`, `d = 20`. -/
theorem two_part_at_dstar : DSTAR + 0 ≤ 20 ∧ 14 + HEAD_SLACK + 0 ≤ 2 * 20 := by decide

/-- ... and it is tight: at `R0 = 15` (one more cycle of response) `d = 20` fails the latency half. -/
theorem two_part_tight : ¬(15 + HEAD_SLACK + 0 ≤ 2 * 20) := by decide

end cert

/-! ### Satisfiability: an EDF scheduler meeting every scheduler premise at once -/

/-- One step of the argmin over candidates (ties keep the earlier lane, as the RTL's tree). -/
def edfStep (key : Lane → Nat) (cand : Lane → Bool) (acc : Option Lane) (l : Lane) :
    Option Lane :=
  if cand l = true then
    match acc with
    | none => some l
    | some w => if key l < key w then some l else some w
  else acc

theorem edfStep_cand (key : Lane → Nat) (cand : Lane → Bool) (acc : Option Lane) (l : Lane)
    (h : ∀ w, acc = some w → cand w = true) :
    ∀ w, edfStep key cand acc l = some w → cand w = true := by
  intro w hw
  unfold edfStep at hw
  by_cases hl : cand l = true
  · rw [if_pos hl] at hw
    cases acc with
    | none =>
      dsimp only at hw
      cases hw
      exact hl
    | some a =>
      dsimp only at hw
      by_cases hk : key l < key a
      · rw [if_pos hk] at hw
        cases hw
        exact hl
      · rw [if_neg hk] at hw
        exact h w hw
  · rw [if_neg hl] at hw
    exact h w hw

/-- The step's result is no worse than the lane it looked at (when a candidate) ... -/
theorem edfStep_le_l (key : Lane → Nat) (cand : Lane → Bool) (acc : Option Lane) (l : Lane)
    (hl : cand l = true) : ∃ a, edfStep key cand acc l = some a ∧ key a ≤ key l := by
  unfold edfStep
  rw [if_pos hl]
  cases acc with
  | none => exact ⟨l, rfl, Nat.le_refl _⟩
  | some w =>
    by_cases hk : key l < key w
    · exact ⟨l, by dsimp only; rw [if_pos hk], Nat.le_refl _⟩
    · exact ⟨w, by dsimp only; rw [if_neg hk], by omega⟩

/-- ... and no worse than what it held. -/
theorem edfStep_le_acc (key : Lane → Nat) (cand : Lane → Bool) (acc : Option Lane) (l : Lane)
    (a : Lane) (ha : acc = some a) : ∃ a', edfStep key cand acc l = some a' ∧ key a' ≤ key a := by
  subst ha
  unfold edfStep
  by_cases hl : cand l = true
  · rw [if_pos hl]
    by_cases hk : key l < key a
    · exact ⟨l, by dsimp only; rw [if_pos hk], by omega⟩
    · exact ⟨a, by dsimp only; rw [if_neg hk], Nat.le_refl _⟩
  · rw [if_neg hl]
    exact ⟨a, rfl, Nat.le_refl _⟩

theorem edfFold_spec (key : Lane → Nat) (cand : Lane → Bool) :
    ∀ (ls : List Lane) (acc : Option Lane), (∀ w, acc = some w → cand w = true) →
      ∀ w, ls.foldl (edfStep key cand) acc = some w →
        cand w = true ∧ (∀ u, u ∈ ls → cand u = true → key w ≤ key u) ∧
          (∀ a, acc = some a → key w ≤ key a)
  | [], acc, h, w, hw => by
    simp only [List.foldl] at hw
    refine ⟨h w hw, ⟨fun u hu _ => by simp at hu, fun a ha => ?_⟩⟩
    rw [hw] at ha
    cases ha
    exact Nat.le_refl _
  | l :: ls, acc, h, w, hw => by
    simp only [List.foldl] at hw
    obtain ⟨hc, hls, hacc⟩ := edfFold_spec key cand ls (edfStep key cand acc l)
      (edfStep_cand key cand acc l h) w hw
    refine ⟨hc, fun u hu hcu => ?_, fun a ha => ?_⟩
    · rcases List.mem_cons.mp hu with h1 | hu'
      · rw [h1] at hcu
        obtain ⟨a, ha, hle⟩ := edfStep_le_l key cand acc l hcu
        have := hacc a ha
        rw [h1]
        omega
      · exact hls u hu' hcu
    · obtain ⟨a', ha', hle⟩ := edfStep_le_acc key cand acc l a ha
      have := hacc a' ha'
      omega

theorem edfFold_some (key : Lane → Nat) (cand : Lane → Bool) :
    ∀ (ls : List Lane) (acc : Option Lane), (acc ≠ none ∨ ∃ u, u ∈ ls ∧ cand u = true) →
      ls.foldl (edfStep key cand) acc ≠ none
  | [], acc, h => by
    simp only [List.foldl]
    rcases h with h | ⟨u, hu, _⟩
    · exact h
    · cases hu
  | l :: ls, acc, h => by
    simp only [List.foldl]
    apply edfFold_some key cand ls
    rcases h with h | ⟨u, hu, hcu⟩
    · left
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h
      obtain ⟨a', ha', _⟩ := edfStep_le_acc key cand acc l a ha
      rw [ha']
      exact Option.some_ne_none a'
    · rcases List.mem_cons.mp hu with h1 | hu'
      · left
        rw [h1] at hcu
        obtain ⟨a, ha, _⟩ := edfStep_le_l key cand acc l hcu
        rw [ha]
        exact Option.some_ne_none a
      · right
        exact ⟨u, hu', hcu⟩

/-- **A concrete EDF scheduler**: in an idle cycle, the live, released, head-valid lane with the
earliest absolute deadline `ts + ds` (ties to the lowest index); otherwise none. -/
def winEdf (P : Program) (ds : Lane → Nat) (e : Engine) : Option Lane :=
  if e.st = .idle then (List.finRange K).foldl (edfStep (fun l => e.ts l + ds l) (satCand P e)) none
  else none

theorem winEdf_cand (P : Program) (ds : Lane → Nat) (e : Engine) (w : Lane)
    (h : winEdf P ds e = some w) :
    satCand P e w = true ∧ ∀ u, satCand P e u = true → e.ts w + ds w ≤ e.ts u + ds u := by
  unfold winEdf at h
  split at h
  · obtain ⟨hc, hls, -⟩ := edfFold_spec (fun l => e.ts l + ds l) (satCand P e) (List.finRange K)
      none (fun _ h => by cases h) w h
    exact ⟨hc, fun u hu => hls u (List.mem_finRange u) hu⟩
  · cases h

/-- **The scheduler premises of `closeA_joint_rel_edf` are satisfiable together**: `winEdf` meets
(b′), `NamesReadyValid`, `hwin` and `EdfLe` at once, for every program and every deadline map. -/
theorem edf_sched_sat (P : Program) (ds : Lane → Nat) :
    ∃ win : Engine → Option Lane, BPrimeWin win ∧ NamesReadyValid P win ∧
      (∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now) ∧ EdfLe P ds win := by
  refine ⟨winEdf P ds, ?_, ?_, ?_, ?_⟩
  · intro e w h
    have hc := (winEdf_cand P ds e w h).1
    simp [satCand] at hc
    exact hc.2
  · intro y e hst hr hv h
    unfold winEdf at h
    rw [if_pos hst] at h
    have hy : satCand P e y = true := by
      simp [satCand, hr.1, hr.2, hv]
    exact edfFold_some (fun l => e.ts l + ds l) (satCand P e) (List.finRange K) none
      (Or.inr ⟨y, List.mem_finRange y, hy⟩) h
  · intro e w h
    have hc := (winEdf_cand P ds e w h).1
    simp [satCand] at hc
    exact ⟨hc.1.1, hc.1.2⟩
  · intro e w u h _ hr hv
    have hu : satCand P e u = true := by
      simp [satCand, hr.1, hr.2, hv]
    exact (winEdf_cand P ds e w h).2 u hu

#print axioms certCR_on_time
#print axioms certCR_two_part
#print axioms edf_sched_sat

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (A0 : EngBA)

local notation "𝓡" j:max => runBT6 P win usb sreq isArm edge ftwt pett kt j A0

/-- **D* on v2, the two-part rule** (a2/dstar). On K6's armed run, with the response bound proved
in the same induction (`closeA_joint_rel_edf`), every live lane whose stretch certificate is ON
TIME -- `CertCR` with lateness 0 and chain value `Rr` (`hC0`, `hCf`; `certCR_on_time` /
`certCR_two_part` give it from `d ≥ D* + B` and `2d ≥ Rr + 26 + B`) -- has its head valid at
every idle cycle where it waits released: **J = 1**. Premises: `closeA_joint_rel_edf`'s with
`lat = 0`, `Zc = Rr`; nothing else. -/
theorem dstar_k6 (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (K S : Lane → Nat) (Rr : Lane → Nat → Nat)
    (hRr : ∀ y t, IsWB y (𝓡 t).X.x.e → K y ≤ Rr y t + 1)
    (hRrT : ∀ y f t, (𝓡 f).tmo win y = true → f < t → IsWB y (𝓡 t).X.x.e →
      (∀ j, f < j → j < t → ¬IsWB y (𝓡 j).X.x.e) → K y ≤ Rr y t)
    (hgap : ∀ y x, IsWB y (𝓡 x).X.x.e →
      Rr y x + 3 + (if (𝓡 x).X.reb y = true then 1 else 0)
        ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y ∨
      ((𝓡 x).arms P isArm y = true ∧
        ∀ j, x < j → (∀ i, x ≤ i → i ≤ j → (𝓡 i).hit y = false) → (𝓡 j).tmo win y = false))
    (ds : Lane → Nat) (hedf : EdfLe P ds win) (m G : Lane → Lane → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hspan : ∀ y z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + Rr z x + 2) →
      (𝓡 x1).X.rel z + G y z ≤ (𝓡 (x1 + n)).X.rel z)
    (hGe : ∀ y z n, z ≠ y → IsWB z (𝓡 n).X.x.e → ds y + Rr z n + 2 ≤ ds z + G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (𝓡 n).armed z = true → notmo (𝓡 n) z = true →
      (𝓡 n).X.x.e.now < (𝓡 n).X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (𝓡 p1).endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => 𝓡 n) p1 n →
      (𝓡 (p1 + n)).endsT win notmo z = true →
      (𝓡 (p1 + 1)).X.rel z + GD y z ≤ (𝓡 (p1 + n)).X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
    (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan) (hk0 : A0.X.pkill = false)
    (hW : ∀ j, Wf6 (𝓡 j).X)
    (hT : ∀ y j, P.live y = true →
      TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
        (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ y j, P.live y = true → ftwt (𝓡 j).X.x.e.now y = true → (𝓡 j).arms P isArm y = true)
    (hedge : ∀ y f, P.live y = true → (𝓡 f).ends win y = true →
      (𝓡 f).X.base.hasEdge y (kt (𝓡 f).X.x.e.now y) = true)
    (hn0 : ∀ y, P.live y = true →
      A0.X.x.e.headValid y = false → A0.X.sedge y (!A0.X.x.e.sel y) = false)
    (hH0 : ∀ y, P.live y = true → A0.X.base.held y = 1 ∨ A0.X.base.held y = 2)
    (Bc : Lane → Nat)
    (hC0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (Rr y) (Rr y) (fun _ => 0) (fun n => rbitA (𝓡 n) y))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun n => Rr y (f + 3 + n)) (fun n => Rr y (f + 3 + n))
        (fun _ => 0) (fun n => rbitA (𝓡 (f + 3 + n)) y))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ y n, P.live y = true → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
      (𝓡 n).X.x.e.headValid y = true := by
  intro y n hy hst hwt
  exact head_rel_K6_edf P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
    K S (fun _ _ => 0) Rr (fun _ _ _ _ => rfl) hRr hRrT hgap ds hedf m G hm1 hspan hGe hK notmo hut nD
    GD hspanD hGD hSD hok h0p hk0 hW hT hft hedge hn0 hH0 Bc Rr hC0 hCf hwinA y n hy hst hwt
    (Or.inr (by
      obtain ⟨hr, -, -⟩ := hwt
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) hr))

/-- **D* = 20 on v2** (a2/dstar): equal relative deadlines `D0`, every lane spaced at `d ≥ 20`
(`hdly`), no arming on the run (`hnoend`, `hnotmo`: no edge and no timeout ever). The numbers:
window `K = 15` (`3·4 + 0 + 3`), response `Rr = 14`, one decision per other lane per window
(`m = 1`) by the EDF span rule `D0 + 14 + 2 ≤ D0 + 20` (one writeback of a lane moves its release
by 20: `hspan`, a premise). The certificate on time (`hC0`, `hCf` with `Z = Rr = 14`, `L = 0`) is
also a premise, at any budget `Bc`. `certCR_two_part` would give it at `B = 0` (`20 ≥ D* + 0`,
`40 ≥ 14 + 26 + 0`), but only from run facts this theorem does not discharge: the budget `hB` at
`B = 0`, the spacing facts `hrd` / `hgp` at `d = 20`, no branch word (`hnpf`) and both slots full
at the start (`hfull`). Given those premises, every live lane's head is valid whenever it waits
released: **J = 1 at d = D* = 20**, on K6's run (`runBT6`), for programs with no arming. -/
theorem dstar20_k6 (h0 : (𝓡 0).X.x.e.st = .idle)
    (h0rel : ∀ l, (𝓡 0).X.x.e.now ≤ (𝓡 0).X.rel l) (h0a : ∀ l, (𝓡 0).armed l = false)
    (h0reb : ∀ l, (𝓡 0).X.reb l = true → (𝓡 0).X.x.e.ts l < (𝓡 0).X.x.e.now)
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (hb : BPrimeWin win) (hws : NamesReadyValid P win)
    (D0 : Nat)
    (hdly : ∀ y, 20 ≤ P.dly y)
    (hnoend : ∀ n z, (𝓡 n).ends win z = false) (hnotmo : ∀ n z, (𝓡 n).tmo win z = false)
    (hedf : EdfLe P (fun _ => D0) win)
    (hspan : ∀ (y : Lane) z x1 n, IsWB z (𝓡 x1).X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => 𝓡 n) x1 n = 1 →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (𝓡 x).X.x.e →
        (𝓡 x).X.x.e.now ≤ (𝓡 x).X.rel z + 14 + 2) →
      (𝓡 x1).X.rel z + 20 ≤ (𝓡 (x1 + n)).X.rel z)
    (hok : SReqB P sreq) (h0p : A0.X.x.e.pst = .scan) (hk0 : A0.X.pkill = false)
    (hW : ∀ j, Wf6 (𝓡 j).X)
    (hT : ∀ y j, P.live y = true →
      TagProv P win usb sreq y (ftwt (𝓡 j).X.x.e.now) (pett (𝓡 j).X.x.e.now)
        (kt (𝓡 j).X.x.e.now) (𝓡 j))
    (hft : ∀ y j, P.live y = true → ftwt (𝓡 j).X.x.e.now y = true → (𝓡 j).arms P isArm y = true)
    (hedge : ∀ y f, P.live y = true → (𝓡 f).ends win y = true →
      (𝓡 f).X.base.hasEdge y (kt (𝓡 f).X.x.e.now y) = true)
    (hn0 : ∀ y, P.live y = true →
      A0.X.x.e.headValid y = false → A0.X.sedge y (!A0.X.x.e.sel y) = false)
    (hH0 : ∀ y, P.live y = true → A0.X.base.held y = 1 ∨ A0.X.base.held y = 2)
    (Bc : Lane → Nat)
    (hC0 : ∀ y t, P.live y = true →
      (∀ j, j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (0 + n)).X.base) t (Bc y)
        (fun _ => 14) (fun _ => 14) (fun _ => 0) (fun n => rbitA (𝓡 n) y))
    (hCf : ∀ y t f, P.live y = true → f + 3 ≤ t → (𝓡 f).ends win y = true →
      (∀ j, f < j → j < t → (𝓡 j).ends win y = false ∧ ftwt (𝓡 j).X.x.e.now y = false) →
      CertCR P (winS6 win (fun n => 𝓡 n)) usb sreq y (fun n => (𝓡 (f + 3 + n)).X.base)
        (t - (f + 3)) (Bc y) (fun _ => 14) (fun _ => 14)
        (fun _ => 0) (fun n => rbitA (𝓡 (f + 3 + n)) y))
    (hwinA : ∀ y x t, P.live y = true → x < t → (𝓡 x).arms P isArm y = true →
      (∀ j, x < j → j ≤ t → (𝓡 j).armed y = true) → (𝓡 t).X.rel y ≤ (𝓡 t).X.x.e.now →
      (𝓡 (x + 1)).X.x.e.headValid y = true ∨
      ∃ B, NoSwapWin6 P win usb sreq isArm edge ftwt pett kt y (𝓡 (x + 1)) B
        ((𝓡 (x + 1)).X.rel y - (𝓡 (x + 1)).X.x.e.now)) :
    ∀ y n, P.live y = true → (𝓡 n).X.x.e.st = .idle → WaitE win y (𝓡 n) →
      (𝓡 n).X.x.e.headValid y = true :=
  dstar_k6 P win usb sreq isArm edge ftwt pett kt A0 h0 h0rel h0a h0reb hwin hb hws
    (fun _ => 15) (fun _ => 0) (fun _ _ => 14)
    (fun _ _ _ => by show 15 ≤ 14 + 1; omega)
    (fun y f _ h => by rw [hnotmo f y] at h; cases h)
    (fun y x _ => Or.inl (by
      show 14 + 3 + (if (𝓡 x).X.reb y = true then 1 else 0) ≤ P.dly y + P.ext (𝓡 x).X.x.e.now y
      have := hdly y
      split <;> omega))
    (fun _ => D0) hedf (fun _ _ => 1) (fun _ _ => 20) (fun _ _ => Nat.le_refl 1) hspan
    (fun _ _ _ _ _ => by show D0 + 14 + 2 ≤ D0 + 20; omega)
    (fun _ => by show 3 * (1 + 1 + 1 + 1 + 1 - 1) + 0 + 3 ≤ 15; omega)
    (fun _ _ => false) (fun _ _ _ h => by simp at h) (fun _ _ => 0) (fun _ _ => 29)
    (fun y z p1 n h => by simp [EngBA.endsT, hnoend p1 z] at h)
    (fun _ _ _ => by show 15 + 15 ≤ 29 + 1; omega)
    (fun _ => by show 0 + 0 + 0 + 0 + 0 - 0 ≤ 0; omega)
    hok h0p hk0 hW hT hft hedge hn0 hH0 Bc hC0 hCf hwinA

end

#print axioms dstar_k6
#print axioms dstar20_k6

end JLane
