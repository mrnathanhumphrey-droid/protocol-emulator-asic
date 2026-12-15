import JLane.K6Disarm
/-!
# Option 2, S4c item 3, piece 1e -- PC+2's head after an edge flush on K6 (S3a's port wait)

The certificate prices an FT ARM's edge path with a floor on PC+2's lateness: its head is valid by
its release plus `ft_flush_late(B) = FLUSH_REFILL_LATE + B = 25 + B` (`FlushLate.flush_head_late`
on the old engine: three cycles back to a clean port, then one `23 + B` port wait). On K6's armed
run (`pc2_edge_headT6`):

* the edge releases `y` the cycle after (`K6Free.runA_rel_hit`: `rel = now + 1`, the cycle `f + 1`);
* if the edge word was held, the keep-flush leaves it the valid head at once (S4c item 2,
  `K6Edge.ready_ft_edge_K6`) -- here that is the case `c = 0`;
* otherwise `y`'s head is empty from `f + 1` (the flush also empties the buffer, `z_buf`), and
  S3b's `pc1_headT6` -- S3a's port wait from an empty head, with the one capture a killed or tagged
  fetch already in flight may spend first -- fills it within `23 + B`. Its premise that `y`'s
  arming does not end in the window is a theorem here (`runA_unarmed_after_hit`): until the head
  is valid `y` is never decided (`Dec` needs a valid head), so never re-armed, so unarmed.

So PC+2's head is valid by **release + 23 + B**, two under the floor's `25 + B`: no figure moves.
The window's premises are S3b's, with their contracts: `hW` (`Wf6`, `K6Arm.invA_run`), `hpet` (no
fetch issued for `y` tagged as an edge word -- `y` is unarmed), `hsp` (a tagged capture finds the
spare empty, `edge_tag`), `hB` (the charges, `K6Wait.chargeB_split`).
-/
namespace JLane

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

section run
variable (R : Nat → EngBA) (hR : IsRunBT6 P win usb sreq isArm edge R)
include hR

/-- **Unarmed after its edge until its head is valid**: `y` is not decided while its head is
empty, so it is not re-armed. -/
theorem runA_unarmed_after_hit (h0 : (R 0).X.x.e.st = .idle) (y : Lane) (f : Nat)
    (hh : (R f).hit y = true) : ∀ c,
    (∀ i, i < c → (R (f + 1 + i)).X.x.e.headValid y = false) → (R (f + 1 + c)).armed y = false
  | 0, _ => by
    have he : (R f).ends win y = true := by unfold EngBA.ends; rw [hh]; rfl
    show (R (f + 1)).armed y = false
    rw [runA_armed_succ P win usb sreq isArm edge R hR, he]
    simp
  | c + 1, hv => by
    have ih := runA_unarmed_after_hit h0 y f hh c (fun i hi => hv i (by omega))
    have harmf : (R f).armed y = true := by
      have hh' := hh
      unfold EngBA.hit at hh'
      simp only [Bool.and_eq_true] at hh'
      exact hh'.1
    have hm : (R (f + 1 + c)).arms P isArm y = false := by
      cases hm : (R (f + 1 + c)).arms P isArm y with
      | false => rfl
      | true =>
        exfalso
        have hw := arms_wbA P isArm _ y hm
        obtain ⟨s, hs, hd⟩ := runA_wb_back2 P win usb sreq isArm edge R hR y (fun h => h.1 h0) _ hw
        have hua := winA_unarmed win _ _ y hd.2.1
        rcases Nat.lt_or_ge s (f + 1) with hsf | hsf
        · rcases (show s + 1 = f ∨ s = f by omega) with h1 | h1
          · have hidle : (R s).X.x.e.st = .idle := hd.1
            have := runA_armed_succ_false P win usb sreq isArm edge R hR y s hua
              (arms_false_of_st P isArm _ y (by rw [hidle]; decide))
            rw [h1, harmf] at this
            cases this
          · rw [h1, harmf] at hua
            cases hua
        · have := hv (s - (f + 1)) (by omega)
          rw [show f + 1 + (s - (f + 1)) = s by omega, hd.2.2] at this
          cases this
    exact runA_armed_succ_false P win usb sreq isArm edge R hR y (f + 1 + c) ih hm

end run

/-- **PC+2's head after an edge flush on K6** (piece 1e). `y`'s edge at `f`: it is released at
`f + 1`, and its head is valid within `23 + B` of that release -- at once if the edge word was
held, else by S3a / S3b's port wait from the empty head. -/
theorem pc2_edge_headT6 (ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat)
    (y : Lane) (hy : P.live y = true) (A0 : EngBA) (h0 : A0.X.x.e.st = .idle) (f B : Nat)
    (hhit : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).hit y = true)
    (hW : ∀ j, j ≤ 23 + B → Wf6 (runBT6 P win usb sreq isArm edge ftwt pett kt j
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X)
    (hpet : ∀ j, j < 23 + B →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j
        (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.x.e.headValid y = false →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j
        (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.x.e.pst = .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j
        (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.base).pst ≠ .scan →
      (portNextB P usb sreq (runBT6 P win usb sreq isArm edge ftwt pett kt j
        (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.base).pl = y →
      pett (runBT6 P win usb sreq isArm edge ftwt pett kt j
        (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.x.e.now = false)
    (hsp : ∀ j, j < 23 + B → (runBT6 P win usb sreq isArm edge ftwt pett kt j
        (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.pedge = true →
      Hit y (runBT6 P win usb sreq isArm edge ftwt pett kt j
        (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.x.e →
      (runBT6 P win usb sreq isArm edge ftwt pett kt j
        (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.x.e.spareValid y = false)
    (hB : chargeSumT6 P win usb sreq isArm edge ftwt pett kt y (23 + B)
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0) ≤ B) :
    (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.rel y
        = (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.now ∧
      ∃ c, c ≤ 23 + B ∧
        (runBT6 P win usb sreq isArm edge ftwt pett kt c
          (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.x.e.headValid y = true ∧
        (runBT6 P win usb sreq isArm edge ftwt pett kt c
          (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.x.e.now
          ≤ (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.rel y + 23 + B := by
  have hR := isRun_runBT6 P win usb sreq isArm edge ftwt pett kt A0
  have hshift : ∀ c, runBT6 P win usb sreq isArm edge ftwt pett kt c
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)
        = runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1 + c) A0 := fun c =>
    (runBT6_add P win usb sreq isArm edge ftwt pett kt (f + 1) c A0).symm
  have hrel : (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.rel y
      = (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now + 1 :=
    runA_rel_hit P win usb sreq isArm edge _ hR y f hhit
  have hnf : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).X.x.e.now
      = (runBT6 P win usb sreq isArm edge ftwt pett kt 0 A0).X.x.e.now + f :=
    runA_now P win usb sreq isArm edge _ hR f
  have hnf1 : (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.e.now
      = (runBT6 P win usb sreq isArm edge ftwt pett kt 0 A0).X.x.e.now + (f + 1) :=
    runA_now P win usb sreq isArm edge _ hR (f + 1)
  refine ⟨by omega, ?_⟩
  rcases bounded_dec (fun c => (runBT6 P win usb sreq isArm edge ftwt pett kt c
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.x.e.headValid y = true)
      (23 + B) with ⟨c, hc, hv⟩ | hE
  · refine ⟨c, hc, hv, ?_⟩
    rw [hshift c]
    have hnc : (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1 + c) A0).X.x.e.now
        = (runBT6 P win usb sreq isArm edge ftwt pett kt 0 A0).X.x.e.now + (f + 1 + c) :=
      runA_now P win usb sreq isArm edge _ hR (f + 1 + c)
    omega
  · exfalso
    have hE' : ∀ c, c ≤ 23 + B → (runBT6 P win usb sreq isArm edge ftwt pett kt c
        (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.x.e.headValid y = false :=
      fun c hc => by
        cases h : (runBT6 P win usb sreq isArm edge ftwt pett kt c
            (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).X.x.e.headValid y
        · rfl
        · exact absurd h (hE c hc)
    -- unarmed through the window, so its arming does not end there
    have hfl : ∀ j, j ≤ 23 + B → (runBT6 P win usb sreq isArm edge ftwt pett kt j
        (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0)).ends win y = false := by
      intro j hj
      rw [hshift j]
      have hu : (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1 + j) A0).armed y = false :=
        runA_unarmed_after_hit P win usb sreq isArm edge _ hR h0 y f hhit j (fun i hi => by
          have := hE' i (by omega)
          rw [hshift i] at this
          exact this)
      exact (unarmed_ends win _ y hu).2
    -- the flush empties the buffer
    have hb : (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0).X.x.buf y = false := by
      have he : (runBT6 P win usb sreq isArm edge ftwt pett kt f A0).ends win y = true := by
        unfold EngBA.ends; rw [hhit]; rfl
      rw [runBT6_succ P win usb sreq isArm edge ftwt pett kt f A0, stepBT6_buf, z_buf, he]
      simp
    obtain ⟨c, hc, hv⟩ := pc1_headT6 P win usb sreq isArm edge ftwt pett kt y hy
      (runBT6 P win usb sreq isArm edge ftwt pett kt (f + 1) A0) B hW hfl (hE' 0 (by omega))
      (fun h => by rw [hb] at h; cases h) hpet hsp hB
    rw [hE' c hc] at hv
    cases hv

end

#print axioms runA_unarmed_after_hit
#print axioms pc2_edge_headT6

end JLane
