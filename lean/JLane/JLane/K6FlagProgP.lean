import JLane.K6FlagP
/-!
# FLAG_WAIT's acks by PROGRESS (12-25)

`K6FlagP.closeA_joint_rel_t_PSHF` asks `hacks`: the POST writebacks a WAIT depends on EXIST
before the WAIT's cycle. The closure bounds writebacks that happen (safety); `K6RunI.wb_progress_iL`
says one happens: a live lane unarmed and late on `K` cycles, with a valid head when it waits late
and a scheduler that names a lane when it waits ready (on the RTL `ready` includes `fl_ok`), is
written back within `K + 2`. Here the acks come from that:

* `SetOblig` -- one ack as a SET OBLIGATION: lane `z`, window start `c`, `c + K z + 2 ≤ n`, `z`
  unarmed and late on the window, and `z`'s writeback in the window is a POST on `f` (the
  program-order fact "the SET lane's next writeback is the POST", stated on the compiler side);
* `acks_of_obligs` -- ordered, disjoint windows give a distinct, ordered list of POST writebacks;
* `closeA_joint_rel_t_iLF` -- `closeA_joint_rel_t_iL` whose scheduler premise at `t` also reads the
  timeout bounds and the scheduler fact itself before `t` (the closure's induction has both);
* `hwsR_of_obligs` -- that scheduler premise from `hwsF` + `hoblig`: at a WAIT's cycle each
  obligation's writeback exists (`wb_progress_iL`, its pick count from `disarmAU_t_i`), the list is
  `FlagAcks` with each ack's bound its own cycle, and the gate is open (`flagWait_open_of_FlagAcks`);
* `closeA_joint_rel_t_PR4FO`, **`closeA_joint_rel_t_PSHFO`** -- the RTL closures with `hoblig` in
  place of `hacks`.
-/
namespace JLane

/-- **One ack as a SET obligation** for a WAIT on `f` at cycle `n`: lane `o.1`, window start
`o.2`; the window ends before `n`; the lane is unarmed and late on it; its writeback in the window
is a POST on `f`. -/
def SetOblig (P : Program) (RP : Nat → EngBP) (K : Lane → Nat) (lat : Lane → Nat → Nat)
    (setF : EngBA → Option Nat) (f n : Nat) (o : Lane × Nat) : Prop :=
  P.live o.1 = true ∧ o.2 + K o.1 + 2 ≤ n ∧
  (∀ i, i < K o.1 → (RP (o.2 + i)).A.armed o.1 = false) ∧
  (∀ i, i < K o.1 → (RP (o.2 + i)).A.X.rel o.1 + lat o.1 (o.2 + i) ≤ (RP (o.2 + i)).A.X.x.e.now) ∧
  (∀ s, s < K o.1 → IsWB o.1 (RP (o.2 + s + 2)).A.X.x.e → flPostB setF (RP (o.2 + s + 2)) f = true)

/-- **Ordered, disjoint obligation windows give distinct, ordered acks**: from each window a
cycle `o.2 + s + 2` (`s < K o.1`) with `post`, all before `n`, latest first. -/
theorem acks_of_obligs (K : Lane → Nat) (post : Nat → Prop) (n : Nat) :
    ∀ (O : List (Lane × Nat)), O.Pairwise (fun p q => q.2 + K q.1 ≤ p.2) →
    (∀ o ∈ O, o.2 + K o.1 + 2 ≤ n ∧ ∃ s, s < K o.1 ∧ post (o.2 + s + 2)) →
    ∃ D : List Nat, D.Pairwise (fun a b => b < a) ∧ (∀ s ∈ D, s < n ∧ post s) ∧
      (∀ s ∈ D, ∃ q ∈ O, q.2 + 2 ≤ s ∧ s ≤ q.2 + K q.1 + 1) ∧ D.length = O.length
  | [], _, _ => ⟨[], List.Pairwise.nil, ⟨fun s h => by simp at h, ⟨fun s h => by simp at h, rfl⟩⟩⟩
  | o :: O, hO, h => by
    have hO' := List.pairwise_cons.mp hO
    obtain ⟨D, hD, hDp, hDw, hDl⟩ := acks_of_obligs K post n O hO'.2
      (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨hfit, s, hs, hp⟩ := h o (List.mem_cons_self ..)
    refine ⟨(o.2 + s + 2) :: D, List.pairwise_cons.mpr ⟨fun b hb => ?_, hD⟩, fun b hb => ?_,
      fun b hb => ?_, by simp [hDl]⟩
    · obtain ⟨q, hq, h1, h2⟩ := hDw b hb
      have := hO'.1 q hq
      omega
    · rcases List.mem_cons.mp hb with e | hb
      · subst e; exact ⟨by omega, hp⟩
      · exact hDp b hb
    · rcases List.mem_cons.mp hb with e | hb
      · subst e; exact ⟨o, List.mem_cons_self .., by omega, by omega⟩
      · obtain ⟨q, hq, h1, h2⟩ := hDw b hb
        exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

section
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)

theorem closeA_joint_rel_t_iLF (R : Nat → EngBA) (hR : RunI P win usb sreq isArm edge R)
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
    (hwsR : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (R t').X.x.e →
        (R t').X.x.e.now ≤ (R t').X.rel z + Rr z t' + 2) →
      (∀ p, p < t → ∀ z, (R p).tmo win z = true → (R p).X.x.e.now + 1 ≤ (R p).X.x.e.ts z + K z) →
      (∀ z n, n < t → P.live z = true → (R n).X.x.e.st = .idle → WaitE win z (R n) →
        (R n).X.x.e.headValid z = true → win (R n).X.x.e ≠ none) →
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
        by
          have hall : ∀ M, ∀ y n, n < M → n < t → P.live y = true → (R n).X.x.e.st = .idle →
              WaitE win y (R n) → (R n).X.x.e.headValid y = true → win (R n).X.x.e ≠ none := by
            intro M
            induction M with
            | zero => intro y n h; exact absurd h (Nat.not_lt_zero n)
            | succ M ihM =>
              intro y n hnM hn hy
              exact hwsR n y hy (fun t' h' => IHw t' (by omega)) (fun p hp => IHp p (by omega))
                (fun z m hm => ihM z m (by omega) (by omega))
          exact fun y n hn => hall t y n hn hn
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

/-- **The scheduler premise from the flag gate, acks by progress**: `hwsF` (the RTL scheduler
names a lane when the waiting lane's gate is open) and `hoblig` (each WAIT's acks as SET
obligations) give `closeA_joint_rel_t_iLF`'s `hwsR`. At a WAIT's cycle `t` every obligation's
writeback exists (`wb_progress_iL` with the closure's facts before `t`: `IHw`, `hhead`, the scheduler
fact `IHs`, the pick count `disarmAU_t_i` from the timeout bounds `IHp`); `acks_of_obligs` lists
them; with each ack's bound its own cycle they are `FlagAcks`, and the gate is open. -/
theorem hwsR_of_obligs (RP : Nat → EngBP) (hR : RunI P win usb sreq isArm edge (fun n => (RP n).A))
    (hwin : ∀ e w, win e = some w → P.live w = true ∧ e.ts w ≤ e.now)
    (h0reb : ∀ l, (RP 0).A.X.reb l = true → (RP 0).A.X.x.e.ts l < (RP 0).A.X.x.e.now)
    (hb : BPrimeWin win)
    (K S : Lane → Nat) (m G : Lane → Lane → Nat) (lat Rr : Lane → Nat → Nat)
    (hm1 : ∀ y z, 1 ≤ m y z)
    (hspan : ∀ y z x1 n, IsWB z (RP x1).A.X.x.e →
      cntA (fun A => decide (IsWB z A.X.x.e)) (fun n => (RP n).A) x1 n = m y z →
      (∀ x, x1 ≤ x → x < x1 + n → IsWB z (RP x).A.X.x.e →
        (RP x).A.X.x.e.now ≤ (RP x).A.X.rel z + Rr z x + 2) →
      (RP x1).A.X.rel z + G y z ≤ (RP (x1 + n)).A.X.rel z)
    (hG : ∀ y z n, z ≠ y → IsWB z (RP n).A.X.x.e → K y + Rr z n ≤ G y z)
    (hK : ∀ y, 3 * (m y L0 + m y L1 + m y L2 + m y L3 + m y L4 - m y y) + S y + 3 ≤ K y)
    (notmo : EngBA → Lane → Bool)
    (hut : ∀ n z, (RP n).A.armed z = true → notmo (RP n).A z = true →
      (RP n).A.X.x.e.now < (RP n).A.X.x.e.ts z)
    (nD GD : Lane → Lane → Nat)
    (hspanD : ∀ y z p1 n, (RP p1).A.endsT win notmo z = true →
      nD y z ≤ cntA (fun A => A.endsT win notmo z) (fun n => (RP n).A) p1 n →
      (RP (p1 + n)).A.endsT win notmo z = true →
      (RP (p1 + 1)).A.X.rel z + GD y z ≤ (RP (p1 + n)).A.X.x.e.ts z)
    (hGD : ∀ y z, z ≠ y → K y + K z ≤ GD y z + 1)
    (hSD : ∀ y, nD y L0 + nD y L1 + nD y L2 + nD y L3 + nD y L4 - nD y y ≤ S y)
    (hhead : ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (RP t').A.X.x.e →
        (RP t').A.X.x.e.now ≤ (RP t').A.X.rel z + Rr z t' + 2) →
      (RP t).A.X.x.e.st = .idle → WaitE win y (RP t).A →
      ((RP t).A.armed y = true ∨ (RP t).A.X.rel y + lat y t ≤ (RP t).A.X.x.e.now) →
      (RP t).A.X.x.e.headValid y = true)
    (setF : EngBA → Option Nat) (waitH : Engine → Lane → Option Nat)
    (hwsF : ∀ n y, P.live y = true → (RP n).A.X.x.e.st = .idle → WaitE win y (RP n).A →
      (RP n).A.X.x.e.headValid y = true → flOk win setF waitH RP n y = true →
      win (RP n).A.X.x.e ≠ none)
    (hoblig : ∀ n y f, P.live y = true →
      (∀ t', t' < n → ∀ z, P.live z = true → IsWB z (RP t').A.X.x.e →
        (RP t').A.X.x.e.now ≤ (RP t').A.X.rel z + Rr z t' + 2) →
      (RP n).A.X.x.e.st = .idle → WaitE win y (RP n).A → (RP n).A.X.x.e.headValid y = true →
      waitH (RP n).A.X.x.e y = some f →
      ∃ O : List (Lane × Nat), O.Pairwise (fun p q => q.2 + K q.1 ≤ p.2) ∧
        (∀ o ∈ O, SetOblig P RP K lat setF f n o) ∧
        flCons win waitH RP f n < O.length ∧
        flPost setF RP f n ≤ flCons win waitH RP f n + 7) :
    ∀ t y, P.live y = true →
      (∀ t', t' < t → ∀ z, P.live z = true → IsWB z (RP t').A.X.x.e →
        (RP t').A.X.x.e.now ≤ (RP t').A.X.rel z + Rr z t' + 2) →
      (∀ p, p < t → ∀ z, (RP p).A.tmo win z = true →
        (RP p).A.X.x.e.now + 1 ≤ (RP p).A.X.x.e.ts z + K z) →
      (∀ z n, n < t → P.live z = true → (RP n).A.X.x.e.st = .idle → WaitE win z (RP n).A →
        (RP n).A.X.x.e.headValid z = true → win (RP n).A.X.x.e ≠ none) →
      (RP t).A.X.x.e.st = .idle → WaitE win y (RP t).A → (RP t).A.X.x.e.headValid y = true →
      win (RP t).A.X.x.e ≠ none := by
  intro t y hy IHw IHp IHs hst hwt hv
  apply hwsF t y hy hst hwt hv
  cases hw : waitH (RP t).A.X.x.e y with
  | none => exact flOk_noWait win setF waitH RP t y hw
  | some f =>
    obtain ⟨O, hOp, hOb, hcnt, hlag⟩ := hoblig t y f hy IHw hst hwt hv hw
    have hprog : ∀ o ∈ O, o.2 + K o.1 + 2 ≤ t ∧
        ∃ s, s < K o.1 ∧ flPostB setF (RP (o.2 + s + 2)) f = true := by
      intro o ho
      obtain ⟨hz, hfit, hun, hlate, hpost⟩ := hOb o ho
      refine ⟨hfit, ?_⟩
      obtain ⟨s, hs, hwb⟩ := wb_progress_iL P win usb sreq isArm edge (fun n => (RP n).A) hR hwin
        h0reb hb K S m G lat Rr o.1 (hm1 o.1) (hspan o.1) (hG o.1) (hK o.1) t IHw
        (fun n hn => hhead n o.1 hz (fun t' h' => IHw t' (by omega)))
        (fun n hn => IHs o.1 n hn hz)
        (fun c hc => by
          have h1 := disarmAU_t_i P win usb sreq isArm edge (fun n => (RP n).A) hR hwin notmo hut K
            (nD o.1) (GD o.1) (hspanD o.1) o.1 (K o.1) c (fun l hl => hGD o.1 l hl)
            (fun p hp l ht => IHp p (by omega) l ht)
          have h2 := hSD o.1
          omega)
        o.2 hfit hun hlate
      exact ⟨s, hs, hpost s hs hwb⟩
    obtain ⟨D, hD, hDp, -, hDl⟩ := acks_of_obligs K (fun s => flPostB setF (RP s) f = true) t O
      hOp hprog
    have hnow : ∀ j, (RP j).A.X.x.e.now = (RP 0).A.X.x.e.now + j := fun j =>
      runA_now_i P win usb sreq isArm edge (fun n => (RP n).A) hR j
    exact flagWait_open_of_FlagAcks win setF waitH RP hnow t y f hw
      ⟨D, fun s => (RP s).A.X.x.e.now, hD, fun s hs => (hDp s hs).2, fun s _ => Nat.le_refl _,
       fun s hs => by
         show (RP s).A.X.x.e.now < (RP t).A.X.x.e.now
         have := (hDp s hs).1; rw [hnow s, hnow t]; omega, by omega, hlag⟩

end

section run
variable (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
  (sreq : EngB → Option Lane) (isArm : EngB → Bool) (edge : Nat → Lane → Nat)
  (isFT : EngB → Bool) (offW : EngB → Nat) (ntW : EngB → Bool)
  (isPark : EngB → Bool) (hdW : EngB → Nat)
  (wdt ftwt : Nat → Lane → Bool) (pett : Nat → Bool) (kt : Nat → Lane → Nat) (B0 : EngBP)

local notation "𝓟" j:max =>
  runBPR6 P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt j B0

/-- **`closeA_joint_rel_t_PR4F` with the acks from SET obligations** (`hoblig`, progress). -/
theorem closeA_joint_rel_t_PR4FO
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
    (setF : EngBA → Option Nat) (waitH : Engine → Lane → Option Nat)
    (hwsF : ∀ n y, P.live y = true → (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A →
      (𝓟 n).A.X.x.e.headValid y = true → flOk win setF waitH (fun j => 𝓟 j) n y = true →
      win (𝓟 n).A.X.x.e ≠ none)
    (hoblig : ∀ n y f, P.live y = true →
      (∀ t', t' < n → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A → (𝓟 n).A.X.x.e.headValid y = true →
      waitH (𝓟 n).A.X.x.e y = some f →
      ∃ O : List (Lane × Nat), O.Pairwise (fun p q => q.2 + K q.1 ≤ p.2) ∧
        (∀ o ∈ O, SetOblig P (fun j => 𝓟 j) K lat setF f n o) ∧
        flCons win waitH (fun j => 𝓟 j) f n < O.length ∧
        flPost setF (fun j => 𝓟 j) f n ≤ flCons win waitH (fun j => 𝓟 j) f n + 7) :
    (∀ t y, P.live y = true → IsWB y (𝓟 t).A.X.x.e →
      (𝓟 t).A.X.x.e.now ≤ (𝓟 t).A.X.rel y + Rr y t + 2) ∧
    (∀ p z, (𝓟 p).A.tmo win z = true → (𝓟 p).A.X.x.e.now + 1 ≤ (𝓟 p).A.X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A →
      ((𝓟 n).A.armed y = true ∨ (𝓟 n).A.X.rel y + lat y n ≤ (𝓟 n).A.X.x.e.now) →
      (𝓟 n).A.X.x.e.headValid y = true) :=
  have hR := runI_of_PH P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwinH
    hwd hpk hnt
  closeA_joint_rel_t_iLF P win usb sreq isArm edge (fun n => (𝓟 n).A) hR
    h0 h0rel h0a h0reb hwin hb K S m G lat Rr hm1 hlat hRr hRrT hgap hspan hG hK notmo hut nD
    GD hspanD hGD hSD hhead
    (hwsR_of_obligs P win usb sreq isArm edge (fun n => 𝓟 n) hR hwin h0reb hb K S m G lat Rr hm1
      hspan hG hK notmo hut nD GD hspanD hGD hSD hhead setF waitH hwsF hoblig)

/-- **THE CLOSURE ON THE RTL RUN, PROGRAMS WITH FLAG_WAIT, ACKS BY PROGRESS** (12-25):
`closeA_joint_rel_t_PSHF` with `hacks` (POST writebacks that EXIST before the WAIT's cycle)
replaced by `hoblig`: each ack is a SET OBLIGATION -- a lane `z`, unarmed and late on its `K z`
cycles from `c`, ending before the WAIT's cycle, whose writeback in that window is a POST on
the WAIT's flag (the program-order fact, stated on the compiler side). The writeback's
existence is DERIVED (`K6RunI.wb_progress_iL`), inside the closure's induction. Was:
`hws` (global `NamesReadyValid`, false on the RTL for a lane held by its WAIT) replaced by
`hwsF` -- the RTL scheduler with the flag enable -- and `hacks` -- every head WAIT, at an idle wait
cycle, has its acks (`FlagAcks`: POST writebacks whose ack bounds land before that cycle, more of
them than WAIT picks so far, lag ≤ 7), read with the closure's bounds BEFORE that cycle only.
Every other premise is `closeA_joint_rel_t_PSH`'s verbatim. With no FLAG_WAIT (`waitH = none`)
the two new premises follow from `hws` (`flags_trivial`). -/
theorem closeA_joint_rel_t_PSHFO (h0 : (𝓟 0).A.X.x.e.st = .idle)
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
    (hoblig : ∀ n y f, P.live y = true →
      (∀ t', t' < n → ∀ z, P.live z = true → IsWB z (𝓟 t').A.X.x.e →
        (𝓟 t').A.X.x.e.now ≤ (𝓟 t').A.X.rel z + Rr z t' + 2) →
      (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A → (𝓟 n).A.X.x.e.headValid y = true →
      waitH (𝓟 n).A.X.x.e y = some f →
      ∃ O : List (Lane × Nat), O.Pairwise (fun p q => q.2 + K q.1 ≤ p.2) ∧
        (∀ o ∈ O, SetOblig P (fun j => 𝓟 j) K lat setF f n o) ∧
        flCons win waitH (fun j => 𝓟 j) f n < O.length ∧
        flPost setF (fun j => 𝓟 j) f n ≤ flCons win waitH (fun j => 𝓟 j) f n + 7) :
    (∀ t y, P.live y = true → IsWB y (𝓟 t).A.X.x.e →
      (𝓟 t).A.X.x.e.now ≤ (𝓟 t).A.X.rel y + Rr y t + 2) ∧
    (∀ p z, (𝓟 p).A.tmo win z = true → (𝓟 p).A.X.x.e.now + 1 ≤ (𝓟 p).A.X.x.e.ts z + K z) ∧
    (∀ y n, P.live y = true → (𝓟 n).A.X.x.e.st = .idle → WaitE win y (𝓟 n).A →
      ((𝓟 n).A.armed y = true ∨ (𝓟 n).A.X.rel y + lat y n ≤ (𝓟 n).A.X.x.e.now) →
      (𝓟 n).A.X.x.e.headValid y = true) :=
  closeA_joint_rel_t_PR4FO P win usb sreq isArm edge isFT offW ntW isPark hdW wdt ftwt pett kt B0 hwinH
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
    setF waitH hwsF hoblig

end run

#print axioms acks_of_obligs
#print axioms closeA_joint_rel_t_iLF
#print axioms hwsR_of_obligs
#print axioms closeA_joint_rel_t_PR4FO
#print axioms closeA_joint_rel_t_PSHFO

end JLane
