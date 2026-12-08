import JLane.SecondB
/-!
# The RTL's buffered step, without the renaming (S5a, 11-29)

`stepBR` -- the RTL's buffered engine (piece 3's rules: no swap at a no-swap FT ARM writeback, the
load into an empty head first, the buffer clearing exactly when it loads) -- and its parts, moved
out of `SwapRen` unchanged (every name kept). K6's step (`K6Spec.stepBK6`) is built on it. The
renaming that related it to BufEng's step (`SwapRen`, `SwapRenK`, `RtlRun`) retired 12-08; with no
no-swap writeback it IS BufEng's step (`K6Quiet.stepBR_none`).

Must-fire `M_LEAN_SWAP_ALWAYS` (gate_lean_build) plants here: the select flipped at every
retiring writeback.
-/
namespace JLane

/-! ### The RTL's step -/

/-- The RTL's load: a buffered word loads into an EMPTY HEAD first, else the spare. -/
def loadToR (x : EngB) (l : Lane) (s : Slot) : Bool :=
  x.buf l && !x.e.actv l s &&
    (if x.e.headValid l = true then decide (s = !x.e.sel l) else decide (s = x.e.sel l))

def actvR (P : Program) (x : EngB) (l : Lane) (s : Slot) : Bool :=
  if x.e.st = .wb ∧ l = x.e.cur ∧ s = x.e.sel x.e.cur ∧ P.ret x.e.now x.e.cur = true then false
  else if (capTo x l s || loadToR x l s) = true then true
  else x.e.actv l s

def npfR (P : Program) (x : EngB) (l : Lane) (s : Slot) : Bool :=
  if capTo x l s = true then P.fnpf x.e
  else if loadToR x l s = true then x.bnpf l
  else x.e.npf l s

/-- The buffer clears exactly when its word loads. -/
def bufR (x : EngB) (l : Lane) : Bool :=
  if capBuf x l = true then true
  else if (loadToR x l true || loadToR x l false) = true then false
  else x.buf l

def sqR (x : EngB) (l : Lane) (s : Slot) : Nat :=
  if capTo x l s = true then x.psq
  else if loadToR x l s = true then x.bsq l
  else x.sq l s

/-- The writeback: no flip of the select on a no-swap writeback (`nw`, the RTL's `ft_k6`). -/
def selR (P : Program) (nw : Lane → Bool) (x : EngB) (l : Lane) : Slot :=
  if nw l = true then x.e.sel l else selNext P x.e l

/-- **One cycle of the RTL's buffered engine** (piece 3's rules). -/
def stepBR (P : Program) (win : Engine → Option Lane) (usb : Option Lane)
    (sreq : EngB → Option Lane) (nw : Lane → Bool) (x : EngB) : EngB :=
  let p := portNextB P usb sreq x
  let e1 := step P win x.e
  let e2 : Engine :=
    { now := e1.now, actv := actvR P x, sel := selR P nw x, ts := e1.ts,
      pst := p.pst, pl := p.pl, prr := p.prr, pbr1 := p.pbr1, pslot := p.pslot,
      winq := e1.winq, st := e1.st, cur := e1.cur, npf := npfR P x }
  { e := e2, buf := bufR x, bnpf := bnpfB P x, pb := pbNext P usb sreq x,
    sq := sqR x, bsq := bsqB x, psq := psqB P usb sreq x, nr := nrB P x }

theorem Engine.ext' (a b : Engine) (h1 : a.now = b.now) (h2 : a.actv = b.actv) (h3 : a.sel = b.sel)
    (h4 : a.ts = b.ts) (h5 : a.pst = b.pst) (h6 : a.pl = b.pl) (h7 : a.prr = b.prr)
    (h8 : a.pbr1 = b.pbr1) (h9 : a.pslot = b.pslot) (h10 : a.winq = b.winq) (h11 : a.st = b.st)
    (h12 : a.cur = b.cur) (h13 : a.npf = b.npf) : a = b := by
  cases a; cases b; simp_all

theorem EngB.ext' (a b : EngB) (he : a.e = b.e) (h1 : a.buf = b.buf) (h2 : a.bnpf = b.bnpf)
    (h3 : a.pb = b.pb) (h4 : a.sq = b.sq) (h5 : a.bsq = b.bsq) (h6 : a.psq = b.psq)
    (h7 : a.nr = b.nr) : a = b := by
  cases a; cases b; simp_all

end JLane
