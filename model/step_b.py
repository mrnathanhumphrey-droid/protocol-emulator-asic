"""stepB, runnable: a Python copy of lean/JLane/JLane/BufEng.lean's buffered engine, one
function per Lean definition (agent 1's piece-5 replay, 11-22).

    x_next = step_b(P, x, ext)

`x` mirrors `EngB` with the `Engine` fields flattened into it:
    now actv sel ts pst pl prr pbr1 pslot winq st cur npf     (Engine, State.lean)
    buf bnpf pb sq bsq psq nr                                  (EngB; sq bsq psq nr are ghosts)
    usb_on                                                     (K13, Wilson 11-22; see below)
Per-lane fields are lists indexed by lane; `actv`, `npf`, `sq` are [lane][slot]. A slot is a
bool as in Lean (`Slot := Bool`) and indexes a list as int(slot). `pst` is one of
'scan' 'req' 'wait' 'cap'; `st` one of 'idle' 'drive' 'wb'; `winq` a lane or None.

`P` carries what Lean's `Program` fixes for the whole run:
    live : [bool] * K      dly : [int] * K      pick : bool (Program.pick = some f)
    usb  : lane or None    -- Lean's fixed `usb` parameter, read only when `x` has no usb_on

`ext` carries what Lean takes as functions, read per cycle from the trace:
    win   : the dispatch winner `win e` (lane or None)
    sreq  : the slot requester's pick `sreq x` (lane or None)
    ret   : P.ret now cur     -- this writeback retires (read only when st == 'wb')
    xd    : P.ext now cur     -- this writeback's extra delay (read only when st == 'wb')
    fnpf  : P.fnpf e          -- the captured word allows no prefetch (read only when pst == 'cap')
    pick  : f e               -- the (b') pick before pfPick's filter (read only when P.pick)
    usb_rx: lane 0's USB receive executes this cycle (K13: sets usb_on)

K13 is AHEAD OF LEAN: BufEng.stepB still takes `usb` as a fixed parameter. Here `usb` is
`USB_LANE` while `x['usb_on']` is set, else None, and `usb_on` is set by `ext['usb_rx']` and
never cleared (agent 1's RTL, M_SLOT_YIELD_UNGATED). With `usb_on` absent from `x`, `P['usb']`
is used and the step is exactly today's Lean `stepB`.

Every update reads the OLD state (Verilog nonblocking, Step.lean).
"""
import copy
import random
import sys

K = 5          # Params.lean `abbrev K : Nat := 5`
USB_LANE = 0   # K13: the slot yields to lane 0's branch 1


def _g(ext, key, default=None):
    return ext.get(key, default)


# ---------------------------------------------------------------- State.lean (Engine namespace)

def head_valid(e, l):
    """Engine.headValid"""
    return e["actv"][l][int(e["sel"][l])]


def spare_valid(e, l):
    """Engine.spareValid"""
    return e["actv"][l][int(not e["sel"][l])]


def want_fetch(e, l):
    """Engine.wantFetch"""
    return (not head_valid(e, l)) or ((not spare_valid(e, l)) and not e["npf"][l][int(e["sel"][l])])


def fetch_slot(e, l):
    """Engine.fetchSlot"""
    return (not e["sel"][l]) if head_valid(e, l) else e["sel"][l]


# ---------------------------------------------------------------- Step.lean

def next_lane(l):
    """nextLane"""
    return (l + 1) % K


def br1(P, e):
    """br1"""
    w = e["winq"]
    if w is not None and P["live"][w] and not head_valid(e, w):
        return w
    return None


def port_next(P, e):
    """portNext -> (pst, pl, prr, pbr1, pslot)"""
    keep = (e["pst"], e["pl"], e["prr"], e["pbr1"], e["pslot"])
    pst = e["pst"]
    if pst == "scan":
        w = br1(P, e)
        if w is not None:
            return ("req", w, e["prr"], True, e["sel"][w])
        r = e["prr"]
        if P["live"][r] and want_fetch(e, r):
            return ("req", r, e["prr"], False, fetch_slot(e, r))
        return (keep[0], keep[1], next_lane(r), keep[3], keep[4])
    if pst == "req":
        return ("wait",) + keep[1:]
    if pst == "wait":
        return ("cap",) + keep[1:]
    if pst == "cap":
        return ("scan", e["pl"], e["prr"] if e["pbr1"] else next_lane(e["pl"]), e["pbr1"], e["pslot"])
    raise ValueError(pst)


def disp_next(win, e):
    """dispNext -> (st, cur); `win` is the value of `win e`"""
    st = e["st"]
    if st == "idle":
        if win is not None and head_valid(e, win):
            return ("drive", win)
        return ("idle", e["cur"])
    if st == "drive":
        return ("wb", e["cur"])
    if st == "wb":
        return ("idle", e["cur"])
    raise ValueError(st)


def _is_ret_wb(e, l, ret):
    """e.st = .wb ∧ l = e.cur ∧ P.ret e.now e.cur = true"""
    return e["st"] == "wb" and l == e["cur"] and bool(ret)


def sel_next(e, l, ret):
    """selNext"""
    return (not e["sel"][l]) if _is_ret_wb(e, l, ret) else e["sel"][l]


def ts_next(P, e, l, xd):
    """tsNext"""
    if e["st"] == "wb" and l == e["cur"]:
        return e["ts"][l] + P["dly"][l] + xd
    return e["ts"][l]


def pf_pick(P, f_e, e):
    """pfPick; `f_e` is the value of `f e`"""
    w = f_e
    if w is not None and P["live"][w] and e["ts"][w] <= e["now"] and not head_valid(e, w):
        return w
    return None


def winq_next(P, win, f_e, e):
    """winqNext"""
    if not P.get("pick", False):
        return win
    return pf_pick(P, f_e, e)


# ---------------------------------------------------------------- Slot.lean

def usb_first(P, usb, e):
    """usbFirst"""
    w = br1(P, e)
    return w is not None and usb is not None and w == usb


# ---------------------------------------------------------------- BufEng.lean

def bnum(b):
    """bnum"""
    return 1 if b else 0


def nslots(e, l):
    """nslots"""
    return bnum(e["actv"][l][0]) + bnum(e["actv"][l][1])


def held(x, l):
    """EngB.held"""
    return nslots(x, l) + bnum(x["buf"][l])


def want_m(x, l):
    """EngB.wantM"""
    return want_fetch(x, l) and not x["buf"][l]


def port_next_m(P, x):
    """portNextM"""
    if x["pst"] == "scan":
        w = br1(P, x)
        if w is not None:
            return ("req", w, x["prr"], True, x["sel"][w])
        r = x["prr"]
        if P["live"][r] and want_m(x, r):
            return ("req", r, r, False, fetch_slot(x, r))
        return ("scan", x["pl"], next_lane(r), x["pbr1"], x["pslot"])
    return port_next(P, x)


def usb_of(P, x):
    """K13: Lean's `usb`, as state (lane 0 once usb_on), or the fixed parameter."""
    if "usb_on" in x:
        return USB_LANE if x["usb_on"] else None
    return P.get("usb")


def port_next_b(P, usb, sreq, x):
    """portNextB"""
    if x["pst"] == "scan":
        if usb_first(P, usb, x):
            return port_next_m(P, x)
        if sreq is not None:
            return ("req", sreq, x["prr"], True, fetch_slot(x, sreq))
        return port_next_m(P, x)
    return port_next(P, x)


def pb_next(P, usb, sreq, x):
    """pbNext"""
    if x["pst"] == "scan":
        if usb_first(P, usb, x):
            return False
        if sreq is not None:
            return spare_valid(x, sreq)
        return False
    return x["pb"]


def cap_slot(e, l):
    """capSlot (None = the buffer)"""
    if not head_valid(e, l):
        return e["sel"][l]
    if not spare_valid(e, l):
        return not e["sel"][l]
    return None


def cap_to(x, l, s):
    """capTo"""
    if not (x["pst"] == "cap" and l == x["pl"]):
        return False
    if x["pb"]:
        return cap_slot(x, l) == s
    return s == x["pslot"]


def cap_buf(x, l):
    """capBuf"""
    return x["pst"] == "cap" and l == x["pl"] and x["pb"] and cap_slot(x, l) is None


def load_to(x, l, s):
    """loadTo"""
    return x["buf"][l] and s == (not x["sel"][l]) and not x["actv"][l][int(s)]


def actv_b(x, l, s, ret):
    """actvB"""
    if x["st"] == "wb" and l == x["cur"] and s == x["sel"][x["cur"]] and ret:
        return False
    if cap_to(x, l, s) or load_to(x, l, s):
        return True
    return x["actv"][l][int(s)]


def npf_b(x, l, s, fnpf):
    """npfB"""
    if cap_to(x, l, s):
        return bool(fnpf)
    if load_to(x, l, s):
        return x["bnpf"][l]
    return x["npf"][l][int(s)]


def buf_b(x, l):
    """bufB"""
    if cap_buf(x, l):
        return True
    if x["buf"][l] and not spare_valid(x, l):
        return False
    return x["buf"][l]


def bnpf_b(x, l, fnpf):
    """bnpfB"""
    return bool(fnpf) if cap_buf(x, l) else x["bnpf"][l]


def sq_b(x, l, s):
    """sqB"""
    if cap_to(x, l, s):
        return x["psq"]
    if load_to(x, l, s):
        return x["bsq"][l]
    return x["sq"][l][int(s)]


def bsq_b(x, l):
    """bsqB"""
    return x["psq"] if cap_buf(x, l) else x["bsq"][l]


def psq_b(P, usb, sreq, x):
    """psqB"""
    if x["pst"] == "scan":
        p = port_next_b(P, usb, sreq, x)
        if p[0] == "req":
            return x["nr"][p[1]] + held(x, p[1])
    return x["psq"]


def nr_b(x, l, ret):
    """nrB"""
    return x["nr"][l] + 1 if _is_ret_wb(x, l, ret) else x["nr"][l]


def step_b(P, x, ext):
    """stepB: one cycle with the slot and the buffer."""
    win = _g(ext, "win")
    sreq = _g(ext, "sreq")
    ret = bool(_g(ext, "ret", True))      # Program.ret defaults to true
    xd = int(_g(ext, "xd", 0))            # Program.ext defaults to 0
    fnpf = bool(_g(ext, "fnpf", False))   # Program.fnpf defaults to false
    usb = usb_of(P, x)
    S = (False, True)
    pst, pl, prr, pbr1, pslot = port_next_b(P, usb, sreq, x)
    st, cur = disp_next(win, x)
    y = {
        "now": x["now"] + 1,
        "actv": [[actv_b(x, l, s, ret) for s in S] for l in range(K)],
        "sel": [sel_next(x, l, ret) for l in range(K)],
        "ts": [ts_next(P, x, l, xd) for l in range(K)],
        "pst": pst, "pl": pl, "prr": prr, "pbr1": pbr1, "pslot": pslot,
        "winq": winq_next(P, win, _g(ext, "pick"), x),
        "st": st, "cur": cur,
        "npf": [[npf_b(x, l, s, fnpf) for s in S] for l in range(K)],
        "buf": [buf_b(x, l) for l in range(K)],
        "bnpf": [bnpf_b(x, l, fnpf) for l in range(K)],
        "pb": pb_next(P, usb, sreq, x),
        "sq": [[sq_b(x, l, s) for s in S] for l in range(K)],
        "bsq": [bsq_b(x, l) for l in range(K)],
        "psq": psq_b(P, usb, sreq, x),
        "nr": [nr_b(x, l, ret) for l in range(K)],
    }
    if "usb_on" in x:   # K13, ahead of Lean: set by lane 0's first USB receive, never cleared
        y["usb_on"] = bool(x["usb_on"] or _g(ext, "usb_rx", False))
    return y


def run_b(P, x, exts):
    """runB over a list of per-cycle `ext`s."""
    for ext in exts:
        x = step_b(P, x, ext)
    return x


# ================================================================ the RTL-side armed run
# piece 5's reference (Wilson 11-22: one armed run for both FT paths), transcribing
# lean/JLane/JLane/{SwapRen,SwapRenK,ArmT,RtlRun}.lean definition by definition:
#   step_br   SwapRen.stepBR    -- no swap at a no-swap FT ARM writeback (ext['nw'], the RTL's
#                                  ft_k6), a buffered word loads HEAD-first, the buffer clears
#                                  exactly when it loads
#   step_bkkr SwapRenK.stepBKKR -- the K1-K5 keep-flush of the lanes in `fl`, kept index `k`, and
#                                  the kill (pkill)
#   step_btr  RtlRun.stepBTR    -- the armed registers; the flush set is the arming's end
#                                  (ArmT.ends = hit || tmo: the edge, or the timeout at the
#                                  pick -- deadline reached, dispatcher idle, the unmasked
#                                  scheduler naming the lane, no edge; the edge wins a tie;
#                                  ruling 1b, 11-22); a timeout's end keeps ts (the RTL
#                                  leaves it at the deadline; only an edge flush writes
#                                  now + 1 -- agent 1's replay 11-22, option (a))
# State A = {"X": {"x": <EngB dict>, "pkill": bool, "reb": [bool]*K}, "armed": [bool]*K,
# "armE": [int]*K}. `reb` is FlushKill.EngBK.reb, the K4 ghost (release = ts + 1 while set);
# absent means all False.
# ext per cycle, beyond step_b's (win sreq ret xd fnpf pick usb_rx):
#   nw     [bool]*K  the no-swap decision on each lane this cycle (ft_k6)
#   k      [int]*K   the kept index on each lane (the edge word's at an edge, PC+1's at a timeout)
#   edge   [int]*K   the edge cycle an arming this cycle records (Lean `edge now l`)
#   is_arm bool      the head being written back is an ARM (Lean `isArm` on the base)

def load_to_r(x, l, s):
    """SwapRen.loadToR: into an empty head first, else the spare"""
    if not (x["buf"][l] and not x["actv"][l][int(s)]):
        return False
    return s == (not x["sel"][l]) if head_valid(x, l) else s == x["sel"][l]


def actv_r(x, l, s, ret):
    """SwapRen.actvR"""
    if x["st"] == "wb" and l == x["cur"] and s == x["sel"][x["cur"]] and ret:
        return False
    if cap_to(x, l, s) or load_to_r(x, l, s):
        return True
    return x["actv"][l][int(s)]


def npf_r(x, l, s, fnpf):
    """SwapRen.npfR"""
    if cap_to(x, l, s):
        return bool(fnpf)
    if load_to_r(x, l, s):
        return x["bnpf"][l]
    return x["npf"][l][int(s)]


def buf_r(x, l):
    """SwapRen.bufR: the buffer clears exactly when its word loads"""
    if cap_buf(x, l):
        return True
    if load_to_r(x, l, True) or load_to_r(x, l, False):
        return False
    return x["buf"][l]


def sq_r(x, l, s):
    """SwapRen.sqR"""
    if cap_to(x, l, s):
        return x["psq"]
    if load_to_r(x, l, s):
        return x["bsq"][l]
    return x["sq"][l][int(s)]


def sel_r(x, l, ret, nw):
    """SwapRen.selR: no flip on a no-swap writeback"""
    return x["sel"][l] if nw[l] else sel_next(x, l, ret)


#: must-fire switch (gate_replay_k6 M_RK6_NOFLMASK): the scan's flush mask dropped
FLMASK_MUT = False


def port_mask(P, fl):
    """The RTL's `ft_flush` on the scan (pe_engine P_SCAN: branch 1 and the round robin both read
    `!ft_flush[lane]`): the program as the port sees it in a cycle that flushes the lanes `fl`. The
    Lean step has no mask: it takes FlushOk (no fetch issues for a flushed lane) as a premise, and
    wherever that premise holds this changes nothing. The RTL reaches the other cycles too -- the
    registered pick names the lane its edge flushes -- and then the port passes over it (12-29)."""
    if FLMASK_MUT or not fl or not any(fl):
        return P
    return dict(P, live=[P["live"][l] and not fl[l] for l in range(K)])


def step_br(P, x, ext):
    """SwapRen.stepBR: the RTL's buffered step."""
    win = _g(ext, "win")
    sreq = _g(ext, "sreq")
    ret = bool(_g(ext, "ret", True))
    xd = int(_g(ext, "xd", 0))
    fnpf = bool(_g(ext, "fnpf", False))
    nw = _g(ext, "nw", [False] * K)
    usb = usb_of(P, x)
    S = (False, True)
    Pp = port_mask(P, _g(ext, "ftfl"))          # the RTL-side run's flush mask on the scan (12-29)
    pst, pl, prr, pbr1, pslot = port_next_b(Pp, usb, sreq, x)
    st, cur = disp_next(win, x)
    y = {
        "now": x["now"] + 1,
        "actv": [[actv_r(x, l, s, ret) for s in S] for l in range(K)],
        "sel": [sel_r(x, l, ret, nw) for l in range(K)],
        "ts": [ts_next(P, x, l, xd) for l in range(K)],
        "pst": pst, "pl": pl, "prr": prr, "pbr1": pbr1, "pslot": pslot,
        "winq": winq_next(P, win, _g(ext, "pick"), x),
        "st": st, "cur": cur,
        "npf": [[npf_r(x, l, s, fnpf) for s in S] for l in range(K)],
        "buf": [buf_r(x, l) for l in range(K)],
        "bnpf": [bnpf_b(x, l, fnpf) for l in range(K)],
        "pb": pb_next(Pp, usb, sreq, x),
        "sq": [[sq_r(x, l, s) for s in S] for l in range(K)],
        "bsq": [bsq_b(x, l) for l in range(K)],
        "psq": psq_b(Pp, usb, sreq, x),
        "nr": [nr_b(x, l, ret) for l in range(K)],
    }
    if "usb_on" in x:
        y["usb_on"] = bool(x["usb_on"] or _g(ext, "usb_rx", False))
    return y


def base_k(X):
    """FlushKill.EngBK.base: while a kill is pending, the in-flight fetch is a second fetch"""
    if X["pkill"]:
        b = dict(X["x"])
        b["pb"] = True
        return b
    return X["x"]


def kc_k(X):
    """FlushKill.EngBK.kc: this cycle is a killed capture"""
    return X["x"]["pst"] == "cap" and X["pkill"]


def in_slot(x, l, k, s):
    """FlushKeep.EngB.inSlot"""
    return x["actv"][l][int(s)] and x["sq"][l][int(s)] == k


def in_buf(x, l, k):
    """FlushKeep.EngB.inBuf"""
    return x["buf"][l] and x["bsq"][l] == k


def in_cap(x, l, k):
    """FlushKeep.EngB.inCap"""
    return x["pst"] == "cap" and l == x["pl"] and x["psq"] == k


def has_edge(x, l, k):
    """FlushKeep.EngB.hasEdge"""
    return in_slot(x, l, k, True) or in_slot(x, l, k, False) or in_buf(x, l, k) or in_cap(x, l, k)


def keep_slot(x, l, k):
    """FlushKeep.keepSlot (K3): the slot holding it, else the current head slot"""
    if in_slot(x, l, k, True):
        return True
    if in_slot(x, l, k, False):
        return False
    return x["sel"][l]


def r1_flags(X):
    """SwapRenK's rule-1 predicates (tgtHead, tcS, tcB, tlS, tlH) on the flush run's state."""
    xx = X["x"]
    pl = xx["pl"]
    bedge = X.get("bedge", [False] * K)
    tgt = (not head_valid(xx, pl)) if xx["pb"] else (xx["pslot"] == xx["sel"][pl])
    c = xx["pst"] == "cap" and bool(X.get("pedge", False)) and not X["pkill"] and tgt
    tcS = c and not spare_valid(xx, pl)
    tcB = c and spare_valid(xx, pl)
    tlS = [bool(bedge[l]) and xx["buf"][l] and not head_valid(xx, l) and not spare_valid(xx, l)
           for l in range(K)]
    tlH = [bool(bedge[l]) and xx["buf"][l] and not head_valid(xx, l) and spare_valid(xx, l)
           for l in range(K)]
    return tcS, tcB, tlS, tlH


def r1_moves(X, tcS, tcB, tlS, tlH):
    """SwapRenK's capR / capS / ldR / ldS"""
    xx = X["x"]
    pl = xx["pl"]

    def capR(l, s):
        return l == pl and (tcS or tcB) and s == xx["sel"][l]

    def capS(l, s):
        return l == pl and tcS and s == (not xx["sel"][l])

    def ldR(l, s):
        return (tlS[l] or tlH[l]) and s == xx["sel"][l]

    def ldS(l, s):
        return tlS[l] and s == (not xx["sel"][l])
    return capR, capS, ldR, ldS


#: must-fire switch (model/mf_ftk6.py): None, "tags" (the spare's tag ignored: any word in it
#: forces the swap) or "always" (always the no-swap)
FTK6_MUT = None


def ftk6(X, l):
    """SwapRenK.EngBK.ftk6 -- agent 1's ft_k6: no flip unless the spare holds an untagged word or
    an untagged first fetch is in flight into it"""
    if FTK6_MUT == "always":
        return True
    xx = X["x"]
    sp = not xx["sel"][l]
    sedge = X.get("sedge", [[False, False]] * K)
    holds = xx["actv"][l][int(sp)] and (FTK6_MUT == "tags" or not sedge[l][int(sp)])
    infl = (xx["pst"] != "scan" and xx["pl"] == l and not X.get("pedge", False) and not xx["pb"]
            and xx["pslot"] == sp)
    return not (holds or infl)


def rule1(P, X, pet, y, ext, mut=None):
    """SwapRenK.rule1 (RTL rule 1, Wilson / agent 1 11-24): an FT ARM's edge word (the tagged
    fetch, `pedge`; the tagged buffered word, `bedge`) is never filed into the head. `y` is
    step_br's result on base_k(X); the slots, npf, indices and buffer are recomputed from the base
    with the capture / load that BufEng would put into the head redirected. `mut` (model/
    mf_rule1.py): "cap" -- the tagged capture files into the empty head anyway; "load" -- the
    tagged load does."""
    b = base_k(X)
    xx = X["x"]
    pl = xx["pl"]
    ret = bool(_g(ext, "ret", True))
    fnpf = bool(_g(ext, "fnpf", False))
    tcS, tcB, tlS, tlH = r1_flags(X)
    if mut == "cap":
        tcS = tcB = False
    if mut == "load":
        tlS = tlH = [False] * K
    S = (False, True)
    capR, capS, ldR, ldS = r1_moves(X, tcS, tcB, tlS, tlH)

    def actv(l, s):
        if b["st"] == "wb" and l == b["cur"] and s == b["sel"][b["cur"]] and ret:
            return False
        if ((cap_to(b, l, s) and not capR(l, s)) or capS(l, s)
                or (load_to_r(b, l, s) and not ldR(l, s)) or ldS(l, s)):
            return True
        return b["actv"][l][int(s)]

    def npf(l, s):
        if capS(l, s) or (cap_to(b, l, s) and not capR(l, s)):
            return fnpf
        if ldS(l, s) or (load_to_r(b, l, s) and not ldR(l, s)):
            return b["bnpf"][l]
        return b["npf"][l][int(s)]

    def sq(l, s):
        if capS(l, s) or (cap_to(b, l, s) and not capR(l, s)):
            return b["psq"]
        if ldS(l, s) or (load_to_r(b, l, s) and not ldR(l, s)):
            return b["bsq"][l]
        return b["sq"][l][int(s)]

    def buf(l):
        if cap_buf(b, l) or (l == pl and tcB):
            return True
        if (load_to_r(b, l, True) or load_to_r(b, l, False)) and not tlH[l]:
            return False
        return b["buf"][l]

    iss = xx["pst"] == "scan" and y["pst"] != "scan"
    y1 = dict(y)
    y1["actv"] = [[actv(l, s) for s in S] for l in range(K)]
    y1["npf"] = [[npf(l, s) for s in S] for l in range(K)]
    y1["sq"] = [[sq(l, s) for s in S] for l in range(K)]
    y1["buf"] = [buf(l) for l in range(K)]
    y1["bnpf"] = [fnpf if (l == pl and tcB) else y["bnpf"][l] for l in range(K)]
    y1["bsq"] = [b["psq"] if (l == pl and tcB) else y["bsq"][l] for l in range(K)]
    y1["pslot"] = (not xx["sel"][y["pl"]]) if (iss and pet) else y["pslot"]
    return y1


#: must-fire switch (model/mf_rule1.py): None, "cap" or "load"
RULE1_MUT = None


def step_bkkr(P, X, ext, fl, k, tm=None):
    """SwapRenK.stepBKKR: the RTL's flush step (keep-flush of `fl`, kept index `k`, the kill).
    K5 per path (Wilson 11-24): `tm[l]` marks l's flush a timeout -- an in-flight fetch of the
    flushed lane is then killed only when it is not the kept word (psq != k); at an edge always."""
    tm = tm or [False] * K
    b = base_k(X)
    pet = bool(_g(ext, "pet", False))
    y0 = step_br(P, b, ext)
    y = rule1(P, X, pet, y0, ext, RULE1_MUT)
    kc = kc_k(X)
    S = (False, True)
    x2 = dict(y)
    x2["actv"] = [[(has_edge(b, l, k[l]) and s == keep_slot(b, l, k[l])) if fl[l]
                   else (False if (kc and l == b["pl"] and cap_to(b, l, s)) else y["actv"][l][int(s)])
                   for s in S] for l in range(K)]
    x2["sel"] = [keep_slot(b, l, k[l]) if fl[l] else y["sel"][l] for l in range(K)]
    x2["ts"] = [b["now"] if fl[l] else y["ts"][l] for l in range(K)]   # K4: ts = the edge cycle
    x2["buf"] = [False if fl[l] else (False if (kc and l == b["pl"]) else y["buf"][l])
                 for l in range(K)]
    x2["sq"] = [[y["nr"][l] if (fl[l] and s == keep_slot(b, l, k[l])) else y["sq"][l][int(s)]
                 for s in S] for l in range(K)]
    xx = X["x"]
    if xx["pst"] == "cap":
        pk = False
    else:
        pk = bool(X["pkill"] or (fl[xx["pl"]] and xx["pst"] in ("req", "wait")
                                 and not (tm[xx["pl"]] and xx["psq"] == k[xx["pl"]])))
    # ghost (K4): set at a flush, cleared at the lane's writeback when it moves ts (dly + ext > 0)
    xd = int(_g(ext, "xd", 0))
    reb0 = X.get("reb", [False] * K)
    reb = [True if fl[l] else (False if (xx["st"] == "wb" and l == xx["cur"]
                                         and P["dly"][l] + xd > 0) else bool(reb0[l]))
           for l in range(K)]
    # rule 1's tags (SwapRenK.stepBKKR): set at a tagged issue, cleared at the capture; the
    # buffer's set by the capture into it (to the fetch's tag), kept while it holds
    tcS, tcB, _tlS, _tlH = r1_flags(X)
    pedge0 = bool(X.get("pedge", False))
    bedge0 = X.get("bedge", [False] * K)
    if xx["pst"] == "cap":
        pedge = False
    elif xx["pst"] == "scan" and y0["pst"] != "scan":
        pedge = pet
    else:
        pedge = pedge0
    bedge = [pedge0 if ((l == xx["pl"] and tcB) or cap_buf(b, l))
             else (bool(bedge0[l]) if y["buf"][l] else False) for l in range(K)]
    # the slots' tags (SwapRenK.stepBKKR sedge)
    capR, capS, ldR, ldS = r1_moves(X, tcS, tcB, _tlS, _tlH)
    sedge0 = X.get("sedge", [[False, False]] * K)
    kc = kc_k(X)

    def sg(l, s):
        if fl[l]:
            return has_edge(b, l, k[l]) and s == keep_slot(b, l, k[l]) and not tm[l]
        if kc and l == b["pl"] and cap_to(b, l, s):
            return False
        if y["actv"][l][int(s)]:
            if capS(l, s) or (cap_to(b, l, s) and not capR(l, s)):
                return pedge0
            if ldS(l, s) or (load_to_r(b, l, s) and not ldR(l, s)):
                return bool(bedge0[l])
            return bool(sedge0[l][int(s)])
        return False
    sedge = [[sg(l, s) for s in (False, True)] for l in range(K)]
    return {"x": x2, "pkill": pk, "reb": reb, "pedge": pedge, "bedge": bedge, "sedge": sedge}


def hit_a(A, l):
    """FlushHeld.EngBA.hit: armed and the edge is this cycle"""
    return A["armed"][l] and A["X"]["x"]["now"] == A["armE"][l]


def tmo_a(A, l, win):
    """ArmT.EngBA.tmo (ruling 1b: at the pick): armed, the deadline (release) reached, the
    dispatcher idle, the scheduler (unmasked, `win`) naming the lane, no edge this cycle"""
    x = A["X"]["x"]
    return (A["armed"][l] and x["ts"][l] <= x["now"] and x["st"] == "idle" and win == l
            and (TIE_MUT or not hit_a(A, l)))


#: must-fire (model/mf_tie.py, LATER-26): the timeout ignores an edge on its own pick cycle -- the
#: pre-6eec010 plain-ARM tie (V2E5), the deadline exclusive
TIE_MUT = False


def ends_a(A, l, win):
    """ArmT.EngBA.ends"""
    return hit_a(A, l) or tmo_a(A, l, win)


def arms_a(A, l, ret, is_arm):
    """FlushHeld.EngBA.arms: a retiring writeback of an ARM"""
    x = A["X"]["x"]
    return x["st"] == "wb" and l == x["cur"] and bool(ret) and bool(is_arm)


def win_a(win, armed):
    """FlushHeld.winA: the dispatcher never picks an armed lane"""
    return None if (win is not None and armed[win]) else win


def step_btr(P, A, ext):
    """RtlRun.stepBTR: one cycle of the RTL-side armed run, both FT paths."""
    ret = bool(_g(ext, "ret", True))
    is_arm = bool(_g(ext, "is_arm", False))
    edge = _g(ext, "edge", [0] * K)
    k = _g(ext, "k", [0] * K)
    fl = [ends_a(A, l, _g(ext, "win")) for l in range(K)]
    ar = [arms_a(A, l, ret, is_arm) for l in range(K)]
    ext2 = dict(ext)
    ext2["win"] = win_a(_g(ext, "win"), A["armed"])
    tm = [tmo_a(A, l, _g(ext, "win")) for l in range(K)]
    X2 = step_bkkr(P, A["X"], ext2, fl, k, tm)
    if any(tm):                                   # ArmT.EngBK.keepTs (ts and reb)
        ts0 = A["X"]["x"]["ts"]
        reb0 = A["X"].get("reb", [False] * K)
        X2 = dict(X2)
        X2["x"] = dict(X2["x"])
        X2["x"]["ts"] = [ts0[l] if tm[l] else X2["x"]["ts"][l] for l in range(K)]
        X2["reb"] = [bool(reb0[l]) if tm[l] else X2["reb"][l] for l in range(K)]
    armed = [False if fl[l] else (True if ar[l] else A["armed"][l]) for l in range(K)]
    armE = [edge[l] if ar[l] else A["armE"][l] for l in range(K)]
    return {"X": X2, "armed": armed, "armE": armE}



def tmo_p(B, l, win):
    """ArmP.EngBP.tmo: ArmT's timeout, never for a no-timeout ARM"""
    return tmo_a(B["A"], l, win) and not B["nt"][l]


def step_bpr(P, B, ext):
    """ArmP.stepBPR: the RTL-side armed run with the ARM's latches (FALLTHROUGH `ft`, release
    offset `off`, no-timeout `nt`) and the halted lanes. Only a FALLTHROUGH end flushes; a plain
    edge rebases ts to now + off (reb only when off = 0) without a flush; a plain timeout halts.
    State B = {"A": <step_btr state>, "ft", "off", "nt", "halt": [..]*K}; the ARM's word fields
    are ext["is_ft"], ext["off_w"], ext["nt_w"]. The clocked park (Wilson 11-23: it clears
    FALLTHROUGH): ext["park"] arms the writeback lane with ft False, nt True, off ext["hd_w"];
    ext["wd"][l] is the watchdog (CK_STRETCH_TO) firing on lane l: halt and disarm."""
    A = B["A"]
    x = A["X"]["x"]
    ret = bool(_g(ext, "ret", True))
    is_arm = bool(_g(ext, "is_arm", False))
    edge = _g(ext, "edge", [0] * K)
    k = _g(ext, "k", [0] * K)
    win = _g(ext, "win")
    L = range(K)
    tm = [tmo_p(B, l, win) for l in L]
    en = [hit_a(A, l) or tm[l] for l in L]
    fl = [en[l] and B["ft"][l] for l in L]
    pe = [hit_a(A, l) and not B["ft"][l] for l in L]
    ph = [tm[l] and not B["ft"][l] for l in L]
    mask = [A["armed"][l] or B["halt"][l] for l in L]
    ar = [arms_a(A, l, ret, is_arm) for l in L]
    pk = [x["st"] == "wb" and l == x["cur"] and bool(_g(ext, "park", False)) for l in L]
    wd = _g(ext, "wd", [False] * K)
    P2 = dict(P)
    P2["live"] = [P["live"][l] and not B["halt"][l] for l in L]      # Program.haltP
    ext2 = dict(ext)
    ext2["win"] = win_a(win, mask)
    X2 = dict(step_bkkr(P2, A["X"], ext2, fl, k, tm))
    X2["x"] = dict(X2["x"])
    ts0 = x["ts"]
    reb0 = A["X"].get("reb", [False] * K)
    ts = [ts0[l] if tm[l] else X2["x"]["ts"][l] for l in L]           # EngBK.keepTs
    reb = [bool(reb0[l]) if tm[l] else X2["reb"][l] for l in L]
    X2["x"]["ts"] = [x["now"] + B["off"][l] if pe[l] else ts[l] for l in L]   # EngBK.rebase
    X2["reb"] = [(B["off"][l] == 0) if pe[l] else reb[l] for l in L]
    armed = [False if (en[l] or wd[l]) else (True if (ar[l] or pk[l]) else A["armed"][l])
             for l in L]
    armE = [edge[l] if (ar[l] or pk[l]) else A["armE"][l] for l in L]
    return {"A": {"X": X2, "armed": armed, "armE": armE},
            "ft": [False if pk[l] else (bool(_g(ext, "is_ft", True)) if ar[l] else B["ft"][l])
                   for l in L],
            "off": [int(_g(ext, "hd_w", 0)) if pk[l] else
                    (int(_g(ext, "off_w", 0)) if ar[l] else B["off"][l]) for l in L],
            "nt": [True if pk[l] else (bool(_g(ext, "nt_w", False)) if ar[l] else B["nt"][l])
                   for l in L],
            "halt": [B["halt"][l] or ph[l] or bool(wd[l]) for l in L]}


def step_bpq(P, Q, ext):
    """ArmQ.stepBPQ: step_bpr on Q["B"] and the QUAL latch (l_armqual): the clocked park clears it
    (Wilson 11-23), an ARM's writeback sets it from count[1] (ext["qual_w"]), else it holds."""
    B = Q["B"]
    A = B["A"]
    x = A["X"]["x"]
    ret = bool(_g(ext, "ret", True))
    is_arm = bool(_g(ext, "is_arm", False))
    L = range(K)
    pk = [x["st"] == "wb" and l == x["cur"] and bool(_g(ext, "park", False)) for l in L]
    ar = [arms_a(A, l, ret, is_arm) for l in L]
    qw = bool(_g(ext, "qual_w", False))
    return {"B": step_bpr(P, B, ext),
            "qual": [False if pk[l] else (qw if ar[l] else Q["qual"][l]) for l in L]}

def step_bq2(P, Q2, ext):
    """ArmL2.stepBQ2: step_bpq on Q2["Q"] and the two-pin level latch (l_arm2): the clocked park
    clears it (Wilson 11-23), an ARM's writeback sets it from mod[0] (ext["arm2_w"]), else it
    holds."""
    Q = Q2["Q"]
    B = Q["B"]
    A = B["A"]
    x = A["X"]["x"]
    ret = bool(_g(ext, "ret", True))
    is_arm = bool(_g(ext, "is_arm", False))
    L = range(K)
    pk = [x["st"] == "wb" and l == x["cur"] and bool(_g(ext, "park", False)) for l in L]
    ar = [arms_a(A, l, ret, is_arm) for l in L]
    a2 = bool(_g(ext, "arm2_w", False))
    return {"Q": step_bpq(P, Q, ext),
            "arm2": [False if pk[l] else (a2 if ar[l] else Q2["arm2"][l]) for l in L]}


def self_test_rtl(seeds=10, cycles=5000):
    """With no no-swap writeback, the RTL's buffered step IS BufEng's on well-formed states (the
    head-first load meets the spare load: a buffered word sits behind a valid head, WfB.bh)."""
    for seed in range(seeds):
        rng = random.Random(1000 + seed)
        P = {"live": [rng.random() < 0.85 for _ in range(K)],
             "dly": [rng.randint(3, 40) for _ in range(K)], "pick": seed % 2 == 1}
        x = empty_state(usb_on=False)
        for _ in range(cycles):
            rel = [l for l in range(K) if P["live"][l] and x["ts"][l] <= x["now"]]
            win = rng.choice(rel) if rel and rng.random() < 0.8 else None
            cand = [l for l in range(K) if sreq_ok(P, x, l)]
            sreq = rng.choice(cand) if cand and rng.random() < 0.5 else None
            ext = {"win": win, "sreq": sreq, "ret": rng.random() < 0.9, "xd": rng.randint(0, 5),
                   "fnpf": rng.random() < 0.2,
                   "pick": rng.randrange(K) if rng.random() < 0.8 else None,
                   "usb_rx": rng.random() < 0.001, "nw": [False] * K}
            a, b = step_b(P, x, ext), step_br(P, x, ext)
            if a != b:
                print("FAIL rtl seed %d now %d: step_br differs from step_b on %s"
                      % (seed, x["now"], diff(a, b, ghosts=True)))
                return 1
            x = a
    print("step_br self-test: %d seeds x %d cycles: with no no-swap writeback step_br == step_b"
          % (seeds, cycles))
    return 0


GHOSTS = ("sq", "bsq", "psq", "nr")


def diff(a, b, ghosts=False):
    """The fields where two states differ (ghosts excluded unless asked): the replay's compare."""
    return sorted(k for k in a if (ghosts or k not in GHOSTS) and a.get(k) != b.get(k))


def empty_state(now=0, ts=None, usb_on=None):
    """All slots and buffers empty, port scanning, dispatch idle, ghosts 0."""
    x = {
        "now": now, "actv": [[False, False] for _ in range(K)], "sel": [False] * K,
        "ts": list(ts) if ts is not None else [now] * K,
        "pst": "scan", "pl": 0, "prr": 0, "pbr1": False, "pslot": False, "winq": None,
        "st": "idle", "cur": 0, "npf": [[False, False] for _ in range(K)],
        "buf": [False] * K, "bnpf": [False] * K, "pb": False,
        "sq": [[0, 0] for _ in range(K)], "bsq": [0] * K, "psq": 0, "nr": [0] * K,
    }
    if usb_on is not None:
        x["usb_on"] = usb_on
    return x


# ---------------------------------------------------------------- K6Spec.lean (A4, piece 5)
# The replay target (Wilson 12-01, ruling 1): K6's armed step `stepBT6`. It is stepBTR's shape
# with the flush step `stepBK6`: the no-swap at an FT ARM's writeback is computed on the state
# (`nwK ftw X l = ftw l && X.ftk6 l`), not a free input; at K5's survive the in-flight fetch's
# ghost index is relabelled the lane's next retirement index.

#: must-fire switch (A4): None, "nw_raw" (the no-swap read straight from the FT writeback,
#: ft_k6 ignored) or "no_relabel" (K5's survive leaves the in-flight ghost index alone)
K6_MUT = None


def nw_k(ftw, X, l):
    """K6Spec.nwK"""
    if K6_MUT == "nw_raw":
        return bool(ftw[l])
    return bool(ftw[l]) and ftk6(X, l)


def surv_k(X, fl, tm, k):
    """K6Spec.EngBK.survK: a timeout flush of the in-flight lane whose fetch (P_REQ / P_WAIT)
    carries the kept word"""
    xx = X["x"]
    pl = xx["pl"]
    return bool(fl[pl] and xx["pst"] in ("req", "wait") and tm[pl] and xx["psq"] == k[pl])


def step_bk6(P, X, ext, ftw, fl, tm, k):
    """K6Spec.stepBK6: stepBKKR with nw = nwK ftw X; the survive relabel of the ghost psq."""
    ext2 = dict(ext)
    ext2["nw"] = [nw_k(ftw, X, l) for l in range(K)]
    Z = step_bkkr(P, X, ext2, fl, k, tm)
    if surv_k(X, fl, tm, k) and K6_MUT != "no_relabel":
        Z = dict(Z)
        Z["x"] = dict(Z["x"])
        Z["x"]["psq"] = Z["x"]["nr"][X["x"]["pl"]]
    return Z


def step_bt6(P, A, ext):
    """K6Spec.stepBT6: one cycle of K6's armed run. `ext` as step_btr's, with `ftw` (the FT
    ARM writebacks, per lane) for `nw`. The dispatcher is masked by `armed`; the flush set is the
    armings that end (edge or timeout, with the UNMASKED winner); a timeout keeps ts and reb."""
    ret = bool(_g(ext, "ret", True))
    is_arm = bool(_g(ext, "is_arm", False))
    edge = _g(ext, "edge", [0] * K)
    k = _g(ext, "k", [0] * K)
    ftw = _g(ext, "ftw", [False] * K)
    win = _g(ext, "win")
    fl = [ends_a(A, l, win) for l in range(K)]
    tm = [tmo_a(A, l, win) for l in range(K)]
    ar = [arms_a(A, l, ret, is_arm) for l in range(K)]
    ext2 = dict(ext)
    ext2["win"] = win_a(win, A["armed"])
    X2 = step_bk6(P, A["X"], ext2, ftw, fl, tm, k)
    if any(tm):                                   # ArmT.EngBK.keepTs (ts and reb)
        ts0 = A["X"]["x"]["ts"]
        reb0 = A["X"].get("reb", [False] * K)
        X2 = dict(X2)
        X2["x"] = dict(X2["x"])
        X2["x"]["ts"] = [ts0[l] if tm[l] else X2["x"]["ts"][l] for l in range(K)]
        X2["reb"] = [bool(reb0[l]) if tm[l] else X2["reb"][l] for l in range(K)]
    armed = [False if fl[l] else (True if ar[l] else A["armed"][l]) for l in range(K)]
    armE = [edge[l] if ar[l] else A["armE"][l] for l in range(K)]
    return {"X": X2, "armed": armed, "armE": armE}


#: must-fire (gate_replay_k6 M_RK6_NOWF, POS-1 item 2): the window's fire input dropped
WF_MUT = False
#: must-fire (test/run_contracts.py M_RK6_PLAIN_FLUSH, bufeng_cycle, 12-24): a PLAIN ARM's edge
#: flushes the lane as a FALLTHROUGH end does, dropping the spare -- the Lean K6 model's reading.
#: The RTL flushes only at a FALLTHROUGH end (pe_engine `ft_edge_flush`, `l_armft & ft_skip_on`),
#: so a plain ARM keeps its spare; the replay of a plain-ARM trace must diverge under it
PLAIN_FLUSH_MUT = False


def step_bpr6(P, Bs, ext):
    """K6P.stepBPR6: ArmP.stepBPR's latches on K6's flush step (step_bk6). State
    Bs = {"A": <step_bt6 state>, "ft", "off", "nt", "halt"}; ext as step_bpr's plus `ftw`. Only a
    FALLTHROUGH end flushes; a plain edge rebases ts to now + off (reb only when off = 0); a plain
    timeout halts; a no-timeout ARM never times out. With every armed lane FT-latched, nothing
    halted, no park and no watchdog it IS step_bt6 (K6P.stepBPR6_A_eq)."""
    A = Bs["A"]
    x = A["X"]["x"]
    ret = bool(_g(ext, "ret", True))
    is_arm = bool(_g(ext, "is_arm", False))
    edge = _g(ext, "edge", [0] * K)
    k = _g(ext, "k", [0] * K)
    ftw = _g(ext, "ftw", [False] * K)
    win = _g(ext, "win")
    L = range(K)
    tm = [tmo_p(Bs, l, win) for l in L]
    en = [hit_a(A, l) or tm[l] for l in L]
    fl = [en[l] and (Bs["ft"][l] or (PLAIN_FLUSH_MUT and hit_a(A, l))) for l in L]
    # the edge's rebase (ck_rebase, every ARM): a plain edge, or an FT edge with an offset (POS-4's
    # HALF FT on the USB lane: the flush, then ts := now + l_t / 2); an FT edge at offset 0 is
    # the flush's own ts := now (K6P.EngBP.pe6)
    pe = [hit_a(A, l) and (not Bs["ft"][l] or Bs["off"][l] != 0) for l in L]
    ph = [tm[l] and not Bs["ft"][l] for l in L]
    mask = [A["armed"][l] or Bs["halt"][l] for l in L]
    ar = [arms_a(A, l, ret, is_arm) for l in L]
    pk = [x["st"] == "wb" and l == x["cur"] and bool(_g(ext, "park", False)) for l in L]
    wd = _g(ext, "wd", [False] * K)
    P2 = dict(P)
    P2["live"] = [P["live"][l] and not Bs["halt"][l] for l in L]      # Program.haltP
    ext2 = dict(ext)
    ext2["win"] = win_a(win, mask)
    ext2["ftfl"] = fl
    X2 = dict(step_bk6(P2, A["X"], ext2, ftw, fl, tm, k))
    X2["x"] = dict(X2["x"])
    ts0 = x["ts"]
    reb0 = A["X"].get("reb", [False] * K)
    ts = [ts0[l] if tm[l] else X2["x"]["ts"][l] for l in L]           # EngBK.keepTs
    reb = [bool(reb0[l]) if tm[l] else X2["reb"][l] for l in L]
    X2["x"]["ts"] = [x["now"] + Bs["off"][l] if pe[l] else ts[l] for l in L]  # EngBK.rebase
    X2["reb"] = [(Bs["off"][l] == 0) if pe[l] else reb[l] for l in L]
    # POS-1 item 2 (12-10): the window's fire (pe_engine win_fire, EARLY or LATE) on an armed
    # windowed lane: l_timestamp := now and its no-timeout bit cleared, so its next pick takes
    # the ARM's timeout path. Exclusive with its edge (arm_hit masks a fire) and with a timeout
    # (a windowed ARM is armed no-timeout until it fires).
    wf = [False] * K if WF_MUT else _g(ext, "wf", [False] * K)
    X2["x"]["ts"] = [x["now"] if wf[l] else X2["x"]["ts"][l] for l in L]
    X2["reb"] = [False if wf[l] else X2["reb"][l] for l in L]
    armed = [False if (en[l] or wd[l]) else (True if (ar[l] or pk[l]) else A["armed"][l])
             for l in L]
    armE = [edge[l] if (ar[l] or pk[l]) else A["armE"][l] for l in L]
    return {"A": {"X": X2, "armed": armed, "armE": armE},
            "ft": [False if pk[l] else (bool(_g(ext, "is_ft", True)) if ar[l] else Bs["ft"][l])
                   for l in L],
            "off": [int(_g(ext, "hd_w", 0)) if pk[l] else
                    (int(_g(ext, "off_w", 0)) if ar[l] else Bs["off"][l]) for l in L],
            "nt": [False if wf[l] else (True if pk[l] else
                   (bool(_g(ext, "nt_w", False)) if ar[l] else Bs["nt"][l])) for l in L],
            "halt": [Bs["halt"][l] or ph[l] or bool(wd[l]) for l in L]}


def a0_k6(usb_on=False, now=0):
    """The armed run's start: everything empty, nothing armed, no tags."""
    return {"X": {"x": empty_state(now=now, usb_on=usb_on), "pkill": False,
                  "reb": [False] * K, "pedge": False, "bedge": [False] * K,
                  "sedge": [[False, False] for _ in range(K)]},
            "armed": [False] * K, "armE": [0] * K}


#: must-fire switch (gate_replay_k6 M_RK6_KEEP_TMO): the word being captured at an FT edge that finds no
#: edge word is taken for the kept one (the index rule until 12-29)
KKEEP_MUT = False


def k_kept(gh, A):
    """The kept index per lane, in FETCH order (12-05, RTL-6 desk; K6Ord.Ord6 / OrderH: indices
    number words as fetched, and on K6 the edge word may be fetched before PC+1):
      * an FT edge (the hit) keeps the TAGGED word -- the edge word (K1 / FTKEEP): the valid
        slot whose tag is set, else the tagged buffer, else the tagged in-flight fetch; with the
        edge word held nowhere (12-29) an index no held or in-flight word has, so none is kept
        (an untagged word being captured in the edge's cycle is PC+1, and the RTL drops it);
      * otherwise (a timeout, Lean `keepT`) the head's index if the head is valid, else the
        in-flight fetch of the lane (K5's survive), else the next index.
    `gh` is kept for the call shape; the old program-order rule (nr + 1 on an FT edge) gave the
    edge word PC+1's index on K6 and kept the wrong word."""
    X = A["X"]
    x = X["x"]
    out = []
    for l in range(K):
        held = nslots(x, l) + (1 if x["buf"][l] else 0)
        nxt = x["nr"][l] + held
        if gh["ft"][l] and hit_a(A, l):
            k = None
            for s_ in (x["sel"][l], not x["sel"][l]):
                if x["actv"][l][s_] and X["sedge"][l][s_]:
                    k = x["sq"][l][s_]
                    break
            if k is None and x["buf"][l] and X["bedge"][l]:
                k = x["bsq"][l]
            if k is None and X["pedge"] and x["pst"] != "scan" and x["pl"] == l and not X["pkill"]:
                k = x["psq"]
            fly = x["pst"] != "scan" and x["pl"] == l and not KKEEP_MUT
            out.append(nxt + int(fly) if k is None else k)
        else:
            # Lean keepT: the head if valid; else the next word to retire (index nr) -- which,
            # in flight, is K5's survive (Ord6.o4: an in-flight fetch carries nr + nslots)
            if x["actv"][l][x["sel"][l]]:
                out.append(x["sq"][l][x["sel"][l]])
            else:
                out.append(x["nr"][l])
    return out


def issue_target(P, A, sreq):
    """(lane, ghost index) of the fetch this cycle issues, or None (portNextB leaving scan)."""
    X = A["X"]
    x = X["x"]
    if x["pst"] != "scan":
        return None
    b = base_k(X)
    np_ = port_next_b(P, usb_of(P, b), sreq, b)
    if np_[0] == "scan":
        return None
    w = np_[1]
    return w, x["nr"][w] + nslots(x, w)


def pet_index(P, A, sreq, gh):
    """The tag, in index form: the issue fetches an FT-armed lane's PC+2 (its edge word), while
    the lane's head is valid. 12-07 (item 7a): the RTL tags only while the ARM is still in the
    lane (in the head, or in the spare behind a valid head), so the head is valid. The index
    form alone tagged issues to K6's flush-keep state (head empty, kept edge word in the spare;
    legal by Wf6.hf), which broke TagProv.iss on synthetic seeds 0, 1, 3."""
    t = issue_target(P, A, sreq)
    if t is None:
        return False
    w, idx = t
    return bool(A["armed"][w] and gh["ft"][w] and idx == gh["nr"][w] + 1
                and head_valid(A["X"]["x"], w))


def gh_track(gh, A, ext, A2):
    """Record each arming: the index after the ARM and whether it is an FT ARM."""
    ret = bool(_g(ext, "ret", True))
    is_arm = bool(_g(ext, "is_arm", False))
    for l in range(K):
        if arms_a(A, l, ret, is_arm):
            gh["nr"][l] = A2["X"]["x"]["nr"][l]
            gh["ft"][l] = bool(_g(ext, "ftw", [False] * K)[l])


def _flush_ok(P, A, ext):
    """Lean FlushKill.FlushOk part 2 (part 1 holds by winA): in a cycle that flushes lane l, the
    port issues no fetch for l. The RTL meets it by its ft_flush mask; Ord6 / ord6_step assume it."""
    fl = [ends_a(A, l, ext["win"]) for l in range(K)]
    t = issue_target(P, A, ext["sreq"])
    return t is None or not fl[t[0]]


def _rand_ext_k6(P, A, rng, gh, arm_rate, ft_rate, tries=50):
    """Random inputs that meet Lean's FlushOk (12-06): re-drawn until no fetch issues for a lane
    flushed in the same cycle (the 12-05 finding: seed 5 broke Ord6 at cycle 81 by issuing for
    a lane in its flush cycle). `_premise_broken` marks a draw that never met it."""
    for _ in range(tries):
        ext = _draw_ext_k6(P, A, rng, gh, arm_rate, ft_rate)
        if _flush_ok(P, A, ext):
            return ext
    ext["_premise_broken"] = True
    return ext


def _draw_ext_k6(P, A, rng, gh, arm_rate, ft_rate):
    x = A["X"]["x"]
    rel = [l for l in range(K) if P["live"][l] and x["ts"][l] <= x["now"]]
    win = rng.choice(rel) if rel and rng.random() < 0.8 else None
    cand = [l for l in range(K) if sreq_ok(P, x, l)]
    sreq = rng.choice(cand) if cand and rng.random() < 0.5 else None
    ret = rng.random() < 0.9
    is_arm = rng.random() < arm_rate
    ft = rng.random() < ft_rate
    ext = {"win": win, "sreq": sreq, "ret": ret, "xd": rng.randint(0, 5),
           "fnpf": rng.random() < 0.2,
           "pick": rng.randrange(K) if rng.random() < 0.8 else None,
           "usb_rx": False, "is_arm": is_arm,
           "ftw": [bool(is_arm and ft and arms_a(A, l, ret, True)) for l in range(K)],
           "edge": [x["now"] + rng.randint(2, 90) for _ in range(K)],
           "k": k_kept(gh, A), "nw": [False] * K}
    ext["pet"] = pet_index(P, A, sreq, gh)
    return ext


def _diff_a(a, b, ghosts=False):
    d = ["x." + f for f in diff(a["X"]["x"], b["X"]["x"], ghosts=ghosts)]
    for f in ("pkill", "reb", "pedge", "bedge", "sedge"):
        if a["X"].get(f) != b["X"].get(f):
            d.append(f)
    for f in ("armed", "armE"):
        if a[f] != b[f]:
            d.append(f)
    return d


def self_test_k6(seeds=10, cycles=20000):
    """(1) With no FT writeback, step_bt6 IS step_btr (no-swap off), the ghost psq aside at K5's
    survive (stepBT6_quiet's content). (2) With FT ARMs, `nw_raw` diverges from the clean step on
    the same state, and the situations happen (vacuity). (3) At every reachable survive the
    relabel is the IDENTITY: the kept word is the timeout's PC+1, index `nr` (the armed lane
    retires nothing), so the in-flight index already is `nr` (S1b's order). `no_relabel` is
    therefore a PLANTED must-fire: a survive state with the in-flight index and `k` moved off
    `nr` together, where the clean step relabels and the mutant does not."""
    global K6_MUT
    n = {"surv": 0, "flush": 0, "ftw": 0, "nwk": 0, "nwk_off": 0, "pet": 0,
         "mf_nw_raw": 0, "mf_no_relabel": 0, "surv_id": 0, "broken": 0}
    for seed in range(seeds):
        for phase in ("quiet", "ft"):
            rng = random.Random(7000 + seed * 2 + (phase == "ft"))
            P = {"live": [rng.random() < 0.9 for _ in range(K)],
                 "dly": [rng.randint(3, 40) for _ in range(K)], "pick": seed % 2 == 1}
            A = a0_k6(usb_on=False)
            gh = {"nr": [0] * K, "ft": [False] * K}
            for _ in range(cycles):
                ext = _rand_ext_k6(P, A, rng, gh, 0.25, 0.0 if phase == "quiet" else 0.6)
                n["broken"] += bool(ext.get("_premise_broken"))
                win = ext["win"]
                fl = [ends_a(A, l, win) for l in range(K)]
                tm = [tmo_a(A, l, win) for l in range(K)]
                sv = surv_k(A["X"], fl, tm, ext["k"])
                n["surv"] += sv
                n["flush"] += any(fl)
                a = step_bt6(P, A, ext)
                if sv:
                    if a["X"]["x"]["psq"] != A["X"]["x"]["psq"]:
                        print("FAIL k6 seed %d now %d: a reachable survive relabelled psq %d -> %d"
                              % (seed, A["X"]["x"]["now"], A["X"]["x"]["psq"], a["X"]["x"]["psq"]))
                        return 1
                    n["surv_id"] += 1
                    pl = A["X"]["x"]["pl"]
                    Ap = copy.deepcopy(A)
                    off = A["X"]["x"]["nr"][pl] + 5
                    Ap["X"]["x"]["psq"] = off
                    extp = dict(ext)
                    extp["k"] = list(ext["k"])
                    extp["k"][pl] = off
                    cl = step_bt6(P, Ap, extp)
                    K6_MUT = "no_relabel"
                    try:
                        mm = step_bt6(P, Ap, extp)
                    finally:
                        K6_MUT = None
                    if cl["X"]["x"]["psq"] != mm["X"]["x"]["psq"]:
                        n["mf_no_relabel"] += 1
                if phase == "quiet":
                    b = step_btr(P, A, ext)
                    d = _diff_a(a, b)
                    if d or (not sv and a["X"]["x"]["psq"] != b["X"]["x"]["psq"]):
                        print("FAIL k6 quiet seed %d now %d: %s" % (seed, A["X"]["x"]["now"],
                                                                    d or ["psq"]))
                        return 1
                else:
                    for l in range(K):
                        if ext["ftw"][l]:
                            n["ftw"] += 1
                            if nw_k(ext["ftw"], A["X"], l):
                                n["nwk"] += 1
                            else:
                                n["nwk_off"] += 1
                    n["pet"] += ext["pet"]
                    for m in ("nw_raw",):
                        K6_MUT = m
                        try:
                            mm = step_bt6(P, A, ext)
                        finally:
                            K6_MUT = None
                        if _diff_a(a, mm, ghosts=True):
                            n["mf_" + m] += 1
                gh_track(gh, A, ext, a)
                A = a
    vac = [s for s in ("surv", "flush", "ftw", "nwk", "nwk_off", "pet") if n[s] == 0]
    if vac:
        print("FAIL k6: vacuous, never happened: %s" % ", ".join(vac))
        return 1
    dead = [m for m in ("mf_nw_raw", "mf_no_relabel") if n[m] == 0]
    if dead:
        print("FAIL k6: must-fire never diverged: %s" % ", ".join(dead))
        return 1
    print("step_bt6 self-test: %d seeds x %d cycles x 2 phases: quiet == step_btr; FT writebacks "
          "%d (no-swap %d, swap %d), tagged issues %d, flushes %d, survives %d (relabel the identity at "
          "all %d); must-fires RED: nw_raw on %d cycles, no_relabel (planted) on %d; inputs meet "
          "FlushOk on all but %d draws" % (
              seeds, cycles, n["ftw"], n["nwk"], n["nwk_off"], n["pet"], n["flush"], n["surv"],
              n["surv_id"], n["mf_nw_raw"], n["mf_no_relabel"], n["broken"]))
    return 0


# ---------------------------------------------------------------- self-test
# The contracts Lean assumes are sampled at random (win: a live released lane or None;
# sreq: SReqB), and the theorems Lean proves under them are checked each cycle:
# WfB (wfB_run), OrdB (order_kept's invariant), and held_run's conservation.

def sreq_ok(P, x, w):
    """SReqB for one pick."""
    return (P["live"][w] and head_valid(x, w) and not x["buf"][w]
            and not x["npf"][w][int(x["sel"][w])]
            and (not spare_valid(x, w) or not x["npf"][w][int(not x["sel"][w])]))


def wf_b(x):
    """WfB: the failed fields (empty = holds)."""
    bad = []
    if x["st"] != "idle" and not head_valid(x, x["cur"]):
        bad.append("disp")
    if any(not head_valid(x, l) and spare_valid(x, l) for l in range(K)):
        bad.append("hf")
    fl = x["pst"] != "scan"
    if fl and not x["pb"] and x["actv"][x["pl"]][int(x["pslot"])]:
        bad.append("fe")
    if fl and x["buf"][x["pl"]]:
        bad.append("fnb")
    if any(x["buf"][l] and not head_valid(x, l) for l in range(K)):
        bad.append("bh")
    if fl and not x["pb"] and x["pslot"] != x["sel"][x["pl"]] and not head_valid(x, x["pl"]):
        bad.append("sf")
    return bad


def ord_b(x):
    """OrdB: the failed fields (empty = holds)."""
    bad = []
    for l in range(K):
        if head_valid(x, l) and x["sq"][l][int(x["sel"][l])] != x["nr"][l]:
            bad.append("o1@%d" % l)
        if spare_valid(x, l) and x["sq"][l][int(not x["sel"][l])] != x["nr"][l] + 1:
            bad.append("o2@%d" % l)
        if x["buf"][l] and x["bsq"][l] != x["nr"][l] + nslots(x, l):
            bad.append("o3@%d" % l)
    if x["pst"] != "scan" and x["psq"] != x["nr"][x["pl"]] + nslots(x, x["pl"]):
        bad.append("o4")
    return bad


def self_test(seeds=20, cycles=20000):
    worst = 0
    for seed in range(seeds):
        rng = random.Random(seed)
        P = {"live": [rng.random() < 0.85 for _ in range(K)],
             "dly": [rng.randint(3, 40) for _ in range(K)],
             "pick": seed % 2 == 1}
        x = empty_state(usb_on=False if seed % 3 else None)
        if "usb_on" not in x:
            P["usb"] = USB_LANE
        for _ in range(cycles):
            rel = [l for l in range(K) if P["live"][l] and x["ts"][l] <= x["now"]]
            win = rng.choice(rel) if rel and rng.random() < 0.8 else None
            cand = [l for l in range(K) if sreq_ok(P, x, l)]
            sreq = rng.choice(cand) if cand and rng.random() < 0.5 else None
            ext = {"win": win, "sreq": sreq, "ret": rng.random() < 0.9,
                   "xd": rng.randint(0, 5), "fnpf": rng.random() < 0.2,
                   "pick": rng.randrange(K) if rng.random() < 0.8 else None,
                   "usb_rx": rng.random() < 0.001}
            hit = [x["pst"] == "cap" and x["pl"] == l for l in range(K)]
            rt = [_is_ret_wb(x, l, ext["ret"]) for l in range(K)]
            y = step_b(P, x, ext)
            for l in range(K):       # held_step: held' + ret = held + hit
                if held(y, l) + bnum(rt[l]) != held(x, l) + bnum(hit[l]):
                    print("FAIL seed %d now %d: held conservation, lane %d" % (seed, x["now"], l))
                    return 1
            bad = wf_b(y) + ord_b(y)
            if bad:
                print("FAIL seed %d now %d: %s" % (seed, y["now"], ", ".join(bad)))
                return 1
            if "usb_on" in x and x["usb_on"] and not y["usb_on"]:
                print("FAIL seed %d: usb_on cleared" % seed)
                return 1
            worst = max(worst, max(held(y, l) for l in range(K)))
            x = y
    print("step_b self-test: %d seeds x %d cycles: WfB, OrdB, held conservation hold; "
          "max words held by a lane %d" % (seeds, cycles, worst))
    return 0


if __name__ == "__main__":
    sys.exit(self_test() or self_test_rtl() or self_test_k6())
