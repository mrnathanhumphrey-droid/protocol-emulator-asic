"""replay_k6 -- slot buffer piece 5, the model side (A4; Wilson 12-01 rulings 1-3).

Replays an RTL trace against K6's armed step (`step_b.step_bt6`, K6Spec.stepBT6, ruling 1) and
stops at the first cycle where they differ.

    python model/replay_k6.py TRACE.csv IMAGE.hex   # replay one trace
    python model/replay_k6.py --self-test           # the driver's own tests (no RTL)

WHAT COMES FROM WHERE (ruling 2):
  * from the TRACE, only the scheduler's choices and pin timing: `win` (the UNMASKED pick,
    `win_raw`), `sreq`, `pick`, `usb_rx`, and each lane's edge strobe `hit` (pin timing: the
    arming's edge time is the cycle its hit is seen); plus the per-dispatch facts not yet decoded
    here, `ret`, `xd`, `fnpf` (named in REPLAY_FIELD_MAP.md as the next to move image-side);
  * from the IMAGE (`ImageFacts`), at the trace's head PCs: `is_arm` and `ftw` (the word at the
    writing-back lane's PC is an ARM / an FT ARM) and the tag `pet` (the issue fetches the FT-armed
    lane's PC+2, its edge word);
  * from the MODEL: the kept index `k` (OrderH.hidxA: the word after the ARM, PC+1 -- index `nr`
    just after its retirement -- or after an FT ARM's edge, PC+2).
  A decoder bug in the RTL (a word taken for an ARM that is not one, a wrong FT bit, a tag on the
  wrong fetch) therefore shows as a divergence, never as a green replay.

EVERY CYCLE (ruling 3): K6Tag.TagProv's three clauses are checked on the model's state with
the cycle's inputs, for every lane -- the converse of contract `edge_tag`, a Lean premise until
ruled. A clause whose premise never fires is reported as not exercised (vacuity), not as passed.

COMPARED: every architectural field the trace carries (REPLAY_FIELD_MAP.md); the ghost indices
(sq bsq psq nr) never. Fields the trace lacks are listed as not compared, so a replay on
today's `tr_mon.v` columns runs and says what it could not see.
"""
import copy
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import step_b as B  # noqa: E402

K = B.K
FAR = 10 ** 12          # an arming whose edge never comes in the trace

ST = {0: "idle", 1: "drive", 2: "wb"}
PST = {0: "scan", 1: "req", 2: "wait", 3: "cap"}

#: every field the replay can compare: model getter, row key. A row without the key is not
#: compared on that field (listed in the report).
FIELDS = {
    "now": (lambda A: A["X"]["x"]["now"], "now"),
    "st": (lambda A: A["X"]["x"]["st"], "st"),
    "cur": (lambda A: A["X"]["x"]["cur"], "cur"),
    "pst": (lambda A: A["X"]["x"]["pst"], "pst"),
    "pl": (lambda A: A["X"]["x"]["pl"], "pl"),
    "prr": (lambda A: A["X"]["x"]["prr"], "prr"),
    "pbr1": (lambda A: A["X"]["x"]["pbr1"], "pbr1"),
    "pslot": (lambda A: A["X"]["x"]["pslot"], "pslot"),
    "winq": (lambda A: A["X"]["x"]["winq"], "winq"),
    "ts": (lambda A: list(A["X"]["x"]["ts"]), "ts"),
    "sel": (lambda A: list(A["X"]["x"]["sel"]), "sel"),
    "actv": (lambda A: [list(p) for p in A["X"]["x"]["actv"]], "actv"),
    "armed": (lambda A: list(A["armed"]), "armed"),
    "buf": (lambda A: list(A["X"]["x"]["buf"]), "buf"),
    "bnpf": (lambda A: list(A["X"]["x"]["bnpf"]), "bnpf"),
    # `pb` AFTER A KILL (12-29): the model marks a killed fetch by setting its `pb`
    # (FlushKill.EngBK.base, a proof device), and the mark stays until the next scan; the RTL's
    # register is written by the scan alone. So the compared value is the one the model's last scan
    # wrote (`pb_scan`): the RTL's `pb` is still checked on every row
    "pb": (lambda A: pb_scan(A), "pb"),
    "npf": (lambda A: [list(p) for p in A["X"]["x"]["npf"]], "npf"),
    "pkill": (lambda A: A["X"]["pkill"], "pkill"),
    "pedge": (lambda A: A["X"]["pedge"], "pedge"),
    "bedge": (lambda A: list(A["X"]["bedge"]), "bedge"),
    # the slot tags BY EFFECT (12-04, desk read for agent 1): the one reader is ftk6, which reads
    # the SPARE's tag and only with the spare valid (`actv l (!sel l) && !sedge l (!sel l)`); no
    # definition reads the head slot's tag, and a slot only becomes the spare at a retiring
    # writeback (invalidated the same cycle) or a flush (every tag rewritten). So the compared
    # value is the valid spare's tag per lane; the head's tag is representation, not behaviour
    "sedge": (lambda A: _spare_tags(A["X"]["x"]["actv"], A["X"]["x"]["sel"], A["X"]["sedge"]),
              "sedge",
              lambda r: _spare_tags(r["actv"], r["sel"], r["sedge"])),
}


def pb_scan(A, A2=None):
    """`pb` as the model's last scan wrote it; with the next state A2: carried over the step."""
    was = A.get("pb_scan", A["X"]["x"]["pb"])
    if A2 is None:
        return was
    return A2["X"]["x"]["pb"] if A["X"]["x"]["pst"] == "scan" else was


def _spare_tags(actv, sel, sedge):
    """[lane] -> the valid spare's tag (False with the spare empty): what ftk6 can see"""
    return [bool(actv[l][not sel[l]] and sedge[l][not sel[l]]) for l in range(len(sel))]


# ---------------------------------------------------------------- the trace

def _bits(v, n):
    return [bool((v >> i) & 1) for i in range(n)]


def _pairs(v):
    """bit 2*lane + slot -> [lane][slot] (tr_mon's actv packing)"""
    return [[bool((v >> (2 * l)) & 1), bool((v >> (2 * l + 1)) & 1)] for l in range(K)]


def parse_row(h, vals):
    """One tr_mon CSV row (header `h`, string values) -> the replay's row dict. Today's columns
    and every column REPLAY_FIELD_MAP.md adds; a column absent from the header is absent here."""
    r = dict(zip(h, (int(v) for v in vals)))
    o = {"cycle": r.get("cycle"), "now": r["now"], "st": ST[r["st"]], "cur": r["cur"],
         "pst": PST[r["pst"]], "pl": r["pl"], "prr": r["prr"], "pbr1": bool(r["pbr1"]),
         "pslot": bool(r["pslot"]),
         "winq": r["winq"] if r.get("winq_v") else None,
         "ts": [r["ts%d" % l] for l in range(K)], "sel": _bits(r["sel"], K),
         "actv": _pairs(r["actv"]), "armed": _bits(r["armed"], K)}
    if "win_raw_v" in r:
        o["win"] = r["win_raw"] if r["win_raw_v"] else None
    o["win_masked"] = r["win"] if r.get("win_v") else None
    for key, n in (("buf", K), ("bnpf", K), ("bedge", K), ("hit", K), ("wf", K)):
        if key in r:
            o[key] = _bits(r[key], n)
    for key in ("npf", "sedge"):
        if key in r:
            o[key] = _pairs(r[key])
    for key in ("pb", "pkill", "pedge", "usb_rx", "ret", "fnpf"):
        if key in r:
            o[key] = bool(r[key])
    if "sreq_v" in r:
        o["sreq"] = r["sreq"] if r["sreq_v"] else None
    if "pick_v" in r:
        o["pick"] = r["pick"] if r["pick_v"] else None
    if "xd" in r:
        o["xd"] = r["xd"]
    if "pc0" in r:
        o["pc"] = [r["pc%d" % l] for l in range(K)]
    if "ckph0" in r:
        o["ckph"] = [r["ckph%d" % l] for l in range(K)]
    if "paddr" in r:
        o["paddr"] = r["paddr"]
    return o


def read_trace(path):
    """(meta line, [row dict]) from a tr_mon CSV."""
    meta, h, rows = "", None, []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            if line.startswith("#"):
                meta = line
                continue
            if h is None:
                h = line.split(",")
                continue
            rows.append(parse_row(h, line.split(",")))
    return meta, rows


#: what one replay cycle needs from the trace (beyond the compared fields)
REQUIRED = ("win", "sreq", "pick", "hit", "ret", "xd", "fnpf")


# ---------------------------------------------------------------- the image (ruling 2)

def _pe_isa():
    t = os.path.join(os.path.dirname(HERE), "test")
    if t not in sys.path:
        sys.path.insert(0, t)
    import pe_isa
    return pe_isa


class ImageFacts:
    """`is_arm`, `ftw` and the tag `pet`, decoded from the image's words at the trace's PCs
    (`pc` = each lane's head word, `paddr` = the in-flight fetch's word; both absolute word
    indices into the action region, REPLAY_FIELD_MAP.md)."""

    def __init__(self, words, lane_t=None, lane_od=None):
        I = _pe_isa()
        self.op_arm, self.mod_ft = I.OP_ARM, I.ARM_MOD_FT
        self.cnt_half = I.ARM_CNT_HALF
        self.cnt_win = getattr(I, "ARM_CNT_WIN", 0)
        self.op_ck, self.self_clocked = (I.OP_SHIFT, I.OP_SHIFTIN), I.SELF_CLOCKED
        self.words = words                       # {word index: action dict}
        self.lane_t = lane_t or {}               # {lane: header t} (HALF's offset l_t / 2)
        self.lane_od = lane_od or {}             # {lane: a real clock pin, open-drain} (park)
        self.ne, self.ea = {}, {}                # the RTL's ft_ne / ft_ea per lane (the tag)

    @classmethod
    def from_image(cls, img):
        """Every word of each lane's region, from its base to the next lane's (12-06: not
        pe_isa.lane_programs, which ends a lane at its first REARM -- usbdev's lane 0 runs past
        it to its FT ARMs at words 90 and 102)."""
        I = _pe_isa()
        words, lane_t, lane_od = {}, {}, {}
        hs = [I.read_header(img, ln) for ln in range(I.N_LANES)]
        for ln, h in enumerate(hs):
            lane_t[ln] = h.get("t", 0)
            lane_od[ln] = h.get("clkpin", I.N_PINS) < I.N_PINS and h.get("mode", 1) == 0
            ends = [g["base"] for g in hs if g["base"] > h["base"]]
            end = min(ends) if ends else len(img)
            a, i = h["base"], 0
            while a + I.ACT_BYTES <= end:
                words.setdefault(h["base_word"] + i,
                                 I._unpack(I.ACT_FIELDS, img[a:a + I.ACT_BYTES], I.ACT_BYTES))
                a += I.ACT_BYTES
                i += 1
        return cls(words, lane_t, lane_od)

    def word(self, a):
        if a not in self.words:
            raise KeyError("no word at %r in the image" % (a,))
        return self.words[a]

    def _ne_init(self, r):
        """start-up: a head captured before the trace's first row -- an FT ARM there still owes
        its edge word (the bench primes each lane's first word before row 0)."""
        self.ne, self.ea = {}, {}
        if "sel" not in r or "actv" not in r or "pc" not in r:
            return
        for l in range(K):
            # the head holds word pc; at start-up the spare holds the next word, pc + 1 (quick /
            # spare: a short word, then the FT ARM in the spare)
            for off, s in ((0, int(r["sel"][l])), (1, int(not r["sel"][l]))):
                a = r["pc"][l] + off
                w = self.words.get(a)
                if r["actv"][l][s] and w is not None and \
                        w["op"] == self.op_arm and w["mod"] & self.mod_ft:
                    self.ne[l], self.ea[l] = True, a + 2

    def _ne_step(self, rows, t):
        """ft_ne / ft_ea from row t to row t + 1 (pe_engine: set at an FT ARM's capture, cleared
        at the edge word's capture and at the lane's flush, the flush last)."""
        r = rows[t]
        if r.get("pst") == "cap" and not r.get("pkill"):
            l, a = r["pl"], r["paddr"]
            w = self.words.get(a)
            if w is not None and w["op"] == self.op_arm and w["mod"] & self.mod_ft:
                self.ne[l], self.ea[l] = True, a + 2
            elif self.ne.get(l) and a == self.ea.get(l):
                self.ne[l] = False
        if t + 1 < len(rows) and "armed" in r and "armed" in rows[t + 1]:
            for l in range(K):
                if r["armed"][l] and not rows[t + 1]["armed"][l]:
                    self.ne[l] = False

    def facts(self, t, rows, A, gh, sreq):
        r = rows[t]
        x = A["X"]["x"]
        ret = bool(r["ret"])
        is_arm, ft, off_w, nt_w = False, False, 0, False
        if x["st"] == "wb":
            w = self.word(r["pc"][x["cur"]])
            is_arm = w["op"] == self.op_arm
            ft = is_arm and bool(w["mod"] & self.mod_ft)
            # the ARM's latches (K6P / ArmP): HALF rebases to edge + l_t / 2, a plain ARM to the
            # edge; delay 0 is the no-timeout ARM (notmo)
            if is_arm:
                off_w = self.lane_t.get(x["cur"], 0) // 2 if w["count"] & self.cnt_half else 0
                # POS-1 item 2 (12-10): a WINDOWED ARM (count[2]) arms with no timeout of its
                # own -- the window fires it (pe_engine: notmo_n := 1 under a_cnt[2])
                nt_w = w["delay"] == 0 or bool(w["count"] & self.cnt_win)
        # the clocked park (12-07, item 7b; pe_engine `l_ckpark`, Wilson 11-23): a writeback of a
        # self-clocked SHIFT / SHIFTIN in its clock's HIGH phase on an open-drain lane with a real
        # clock pin arms the lane on the clock's rise, no timeout, FALLTHROUGH cleared; the rise
        # rebases ts to rise + the word's delay (`hd_w`). The trace's ckph is the phase.
        park, hd_w = False, 0
        if x["st"] == "wb" and "ckph" in r and self.lane_od.get(x["cur"]):
            w = self.word(r["pc"][x["cur"]])
            if w["op"] in self.op_ck and w["level"] == self.self_clocked and \
                    r["ckph"][x["cur"]] == 1:
                park, hd_w = True, w["delay"]
        ftw =[bool(ft and B.arms_a(A, l, ret, True)) for l in range(K)]
        # the tag, as the RTL computes it (12-07, item 7b; pe_engine `pedge`): capturing an FT
        # ARM sets the lane's ft_ne with the edge address ft_ea = the ARM's word + 2; an issue is
        # TAGGED when ft_ne is set and it fetches ft_ea; capturing that fetch clears ft_ne, and so
        # does the lane's flush (timeout or edge: `armed` falls). The 12-05 rule read the ARM's
        # place off the head's PC (pc == paddr - 2, or - 3 with the spare valid) and missed a
        # looping lane whose ARM sits in the spare behind a head at a HIGHER address (fall /
        # loop / plain1 / dwrace2: the head at word 4, the ARM at word 0).
        if t == 0:
            self._ne_init(r)
        pet = False
        tgt = B.issue_target(P_OF[0], A, sreq)
        if tgt is not None and t + 1 < len(rows):
            w_, _idx = tgt
            pet = bool(self.ne.get(w_)) and rows[t + 1].get("paddr", -1) == self.ea.get(w_)
        self._ne_step(rows, t)
        arm_pc = r["pc"][x["cur"]] if x["st"] == "wb" else None
        return {"is_arm": is_arm, "ftw": ftw, "pet": pet, "arm_pc": arm_pc,
                "is_ft": ft, "off_w": off_w, "nt_w": nt_w, "park": park, "hd_w": hd_w}


P_OF = [None]           # the program the facts' issue_target reads (set by replay)


class OracleFacts:
    """For the driver's self-test only: the facts recorded by the generator."""

    def facts(self, t, rows, A, gh, sreq):
        return dict(rows[t]["_oracle"])


# ---------------------------------------------------------------- TagProv (ruling 3)

def _retl(x, y, ret):
    return x["st"] == "wb" and y == x["cur"] and bool(ret)


def tagprov(P, A, ext, y):
    """K6Tag.TagProv's clauses for lane `y` at this cycle: ({clause: fired?}, [failed clause])."""
    X = A["X"]
    x = X["x"]
    win, ret, k, ftw = ext["win"], ext["ret"], ext["k"], ext["ftw"]
    fired, bad = {}, []
    b = B.base_k(X)
    np_ = B.port_next_b(P, B.usb_of(P, b), ext["sreq"], b)
    # iss: a tagged issue to y finds y's head valid, not branch 1's, not retiring, not ending
    if ext["pet"] and x["pst"] == "scan" and np_[0] != "scan" and np_[1] == y:
        fired["iss"] = True
        # (12-07: retiring is allowed with the spare valid and no no-swap writeback -- K6Tag
        # TagProv.iss, measured on dwrace2 row 3005)
        if not (B.head_valid(x, y) and B.br1(P, x) != y
                and (not _retl(x, y, ret) or (B.spare_valid(x, y) and not B.nw_k(ftw, X, y)))
                and not B.ends_a(A, y, win)):
            bad.append("iss")
    # ret: a tagged unkilled fetch of y in flight at y's retirement: a second fetch, the spare
    # full, the swap taken
    # (12-06: not at the FT ARM's own writeback -- Lean TagProv.ret's `ftw y = false`)
    if (X["pedge"] and x["pst"] in ("req", "wait") and not X["pkill"] and x["pl"] == y
            and _retl(x, y, ret) and not ftw[y]):
        fired["ret"] = True
        if not (x["pb"] and B.spare_valid(x, y) and not B.nw_k(ftw, X, y)):
            bad.append("ret")
    # surv: a fetch that survives y's timeout as the kept word is untagged
    if (B.ends_a(A, y, win) and B.tmo_a(A, y, win) and x["pl"] == y
            and x["pst"] in ("req", "wait") and x["psq"] == k[y]):
        fired["surv"] = True
        if X["pedge"]:
            bad.append("surv")
    return fired, bad


# ---------------------------------------------------------------- the replay

def start_state(r0, usb_on=False):
    """The model's state at the trace's first row: its fields where the row has them, the ghost
    indices in order (head 0, spare 1, buffer 2, the in-flight fetch next)."""
    A = B.a0_k6(usb_on=usb_on, now=r0["now"])
    x = A["X"]["x"]
    for f in ("st", "cur", "pst", "pl", "prr", "pbr1", "pslot", "winq", "pb"):
        if f in r0:
            x[f] = r0[f]
    for f in ("ts", "sel", "buf", "bnpf"):
        if f in r0:
            x[f] = list(r0[f])
    for f in ("actv", "npf"):
        if f in r0:
            x[f] = [list(p) for p in r0[f]]
    for f in ("pkill", "pedge"):
        if f in r0:
            A["X"][f] = r0[f]
    for f in ("bedge",):
        if f in r0:
            A["X"][f] = list(r0[f])
    if "sedge" in r0:
        A["X"]["sedge"] = [list(p) for p in r0["sedge"]]
    A["armed"] = list(r0["armed"])
    for l in range(K):
        h = x["sel"][l]
        x["sq"][l][int(h)] = 0
        x["sq"][l][int(not h)] = 1
        x["bsq"][l] = B.nslots(x, l)
    if x["pst"] != "scan":
        x["psq"] = B.nslots(x, x["pl"])
    return A


def next_hits(rows):
    """Pin timing (ruling 2): nh[l][u] = `now` of the first row >= u whose `hit` strobe for lane
    l is set (FAR if none). An arming at row t has its edge at nh[l][t + 1]."""
    n = len(rows)
    nh = [[FAR] * (n + 1) for _ in range(K)]
    for u in range(n - 1, -1, -1):
        for l in range(K):
            nh[l][u] = rows[u]["now"] if rows[u]["hit"][l] else nh[l][u + 1]
    return nh


def compare(A, r):
    """[(field, model, rtl)] for the fields the row carries; and the fields it lacks."""
    bad, missing = [], []
    for f, spec in FIELDS.items():
        get, key = spec[0], spec[1]
        if key not in r:
            missing.append(f)
            continue
        m = get(A)
        rv = spec[2](r) if len(spec) > 2 else r[key]
        if m != rv:
            bad.append((f, m, rv))
    return bad, missing


def replay(P, rows, facts, usb_on=False, stop=True):
    """Step the model along the trace. Returns a report dict: ok, first divergence, TagProv
    failures, coverage counts, fields not compared."""
    P_OF[0] = P
    lack = [k for k in REQUIRED if any(k not in r for r in rows[:-1])]
    if lack:
        return {"ok": False, "refused": "the trace lacks %s (REPLAY_FIELD_MAP.md)" % ", ".join(lack)}
    A = start_state(rows[0], usb_on)
    # the ARM's latches (K6P.stepBPR6, 12-06): a lane armed at the trace's start is taken FT
    lat = {"ft": [True] * K, "off": [0] * K, "nt": [False] * K, "halt": [False] * K}
    nh = next_hits(rows)
    gh = {"nr": [0] * K, "ft": [False] * K, "pc": [None] * K}
    rep = {"ok": True, "rows": len(rows), "divergence": None, "tagprov_bad": [],
           "fired": {"iss": 0, "ret": 0, "surv": 0},
           "count": {"ftw": 0, "nwk": 0, "pet": 0, "flush": 0, "tmo": 0, "surv": 0, "wf": 0},
           "not_compared": None}
    bad0, missing = compare(A, rows[0])
    rep["not_compared"] = missing
    if bad0:
        rep["ok"] = False
        rep["divergence"] = (0, bad0)
        return rep
    for t in range(len(rows) - 1):
        r = rows[t]
        # this cycle's FALLTHROUGH flushes first: the port's scan is masked by them (step_b.port_mask), so
        # the fetch the facts tag is the one the masked scan issues
        Bs = dict(lat, A=A)
        tm = [B.tmo_p(Bs, l, r["win"]) for l in range(K)]
        fl = [(B.hit_a(A, l) or tm[l]) and lat["ft"][l] for l in range(K)]
        P_OF[0] = B.port_mask(P, fl)
        f = facts.facts(t, rows, A, gh, r["sreq"])
        ext = {"win": r["win"], "sreq": r["sreq"], "pick": r["pick"],
               "usb_rx": bool(r.get("usb_rx", False)), "ret": r["ret"], "xd": r["xd"],
               "fnpf": r["fnpf"], "is_arm": f["is_arm"], "ftw": f["ftw"], "pet": f["pet"],
               "k": B.k_kept(gh, A), "edge": [nh[l][t + 1] for l in range(K)], "nw": [False] * K,
               "is_ft": f.get("is_ft", True), "off_w": f.get("off_w", 0),
               "nt_w": f.get("nt_w", False), "park": f.get("park", False),
               "hd_w": f.get("hd_w", 0), "wd": [False] * K,
               "wf": r.get("wf", [False] * K)}
        for y in range(K):
            fired, badc = tagprov(P, A, ext, y)
            for c in fired:
                rep["fired"][c] += 1
            for c in badc:
                rep["tagprov_bad"].append((t, c, y))
        rep["count"]["flush"] += any(fl)
        rep["count"]["tmo"] += any(tm)
        rep["count"]["surv"] += B.surv_k(A["X"], fl, tm, ext["k"])
        rep["count"]["pet"] += ext["pet"]
        rep["count"]["wf"] += any(ext["wf"])
        for l in range(K):
            if ext["ftw"][l]:
                rep["count"]["ftw"] += 1
                rep["count"]["nwk"] += B.nw_k(ext["ftw"], A["X"], l)
        B2 = B.step_bpr6(P, Bs, ext)
        A2 = B2["A"]
        A2 = dict(A2, pb_scan=pb_scan(A, A2))
        lat = {kk: B2[kk] for kk in ("ft", "off", "nt", "halt")}
        B.gh_track(gh, A, ext, A2)
        for l in range(K):
            if B.arms_a(A, l, ext["ret"], ext["is_arm"]):
                gh["pc"][l] = f.get("arm_pc")
        bad, _m = compare(A2, rows[t + 1])
        if bad:
            rep["ok"] = False
            rep["divergence"] = (t + 1, bad)
            if stop:
                return rep
        A = A2
    if rep["tagprov_bad"]:
        rep["ok"] = False
    return rep


def format_report(rep):
    if rep.get("refused"):
        return "REPLAY REFUSED: " + rep["refused"]
    out = ["replay_k6: %d rows" % rep["rows"]]
    if rep["divergence"]:
        row, bad = rep["divergence"]
        out.append("DIVERGES at row %d: " % row + "; ".join(
            "%s model %r rtl %r" % b for b in bad))
    if rep["tagprov_bad"]:
        out.append("TagProv FAILS (%d): first %s" % (len(rep["tagprov_bad"]),
                                                      rep["tagprov_bad"][:5]))
    out.append("TagProv exercised: iss %(iss)d ret %(ret)d surv %(surv)d" % rep["fired"]
               + ("  (NOT exercised: %s)" % ", ".join(c for c in ("iss", "ret", "surv")
                                                       if rep["fired"][c] == 0)
                  if 0 in rep["fired"].values() else ""))
    out.append("seen: FT writebacks %(ftw)d (no-swap %(nwk)d), tagged issues %(pet)d, flushes "
               "%(flush)d, timeouts %(tmo)d, survives %(surv)d" % rep["count"])
    if rep["not_compared"]:
        out.append("not compared (the trace lacks them): " + ", ".join(rep["not_compared"]))
    out.append("REPLAY: %s" % ("GREEN" if rep["ok"] else "RED"))
    return "\n".join(out)


# ---------------------------------------------------------------- self-test (no RTL)

def _row_of(A, ext, oracle):
    x = A["X"]["x"]
    r = {"now": x["now"], "st": x["st"], "cur": x["cur"], "pst": x["pst"], "pl": x["pl"],
         "prr": x["prr"], "pbr1": x["pbr1"], "pslot": x["pslot"], "winq": x["winq"],
         "ts": list(x["ts"]), "sel": list(x["sel"]), "actv": [list(p) for p in x["actv"]],
         "armed": list(A["armed"]), "buf": list(x["buf"]), "bnpf": list(x["bnpf"]),
         "pb": pb_scan(A), "npf": [list(p) for p in x["npf"]], "pkill": A["X"]["pkill"],
         "pedge": A["X"]["pedge"], "bedge": list(A["X"]["bedge"]),
         "sedge": [list(p) for p in A["X"]["sedge"]],
         "hit": [B.hit_a(A, l) for l in range(K)]}
    if ext is not None:
        for k_ in ("win", "sreq", "pick", "usb_rx", "ret", "xd", "fnpf"):
            r[k_] = ext[k_]
        r["_oracle"] = oracle
        r["_premise_broken"] = bool(ext.get("_premise_broken"))
    return r


def synth_trace(seed, cycles, ft_rate=0.6, mut=None, decoder_bug=False):
    """A trace made by the model itself (optionally with a K6 mutant as the 'RTL'), with the
    generator's facts recorded for OracleFacts. Edges are the generator's, so `hit` agrees."""
    rng = random.Random(9000 + seed)
    P = {"live": [rng.random() < 0.9 for _ in range(K)],
         "dly": [rng.randint(3, 40) for _ in range(K)], "pick": seed % 2 == 1}
    A = B.a0_k6(usb_on=False)
    gh = {"nr": [0] * K, "ft": [False] * K}
    rows = []
    for _ in range(cycles):
        ext = B._rand_ext_k6(P, A, rng, gh, 0.25, ft_rate)
        rows.append(_row_of(A, ext, {"is_arm": ext["is_arm"], "ftw": ext["ftw"],
                                     "pet": ext["pet"], "arm_pc": None}))
        ext_rtl = ext
        if decoder_bug and any(ext["ftw"]):         # the 'RTL' decodes an FT ARM as plain
            ext_rtl = dict(ext)
            ext_rtl["ftw"] = [False] * K
        B.K6_MUT = mut
        try:
            A2 = B.step_bt6(P, A, ext_rtl)
        finally:
            B.K6_MUT = None
        A2 = dict(A2, pb_scan=pb_scan(A, A2))
        B.gh_track(gh, A, ext, A2)
        A = A2
    rows.append(_row_of(A, None, None))
    # the generator's edges become the trace's hit strobes: re-derive edge from hit on replay
    return P, rows


def self_test(seeds=4, cycles=3000):
    fails = []
    # 1. a clean trace replays GREEN on every compared field AND meets TagProv (12-07, item 7a:
    #    synth_trace re-draws inputs that break it, so a TagProv failure here is a real signal)
    for s in range(seeds):
        P, rows = synth_trace(s, cycles)
        rep = replay(P, rows, OracleFacts(), stop=False)
        if rep["divergence"]:
            fails.append("clean trace seed %d diverges: %s" % (s, rep["divergence"]))
        if rep["tagprov_bad"]:
            fails.append("clean trace seed %d breaks TagProv: first %s"
                         % (s, rep["tagprov_bad"][:3]))
        nb = sum(1 for r in rows[:-1] if r.get("_premise_broken"))
        if nb:
            fails.append("clean trace seed %d: %d draws never met TagProv" % (s, nb))
    # 2. a corrupted field is found, at its row, by name
    P, rows = synth_trace(0, cycles)
    rows2 = copy.deepcopy(rows)
    rows2[777]["sel"][2] = not rows2[777]["sel"][2]
    rep = replay(P, rows2, OracleFacts())
    if not rep["divergence"] or rep["divergence"][0] != 777 or \
            "sel" not in [b[0] for b in rep["divergence"][1]]:
        # the spare tags are read through `sel` (compared by effect), so a sel flip can also
        # name sedge; the check is that the flip is found at its row, by `sel`
        fails.append("planted sel flip at row 777 not reported there: %s" % (rep["divergence"],))
    # 2b. the slot tags by effect: a flipped HEAD tag is not a divergence; a flipped tag on a
    #     VALID SPARE is, at its row, as sedge
    hd = sp = None
    for i in range(10, len(rows) - 1):
        r_ = rows[i]
        for l_ in range(K):
            if hd is None:
                hd = (i, l_)
            if sp is None and r_["actv"][l_][not r_["sel"][l_]]:
                sp = (i, l_)
    rows3 = copy.deepcopy(rows)
    i, l_ = hd
    rows3[i]["sedge"][l_][rows3[i]["sel"][l_]] ^= True
    rep = replay(P, rows3, OracleFacts())
    if rep["divergence"] and rep["divergence"][0] == i:
        fails.append("a flipped HEAD tag at row %d read as a divergence: %s" % (i, rep["divergence"]))
    if sp is None:
        fails.append("no valid spare in the clean trace: the spare-tag check is unexercised")
    else:
        rows4 = copy.deepcopy(rows)
        i, l_ = sp
        rows4[i]["sedge"][l_][not rows4[i]["sel"][l_]] ^= True
        rep = replay(P, rows4, OracleFacts())
        if not rep["divergence"] or rep["divergence"][0] != i or                 "sedge" not in [b[0] for b in rep["divergence"][1]]:
            fails.append("a flipped valid-spare tag at row %d not reported: %s"
                         % (i, rep["divergence"]))
    # 3. an RTL that takes the no-swap raw (ft_k6 ignored) is RED against the right facts
    red = 0
    for s in range(seeds):
        P, rows = synth_trace(s, cycles, mut="nw_raw")
        red += bool(replay(P, rows, OracleFacts())["divergence"])
    if red == 0:
        fails.append("no-swap-raw RTL replayed green on every seed")
    # 3b. an RTL whose decoder takes an FT ARM for a plain ARM is RED against the image's facts
    red_dec = 0
    for s in range(seeds):
        P, rows = synth_trace(s, cycles, decoder_bug=True)
        red_dec += bool(replay(P, rows, OracleFacts())["divergence"])
    if red_dec == 0:
        fails.append("FT-decoder-bug RTL replayed green on every seed")
    # 4. TagProv: each clause catches its planted break and passes its planted hold
    fails += _tagprov_units()
    # 5. the image decode agrees with pe_isa's own encoder
    fails += _image_units()
    # 6. a trace without the scheduler columns is refused by name
    rep = replay(P, [{k_: v for k_, v in r.items() if k_ != "sreq"} for r in rows], OracleFacts())
    if not rep.get("refused") or "sreq" not in rep["refused"]:
        fails.append("a trace without sreq was not refused: %s" % rep)
    if fails:
        for f in fails:
            print("FAIL replay_k6: " + f)
        return 1
    print("replay_k6 self-test: %d clean traces x %d cycles GREEN, TagProv met; planted field flip found at its "
          "row; head tag by effect (flip ignored), valid spare tag flip found; no-swap-raw RTL RED on %d/%d seeds; FT-decoder-bug RTL RED on %d/%d; TagProv iss/ret/surv planted breaks caught "
          "and holds passed; image decode == pe_isa encoder; missing columns refused"
          % (seeds, cycles, red, seeds, red_dec, seeds))
    P, rows = synth_trace(0, cycles)
    print("  coverage, clean trace seed 0:\n    " +
          format_report(replay(P, rows, OracleFacts(), stop=False)).replace("\n", "\n    "))
    return 0


def _unit_state():
    A = B.a0_k6()
    return A, {"win": None, "sreq": None, "ret": True, "k": [0] * K, "ftw": [False] * K,
               "pet": False}


def _tagprov_units():
    fails = []
    P = {"live": [True] * K, "dly": [10] * K, "pick": False}
    # iss: a tagged issue to lane 1, whose head is EMPTY -> break; with the head valid -> holds
    A, ext = _unit_state()
    x = A["X"]["x"]
    x["prr"] = 1
    ext["pet"] = True
    x["actv"][1] = [False, False]                     # head empty: wantFetch, br1 none
    _f, bad = tagprov(P, A, ext, 1)
    if "iss" not in bad:
        fails.append("iss: tagged issue to an empty head not caught")
    x["actv"][1] = [True, False]
    x["npf"][1] = [False, False]                      # head valid, spare empty: wants a refill
    f, bad = tagprov(P, A, ext, 1)
    if "iss" not in f or bad:
        fails.append("iss: a tagged issue behind a valid head flagged (%s, %s)" % (f, bad))
    # iss (12-07): lane 1 retiring at the issue -- spare EMPTY -> break; the spare holding the
    # ARM and the slot issuing (dwrace2 row 3005) -> holds
    x["st"], x["cur"] = "wb", 1
    ext["ret"] = True
    f, bad = tagprov(P, A, ext, 1)
    if "iss" not in bad:
        fails.append("iss: a tagged issue to a retiring lane with its spare empty not caught")
    x["actv"][1] = [True, True]
    ext["sreq"] = 1
    f, bad = tagprov(P, A, ext, 1)
    if "iss" not in f or bad:
        fails.append("iss: a slot issue at the retirement, spare valid, flagged (%s, %s)"
                     % (f, bad))
    # ret: a tagged first fetch in flight at y's retirement -> break; second fetch, spare full,
    # swap taken -> holds
    A, ext = _unit_state()
    X = A["X"]
    x = X["x"]
    X["pedge"], x["pst"], x["pl"], x["st"], x["cur"] = True, "wait", 2, "wb", 2
    x["actv"][2] = [True, False]
    x["pb"] = False
    _f, bad = tagprov(P, A, ext, 2)
    if "ret" not in bad:
        fails.append("ret: a tagged first fetch at the retirement not caught")
    x["pb"] = True
    x["actv"][2] = [True, True]
    f, bad = tagprov(P, A, ext, 2)
    if "ret" not in f or bad:
        fails.append("ret: a second fetch with the spare full flagged (%s, %s)" % (f, bad))
    # surv: a timeout of armed lane 3 with its kept word in flight, tagged -> break; untagged ->
    # holds
    A, ext = _unit_state()
    X = A["X"]
    x = X["x"]
    A["armed"][3] = True
    A["armE"][3] = FAR
    x["ts"][3] = 0
    x["now"] = 5
    x["pst"], x["pl"], x["psq"] = "req", 3, 4
    ext["win"], ext["k"] = 3, [0, 0, 0, 4, 0]
    X["pedge"] = True
    _f, bad = tagprov(P, A, ext, 3)
    if "surv" not in bad:
        fails.append("surv: a tagged surviving fetch not caught")
    X["pedge"] = False
    f, bad = tagprov(P, A, ext, 3)
    if "surv" not in f or bad:
        fails.append("surv: an untagged surviving fetch flagged (%s, %s)" % (f, bad))
    return fails


def _image_units():
    fails = []
    I = _pe_isa()

    def dec(b):
        return I._unpack(I.ACT_FIELDS, b, I.ACT_BYTES)
    words = {10: dec(I.act_arm(3, 1, 200, ft=True)), 11: dec(I.act_arm(3, 1, 200)),
             12: dec(I.act(I.OP_LEVEL, 2, 1, 30))}
    F = ImageFacts(words)
    P_OF[0] = {"live": [True] * K, "dly": [10] * K, "pick": False}
    for pc, want_arm, want_ft in ((10, True, True), (11, True, False), (12, False, False)):
        A = B.a0_k6()
        x = A["X"]["x"]
        x["st"], x["cur"] = "wb", 1
        rows = [{"ret": True, "pc": [0, pc, 0, 0, 0]}, {"paddr": 0}]
        f = F.facts(0, rows, A, {"nr": [0] * K, "ft": [False] * K, "pc": [None] * K}, None)
        if f["is_arm"] != want_arm or f["ftw"][1] != want_ft:
            fails.append("image decode at word %d: is_arm %s ftw %s (want %s %s)"
                         % (pc, f["is_arm"], f["ftw"][1], want_arm, want_ft))
    # pet (12-05): lane 2 holds an FT ARM at word 10 (NOT armed: the tag comes at capture).
    # Head = the ARM: fetching 12 is tagged, 11 is not. ARM in the spare (head word 9): fetching
    # 12 is tagged. After the ARM retired (head = PC+1, word 11): fetching 12 is NOT tagged.
    words2 = dict(words)
    words2[9] = dec(I.act(I.OP_LEVEL, 2, 1, 30))
    F2 = ImageFacts(words2)
    for hpc, spare, paddr, want in ((10, False, 12, True), (10, False, 11, False),
                                    (9, True, 12, True), (11, False, 12, False)):
        A = B.a0_k6()
        x = A["X"]["x"]
        x["prr"] = 2
        x["actv"][2] = [True, spare]
        gh = {"nr": [0] * K, "ft": [False] * K, "pc": [None] * K}
        actv = [[False, False] for _ in range(K)]
        actv[2] = [True, spare]
        rows = [{"ret": True, "pc": [0, 0, hpc, 0, 0], "sel": [False] * K, "actv": actv},
                {"paddr": paddr}]
        F2 = ImageFacts(words2)                    # a fresh tag tracker per case (row 0 seeds it)
        f = F2.facts(0, rows, A, gh, 2)            # the slot requester names lane 2
        if f["pet"] != want:
            fails.append("pet head %d spare %s paddr %d: %s (want %s)"
                         % (hpc, spare, paddr, f["pet"], want))
    return fails


def with_pf_q(rows):
    """Pick mode (12-06, option 1): the model's `winq` is the registered (b') pick pf_q, and the
    RTL registers it straight from pf_w (`pf_q <= pf_w;`), which the trace carries as `pick`. So
    the compared `winq` at row t is the trace's `pick` at row t - 1; the trace's own `winq`
    column (winner_q) is a different register in this mode. Row 0 has no previous pick: None
    (the reset value)."""
    out = [dict(r) for r in rows]
    for t in range(len(out) - 1, 0, -1):
        out[t]["winq"] = rows[t - 1].get("pick")
    if out:
        out[0]["winq"] = None
    return out


def main(argv):
    if argv[:1] == ["--self-test"]:
        return self_test()
    if len(argv) != 2:
        print(__doc__)
        return 2
    rep = replay_file(argv[0], argv[1])
    print(format_report(rep))
    return 0 if rep["ok"] else 1


def replay_file(trace, image, rows=None, stop=True):
    """Replay an RTL trace file (or `rows` already read from it, e.g. with a planted edit)
    against the image it ran. The one path the CLI and model/gate_replay_k6.py share."""
    if rows is None:
        _meta, rows = read_trace(trace)
    with open(image, "rb") as f:
        raw = f.read()
    img = bytes.fromhex(raw.decode()) if image.endswith(".hex") else raw
    I = _pe_isa()
    P = {"live": [bool(I.read_header(img, l).get("live", 1)) for l in range(K)],
         "dly": [I.read_header(img, l)["t"] for l in range(K)], "pick": True}
    # pick on (12-05, RTL-6 desk): the RTL's branch 1 serves the registered (b') pick pf_q (agent
    # 1: 2,317 of 2,317 branch-1 issues on quick_b7); winq is computed from the trace's `pick`
    # column (pf_w) through winqNext's pfPick, one cycle later
    rows = with_pf_q(rows) if P["pick"] else rows
    return replay(P, rows, ImageFacts.from_image(img), stop=stop)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
