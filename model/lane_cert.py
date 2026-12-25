"""lane_cert -- the stage 6 checker (branch brick): evaluates the per-retirement conditions of the
Lean theorems on an image's reachable words, and the USB deadline chains, statically.

What each number is checked against (lean/JLane/JLane):
  gaps        GapRun.gp / Armed.arm_release / BrRefine (a branch's W) / UsbLane.reanFloor
              (a USB receive bit's re-anchor floor) -- per writeback, read off the words;
  Z, L, Rr    GapRun.head_late_gap's certificate (Rr <= Z; Rr + D* + B <= Z at a branch;
              Z x + D* + B <= gp x + Z x2; L from HD / HN) with Rr = L + 2 from
              PrioResp.prio_resp (+ the usb_wins tail under (b'), Wilson 11-13) -- a fixpoint
              over the word graph, reported DIVERGENT when there is none;
  other lanes RespSpan.wb_close_span: m consecutive USB writebacks advance its release by G(m);
              R_y + 1 + R_u <= G(m), 3 (m + 3) + S + 3 <= R_y + 1;
  deadlines   PrioResp.ts_chain (a release is the earlier release plus the gaps in between)
              + prio_resp (writeback <= release + L + 4).
PREMISES (read / assumed, cited): the edge premises of the ARM kinds and the bus timing below.
Static: no simulation. The Lean theorems are general; this file is where an image's numbers
meet them. Numbers come from proof_constants / clock.py / the spec table cited, never typed.
"""
from __future__ import annotations

import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(os.path.dirname(HERE), "test")]
import clock  # noqa: E402
import proof_constants as PC  # noqa: E402

# ---- premises: USB 2.0 (usb_20.pdf, SHA-256 pinned in clock.py) and the input synchroniser ----
#: TLEOPR, Table 7-10 (PDF p.211, printed 183): the shortest EOP SE0 a receiver must accept --
#: the SE0 our pins are guaranteed to see (Wilson 11-13: 39 cycles, not the 56 / 74 readings)
USB_TLEOPR_NS = 670
#: TLDRATE max, Table 7-10 (PDF p.210): the fastest LS host bit, for "2 bit times" of TIPD
USB_TLDRATE_MAX = 1_522_500
#: the input synchroniser (project.v l.258-318, read): a pin edge is seen 1..2 cycles after it
#: lands (q0 samples within one cycle; rise = q1 & ~q2)
SYNC_MIN, SYNC_MAX = 1, 2
#: TRSPIPD1, §7.1.19.1: a device's response starts within 6.5 bit times of the host's EOP
USB_TRSPIPD1_HALF_BITS = 13
#: the host's next token after an unanswered packet: "the host will wait at least 18 bit times for
#: a response to start before it will start a new transaction" (7.1.19.1; agent 1 11-14 -- the 16
#: in that paragraph is the device's own timeout). Read from clock.usb_host_next_min_cycles.


#: ⛔ DEF-16 GAP PRICING, BUILT AND SWITCHED OFF (agent 1 decides; 12-06). On, word_gaps prices
#: (a) a recovered / CAN receive bit at reanFloor of ITS OWN d (not the USB bit's: today
#: min(d, 23) -- at d < 34 that OVER-claims the spacing, at d > 40 it under-claims it) with CAN's
#: stuffed dispatches, and (b) a windowed ARM's gap at most WIN_FIRE_FLOOR (its verdict lands on
#: the first armed cycle). Turning it on moves certified numbers in model/branch_budget.json
#: (ccan_f1 / crecv_lane1: other lanes' R 17 -> 14; the cwin_* images, already uncertified: lane 0
#: lateness 105 -> 126, cwin_nowin 185 -> 187), so it goes on in the commit that regenerates
#: the record (python model/gen_branch_budget.py) -- a file outside this change's scope.
DEF16_GAPS = True

#: must-fire switch (gate_lane_cert M_LC_PPM_IGNORED): the device clock's own error left out of
#: the host-interval premises
PPM_MUT = False

#: must-fire switch (gate_lane_cert M_LC_SYMDEF_PAYLOAD): SYMDEF's delay field (config payload)
#: read as its dispatch delay -- the bug cert_stamp had until 870cc3f
SYMDEF_MUT = False


def slow_factor():
    """The device clock's slow edge as a fraction of nominal: 1 - SOURCE_PPM / 1e6, the worse of
    the declared targets (clock.SOURCE_PPM, Wilson 11-09 Q7; both provisional lock items). A
    host interval counted in device cycles is shortest when the device clock runs slow."""
    if PPM_MUT:
        return Fraction(1)
    return 1 - Fraction(max(clock.SOURCE_PPM.values()), 10 ** 6)


def premises(k=None):
    k = k or PC.load()
    f = clock.hz()
    bit = clock.usb_bit_cycles()
    # TLEOPR in cycles at the clock band's SLOW edge (the fewest cycles; agent 1's
    # clock.usb_se0q_bounds upper end), the conservative side for every use below
    tleopr = clock.usb_se0q_bounds()[1]
    # the host's fastest rate AND the device clock's slow edge: the fewest device cycles
    tipd_fast = math.floor(Fraction(clock.USB_TIPD_BITS * f, USB_TLDRATE_MAX) * slow_factor())
    _p = {
        "bit": bit,
        # an ARM's release gap floor: release >= writeback + 2 (arm_release, edge >= wb + 1),
        # writeback >= release + 2 (a dispatch) -- every ARM kind
        "arm_floor": 4,
        # arm_j: its J edge comes TLEOPR after the SE0 began; arm_j is released one cycle after
        # arm_se0 saw that SE0; the two detections differ by at most SYNC_MAX - SYNC_MIN
        "arm_j": tleopr - (SYNC_MAX - SYNC_MIN),
        # the host's next SOP is >= 2 fast bit times after an EOP (TIPD, §7.1.18.1)
        "tipd_fast": tipd_fast,
        "deadline_sop": math.floor(Fraction(clock.USB_TIPD_BITS * bit) / Fraction(1015, 1000))
                        + 2 - 2,
        "trspipd1": USB_TRSPIPD1_HALF_BITS * bit // 2,
        "rean_floor": PC.rean_floor(bit, k),
        "tleopr": tleopr,
        # a receive bit's timestamp drifts from the bus bit by at most 7 bits (bit stuffing:
        # an edge every <= 7 bits re-anchors it) at the host's rate tolerance (TLDRATE max)
        "rean_drift": rean_drift(bit, 7, Fraction(USB_TLDRATE_MAX, 1_500_000) - 1),
        # the latest a legal responder's SOP starts after a token's EOP (TRSPIPD2, slowest rate)
        "resp_window": clock.usb_resp_window_cycles(),
        # the shortest packet a SOP starts: SYNC + PID = 16 bits, at the fastest host rate
        # (device cycles: the device clock's slow edge too)
        "min_packet": math.floor(Fraction(16 * bit * 1_500_000, USB_TLDRATE_MAX)
                                 * slow_factor()),
    }
    out = {**_p, **arm_premise_bounds(_p["tipd_fast"])}
    return out


def drift_cycles(d, n_bits, eps):
    """the phase a re-anchored receive drifts by over `n_bits` edge-free bits of `d` cycles at a
    relative rate mismatch `eps` (both ends together): n_bits * d * eps, exact. The ONE drift term
    of every re-anchoring receive: USB (n_bits 7, bit stuffing; `rean_drift` below) and the v2
    recovered / CAN receive (n_bits the program's declared longest edge-free run, or 10 under CAN
    stuffing; `rec_eps_max`, docs/PRICING_CLKREC_CANACK.md section 1)."""
    return Fraction(n_bits) * d * Fraction(eps)


def rean_drift(d, n_bits, eps):
    """drift_cycles rounded up to whole cycles (the USB premise `rean_drift`: 7 bits at TLDRATE)"""
    return math.ceil(drift_cycles(d, n_bits, eps))


def arm_premise_bounds(tipd_fast):
    """THE CERTIFICATE'S ARMING PREMISE, as generated bounds (Wilson 11-14 ruling 1, confirmed):
    READ from Armed.lean -- `hedge : forall t l, t + 1 <= edge t l` (run3_proj, head_late_arm):
    the edge an ARM waits for comes at least one cycle after its writeback. For an arm_sop the
    earliest edge is the next SOP as seen at our pins, so the ARM's writeback (its arming) must be
    <= (earliest SOP seen) - 1, counted from the bus EOP:
      * after a packet the host may follow at TIPD: SOP seen >= tipd_fast + SYNC_MIN
        -> arm_sop_deadline_tipd = tipd_fast + SYNC_MIN - 1;
      * after an unanswered DATA (the host waits >= 18 bit times, 7.1.19.1): SOP seen >=
        clock.usb_host_next_min_cycles + SYNC_MIN -> arm_sop_deadline_host_next."""
    return {"arm_sop_deadline_tipd": tipd_fast + SYNC_MIN - 1,
            "arm_sop_deadline_host_next": clock.usb_host_next_min_cycles() + SYNC_MIN - 1}


def retry_fetch_deadline(B, nop_gap, k=None, prem=None):
    """Wilson 11-14, correction A's window inequality: the latest TOP arm_sop retirement after
    OUR EOP (a packet that expects the host's handshake) at which the first receive word is
    fetched before the host's earliest retry token (its timeout, 16 bit times at the fastest
    rate). Same GapRun HN rule as next_sop_fetch_deadline, anchored on that token."""
    k = k or PC.load()
    prem = prem or premises(k)
    tok = clock.usb_host_next_min_cycles()          # 18 bit times at the fastest rate (7.1.19.1)
    release = tok + SYNC_MIN + 1 + nop_gap - (k["sop_fetch_slack"] + B)
    return release + k["usb_rr_on_time"] + k["dispatch_cycles"] - 1


def next_sop_fetch_deadline(B, nop_gap, k=None, prem=None):
    """Wilson 11-14, the corrected next-SOP deadline: the latest arm_sop retirement after the bus
    EOP at which the first receive word after it (behind a nop of release gap `nop_gap`) is still
    fetched on time. GapRun HN with Z = Rr = usb_rr_on_time, L = 0: arm_sop's gap before the
    SOP (seen >= EOP + tipd_fast + SYNC_MIN, released one past it) + nop_gap >= sop_fetch_slack
    + B; arm_sop retires within usb_rr_on_time + (dispatch_cycles - 1) of its release
    (prio_resp). Assumes arm_sop itself on time; the per-path first-sample test is exact."""
    k = k or PC.load()
    prem = prem or premises(k)
    release = prem["tipd_fast"] + SYNC_MIN + 1 + nop_gap - (k["sop_fetch_slack"] + B)
    return release + k["usb_rr_on_time"] + k["dispatch_cycles"] - 1


# ---- the word graph ----------------------------------------------------------------------------
def _isa():
    return PC._isa()


def arm_kind(x, I):
    if x["op"] != I.OP_ARM:
        return None
    if x["mod"] & I.ARM_MOD_LEVEL2:
        return "se0"
    return "edge"


def arm_half(x, I):
    """HALF (ARM count[0]): the rebase is the edge + l_t/2 (pe_engine.v l.1630 ck_rebase)"""
    return x["op"] == I.OP_ARM and bool(x["count"] & getattr(I, "ARM_CNT_HALF", 0))


def arm_win(x, I):
    """WINDOWED (ARM count[2], the window counter): judged against the WIN word before it"""
    return x["op"] == I.OP_ARM and bool(x["count"] & getattr(I, "ARM_CNT_WIN", 0))


def is_rec_rx(x, I):
    """the USB-class receive word (self-timed SHIFTIN with `level`): on a REC_LANES lane it is the
    RECOVERED receive (NRZ), or CAN mode with mod[0] on CAN_LANE (pe_isa.act_shiftin_rec / _can)"""
    return (x["op"] == I.OP_SHIFTIN and bool(x["mod"] & I.MOD_SELF_TIMED) and bool(x["level"]))


def is_can_rx(x, I):
    return (is_rec_rx(x, I) and bool(x["mod"] & I.MOD_PAIR)
            and x.get("lane") == getattr(I, "CAN_LANE", None))


def arm_qual(x, I):
    """QUAL (ARM count[1], USB lane): the edge fires only after an SE0 run >= USB_N_J"""
    return x["op"] == I.OP_ARM and bool(x["count"] & getattr(I, "ARM_CNT_QUAL", 0))


def lane_graph(img, lane, I=None):
    """{word: (action, [successors])} for every word reachable from `lane`'s base."""
    I = I or _isa()
    ws = dict(PC.lane_words(img, lane, I))
    base = min(ws)
    g = {}
    sym = getattr(I, "OP_SYMDEF", None)
    t = I.read_header(img, lane)["t"]
    for w, x in ws.items():
        x = dict(x, lane_t=t, lane=lane)                # _price reads the lane's header period
        if sym is not None and x["op"] == sym and not SYMDEF_MUT:
            # ⛔ SYMDEF's delay field is CONFIG PAYLOAD (Wilson 11-22): the RTL advances the lane
            # by the header period (`a_dly_sg = (a_op == OP_SYMDEF) ? l_t[cur_rel] : a_dly_wb`),
            # as cert_stamp (870cc3f) and A2 (program_a2.lanes_of) price it. Priced here, where
            # the lane is known, so word_gaps, upper_gaps and every caller read the same delay;
            # the payload is kept under its own key
            x = dict(x, delay=_price(x, I), sym_payload=x["delay"])
        if x["op"] == I.OP_REARM:
            succ = [base] if x["level"] else [w]       # looping: the base; chaining: itself
        elif x["op"] in I.BRANCH_OPS:
            succ = [w + 1, I.branch_target(x)]
        elif PC.arm_is_ft(x, I):
            succ = [w + 1, w + 2]                       # timeout: PC+1; edge (flush): PC+2
        else:
            succ = [w + 1]
        g[w] = (x, [s for s in succ if s in ws])
    return g


def _price(x, I):
    """the word's ONE price, pe_isa.dispatch_delay (Wilson 11-22, closing the class), at its
    lane's header period (`lane_t`, set by lane_graph). SYMDEF_MUT (the must-fire): SYMDEF's
    payload read as its delay."""
    if SYMDEF_MUT and x["op"] == getattr(I, "OP_SYMDEF", None):
        return x.get("sym_payload", x["delay"])
    return I.dispatch_delay(x, {"t": x.get("lane_t")})


def _edge_rebased(gs, edge_in):
    """an ARM's edge rebases the lane (K6: ts := now at the edge, released now + 1), so the
    word it enters is released one cycle early on its FIRST writeback (K6Close.cA: dly + ext -
    reb). Branch and self-timed words take that cycle like every other word (K6Rel)."""
    if edge_in and gs and EDGE_REBASE:
        return [max(gs[0] - REBASE, 0)] + list(gs[1:])
    return gs


def word_gaps(x, after_arm, after_se0, prem, I, half_t=0, edge_in=False):
    """the release gaps of the word's writebacks, in order (the last one is its retirement).
    `half_t`: HALF's extra release beyond a plain ARM, max(1, l_t // 2) - 1 (ArmHalf).
    `edge_in`: an ARM's EDGE continuation enters this word (any plain ARM predecessor, or an
    FT ARM whose PC+2 is this word): its first release gap is one less (_edge_rebased)."""
    op = x["op"]
    if op in I.BRANCH_OPS:
        return _edge_rebased([_price(x, I)], edge_in)
    if op == I.OP_ARM:
        g = prem["arm_j"] if (arm_kind(x, I) == "edge" and after_se0) else prem["arm_floor"]
        g += half_t if arm_half(x, I) else 0
        if arm_win(x, I) and DEF16_GAPS:
            # a WINDOWED ARM's verdict (EARLY / LATE) sets the timestamp to `now` on the first
            # armed cycle or later (pe_engine.v win_fire -> l_timestamp <= now; arm_on registered
            # from the writeback): >= writeback + 1 >= release + 3, one below a plain edge's floor
            g = min(g, WIN_FIRE_FLOOR)
        if PC.arm_is_ft(x, I):
            # ArmFT.arm_release_T: released at min(edge + 1, D), D = ts + a_dly (less the
            # rebase's cycle after an ARM): the gap is at least the smaller
            g = min(g, _price(x, I) - (1 if after_arm else 0))
        return [g]
    st = (op in (I.OP_SHIFT, I.OP_SHIFTIN) and x["mod"] & I.MOD_SELF_TIMED) or op == I.OP_SHIFTI
    if op == I.OP_SHIFTI:
        return _edge_rebased([_price(x, I)] * 8, edge_in)
    if (DEF16_GAPS and st and op == I.OP_SHIFTIN and x["level"]
            and x.get("lane", I.USB_LANE) != I.USB_LANE):
        # DEF-16: the RECOVERED receive (REC_LANES) / CAN mode (CAN_LANE, mod[0]): each bit's
        # re-anchor can bring the next release as close as reanFloor(d) of THIS word's own d
        # (pe_engine.v g_rec: now + d/2, one registered cycle), not the USB bit's; CAN mode takes
        # one dispatch per stuffed bit too (pe_isa.dispatch_max "can_rx")
        d = _price(x, I)
        n = max(1, x["count"])
        if is_can_rx(x, I):
            n = I.can_stuffed_bits(n)
        return _edge_rebased([min(d, PC.rean_floor(d))] * n, edge_in)
    if st and op == I.OP_SHIFTIN:
        return _edge_rebased([min(_price(x, I), prem["rean_floor"])] * max(1, x["count"]), edge_in)
    if st:
        return _edge_rebased([_price(x, I)] * 8, edge_in)
    d = _price(x, I) - (REBASE if after_arm else 0)
    return [max(d, 0)]


def build(img, lane, prem, I=None):
    I = I or _isa()
    g = lane_graph(img, lane, I)
    # HALF's EXTRA release beyond a plain ARM: the RTL rebases to edge + l_t/2 (released then);
    # a plain ARM is released at edge + 1 (the armed flag holds it that cycle). So h - 1 with
    # h = max(1, l_t // 2) (ArmHalf.halfEdge: edge + h - 1).
    half_t = max(I.read_header(img, lane)["t"] // 2, 1) - 1
    preds = {w: [] for w in g}
    for w, (_x, succ) in g.items():
        for s in succ:
            preds[s].append(w)
    gaps = {}
    for w, (x, _s) in g.items():
        after_arm = any(g[p][0]["op"] == I.OP_ARM for p in preds[w])
        # arm_j: an edge ARM entered only from an SE0 (two-pin level) ARM -- its J edge ends that SE0
        after_se0 = bool(preds[w]) and all(arm_kind(g[p][0], I) == "se0" for p in preds[w])
        edge_in = any(g[p][0]["op"] == I.OP_ARM and (not PC.arm_is_ft(g[p][0], I) or w == p + 2)
                      for p in preds[w])
        gaps[w] = word_gaps(x, after_arm, after_se0, prem, I, half_t, edge_in)
    return g, preds, gaps


def span_min(g, gaps, m):
    """G(m): the least sum of m consecutive writeback gaps along any path (RespSpan.hspan)"""
    memo = {}

    def best(w, i, n):
        if n == 0:
            return 0
        key = (w, i, n)
        if key in memo:
            return memo[key]
        gs = gaps[w]
        if i < len(gs):
            r = gs[i] + best(w, i + 1, n - 1)
        else:
            nxt = g[w][1]
            r = min((best(s, 0, n) for s in nxt), default=10 ** 9)
        memo[key] = r
        return r
    return min(best(w, i, m) for w in g for i in range(len(gaps[w])))


#: ArmRetire (Wilson 11-15; JLane/ArmRetire.lean): a plain edge ARM's successor is released at
#: least 2 cycles after the ARM's writeback (Armed.arm_release + hedge). In GapRun's terms the
#: ARM's OWN response part of Z, less the release distance to its successor, is at most -2
#: (`arm_rd`); the part of Z propagated from earlier retirements (refill backlog) is NOT capped.
#: Must-fire switch: gate_lane_cert M_LC_ARMRETIRE_OFF sets it False.
ARM_RETIRE = True
#: the cap: the ARM's successor is released at least this long after the ARM's writeback
#: (ArmRetire.arm_release_ge: now + 2) -- read from proof_constants, which gate_lean_build pins
#: to Lean's ARM_RETIRE_GAP, so the checker never carries its own copy
ARM_RETIRE_GAP = PC.load()["arm_retire_gap"]
#: the rebase cycle: the word after an ARM opens a release gap one short of its delay
#: (word_gaps' after_arm; on a branch / self-timed word, its first writeback, _edge_rebased)
REBASE = 1
#: must-fire switch (gate_lane_cert M_LC_CLOSE_REBASE_OFF): False = an edge-entered branch /
#: self-timed word keeps its full price on its first writeback (the pre-12-15 optimism)
EDGE_REBASE = True
#: the empty-head plain-edge floor (a2/dstar R3 (g), 12-24): K6PlainEmptyP.closeA_joint_rel_t_PSE
#: (and head_plain_emptyP / hhead_PE) takes premise `hLe : 24 + Bc <= (P f).rOff y + lat y (f + 1)`
#: at every plain ARM edge f whose head is EMPTY at f + 1: the word after the ARM must be late
#: enough to cover the refill window 23 + B from the edge (pc1_headP) -- the lane is released at
#: now f + rOff, and nothing is in its head until the refill lands. The head can be empty there
#: on two routes (pe_engine.v: cap_isarm l.3660 raises no slot request while an FT ARM's PC+1 /
#: PC+2 are owed; the FT timeout l.4705 and the FT edge flush l.6133 set sq_n <= 0):
#:   route B: an FT ARM WITH a timeout (delay != 0) falls through to a plain ARM at its PC+1;
#:   route C: a plain ARM is an FT ARM's PC+2, kept at the edge flush, captured without a raise.
#: (route A, the post-ARM word captured on the edge clock, needs no floor; statically we cannot
#: tell A from B / C, so every B / C successor carries it.) rOff >= 1 always (K6ArmP.one_le_rOff:
#: `off`, or 1 at offset 0); the floor takes rOff = 1, the largest it can be: 23 + B.
EMPTY_EDGE_LATE = 24
EMPTY_EDGE_ROFF_MIN = 1
#: must-fire switch (gate_lane_cert M_LC_EMPTY_FLOOR_OFF): False = the floor off (a plain edge
#: priced as "no restart, spare kept", the pre-R3 (g) optimism) -> check 13p red
EMPTY_FLOOR = True


def empty_head_succ(g, I=None):
    """{c: {(route, plain ARM p, FT ARM a)}} for every word c that is the successor of a plain ARM
    p reachable with an EMPTY head at its edge (routes B and C above; hk1scan/scan.py's
    patterns, read on the lane's reachable words `g`)."""
    I = I or _isa()
    out = {}
    for a in g:
        x = g[a][0]
        if not PC.arm_is_ft(x, I):
            continue
        for route, p in (("B", a + 1), ("C", a + 2)):
            if route == "B" and x["delay"] == 0:
                continue                      # no timeout: PC+1 is never taken
            if p not in g[a][1] or p not in g:
                continue
            y = g[p][0]
            if y["op"] != I.OP_ARM or PC.arm_is_ft(y, I):
                continue
            for c in g[p][1]:
                out.setdefault(c, set()).add((route, p, a))
    return out


def empty_edge_floor(B):
    """the hLe floor on the word after an empty-head plain ARM edge: 24 + B - rOff, rOff = 1"""
    return EMPTY_EDGE_LATE + B - EMPTY_EDGE_ROFF_MIN


#: K6PlainP.plain_start_terms (the held case of K6PlainEmptyP.plain_start_terms_at): after a plain
#: ARM edge at f (EngBP.pe = hit && !ft: every non-FALLTHROUGH ARM, SE0 / LEVEL2 included) the lane
#: restarts at f + 1 holding the edge word w0, its first retirement; the stretch's start terms read
#:   Z[w0]  >= DSTAR + B - 2 - off - rb                 (DSTAR + B <= off + rb w0 + Z w0 + 2)
#:   lat[c] >= HEAD_SLACK + B - 2 - off - gp[w0]       (each successor c of w0; L w0 pairs with
#:                                                      gp w0, stored at c as check 20's hHS0)
#: off = the ARM's ck_rebase offset (pe_engine.v ck_rebase: l_t >> 1 on a HALF ARM; a park ARM's
#: hdly >= 0 is taken as 0, the larger floor), rb = 1 iff off == 0 (w0 is the first retirement).
#: The floors are static. must-fire switch (gate_lane_cert M_LC_PLAIN_RESTART_OFF): False = off
#: (the pre-12-25 certificate: usbdev's QUAL ARMs short by 9 on Z, 5 on L).
PLAIN_RESTART_FLOOR = True
#: K6PlainEmptyP.plain_start_terms_at (the EMPTY-head restart, inside hCe): at a plain ARM p
#: reachable with an empty head (empty_head_succ: routes B / C) the lane restarts at the first
#: valid cycle s, d = s - (f + 1) <= 23 + B (pc1_headP), and its start terms carry d:
#:   Z[w0]  >= DSTAR + B - 2 + d - off - rb,   lat[c] >= HEAD_SLACK + B - 2 + d - off - gp[w0]
#: charged at d = 23 + B (EMPTY_EDGE_LATE - 1 + B). 12-25: usbdev's route C ARM w104 (FT ARM
#: w102's PC+2) was short by 15 on Z and 10 on L without it; with it nothing in the record moves.
#: must-fire switch (gate_lane_cert M_LC_EMPTY_DTERM_OFF): False = the d-terms not floored
EMPTY_DTERM_FLOOR = True


def plain_restart_floors(g, gaps, k, B, I=None):
    """({w0: Z floor}, {c: {w0: lat floor}}) from K6PlainP.plain_start_terms at every plain ARM
    edge (PLAIN_RESTART_FLOOR above); the lat floor at c is keyed by the edge word w0 it enters
    from, so a ready_entry skip of w0 drops it."""
    I = I or _isa()
    D, HS = k["dstar"], k["head_slack"]
    zf, lf = {}, {}
    for a in g:
        x = g[a][0]
        if x["op"] != I.OP_ARM or x["mod"] & I.ARM_MOD_FT:
            continue
        # a planted probe word may carry no count field: not HALF (off 0, the larger floor)
        off = (x.get("lane_t", 0) >> 1) if "count" in x and arm_half(x, I) else 0
        rb = 1 if off == 0 else 0
        for w0 in g[a][1]:
            if w0 not in g:
                continue
            zf[w0] = max(zf.get(w0, 0), D + B - 2 - off - rb)
            v = HS + B - 2 - off - gaps[w0][-1]
            for c in g[w0][1]:
                if c in g:
                    d = lf.setdefault(c, {})
                    d[w0] = max(d.get(w0, 0), v)
    if EMPTY_DTERM_FLOOR:
        for w0, z, v in empty_restart_terms(g, gaps, k, B, I):
            zf[w0] = max(zf.get(w0, 0), z)
            for c in g[w0][1]:
                if c in g:
                    d = lf.setdefault(c, {})
                    d[w0] = max(d.get(w0, 0), v)
    return zf, lf


def empty_restart_terms(g, gaps, k, B, I=None):
    """[(w0, Z floor, lat floor at each successor of w0)] from K6PlainEmptyP.plain_start_terms_at
    at d = 23 + B, for every edge word w0 of a plain ARM reachable with an empty head
    (empty_head_succ; EMPTY_DTERM_FLOOR above)."""
    I = I or _isa()
    D, HS = k["dstar"], k["head_slack"]
    dmax = EMPTY_EDGE_LATE - 1 + B
    out = []
    for w0, v in empty_head_succ(g, I).items():
        for _route, p, _fa in v:
            x = g[p][0]
            off = (x.get("lane_t", 0) >> 1) if "count" in x and arm_half(x, I) else 0
            rb = 1 if off == 0 else 0
            out.append((w0, D + B - 2 + dmax - off - rb, HS + B - 2 + dmax - off - gaps[w0][-1]))
    return out


def empty_restart_margins(g, gaps, k, B, cert, I=None):
    """[(plain ARM p, route, FT ARM, w0, margin Z, margin L or None)] for the empty-head restart's
    d-terms at d = 23 + B (empty_restart_terms) on a certificate; gate_lane_cert check 20p
    asserts both >= 0 on every certified image."""
    I = I or _isa()
    lat, Z, _Rr = cert
    D, HS = k["dstar"], k["head_slack"]
    dmax = EMPTY_EDGE_LATE - 1 + B
    out = []
    for w0, v in sorted(empty_head_succ(g, I).items()):
        for route, p, fa in sorted(v):
            x = g[p][0]
            off = (x.get("lane_t", 0) >> 1) if "count" in x and arm_half(x, I) else 0
            rb = 1 if off == 0 else 0
            cs = [c for c in g[w0][1] if c in g]
            ml = min(off + gaps[w0][-1] + lat[c] + 2 - (HS + B + dmax) for c in cs) if cs else None
            out.append((p, route, fa, w0, off + rb + Z[w0] + 2 - (D + B + dmax), ml))
    return out


def plain_restart_margins(g, gaps, k, B, cert, ready_entry=None, I=None):
    """K6PlainP.plain_start_terms on a certificate: [(ARM a, edge word w0, SE0?, margin Z, margin
    L or None)] for every plain (non-FALLTHROUGH) ARM edge of `g`, with
      margin Z = off + rb + Z[w0] + 2 - (DSTAR + B)
      margin L = min over successors c of w0 (not ready-entered from w0) of
                 off + gp[w0] + lat[c] + 2 - (HEAD_SLACK + B).
    `cert` = certificate(...)'s (lat, Z, Rr). Nothing here certifies: gate_lane_cert check 20p
    asserts every margin >= 0 on every certified image (the floor makes it so; the check is the
    floor's witness)."""
    I = I or _isa()
    lat, Z, _Rr = cert
    skip = ready_entry or {}
    D, HS = k["dstar"], k["head_slack"]
    out = []
    for a in sorted(g):
        x = g[a][0]
        if x["op"] != I.OP_ARM or x["mod"] & I.ARM_MOD_FT:
            continue
        # a planted probe word may carry no count field: not HALF (off 0, the larger floor)
        off = (x.get("lane_t", 0) >> 1) if "count" in x and arm_half(x, I) else 0
        rb = 1 if off == 0 else 0
        for w0 in sorted(g[a][1]):
            if w0 not in g:
                continue
            cs = [c for c in g[w0][1] if c in g and w0 not in skip.get(c, ())]
            ml = min(off + gaps[w0][-1] + lat[c] + 2 - (HS + B) for c in cs) if cs else None
            out.append((a, w0, bool(x["mod"] & I.ARM_MOD_LEVEL2),
                        off + rb + Z[w0] + 2 - (D + B), ml))
    return out


#: must-fire switch (gate_lane_cert M_LC_PARK_HDLY_OFF): True = a park's rebase offset taken as 0
#: (the rise priced as a plain ARM's) -> check 20p's park rows short
PARK_HDLY_MUT = False


def park_restart_margins(img, g, gaps, k, B, cert, I=None):
    """K6PlainP.plain_start_terms at a CLOCKED PARK's rise (EngBP.pe: a park arms the lane,
    K6HaltHeadP `armed := arms || parks`). A park needs (pe_engine.v): a real clock pin (clkpin <
    N_PINS), a self-clocked SHIFT / SHIFTIN (level 1, not MOD_SELF_TIMED), its HIGH phase, an
    open-drain lane (mode 0). At the rise off = hdly = the word's delay, or delay >> 1 on a
    FLAG_HALF_HIGH lane (ck_hdly), rb = 1 iff hdly == 0; the lane restarts mid-word and its first
    retirement is the word's own (the held writebacks before it only add release distance).
    [(clocked word w, hdly, margin Z, margin L or None)] with
      margin Z = hdly + rb + Z[w] + 2 - (DSTAR + B)
      margin L = min over successors c of w of hdly + gp[w] + lat[c] + 2 - (HEAD_SLACK + B).
    [] for a lane that cannot park."""
    I = I or _isa()
    if not g:
        return []
    lane = next(iter(g.values()))[0].get("lane")
    h = I.read_header(img, lane)
    if h["mode"] != 0 or not h["clkpin"] < I.N_PINS:
        return []
    lat, Z, _Rr = cert
    half = bool(h["flags"] & I.FLAG_HALF_HIGH)
    D, HS = k["dstar"], k["head_slack"]
    out = []
    for w in sorted(g):
        x = g[w][0]
        if not (x["op"] in (I.OP_SHIFT, I.OP_SHIFTIN) and x["level"] == 1
                and not x["mod"] & I.MOD_SELF_TIMED):
            continue
        hd = 0 if PARK_HDLY_MUT else ((x["delay"] >> 1) if half else x["delay"])
        rb = 1 if hd == 0 else 0
        cs = [c for c in g[w][1] if c in g]
        ml = min(hd + gaps[w][-1] + lat[c] + 2 - (HS + B) for c in cs) if cs else None
        out.append((w, hd, hd + rb + Z[w] + 2 - (D + B), ml))
    return out


def certificate(g, preds, gaps, k, B, tail, iters=200, floor=None, xr=None, rbase=2, ready=None,
                ready_entry=None):
    """GapRun's certificate on the word graph with Rr = L + 2 (+ tail): returns (lat, Z, Rr) or
    None when the values keep growing (no fixpoint: no certificate exists for this image).
    `floor`: a lateness floor per word (a FALLTHROUGH ARM's PC+2, refilled after its flush);
    `xr`: extra response cycles per word (a FALLTHROUGH timeout's PC+1: the disarm cycle).
    `rbase`: the response past the head's lateness -- 2 for the USB lane (prio_resp: it wins its
    decisions); a lane's window bound R for any other lane (RespWinN.wb_bound_win_n).
    `ready`: words whose head is valid AT their release -- the COUNTERFACTUAL of an RTL that
    prefetches them (Wilson 11-15, agent 1's prefetch note); never used for a record.
    `ready_entry` {word: {pred}}: the word is ready when entered from those predecessors only
    (K6, Wilson 11-20: a FALLTHROUGH PC+2 is ready entered by its edge flush -- the ARM -- and
    refetched entered from PC+1 on the timeout path). Those entries contribute nothing, the
    word's flush floor included (it is the edge entry's); every other entry is charged as
    usual. Default none: unchanged."""
    floor = floor or {}
    xr = xr or {}
    ready = ready or ()
    ready_entry = ready_entry or {}
    I = _isa()
    D, HS = k["dstar"], k["head_slack"]
    # K6PlainEmptyP hLe (EMPTY_FLOOR above): {c: plain ARMs p entering c with an empty head}. The
    # floor is p's entry's: ready_entry's skipped predecessors do not drop it unless p is one,
    # and a `ready` word keeps it (the route-B/C capture raises no slot request, so nothing
    # prefetched c)
    efl = {c: {p for _r, p, _a in v} for c, v in empty_head_succ(g, I).items()} \
        if EMPTY_FLOOR else {}
    # K6PlainP.plain_start_terms (PLAIN_RESTART_FLOOR above): the restart after a plain ARM edge
    zpf, lpf = plain_restart_floors(g, gaps, k, B, I) if PLAIN_RESTART_FLOOR else ({}, {})
    npf = {w: g[w][0]["op"] in I.BRANCH_OPS for w in g}
    gp = {w: gaps[w][-1] for w in g}
    # the release distance between consecutive retirements a -> b: a's retiring gap plus b's
    # held writebacks (GapRun.rd)
    rd = {(a, b): gp[a] + sum(gaps[b][:-1]) for a in g for b in g[a][1]}
    # plain (not FALLTHROUGH) edge ARMs: their successor is released after their writeback
    ret = {a for a in g if ARM_RETIRE and g[a][0]["op"] == I.OP_ARM
           and not g[a][0]["mod"] & I.ARM_MOD_LEVEL2 and not g[a][0]["mod"] & I.ARM_MOD_FT}

    def zr(Zv, a, b):
        if a not in ret:
            return Zv[a] - rd[(a, b)]
        # Z[a] = max(own response Rr[a], the propagated part); only the own part is capped
        prop = max([Zv[p] + D + B - rd[(p, a)] for p in preds[a]] or [-10 ** 9])
        return max(min(Rr[a] - rd[(a, b)], -ARM_RETIRE_GAP), prop - rd[(a, b)])
    lat = {w: 0 for w in g}
    Z = {w: 0 for w in g}
    for _ in range(iters):
        Rr = {w: lat[w] + rbase + (tail if lat[w] > 0 else 0) + xr.get(w, 0) for w in g}
        Zn = {}
        for w in g:
            z = Rr[w] + (D + B if npf[w] else 0)
            for p in preds[w]:
                z = max(z, zr(Z, p, w) + D + B)
            Zn[w] = max(z, zpf.get(w, 0))
        ln = {}
        for c in g:
            skip = ready_entry.get(c, ())
            v = 0 if skip else floor.get(c, 0)
            for b in preds[c]:
                if b in skip:
                    continue
                if npf[b]:
                    v = max(v, Rr[b] + HS + B - gp[b])
                for a in preds[b]:
                    v = max(v, zr(Zn, a, b) + HS + B - gp[b])
            ln[c] = 0 if c in ready else v
            if any(p not in skip for p in efl.get(c, ())):
                ln[c] = max(ln[c], empty_edge_floor(B))
            for w0, v in lpf.get(c, {}).items():
                if w0 not in skip:
                    ln[c] = max(ln[c], v)
        if ln == lat and Zn == Z:
            return lat, Z, Rr
        if max(ln.values()) > 10 ** 4:
            return None
        lat, Z = ln, Zn
    return None


def restart_margins(g, preds, gaps, k, B, cert):
    """RestartB.restart_runBK -> GapRunT at a FALLTHROUGH edge (Wilson 11-18, step 3d): the lane
    restarts 3 cycles after its flush holding only the edge word c2, released the cycle after the
    flush, so the trajectory's start conditions read, with the start 3 past the flush:
      hZS0: Z[c2] >= DSTAR + B - 1               (the word after c2: refill timed from the flush)
      hHS0: lat[c3] + gp[c2] >= HEAD_SLACK + B - 1   (each successor c3 of c2)
    [(a, c2, margin hZS0, margin hHS0 or None)] for every FALLTHROUGH ARM of `g` whose c2 is in
    `g`; `cert` = certificate(...)'s (lat, Z, Rr). Nothing here certifies: it is what the gate's
    check 20 asserts on every certified image."""
    lat, Z, _Rr = cert
    I = _isa()
    D, HS = k["dstar"], k["head_slack"]
    out = []
    for a, (_c1, c2) in sorted(ft_paths(g, I).items()):
        if c2 not in g:
            continue
        gp2 = gaps[c2][-1]
        mz = Z[c2] - (D + B - 1)
        mh = min([lat[c3] + gp2 - (HS + B - 1) for c3 in g[c2][1]] or [None]) \
            if g[c2][1] else None
        out.append((a, c2, mz, mh))
    return out


#: ⭐ POS-4 route (b)'s MEASURED minimum (Wilson 12-01, check 20 exemption): the handshake FT
#: ARM's edge word landed at least this many cycles before the host's SOP edge, over all 19
#: run_usbaddr scenarios and run_usbrst (their W3 MEASURED lines; usbdev.judge checks it per
#: run), at commit 0d2e886. A measurement, reported beside the bound -- never what exempts.
ROUTE_B_MEASURED_MIN = 104


def route_b_margin(img, word, k=None, B_img=None):
    """POS-4 route (b)'s ready-by-edge bound for a lifted FALLTHROUGH ARM `word` of `img` ->
    (bound, tipd, margin), all in cycles after E = our EOP's SE0 -> J; None when `word` is not
    in pe_isa.pos4_lifted(img) or the image's branch-1 budget does not certify (fail closed).
    The same bound as test/usbdev.py hs_edge_bound (gate_lane_cert check 20 asserts they agree),
    every term read, none typed:
      cap_ft = J + dispatch + D* + B + cont + l_refill     (the FT ARM captured into the spare)
      bound  = cap_ft + slot_wait_base + cont + l_refill   (its slot request issued, then lands)
      J               clock.USB_J_CYCLES (the J word's dispatch jitter; no proof constant)
      dispatch        proof_constants dispatch_cycles
      D*              proof_constants dstar (n_lanes x l_refill)
      B               max(proof_constants br1_budget, the image's certified branch-1 budget,
                      full_report.last["br1_B"]) -- the image's own B, never below the
                      constant the bound was shown with
      cont            contend_per_lane x the other lanes holding an ARM: 0 for a lifted word
                      (pe_isa.pos4_lift_problem lifts only when no other lane holds one)
      l_refill, slot_wait_base   proof_constants
      tipd            premises(k)["tipd_fast"]: TIPD at the fastest legal host, the device
                      clock's slow edge (the certificate's own host premise)
    margin = tipd - bound; the exemption needs margin >= 0. `k`: proof constants (the
    must-fire M_LC_RB_BOUND_FAIL passes one with a term raised); `B_img`: the image's br1_B
    when the caller has it."""
    I = _isa()
    if word not in I.pos4_lifted(img):
        return None
    k = PC.load() if k is None else k
    if B_img is None:
        import contextlib
        import io
        with contextlib.redirect_stdout(io.StringIO()):
            full_report(img, "route_b")
        B_img = full_report.last.get("br1_B")
    if B_img is None:
        return None
    B = max(k["br1_budget"], B_img)
    cont = k["contend_per_lane"] * 0
    cap_ft = clock.USB_J_CYCLES + k["dispatch_cycles"] + k["dstar"] + B + cont + k["l_refill"]
    bound = cap_ft + k["slot_wait_base"] + cont + k["l_refill"]
    tipd = premises(k)["tipd_fast"]
    return bound, tipd, tipd - bound


def br1_window_count(g, gaps, lat, W):
    """The most branch-1 refills the USB lane can take in any window of W cycles under (b'):
    one per late word (a refill goes only to a released lane with an empty head, and fills it),
    during that word's lateness; two late words on a path are at least the gaps between their
    releases apart, less the first one's lateness."""
    late = {w for w in g if lat[w] > 0}
    best = 0
    for s in late:
        budget = W - 1 + lat[s]
        stack = [(s, 0, 1)]                      # (word, release distance from s, late words)
        seen = set()
        while stack:
            w, dist, k = stack.pop()
            best = max(best, k)
            if (w, dist) in seen:
                continue
            seen.add((w, dist))
            step = sum(gaps[w])                  # all of w's writebacks before its successor
            for n in g[w][1]:
                d2 = dist + step
                if d2 > budget:
                    continue
                stack.append((n, d2, k + (1 if n in late else 0)))
    return best


def br1_budget_fixpoint(g, gaps, lat, k):
    """B for the other lanes: l_refill per USB branch-1 refill in a 23 + B window, to a fixpoint."""
    B = k["br1_budget"]
    for _ in range(20):
        n = br1_window_count(g, gaps, lat, 23 + B)
        nb = k["l_refill"] * n
        if nb == B:
            return B, n
        B = nb
    return None, None


def hfree_short(g, gaps, Rr, I=None, slack=3):
    """HfreeB.hrel_of_gap's premise per lane (L4 hfree, 11-21): every non-ARM writeback's gap at
    least Rr + 3 (K + 2 with Rr = K - 1), so a writeback within its bound lands before the
    release it opens. ARMs meet HfreeB.HrelS by their edge (ext3), not by the gap. -> [(word,
    writeback index, gap, Rr)] for every writeback that misses it; [] when the lane meets it.
    `Rr`: the certificate's response per word (certificate(...)[2]). `slack` 2: the EDF closure
    with hfree at or before the release (RespEdfLe.wb_close_edf_le, gap >= Rr + 2)."""
    I = I or _isa()
    return [(w, i, gp, Rr[w]) for w in sorted(g) if g[w][0]["op"] != I.OP_ARM
            for i, gp in enumerate(gaps[w]) if gp < Rr[w] + slack]


def ft_flush_late(B):
    """FlushRestart.flush_head_refill: after a flush at f the lane's head is captured from a CAP
    state within the 3 cycles to Wf plus the 23 + B window (the last such state f + 3 + (23 + B)
    - 1), valid the cycle after; the view releases the lane at f + 1 (FlushStep.tsF). So the
    PC+2 word's head is valid by its release + this."""
    return PC.load()["flush_refill_late"] + B         # FlushLate.flush_head_late


def ft_paths(g, I):
    """{FALLTHROUGH ARM: (PC+1, PC+2)} -- the timeout and the edge continuations"""
    return {a: (a + 1, a + 2) for a in g if PC.arm_is_ft(g[a][0], I)}


def upper_gaps(x, I):
    """the release gaps' UPPER bound for a word on a deadline chain (exact for fixed delays);
    None where no upper bound holds (an ARM, a USB receive: their releases are the bus's)"""
    op = x["op"]
    if op in I.BRANCH_OPS:
        return _price(x, I)
    if arm_win(x, I):
        return None       # a WINDOWED ARM's delay is hi in WIN ticks, not cycles: its release is
                          # the window's verdict (win_verdict_bounds), never the word's delay
    if PC.arm_is_ft(x, I):
        return _price(x, I)                           # min(edge + 1, D) <= D (arm_release_T)
    if op == I.OP_ARM or (op == I.OP_SHIFTIN and x["mod"] & I.MOD_SELF_TIMED):
        return None
    if op == I.OP_SHIFTI:
        return 8 * _price(x, I)
    if op in (I.OP_SHIFT, I.OP_SHIFTIN) and x["mod"] & I.MOD_SELF_TIMED:
        return None                                   # a buffer send: its length is the data's
    return _price(x, I)


def is_our_j(x, I):
    """our EOP's J: the pair driven to J (act_level_pair(DM, DP, 1, d))"""
    return x["op"] == I.OP_LEVEL and x["level"] == 1 and x["pinb"] != 0


def chains_into(g, preds, s, I, prem, depth=24, half_t=0):
    """every chain back from word `s` to an EOP anchor, as (kind, offset): the release of `s`
    is at most `offset` after the bus EOP's end (ts_chain), or (None, None) when a chain meets
    a word with no upper gap before an anchor."""
    out = []

    def walk(w, acc, d):
        for p in preds[w]:
            x = g[p][0]
            if PC.arm_is_ft(x, I) and w == p + 1:
                if arm_win(x, I):
                    # POS-1 (12-10): a windowed ARM's timeout path is released by the window's
                    # fire, whose latest is hi * P after WIN -- not its delay field: unanchored
                    out.append((None, None))
                    continue
                out.append(("FT timeout", acc + _price(x, I)))   # correction A's path
                continue
            if arm_kind(x, I) == "edge" and preds[p] and all(
                    arm_kind(g[q][0], I) == "se0" for q in preds[p]):
                data = all(any(g[r][0]["op"] == I.OP_SHIFTIN and g[r][0]["mod"] & I.MOD_PAIR
                               for r in preds[q]) for q in preds[p])
                out.append(("host EOP, DATA" if data else "host EOP",
                            SYNC_MAX + 1 + (half_t if arm_half(x, I) else 0) + acc))
                continue
            if is_our_j(x, I):
                out.append(("our EOP", (upper_gaps(x, I) or 0) + acc - 1))  # J driven >= rel+1
                continue
            if x["op"] == I.OP_SHIFTIN and x["mod"] & I.MOD_SELF_TIMED:
                # a receive word: its packet's EOP ends >= its last bit's release (mid-bit,
                # +/- drift) + half a bit + the SE0 (TLEOPR); the next word is released a bit
                # after that last bit
                dd = _price(x, I)
                out.append(("packet EOP", dd - dd // 2 - prem["tleopr"] + prem["rean_drift"]
                            + acc))
                continue
            u = upper_gaps(x, I)
            if u is None or d == 0:
                out.append((None, None))
                continue
            walk(p, acc + u, d - 1)
    walk(s, 0, depth)
    return out


def full_report(img, name="image", decl=None, B_usb=0):
    """Prints the report; returns the failures. `full_report.last` keeps the certified numbers
    a generator reads (gen_cert_constants.py): usb_other_R, the response bound the other lanes
    get with this USB program co-resident (RespSpan.wb_close_span, b').
    `B_usb` (a2/dstar, Nate's ruling (b), 12-24): the USB lane's own port budget -- the other
    lanes' ARM slot fetches, L_REFILL each per 23 + B window (K6SlotCharge.hB_of_counts), which
    branch_budget charges it under CHARGE_SLOT. 0 (the default) is the slot-less figure."""
    full_report.last = {"usb_B": B_usb}
    I = _isa()
    k = PC.load()
    prem = premises(k)
    u = I.USB_LANE
    g, preds, gaps = build(img, u, prem, I)
    fts = ft_paths(g, I)
    # ArmFT: the edge flushes, so PC+2 is refilled from empty (flush_head_refill, B = 0 on the
    # USB lane's own certificate); the timeout's decision only disarms, so PC+1 waits one more
    # decision (disarm_noDec)
    # ⭐ POS-4 (Wilson 12-01, OD-12 route (b)): an FT ARM pe_isa's lift admits (USB lane alone,
    # a USB receive at PC+2, no other ARM lane) has its edge word fetched FIRST at the ARM's
    # capture and KEPT at the flush (slot buffer piece 3), ready before the host's earliest SOP
    # by the ready-by-edge bound (test/usbdev.py hs_edge_bound; measured by run_usbaddr /
    # run_usbrst, the engine's FTUSB check) -- so PC+2 is not refilled from empty: floor 0
    lifted = I.pos4_lifted(img) if hasattr(I, "pos4_lifted") else set()
    floor = {c2: (0 if a in lifted else ft_flush_late(B_usb)) for a, (_c1, c2) in fts.items()
             if c2 in g}
    xr = {c1: 1 for c1, _c2 in fts.values() if c1 in g}
    certs = {}
    half_t = max(I.read_header(img, u)["t"] // 2, 1) - 1    # HALF's extra (see build)
    sops = [w for w in g if arm_kind(g[w][0], I) == "edge" and w not in fts and not (
        preds[w] and all(arm_kind(g[q][0], I) == "se0" for q in preds[w]))]
    off, offd, unanch = {}, {}, {}
    for s in sops:
        ch = chains_into(g, preds, s, I, prem, half_t=half_t)
        offs = [o for kd, o in ch if kd and kd not in ("FT timeout", "host EOP, DATA")]
        dat = [o for kd, o in ch if kd == "host EOP, DATA"]
        off[s] = max(offs) if offs else None
        offd[s] = max(dat) if dat else None
        unanch[s] = sum(1 for kd, _o in ch if kd is None)
        # the SOP is seen >= tipd_fast + SYNC_MIN after the EOP; arm_sop's gap is to one past it
        if off[s] is not None and not unanch[s]:
            gs = max(prem["arm_floor"], prem["tipd_fast"] + SYNC_MIN + 1 - off[s])
            if offd[s] is not None:      # after an unanswered DATA: the host's next >= 18 bits
                gs = min(gs, max(prem["arm_floor"], clock.usb_host_next_min_cycles() + SYNC_MIN
                                 + 1 - offd[s]))
            gaps[s] = [gs + (half_t if arm_half(g[s][0], I) else 0)]
    # a FALLTHROUGH ARM on a reply's SOP: its edge is >= TIPD after the anchoring EOP; its
    # release is min(edge + 1, deadline) (arm_release_T)
    egap, ftoff = {}, {}
    for a in fts:
        ch = chains_into(g, preds, a, I, prem, half_t=half_t)
        offs = [o for kd, o in ch if kd]
        if offs and not any(kd is None for kd, _o in ch):
            ftoff[a] = max(offs)
            egap[a] = max(prem["arm_floor"], prem["tipd_fast"] + SYNC_MIN + 1 - max(offs))
            gaps[a] = [min(egap[a], _price(g[a][0], I))]
        c2 = a + 2
        if c2 in g and arm_kind(g[c2][0], I) == "se0":
            # PREMISE (FT edge path): PC+2 is released at the reply's SOP edge + 1; the reply's
            # EOP SE0 starts >= min_packet after that edge and is seen >= SYNC_MIN later
            gaps[c2] = [max(gaps[c2][0], prem["min_packet"] + SYNC_MIN)]
    print("lane_cert: %s  (clock %d Hz, LS bit %d)" % (name, clock.hz(), prem["bit"]))
    print("  premises: arm floor %d, arm_j %d (TLEOPR %d ns - sync skew), TIPD fast %d, "
          "next-SOP deadline %d, TRSPIPD1 %d, rean floor %d, sync %d..%d"
          % (prem["arm_floor"], prem["arm_j"], USB_TLEOPR_NS, prem["tipd_fast"],
             prem["deadline_sop"], prem["trspipd1"], prem["rean_floor"], SYNC_MIN, SYNC_MAX))
    fails = []
    for sched, tail in (("b'", 2), ("shipped", 0)):
        cert = certificate(g, preds, gaps, k, B_usb, tail, floor=floor, xr=xr)
        certs[sched] = cert
        print("== scheduler %s" % sched)
        if cert is None:
            print("  USB certificate: DIVERGENT (no fixpoint)")
            fails.append((sched, "certificate"))
            continue
        lat, Z, Rr = cert
        late = sorted((w, v) for w, v in lat.items() if v)
        print("  USB certificate: max Z %d, max Rr %d; %d late words: %s"
              % (max(Z.values()), max(Rr.values()), len(late),
                 ", ".join("w%d+%d" % kv for kv in late)))
        # release after writeback (wb_close's hrel; a non-ARM word's retiring gap >= Rr + 3)
        bad = [w for w in g if g[w][0]["op"] != I.OP_ARM and gaps[w][-1] < Rr[w] + 3]
        print("  release-after-writeback: %s" % ("OK" if not bad else "FAILS at " +
              ", ".join("w%d (gap %d, Rr %d)" % (w, gaps[w][-1], Rr[w]) for w in bad)))
        if bad:
            fails.append((sched, "hrel"))
        # every edge ARM armed before its edge: writeback <= release + L + 4 < edge
        for w in sorted(g):
            if arm_kind(g[w][0], I) != "edge":
                continue
            if w in fts:
                # PREMISE (FT on a reply's SOP): it may be armed after the reply began -- it then
                # fires on a later D+ rise inside the reply; it must be armed before the reply can
                # end (TIPD + one minimum packet after the anchoring EOP)
                if w in ftoff:
                    armed = ftoff[w] + lat[w] + 4 + xr.get(w, 0)
                    need = prem["tipd_fast"] + prem["min_packet"]
                    okf = armed < need
                    if sched == "b'":
                        full_report.last.setdefault("arm_margins", []).append(need - 1 - armed)
                    print("  FT ARM w%d: armed <= EOP + %d, the reply ends >= EOP + %d  %s"
                          % (w, armed, need, "OK" if okf else "LATE"))
                    if not okf:
                        fails.append((sched, "ft arm w%d" % w))
                continue
            ok = lat[w] + 4 + xr.get(w, 0) < egap.get(w, gaps[w][0]) - 1
            if sched == "b'":
                full_report.last.setdefault("arm_margins", []).append(
                    egap.get(w, gaps[w][0]) - 2 - (lat[w] + 4 + xr.get(w, 0)))
            if not ok:
                fails.append((sched, "arm w%d" % w))
            if w not in off:
                print("  arm_j w%d: armed by release + %d, J edge >= release + %d  %s"
                      % (w, lat[w] + 4, gaps[w][0] - 1, "OK" if ok else "LATE"))
        # next-SOP deadline and the first sample
        for s in sops:
            if off[s] is None or unanch[s]:
                print("  arm_sop w%d: %s" % (s, "no EOP anchor on %d chain(s): boot / untimed entry"
                                             % unanch[s] if unanch[s] else "no anchored chain"))
                continue
            wb = off[s] + lat[s] + 4 + xr.get(s, 0)
            if arm_half(g[s][0], I):
                # HALF: the half bit is in the ARM's own release; the first sample is PC+1
                nop_gap, f = half_t, list(g[s][1])
            else:
                nop_gap = min(gaps[n][-1] for n in g[s][1])
                f = [n2 for n in g[s][1] for n2 in g[n][1]]
            fdl = next_sop_fetch_deadline(0, nop_gap, k, prem)
            ok = wb <= fdl
            if offd[s] is not None:
                wbd = offd[s] + lat[s] + 4 + xr.get(s, 0)
                rdl = retry_fetch_deadline(0, nop_gap, k, prem)
                # the certificate's own PREMISE (Armed: the edge comes after the ARM's writeback):
                # armed before the host's next SOP can be seen
                armd = prem["arm_sop_deadline_host_next"]
                print("  arm_sop w%d after an unanswered DATA: armed by EOP + %d (premise: before "
                      "the host's next SOP, %d) %s; fetch-deadline margin %+d (proxy %d; reported)"
                      % (s, wbd, armd, "OK" if wbd <= armd else "LATE", rdl - wbd, rdl))
                if sched == "b'":
                    full_report.last.setdefault("arm_margins", []).append(armd - wbd)
                if wbd > armd:
                    fails.append((sched, "armed late w%d (after DATA)" % s))
            fl = max((lat[n2] for n2 in f), default=0)
            # Wilson 11-14: the GATE is the first sample's lateness, computed by the certificate
            # (GapRun's fixpoint over the proved bounds); the fetch deadline is a coarser
            # sufficient condition, kept as a reported margin (an early warning), not a gate
            # the certificate's own PREMISE (Armed: the edge comes after the ARM's writeback): the
            # arm_sop is armed before the earliest SOP it waits for is seen (TIPD at the fastest
            # host + SYNC_MIN); the certificate's first-sample lateness then holds
            arm_dl = prem["arm_sop_deadline_tipd"]
            full_report.last.setdefault("arm_wb", {})[s] = (wb, arm_dl)
            print("  arm_sop w%d: armed by EOP + %d (premise: before the SOP, %d) %s; first sample "
                  "lateness %d %s (certificate); SOP gap %d; fetch-deadline margin %+d (proxy %d; "
                  "reported)" % (s, wb, arm_dl, "OK" if wb <= arm_dl else "LATE", fl,
                                 "OK" if fl == 0 else "LATE", gaps[s][0], fdl - wb, fdl))
            if sched == "b'":
                full_report.last.setdefault("arm_margins", []).append(arm_dl - wb)
            if wb > arm_dl:
                fails.append((sched, "armed late w%d" % s))
            if fl:
                fails.append((sched, "first sample after w%d" % s))
        # turnaround: from a host EOP (arm_j) to our first transmitted edge
        worst = None
        for j in g:
            x = g[j][0]
            if not (arm_kind(x, I) == "edge" and preds[j] and
                    all(arm_kind(g[q][0], I) == "se0" for q in preds[j])):
                continue
            stack = [(n, SYNC_MAX + 1 + (half_t if arm_half(x, I) else 0)) for n in g[j][1]]
            seen = set()
            while stack:
                w, acc = stack.pop()
                if (w, acc) in seen or acc > 10 ** 4:
                    continue
                seen.add((w, acc))
                xw = g[w][0]
                if xw["op"] == I.OP_SHIFTI or (xw["op"] == I.OP_SHIFT and
                                                xw["mod"] & I.MOD_SELF_TIMED):
                    t = acc + lat[w] + 3 + xr.get(w, 0)
                    worst = t if worst is None else max(worst, t)
                    continue
                up = upper_gaps(xw, I)
                if up is None:
                    continue
                for n in g[w][1]:
                    stack.append((n, acc + up))
        if worst is not None:
            ok = worst <= prem["trspipd1"]
            print("  turnaround: our first edge <= host EOP + %d (TRSPIPD1 %d) %s"
                  % (worst, prem["trspipd1"], "OK" if ok else "LATE"))
            if not ok:
                fails.append((sched, "turnaround"))
        # the branch-1 budget the USB lane's late words impose on the other lanes (b')
        Bn = None
        if sched == "b'":
            Bn, nev = br1_budget_fixpoint(g, gaps, lat, k)
            rx = [lat[w] for w in g if g[w][0]["op"] == I.OP_SHIFTIN and g[w][0]["mod"] & I.MOD_SELF_TIMED]
            full_report.last["usb_rx_late"] = max(rx) if rx else 0
            full_report.last.update({"br1_B": Bn, "usb_refills": nev,
                                     "usb_maxRr": max(Rr.values()), "usb_graph": (g, gaps, lat),
                                     # the USB lane's response past its lateness (Wilson
                                     # 11-15, R_usb): max over words of Rr - L
                                     "usb_R": max(Rr[w] - lat[w] for w in Rr)})
            if Bn is None:
                print("  branch-1 budget: no fixpoint")
                fails.append((sched, "br1 budget"))
            else:
                print("  branch-1 budget: <= %d USB refill(s) per %d-cycle window -> B = %d "
                      "(proof_constants br1_budget %d)" % (nev, 23 + Bn, Bn, k["br1_budget"]))
        # the other lanes (RespSpan.wb_close_span, S = 0 under (b'))
        if sched == "b'":
            ru = max(Rr.values())
            # S: the no-decision cycles a window can hold -- here the FALLTHROUGH disarms
            # (LemmaAN.lemmaA_n counts them; disarm_noDec), at most one per FALLTHROUGH ARM on
            # a path within the window
            ftlat = {w: (1 if w in fts else 0) for w in g}
            for m in range(1, 9):
                G = span_min(g, gaps, m)
                S = 0
                for _ in range(20):
                    ry = 3 * (m + 3) + S + 3 - 1
                    Sn = br1_window_count(g, gaps, ftlat, ry + 1) if fts else 0
                    if Sn == S:
                        break
                    S = Sn
                if G >= ry + 1 + ru:
                    full_report.last["usb_other_R"] = ry
                    print("  other lanes: R = %d (USB decided <= %d times per window, S = %d "
                          "disarm cycle(s); G(%d) = %d >= R + 1 + R_u %d)"
                          % (ry, m, S, m, G, ru))
                    Bc = Bn if Bn is not None else k["br1_budget"]
                    cs = ry + k["pending_slack"] + Bc
                    full_report.last["coresident_required"] = cs
                    print("  co-resident spacing for other lanes: R %d + %d + B %d = %d "
                          "(proof_constants coresident_usb %d) %s"
                          % (ry, k["pending_slack"], Bc, cs, k["coresident_usb"],
                             "OK" if cs <= k["coresident_usb"] else "RULE TOO LOW"))
                    if cs > k["coresident_usb"]:
                        fails.append((sched, "coresident_usb"))
                    break
            else:
                print("  other lanes: no m <= 8 meets the span rule")
                fails.append((sched, "other lanes"))
    # the FALLTHROUGH ARMs (ArmFT; agent 1's pe_isa refusals, re-checked on the image)
    print("== FALLTHROUGH ARMs: %d (encoding %s)" % (len(fts), PC.ft_rule(I)))
    cb = certs.get("b'")
    for a in sorted(fts):
        c1, c2 = fts[a]
        probs = []
        if c1 not in g:
            probs.append("no PC+1")
        if c2 not in g:
            probs.append("no PC+2")
        elif g[c2][0]["op"] in (I.OP_SHIFT, I.OP_SHIFTIN) and a not in lifted:
            probs.append("PC+2 w%d is a SHIFT/SHIFTIN (refused: refilled after the flush)" % c2)
        if a in lifted:
            print("  ARM w%d: POS-4 lift -- PC+2 w%d (a USB receive) ready at the edge (edge word "
                  "fetched first and kept; hs_edge_bound)" % (a, c2))
        elif arm_half(g[a][0], I):
            probs.append("HALF with FALLTHROUGH (never combined: PC+2 is not prefetched)")
        lt = cb[0].get(c2) if cb is not None and c2 in g else None
        # the edge path: PC+2 is released at edge + 1 and written back by release + L + 4; if it
        # is an ARM it must be armed before the replying packet can end: its SE0 starts at least
        # one minimum packet after the SOP edge
        if lt is not None and g[c2][0]["op"] == I.OP_ARM:
            armed = 1 + lt + 4
            okp = armed < prem["min_packet"]
            full_report.last.setdefault("arm_margins", []).append(prem["min_packet"] - 1 - armed)
            print("  ARM w%d edge path: PC+2 w%d armed <= edge + %d, the reply's SE0 >= edge + %d %s"
                  % (a, c2, armed, prem["min_packet"], "OK" if okp else "LATE"))
            if not okp:
                probs.append("PC+2 w%d armed late on the edge path" % c2)
        print("  ARM w%d: timeout -> w%d released <= ts + %d, + 1 disarm cycle; edge -> flush, "
              "w%d head valid <= release + %s %s" % (a, c1, _price(g[a][0], I), c2,
                                                    "-" if lt is None else lt,
                                                    "OK" if not probs else "REFUSED: " +
                                                    "; ".join(probs)))
        for pr in probs:
            fails.append(("FT", "w%d %s" % (a, pr)))
    # correction A (Wilson 11-14): an ARM with a timeout (the FALLTHROUGH handshake wait) must not
    # time out before the host's latest legal handshake start (window_end = TRSPIPD1 after our
    # EOP), and its timeout path to TOP's arm_sop must meet the retry-token deadline
    tos = sorted(fts)
    if not tos:
        print("== correction A: no ARM with a timeout in this image (check inactive)")
    for a in sorted(tos):
        ch = chains_into(g, preds, a, I, prem, half_t=half_t)
        offs = [o for kd, o in ch if kd]
        if not offs or any(kd is None for kd, _o in ch):
            print("== correction A: ARM w%d has a timeout but an unanchored chain" % a)
            fails.append(("A", "w%d unanchored" % a))
            continue
        t_lo = min(offs) + _price(g[a][0], I)                 # earliest deadline after our EOP
        t_hi = max(offs) + _price(g[a][0], I)                 # latest
        # Wilson 11-22 ruling (1b): the timeout ends at the PICK -- the first cycle the scheduler
        # names the lane at or after its deadline (the RTL's FT disarm). The deadline still
        # bounds it below (ok1); above, the USB lane's decision bound (PrioRespF / prio_resp:
        # decided within L + 2 of its release, L its certified lateness) bounds the pick
        if cb is None or not cb[0]:
            print("== correction A: ARM w%d -- no USB-lane certificate to bound the timeout pick"
                  % a)
            fails.append(("A", "w%d pick unbounded" % a))
            continue
        pick = max(cb[0].values()) + 2
        ok1 = t_lo >= prem["resp_window"]
        worst = None
        # PC+1: the timeout continuation, from the latest pick
        stack = [(n, t_hi + pick) for n in g[a][1] if n == a + 1]
        seen = set()
        while stack:
            w, acc = stack.pop()
            if (w, acc) in seen:
                continue
            seen.add((w, acc))
            xw = g[w][0]
            if arm_kind(xw, I) == "edge" and w in off:      # TOP's (or a copy's) arm_sop
                nop_gap = min(gaps[n][-1] for n in g[w][1])
                dl = retry_fetch_deadline(0, nop_gap, k, prem)
                t = acc + 4 + xr.get(w, 0)                  # released at acc, on time: + Rr + 2
                worst = (t, dl) if worst is None or t - dl > worst[0] - worst[1] else worst
                continue
            up = upper_gaps(xw, I)
            if up is None:
                continue
            for n in g[w][1]:
                stack.append((n, acc + up))
        ok2 = worst is not None and worst[0] <= worst[1]
        print("== correction A: ARM w%d times out at EOP + %d..%d + pick <= %d (window_end %d) %s; "
              "TOP arm_sop retired <= EOP + %s (next-token deadline %s) %s"
              % (a, t_lo, t_hi, pick, prem["resp_window"], "OK" if ok1 else "EARLY",
                 worst[0] if worst else "-", worst[1] if worst else "-", "OK" if ok2 else "LATE"))
        if not ok1:
            fails.append(("A", "w%d early timeout" % a))
        if not ok2:
            fails.append(("A", "w%d retry path" % a))
    # DEF-16: the v2 receive and window words, priced (fail closed: a word needing a declared
    # premise that has none is refused by name). Silent for an image using none of them.
    v2 = v2_problems(img, decl)
    for r in v2:
        print("== v2 (DEF-16) REFUSED: %s" % r)
        fails.append(("V2", r))
    print("lane_cert: %s" % ("PASS" if not fails else "FAIL: %s" % fails))
    return fails

# ================================================================================================
# DEF-16 (agent 1, 12-06): THE v2 RECEIVE AND WINDOW WORDS, PRICED. Before this an image using
# them was priced as ordinary words. docs/PRICING_CLKREC_CANACK.md is the derivation (sections 1-2
# agent 2, ruled Wilson 12-01; section 5 the window counter, from the RTL); every number below
# names its source. Static: the image's words + the program's DECLARED premises.
#
# DECLARED PREMISES (the `source datasheet` mechanism: a bus / peer number the program states and
# names a source for; host/poset/compile.py, model/premises.py). Passed as `decl`:
#   decl["rx"][lane]  = {"N": longest edge-free run in bits (NRZ only), "asym_ns": the transceiver's
#                        edge-polarity asymmetry (NRZ only), "eps": the bus-vs-chip rate mismatch,
#                        both ends together (Fraction), "source": ("datasheet", part)}
#   decl["can_ack"]   = {"sp": the transmitter's sample point (Fraction of T), "t_loop_ns": per
#                        node, "len_m": bus length, "source": ("datasheet", part)}; eps is
#                        decl["rx"][CAN_LANE]["eps"] (one bus)
#   decl["win"][word] = {"anchor": "A" | "WIN", "accept": (a, b), "early_before": e,
#                        "late_after": l} -- cycles after the anchor's pin edge (A) / WIN's
#                        writeback (WIN): every B edge in [a, b] is accepted, every one in [0, e)
#                        is EARLY, every one at >= l (or none) is LATE
# A word that needs a premise and has none is REFUSED BY NAME (fail closed). A source naming no
# registered, stamp-usable datasheet is recorded "image-only", as compile.py does.
# ================================================================================================
#: the re-anchor guard (rean_cap / the recovered re-anchor's tf_diff: an edge is dropped when the
#: next release is due within one cycle) -- PRICING section 1, 2 cycles
REAN_GUARD = 2
#: a windowed ARM's verdict sets the timestamp to `now` on an armed cycle (>= writeback + 1)
WIN_FIRE_FLOOR = 3
#: CAN's longest run between recessive->dominant edges under stuffing (5 dominant + 5 recessive)
CAN_EDGE_RUN = 10
#: the ACK slot starts <= 11 bits after the last r->d resync (10 in the CRC tail + the delimiter)
CAN_ACK_RUN = 11
#: bus propagation, ns per metre each way (PRICING section 2, [premise] there; ISO 11898-2 media)
CAN_PROP_NS_M = 5
#: the output register between a LEVEL's writeback and its pin (PRICING section 2; MEASURED by
#: test/run_window.py: the WIN after A's LEVEL writes back at A + GAP - 1, i.e. A = wb + 1)
OUT_REG = 1
#: must-fire switches (gate_lane_cert check 28-30): each drops one refusal
REC_DMIN_MUT = False
REC_EPS_MUT = False
CAN_ACK_MUT = False
#: must-fire switch (gate_lane_cert check 29, M_LC_CANACK_OWNER_OFF): the CRC owner rule off --
#: every VPIN 13 branch on CAN_LANE read as CRC15 again (crc_owned_words, 12-07)
CAN_ACK_OWNER_MUT = False
WIN_MUT = False


def _rtl_param(name, path=None):
    """an integer `parameter integer NAME = N` read from src/pe_engine.v (read only), or None"""
    import re
    path = path or os.path.join(os.path.dirname(HERE), "src", "pe_engine.v")
    try:
        txt = open(path, encoding="utf-8").read()
    except OSError:
        return None
    m = re.search(r"parameter\s+integer\s+%s\s*=\s*(\d+)" % re.escape(name), txt)
    return int(m.group(1)) if m else None


def rec_d_min(k=None):
    """the least d whose re-anchor floor reaches D*: below it a recovered lane's spacing drops
    under D* and the certified R (14 / 24) does not cover it (PRICING section 1, 'R does not
    move'): reanFloor d = rean_pipe + d // rean_halving >= D*  <=>  d >= 34 today"""
    k = k or PC.load()
    d = 1
    while PC.rean_floor(d, k) < k["dstar"]:
        d += 1
    return d


def half_window(d, asym_cyc=0):
    """H: the usable half bit around a recovered sample (PRICING section 1): d/2 less the guard,
    the pin sync spread, the d/2 floor at odd d, and the edge-polarity asymmetry (NRZ only)"""
    return (Fraction(d, 2) - REAN_GUARD - (SYNC_MAX - SYNC_MIN) - Fraction(d % 2, 2)
            - Fraction(asym_cyc))


def ns_to_cycles(ns):
    return Fraction(ns) * clock.hz() / 10 ** 9


def rec_eps_max(d, n_bits, asym_ns):
    """NRZ recovered receive, every edge re-anchors: N d eps <= H  ->  eps_max = H / (N d)"""
    return half_window(d, ns_to_cycles(asym_ns)) / (n_bits * d)


def can_sjw(d):
    """the SJW the chip clamps a CAN re-anchor to, read off the RTL's clamp line (pe_engine.v
    `r_sjw`), so the certificate prices what the silicon does, never more. RULED d/4 (Wilson 12-01):
    `r_sjw = {1'b0, r_half[TS_W-1:1]}` with r_half = floor(d/2) -> d // 4 (12-06 fix). The old form
    `r_sjw = CAN_SJW` (a fixed 15 cycles) prices min(d // 4, CAN_SJW). None when neither form is found."""
    import re
    with open(os.path.join(os.path.dirname(HERE), "src", "pe_engine.v"), encoding="utf-8") as fh:
        src = fh.read()
    m = re.search(r"wire\s*\[TS_W-1:0\]\s*r_sjw\s*=\s*([^;]+);", src)
    if m is None:
        return None
    rhs = re.sub(r"\s+", "", m.group(1))
    if rhs == "{1'b0,r_half[TS_W-1:1]}":
        return d // 4
    if rhs == "CAN_SJW":
        rtl = _rtl_param("CAN_SJW")
        return None if rtl is None else min(d // 4, rtl)
    return None


def can_eps_max(d, sjw):
    """CAN mode: r->d edges only (no asymmetry), <= 10 bits apart: eps_max = min(SJW, H) / (10 d)"""
    return min(Fraction(sjw), half_window(d, 0)) / (CAN_EDGE_RUN * d)


def can_ack_terms(d, eps, L, sp, t_loop_ns, len_m, off=None):
    """form A (Wilson 12-01): the ACK LEVEL released `off` after our slot estimate (off >= e:
    never early anywhere), its pin by release + L + OUT_REG, the round trip back to the
    transmitter, all before its sample point sp T:  off + e + L + 1 + rt <= sp T, which is the
    ruled 2e + L + 1 + rt <= sp T at off = e. e = sync spread + 11 d eps; rt = 2 t_loop +
    2 * 5 ns/m * length, in cycles (exact). -> (e, rt, need, have)"""
    e = (SYNC_MAX - SYNC_MIN) + CAN_ACK_RUN * d * Fraction(eps)
    rt = ns_to_cycles(2 * Fraction(t_loop_ns) + 2 * CAN_PROP_NS_M * Fraction(len_m))
    off = e if off is None else Fraction(off)
    return e, rt, off + e + L + OUT_REG + rt, Fraction(sp) * d


def can_ack_max_len(d, eps, L, sp, t_loop_ns, off=None):
    """the longest whole-metre bus form A certifies, or -1"""
    e, rt0, need0, have = can_ack_terms(d, eps, L, sp, t_loop_ns, 0, off)
    per_m = ns_to_cycles(2 * CAN_PROP_NS_M)
    return math.floor((have - need0) / per_m) if have >= need0 else -1


def _src_note(src):
    """the premise ID a declared source resolves to (stamp-usable), else 'image-only'"""
    if not (isinstance(src, tuple) and len(src) == 2 and src[0] == "datasheet" and src[1]):
        return None
    import premises as PM      # a broken registry raises here, never hidden (gate_except)
    pid = PM.datasheet_part(src[1])
    if pid is not None and PM.stamp_usable(pid)[0]:
        return "premise %s" % pid
    return "image-only (no registered source for datasheet %r)" % src[1]


def _usb_live(I, progs):
    return I.USB_LANE in progs and any(is_rec_rx(x, I) for x in progs[I.USB_LANE][1])


def lane_R(I, lane, progs, k=None):
    """the writeback bound of a non-USB lane's on-time word: release + R, R = R_base alone,
    usb_other_R with a USB program co-resident (PRICING section 2's L)"""
    k = k or PC.load()
    return k["usb_other_R"] if _usb_live(I, progs) and lane != I.USB_LANE else k["R_base"]


def rec_problems(img, decl=None, k=None):
    """[refusal] for the recovered receive (REC_LANES) and CAN mode (CAN_LANE), with the numbers
    priced per word into `rec_problems.last` [(lane, word, kind, d, eps_max, eps)]."""
    I = _isa()
    k = k or PC.load()
    decl = decl or {}
    out, rows = [], []
    dmin = rec_d_min(k)
    for lane in range(I.N_LANES):
        if lane == I.USB_LANE:
            continue
        g = lane_graph(img, lane, I)
        for w in sorted(g):
            x = g[w][0]
            if not is_rec_rx(x, I):
                continue
            d = _price(x, I)
            can = is_can_rx(x, I)
            kind = "CAN" if can else "NRZ"
            if d < dmin and not REC_DMIN_MUT:
                out.append("word %d (lane %d): recovered receive at d = %d < %d -- its re-anchor "
                           "floor %d is below D* %d, so the certified R does not cover the lane; "
                           "refused until R is re-certified at this d (PRICING section 1)"
                           % (w, lane, d, dmin, PC.rean_floor(d, k), k["dstar"]))
            p = (decl.get("rx") or {}).get(lane)
            if p is None or p.get("eps") is None:
                out.append("word %d (lane %d): %s receive with no declared bus premise (eps%s) -- "
                           "its tolerance cannot be certified" % (w, lane, kind,
                                                                  "" if can else ", N, asym"))
                continue
            eps = Fraction(p["eps"])
            if can:
                sjw = can_sjw(d)
                if sjw is None:
                    out.append("word %d (lane %d): CAN mode, the RTL's SJW unreadable" % (w, lane))
                    continue
                emax = can_eps_max(d, sjw)
            else:
                if p.get("N") is None or p.get("asym_ns") is None:
                    out.append("word %d (lane %d): NRZ receive with no declared N / asym" % (w, lane))
                    continue
                emax = rec_eps_max(d, int(p["N"]), p["asym_ns"])
            rows.append((lane, w, kind, d, emax, eps))
            if emax <= 0:
                out.append("word %d (lane %d): %s receive at d = %d has no usable half bit (H <= 0)"
                           % (w, lane, kind, d))
            elif eps > emax and not REC_EPS_MUT:
                out.append("word %d (lane %d): %s receive declares eps %.3f %% > eps_max %.3f %% "
                           "at d = %d%s" % (w, lane, kind, 100 * float(eps), 100 * float(emax), d,
                                            " (SJW %d)" % can_sjw(d) if can else
                                            " (N %d)" % int(p["N"])))
    rec_problems.last = rows
    return out


def crc_owned_words(g, I):
    """THE OWNER RULE (Nathan 12-07): the words of lane graph `g` that run ONLY after one of the
    lane's own CRC STARTs. The RTL reads VPIN 13 as `crc_mine ? crc_ok : (CAN lane ? can_crc_ok :
    usb_crc_ok)`, `crc_mine = crc_own_v & (cur == crc_own)`, and a START sets crc_own_v / crc_own
    to its lane until reset. So a VPIN 13 branch at such a word reads the CRC unit's verdict, not
    CAN's CRC15 (pe_isa.crc_problems refuses a CAN-mode receive on a CAN_LANE owner, so the
    two never share a lane). A word reachable from the lane's base WITHOUT passing a START is not
    owned: there VPIN 13 is still CRC15, and the ACK check applies (fail closed). Words no path
    reaches at all are not owned either."""
    op = getattr(I, "OP_CRC", None)
    if op is None or not g:
        return set()
    starts = {w for w in g if g[w][0]["op"] == op and g[w][0]["mod"] == I.CRC_START}
    if not starts:
        return set()

    def reach(seeds, avoid):
        seen, todo = set(), [s for s in seeds if s not in avoid]
        while todo:
            w = todo.pop()
            if w in seen or w not in g:
                continue
            seen.add(w)
            todo.extend(s for s in g[w][1] if s not in avoid and s not in seen)
        return seen

    pre = reach([min(g)], starts)                 # runs with VPIN 13 still CAN's on some path
    post = reach([s for st in starts for s in g[st][1]], set())
    return post - pre


def can_ack_problems(img, decl=None, k=None):
    """[refusal] for the CAN ACK reflex (PRICING section 2, form A). An ACK is a BRANCH_BIT on
    VPIN 13 (CRC15_OK on CAN_LANE); its taken target is the ACK LEVEL (dominant, 0). Checked:
    the shape rule (the branch directly after the CAN receive; 1.5 T >= 2 D*), never early
    (the LEVEL's release W - ceil(d/2) after the slot estimate is >= e), and the deadline
    off + e + L + 1 + rt <= sp T. `can_ack_problems.last` keeps the numbers."""
    I = _isa()
    k = k or PC.load()
    decl = decl or {}
    out = []
    can_ack_problems.last = []
    can_ack_problems.crc_unit = []
    lane = getattr(I, "CAN_LANE", None)
    if lane is None:
        return out
    progs = I.lane_programs(img)
    g = lane_graph(img, lane, I)
    preds = {w: [p for p in g if w in g[p][1]] for w in g}
    owned = crc_owned_words(g, I)
    can_ack_problems.crc_unit = sorted(owned)
    for w in sorted(g):
        x = g[w][0]
        if not (x["op"] == I.OP_BRANCH_BIT and x["pin"] == I.VPIN_CRC_OK):
            continue
        if w in owned and not CAN_ACK_OWNER_MUT:
            continue                              # the CRC unit's verdict, not CRC15 (crc_owned_words)
        rx = [p for p in preds[w] if is_can_rx(g[p][0], I)]
        if not rx or len(rx) != len(preds[w]):
            out.append("word %d: CRC15_OK branch not directly after the CAN receive (the shape "
                       "rule, PRICING section 2)" % w)
            continue
        d = _price(g[rx[0]][0], I)
        if 3 * d // 2 < 2 * k["dstar"]:
            out.append("word %d: 1.5 T = %d < 2 D* = %d -- BRANCH_BIT and the ACK LEVEL do not "
                       "fit before the slot" % (w, 3 * d // 2, 2 * k["dstar"]))
        tgt = I.branch_target(x)
        if tgt not in g or g[tgt][0]["op"] != I.OP_LEVEL or g[tgt][0]["level"] != 0:
            out.append("word %d: the CRC15_OK branch's target w%s is not a dominant LEVEL (the ACK)"
                       % (w, tgt))
            continue
        a = (decl.get("can_ack") or {})
        r = (decl.get("rx") or {}).get(lane) or {}
        if a.get("sp") is None or a.get("t_loop_ns") is None or a.get("len_m") is None \
                or r.get("eps") is None:
            out.append("word %d: CAN ACK with no declared bus premise (sp, t_loop, length, eps)" % w)
            continue
        L = lane_R(I, lane, progs, k)
        off = _price(x, I) - (d - d // 2)         # W - ceil(d/2): release past the slot estimate
        e, rt, need, have = can_ack_terms(d, r["eps"], L, a["sp"], a["t_loop_ns"], a["len_m"], off)
        mx = can_ack_max_len(d, r["eps"], L, a["sp"], a["t_loop_ns"], off)
        can_ack_problems.last.append({"word": w, "d": d, "L": L, "e": e, "off": off, "rt": rt,
                                      "need": need, "have": have, "max_len": mx,
                                      "source": _src_note(a.get("source"))})
        if CAN_ACK_MUT:
            continue
        if off < e:
            out.append("word %d: ACK released %s after the slot estimate < e = %.2f -- it could "
                       "drive before the slot (form A: never early)" % (w, off, float(e)))
        if need > have:
            out.append("word %d: CAN ACK misses form A: off %s + e %.2f + L %d + 1 + rt %.2f = "
                       "%.2f > sp T %.2f (bus %s m; form A certifies <= %d m)"
                       % (w, off, float(e), L, float(rt), float(need), float(have),
                          a["len_m"], mx))
    return out


def win_verdict_bounds(P, lo, hi, gap, R, n_disp, dspc=3):
    """THE WINDOW COUNTER'S VERDICT, in cycles x after WIN's writeback t_W at which B's edge lands
    on its pin (docs/PRICING_CLKREC_CANACK.md section 5; RTL lines there). P the prescale, lo / hi
    in ticks, `gap` the windowed ARM's release after WIN's release, R the lane's writeback bound,
    `n_disp` the dispatches from WIN to the ARM (1 or 2), `dspc` the cycles per dispatch.
      count(c) in {floor(m/P), ceil(m/P)}, m = c - t_W - 1        (shared free-running prescaler)
      seen at c = x + 1 .. x + 2                                   (the pin synchroniser)
      blind B = t_A - t_W in [Bmin, Bmax] = [max(gap + 2 - R, dspc n_disp), gap + R - 2]
    -> {accept: (lo_x, hi_x), early: hi_x of [0, .], late: lo_x, late_fire: (min, max),
        ok: armed before the window can close, blind_ok: the blind interval ends before lo}"""
    Bmin = max(gap + 2 - R, dspc * n_disp)
    Bmax = gap + R - 2
    return {"Bmin": Bmin, "Bmax": Bmax,
            "accept": (max(lo * P, Bmax), (hi - 1) * P - 1),
            "early": max((lo - 1) * P - 1, Bmin - 2),
            "late": hi * P,
            "late_fire": (max(Bmin + 1, (hi - 1) * P + 2), max(Bmax + 1, hi * P + 1)),
            "ok": Bmax <= (hi - 1) * P,
            "blind_ok": Bmax <= (lo - 1) * P + 1}


def win_problems(img, decl=None, k=None):
    """[refusal] for every windowed ARM: priced by win_verdict_bounds, the declared window checked
    against what the certificate may state. `win_problems.last` {word: the stated bounds}."""
    I = _isa()
    k = k or PC.load()
    decl = decl or {}
    out = []
    win_problems.last = {}
    if not hasattr(I, "OP_WIN"):
        return out
    progs = I.lane_programs(img)
    for lane in range(I.N_LANES):
        g = lane_graph(img, lane, I)
        preds = {w: [p for p in g if w in g[p][1]] for w in g}
        for w in sorted(g):
            x = g[w][0]
            if not arm_win(x, I):
                continue
            # WIN, ARM  or  WIN, A's LEVEL, ARM (pe_isa.arm_problems' placements)
            pw = preds[w]
            mid = None
            if len(pw) == 1 and g[pw[0]][0]["op"] == I.OP_LEVEL:
                mid = pw[0]
                pw = preds[mid]
            if len(pw) != 1 or g[pw[0]][0]["op"] != I.OP_WIN:
                out.append("word %d (lane %d): windowed ARM not reached only from its WIN" % (w, lane))
                continue
            wn = pw[0]
            xw = g[wn][0]
            if lane == I.USB_LANE and _usb_live(I, progs):
                out.append("word %d: windowed ARM on a live USB lane -- its writeback bound is "
                           "the USB certificate's per-word lateness, not priced here (refused)" % w)
                continue
            if x["pin"] >= I.N_UIO:
                out.append("word %d (lane %d): windowed ARM on pin %d -- not a uio input, B is "
                           "never seen (pin_rise / pin_in tie the uo_out bank low)"
                           % (w, lane, x["pin"]))
                continue
            P = I.WIN_PRESCALE[xw["mod"] & 3]
            lo, hi = I.win_lo(xw), x["delay"]
            R = lane_R(I, lane, progs, k)
            dW = _price(xw, I)
            gap = dW + (_price(g[mid][0], I) if mid is not None else 0)
            b = win_verdict_bounds(P, lo, hi, gap, R, 2 if mid is not None else 1,
                                   k["dispatch_cycles"])
            # the anchor A: the LEVEL between WIN and the ARM, else the LEVEL just before WIN
            p = (decl.get("win") or {}).get(w)
            anchor = (p or {}).get("anchor", "A")
            if anchor == "WIN":
                dmin = dmax = 0
            else:
                if mid is not None:
                    oA = dW
                else:
                    pa = preds[wn]
                    if len(pa) != 1 or g[pa[0]][0]["op"] != I.OP_LEVEL:
                        out.append("word %d (lane %d): window anchored on A, but no LEVEL beside "
                                   "its WIN" % (w, lane))
                        continue
                    oA = -_price(g[pa[0]][0], I)
                # A's pin - t_W: (T_W + oA + [2, R] + OUT_REG) - (T_W + [2, R]), in lane order
                dmin, dmax = oA + 2 + OUT_REG - R, oA + R + OUT_REG - 2
                if oA > 0:
                    dmin = max(dmin, k["dispatch_cycles"] + OUT_REG)
                else:
                    dmax = min(dmax, -k["dispatch_cycles"] + OUT_REG)
            st = {"lane": lane, "P": P, "lo": lo, "hi": hi, "R": R, "anchor": anchor,
                  "blind": (b["Bmin"], b["Bmax"]),
                  "accept": (b["accept"][0] - dmin, b["accept"][1] - dmax),
                  "early": (max(0, -dmin), b["early"] - dmax),
                  "late": b["late"] - dmin,
                  "late_fire": (b["late_fire"][0] - dmax, b["late_fire"][1] - dmin),
                  "ok": b["ok"], "blind_ok": b["blind_ok"]}
            win_problems.last[w] = st
            if WIN_MUT:
                continue
            if not b["ok"]:
                out.append("word %d (lane %d): windowed ARM armed as late as WIN + %d, after the "
                           "window can close (hi at WIN + %d): an edge in the blind interval "
                           "would read LATE" % (w, lane, b["Bmax"], (hi - 1) * P))
            if p is None or p.get("accept") is None:
                out.append("word %d (lane %d): windowed ARM with no declared window" % (w, lane))
                continue
            a0, a1 = p["accept"]
            if not (st["accept"][0] <= a0 and a1 <= st["accept"][1]):
                out.append("word %d (lane %d): declared accept [%d, %d] not inside the window's "
                           "certain hits [%d, %d] (prescale x%d, lo %d, hi %d, R %d, blind <= %d)"
                           % (w, lane, a0, a1, st["accept"][0], st["accept"][1], P, lo, hi, R,
                              b["Bmax"]))
            e = p.get("early_before")
            if e and not (st["early"][0] == 0 and e - 1 <= st["early"][1]):
                out.append("word %d (lane %d): declared EARLY for [0, %d) but only [%d, %d] is "
                           "certainly EARLY%s" % (w, lane, e, st["early"][0], st["early"][1],
                                                   " (edges before WIN's writeback are unseen)"
                                                   if st["early"][0] else ""))
            l_ = p.get("late_after")
            if l_ is not None and l_ < st["late"]:
                out.append("word %d (lane %d): declared LATE from %d but only from %d is "
                           "certainly LATE" % (w, lane, l_, st["late"]))
    return out


#: must-fire switch (POS-1): the window counter's edge floor not applied (a plain windowed ARM's
#: successor priced from the early fire's floor, as before 12-10)
WIN_FLOOR_MUT = False


def win_edge_floors(img, lane, k=None):
    """{ARM word: cycles} -- POS-1 (12-10): THE COUNTER'S FLOOR on a PLAIN windowed ARM's release
    gap. A plain windowed ARM continues only on its edge path (a fire, early or late, takes the
    timeout path: the lane halts), and the edge is a HIT only once the count reaches lo
    (pe_engine.v arm_hit = arm_raw & ~win_early & ~win_late). The count at cycle c is at most
    ceil((c - t_W - 1) / P), so a hit needs c >= t_W + (lo - 1) P + 2; the ARM is released by
    its arming, at most t_W + Bmax (win_verdict_bounds' blind interval). So the successor's
    release gap is at least (lo - 1) P + 2 - Bmax -- the chip's guarantee, not a peer premise.
    A FALLTHROUGH windowed ARM gets none: an early fire releases PC+1 from the arming on."""
    I = _isa()
    k = k or PC.load()
    out = {}
    if WIN_FLOOR_MUT or not hasattr(I, "OP_WIN"):
        return out
    progs = I.lane_programs(img)
    g = lane_graph(img, lane, I)
    preds = {w: [p for p in g if w in g[p][1]] for w in g}
    for w in sorted(g):
        x = g[w][0]
        if not arm_win(x, I) or PC.arm_is_ft(x, I):
            continue
        pw, mid = preds[w], None
        if len(pw) == 1 and g[pw[0]][0]["op"] == I.OP_LEVEL:
            mid = pw[0]
            pw = preds[mid]
        if len(pw) != 1 or g[pw[0]][0]["op"] != I.OP_WIN:
            continue                      # win_problems refuses it; no floor
        xw = g[pw[0]][0]
        P = I.WIN_PRESCALE[xw["mod"] & 3]
        lo, hi = I.win_lo(xw), x["delay"]
        gap = _price(xw, I) + (_price(g[mid][0], I) if mid is not None else 0)
        b = win_verdict_bounds(P, lo, hi, gap, lane_R(I, lane, progs, k),
                               2 if mid is not None else 1, k["dispatch_cycles"])
        f = (lo - 1) * P + 2 - b["Bmax"]
        if lo > 0 and f > 0:
            out[w] = f
    return out


def v2_problems(img, decl=None):
    """every DEF-16 refusal for the image: recovered / CAN receive, CAN ACK, windowed ARMs"""
    return rec_problems(img, decl) + can_ack_problems(img, decl) + win_problems(img, decl)


def report(img, name="image"):
    I = _isa()
    k = PC.load()
    prem = premises(k)
    u = I.USB_LANE
    print("lane_cert: %s  (clock %d Hz, LS bit %d)" % (name, clock.hz(), prem["bit"]))
    print("  premises: arm floor %d, arm_j %d (TLEOPR %d ns - sync skew), TIPD fast %d, "
          "deadline next-SOP %d, TRSPIPD1 %d, rean floor %d"
          % (prem["arm_floor"], prem["arm_j"], USB_TLEOPR_NS, prem["tipd_fast"],
             prem["deadline_sop"], prem["trspipd1"], prem["rean_floor"]))
    g, preds, gaps = build(img, u, prem, I)
    results = {}
    for sched, S, tail in (("b'", 0, 2), ("shipped", None, 0)):
        cert = certificate(g, preds, gaps, k, 0, tail)
        if cert is None:
            print("  [%s] USB certificate: DIVERGENT (no fixpoint)" % sched)
            results[sched] = None
            continue
        lat, Z, Rr = cert
        late = {w: v for w, v in lat.items() if v}
        print("  [%s] USB certificate: max Z %d, max Rr %d; late words %d: %s"
              % (sched, max(Z.values()), max(Rr.values()), len(late),
                 ", ".join("w%d+%d" % kv for kv in sorted(late.items())[:12])))
        results[sched] = cert
    return g, preds, gaps, results, prem


if __name__ == "__main__":
    # optional: a directory holding the image module (usbdev.py) to certify, first on the path
    if len(sys.argv) > 1:
        sys.path.insert(0, sys.argv[1])
    import usbdev as V
    print("  image module:", V.__file__)
    full_report(V.image(), "usbdev")
