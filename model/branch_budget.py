"""branch_budget -- the branch-1 budget B of an image, CERTIFIED per image (Wilson 11-14, option 1).

B bounds the port cycles the lanes' urgent (branch-1) refills can take from another lane's refill
in any window of 23 + B cycles; every head-valid theorem takes it as `hB`. Under (b'), a branch-1
refill goes only to a released lane with an empty head -- a LATE word -- and a lane takes at most
one per late word (Br1Once.br1_once / br1_count). This evaluates, per image, a joint fixpoint of
three proved bounds:
  * each lane's per-word lateness L: GapRun.head_late_gap's certificate (lane_cert.certificate),
    with response Rr = L + R_lane;
  * each lane's response R_lane: RespWinN.wb_bound_win_n -- K = 3M + S + 3, R = K - 1, M the other
    lanes' decisions in a K-window (a lane with min span G(m) >= K + 1 + its worst response is
    decided at most m times; lane_cert's other-lanes rule), S the idle no-decision cycles: (b')
    removes the stalls, not the FALLTHROUGH disarms (ArmFT.disarm_noDec), so S = the other
    lanes' disarms in the window (_disarm_S, Wilson 11-18);
  * B = l_refill x (late words per 23 + B window, summed over lanes: lane_cert.br1_window_count).
The USB lane (an image using the USB receive) keeps its priority response and its own premises:
its figures come from lane_cert.full_report.
No fixpoint (B or R growing without bound) -> "no finite B": the image is A2-UNCERTIFIED with
that reason, not refused. Static, seconds.
"""
from __future__ import annotations

import contextlib
import io
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(os.path.dirname(HERE), "test")]
import lane_cert as LC  # noqa: E402
import proof_constants as PC  # noqa: E402

LIMIT = 400          # B or a response this large: no fixpoint

#: THE GUARANTEED SLOT (Wilson 11-16: one requester, one buffer, 1b at depth 2 and F1's PC+2).
#: None = off (the record; nothing moves). An int = the buffer depth: every ARM's next words are
#: fetched while the ARM is the head, through a reserved slot, so they are READY at release
#: (lane_cert.certificate's `ready`) -- a plain ARM's successors to that depth (not the two-pin
#: LEVEL ARM, which P1b excludes), a FALLTHROUGH ARM's PC+1 and PC+2. The cost: each ARM's
#: fetch takes the port from the other lanes' refills, charged in B (l_refill per fetch, per
#: 23 + B window, summed over lanes) -- the term both schemes read. [assumed: the bound's Lean
#: brick is owed; this is the certificate side, labelled]
SLOT = None
#: a2/dstar (Nate's ruling (b), 12-24): the slot's port CHARGE, independent of SLOT's readiness
#: credit. True = the record: every ARM capture's slot fetches are charged to the other lanes
#: (and to the USB lane, K6SlotCharge.hB_of_counts). False = the must-fire M_LC_SLOT_CHARGE_OFF
#: (the slot-less B, short on every image with an ARM beside another lane).
CHARGE_SLOT = True
#: counterfactual switch (a2/dstar dry run only, never the record): count each CHARGING lane's
#: slot fetches in its own window 23 + BV[z] + SB[z] -- the pre-12-24 formula -- instead of the
#: victim's 23 + B. hB (and K6SlotCharge.hB_of_counts's hNS) bound fetches inside the VICTIM's
#: window, so this can undercount wherever the charger's window is the shorter one.
SLOT_CHARGER_WINDOW = False
#: fetches charged per ARM: None = proof_constants.slot_fetches_per_arm (Buf.lean, always two,
#: Wilson 11-16); an int overrides it for a counterfactual
SLOT_PER_ARM = None
#: counterfactual switch: charge a lane's own ARM fetches to its own B too (the image-wide B).
#: Off = the proofs' shape: Port.charge counts only refills for lanes OTHER than y, and every hB
#: is per y, so the slot's term is per victim lane
SLOT_SELF = False


#: must-fire switch (gate_lane_cert M_LC_SLOT_SPACING_OFF): PC+2 marked ready without
#: p1b2_margin_plain_scan's premise d >= p1b2_plain_min_d
SLOT_SPACING_MUT = False


#: must-fire switch (gate_lane_cert M_LC_SLOT_TIMEOUT_OFF): a FALLTHROUGH ARM's timeout word
#: marked ready without p1b2_margin_timeout_scan's premise T >= FILL + L
SLOT_TIMEOUT_MUT = False
#: must-fire switch (gate_lane_cert M_LC_FT_TMO_NSWAP): the S3 split off (Wilson 11-25) -- PC+1
#: of an FT ARM past the primed prefix put under ft_timeout (whose hq2 / hold2 can fail there)
FT_TMO_NSWAP_MUT = False
#: must-fire switch (gate_lane_cert M_LC_FT_TMO_RR): ft_timeout_rr's room (rr_room) not checked
FT_TMO_RR_MUT = False
#: ft_timeout_rr's room (Wilson 11-29): T >= Rr + RR_ROOM + B. K6Resp.ft_window_margin: from the
#: cycle after the ARM's writeback the deadline is >= T - Rr - 2 away (the rebase bit, the window
#: one past the writeback; the writeback within Rr of the release, K6Resp.wb_bound_relA);
#: K6Ready.pc1_readyT6 needs 23 + B < d, so T - Rr - 2 >= 24 + B
RR_ROOM = 26


#: must-fire switch (gate_lane_cert M_LC_SLOT_BRANCH_OFF): a branch PC+1's taken target marked
#: ready at depth 2 (no theorem: the buffer fetches PC+2 only, Buf.p1b2_*)
SLOT_BRANCH_MUT = False
#: must-fire switch (gate_lane_cert M_LC_SLOT_PC3_OFF): a FALLTHROUGH ARM at PC+1 gives ARM A
#: its PC+3 (ARM A fetches two words: no theorem)
SLOT_PC3_MUT = False
#: must-fire switch (gate_lane_cert M_LC_SLOT_BRPC1_OFF): PC+2 marked ready behind a no-prefetch
#: (branch) PC+1 -- the requester never fetches while one is held (BufEng.SReqB; Wilson 11-19)
SLOT_BRPC1_MUT = False


#: must-fire switch (POS-1 item 2): the branch-1 budget counts the victim's OWN late words again
#: (image-wide, as before 12-10) -- sound but not what hB needs; per victim is BV[y]
BR1_SELF_MUT = False
#: must-fire switch (gate_lane_cert check 26): the three FT premise refusals off
FT_PREM_MUT = False
#: 12-06 (K6 run of record, slot_on_composition_k6; Nathan's go): the renaming premises RETIRED
#: with option 2. No run theorem the certificate cites (RUN_THM, all on K6 or engine-free
#: trajectories lifted by K6Rdy) takes them -- gate_lane_cert check 26 asserts it both ways.
#:   hsrn  -- the requester picking an armed no-swap lane is K6's own edge-first window, placed in
#:            the spec engine (K6Ord shapes A / B, K6Arm), not a renamed BufEng head;
#:   hsurv -- the timeout-surviving PC+1 fetch lands in K6's step (k5_timeout_survive proved:
#:            K6Ord.surv_of_ord derives Ok6.surv).
#:   hnpf  -- (12-07, item 6) a no-prefetch edge word: on K6's placement the edge word waits in
#:            the spare behind an EMPTY head, so wantFetch refills regardless of npf. MEASURED on
#:            the RTL: check 26's planted hnpf image (FT ARM w3, PC+2 op 8) traced on tb_arm2
#:            (+K6COLS, a1/pitarea RTL) at 15 edge phases, every trace replayed against the K6
#:            model (replay_k6) GREEN on every row -- 15 edges, 209 timeouts, 225 fetches blocked
#:            behind the npf word, 0 asserts (record: docs/S6_K6_REPOINT_MAP.md, "hnpf measured").
FT_PREM_RETIRED = frozenset({"hnpf", "hsrn", "hsurv"})
#: must-fire switch (gate_lane_cert check 26): the retirement undone (every refusal enforced)
FT_RETIRE_MUT = False


def ft_premise_rows(graphs, I, k=None, lat=None):
    """[{lane, arm, off, cw, T, edge_op, hnpf, hsrn, hsurv}] for every FALLTHROUGH ARM (Wilson
    11-24, option 3 ENFORCED): the renaming's premises the model keeps (SwapRen.sim_step /
    SwapRenK.simK_step / RtlRun.simT_step), each checked here by a SOUND static condition --
    an image that could reach the excluded case is refused, never the other way round.

    (a) hnpf -- sim_step's P3: an armed no-swap lane's BufEng head (its edge word, PC+2) is not a
        no-prefetch word. A word's npf flag is its opcode's (BRANCH_OPS: the refill stops behind
        a branch, BufEng.wantFetch / NpfB), and the edge word of an FT ARM is exactly its PC+2
        (lane_cert.ft_paths), so PC+2's op outside BRANCH_OPS makes hnpf hold for every arming of
        it. Over-approximates: refused whatever the swap decision.
    (b) hsrn -- sim_step's P2: the requester never picks a renamed (armed no-swap) lane. A lane is
        renamed only at a no-swap writeback (nw = ft_k6, ArmA.lemma_a_tag's hnwk). At offset 0
        the spare holds the primed PC+1 (priming loads head + spare, agent 1 11-24), so ft_k6
        fails, the writeback swaps, the lane is never renamed: hsrn holds vacuously. Beyond the
        primed prefix (offset >= slot_depth) the edge word is the ARM's first slot fetch, raised
        at the ARM's capture (Slot.RaiseAtCapture) and issued at once at a free port
        (ContendB.slot_wait_fcfs_two, port wait 0), before the ARM's writeback (the dispatch
        takes DISPATCH_CYCLES after the capture: FlushKeep.ft_edge_margin_scan's c + D <= wb),
        so no slot request of the lane follows its no-swap writeback. Refused: offset 1 (the
        order after priming unproved, cov_probe4 measured only) and any arming with a port wait
        (slot_wait > 0: the request could slip past the writeback, 3b's refill-then-request).
    (c) hsurv -- simK_step's K5 premise: no timeout flush meets its kept word (PC+1) in flight.
        OrderT.ft_timeout_captured_T: with a + W1 + W2 + 8 <= T (the free-port fill
        P1B2_FILL_SCAN from the ARM's capture plus both slot waits), PC+1 is captured unkilled
        strictly before the deadline, so no PC+1 refill is in flight at the timeout. Checked as
        T >= P1B2_FILL_SCAN + 2 * slot_wait + L (L the ARM's certified lateness, the capture's
        offset from its release: Buf.p1b2_margin_timeout_scan's form, both windows charged);
        an ARM with no timeout (delay 0) never times out. Refused where the room is not
        guaranteed. `lat` None: (c) not evaluated (None)."""
    k = k or PC.load()
    rows = []
    for l, gg in sorted(graphs.items()):
        g = gg[0]
        if not g:
            continue
        cw = slot_wait(graphs, I, l, k)
        for a, (c1, c2) in sorted(LC.ft_paths(g, I).items()):
            off = a - min(g)
            op = g[c2][0]["op"] if c2 in g else None
            T = ft_timeout_room(g[a][0], I)
            hsurv = None
            if lat is not None:
                L = lat.get(l, {}).get(a, 0)
                hsurv = T == 0 or T >= k["p1b2_fill_scan"] + 2 * cw + L
            rows.append({"lane": l, "arm": a, "off": off, "cw": cw, "T": T, "edge_op": op,
                         "hnpf": op not in I.BRANCH_OPS,
                         "hsrn": off == 0 or (off >= k["slot_depth"] and cw == 0),
                         "hsurv": hsurv})
    return rows


#: must-fire switch (gate_lane_cert M_LC_FT_NEST_OFF): the nested-FT-ARM refusal off
FT_NEST_MUT = False


def ft_nested(g, I):
    """[(outer, inner)]: an FT ARM at another FT ARM's PC+1 or PC+2 (lane_cert.ft_paths). Agent 1
    11-24 (pe_engine.v f04d66b): such an inner FT ARM is not raised (cap_isarm, 3251: the lane's
    FT ARM still owes words), yet ft_k6 (3263) applies to it -- its no-swap may leave an untagged
    PC+1 in the spare behind the empty head (duplicated PC+1, SLOTORD) and an untagged PC+2 past
    the K6 drop (FTTMO). pe_isa's arm_lane_problems does not refuse the placement."""
    fts = LC.ft_paths(g, I)
    return [(a, b) for a in sorted(fts) for b in (a + 1, a + 2) if b in fts]


def ft_nest_reason(graphs, I):
    """the certificate's refusal for the first nested FT ARM (None if none)"""
    if FT_NEST_MUT:
        return None
    for l, gg in sorted(graphs.items()):
        g = gg[0]
        if not g:
            continue
        for a, b in ft_nested(g, I):
            return ("lane %d FT ARM w%d at FT ARM w%d's PC+%d: a nested FT ARM -- the RTL does not "
                    "raise it and mishandles its no-swap (agent 1 11-24: duplicated PC+1, SLOTORD; "
                    "untagged PC+2 past the K6 drop, FTTMO); the spec engine's same-cycle premise "
                    "siss holds only for a raised FT ARM (K6Wf.Ok6), so the image is refused until "
                    "the nesting is refused at load or fixed (lane-cert check 27)"
                    % (l, b, a, b - a))
    return None


def ft_premise_reason(rows, which):
    """the certificate's refusal for the first row failing `which` (None if none)"""
    if FT_PREM_MUT:
        return None
    if which in FT_PREM_RETIRED and not FT_RETIRE_MUT:
        return None
    for r in rows:
        if r[which] is False:
            what = {"hnpf": "its edge word (PC+2) is a no-prefetch word (op %s): the renaming's "
                            "hnpf premise (SwapRen.sim_step P3) can fail" % r["edge_op"],
                    "hsrn": "the edge word's slot request may issue after the no-swap writeback "
                            "(offset %d, port wait %d): the renaming's hsrn premise "
                            "(SwapRen.sim_step P2, ruling 3b) can fail" % (r["off"], r["cw"]),
                    "hsurv": "the timeout's room T %d < FILL + 2 * wait %d + L: a PC+1 refill may "
                             "be in flight at the timeout, the K5 premise hsurv "
                             "(SwapRenK.simK_step) can fail" % (r["T"], r["cw"])}[which]
            return ("lane %d FT ARM w%d: %s -- contract premise %s, enforced per image (lane-cert "
                    "check 26; retired with option 2, K6's placement in the spec engine)"
                    % (r["lane"], r["arm"], what, which))
    return None


def ft_timeout_room(x, I):
    """the cycles from a FALLTHROUGH ARM's release to its timeout path's release at the EARLIEST:
    its delay for a timed ARM; for a WINDOWED one (POS-1, 12-10) the window's fire, which an
    early edge brings from the arming on -- lane_cert.WIN_FIRE_FLOOR after the release -- so
    its delay field (hi, in window ticks) is no timeout room at all"""
    if x["op"] == I.OP_ARM and x.get("count", 0) & getattr(I, "ARM_CNT_WIN", 0):
        return LC.WIN_FIRE_FLOOR
    return x["delay"]


def ft_timeout_rule(g, a):
    """The readiness rule of FT ARM `a`'s timeout word (PC+1). S3 (Wilson 11-25 / 11-29): at lane
    offset 0 priming loads both words before the ARM's capture, so the writeback swaps and the
    requester premises hq2 / hold2 of OrderT.ready_ft_timeout_T hold (req_before_wb); past the
    primed prefix the no-swap writeback empties the head, the requester (sq_ok) stops, and PC+1
    comes by the port's refill -- K6Ready.pc1_readyT6 on K6's armed run (ft_timeout_rr)."""
    if a == min(g) or FT_TMO_NSWAP_MUT or "req_before_wb" in COND_OFF:
        return "ft_timeout"
    return "ft_timeout_rr"


def slot_timeout_drop(g, I, ready, lat, k=None, contend=0, rr=None, charge=None):
    """{word}: the FALLTHROUGH timeout words (PC+1) in `ready` whose theorem's premise fails.
    ft_timeout (lane offset 0): Buf.p1b2_margin_timeout_scan needs P1B2_FILL_SCAN + L <= T (T the
    ARM's timeout, L its certified lateness `lat`; Wilson 11-17), under contention T >= FILL +
    wait + L (ContendB.contend_margin). ft_timeout_rr (past the primed prefix, Wilson 11-29):
    T >= Rr + RR_ROOM + B -- `rr` the certificate's response bounds (the ARM's writeback within
    rr[a] of its release, K6Resp.wb_bound_relA), `charge` the lane's window charge bound B (the
    three kinds of K6Wait.chargeB_split); either unknown: dropped (fail-closed)."""
    k = k or PC.load()
    out = set()
    for a, (c1, _c2) in LC.ft_paths(g, I).items():
        if c1 not in ready:
            continue
        T = ft_timeout_room(g[a][0], I)
        if ft_timeout_rule(g, a) == "ft_timeout":
            if not (SLOT_TIMEOUT_MUT or "timeout_room" in COND_OFF) and \
                    T < k["p1b2_fill_scan"] + contend + lat.get(a, 0):
                out.add(c1)
        elif not (FT_TMO_RR_MUT or "rr_room" in COND_OFF):
            if rr is None or charge is None or a not in rr or T < rr[a] + RR_ROOM + charge:
                out.add(c1)
    return out


#: must-fire switch (gate_lane_cert M_LC_CONTEND_OFF): the port's contention ignored
CONTEND_MUT = False
#: switch: the K6 refetch charge off (PC+2 kept ready on a timeout path that reaches it)
REFETCH_MUT = False
#: must-fire switch (gate_lane_cert M_LC_FT_STARTUP_READY): the start-up order not told apart,
#: so an FT ARM in the lane's primed prefix gets ft_edge readiness
FT_STARTUP_MUT = False


def refetch_drop(g, I):
    """{PC+2: its FALLTHROUGH ARM}: K6 as ruled 11-20 -- the timeout swap drops PC+2, refetched
    if the path reaches it. Where PC+1 continues to PC+2, PC+2 is entered two ways: by the edge
    flush (from the ARM: ready, ft_edge) and from PC+1 on the timeout path (refetched). The
    certificate takes PC+2 as ready on the ARM's entry only (lane_cert.certificate's
    ready_entry); the PC+1 entry is charged by the refill analysis"""
    if REFETCH_MUT:
        return {}
    return {c2: a for a, (c1, c2) in LC.ft_paths(g, I).items()
            if c1 in g and c2 in g and c2 in g[c1][1]}
#: must-fire switch (gate_lane_cert M_LC_DEPTH_GT2): a slot depth above slot_depth certified
DEPTH_MUT = False
#: must-fire switch (gate_lane_cert M_LC_EDGEPACED_CRASH): queue_refusal lets EdgePacedNoTExt out
EDGEPACED_MUT = False


def slot_contenders(graphs, I, l):
    """The other lanes that can hold a slot request older than one of lane `l`'s (ContendB,
    FCFS by capture): every other lane with an ARM (each ARM's two words go through the slot);
    each holds at most one pending request at a capture, so this bounds the older requesters."""
    return sum(1 for z, gz in graphs.items()
               if z != l and any(gz[0][w][0]["op"] == I.OP_ARM for w in gz[0]))


def slot_wait(graphs, I, l, k=None):
    """ContendB.slot_wait_fcfs_two's contention term for lane `l`: CONTEND_PER_LANE per older
    requester (USB receive's term is 0 where a slot image certifies: _image_budget refuses a
    slot ARM beside USB receive)"""
    if CONTEND_MUT:
        return 0
    k = k or PC.load()
    return k["contend_per_lane"] * slot_contenders(graphs, I, l)


def slot_margin(g, I, gaps, a, w, rule, k=None):
    """The free-port margin of `rule`'s word `w` (ARM `a`): the cycles its theorem leaves before
    the successor's earliest release. None for the FALLTHROUGH timeout word (its premise is
    checked in the certificate loop, slot_timeout_drop)."""
    k = k or PC.load()
    rule = SPARE_BASE.get(rule, rule)       # a spare-capture rule keeps its base rule's margin
    if rule == "pc1_plain":
        return k["p1b_margin_scan"]
    if rule == "pc2_arm":
        return k["p1b2_margin_arm_scan"]
    if rule == "pc2_plain":
        ds = [gaps[s1][-1] + sum(gaps[w][:-1]) for s1 in g[a][1] if s1 in g and w in g[s1][1]]
        return min(ds) - k["p1b2_plain_min_d"]
    if rule == "ft_edge":
        return k["ft_edge_margin_scan"]
    return None if rule in ("ft_timeout", "ft_timeout_rr") else 0


def _plain_edge_arm(x, I):
    """an ARM whose successor is released after its writeback (ArmRetire; lane_cert's `ret`)"""
    return (x["op"] == I.OP_ARM and not x["mod"] & I.ARM_MOD_LEVEL2
            and not x["mod"] & I.ARM_MOD_FT)


#: THE READINESS REGISTRY (Wilson 11-17): every rule that makes a word ready names the Lean
#: theorem(s) it rests on. status "proved": every theorem is in gate_lean_build.KEY (the Lean
#: gate) -- only these reach the certificate; "owed": a theorem still to prove (listed by the
#: name it will carry); "counterfactual": no theorem, never in the certificate. gate_lane_cert
#: check 13 turns red on a rule with no theorem, a proved rule whose theorem is not at the Lean
#: gate, a rule slot_ready emits that is not registered, or an owed / counterfactual word that
#: reaches slot_ready.
READY_RULES = {
    "pc1_plain": {"status": "proved", "theorems": ("Slot.p1b_margin_scan",
                                                   "ContendB.slot_wait_fcfs_two"),
                  "what": "PC+1 of a plain ARM"},
    "pc2_arm": {"status": "proved", "theorems": ("Buf.p1b2_margin_arm_scan",
                                                 "ContendB.slot_wait_fcfs_two"),
                "what": "PC+2, PC+1 a plain edge ARM (m1 / m3)"},
    "pc2_plain": {"status": "proved", "theorems": ("Buf.p1b2_margin_plain_scan",
                                                   "ContendB.slot_wait_fcfs_two"),
                  "what": "PC+2, PC+1 any other word that is not no-prefetch (a branch PC+1 "
                          "blocks the second fetch: BufEng.SReqB, Wilson 11-19), "
                          "d >= p1b2_plain_min_d"},
    # 12-06 K6 repoint: the run theorem is K6Ready.pc1_heldT6 (the swap case: PC+1 the valid
    # head from the writeback, held while armed, kept at the timeout); the old OrderT pair needed
    # the renaming (check 26). The timeout_room drop still runs (stricter than pc1_heldT6 asks)
    "ft_timeout": {"status": "proved", "theorems": ("K6P.pc1_heldP6", "K6Ready.pc1_heldT6",
                                                     "Buf.p1b2_margin_timeout_scan",
                                                     "ContendB.slot_wait_fcfs_two"),
                   "what": "FALLTHROUGH PC+1 (timeout, fetched second); T >= FILL + wait + L "
                           "checked in _image_budget (slot_timeout_drop). K6 as ruled 11-20: "
                           "at the timeout the head select moves to PC+1 and PC+2 is dropped "
                           "(the keep-flush keeping PC+1); PC+1 captured by the deadline is "
                           "proved (ft_timeout_captured_T). S3 (Wilson 11-25, option 1): "
                           "only for an FT ARM at lane offset 0 -- past the primed prefix the "
                           "no-swap writeback can empty the head before PC+1's request (hq2 / "
                           "sq_ok): past it PC+1 is ft_timeout_rr's (ft_timeout_rule)"},
    "ft_timeout_rr": {"status": "proved", "theorems": ("K6P.pc1_readyP6",
                                                        "K6Ready.pc1_readyT6", "K6Ready.pc1_headT6",
                                                        "K6Wait.pc1_capturedT6",
                                                        "K6Wait.chargeB_split",
                                                        "K6Resp.wb_bound_relA",
                                                        "K6Resp.ft_window_margin"),
                      "what": "FALLTHROUGH PC+1 past the primed prefix (S3, Wilson 11-29): after the "
                              "ARM's no-swap writeback PC+1 is refilled into the empty head within "
                              "23 + B (the round-robin rank, K13's USB receive, slot fetches and "
                              "other lanes' branch 1, L_REFILL each), held while armed, the valid "
                              "head after the timeout's keep; T >= Rr + 26 + B checked in "
                              "_image_budget (slot_timeout_drop)"},
    # 12-06 K6 repoint: K6Keep.ready_ft_edge_tagRun6 (the kept index names the tagged slot word,
    # KeepTag -- measured on RTL-6 quick_b7) via K6Edge.ready_ft_edge_K6 / edge_survives6
    "ft_edge": {"status": "proved",
                "theorems": ("Slot.p1b_margin_scan", "K6P.ready_ft_edge_tagP6H",
                             "K6P.ready_ft_edge_tagP6",
                             "K6Keep.ready_ft_edge_tagRun6",
                             "K6Edge.ready_ft_edge_K6", "K6Edge.edge_survives6",
                             "ContendB.slot_wait_fcfs_two"),
                "what": "FALLTHROUGH PC+2 (edge, fetched first): captured by the edge, held to "
                        "it on the armed lane, kept by the flush (K1-K5), the head at the "
                        "release. RTL contract: agent 1's K1-K5 + the scan fix (liveFl); a "
                        "buffered edge word moves to the head in the flush cycle (ruling (a))"},
    # Wilson 11-24 (the edge before the edge word's capture): an FT ARM in the lane's primed
    # prefix (offset < slot_depth from the lane's first word -- priming loads head + spare,
    # agent 1 11-24 -- captured at start-up) has PC+1
    # primed first (K12's timeout-first order, agent 1's run_ftflush.dw_image), so the edge word
    # is not the ARM's next fetch -- ready_ft_edge_head's hidxH fails and ft_edge_margin_scan's
    # premise (the edge word = the ARM's first slot fetch) does not hold. Owed until the start-up
    # order is modelled (EdgeBuf, K12); never ready, the refetch is charged (FlushLate 25 + B)
    "ft_edge_startup": {"status": "owed", "theorems": ("EdgeBuf.edge_word_held_startup",),
                        "what": "FALLTHROUGH PC+2 of an ARM captured at start-up (timeout word "
                                "primed first): the edge can beat the edge word's capture "
                                "(5432 reachable); the start-up order is not modelled. "
                                "Offset 0 only is inverted in the RTL: agent 1's 11-24 probe "
                                "(cov_probe4, dw_image + 1 filler word, 640 images, 8,448 runs, "
                                "0 asserts) found an offset-1 ARM edge-first in every run (PC+2 "
                                "the first fetch; 8,175 then PC+1, 273 then PC+3 after an edge) "
                                "-- measured, so offset 1 stays refused until K12 proves it"},
    "ft_edge_after_arm": {"status": "owed", "theorems": ("BufEng.ft_merge_room",),
                          "what": "FALLTHROUGH ARM B at another ARM's PC+1, B's edge word: needs "
                                  "agent 1's merge + the buffer-room theorem on the one-word "
                                  "buffer (Wilson 11-20 depth ruling; the compiler refuses the "
                                  "shape, dae31dc)"},
    "depth_gt2": {"status": "counterfactual", "theorems": (),
                  "what": "words beyond depth 2 (SLOT > 2): no theorem"},
    # spare capture (Wilson 11-19 / 11-20): a plain ARM that may be captured into the spare (a
    # predecessor is not no-prefetch) -- ready_*_T take hempty; SpareB's ready_*_spare_T replace it
    # by the held words retiring first (one-word buffer, issue path (A), wait at capture 1). Each
    # rule keeps its base rule's margin and conditions, less arm_capture_empty
    "pc1_spare": {"status": "proved", "theorems": ("SpareB.ready_pc1_spare_T",
                                                   "Slot.p1b_margin_scan",
                                                   "ContendB.slot_wait_fcfs_two"),
                  "what": "PC+1 of a plain ARM captured behind held words (spare capture)"},
    "pc2_plain_spare": {"status": "proved", "theorems": ("SpareB.ready_pc2_plain_spare_T",
                                                         "Buf.p1b2_margin_plain_scan",
                                                         "ContendB.slot_wait_fcfs_two"),
                        "what": "PC+2 behind a plain PC+1, the ARM captured behind held words, "
                                "d >= p1b2_plain_min_d"},
    "pc2_arm_spare": {"status": "proved", "theorems": ("SpareB.ready_pc2_arm_spare_T",
                                                       "Buf.p1b2_margin_arm_scan",
                                                       "ContendB.slot_wait_fcfs_two"),
                      "what": "PC+2, PC+1 a plain edge ARM (m1 / m3), the ARM captured behind "
                              "held words"},
}
#: hempty rule -> its spare-capture rule (slot_ready_tagged retags a spare-possible ARM's words)
SPARE_OF = {"pc1_plain": "pc1_spare", "pc2_plain": "pc2_plain_spare", "pc2_arm": "pc2_arm_spare"}
#: spare-capture rule -> the hempty rule whose margin and conditions it keeps
SPARE_BASE = {v: k for k, v in SPARE_OF.items()}
#: the run-level theorem behind each rule (Wilson 11-19, step 3) and the conditions slot_ready
#: tests for it -- each a premise class of gate_lean_build.PREMISES[run_thm]["applies"], both
#: ways (gate_lane_cert check 13). run_status "owed (...)": the run theorem is not yet one
#: theorem; its rule's component theorems stand as listed above.
RUN_THM = {
    "pc1_plain": {"run_thm": "ready_pc1_plain_T", "run_status": "proved",
                  "applies": ("arm_capture_empty", "plain_edge_arm", "wait_in_margin")},
    "pc2_plain": {"run_thm": "ready_pc2_plain_T", "run_status": "proved",
                  "applies": ("arm_capture_empty", "plain_edge_arm", "pc1_not_npf", "d_ge_min",
                              "wait_in_margin")},
    "pc2_arm": {"run_thm": "ready_pc2_arm_T", "run_status": "proved",
                "applies": ("arm_capture_empty", "plain_edge_arm", "pc1_plain_edge_arm",
                            "pc1_not_npf", "wait_in_margin")},
    # ready_ft_edge_head (OrderH, Nate 11-20; was ready_ft_edge_armed / _K) takes the keep premise
    # from the arming chain down to hidxH -- the flush keeps the word fetched right after the ARM
    # (CONTRACT_PREMISES fetch_order); ScanOk and hedge are contracts K9 / K10 (Wilson 11-20).
    # No per-image condition: every premise is a contract or the run's shape. hidxH (the edge
    # word = the ARM's next fetch) holds only outside the primed prefix: an FT ARM captured at
    # start-up is tagged ft_edge_startup (owed) instead, by shape, before this rule applies
    # 12-06 K6 repoint: ready_ft_edge_tagRun6 -- no per-image condition (KeepTag, Wf6 contracts)
    # 12-06 K6P (the ARM's latches): the RTL flushes only at an FT end, so the K6 run theorems
    # hold on the RTL-side run over a window where every armed lane is FT-latched (FTWin) --
    # ready_ft_edge_tagP6 / pc1_heldP6 / pc1_readyP6; ft_window: no OTHER lane can be armed plain
    # or parked inside the window (ft_window_drop)
    "ft_edge": {"run_thm": "ready_ft_edge_tagP6H", "run_status": "proved",
                "applies": ("ft_window",)},
    # ready_ft_timeout_T (OrderT, Wilson 11-20): per-image conditions -- the timeout's room,
    # T >= FILL + wait + L, and (S3, Wilson 11-25) req_before_wb: hq2 / hold2 hold only where both
    # slot requests precede the ARM's writeback, the FT ARM at lane offset 0 (slot_timeout_drop,
    # each tested by check 13 with its switch)
    # 12-06 K6 repoint: pc1_heldT6 -- its one per-image condition is the swap (hv: PC+1 the head
    # at the writeback), which holds where both words precede it (lane offset 0, req_before_wb)
    "ft_timeout": {"run_thm": "pc1_heldP6", "run_status": "proved",
                   "applies": ("req_before_wb", "ft_window")},
    # pc1_readyT6 (K6Ready, Wilson 11-29): its per-image condition is the room from the ARM's
    # writeback to the deadline, T >= Rr + 26 + B (hd with K6Resp.ft_window_margin; hB the charges)
    "ft_timeout_rr": {"run_thm": "pc1_readyP6", "run_status": "proved",
                      "applies": ("rr_room", "ft_window")},
    "pc1_spare": {"run_thm": "ready_pc1_spare_T", "run_status": "proved",
                  "applies": ("plain_edge_arm", "wait_in_margin")},
    "pc2_plain_spare": {"run_thm": "ready_pc2_plain_spare_T", "run_status": "proved",
                        "applies": ("plain_edge_arm", "pc1_not_npf", "d_ge_min",
                                    "wait_in_margin")},
    "pc2_arm_spare": {"run_thm": "ready_pc2_arm_spare_T", "run_status": "proved",
                      "applies": ("plain_edge_arm", "pc1_plain_edge_arm", "pc1_not_npf",
                                  "wait_in_margin")},
}
#: a condition whose Lean premise is reached through a bridge lemma: pc1_not_npf (Python: PC+1
#: not in I.BRANCH_OPS) discharges hq2 / hold2 only through npf_no_issue_T (Wilson 11-19)
BRIDGES = {"pc1_not_npf": "npf_no_issue_T"}
#: (rule, condition) met by another tested condition: a plain edge ARM at PC+1 is an OP_ARM,
#: never a no-prefetch word (check 13 confirms OP_ARM is not in I.BRANCH_OPS)
IMPLIED = {("pc2_arm", "pc1_not_npf"): "pc1_plain_edge_arm",
           ("pc2_arm_spare", "pc1_not_npf"): "pc1_plain_edge_arm"}
#: the label on slot-on figures while a spare-capture rule is not proved (Wilson 11-19)
SPARE_LABEL = "refusal in force: spare-capture readiness owed"
#: must-fire switches (gate_lane_cert check 13): conditions slot_ready stops testing
#: (M_LC_SPARE_READY: {"arm_capture_empty"}); check 13 also sets each one in turn
COND_OFF = set()
#: must-fire switch (gate_lane_cert M_LC_REG_LEAK): owed / counterfactual words reach slot_ready
REG_LEAK_MUT = False
#: the plain rules whose theorems take hempty (an ARM captured into an empty head)
_HEMPTY_RULES = ("pc1_plain", "pc2_plain", "pc2_arm")


def arm_capture_empty(g, a, I):
    """hempty (Wilson 11-19): ARM `a` is captured into an EMPTY head. Guaranteed only when every
    predecessor in its lane graph is a no-prefetch word (I.BRANCH_OPS: State.lean wantFetch never
    prefetches past one) or it has none (lane entry); otherwise the base refill may have
    prefetched it into the spare ("spare-possible")"""
    if "arm_capture_empty" in COND_OFF:
        return True
    return all(g[p][0]["op"] in I.BRANCH_OPS for p in g if a in g[p][1])


def slot_ready(g, I, depth, gaps, k=None, contend=0, statuses=("proved",)):
    """{word}: the words the guaranteed slot makes ready at release on one lane -- the words of
    slot_ready_tagged whose rule is "proved" in READY_RULES (Wilson 11-17: owed and
    counterfactual rules never reach the certificate). PC+2 means the word at ARM + 2 only
    (rule (1) removed: no branch taken target; rule (2) removed: no PC+3 for ARM A behind a
    FALLTHROUGH PC+1). `gaps`: lane_cert.build's writeback gaps (after any premise gaps), so d is
    the certificate's. `contend`: the port's wait behind older requesters (slot_wait,
    ContendB): a word is ready only while its free-port margin covers it (contend_margin);
    otherwise it is left to the refill analysis. `statuses`: the rule statuses let through --
    ("proved",) for the certificate; a check may add "owed" to test an owed rule's premise as it
    will apply once proved (gate_lane_cert checks 10 / 14), never for a certificate."""
    out = set()
    for a, w, r in slot_ready_tagged(g, I, depth, gaps, k):
        if not (REG_LEAK_MUT or READY_RULES[r]["status"] in statuses):
            continue
        # at a free port each rule's own premise (checked in slot_ready_tagged) is the theorem's;
        # under a wait the margin must cover it
        m = slot_margin(g, I, gaps, a, w, r, k) if contend else None
        if m is None or m >= contend or "wait_in_margin" in COND_OFF:
            out.add(w)
    return out


def slot_ready_by_arm(g, I, depth, gaps, k=None):
    """{ARM: {word}}: every word each ARM's slot fetch would make ready, any rule status"""
    by = {}
    for a, w, _r in slot_ready_tagged(g, I, depth, gaps, k):
        by.setdefault(a, set()).add(w)
    for a in g:
        x = g[a][0]
        if x["op"] == I.OP_ARM and not x["mod"] & I.ARM_MOD_LEVEL2:
            by.setdefault(a, set())
    return by


def slot_ready_tagged(g, I, depth, gaps, k=None):
    """[(ARM, word, rule id)]: every word the slot would make ready, with its READY_RULES rule.
    A plain ARM that may be captured into the spare (not arm_capture_empty) has its words under
    the spare-capture rules (SPARE_OF; SpareB, Wilson 11-20), not under the rules whose theorems
    take hempty."""
    out = []
    for a, w, r in _slot_ready_tagged(g, I, depth, gaps, k):
        if r in _HEMPTY_RULES and not arm_capture_empty(g, a, I):
            r = SPARE_OF[r]
        out.append((a, w, r))
    return out


def _slot_ready_tagged(g, I, depth, gaps, k=None):
    k = k or PC.load()
    dmin = k["p1b2_plain_min_d"]
    out = []
    for a in g:
        x = g[a][0]
        if x["op"] != I.OP_ARM or (x["mod"] & I.ARM_MOD_LEVEL2
                                   and "plain_edge_arm" not in COND_OFF):
            continue
        if x["mod"] & I.ARM_MOD_FT:
            # PC+2 (edge, fetched first) and PC+1 (timeout, fetched second): the timeout word's
            # premise (p1b2_margin_timeout_scan) needs the ARM's lateness, so it is checked in
            # _image_budget's certificate loop (slot_timeout_drop)
            prev = g.get(a - 1)
            after_arm = prev is not None and prev[0]["op"] == I.OP_ARM
            # captured at start-up (Wilson 11-24): priming loads the head and the spare
            # (offsets 0, 1; agent 1 11-24: slot fetches start at offset 2, held until every
            # lane is primed). Offset 0: PC+1 primed before the edge word (inverted). Offset 1:
            # the order after priming is unmeasured and unmodelled -- refused until EdgeBuf
            startup = a - min(g) < k["slot_depth"] and not FT_STARTUP_MUT
            for w in g[a][1]:
                if w not in g:
                    continue
                if w == a + 1:
                    out.append((a, w, ft_timeout_rule(g, a)))
                else:
                    out.append((a, w, "ft_edge_after_arm" if after_arm else
                                "ft_edge_startup" if startup else "ft_edge"))
            continue
        front = {w for w in g[a][1] if w in g}
        out += [(a, w, "pc1_plain") for w in front]
        if depth < 2:
            continue
        nxt = set()
        for s1 in front:
            for s2 in g[s1][1]:
                if s2 not in g or (s2 != a + 2 and not (SLOT_BRANCH_MUT or SLOT_PC3_MUT)):
                    continue
                # no second fetch behind a no-prefetch (branch) PC+1: BufEng.SReqB never requests
                # while one is held, and a taken branch would leave PC+2 a wrong-path word
                # (Wilson 11-19)
                if (g[s1][0]["op"] in I.BRANCH_OPS
                        and not (SLOT_BRPC1_MUT or SLOT_BRANCH_MUT or "pc1_not_npf" in COND_OFF)):
                    continue
                d = gaps[s1][-1] + sum(gaps[s2][:-1])
                if _plain_edge_arm(g[s1][0], I) or "pc1_plain_edge_arm" in COND_OFF:
                    out.append((a, s2, "pc2_arm"))
                    nxt.add(s2)
                elif d >= dmin or SLOT_SPACING_MUT or "d_ge_min" in COND_OFF:
                    out.append((a, s2, "pc2_plain"))
                    nxt.add(s2)
        front = nxt
        for _ in range(depth - 2):
            front = {s for w in front if w in g for s in g[w][1] if s in g}
            out += [(a, w, "depth_gt2") for w in front]
    return out


def arm_window_count(g, gaps, lat, W, I):
    """The most ARM words on one path whose releases fit a W-cycle window (each ARM's slot fetch
    happens while it is the head: by its release plus its lateness) -- lane_cert.br1_window_count's
    walk, counting ARMs."""
    arms = {w for w in g if g[w][0]["op"] == I.OP_ARM}
    best = 0
    for s in arms:
        budget = W - 1 + lat[s]
        stack, seen = [(s, 0, 1)], set()
        while stack:
            w, dist, n = stack.pop()
            best = max(best, n)
            if (w, dist) in seen:
                continue
            seen.add((w, dist))
            step = sum(gaps[w])
            for nx in g[w][1]:
                d2 = dist + step
                if d2 <= budget:
                    stack.append((nx, d2, n + (1 if nx in arms else 0)))
    return best

#: must-fire switch (gate_lane_cert M_LC_SLOT_PHI_OFF): drop the owed-count term Phi_z(start)
PHI_MUT = False


def slot_fetch_bound(fpa, g, gaps, lat, W, I, force_phi=False):
    """a2/dstar (Nate 12-24, ruling 2): lane z's slot fetches in a W-cycle window, as
    K6SlotCount.slot_issues_le / pot_count bound them: <= Phi_z(window start) + 2 x z's ARM
    captures in the window (fpa = proof_constants.slot_fetches_per_arm = 2 per capture,
    arm_window_count the captures). Phi_z(start), the owed words not yet in flight, is <= 2
    (sq_n is set to 2 by an ARM capture, contract slot_owe) and is 0 on a lane with no ARM
    (pot_count_sat: no capture ever raises it). Summed over the charging lanes per
    K6SlotCount.slotCnt_le_sum, in the VICTIM's window. M_LC_SLOT_PHI_OFF: PHI_MUT drops Phi (force_phi: the gate's recount keeps it)."""
    has_arm = any(g[w][0]["op"] == I.OP_ARM for w in g)
    phi = 0 if ((PHI_MUT and not force_phi) or not has_arm) else fpa
    return fpa * arm_window_count(g, gaps, lat, W, I) + phi

#: must-fire switch (gate_lane_cert M_LC_NOPIN_ALL): count every word as touching a pin
NOPIN_MUT = False
#: must-fire switches (gate_lane_cert): M_LC_ARMGATE_OFF -- no generic-lane ARM gated;
#: M_LC_UART_FRAME_SHORT -- the frame premise this many bits short
ARMGATE_MUT = False
UART_FRAME_MUT = 0
#: must-fire switch (gate_lane_cert M_LC_ARMMARGIN_PASS): a negative UART arming margin not refused
ARMMARGIN_MUT = False
#: must-fire switch (gate_lane_cert M_LC_USBFAIL_OFF): the USB lane report's failures ignored
USBFAIL_MUT = False
#: must-fire switch (gate_lane_cert M_LC_QUEUE_OFF): 1.6a with the lateness in J not applied
QUEUE_MUT = False

#: the record fields 1.6a's J reads (program_a2.lane_set -> lane_j); gen_branch_budget writes
#: the same ones
RECORD_LANE_KEYS = ("max_late", "max_late_pin", "R", "max_late_rx", "arm_margin",
                    "hold_margin")
#: the reason queue_refusal gives when 1.6a fails with the lateness in J
QUEUE_FAIL = "1.6a queue check fails with the certified lane lateness in J"


def record_lanes(lanes):
    """{lane str: the RECORD_LANE_KEYS fields}: a lane dict as the record stores it"""
    return {str(l): {k: v[k] for k in RECORD_LANE_KEYS if k in v} for l, v in lanes.items()}


def queue_entry(entry):
    """The entry 1.6a's J is read from (Wilson 11-21: the gate's QUEUE check uses the record's
    certified J for every image): a certified entry itself; for an image refused BY 1.6a with
    the lateness in J, the B and lanes that refusal was priced on (`queue_B` / `queue_lanes`);
    else None (no certified J exists)."""
    if entry is None:
        return None
    if entry.get("B") is not None:
        return entry
    if entry.get("queue_lanes") is not None and entry.get("queue_B") is not None:
        return {"sha": entry.get("sha"), "B": entry["queue_B"], "lanes": entry["queue_lanes"]}
    return None

#: the theorem each generic lane's response bound R rests on (Wilson 11-18: every R the
#: certificate gives names its theorem; gate_lane_cert check 19). A lane with a FALLTHROUGH ARM
#: is flushed at its own edges: the window bound for it is RespWinB.wb_bound_winBK_fl, from the
#: release after its last flush. Under EDF no theorem covers a flushed lane yet: "edf_flushed"
#: is owed and never reached by a certified image (the gate checks it).
R_RULES = {
    "window":         {"status": "proved", "theorems": ("RespWinN.wb_bound_win_n",
                                                        "RespWinB.wb_bound_winBK")},
    "window_flushed": {"status": "proved", "theorems": ("RespWinB.wb_bound_winBK_fl",)},
    # 12-27: the EDF R by K6Edf's span rule (hGe, _edf_R); the old engine's theorem still holds
    "edf":            {"status": "proved", "theorems": ("K6Edf.closeA_joint_rel_edf",
                                                        "RespEdfClose.wb_close_edf")},
    "edf_flushed":    {"status": "owed", "theorems": ()},
}
#: must-fire switch (gate_lane_cert M_LC_RRULE_FLUSH_OFF): a flushed lane's R cited as unflushed
RRULE_MUT = False


def r_rule(g, I, scheme):
    """the R_RULES entry a generic lane's R rests on: flushed at its own edges iff it holds a
    FALLTHROUGH ARM (ArmFT: the edge flushes the ARM's own lane)"""
    flushed = (not RRULE_MUT) and any(PC.arm_is_ft(g[w][0], I) for w in g)
    base = "edf" if scheme == "edf" else "window"
    return base + ("_flushed" if flushed else "")


#: ⭐⭐ THE SDA HOLD, UNCONDITIONAL (Nathan's ruling 12-27). The hold gates eligibility
#: (pe_engine.v `rdy_rel = rel_due & hz_q & cap_ok`), and no engine the certificate's bounds
#: rest on carries a hold counter: a hold that gates a pick is outside every one of them. It was
#: priced only by 1.6a's W1 jitter (program_a2.w1_jitter), which runs only when some lane is
#: late. Now every image with an open-drain lane on a real clock is held to the gap rule:
#:     every release gap after a hold-LOADING dispatch >= the lane's max Rr + 2 + HS,
#: which puts the lane's next release after its hold window (HoldInv.gap_rule_chip: the
#: writeback is <= release + Rr + 2, GapRun's hR), so no decision finds a released lane gated
#: and the gated run IS the ungated run the bounds are about (HoldInv.hold_invisible). An image
#: that fails it is refused by name.
#: WHICH DISPATCHES LOAD (pe_engine.v ST_DRIVE, `hold_ld`): only an open-drain lane (mode 0)
#: with a real clock pin (clkpin < N_PINS) and SDA_HOLD != 0; a CLOCKED SHIFT / SHIFTIN loads at
#: its LOW phase only (`ck_is_low` / `~ck_is_high`), whose release gap is the word's price (the
#: HIGH phase's halved gap follows a dispatch that loads nothing); an unclocked SHIFT, SHIFTI,
#: SHIFTIN or READBIT is counted as loading at EVERY dispatch (it loads when it drives SDA).
#: A word the RTL REFUSES (`ck_refuse`: a clocked action with no bits, or a delay <= SDA_HOLD)
#: loads nothing: the refusal stops the whole engine before it drives (hold_refused).
HOLD_THMS = ("HoldInv.hold_invisible", "HoldInv.gap_rule_chip")
#: must-fire switch (gate_lane_cert M_LC_HOLD_OFF): the hold rule not applied
HOLD_MUT = False
#: the reason prefix hold_refusal gives
HOLD_FAIL = "SDA hold gates a pick"


def hold_hs():
    """HS = SDA_HOLD + SDA_SETUP in cycles, from the RTL's own formula (hold_bound; the Lean
    SDA_HS, held equal by gate_hold_offset / gate_sda_hold)"""
    import hold_bound
    return hold_bound.bound() + hold_bound.setup()


def hold_loaders(g, h, I):
    """{word: smallest release gap after one of its hold-loading dispatches} for a lane with
    header `h` and word graph `g`; {} when the lane loads no hold (push-pull, or no real
    clock). The gaps are lane_cert's (word_gaps: the edge rebase included)."""
    if h["mode"] != 0 or h["clkpin"] >= I.N_PINS:
        return {}
    ops = (I.OP_SHIFT, I.OP_SHIFTIN, I.OP_READBIT, I.OP_SHIFTI)
    return {w: x["op"] for w, (x, _s) in g.items()
            if x["op"] in ops and (HOLD_REFUSED_MUT or not hold_refused(x, I))}


#: must-fire switch (gate_lane_cert M_LC_HOLD_REFUSED_OFF): a word the RTL refuses still counted
#: as loading
HOLD_REFUSED_MUT = False


def hold_refused(x, I):
    """True for a word the RTL REFUSES before it can drive (pe_engine.v `ck_refuse = ck_degen |
    ck_holdviol`, the head of the SHIFT and SHIFTIN / READBIT chains, `if (pin_real &&
    !ck_refuse)`): `hold_ld` is raised only inside those chains, and the refusal sets the
    engine-wide `config_err`, which stops every later dispatch -- so a refused word never loads a
    hold. Read from the RTL:
      ck_degen    a clocked action (real clock, level 1, SHIFT / SHIFTIN) with no bits:
                  ck_nbits = count + 1 for SHIFT (count 15 wraps to 0 in BPW bits), count for
                  SHIFTIN;
      ck_holdviol a clocked action, or an unclocked SHIFT on a real clock (`uc_hold`), on an
                  open-drain lane whose delay is <= SDA_HOLD.
    The caller has already required an open-drain lane with a real clock pin."""
    import hold_bound
    bpw = 1 << 4
    clocked = x["level"] == 1 and x["op"] in (I.OP_SHIFT, I.OP_SHIFTIN)
    if clocked:
        nb = (x["count"] + 1) % bpw if x["op"] == I.OP_SHIFT else x["count"] % bpw
        if nb == 0:
            return True
    if (clocked or (x["op"] == I.OP_SHIFT and x["level"] != 1)) and x["delay"] <= hold_bound.bound():
        return True
    return False


def hold_margins(img, graphs, rr_max, I):
    """{lane: (margin, word, gap, Rr)} for every lane that loads a hold: the worst over its
    loading words of gap - (Rr + 2 + HS). `rr_max` {lane: the lane's max Rr}."""
    hs = hold_hs()
    out = {}
    for l, (g, _p, gaps) in graphs.items():
        ld = hold_loaders(g, I.read_header(img, l), I)
        if not ld or l not in rr_max:
            continue
        worst = min((min(gaps[w]) - (rr_max[l] + 2 + hs), w) for w in ld)
        w = worst[1]
        out[l] = (worst[0], w, min(gaps[w]), rr_max[l])
    return out


def hold_refusal(margins):
    """None, or the reason the image is refused: a lane whose hold can gate a pick"""
    if HOLD_MUT:
        return None
    bad = sorted((l, v) for l, v in margins.items() if v[0] < 0)
    if not bad:
        return None
    hs = hold_hs()
    return (HOLD_FAIL + " (%s's hgap fails; gap rule %s): %s" % (
        HOLD_THMS[0], HOLD_THMS[1], "; ".join(
            "lane %d w%d release gap %d < Rr %d + 2 + HS %d (margin %d)"
            % (l, v[1], v[2], v[3], hs, v[0]) for l, v in bad)))


def queue_refusal(img, B, lanes):
    """None, or the reason A2 refuses: condition 1.6a (program_a2.queue_slot, r <= T on every
    lane) with each lane's certified lateness in J (J = 1 + max_late, lane_j) -- Wilson 11-15,
    the UART blocker ruling item 1: a failure that exists only with the lateness in J is a
    certification question. The entry is not in the record yet (this IS the record's source),
    so it is written to a one-image record that queue_slot reads (budget_path). Only when some
    lane is late: at J = 1 the check is pe_asm's, at the proved J."""
    if QUEUE_MUT or not any((v or {}).get("max_late") for v in lanes.values()):
        return None
    import json
    import tempfile
    if os.path.join(HERE, "a2") not in sys.path:
        sys.path.append(os.path.join(HERE, "a2"))
    import program_a2 as P
    ent = {"sha": P.image_sha(img), "B": B, "lanes": record_lanes(lanes)}
    fd, tmp = tempfile.mkstemp(suffix=".json", prefix="a2_q16a_")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump({"images": {"live": ent}}, fh)
        q = P.queue_slot(img, lateness=True, budget_path=tmp)
    except P.EdgePacedNoTExt as exc:
        # an edge-paced lane with no declared T_ext: 1.6a cannot be evaluated, so the image is
        # not certified -- refused by name, never a crash of the certificate (pe_asm and
        # program_a2 refuse the same way)
        if EDGEPACED_MUT:
            raise
        return "1.6a not checkable: %s" % str(exc)[:160]
    finally:
        os.remove(tmp)
    bad = sorted(((int(ln), v) for ln, v in q.items() if not v["ok"]), key=lambda kv: kv[0])
    if not bad:
        return None
    return (QUEUE_FAIL + ": %s (J = 1 + max_late, "
            "lane_j; Wilson 11-15 UART ruling item 1)"
            % "; ".join("lane %d r %s > T %s (J %d)" % (ln, v["r"], v["T"], 1 + lanes[ln]["max_late"])
                      for ln, v in bad))


def uart_peer_err():
    """the peer's bit error band, per mille -- READ: the band the receiver is verified to
    decode back-to-back (test/run_uartrx.ERRS; gate_admissibility_1_6.UART_BAND)"""
    import run_uartrx
    return max(abs(e) for e in run_uartrx.ERRS)


def arm_gate(img, lane, graph, lat, I):
    """{ARM word: margin} for a generic lane's UART-receive ARMs (Wilson 11-15: the arming
    premise gated beyond the USB lane). ArmSplit.arm_release_bus is lane-generic: an ARM's
    successor is released at E + 1, E the first edge after the ARM's release, whatever the
    ARM's writeback time before E. So an ARM's lateness reaches no sample iff, on every frame,
      lower: it is armed no earlier than the line goes idle (the stop bit's start, slowest
             peer, seen), so the first edge after arming is the next start edge; and
      upper: it is armed (release + L + 4, the USB lane's armed-by bound) before that next
             start edge can be seen (fastest peer: frame bits after the previous start).
    The shape (one straight loop from the ARM back to itself, no other ARM, every word with an
    upper gap, >= 1 SHIFTIN sampling the ARM's pin at the header's bit t) is read from the
    image; the frame = start + those data bits + one stop is the ASSUMED peer framing (8N1 on
    today's images); the peer's bit is t * (1 +- uart_peer_err / 1000) (read). Margin = the
    smaller of the two slacks; gated iff >= 0. A lane of any other shape: nothing gated."""
    from fractions import Fraction
    import math
    g, _preds, gaps = graph
    bit = I.read_header(img, lane)["t"]
    skew = LC.SYNC_MAX - LC.SYNC_MIN
    out = {}
    for a, (x, succ) in g.items():
        if LC.arm_kind(x, I) != "edge" or PC.arm_is_ft(x, I) or LC.arm_half(x, I):
            continue
        path, w = [], (succ[0] if len(succ) == 1 else None)
        while w is not None and w != a and len(path) <= len(g):
            path.append(w)
            s = g[w][1]
            w = s[0] if len(s) == 1 else None
        if w != a or any(g[p][0]["op"] == I.OP_ARM for p in path):
            continue
        # ⛔ THE UART RECEIVE SHAPE EXACTLY (found by the drain table: probe_cov_pindiv's lane
        # 3 -- a RISING ARM, a READBIT, SHIFTINs at the bit -- passed the looser test): the ARM
        # waits for the start bit's FALL (idle high, l_armedge 0), and the loop holds only
        # timed no-ops (LEVEL on a pin outside N_PINS), SHIFTINs on the ARM's pin and the REARM
        if x["level"] != 0 or not all(
                (g[p][0]["op"] == I.OP_LEVEL and g[p][0]["pin"] >= I.N_PINS)
                or (g[p][0]["op"] == I.OP_SHIFTIN and g[p][0]["pin"] == x["pin"])
                or g[p][0]["op"] == I.OP_REARM for p in path):
            continue
        data = [p for p in path if g[p][0]["op"] == I.OP_SHIFTIN and g[p][0]["pin"] == x["pin"]
                and g[p][0]["delay"] == bit and not g[p][0]["mod"] & I.MOD_SELF_TIMED]
        ups = [LC.upper_gaps(g[p][0], I) for p in path]
        if not data or any(u is None for u in ups):
            continue
        frame = len(data) + 2 - UART_FRAME_MUT
        err = Fraction(uart_peer_err(), 1000)
        # releases from the previous start edge as seen (E_seen): the successor at E_seen + 1
        # (arm_release), then the path's release gaps -- lower (word_gaps) and upper bounds
        lo = 1 + sum(sum(gaps[p]) for p in path)
        hi = 1 + sum(ups)
        armed_hi = hi + lat[a] + 4
        # E_seen - E_true in [SYNC_MIN, SYNC_MAX]: the next start seen >= E_seen + frame bits
        # (fastest) - skew; the stop bit's start seen <= E_seen + (frame - 1) bits (slowest) + skew
        edge_min = math.floor(frame * bit * (1 - err)) - skew
        idle_max = math.ceil((frame - 1) * bit * (1 + err)) + skew
        out[a] = min(edge_min - 1 - armed_hi, lo - idle_max)
    return {} if ARMGATE_MUT else out


def no_pin(x, I):
    """a word whose dispatch touches no pin (NopSplit.lean, Wilson 11-15): a LEVEL on a pin
    outside N_PINS (`pin_real` false: PIN_NONE) with mod = 0 (no complementary pinb, no SE0).
    Its lateness does not move its successor's release (`ord_late_free`) and is invisible on
    the wire, so the lane's observable J is taken over the other words (`lane_j_pin`)."""
    if NOPIN_MUT:
        return False
    return x["op"] == I.OP_LEVEL and x["pin"] >= I.N_PINS and x["mod"] == 0


def _decisions(g, gaps, K, rmax, mmax=40):
    """at most this many decisions of a lane in a K-window (lane_cert's other-lanes rule)"""
    for m in range(1, mmax + 1):
        if LC.span_min(g, gaps, m) >= K + 1 + rmax:
            return m
    return None


#: must-fire switch (gate_lane_cert M_LC_DISARM_S_OFF): the FALLTHROUGH disarms left out of S
DISARM_S_MUT = False


def _disarms(g, gaps, W, I):
    """the most FALLTHROUGH disarms of one lane inside W cycles. A disarm is an idle cycle with
    no decision (ArmFT.disarm_noDec: LemmaAN.noDecB counts it in the window bound's S), one per
    arming, so this is the most FALLTHROUGH ARMs on any path segment whose release span is < W
    (counted as _decisions counts decisions)"""
    best = 0
    for a in g:
        if not PC.arm_is_ft(g[a][0], I):
            continue
        stack, seen = [(a, 0, 1)], set()
        while stack:
            w, d, n = stack.pop()
            best = max(best, n)
            if (w, d) in seen:
                continue
            seen.add((w, d))
            step = sum(gaps[w])
            for s in g[w][1]:
                if s in g and d + step < W:
                    stack.append((s, d + step, n + (1 if PC.arm_is_ft(g[s][0], I) else 0)))
    return best


def _disarm_S(y, lanes, graphs, rmax, K):
    """S for lane y's response in a K-window (Wilson 11-18): (b') makes the stall count 0
    (BPrime.cnt_stall_bprime), but every other lane's FALLTHROUGH disarm is still an idle cycle
    with no decision -- each lane z's disarms in a window of K + 1 + its worst response"""
    if DISARM_S_MUT:
        return 0
    I = LC._isa()
    return sum(_disarms(graphs[z][0], graphs[z][2], K + 1 + (rmax.get(z) or 0), I)
               for z in lanes if z != y and z in graphs)


#: must-fire switch (gate_lane_cert M_LC_EDF_OFF): the EDF response scheme never tried
EDF_MUT = False
#: must-fire switch (gate_lane_cert M_LC_EDF_HGE_OLD): _edf_R's m by the old engine's span rule
#: (RespEdfClose: G >= ds y - ds z + Q z - L y), not K6Edf's hGe -- check 13r red (span_edf hK)
EDF_HGE_MUT = False
#: must-fire switch (gate_spi_premise M_SP_PREMISE_OFF): the measured SPI master premises not
#: applied by default -- the SPI-target images lose their certificates (the record goes stale)
SPI_PREMISE_MUT = False


def _edf_R(y, lanes, graphs, rmax, lmax, ds, mmax=40):
    """The EDF per-lane bound on K6's armed run (K6Edf.closeA_joint_rel_edf, 12-27; before it
    the old engine's RespEdfClose.wb_close_edf): R y = 3 * sum_{z != y} m(y, z) + S + 2 with
    S the other lanes' FALLTHROUGH disarms in the R + 1 window (_disarm_S; 0 stalls under (b')),
    iterated to its fixpoint (K y = R y + 1 meets hK: 3 M + S + 3 <= K y); m(y, z) the least
    m >= 1 (`hm1`) whose span G_z(m) (lane_cert.span_min: the least release advance over m
    consecutive writebacks, `hspan`) meets K6Edf's span rule
        ds y + Rr z + 2 <= ds z + G_z(m)           (`hGe`)
    Rr z = z's response including its lateness (rmax). K6's EDF windows open at y's release with
    its lateness already counted (WinE), so y's lateness is not subtracted, and the writeback lands
    within Rr + 2 (the old engine's rule, G >= ds y - ds z + Q z - L y, is 2 + L y short of it:
    EDF_HGE_MUT). None if no m <= mmax meets it, or S does not settle."""
    M = 0
    for z in lanes:
        if z == y:
            continue
        g, _p, gaps = graphs[z]
        need = (ds[y] - ds[z] + rmax[z] - lmax.get(y, 0) if EDF_HGE_MUT
                else ds[y] - ds[z] + rmax[z] + 2)
        m = 1
        while LC.span_min(g, gaps, m) < need:
            m += 1
            if m > mmax:
                return None
        M += m
    base = 3 * M + 3 - 1
    R = base
    for _ in range(60):
        Rn = base + _disarm_S(y, lanes, graphs, rmax, R + 1)
        if Rn == R:
            return R
        R = Rn
    return None


def _graphs(img, lanes, premise_gaps, prem, I):
    """{lane: lane_cert.build(...)} with the named peer premises' gaps applied to their ARMs"""
    graphs = {l: LC.build(img, l, prem, I) for l in lanes}
    # POS-1 (12-10): the window counter's floor on a plain windowed ARM (lane_cert.win_edge_floors:
    # no HIT before lo, so the edge path's successor is that far out -- the chip's, from the image)
    for l in lanes:
        for w, gp in LC.win_edge_floors(img, l).items():
            if w in graphs[l][2]:
                graphs[l][2][w] = [max(graphs[l][2][w][0], gp)] + graphs[l][2][w][1:]
    for l, pg in (premise_gaps or {}).items():
        for w, gp in pg.items():
            if l in graphs and w in graphs[l][2]:
                graphs[l][2][w] = [max(graphs[l][2][w][0], gp)] + graphs[l][2][w][1:]
    return graphs


#: must-fire switch (gate_lane_cert M_LC_FT_WINDOW_OFF): the K6P window not checked
FT_WINDOW_MUT = False


def ft_window_drop(graphs, I):
    """{lane: {word}}: the FT words (PC+1, PC+2) whose run theorem's window premise can fail.
    K6P (12-06): pc1_heldP6 / pc1_readyP6 / ready_ft_edge_tagP6 hold on the RTL-side run
    (ArmP's latches on K6's step) over a window where every armed lane is FT-latched with a
    timeout and no edge offset, nothing is halted, no lane parks and no watchdog fires
    (EngBP.FTWin, hpk, hwd). The FT lane itself is armed by its FT ARM through the window; so the
    window holds wherever no OTHER lane carries a non-FT ARM (a plain end, or a timed plain ARM's
    halt), a HALF FT ARM (its edge rebases inside the window), or a self-clocked SHIFT / SHIFTIN
    (an open-drain HIGH phase parks; the watchdog fires only on a parked lane). The ARM's own
    HALF (POS-4) is covered: ready_ft_edge_tagP6H (12-06)."""
    if FT_WINDOW_MUT or "ft_window" in COND_OFF:
        return {}

    def half_ft(x):
        return bool(x["op"] == I.OP_ARM and x["mod"] & I.ARM_MOD_FT
                    and x.get("count", 0) & I.ARM_CNT_HALF)

    def bad(z):
        for x, _s in graphs[z][0].values():
            if x["op"] == I.OP_ARM and not x["mod"] & I.ARM_MOD_FT:
                return True
            if half_ft(x):
                return True
            if x["op"] in (I.OP_SHIFT, I.OP_SHIFTIN) and x.get("level") == I.SELF_CLOCKED:
                return True
        return False
    badl = {z for z in graphs if bad(z)}
    out = {}
    for l in graphs:
        g = graphs[l][0]
        fp = LC.ft_paths(g, I)
        if fp and badl - {l}:
            out[l] = {w for c1, c2 in fp.values() for w in (c1, c2)}
        # an FT ARM with HALF (POS-4) on its own lane is in: its edge is ready_ft_edge_tagP6H
        # (K6's step, then the rebase past the flush), its timeout path is K6's step (no edge,
        # no rebase: FTWin). Another lane's HALF FT edge inside the window rebases: bad above
    return out


def _slot_sets(graphs, I, k, ready):
    """the guaranteed slot's readiness (SLOT set) -> (cw, pre, rf, rentry, ready): the port's
    wait per lane, the slot-ready words (+ the counterfactual `ready`), the K6 refetch drops,
    the per-entry readiness for the certificate, and the words ready on every entry"""
    lanes = sorted(graphs)
    # after the premise gaps: slot_ready's d is the release distance the certificate uses;
    # the port's wait behind older slot requesters (ContendB, FCFS by capture)
    cw = {l: slot_wait(graphs, I, l, k) for l in lanes}
    fw = ft_window_drop(graphs, I)
    pre = {l: set(ready.get(l, ())) | (slot_ready(graphs[l][0], I, SLOT, graphs[l][2], k,
                                                  contend=cw[l]) - fw.get(l, set()))
           for l in lanes}
    rf = {l: refetch_drop(graphs[l][0], I) for l in lanes}
    # K6 (Wilson 11-20): PC+2 ready on its edge entry only, where the timeout path reaches it
    rentry = {l: {c2: {a} for c2, a in rf[l].items() if c2 in pre[l]} for l in lanes}
    return cw, pre, rf, rentry, {l: pre[l] - set(rf[l]) for l in lanes}


def ft_edge_inputs(img, premise_gaps=None, ready=None):
    """{lane: {FALLTHROUGH ARM word: {"edge_ready", "arm_gap"}}} -- the certificate's own inputs
    for the `else continue` drain's closed form (poset compile.drain_closed_form_ft): whether
    PC+2 is ready on its edge entry (the slot's, as _image_budget computes it; never without a
    slot) and the ARM's retiring gap after the premise gaps. Same helpers as _image_budget."""
    I = LC._isa()
    k = PC.load()
    lanes = sorted(I.lane_programs(img))
    graphs = _graphs(img, lanes, premise_gaps, LC.premises(k), I)
    pre = _slot_sets(graphs, I, k, ready or {})[1] if SLOT else {l: set() for l in lanes}
    return {l: {a: {"edge_ready": c2 in pre[l], "arm_gap": graphs[l][2][a][-1]}
                for a, (_c1, c2) in LC.ft_paths(graphs[l][0], I).items()}
            for l in lanes}


def image_budget(img, iters=80, premise_gaps=None, ready=None, win_decl=None):
    """The certificate with the window response bound (RespWinN.wb_bound_win_n), and, when that
    finds none, with the EDF response bounds (RespEdfClose.wb_close_edf, Wilson 11-15): one
    scheme per image, so each certificate rests on one closure theorem. The record's images
    certified by the window scheme keep their numbers.
    ⭐ 12-20 THE NAMED MASTER PREMISES, BY DEFAULT (Nate's go; Wilson 11-15 call 1): with
    `premise_gaps` None, an image that DECLARES its Pico SPI master (program_a2.T_EXT_HZ) takes
    the measured master premises' gaps on its SPI-target lanes (spi_premise.premise_gaps: SCK
    period / half, t_CSS -- in a witnessed mode only), the SCK arming check is applied to the
    certificate (spi_premise.refusal: a negative margin leaves no B), and the result names the
    premises (`premises`: the IDs + per-lane figures, which the record and the stamp keep). So
    the record, the stamp and every live re-derivation read ONE certificate. An explicit
    `premise_gaps` ({} = image-only) is used as given, with no arming check (drain_table's
    counterfactual columns, the compiler's own spec premises)."""
    sp = None
    if premise_gaps is None and not SPI_PREMISE_MUT:
        import spi_premise as SP
        sp = SP.premise_gaps(img)
        premise_gaps = sp["gaps"]
    r = _image_budget(img, iters, premise_gaps, ready, "window")
    if r["B"] is None and not EDF_MUT:
        r2 = _image_budget(img, iters, premise_gaps, ready, "edf")
        r = (dict(r, reason="%s; EDF response bounds: %s" % (r["reason"], r2["reason"]))
             if r2["B"] is None else r2)
    # DEF-16 (12-06): ONE verdict with the stamp (Wilson 11-15) -- a v2 word lane_cert refuses
    # (a recovered receive below d = 34, an undeclared bus premise, a CAN ACK or a window outside
    # its bound) leaves no finite B; the lanes' numbers stay, for the report
    # POS-1 (12-10): `win_decl` is the compiler's declared window per windowed ARM (lane_cert
    # win_problems' `decl`), from the spec; None for every image of record (unchanged)
    v2 = LC.v2_problems(bytes(img), win_decl)
    if v2 and r["B"] is not None:
        r = dict(r, B=None, reason="lane_cert v2: %s" % "; ".join(v2[:2]))
    if sp is not None and sp["ids"] and r["B"] is not None:
        import spi_premise as SP
        why = SP.refusal(sp, r)
        if why:
            r = {"B": None, "reason": why, "lanes": {}}
        else:
            r = dict(r, premises=SP.summary(sp, r))
    if sp is not None and sp["notes"] and r["B"] is None:
        r = dict(r, reason="%s [%s]" % (r["reason"], "; ".join(sp["notes"])))
    return r


def _image_budget(img, iters=80, premise_gaps=None, ready=None, scheme="window"):
    """{'B': int or None, 'reason': str, 'lanes': {lane: {...}}} for `img`.
    `premise_gaps` {lane: {ARM word: cycles}}: a NAMED peer premise (model/premises.py,
    Wilson 11-15 call 1) -- the earliest the ARM's edge can come after its release, so its
    successor's release gap is at least that (ArmSplit.arm_release_bus: released at E + 1).
    `ready` {lane: {word}}: the prefetch counterfactual (lane_cert.certificate). Both default
    to none HERE; image_budget (the record's entry point) fills `premise_gaps` with the measured
    master premises when the image declares one (12-20) and never passes `ready`."""
    premise_gaps = premise_gaps or {}
    ready = ready or {}
    I = LC._isa()
    k = PC.load()
    prem = LC.premises(k)
    progs = I.lane_programs(img)
    lanes = sorted(progs)
    usb = PC.usb_receive_live(I.lane_reach(img), I)
    if scheme == "edf" and usb:
        # one closure theorem per image: wb_close_edf needs EVERY lane, the USB lane included,
        # to meet its conditions; the USB lane's bound is PrioResp's, so a USB image is not
        # certified by the EDF scheme
        return {"B": None, "reason": "not applied to a USB image (the USB lane's response is "
                "PrioResp's; one closure theorem per image)", "lanes": {}}
    if SLOT and SLOT > k["slot_depth"] and not DEPTH_MUT:
        # Wilson 11-17: depth above the buffer's has no theorem (READY_RULES depth_gt2,
        # counterfactual); the certificate refuses it outright rather than drop its words
        return {"B": None, "reason": "slot depth %d > slot_depth %d: no theorem (counterfactual "
                "only, never certified)" % (SLOT, k["slot_depth"]), "lanes": {}}
    graphs = _graphs(img, lanes, premise_gaps, prem, I)
    # Wilson 11-24 (option 3 ENFORCED): an image that could reach the renaming's excluded cases
    # (a) hnpf / (b) hsrn is refused here -- static, before any certificate (ft_premise_rows)
    # agent 1 / Wilson 11-24: a nested FT ARM (at another's PC+1 / PC+2) is refused -- the RTL
    # mishandles it and the spec engine's siss premise does not cover it (check 27)
    why = ft_nest_reason(graphs, I)
    if why:
        return {"B": None, "reason": why, "lanes": {}}
    st_rows = ft_premise_rows(graphs, I, k)
    for which in ("hnpf", "hsrn"):
        why = ft_premise_reason(st_rows, which)
        if why:
            return {"B": None, "reason": why, "lanes": {}}
    cw = {l: 0 for l in lanes}
    rentry = {}
    labels = []
    if SLOT:
        # Wilson 11-19: a spare-possible ARM's words are refused while their spare-capture rule
        # is not proved; a figure where the refusal acted carries the label
        if any(r in SPARE_BASE and READY_RULES[r]["status"] != "proved" for l in lanes
               for _a, _w, r in slot_ready_tagged(graphs[l][0], I, SLOT, graphs[l][2], k)):
            labels.append(SPARE_LABEL)
        cw, pre, rf, rentry, ready = _slot_sets(graphs, I, k, ready)
    usb_n, usb_rmax = 0, None

    def _usb_load(Bu):
        """the USB lane's figures (lane_cert.full_report) at its own port budget Bu (a2/dstar,
        ruling (b): the other lanes' slot fetches); a refusal dict, or the figures"""
        with contextlib.redirect_stdout(io.StringIO()):
            ufails = LC.full_report(img, "image", B_usb=Bu)
        last = LC.full_report.last
        # the USB lane's own report lists its failures (an arm_sop armed after the host's
        # earliest SOP, a late first sample, the turnaround, ...): any one of them means its
        # certificate's premises fail, so the image is not certified (found 11-15: usbbuf_usb and
        # usbrx_main armed their SOP ARM at EOP + 417 / 311 against TIPD 78 and stayed certified)
        if ufails and not USBFAIL_MUT:
            return {"B": None, "reason": "USB lane: lane_cert report fails%s: %s"
                    % (" at its slot budget %d" % Bu if Bu else "",
                       "; ".join(sorted({"%s (%s)" % (w, sch) for sch, w in ufails}))[:200]),
                    "lanes": {}}
        if last.get("br1_B") is None:
            return {"B": None, "reason": "USB lane: no certificate", "lanes": {}}
        ug_, ugaps_, ulat_ = last["usb_graph"]
        return {"usb_n": last["usb_refills"], "usb_rmax": last["usb_maxRr"], "usb_R": last["usb_R"],
                "ug": ug_, "ugaps": ugaps_, "ulat": ulat_,
                "usb_late": max(ulat_.values()) if ulat_ else 0,
                "usb_rx_late": last.get("usb_rx_late", 0),
                "usb_arm_margin": min(last.get("arm_margins") or [0])}

    Bu = 0      # the USB lane's own port budget (CHARGE_SLOT: the other lanes' slot fetches)
    if usb:
        U = _usb_load(Bu)
        if "B" in U:
            return U
        usb_n, usb_rmax, usb_R = U["usb_n"], U["usb_rmax"], U["usb_R"]
        ug, ugaps, ulat = U["ug"], U["ugaps"], U["ulat"]
        graphs[I.USB_LANE] = (ug, None, ugaps)
        usb_late, usb_rx_late, usb_arm_margin = U["usb_late"], U["usb_rx_late"], U["usb_arm_margin"]
    generic = [l for l in lanes if not (usb and l == I.USB_LANE)]
    # ⭐ PER-VICTIM BRANCH-1 BUDGET (POS-1 item 2, 12-10). hB, the premise every lane's lateness
    # bound takes (GapRun / K6Wait.chargeSumT6), caps chargeSum y: the branch-1 refills granted to
    # lanes OTHER than y (Port.charge: `w ≠ y`; BufEng.chargeB alike). The image-wide count
    # charged each lane for its own late words too -- sound, never required: a lane's own
    # branch-1 refill is the fetch it waits for. BV[y] counts the other lanes' late words per
    # 23 + BV[y] window (Br1Sep). The image's B (A2, the record, the stamp) is max over BV: each
    # lane's own budget is <= it. Must-fire switch BR1_SELF_MUT: the self-count restored.
    B = k["l_refill"] * usb_n
    BV = {l: B for l in generic}
    R = {l: k["R_base"] for l in generic}
    SB = {l: 0 for l in generic}          # the guaranteed slot's charge on lane l (per victim)
    # the certificate's trace (Wilson 11-17, check 10 end to end): calls to the timeout rule
    # (slot_timeout_drop) made inside the certificate loop
    tcalls = 0
    for _ in range(iters):
        lat, rmax = {}, {}
        for l in generic:
            g, preds, gaps = graphs[l]
            # a FALLTHROUGH ARM on a generic lane (the poset compiler's `else continue`):
            # as on the USB lane (lane_cert.full_report) -- the edge flushes, so PC+2's head is
            # valid by its release + flush_refill_late + B (FlushLate.flush_head_late); the
            # timeout's decision only disarms, so PC+1 waits one more decision (disarm_noDec)
            fts = LC.ft_paths(g, I)
            Bl = BV[l] + SB[l]
            floor = {c2: LC.ft_flush_late(Bl) for _c1, c2 in fts.values() if c2 in g}
            xr = {c1: 1 for c1, _c2 in fts.values() if c1 in g}
            while True:
                cert = LC.certificate(g, preds, gaps, k, Bl, 0, floor=floor, xr=xr, rbase=R[l],
                                      ready=ready.get(l), ready_entry=rentry.get(l))
                if cert is None:
                    return {"B": None, "reason": "lane %d: no lateness certificate at B = %d%s"
                            % (l, Bl, " (slot charge %d)" % SB[l] if SB[l] else ""), "lanes": {}}
                # a FALLTHROUGH timeout word is ready only while T >= FILL + L (its ARM's
                # certified lateness); dropping a ready word only raises lateness, so this ends
                drop = set()
                if SLOT:
                    tcalls += 1
                    drop = slot_timeout_drop(g, I, ready.get(l, set()), cert[0], k,
                                             contend=cw[l], rr=cert[2], charge=Bl)
                if not drop:
                    break
                ready[l] = set(ready[l]) - drop
            lat[l] = cert[0]
            rmax[l] = max(cert[2].values())
        if usb:
            rmax[I.USB_LANE] = usb_rmax
        Rn = {}
        for y in generic:
            if scheme == "edf":
                ds = {l: I.read_header(img, l)["dsched"] for l in lanes}
                lmax = {l: max(lat[l].values()) for l in generic}
                Re = _edf_R(y, lanes, graphs, rmax, lmax, ds)
                if Re is None:
                    return {"B": None, "reason": "lane %d: no EDF span meets ds + Q - L" % y,
                            "lanes": {}}
                Rn[y] = Re
                continue
            K = k["lemmaA_window"]
            for _ in range(60):
                M = 0
                for l in lanes:
                    if l == y:
                        continue
                    g, _p, gaps = graphs[l]
                    m = _decisions(g, gaps, K, rmax[l])
                    if m is None:
                        return {"B": None, "reason": "lane %d: decided too often for any window "
                                "(response of lane %d unbounded)" % (l, y), "lanes": {}}
                    M += m
                Kn = 3 * M + _disarm_S(y, lanes, graphs, rmax, K) + 3
                if Kn == K:
                    break
                K = Kn
            Rn[y] = K - 1
        late = sum(LC.br1_window_count(graphs[l][0], graphs[l][2], lat[l], 23 + B) for l in generic)
        late_v = {y: sum(LC.br1_window_count(graphs[l][0], graphs[l][2], lat[l], 23 + BV[y])
                         for l in generic if l != y or BR1_SELF_MUT) for y in generic}
        if usb and late:
            return {"B": None, "reason": "a non-USB lane is late beside the USB receive (its refills "
                    "would charge the USB lane: not covered)", "lanes": {}}
        SBn = {l: 0 for l in generic}
        Bun = Bu
        # ⭐ a2/dstar (Nate's ruling (b), 12-24): the slot's CHARGE is on whatever SLOT says (the
        # RTL always runs the slot, EN_SLOTBUF = 1, and every ARM capture raises a request for
        # its next words); SLOT now gates only the readiness CREDIT. M_LC_SLOT_CHARGE_OFF:
        # CHARGE_SLOT = False restores the slot-less B (gate_lane_cert check 13s must go red).
        if SLOT or CHARGE_SLOT:
            fpa = SLOT_PER_ARM if SLOT_PER_ARM is not None else k["slot_fetches_per_arm"]
            per = {l: slot_fetch_bound(fpa, graphs[l][0], graphs[l][2], lat[l],
                                                      23 + BV[l] + SB[l], I) for l in generic}
            if usb and any(per.values()) and not CHARGE_SLOT:
                return {"B": None, "reason": "guaranteed slot: a non-USB lane's ARM fetches "
                        "beside the USB receive (they would charge the USB lane: not covered)",
                        "lanes": {}}
            if usb and CHARGE_SLOT:
                # the USB lane is charged the other lanes' slot fetches in ITS window 23 + Bu
                # (K6SlotCharge.hB_of_counts: L_REFILL per fetch; its branch 1 goes first,
                # sq_yield, so only its round-robin refills wait behind the slot)
                Bun = k["slot_charge"] * sum(
                    slot_fetch_bound(fpa, graphs[l][0], graphs[l][2], lat[l],
                                           (23 + BV[l] + SB[l]) if SLOT_CHARGER_WINDOW
                                           else 23 + Bu, I)
                    for l in generic)
            if usb:
                # the USB lane's ARMs fetch through the slot too (their cost is charged; no
                # readiness is claimed for them: the USB lane's figures are full_report's)
                per[I.USB_LANE] = slot_fetch_bound(fpa, ug, ugaps, ulat, 23 + B, I)
            # Slot.chargeS_le: SLOT_CHARGE per fetch for another lane (proof_constants).
            # a2/dstar (12-24): counted in the VICTIM's window 23 + BV[y] + SB[y] -- the window
            # its hB is over (K6SlotCharge.hB_of_counts) -- not each charger's own window
            def _per_at(W):
                pw = {l: slot_fetch_bound(fpa, graphs[l][0], graphs[l][2], lat[l], W, I)
                      for l in generic}
                if usb:
                    pw[I.USB_LANE] = slot_fetch_bound(fpa, ug, ugaps, ulat, W, I)
                return pw
            if SLOT_CHARGER_WINDOW:
                SBn = {y: k["slot_charge"] * sum(n for z, n in per.items() if z != y or SLOT_SELF)
                       for y in generic}
            else:
                SBn = {y: k["slot_charge"] * sum(n for z, n in _per_at(23 + BV[y] + SB[y]).items()
                                                 if z != y or SLOT_SELF)
                       for y in generic}
        BVn = {y: k["l_refill"] * (late_v[y] + usb_n) for y in generic}
        Bn = max(BVn.values()) if BVn else k["l_refill"] * usb_n
        if usb and Bun != Bu:
            # the USB lane's figures at its new slot budget; the fixpoint goes round again
            if Bun > LIMIT:
                return {"B": None, "reason": "USB lane: no finite slot budget (%d)" % Bun,
                        "lanes": {}}
            Bu = Bun
            U = _usb_load(Bu)
            if "B" in U:
                return U
            usb_n, usb_rmax, usb_R = U["usb_n"], U["usb_rmax"], U["usb_R"]
            ug, ugaps, ulat = U["ug"], U["ugaps"], U["ulat"]
            graphs[I.USB_LANE] = (ug, None, ugaps)
            usb_late, usb_rx_late = U["usb_late"], U["usb_rx_late"]
            usb_arm_margin = U["usb_arm_margin"]
            B, BV, R, SB = Bn, BVn, Rn, SBn
            continue
        if Bn == B and BVn == BV and Rn == R and SBn == SB:
            out = {}
            for l in generic:
                ag = arm_gate(img, l, graphs[l], lat[l], I)
                gated = {w for w, m in ag.items() if m >= 0}
                out[l] = {"R": R[l], "late_words": sorted(w for w, v in lat[l].items() if v),
                          "max_late": max(lat[l].values()),
                          # the plain-lane split (NopSplit.ord_late_free) and the arming
                          # premise (ArmSplit, arm_gate): lateness over the words that touch a
                          # pin, less the ARMs whose arming check holds
                          "max_late_pin": max([v for w, v in lat[l].items()
                                               if not no_pin(graphs[l][0][w][0], I)
                                               and w not in gated] or [0])}
                if SLOT or CHARGE_SLOT:
                    out[l]["slot_B"] = SB[l]
                # the lane's whole port budget, the B its certificate ran at (check 13s)
                out[l]["B_lane"] = BV[l] + SB[l]
                if ag:
                    out[l]["arm_margin"] = min(ag.values())
                # per word (the poset compiler's arming check reads it; not in the record)
                out[l]["lat"] = dict(lat[l])
                # the theorem this lane's R rests on (R_RULES; not in the record)
                out[l]["r_rule"] = r_rule(graphs[l][0], I, scheme)
            # an R with no proved theorem (EDF on a lane flushed at its own edges) is not
            # certified: the same rule as READY_RULES' owed words (Wilson 11-18)
            owed = sorted((l, v["r_rule"]) for l, v in out.items()
                          if R_RULES[v["r_rule"]]["status"] != "proved")
            if owed:
                return {"B": None, "reason": "lane %d: R rests on %s (owed: no proved response "
                        "bound for a lane flushed at its own edges under this scheme)" % owed[0],
                        "lanes": {}}
            # a UART-shaped lane whose ARM may be armed AFTER the next start edge can be seen
            # misses that frame: its certificate's premise (ArmSplit's hedge) fails, so the image
            # is not certified (found 11-15: a pre-ARM pad of 70 gave margin -3 and still J 1)
            neg = sorted((v["arm_margin"], l) for l, v in out.items() if v.get("arm_margin", 0) < 0)
            if neg and not ARMMARGIN_MUT:
                m, l = neg[0]
                return {"B": None, "reason": "lane %d: UART arming margin %d < 0 -- the ARM may be "
                        "armed after the next start edge can be seen (branch_budget.arm_gate)"
                        % (l, m), "lanes": {}}
            if usb:
                # the word-class split (ArmSplit.arm_release_bus): receive words carry their own
                # lateness; an ARM word's lateness shows only in its arming check's margin
                # R: the USB lane's certified response past its lateness (Wilson 11-15, R_usb;
                # lane_cert: max over words of Rr - L, Rr from PrioResp.prio_resp)
                out[I.USB_LANE] = {"R": usb_R, "late_words": None, "max_late": usb_late,
                                   "max_late_rx": usb_rx_late, "arm_margin": usb_arm_margin,
                                   "slot_B": Bu, "B_lane": Bu}
            # (c) hsurv with the certified lateness (Wilson 11-24, ft_premise_rows): the timeout's
            # room for PC+1 on every FT ARM, the USB lane's included
            lat_all = {l: lat[l] for l in generic}
            if usb:
                lat_all[I.USB_LANE] = ulat
            ft_rows = ft_premise_rows(graphs, I, k, lat_all)
            why = ft_premise_reason(ft_rows, "hsurv")
            if why:
                return {"B": None, "reason": why, "lanes": {}}
            # ⭐⭐ the SDA hold, unconditional (Nathan 12-27; HOLD_THMS): every image with an
            # open-drain clocked lane, late or not, before 1.6a
            rrm = {l: R[l] + max(lat[l][w] + (1 if w in {c1 for c1, _c2 in
                                                        LC.ft_paths(graphs[l][0], I).values()}
                                               else 0) for w in lat[l])
                   for l in generic}
            if usb:
                rrm[I.USB_LANE] = usb_rmax
            hm = hold_margins(img, graphs, rrm, I)
            for l, v in hm.items():
                out[l]["hold_margin"] = v[0]
            why = hold_refusal(hm)
            if why:
                return {"B": None, "reason": why, "lanes": {}}
            # 1.6a with the certified lateness in J (Wilson 11-15): one verdict with the stamp
            why = queue_refusal(img, B, out)
            if why:
                # ⛔ THE NUMBERS THAT PRICED THE REFUSAL ARE KEPT (Wilson 11-21): B and the
                # lanes 1.6a read, so the admissibility gate reads the SAME J (queue_entry)
                # instead of judging at J = 1. B stays null: the image is not certified.
                if why.startswith(QUEUE_FAIL):
                    return {"B": None, "reason": why, "lanes": {}, "queue_B": B,
                            "queue_lanes": record_lanes(out)}
                return {"B": None, "reason": why, "lanes": {}}
            return {"B": B, "reason": "certified" if scheme == "window" else
                    "certified (EDF response bounds, K6Edf.closeA_joint_rel_edf)", "lanes": out,
                    "timeout_rule_calls": tcalls, "labels": labels, "ft_premises": ft_rows}
        if Bn > LIMIT or any(v > LIMIT for v in Rn.values()):
            return {"B": None, "reason": "no finite B (B %d -> %d, max R %d)"
                    % (B, Bn, max(Rn.values())), "lanes": {}}
        B, BV, R, SB = Bn, BVn, Rn, SBn
    return {"B": None, "reason": "no fixpoint in %d rounds (B %d)" % (iters, B), "lanes": {}}


def lane_j(entry, lane):
    """A lane's dispatch jitter from a certified record entry (gen_branch_budget): 1 + its
    largest certified per-word lateness (GapRun.head_late_gap; J = 1 exactly when no word of the
    lane is late). None when the image has no finite B (A2-UNCERTIFIED)."""
    if entry.get("B") is None:
        return None
    ln = entry.get("lanes", {}).get(str(lane), entry.get("lanes", {}).get(lane))
    return None if ln is None else 1 + ln["max_late"]


def lane_j_pin(entry, lane):
    """A lane's OBSERVABLE dispatch jitter (Wilson 11-15, the plain-lane split, NopSplit): 1 +
    its largest certified lateness over the words that touch a pin -- a no-pin word's
    lateness reaches no sample and no later release. None if not recorded / no finite B."""
    if entry.get("B") is None:
        return None
    ln = entry.get("lanes", {}).get(str(lane), entry.get("lanes", {}).get(lane))
    return None if ln is None or ln.get("max_late_pin") is None else 1 + ln["max_late_pin"]


def lane_j_rx(entry, lane):
    """The USB lane's receive-word jitter (Wilson 11-14, the word-class split, ArmSplit): 1 + the
    largest certified lateness over its receive words; None if not recorded / no finite B."""
    if entry.get("B") is None:
        return None
    ln = entry.get("lanes", {}).get(str(lane), entry.get("lanes", {}).get(lane))
    return None if ln is None or ln.get("max_late_rx") is None else 1 + ln["max_late_rx"]


if __name__ == "__main__":
    sys.path.insert(0, os.path.join(HERE, "a2"))
    import image_universe as U
    import program_a2 as P
    for name, img in U.images():
        bl = P.branch_lanes(img)
        if not bl:
            continue
        r = image_budget(img)
        print("%-28s branch lanes %-10s B = %-5s %s" % (name, ",".join(map(str, bl)),
              r["B"] if r["B"] is not None else "-", r["reason"]))
