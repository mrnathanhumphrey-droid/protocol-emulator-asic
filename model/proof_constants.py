"""proof_constants -- the proof's thresholds, DERIVED from the primitives in
lean/JLane/proof_constants.json (Wilson 11-12: one source, never typed).

    R_usb             = R_base + dispatch_cycles * usb_extra_decisions        (17)
    noWB_min          = R_usb + dispatch_cycles                                (20)
    dstar_retire      = R_base + pending_slack     (no re-anchoring lane)      (39)
    dstar_retire_usb  = R_usb + pending_slack      (co-resident with USB)      (42)
    rean_floor(d)     = rean_pipe + d // rean_halving                          (23 at d = 40)

The Lean side pins every value with an `rfl` lemma (Params.lean); gate_lean_build compares.
"""
from __future__ import annotations

import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
PATH = os.path.join(os.path.dirname(HERE), "lean", "JLane", "proof_constants.json")


def load(path=PATH):
    with open(path) as fh:
        k = {a: b for a, b in json.load(fh).items() if not a.startswith("_")}
    k["R_usb"] = k["R_base"] + k["dispatch_cycles"] * k["usb_extra_decisions"]
    k["noWB_min"] = k["R_usb"] + k["dispatch_cycles"]
    k["dstar_retire"] = k["R_base"] + k["pending_slack"]
    k["dstar_retire_usb"] = k["R_usb"] + k["pending_slack"]
    # Wilson 11-13: the USB lane's D_sched must sit this far below every other live lane's
    # for J <= 2 (EdfUsb.lean usb_wins / usb_j2: a lane beating the ready USB lane would have
    # waited more than R_usb). Sufficient, worst case; 9 measured on one periodic config.
    k["usb_deadline_margin"] = k["R_usb"]
    # Wilson 11-13, revised no-stall ruling (UsbNoStall.lean usb_nostall / usb_br1_window): the
    # USB lane may take branch 1 on any retirement; at most usb_br1_per_window of them in any
    # 23 + br1_budget window (proved), each costing another lane's refill one l_refill (read:
    # SCAN -> REQ -> WAIT -> CAP, pe_engine.v l.2703).
    k["dstar"] = k["n_lanes"] * k["l_refill"]
    k["br1_budget"] = k["usb_br1_per_window"] * k["l_refill"]
    # Wilson 11-14: the co-resident spacing is what the certificate requires -- the response
    # bound the other lanes get with the USB program co-resident (usb_other_R, CERTIFIED: written
    # by model/gen_cert_constants.py from lane_cert on test/usbdev.py, checked current by
    # gate_lane_cert) + the pending slack + the branch-1 budget (usb_nostall's d >= R + 25 + B)
    k["coresident_usb"] = k["usb_other_R"] + k["pending_slack"] + k["br1_budget"]
    k["coresident_min_d"] = k["dstar"] + k["br1_budget"]
    # The head-valid slack (Params.HEAD_SLACK): a pending refill is at most R + pending_slack + B
    # past its release, so a head is valid when the next release is strictly later -- the 26 of
    # every head-valid condition (R + 26 + B); head_slack + dstar is condition F's 46.
    k["head_slack"] = k["pending_slack"] + 1
    # PrioResp.prio_resp with an on-time head: decided at the first idle cycle, within
    # dispatch_cycles - 1 (idle3) -- the USB lane's response Rr = 2 (Params.USB_RR_ON_TIME)
    k["usb_rr_on_time"] = k["dispatch_cycles"] - 1
    # Wilson 11-14, the corrected next-SOP requirement (Params.SOP_FETCH_SLACK): the first receive
    # word after arm_sop is on time iff arm_sop's gap before the SOP + the half-bit nop's gap
    # >= sop_fetch_slack + B (GapRun HN with Z = Rr). lane_cert.next_sop_fetch_deadline turns it
    # into the arm_sop retirement deadline after the EOP.
    k["sop_fetch_slack"] = k["usb_rr_on_time"] + k["head_slack"]
    # The RTL's branch-wait floor, BR_W_MIN = N_LANES*4 + (N_LANES-1)*3 + 1 (pe_engine.v l.743,
    # read; pe_isa.BR_W_MIN mirrors it), from the primitives.
    k["br_w_min"] = (k["n_lanes"] * k["l_refill"] + (k["n_lanes"] - 1) * k["dispatch_cycles"]
                     + 1)
    # OptRun.lean head_late_optA, condition D (Rn + 26 + B <= Wn + LD) at Rn = R_base,
    # Wn = br_w_min: the word after a branch may be LD = br_succ_late + B late.
    k["br_succ_late"] = k["R_base"] + k["head_slack"] - k["br_w_min"]
    # Wilson 11-13, INTERIM until the dispatcher fix (b'): under the shipped scheduler that
    # lateness is a dispatcher-wide stall, J = 1 + LD at B = br1_budget (OptRun.lean
    # j_interim_D). Quoted by agent 1's run_branch_check.
    k["j_interim_head_late_optA"] = 1 + k["br_succ_late"] + k["br1_budget"]
    # FlushLate.flush_head_late: a flushed lane's head is valid by release + this + B (the port's
    # l_refill - 1 cycles back to clean, restart_hit's one-pass window 23 + B, less flush -> release)
    k["flush_refill_late"] = (k["l_refill"] - 1) + 23 - 1
    # Slot.lean (Wilson 11-16, the guaranteed slot): slot_wait_bound -- a held slot request is
    # issued within slot_wait_base + slot_charge x (USB receive issues meanwhile): the in-flight
    # refill's remaining cycles (rem, SCAN -> REQ -> WAIT -> CAP) and one refill per USB issue;
    # chargeS_le -- a fetch for another lane costs a lane one refill (per victim)
    k["slot_wait_base"] = k["l_refill"] - 1
    k["slot_charge"] = k["l_refill"]
    # Slot.lean P1b (Wilson 11-16): the slot-served word after an ARM captured into its lane's
    # empty head is valid at c + fill; the successor's earliest release is the ARM's earliest
    # writeback (c + dispatch_cycles) + arm_retire_gap (ArmRetire.arm_release_ge). The margin:
    # through the scan (raise at capture) fill = 1 + l_refill; issued at capture fill = l_refill
    k["p1b_margin_scan"] = k["dispatch_cycles"] + k["arm_retire_gap"] - (1 + k["l_refill"])
    k["p1b_margin_direct"] = k["dispatch_cycles"] + k["arm_retire_gap"] - k["l_refill"]
    # FlushKeep.lean (Wilson 11-17): a FALLTHROUGH ARM's edge word (fetched first) against the
    # edge path's earliest release c + dispatch + 1 (edge after the writeback) + 1 (release after
    # the edge); through the scan fill = 1 + l_refill, issued at capture (the contract) l_refill
    k["ft_edge_margin_scan"] = k["dispatch_cycles"] + 1 + 1 - (1 + k["l_refill"])
    k["ft_edge_margin_direct"] = k["dispatch_cycles"] + 1 + 1 - k["l_refill"]
    # ContendB.lean (Wilson 11-17): under FCFS by capture, each older slot requester delays a
    # waiting lane by its two fetches' port time (slot_wait_fcfs_two)
    k["contend_per_lane"] = k["slot_depth"] * k["slot_charge"]
    # Buf.lean (Wilson 11-16, always two): slot_depth words fetched per ARM, each a read charged
    # to the other lanes; the second word's margin when PC+1 is itself an ARM (m1 / m3): its
    # earliest release c + (dispatch + gap) + (dispatch - 1) + gap against fetch 2's word at
    # c + 1 + 2 l_refill (scan) / c + 2 l_refill - 1 (at capture)
    k["slot_fetches_per_arm"] = k["slot_depth"]
    rel2 = 2 * (k["dispatch_cycles"] + k["arm_retire_gap"]) - 1
    k["p1b2_margin_arm_scan"] = rel2 - (1 + 2 * k["l_refill"])
    k["p1b2_margin_arm_direct"] = rel2 - (2 * k["l_refill"] - 1)
    # Buf.p1b2_margin_plain_scan's premise (Wilson 11-17): a plain PC+1 released at
    # c + dispatch + gap, PC+2 d later, against fetch 2's word at c + 1 + 2 l_refill -- the
    # margin d - this is >= 0 only from this d up (4 today; branch_budget.slot_ready reads it)
    k["p1b2_plain_min_d"] = (1 + 2 * k["l_refill"]) - (k["dispatch_cycles"] + k["arm_retire_gap"])
    # Buf.P1B2_FILL_SCAN: fetch 2's word valid at c + 1 + 2 l_refill (through the scan); the
    # FALLTHROUGH timeout word's premise (p1b2_margin_timeout_scan) is FILL + L <= T
    k["p1b2_fill_scan"] = 1 + 2 * k["l_refill"]
    if k["p1b2_margin_arm_scan"] < 0:
        raise ValueError("proof_constants: the second word through the scan has a negative "
                         "margin %d" % k["p1b2_margin_arm_scan"])
    if k["p1b_margin_scan"] < 0:
        raise ValueError("proof_constants: P1b through the scan has a negative margin %d"
                         % k["p1b_margin_scan"])
    # the A2 export at the RTL floor and the USB budget (OptRun.branch_j_interim: = the interim J)
    k["branch_j_wmin"] = 1 + max(k["R_base"] + k["head_slack"] + k["br1_budget"] - k["br_w_min"], 0)
    if k["coresident_usb"] < k["coresident_min_d"]:
        raise ValueError("proof_constants: coresident_usb %d no longer implies the co-resident "
                         "delay floor coresident_min_d %d (head_valid_ret's D* + B)"
                         % (k["coresident_usb"], k["coresident_min_d"]))
    return k


def rean_floor(d, k=None):
    k = k or load()
    return k["rean_pipe"] + d // k["rean_halving"]


def _isa():
    import sys
    t = os.path.join(os.path.dirname(HERE), "test")
    if t not in sys.path:
        sys.path.insert(0, t)
    import pe_isa
    return pe_isa


def usb_receive_live(progs, I=None):
    """the USB lane carries a USB receive (a self-timed SHIFTIN with level 1) -- the same
    predicate as pe_isa.usb_problems' `usb_live` (extraction into pe_isa requested, 11-12)"""
    I = I or _isa()
    # takes lane_programs' {lane: (h, [x])} or lane_reach's {lane: (h, [(offset, x)])}; pass
    # lane_reach (12-06): lane_programs stops at the first REARM and under-reads the lane
    return I.USB_LANE in progs and any(
        x["op"] == I.OP_SHIFTIN and x["mod"] & I.MOD_SELF_TIMED and x["level"]
        for x in (e[1] if isinstance(e, tuple) else e for e in progs[I.USB_LANE][1]))


def spacing_of(x, I=None, hdr=None):
    """an action's dispatch spacing: the word's ONE price, pe_isa.dispatch_delay (Wilson 11-22:
    a branch's wait W, SYMDEF's header period, SHIFTI's low 8 bits; 0 = none, skipped). `hdr`:
    the lane's header -- required for SYMDEF, whose delay field is config payload."""
    I = I or _isa()
    if x["op"] == getattr(I, "OP_SYMDEF", None) and hdr is None:
        raise ValueError("spacing_of: a SYMDEF word is priced at its lane header's period; "
                         "pass hdr")
    return I.dispatch_delay(x, hdr or {"t": None})


# ---- A2 exports (agent 1, 11-14), under (b'): functions, never typed numbers ------------------
def branch_ld(B, W, k=None):
    """OptRun.BRANCH_LD: the word after a branch of wait W is at most this late past its release
    (head_late_optA, condition D at R_base; branch_ld_D). B is the branch-1 budget of the image:
    it must be CERTIFIED for that image (head_late_optA's hB) -- no closed form exists from the
    branch waits alone below W = 31 + 4k for k branch lanes (agent 2, 11-14)."""
    k = k or load()
    return max(k["R_base"] + k["head_slack"] + B - W, 0)


def branch_j(B, W, k=None):
    """OptRun.BRANCH_J: the dispatch jitter of a branch lane's post-branch word under (b'),
    1 + branch_ld -- that lane's own (stall_free_bprime: no global stall)."""
    return 1 + branch_ld(B, W, k)


def j1_ok(d, R, B, k=None):
    """THE J = 1 PREMISE, the one generated form (OptRun.head_valid_nonbranch, Wilson / agent 1
    11-14): a lane with NO branch word has its head valid whenever released iff (sufficient)
      * d >= D* + B           (hd), and
      * 2d >= R + head_slack + B   (hNc),
    with d THAT LANE'S OWN per-action (release-to-release) spacing, R ITS OWN response bound and B
    the image's certified branch-1 budget -- never the image-wide minimum spacing, and no C_SVC
    term. Below it no closed form is proved: a lane's J is 1 + its certified lateness
    (branch_budget.lane_j). A branch lane never gets J = 1 from this; its words are covered by the
    per-retirement certificate (head_late_gap)."""
    k = k or load()
    return d >= k["dstar"] + B and 2 * d >= R + k["head_slack"] + B


def j1_dmin(R, B, k=None):
    """the least own spacing j1_ok accepts at response R and budget B"""
    k = k or load()
    return max(k["dstar"] + B, -(-(R + k["head_slack"] + B) // 2))


def branch_w_diag(nbranch, k=None):
    """Wilson 11-14: a DIAGNOSTIC, not a rule -- the branch wait at or above which k branch lanes'
    branch-1 budget converges from the waits alone (one refill per lane per 23 + B window, then
    B = l_refill x k): 2W >= R_base + head_slack + 22 + 2 l_refill k, i.e. W >= 31 + 4k today.
    Named in the compiler's message when an image's per-image certificate finds no finite B."""
    k = k or load()
    return (k["R_base"] + k["head_slack"] + 22 + 2 * k["l_refill"] * nbranch + 1) // 2


def lane_words(img, lane, I=None):
    """[(word index, action dict)] for EVERY word reachable from `lane`'s base: the next word,
    a branch's target, a looping REARM back to the base (a chaining REARM ends the walk).
    pe_isa.lane_programs stops at the first REARM, which under-checks a program with several
    sections reached by branches (usbdev.py's device program); this walks them all."""
    I = I or _isa()
    h = I.read_header(img, lane)
    nwords = (I.STORE_BYTES - I.ACT_BASE) // I.ACT_BYTES
    seen, todo, out = set(), [h["base_word"]], []
    while todo:
        w = todo.pop()
        a = I.ACT_BASE + w * I.ACT_BYTES
        if w in seen or not 0 <= w < nwords or a + I.ACT_BYTES > len(img):
            continue
        seen.add(w)
        x = I._unpack(I.ACT_FIELDS, img[a:a + I.ACT_BYTES], I.ACT_BYTES)
        out.append((w, x))
        if x["op"] == I.OP_REARM:
            continue                      # looping: back to the base (seen); chaining: parks
        todo.append(w + 1)
        if arm_is_ft(x, I):
            todo.append(w + 2)            # a FALLTHROUGH ARM's edge takes PC+2
        if x["op"] in I.BRANCH_OPS:
            todo.append(I.branch_target(x))
    return sorted(out, key=lambda p: p[0])


def arm_is_ft(x, I=None):
    """agent 1's FALLTHROUGH ARM (batch 9c0df0c; ArmFT.lean): ARM `mod[1]` (pe_isa.ARM_MOD_FT).
    Its timeout continues at PC+1, its edge flushes the lane and continues at PC+2. A timed ARM
    WITHOUT the bit still halts the lane (agent 1, 11-14). An ISA with no ARM_MOD_FT has none."""
    I = I or _isa()
    bit = getattr(I, "ARM_MOD_FT", None)
    return x["op"] == I.OP_ARM and bit is not None and bool(x["mod"] & bit)


def ft_rule(I=None):
    I = I or _isa()
    if getattr(I, "ARM_MOD_FT", None) is not None:
        return "read: ARM mod[1] (pe_isa.ARM_MOD_FT)"
    return "none: this ISA has no FALLTHROUGH bit"


def usb_coresident_problems(img, k=None):
    """[problem] for an image that turns on the USB receive and has another lane with a
    positive per-action spacing below coresident_usb (Wilson 11-13, revised no-stall ruling:
    UsbNoStall.lean usb_nostall, hypothesis `CORESIDENT_USB <= P.dly l` for every other live
    lane; coresident_usb = usb_other_R + pending_slack + br1_budget, which also implies the delay
    floor coresident_min_d). Every word reachable from each lane is checked (lane_words).
    THE ONE CHECK: the compiler and gate_admissible_images both call this."""
    I = _isa()
    k = k or load()
    progs = I.lane_reach(img)
    if not usb_receive_live(progs, I):
        return []
    lim, out = k["coresident_usb"], []
    for ln in range(I.N_LANES):
        if ln == I.USB_LANE:
            continue
        hdr = I.read_header(img, ln)
        for w, x in lane_words(img, ln, I):
            s = spacing_of(x, I, hdr)
            if 0 < s < lim:
                out.append("lane %d word %d: spacing %d < %d -- in an image using the USB "
                           "receive, every other lane's per-action spacing must be >= R + "
                           "pending_slack + br1_budget = %d + %d + %d (usb_nostall; R certified by "
                           "lane_cert on the USB program). A lane that needs actions faster than "
                           "%d cycles (fast SPI, for instance) cannot share an image with the USB "
                           "receive" % (ln, w, s, lim, k["usb_other_R"], k["pending_slack"],
                                        k["br1_budget"], lim))
    return out


if __name__ == "__main__":
    for a, b in sorted(load().items()):
        print("%-20s %s" % (a, b))
