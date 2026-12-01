#!/usr/bin/env python3
"""The USB DEVICE's golden, program and bench driver -- shared by
`test/run_usbaddr.py` and `test/run_usbrst.py` (v2 primitive 3, bundle 6;
Wilson 11-09, step 7a). Not a gate itself.

THE GOLDEN is written from the USB 2.0 spec (usb.org usb_20_20240604):
  * packets: SYNC KJKJKJKK = 0x80 LSB first (§8.2), PIDs (Table 8-1), tokens
    ADDR[6:0] ENDP[3:0] CRC5 (§8.4.1), CRC5 G = x^5 + x^2 + 1, register preset
    to ones, the remainder INVERTED and sent MSB first, a good token leaving
    the residual 01100 (§8.3.5.1); CRC16 as run_usbrx's (§8.3.5.2);
    stuffing and NRZI from run_usbrx / run_usbbuf, which built them from §7.1.
  * the CRC5 is checked against the spec's own premises: the residual, and the
    published SETUP-to-address-0 token 2D 00 10.
The device's packets are predicted bit for bit; addresses, READY, the fence
and the reset notice are predicted from the step 7a rules, never from the RTL.

THE PROGRAM (one lane, the USB lane, D- = uio[2], D+ = uio[3]) makes every
decision AFTER a packet ends (Wilson 11-09: a self-timed receive cannot branch
between consecutive bits). Its shape is set by two timing facts:
  * after a SETUP or OUT the host's DATA packet may start 2 bit times after
    the token's EOP, so the receive for it must be ARMED within ~80 cycles:
    the token's PID is decided FIRST (SETUP, then OUT), and its ADDR_OK is
    checked after the DATA packet (ADDR_OK is the most recent TOKEN's verdict);
  * a branch's successor may not be a branch, so decisions are spaced by a
    20-cycle no-op.
An IN is answered on the lane timestamp re-anchored at the token's last bit
(no J wait: the EOP has ended before the IN is decided), ~185 cycles after the
nominal EOP end -- inside 80..260 for any EOP width Table 7-10 allows.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from toolchain import banner, tool       # noqa: E402
import clock                             # noqa: E402
import pe_isa as I                       # noqa: E402
import sim_run                           # noqa: E402
import run_usbrx as U                    # noqa: E402
import run_usbbuf as B                   # noqa: E402

BENCH = "test/tb_usbdev.v"
DM, DP = 2, 3
D = 40
W = I.BR_W_MIN
SPC = 20                      # the no-op between two decisions (d >= 20)
TA = 33                       # the READY branch's wait
TURN_LO, TURN_HI = 80, 260
J_MAX = 2
PID_OUT, PID_IN, PID_SETUP = 0xE1, 0x69, 0x2D
PID_DATA0, PID_DATA1, PID_ACK, PID_NAK = 0xC3, 0x4B, 0xD2, 0x5A


# ---- the golden ------------------------------------------------------------
def crc5_reg(bits):
    """§8.3.5.1's register: preset to ones, shifted toward x^4, G = 00101"""
    c = 0x1F
    for b in bits:
        fb = ((c >> 4) & 1) ^ b
        c = (c << 1) & 0x1F
        if fb:
            c ^= 0x05
    return c


def token_bits(addr, ep, flip=None):
    """the 16 bits after the PID, wire order: ADDR, ENDP (LSB first), then
    the inverted CRC5 MSB first. `flip`: invert that bit index (0..15)"""
    bits = [(addr >> i) & 1 for i in range(7)] + [(ep >> i) & 1 for i in range(4)]
    crc = crc5_reg(bits) ^ 0x1F
    bits += [(crc >> (4 - i)) & 1 for i in range(5)]
    if flip is not None:
        bits[flip] ^= 1
    return bits


def token(pid, addr, ep=0, flip=None, sync=0x80):
    b = token_bits(addr, ep, flip)
    return [sync, pid, sum(b[i] << i for i in range(8)), sum(b[8 + i] << i for i in range(8))]


def data(pid, payload, sync=0x80):
    return [sync, pid] + list(payload) + U.crc16(payload)


def premise_problems():
    out = []
    if token(PID_SETUP, 0)[1:] != [PID_SETUP, 0x00, 0x10]:
        out.append("golden: SETUP to address 0 is %s, the spec's 2D 00 10" % token(PID_SETUP, 0)[1:])
    for a, e in ((0, 0), (5, 0), (5, 1), (0x7F, 0xF), (0x2A, 0x5)):
        if crc5_reg(token_bits(a, e)) != 0b01100:
            out.append("golden: token (%d, %d) leaves residual %s, not 01100" % (
                a, e, bin(crc5_reg(token_bits(a, e)))))
    return out


#: the device's own packets (line bits, D- per bit)
NAK_LINE = B.line_bits([0x80, PID_NAK])
ACK_LINE = B.line_bits([0x80, PID_ACK])
ZLP_LINE = B.line_bits(data(PID_DATA1, []))
DATA_LINE = B.DATA_LINE                          # DATA1 + bundle 5's 8-byte payload
LINES = {"NAK": NAK_LINE, "ACK": ACK_LINE, "ZLP": ZLP_LINE, "DATA": DATA_LINE}


def load(line, ep=0):
    """the RP2040's tag-3 buffer load for one packet"""
    return [(I.buf_len_byte(len(line), ep), I.USB_BUF_Q)] + [(b, I.USB_BUF_Q) for b in B.pack(line)]


def ctl(byte):
    return [(byte, I.USB_CTL_Q)]


def pkt(byts):
    return B.host_packet(byts)


def se0(n, j=True):
    """the host holds SE0 for n cycles, then J for a bit, then releases (a
    keep-alive EOP or a bus reset). The 'EOP end' is the SE0 -> J edge."""
    tr = [(0, 0, 0)]
    if j:
        tr += [(n, 1, 0), (n + D, 2, 2)]
    else:
        tr += [(n, 2, 2)]
    return tr, n


def cut_then_reset(byts, nbits, n_se0):
    """a packet cut after `nbits` line bits by a bus reset's SE0"""
    lv = B.line_bits(byts)[:nbits]
    tr, prev = [(0, 1, 0)], None
    for k, l in enumerate(lv):
        if l != prev:
            tr.append(((k + 1) * D, l, 1 - l))
            prev = l
    t = (len(lv) + 1) * D
    tr += [(t, 0, 0), (t + n_se0, 1, 0), (t + n_se0 + D, 2, 2)]
    return tr, t + n_se0


# ---- the program -----------------------------------------------------------
def _assemble(spec):
    """spec: [(label or None, fn(L) -> bytes)] -> [bytes], labels resolved"""
    L = {}
    for i, (lab, _f) in enumerate(spec):
        if lab:
            L[lab] = i
    return [f(L) for _lab, f in spec]


def device_program(variant=None):
    """the USB lane's program. `variant`: a PROGRAM must-fire --
    'M_SYNC_ABORT_REARM' (the unexpected-PID abort re-arms at once, without
    waiting for the packet's SE0) or 'M_PID_ANY' (a PID that is not SETUP / OUT
    / IN is taken as a SETUP), or 'M_HS_PLAIN' (POS-4's must-fire: the handshake wait after
    our DATA as the plain, windowless ARM it was before 12-01)."""
    nak_s, nak_p = B.pack(NAK_LINE)
    ack_s, ack_p = B.pack(ACK_LINE)
    rx = lambda crc=False: (lambda L: I.act_shiftin_usb(DP, D, 8, crc=crc))
    nop = lambda n: (lambda L: I.act(I.OP_LEVEL, I.PIN_NONE, 0, n))
    top = lambda L: I.act(I.OP_REARM, 0, 1, 20)
    # ⭐ HALF (Wilson 11-14): the ARM rebases to the edge + D/2, so the first
    # SHIFTIN follows it directly and is the ARM's prefetched spare. The
    # nop(D/2) that used to supply the half bit (step 7a §4, corrected) put the
    # first sample two fetches behind the edge -- gap 2's late first sample.
    arm_sop = lambda L: I.act_arm(DP, 1, 0, half=True)      # D+ rising: a packet's first K
    arm_se0 = lambda L: I.act_arm2(DM, DP, 0, 0)            # the packet's EOP
    # QUAL (11-14): the J rise counts only after an SE0 run >= USB_N_J, so a
    # transition glitch inside a packet is not taken for its EOP
    arm_j = lambda L: I.act_arm(DM, 1, 0, qual=True)        # ... and the J after it
    cmp_pid = lambda pid, tgt: (lambda L: I.act_cmp_branch(pid, L[tgt], W, pid=True))
    bit = lambda pin, lvl, tgt, w=W: (lambda L: I.act_branch_bit(pin, lvl, L[tgt], w))
    send = lambda b: (lambda L: I.act_shifti(b, DM, D, pinb=DP))
    eop = [(None, lambda L: I.act_se0(DM, DP, 2 * D)),
           (None, lambda L: I.act_level_pair(DM, DP, 1, D)),
           (None, lambda L: I.act(I.OP_READBIT, DM, 0, 20, pinb=DP, mod=I.MOD_PAIR))]
    if variant == "M_SYNC_ABORT_REARM":
        unx = [("UNX", nop(SPC)), (None, top)]
    elif variant == "M_PID_ANY":
        unx = [("UNX", nop(SPC)), (None, bit(I.UO0, 0, "SET")), (None, top)]
    else:
        unx = [("UNX", arm_se0), (None, arm_j), (None, top)]
    # the token head: wait for a packet, read it as a token (4 bytes), decide on its PID
    head = lambda: ([(None, arm_sop)] + [(None, rx())] * 4 +
                    [(None, cmp_pid(PID_SETUP, "SET")), (None, nop(SPC)),
                     (None, cmp_pid(PID_OUT, "OUT")), (None, nop(SPC)),
                     (None, cmp_pid(PID_IN, "IN"))] + [(None, f) for _l, f in unx])
    # ⛔⛔ AFTER OUR ACK / NAK, THE HOST'S NEXT PACKET MAY START 2 BIT TIMES AFTER OUR
    # EOP (TIPD, §7.1.18.1; agent 2's deadline: the packet ARM retires <= 78 cycles
    # after the SE0 -> J edge). Looping back through REARM to TOP's ARM cost
    # J 40 + release 20 + REARM 20 = 80 (measured 80 / 81). Each handshake tail
    # therefore carries its OWN copy of the token head, so the ARM follows the
    # release directly (40 + 20 = 60), as the DATA tail's ACK wait already did.
    # A branch into TOP would cost W >= BR_W_MIN (33) and move the first sample.
    spec = (
        # TOP: any packet, received as a token (4 bytes); decide after it
        [("TOP", arm_sop)] + [(None, rx())] * 4 +
        [(None, cmp_pid(PID_SETUP, "SET")), (None, nop(SPC)),
         (None, cmp_pid(PID_OUT, "OUT")), (None, nop(SPC)),
         (None, cmp_pid(PID_IN, "IN"))] + unx +
        # SETUP: its DATA0 (8 bytes + CRC16), then DATA0? ADDR_OK? CRC_OK? -> ACK
        [("SET", arm_sop), (None, rx()), (None, rx())] +
        [(None, rx(True))] * 10 +
        [(None, arm_se0), (None, arm_j), (None, cmp_pid(PID_DATA0, "DOK")), (None, top)] +
        # OUT: a zero-length DATA0/1 (step 7a; SET_REPORT data is step 7b)
        [("OUT", arm_sop), (None, rx()), (None, rx()),
         (None, rx(True)), (None, rx(True)),
         (None, arm_se0), (None, arm_j), (None, cmp_pid(PID_DATA1, "DOK")), (None, nop(SPC)),
         (None, cmp_pid(PID_DATA0, "DOK")), (None, top)] +
        # a DATA packet's verdict: the token's ADDR_OK, then CRC_OK -> ACK
        [("DOK", nop(SPC)), (None, bit(I.VPIN_ADDR_OK, 0, "RTOP")), (None, nop(SPC)),
         (None, bit(I.VPIN_CRC_OK, 1, "ACK")), (None, top)] +
        [("ACK", send(ack_s)), (None, send(ack_p))] + eop + head() +
        # IN: ADDR_OK, READY -> the buffer, else NAK
        [("IN", nop(SPC)), (None, bit(I.VPIN_ADDR_OK, 0, "RTOP")), (None, nop(SPC)),
         (None, bit(I.VPIN_READY, 1, "DS", TA)),
         (None, send(nak_s)), (None, send(nak_p))] + eop + head() +
        [("DS", lambda L: I.act_send_buf(DM, DP, D))] + eop +
        # after our DATA: the host's handshake (2 bytes); ACK clears READY
        # ⭐ POS-4 (Wilson 12-01, OD-12 route (b)): the wait is a FALLTHROUGH ARM on the
        # host's SOP inside the response window -- edge -> PC+2, the handshake received as
        # before; timeout (no handshake: the host saw our DATA corrupt) -> PC+1, back to TOP,
        # armed before the host's next token (hs_window_problems). The plain ARM it replaces
        # had no window and swallowed that token (run_usbaddr A10c). Its edge word is a USB
        # receive, which pe_isa refuses as an FT edge word except here: USB lane, no other
        # ARM lane, the ready-by-edge bound (hs_edge_bound) shown and measured.
        hs_wait(variant, rx, arm_sop, top) +
        [(None, cmp_pid(PID_ACK, "EAK")), (None, arm_se0), (None, arm_j), (None, top),
         ("EAK", arm_se0), (None, arm_j), (None, lambda L: I.act_ready_clear(20)), (None, top),
         # ⛔ A TOKEN, BUT NOT FOR US (Wilson 11-14, gap 1, option 2): skip the
         # addressed device's reply ONLY if one starts within the response
         # window -- a FALLTHROUGH ARM on its SOP. Timeout (no reply: a corrupted
         # token, an absent device) -> PC+1, back to TOP at once; edge (a reply)
         # -> PC+2, wait for that reply's EOP, then TOP. The old RTOP re-armed
         # TOP at once and missed (or mis-armed on) a reply at T_IPD; a plain
         # EOP wait skipped the host's next token when nobody answered.
         ("RTOP", lambda L: I.act_arm(DP, 1, resp_window(), ft=True)), (None, top),
         (None, arm_se0), (None, arm_j), (None, top)])
    return _assemble(spec)


def hs_wait(variant, rx, arm_sop, top):
    """POS-4: the wait for the host's handshake after our DATA -- [FT HALF ARM on the host's
    SOP, window resp_window()] then PC+1 (timeout: back to TOP) and PC+2.. (edge: the two
    receives). 'M_HS_PLAIN': the pre-12-01 plain ARM, no window (A10c's must-fire)."""
    if variant == "M_HS_PLAIN":
        return [(None, arm_sop), (None, rx()), (None, rx())]
    return [(None, lambda L: I.act_arm(DP, 1, resp_window(), half=True, ft=True)),
            (None, top), (None, rx()), (None, rx())]


#: ⭐ POS-4's READY-BY-EDGE BOUND (Wilson 12-01, OD-12 route (b)), for the handshake FT ARM
#: above, all in cycles after E = our EOP's SE0 -> J (the J word's dispatch):
#:   * the FT ARM is captured into the spare once the J word retires (READBIT then heads the
#:     lane): cap_ft <= E + J + dispatch + (D* + B + slot contention) + l_refill;
#:   * its slot request is raised IN that CAP cycle (issue_at_capture) and is issued within
#:     slot_wait_base + contend_per_lane x (older ARM lanes) (Slot.lean slot_wait_bound,
#:     ContendB slot_wait_fcfs_two; USB receive's branch 1 is this lane's own and its head is
#:     valid), then lands l_refill later: edge word <= cap_ft + that + l_refill;
#:   * the host's handshake SOP is no earlier than TIPD (2 bit times, fastest legal host rate,
#:     rounded down) after E.
#: margin = TIPD - (J + dispatch + D* + B + l_refill) - (slot_wait_base + l_refill)
#:          - 2 x contend_per_lane x n,   n = the other lanes holding an ARM (0 in this image;
#:          pe_isa lifts the refusal only at n = 0).
def hs_edge_bound(n_other_arm_lanes=0, tipd=None):
    """-> dict of the bound's terms and its margin (must be > 0)"""
    import proof_constants as PC
    k = PC.load()
    if tipd is None:
        from fractions import Fraction
        c = clock.USB_TIPD_BITS * Fraction(clock.hz(), clock.USB_LS_RATE) / (1 + clock.USB_LS_RATE_TOL)
        tipd = c.numerator // c.denominator
    cont = k["contend_per_lane"] * n_other_arm_lanes
    cap_ft = clock.USB_J_CYCLES + k["dispatch_cycles"] + k["dstar"] + k["br1_budget"] + cont + k["l_refill"]
    edge_word = cap_ft + k["slot_wait_base"] + cont + k["l_refill"]
    return {"cap_ft": cap_ft, "edge_word": edge_word, "tipd": tipd, "margin": tipd - edge_word,
            "n": n_other_arm_lanes}


def hs_edge_problems(**kw):
    b = hs_edge_bound(**kw)
    if b["margin"] > 0:
        return []
    return ["POS-4 bound: the handshake FT ARM's edge word lands by E + %d, not before the host's "
            "earliest SOP at E + %d (n = %d other ARM lanes)" % (b["edge_word"], b["tipd"], b["n"])]


#: the longest path from our EOP's SE0 -> J to the handshake FT ARM's release: the J word
#: (D), the READBIT release (20), each with one service (2) and the dispatch jitter (J)
HS_PATH = (D, 20)


def hs_walk_max():
    return sum(HS_PATH) + len(HS_PATH) * (2 + clock.USB_J_CYCLES)


def hs_window_problems(walk=None, window=None, to_top=None, host=None):
    """POS-4, correction A's rule for the handshake window: the FT ARM's latest expiry plus
    the timeout path to TOP's arm_sop must land no later than the host's earliest next token
    after a transaction it did not handshake (18 bit times after our EOP, fastest host)."""
    walk = hs_walk_max() if walk is None else walk
    window = resp_window() if window is None else window
    to_top = rtop_to_top_max() if to_top is None else to_top
    host = clock.usb_host_next_min_cycles() if host is None else host
    if walk + window + to_top <= host:
        return []
    return ["the handshake window does not clear before the host's next token: walk %d + "
            "window %d + to TOP %d = %d > %d" % (walk, window, to_top, walk + window + to_top, host)]


def ft_margins(name, res):
    """POS-4 MEASURED: for every HALF FALLTHROUGH ARM armed on the USB lane (the handshake
    wait), the edge word's capture against its arming and, at an edge, against the edge (the
    bench's FC / FW / FR / FX lines). -> (problems, [(name, arm - fw, edge - fw or None)])"""
    probs, out = [], []
    fc, fw = res["fc"], res["fw"]
    fx = res["fx"]
    frs = [c for c, h in res["fr"] if h]
    for n, r in enumerate(frs):
        nxt = frs[n + 1] if n + 1 < len(frs) else 1 << 60
        cap = [c for c in fc if c <= r]
        if not cap:
            probs.append("%s: HALF FT ARM armed at %d with no FT capture before it" % (name, r))
            continue
        ws = [c for c in fw if c >= cap[-1]]
        edges = [(c, held) for c, h, held in fx if h and r <= c < nxt]
        if not ws or (edges and ws[0] >= edges[0][0]):
            probs.append("%s: the USB lane's HALF FT ARM (armed %d) had no edge word before %s"
                         % (name, r, ("its edge at %d" % edges[0][0]) if edges else "the run's end"))
            continue
        em = (edges[0][0] - ws[0]) if edges else None
        if edges and not edges[0][1]:
            probs.append("%s: the USB lane's HALF FT edge at %d found its edge word not held"
                         % (name, edges[0][0]))
        out.append((name, r - ws[0], em))
    return probs, out


#: the run's measured margins, appended by judge() (POS-4)
FT_MARGINS = []


def resp_window():
    """The FALLTHROUGH ARM's timeout: window_end, the latest a legal responder
    may start after our token's SE0->J (clock.usb_resp_window_cycles: TRSPIPD2
    at the slowest legal rate). Counted from the ARM's release, which is no
    earlier than that SE0->J, so the ARM is still armed at window_end."""
    return clock.usb_resp_window_cycles()


#: the longest path from a token's last receive to the RTOP ARM's release: the
#: IN path's miss -- cmp SETUP, nop, cmp OUT, nop, cmp IN (taken), the IN
#: path's nop, the ADDR_OK branch (taken) -- each word's spacing (W or SPC)
#: plus one service (C = 2) and the dispatch jitter (J = 2) per word. The last
#: receive retires before the token's EOP ends, so this bounds the ARM's
#: release after the SE0->J from above.
RTOP_PATH = (W, SPC, W, SPC, W, SPC, W)


def rtop_walk_max():
    return sum(RTOP_PATH) + len(RTOP_PATH) * (2 + clock.USB_J_CYCLES)


def rtop_to_top_max():
    """The timeout path to TOP's arm_sop being armed: the timeout word's (top,
    REARM) service, its delay, TOP's word re-fetched after the loop-back (at
    most D* of port contention + one refill), and its own service."""
    import proof_constants as PC
    k = PC.load()
    return (2 + clock.USB_J_CYCLES) + 20 + k["dstar"] + k["l_refill"] + (2 + clock.USB_J_CYCLES)


def resp_window_problems(walk=None, window=None, to_top=None, host=None):
    """Wilson 11-14 correction A, generated: the RTOP ARM's latest expiry plus
    the timeout path to TOP's arm_sop must land no later than the host's
    earliest next token after its own timeout (18 bit times at the fastest
    host rate). [problem], empty when it holds."""
    walk = rtop_walk_max() if walk is None else walk
    window = resp_window() if window is None else window
    to_top = rtop_to_top_max() if to_top is None else to_top
    host = clock.usb_host_next_min_cycles() if host is None else host
    if walk + window + to_top <= host:
        return []
    return ["the response window does not clear before the host's next token: walk %d + "
            "window %d + to TOP %d = %d > %d" % (walk, window, to_top, walk + window + to_top, host)]


def image(variant=None, prog=None):
    p = device_program(variant) if prog is None else prog
    l0 = I.ACT_BASE
    lp = l0 + len(p) * I.ACT_BYTES
    p = p + [I.act(I.OP_REARM, 0, 0, 500)]
    hs = [I.hdr(DM, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l0)]
    hs += [I.hdr(I.UO0 + n - 1, I.UO0 + n - 1, 1, 500, 0, 200, 240, lp) for n in range(1, I.N_LANES)]
    return I.join_image(hs, p)


def image_nousb():
    """Wilson 11-09 choice 3: lane 0 names the pair in an SE0 wait but never
    receives USB -- so the USB lane is never live"""
    p = [I.act_arm2(DM, DP, 0, 0), I.act(I.OP_LEVEL, I.PIN_NONE, 0, 200), I.act(I.OP_REARM, 0, 1, 20)]
    l0 = I.ACT_BASE
    lp = l0 + len(p) * I.ACT_BYTES
    p.append(I.act(I.OP_REARM, 0, 0, 500))
    hs = [I.hdr(DM, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l0)]
    hs += [I.hdr(I.UO0 + n - 1, I.UO0 + n - 1, 1, 500, 0, 200, 240, lp) for n in range(1, I.N_LANES)]
    return I.join_image(hs, p)


def image_q2():
    """the must-fail image: the device program plus a lane drawing queue 2"""
    p = device_program()
    l0 = I.ACT_BASE
    lp = l0 + len(p) * I.ACT_BYTES
    p = p + [I.act_shift_timed(I.UO1, D, 8, q=I.USB_CTL_Q), I.act(I.OP_REARM, 0, 1, 500)]
    hs = [I.hdr(DM, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l0)]
    hs += [I.hdr(I.UO0 + n - 1, I.UO0 + n - 1, 1, 500, 0, 200, 240, lp) for n in range(1, I.N_LANES)]
    return I.join_image(hs, p)


# ---- the bench -------------------------------------------------------------
def run(cmd):
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")


_BANNER = []


def build(out, defines=()):
    if not _BANNER:                   # the log names the binaries this module runs
        banner("iverilog", "vvp")
        _BANNER.append(1)
    r = run([tool("iverilog"), "-g2012", "-I", ROOT, "-o", out, "-s", "tb_usbdev"]
            + ["-D%s" % d for d in defines] + [BENCH] + U.RTL)
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (out, (r.stdout + r.stderr)[-600:]))


def write_scripts(tmp, tag, host, loads):
    hf = os.path.join(tmp, "host_%s.txt" % tag)
    with open(hf, "w") as fh:
        for mode, t, (tr, _eop) in host:
            fh.write("P %s %d %d\n" % (mode, t, len(tr)))
            fh.write("".join("%d %d %d\n" % x for x in tr))
    lf = os.path.join(tmp, "load_%s.txt" % tag)
    with open(lf, "w") as fh:
        fh.write("".join("L %s %d %d %d\n" % x for x in loads))
    return hf, lf


def sim(vvp, img, hf, lf, ncyc, w0=0, w1=0):
    r = run(sim_run.vvp([vvp, "+IMG=%s" % img, "+HOST=%s" % hf, "+LOAD=%s" % lf,
                         "+NCYC=%d" % ncyc, "+W0=%d" % w0, "+W1=%d" % w1], images=[img]))
    out = r.stdout + r.stderr
    g = lambda pat: re.findall(pat, out, re.M)
    n0 = g(r"^N0 (\d+)$")
    return {
        "tx": [(int(c), oe, o) for c, oe, o in g(r"^TX (\d+) (\d\d) (\d\d)$")],
        "hp": [(int(c), int(k)) for c, k in g(r"^HP (\d+) (\d+)$")],
        "lp": [(int(c), int(t), int(b)) for c, t, b in g(r"^LP (\d+) (\d+) (\d+)$")],
        "rd": [int(v) for _c, v in g(r"^RD (\d+) (\d)$")],
        "tf": [int(c) for c in g(r"^TF (\d+)$")],
        "ad": [int(v) for _c, v in g(r"^AD (\d+) (\d+)$")],
        "pv": [(int(p), int(a)) for _c, p, a in g(r"^PV (\d+) (\d) (\d+)$")],
        "fe": [int(v) for _c, v in g(r"^FE (\d+) (\d)$")],
        "br": [int(c) for c in g(r"^BR (\d+)$")],
        "rn": [int(c) for c in g(r"^RN (\d+)$")],
        "sv": [(int(c), h) for c, h in g(r"^SV (\d+) ([0-9a-fx]+)$")],
        "af": [int(c) for c in g(r"^AF (\d+)$")],
        # POS-4: the USB lane's FT capture / edge-word capture / arming / edge (tb_usbdev)
        "fc": [int(c) for c in g(r"^FC (\d+)$")],
        "fw": [int(c) for c in g(r"^FW (\d+)$")],
        "fr": [(int(c), int(h)) for c, h in g(r"^FR (\d+) (\d)$")],
        "fx": [(int(c), int(h), int(e)) for c, h, e in g(r"^FX (\d+) (\d) (\d)$")],
        "asserts": g(r"^\s*\*\*\* ASSERT .*$"),
        "n0": int(n0[0]) if n0 else -1,
        "end": "END" in out, "tail": out[-300:]}


def device_packets(tx):
    """[(start, [(dm, dp) per bit], edge offsets)] per device drive, sampled
    mid-bit. As run_usbbuf's, but the bit count is ROUNDED: the SOP edge may
    be the one dispatched late (J), which must not cost the packet a bit."""
    out, cur = [], None
    st = {"oe": "00", "o": "11"}
    for c, oe, o in tx:
        if oe[1] == "1" and st["oe"][1] != "1":
            cur = (c, [(c, o)])
        elif cur is not None and oe[1] == "1":
            cur[1].append((c, o))
        if oe[1] != "1" and st["oe"][1] == "1" and cur is not None:
            t0, ev = cur
            bits, j = [], 0
            for k in range((c - t0 + D // 2) // D):
                t = t0 + k * D + D // 2
                while j + 1 < len(ev) and ev[j + 1][0] <= t:
                    j += 1
                o2 = ev[j][1]
                bits.append((int(o2[1]), int(o2[0])))
            out.append((t0, bits, [e[0] - t0 for e in ev]))
            cur = None
        st = {"oe": oe, "o": o}
    return out


def expect_bits(kind):
    return [(l, 1 - l) for l in LINES[kind]] + [(0, 0), (0, 0), (1, 0)]


def classify(bits):
    for k in ("DATA", "ZLP", "ACK", "NAK"):
        n = len(LINES[k])
        if bits[:n] == expect_bits(k)[:n]:
            return k
    return "?"


def judge(name, res, host, exp):
    """exp: {"pk": [kinds], "ad": [...], "rd": [...]|None, "tf": bool|None,
    "br": n, "rn": n, "fe": [...]|None, "pv": [...]|None}. -> (problems, sops, jits)"""
    if not res["end"]:
        return ["%s: no END (%s)" % (name, res["tail"])], [], []
    probs, sops, jits = [], [], []
    pk = device_packets(res["tx"])
    kinds = []
    for t0, bits, offs in pk:
        k = classify(bits)
        # WHICH host packet it answers: the last one to start before it
        prev_k = [kk for c, kk in res["hp"] if c < t0]
        kinds.append((k, prev_k[-1] if prev_k else None))
        if k != "?" and bits != expect_bits(k):
            probs.append("%s: the %s packet at %d is not bit-exact (%d bits, golden %d)"
                         % (name, k, t0, len(bits), len(expect_bits(k))))
        # edge positions on the bit grid, as signed residues: the SOP edge
        # itself may be the late one, so the claim is the SPREAD (<= J)
        res_ = [((o % D) + D // 2) % D - D // 2 for o in offs]
        spread = (max(res_) - min(res_)) if res_ else 0
        if spread > J_MAX:
            probs.append("%s: device edges spread %d cycles on the bit grid at %d (J = %d): %s"
                         % (name, spread, t0, J_MAX, sorted(set(res_))))
        jits.append(spread)
        prev = [(c, kk) for c, kk in res["hp"] if c < t0]
        if prev:
            c, kk = prev[-1]
            sops.append(t0 - (c + host[kk][2][1]))
    if kinds != exp["pk"]:
        probs.append("%s: device packets %s, golden %s" % (name, kinds, exp["pk"]))
    bad = [x for x in sops if not TURN_LO <= x <= TURN_HI]
    if bad:
        probs.append("%s: SOP %s cycles after the host's EOP, outside %d..%d" % (name, bad, TURN_LO, TURN_HI))
    for key in ("ad", "rd", "fe", "pv"):
        if exp.get(key) is not None and res[key] != exp[key]:
            probs.append("%s: %s changes %s, golden %s" % (name, key.upper(), res[key], exp[key]))
    if exp.get("tf") is not None and bool(res["tf"]) != exp["tf"]:
        probs.append("%s: TX-full refusal %s, golden %s" % (name, bool(res["tf"]), exp["tf"]))
    # POS-4: the handshake FT ARM's edge word ready before its edge, on every scenario; and
    # no engine check reported anything (FTUSB among them)
    fp, fm = ft_margins(name, res)
    probs += fp
    FT_MARGINS.extend(fm)
    if res["asserts"]:
        probs.append("%s: %s" % (name, res["asserts"][0].strip()))
    for key in ("br", "rn"):
        if len(res[key]) != exp.get(key, 0):
            probs.append("%s: %d %s, golden %d" % (name, len(res[key]),
                                                   {"br": "bus resets", "rn": "reset notices"}[key],
                                                   exp.get(key, 0)))
    return probs, sops, jits


# ---- the independent decoder (Wilson 11-14, wire-feed row 3) ---------------
# ⛔⛔ WHY: the device's ACK / NAK bits and its loaded DATA / ZLP lines are
# built by run_usbbuf.line_bits, and the golden above (expect_bits / classify)
# reads the SAME lines -- one encoder serves both sides, so a misreading of
# §7.1 (stuffing, NRZI, bit order) shared by the two is invisible to judge().
# The cross-check: the chip's OWN D- / D+ drive, captured from the simulation,
# is decoded by sigrok's usb_signalling -> usb_packet stack (written from the
# spec by other people, CRC5 / CRC16 / SYNC / stuffing checked by sigrok) and
# compared PACKET BY PACKET -- PID name and payload bytes -- against what each
# reply must CARRY, taken from the stimulus constants, never from a line.

#: sigrok's signalling option, by the bit rate model/clock.py names
SIGROK_SPEED = {1_500_000: "low-speed", 12_000_000: "full-speed"}
#: the PID names of USB 2.0 Table 8-1, as sigrok prints them
PID_NAME = {PID_OUT: "OUT", PID_IN: "IN", PID_SETUP: "SETUP", PID_DATA0: "DATA0",
            PID_DATA1: "DATA1", PID_ACK: "ACK", PID_NAK: "NAK"}


def carried(kind):
    """(PID name, [payload bytes]) a device reply of `kind` must carry on the
    wire: the handshakes carry no data; the ZLP is a DATA1 with none; the
    DATA reply is DATA1 + bundle 5's PAYLOAD (STIMULUS, run_usbbuf)."""
    return {"NAK": (PID_NAME[PID_NAK], []), "ACK": (PID_NAME[PID_ACK], []),
            "ZLP": (PID_NAME[PID_DATA1], []),
            "DATA": (PID_NAME[PID_DATA1], list(B.PAYLOAD))}[kind]


def wire_capture(tx, ncyc):
    """The chip's side of the bus, one sample per clock cycle (bit 0 = D-,
    bit 1 = D+), from the bench's TX lines: a driven line reads the device's
    output, a released one the bus's idle level (low speed: D- pulled up,
    D+ pulled down -- J)."""
    ev = {c: (oe, o) for c, oe, o in tx}
    oe, o = "00", "11"
    out = bytearray()
    for c in range(ncyc):
        if c in ev:
            oe, o = ev[c]
        dm = int(o[1]) if oe[1] == "1" else 1
        dp = int(o[0]) if oe[0] == "1" else 0
        out.append(dm | (dp << 1))
    return out


def sigrok_usb(path):
    """sigrok-cli's usb_signalling -> usb_packet decode of a wire capture.
    -> (rc, [(sample, text)]). The binary comes from $SIGROK_CLI (native on
    Linux / CI; through WSL on Windows, as run_recert's); a missing binary is
    rc 127, never a quiet "no packets"."""
    exe = os.environ.get("SIGROK_CLI", "sigrok-cli")
    spd = SIGROK_SPEED[clock.USB_LS_RATE]
    args = ["-i", None, "-I", "binary:numchannels=2:samplerate=%d" % clock.hz(),
            "-P", "usb_signalling:dm=0:dp=1:signalling=%s,usb_packet" % spd,
            "-A", "usb_packet,usb_signalling=error", "--protocol-decoder-samplenum"]
    if os.name != "nt":
        args[1] = path
        try:
            r = subprocess.run([exe] + args, cwd=ROOT, capture_output=True, text=True,
                               encoding="utf-8", errors="replace")
            rc, out = r.returncode, (r.stdout or "") + (r.stderr or "")
        except OSError as e:
            rc, out = 127, "%s: %s" % (exe, e)
    else:
        from run_i2c import wsl_path
        args[1] = wsl_path(path)
        wrap = path + ".sh"
        with open(wrap, "w", encoding="ascii", newline="\n") as fh:
            fh.write("#!/bin/bash\n%s %s\n" % (exe, " ".join(args)))
        r = subprocess.run(["wsl.exe", "-e", "bash", wsl_path(wrap)], capture_output=True,
                           text=True, encoding="utf-8", errors="replace",
                           env=dict(os.environ, MSYS_NO_PATHCONV="1"))
        rc, out = r.returncode, (r.stdout or "") + (r.stderr or "")
    ev = []
    for ln in out.replace("\r", "").split("\n"):
        m = re.match(r"\s*(\d+)-\d+\s+(usb_\w+)-\d+:\s*(.*)$", ln)
        if m:
            ev.append((int(m.group(1)), m.group(2), m.group(3).strip()))
        elif ln.strip():
            ev.append((-1, "sigrok", ln.strip()))
    return rc, ev


def decoded_packets(ev):
    """[{"at", "pid", "data", "errors"}] in wire order from sigrok's
    annotations; an error outside any packet becomes a packet of its own
    (pid None) so it can never be dropped."""
    pk, cur = [], None
    for s, src, t in ev:
        if src == "usb_signalling" or src == "sigrok":
            (cur["errors"] if cur is not None else
             pk.append({"at": s, "pid": None, "data": [], "errors": []}) or pk[-1]["errors"]
             ).append("%s: %s" % (src, t))
            continue
        if t.startswith("SYNC"):
            cur = {"at": s, "pid": None, "data": [], "errors": []}
            pk.append(cur)
            if t.startswith("SYNC ERROR"):
                cur["errors"].append(t)
            continue
        if cur is None:
            if t.startswith("Invalid"):
                pk.append({"at": s, "pid": None, "data": [], "errors": [t]})
            continue
        if t.startswith("PID: "):
            cur["pid"] = t[5:]
        elif t.startswith("Databyte: "):
            cur["data"].append(int(t[10:], 16))
        elif "ERROR" in t or t.startswith("Invalid"):
            cur["errors"].append(t)
    return pk


def sigrok_judge(segments, packets):
    """segments: [(name, first sample, end sample, [(PID name, [bytes])])];
    packets: decoded_packets(). -> [problem]. Each segment's decoded packets,
    in order, must be exactly its expected ones, every one error-free."""
    probs = []
    for name, s0, s1, exp in segments:
        got = [p for p in packets if s0 <= p["at"] < s1]
        for p in got:
            if p["errors"]:
                probs.append("%s: sigrok reports %s at sample %d" % (name, p["errors"], p["at"] - s0))
        seen = [(p["pid"], p["data"]) for p in got]
        if seen != [(n, list(b)) for n, b in exp]:
            probs.append("%s: sigrok decodes %s, expected %s" % (name, seen, exp))
    return probs


def drive_windows(tx, base=0):
    """[(start, end)] cycles (+ `base`) while the device drives D-"""
    out, st = [], None
    for c, oe, _o in tx:
        if oe[1] == "1" and st is None:
            st = c
        elif oe[1] != "1" and st is not None:
            out.append((base + st, base + c))
            st = None
    return out


def stuff_bit_flip(cap, windows):
    """`cap` with the FIRST stuffed bit of a device drive inverted: inside a
    drive window, the bit after a run of six 1s (seven bit periods at one
    J / K level, on the bit grid D) is held at the run's level instead.
    -> (capture, sample), or (cap, None) when no drive has a stuffed bit."""
    for w0, w1 in windows:
        run_lvl, run_start = cap[w0], w0
        for c in range(w0 + 1, w1):
            lv = cap[c]
            if lv == run_lvl:
                continue
            if run_lvl in (1, 2) and lv in (1, 2) and c - run_start >= 7 * D - J_MAX - 1:
                out = bytearray(cap)
                for k in range(c, min(c + D, w1)):
                    out[k] = run_lvl
                return out, c
            run_lvl, run_start = lv, c
    return cap, None
