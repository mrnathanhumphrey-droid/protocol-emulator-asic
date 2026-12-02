#!/usr/bin/env python3
"""The USB DEVICE ADDRESS, the token check and the decisions after a packet
(v2 primitive 3, bundle 6; Wilson 11-09, step 7a §3 / §4, additions B-D).

THE CLAIMS, on one device program (test/usbdev.py) against a host on D-/D+:
  * SET_ADDRESS: the pending address (TX tag 2, `1aaaaaaa`) does not move the
    device until the status stage completes; meanwhile address 0 is answered
    and a THIRD address is not (ADDR_OK accepts exactly {current, pending});
  * the commit is in HARDWARE: on the ACK that clears READY (trigger 1), or on
    a CRC5-valid IN/OUT/SETUP token to the pending address (trigger 2, the
    lost-ACK case), which also clears READY so the stale ZLP never goes out;
  * READY is per endpoint: an EP1 IN never receives an EP0 response;
  * a token whose CRC5 fails -- in any bit, the last included -- is ignored;
  * a bad SYNC, a DATA packet where a token belongs, an OUT to another device
    and its DATA: no reply, and the next packet is answered;
  * a DATA packet shaped like a token to the pending address commits nothing;
  * every reply starts 80..260 cycles after the host's EOP (M19: worst reported).

THE GOLDEN: test/usbdev.py (USB 2.0 §7.1, §8). Bench: test/tb_usbdev.v.
  A7   pending window: ADDR 0 answered, ADDR 6 ignored
  A8   after the status ACK: commit, ADDR 0 ignored
  A9   after the commit: SETUP to 5 ACKed
  A10  lost ZLP (no ACK): the retry gets the ZLP again; no commit until the ACK
  A10b lost ACK (corrupted): the next SETUP to 5 commits in hardware, ACKed
  A10c ACK absent: no handshake; the host's next SETUP to 5 at its earliest (18 bit
       times after our EOP) commits and is ACKed -- the handshake wait's FT window timed
       out first (POS-4, Wilson 12-01 OD-12; before it the SETUP was swallowed)
  A10d late ACK: the host's ACK one bit inside the response window still commits
  W2 / W3 (POS-4): the handshake window clears before the host's next token; the
       ready-by-edge bound (formula, numbers) and the edge word MEASURED on every scenario
  A11  EP1 IN while the buffer holds EP0: NAK, buffer kept; EP0 IN: the data
  A12  CRC5 bit flipped (middle): ignored      A12b  the LAST CRC5 bit: ignored
  A13  bad SYNC on a long packet: no reply, next IN answered
  A13b OUT to 7 + its DATA0: no reply; next SETUP ACKed
  A13c a DATA0 with no token: no reply; next SETUP ACKed
  A13d a DATA0 shaped like a token to the pending address: no commit
  Q2   pe_isa refuses a USB image drawing queue 2 (and accepts the device's)
  Q3a/b/c (RTL-13, timer T4) the skipped reply's EOP SE0 at USB_N_J - 1 / USB_N_J / + 1
       cycles: under, the IN after it is lost and the next answered; at and over, both answered
  T6a/b/c (RTL-14, timer T6) the foreign reply's SOP edge at the RTOP FT ARM's deadline - 1 /
       deadline / + 1 (release + resp_window): inside, skipped as the reply (FT edge); past, the
       timeout to TOP, the next IN answered; no bus reset, no engine check. No reply at all is A13g
  must-fires: M_ADDR_EARLY M_ADDR_NOCHECK M_ADDR_ACK_ONLY M_EP_NOCHECK
     M_CRC5_OK M_ADDR_OK_EARLY M_COMMIT_ON_DATA M_CTL_AS_QUEUE M_FT_USB_NORAISE M_QUAL_GT M_FT_TMO_LATE (RTL), and
     M_SYNC_ABORT_REARM M_PID_ANY M_HS_PLAIN (program) -- each red in its target scenario

POSITIVE TOKEN: `GATE usbaddr: PASSED`.
"""

from __future__ import annotations

import os
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from toolchain import banner             # noqa: E402
import pe_isa as I                       # noqa: E402
import sim_run                           # noqa: E402
import usbdev as V                       # noqa: E402
import clock                             # noqa: E402

GEN = "run_usbaddr"
T = V.token
P = V.pkt
S, IN, OUT = V.PID_SETUP, V.PID_IN, V.PID_OUT
#: STIMULUS: SET_ADDRESS(5) and GET_DESCRIPTOR(device) setup data
SETADDR5 = [0x00, 0x05, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00]
GETDESC = [0x80, 0x06, 0x00, 0x01, 0x00, 0x00, 0x12, 0x00]
D0 = lambda pay: P(V.data(V.PID_DATA0, pay))
ACKP = P([0x80, V.PID_ACK])
BADACK = P([0x80, 0xD3])                   # the ACK with its check field broken


def at(t0, items, step=60):
    return [("A", t0 + k * step, b, tag) for k, (b, tag) in enumerate(items)]


# the SET_ADDRESS(5) exchange up to the ZLP: SETUP + DATA0 (ACKed); the RP2040
# writes the pending address, then loads the ZLP; an IN to 0 takes it
SA_HOST = [("A", 800, P(T(S, 0))), ("H", 0, D0(SETADDR5))]


def glitch(pk, before_eop, n):
    """`pk` with an n-cycle SE0 planted on a quiet stretch of its data, about
    `before_eop` cycles before its EOP: a transition-SE0 glitch (TLST-class)."""
    tr, end = pk
    eop = tr[-3][0]
    lev = None
    for k in range(len(tr) - 3):
        t0 = tr[k][0]
        nxt = tr[k + 1][0]
        if t0 >= eop - before_eop and nxt - t0 > n + 10:
            lev = tr[k]
            break
    assert lev is not None, "no quiet stretch for the glitch"
    at = lev[0] + 5
    k = tr.index(lev)
    return tr[:k + 1] + [(at, 0, 0), (at + n, lev[1], lev[2])] + tr[k + 1:], end


def short_eop(pk, n):
    """`pk` with its EOP's SE0 cut to n cycles (the shortest a receiver must
    honour is TLEOPR, 670 ns: 39 cycles at the slow band edge)."""
    tr, _end = pk
    eop = tr[-3][0]
    return tr[:-3] + [(eop, 0, 0), (eop + n, 1, 0), (eop + n + V.D, 2, 2)], eop + n
SA_LOAD = at(7000, V.ctl(I.ctl_pending_addr(5)) + V.load(V.ZLP_LINE))
IN0 = P(T(IN, 0))
PEND5 = [(1, 5)]

#: ⭐ RTL-14 (timer T6, the USB response window): the RTOP FT ARM after a token to another
#: address -- act_arm(DP, rise, resp_window(), ft) -- is released at R and its deadline is
#: R + resp_window() (the ARM writeback adds the delay to the release timestamp). The timeout
#: pick and an edge in the SAME cycle: the edge wins (ArmFT), so the last reply taken is the
#: one whose arm_hit lands ON the deadline; one cycle later the lane has fallen through to PC+1
#: (REARM -> TOP). MEASURED on the bench (IN to 7, then the reply): the ARM armed (`FR`) at
#: E + T6_ARMED (E = the token's SE0 -> J; released 3 cycles before: pick, drive, writeback),
#: an SOP driven at c is the FT edge printed (`FX`) at c + T6_SYNC. So the edge printed at
#: FR + resp_window() - 2 is the last inside. t6_problems re-derives both on every run.
T6_ARMED, T6_SYNC = 137, 3


def t6_x(d):
    """the 'H' offset (from the token's release, E + D) that puts the reply's edge d cycles
    past the deadline (its SOP K is the packet's second bit: + D)"""
    return T6_ARMED + V.resp_window() - 2 - T6_SYNC - 2 * V.D + d


def t6_problems(name, res, host, d):
    """T6's exact judge: the RTOP FT ARM armed at E + T6_ARMED, the reply's SOP d cycles from
    the deadline's edge; d <= 0 -> the FT edge on that SOP (+ T6_SYNC), d > 0 -> no FT edge.
    -> (problems, (armed - E, edge - armed or None))"""
    probs = []
    e = res["hp"][0][0] + host[0][2][1]
    fr = [c for c, h in res["fr"] if h == 0]
    if len(res["hp"]) < 2 or not fr:
        return ["%s: T6: no reply sent or no RTOP FT ARM (%s, %s)" % (name, res["hp"], res["fr"])], None
    fr = fr[0]
    sop = res["hp"][1][0] + V.D
    last = fr + V.resp_window() - 2
    if fr - e != T6_ARMED:
        probs.append("%s: T6: the RTOP ARM armed at E + %d, not E + %d (re-derive t6_x)"
                     % (name, fr - e, T6_ARMED))
    if sop + T6_SYNC - last != d:
        probs.append("%s: T6: the reply's edge sits %d from the deadline, not %d"
                     % (name, sop + T6_SYNC - last, d))
    fx = [c for c, h, _k in res["fx"] if h == 0 and c >= fr]
    if d <= 0 and fx != [sop + T6_SYNC]:
        probs.append("%s: T6: reply inside the window (deadline %+d) not taken as the FT edge at %d: %s"
                     % (name, d, sop + T6_SYNC, fx))
    if d > 0 and fx:
        probs.append("%s: T6: reply past the window (deadline %+d) taken as the FT edge at %s"
                     % (name, d, fx))
    return probs, (fr - e, (fx[0] - fr) if fx else None)


#: the base run's T6 measurements: [(name, d, armed - E, edge - armed or None)]
T6_MEAS = []
COMMIT5 = [(1, 5), (0, 5)]

SCEN = {
    # pk: (the device's packet, the index of the host packet it answers)
    "A7 pending": (SA_HOST + [("A", 9000, P(T(IN, 6))), ("H", 1500, IN0)], SA_LOAD,
                   dict(pk=[("ACK", 1), ("ZLP", 3)], ad=[], rd=[1], pv=PEND5), 18000),
    "A8 commit": (SA_HOST + [("A", 11000, IN0), ("R", 120, ACKP), ("H", 1500, IN0)], SA_LOAD,
                  dict(pk=[("ACK", 1), ("ZLP", 2)], ad=[5], rd=[1, 0], pv=COMMIT5), 22000),
    "A9 new addr": (SA_HOST + [("A", 11000, IN0), ("R", 120, ACKP),
                               ("H", 1500, P(T(S, 5))), ("H", 0, D0(GETDESC))], SA_LOAD,
                    dict(pk=[("ACK", 1), ("ZLP", 2), ("ACK", 5)], ad=[5], rd=[1, 0], pv=COMMIT5), 28000),
    # ⚠ A DELIBERATE STRESS CASE, NOT HOST TIMING (11-13, agents 1 + 2): the retry IN is
    # timed H 1500 from the host's own last packet, so it starts while our ZLP is still
    # on the line (its SOP before our release). A real host retries only after its
    # 16-18-bit timeout after our EOP; kept because it re-arms under a host SOP that
    # lands before our release -- harder than the spec asks, and it passes (+60).
    "A10 lost ZLP": (SA_HOST + [("A", 11000, IN0), ("H", 1500, IN0), ("H", 1500, IN0),
                                ("R", 120, ACKP)], SA_LOAD,
                     dict(pk=[("ACK", 1), ("ZLP", 2), ("ZLP", 4)], ad=[5], rd=[1, 0], pv=COMMIT5), 26000),
    "A10b lost ACK": (SA_HOST + [("A", 11000, IN0), ("R", 120, BADACK),
                                 ("H", 300, P(T(S, 5))), ("H", 0, D0(GETDESC)), ("H", 1500, IN0)],
                      SA_LOAD, dict(pk=[("ACK", 1), ("ZLP", 2), ("ACK", 5)], ad=[5], rd=[1, 0],
                                    pv=COMMIT5), 30000),
    # ⭐ POS-4 (Wilson 12-01, OD-12 route (b)): the host takes our ZLP as corrupt and sends NO
    # handshake; its next token (a SETUP to the pending address) comes at the EARLIEST a host
    # may start one after a transaction it did not handshake -- 18 bit times after our EOP's
    # SE0 -> J at the fastest host rate ("R" counts from our release, the J bit after it).
    # The handshake wait is now a FALLTHROUGH ARM inside the response window: it times out,
    # TOP is armed, and that SETUP commits address 5 (trigger 2) and is ACKed. Before 12-01
    # the windowless wait swallowed it and only the host's retry was answered (`M_HS_PLAIN`,
    # the old program, is this scenario's must-fire).
    "A10c ACK absent": (SA_HOST + [("A", 11000, IN0), ("R", clock.usb_host_next_min_cycles() - V.D, P(T(S, 5))),
                                   ("H", 0, D0(GETDESC))],
                        SA_LOAD, dict(pk=[("ACK", 1), ("ZLP", 2), ("ACK", 4)], ad=[5], rd=[1, 0],
                                      pv=COMMIT5), 26000),
    # POS-4's other edge: the host's ACK starting one bit inside the response window
    # (window_end - 1 bit after our SE0 -> J) is still the handshake -- it commits, as A8
    "A10d late ACK": (SA_HOST + [("A", 11000, IN0), ("R", V.resp_window() - 2 * V.D, ACKP), ("H", 1500, IN0)],
                      SA_LOAD, dict(pk=[("ACK", 1), ("ZLP", 2)], ad=[5], rd=[1, 0], pv=COMMIT5), 22000),
    "A11 endpoint": ([("A", 800, IN0), ("A", 7000, P(T(IN, 0, 1))), ("R", 300, IN0), ("R", 120, ACKP)],
                     at(3000, V.load(V.DATA_LINE, 0)),
                     dict(pk=[("NAK", 0), ("NAK", 1), ("DATA", 2)], rd=[1, 0]), 22000),
    "A12 CRC5 mid": ([("A", 800, P(T(IN, 0, flip=13))), ("H", 1500, IN0)], [],
                     dict(pk=[("NAK", 1)]), 9000),
    "A12b CRC5 last": ([("A", 800, P(T(IN, 0, flip=15))), ("H", 1500, IN0)], [],
                       dict(pk=[("NAK", 1)]), 9000),
    "A13 bad SYNC": ([("A", 800, P(V.data(V.PID_DATA0, GETDESC, sync=0x84))), ("H", 200, IN0)], [],
                     dict(pk=[("NAK", 1)]), 12000),
    # gap 1 (Wilson 11-14): the addressed device's handshake follows its DATA at
    # T_IPD ("H", 0); we skip it (never transmit) and catch the host's next
    # SETUP. Red under the old RTOP (back to TOP at once: armed mid-reply).
    "A13b OUT to 7": ([("A", 800, P(T(OUT, 7))), ("H", 0, D0(GETDESC)), ("H", 0, ACKP),
                       ("H", 300, P(T(S, 0))), ("H", 0, D0(GETDESC))], [],
                      dict(pk=[("ACK", 4)]), 22000),
    # a FOREIGN IN, the addressed device's DATA at T_IPD, then an IN to us
    "A13e foreign IN": ([("A", 800, P(T(IN, 7))), ("H", 0, D0(GETDESC)),
                         ("H", 300, IN0)], [],
                        dict(pk=[("NAK", 2)]), 16000),
    # correction A's must-fires (Wilson 11-14): a responder starting JUST INSIDE
    # the window (window_end - 1 bit) is skipped; and with NO responder, an IN to
    # us arriving at the host's EARLIEST next token (18 bit times, fastest host)
    # is caught -- the FALLTHROUGH ARM timed out and TOP is armed in time.
    "A13f inside window": ([("A", 800, P(T(IN, 7))), ("H", V.resp_window() - V.D, D0(GETDESC)),
                            ("H", 300, IN0)], [],
                           dict(pk=[("NAK", 2)]), 16000),
    "A13g host timeout": ([("A", 800, P(T(IN, 7))), ("H", clock.usb_host_next_min_cycles(), IN0)], [],
                          dict(pk=[("NAK", 1)]), 12000),
    # QUAL's must-fires (Wilson 11-13/14, item 3): the reply we skip carries a
    # 12-cycle SE0 glitch near its end -- arm_j must NOT take it for the EOP
    # (M_QUAL_IGNORED re-arms TOP mid-reply and loses the IN that follows at
    # T_IPD); and a reply whose EOP is only 39 cycles -- arm_j MUST fire on it
    "Q1 glitch": ([("A", 800, P(T(IN, 7))), ("H", 0, glitch(D0(GETDESC), 400, 12)),
                   ("H", 0, IN0)], [],
                  dict(pk=[("NAK", 2)]), 16000),
    "Q2 short EOP": ([("A", 800, P(T(IN, 7))), ("H", 0, short_eop(D0(GETDESC), 39)),
                      ("H", 0, IN0)], [],
                     dict(pk=[("NAK", 2)]), 16000),
    # ⭐ RTL-13 (timer T4, the SE0 -> QUAL bound): the skipped reply's EOP SE0 cut to
    # USB_N_J - 1, USB_N_J, USB_N_J + 1 cycles (pe_engine: `usb_qual_ok = usb_se0c >= USB_N_J`,
    # read in the J-rise cycle, so a run of exactly USB_N_J qualifies). Under: arm_j does
    # NOT fire on the reply's EOP, the IN at T_IPD is lost, the lane re-arms on that IN's own
    # EOP and the next IN is NAKed. At and over: the reply's EOP is the EOP, both INs NAKed.
    # No bus reset in any (N_RST is far above). `M_QUAL_GT` (> for >=) turns Q3b red.
    **{"Q3%s EOP %d" % (s, clock.usb_se0q_n() + d): (
        [("A", 800, P(T(IN, 7))), ("H", 0, short_eop(D0(GETDESC), clock.usb_se0q_n() + d)),
         ("H", 0, IN0), ("H", 1500, IN0)], [],
        dict(pk=[("NAK", 3)] if d < 0 else [("NAK", 2), ("NAK", 3)]), 20000)
       for s, d in (("a", -1), ("b", 0), ("c", 1))},
    # ⭐ RTL-14 (timer T6, the response window's bound): the foreign reply's SOP edge one cycle
    # inside, ON, and one cycle past the RTOP FT ARM's deadline (t6_x, t6_problems). Inside and
    # on: skipped as the reply (FT edge -> its EOP -> TOP); past: the timeout (REARM -> TOP),
    # TOP armed only after that SOP, so it catches a later edge of the reply and drops it; the
    # IN after it is answered either way. A legal reply starts by E + resp_window (TRSPIPD2);
    # this one starts ~130 cycles later. `M_FT_TMO_LATE` (deadline + 1) turns T6c red.
    **{"T6%s reply %+d" % (s, d): (
        [("A", 800, P(T(IN, 7))), ("H", t6_x(d), D0(GETDESC)), ("H", 300, IN0)], [],
        dict(pk=[("NAK", 2)], t6=d), 16000)
       for s, d in (("a", -1), ("b", 0), ("c", 1))},
    "A13c stray DATA": ([("A", 800, D0(GETDESC)), ("H", 300, P(T(S, 0))), ("H", 0, D0(GETDESC))], [],
                        dict(pk=[("ACK", 2)]), 18000),
    "A13d data commit": ([("A", 800, IN0), ("A", 4000, D0(T(S, 5)[2:] + [0] * 6)), ("H", 1500, IN0)],
                         at(3000, V.ctl(I.ctl_pending_addr(5))),
                         dict(pk=[("NAK", 0), ("NAK", 2)], ad=[], pv=PEND5), 16000),
}

#: (define, what, the scenario it must turn red, program variant?)
MUTANTS = [
    ("M_ADDR_EARLY", "the address moves on the pending write", "A7 pending", False),
    ("M_ADDR_NOCHECK", "ADDR_OK reads 1", "A8 commit", False),
    ("M_ADDR_ACK_ONLY", "no commit on a token to the pending address", "A10b lost ACK", False),
    ("M_EP_NOCHECK", "READY ignores the endpoint", "A11 endpoint", False),
    ("M_CRC5_OK", "every CRC5 passes", "A12 CRC5 mid", False),
    ("M_ADDR_OK_EARLY", "ADDR_OK latched before the CRC5", "A12b CRC5 last", False),
    ("M_COMMIT_ON_DATA", "the commit without the PID qualifier", "A13d data commit", False),
    ("M_CTL_AS_QUEUE", "tag 2 lands in queue 2", "A9 new addr", False),
    ("M_SYNC_ABORT_REARM", "the abort re-arms without the SE0 wait", "A13 bad SYNC", True),
    ("M_PID_ANY", "an unexpected PID taken as SETUP", "A13c stray DATA", True),
    # the FALLTHROUGH window (Wilson 11-14): a timeout that HALTS loses the lane
    # (A7: nobody answers the foreign token); an edge that does NOT skip PC+1
    # takes the timeout path on a reply and re-arms TOP mid-packet (A13b)
    ("M_FT_HALTS", "the window's timeout halts the lane", "A7 pending", False),
    ("M_FT_NOSKIP", "the window's edge does not skip PC+1", "A13b OUT to 7", False),
    ("M_QUAL_IGNORED", "arm_j's SE0 qualifier ignored", "Q1 glitch", False),
    ("M_QUAL_GT", "arm_j's SE0 qualifier as > USB_N_J (T4 by one)", "Q3b EOP %d" % clock.usb_se0q_n(), False),
    ("M_FT_TMO_LATE", "the FT ARM's deadline one cycle late (T6 by one)", "T6c reply +1", False),
    # POS-4 (Wilson 12-01, OD-12): the old windowless handshake wait swallows A10c's SETUP;
    # and the USB lane's FT ARM raising no slot request (its edge word not fetched first,
    # so not ready at the edge) is reported by the engine's FTUSB check / the measured margin
    ("M_HS_PLAIN", "the handshake wait without its window", "A10c ACK absent", True),
    ("M_FT_USB_NORAISE", "the USB lane's FT edge word not fetched first", "A8 commit", False),
]


#: ⭐ THE COVERAGE SWEEP'S tb_usbdev ARMS (Wilson 11-13: the v2 benches join the
#: sweep): this gate's 13 scenarios and run_usbrst's, each on its own image and
#: window, so the device side (address, token check, bus reset, handshakes) is
#: reached. Reach only; each scenario is judged by its own gate.
COV_DIR = "probe_cov_usbdev"
#: ⛔ THE IMAGE FILES, NAMED (Wilson 11-14): the device image is usbdev_dev.hex
#: in the coverage arms and the gate path alike (the wire-feed row: WITNESS (sim)
#: + OWED (hw)); the no-USB image keeps its name (it carries no feed)
IMAGE_FILES = {"dev": "usbdev_dev.hex", "nousb": "nousb.hex"}


def coverage_arms():
    """[(label, plusargs)] for test/benchset.py's tb_usbdev; scripts + images under COV_DIR."""
    import run_usbrst as RS
    d = os.path.join(os.path.dirname(HERE), COV_DIR)
    os.makedirs(d, exist_ok=True)
    imgs = {"dev": V.image(), "nousb": V.image_nousb()}
    for k, im in imgs.items():
        write_dev(os.path.join(d, IMAGE_FILES[k]), k, im)
        sim_run.cov_image("run_usbaddr", os.path.join(d, IMAGE_FILES[k]))
    rows = [("addr_" + n.split()[0], h, l, nc, (0, 0), "dev") for n, (h, l, _e, nc) in SCEN.items()]
    rows += [("rst_" + n.split()[0], h, l, nc, win or (0, 0), RS.IMAGE_OF.get(n, "dev"))
             for n, (h, l, _e, nc, win, _lng) in RS.SCEN.items()]
    arms = []
    for tag, host, loads, ncyc, (w0, w1), im in rows:
        hf, lf = V.write_scripts(d, tag, host, loads)
        rel = lambda p: COV_DIR + "/" + os.path.basename(p)
        arms.append((tag, ["+IMG=%s/%s" % (COV_DIR, IMAGE_FILES[im]), "+HOST=" + rel(hf), "+LOAD=" + rel(lf),
                           "+NCYC=%d" % ncyc, "+W0=%d" % w0, "+W1=%d" % w1]))
    return arms


def run_all(vvp, tmp, tag, pool, img, names=None):
    jobs = {}
    for name, (host, loads, exp, ncyc) in SCEN.items():
        if names is not None and name not in names:
            continue
        hf, lf = V.write_scripts(tmp, "%s_%s" % (tag, name.split()[0]), host, loads)
        jobs[name] = (host, exp, pool.submit(V.sim, vvp, img, hf, lf, ncyc))
    res, sops, jits = {}, [], []
    for name, (host, exp, fut) in jobs.items():
        r = fut.result()
        p, s, j = V.judge(name, r, host, exp)
        if "t6" in exp and r["end"]:
            tp, tm = t6_problems(name, r, host, exp["t6"])
            p = p + tp
            if tag == "base" and tm:
                T6_MEAS.append((name, exp["t6"]) + tm)
        res[name] = p
        sops += s
        jits += j
    return res, sops, jits


#: ⭐ S1 (Wilson 11-14, row 3's independent decoder): the longest buffer packet
#: with WORST-CASE stuffing (run_usbbuf's B7 payload, 8 x 0xFF) loaded on EP0
#: and taken by an IN -- the replies above carry no stuffed bit, and the
#: stuff-bit must-fire needs one on the chip's wire. As A11, the first IN
#: (NAKed) makes the USB lane live, so tag 3 lands in the buffer.
SIG_EXTRA = {
    "S1 stuffed": ([("A", 800, IN0), ("A", 7000, IN0), ("R", 120, ACKP)],
                   at(3000, V.load(V.B.MAX_LINE, 0)),
                   [(V.PID_NAME[V.PID_NAK], []),
                    (V.PID_NAME[V.PID_DATA1], list(V.B.MAX_PAYLOAD))], 14000),
}


def sigrok_scenarios():
    """[(name, host, loads, [(PID name, bytes)], ncyc)]: every scenario of this
    gate and run_usbrst's on the device image (the multi-millisecond idle
    ones excepted: no reply, nothing to decode), plus S1"""
    import run_usbrst as RS
    out = [(n, h, l, [V.carried(k) for k, _i in e["pk"]], nc) for n, (h, l, e, nc) in SCEN.items()]
    out += [(n, h, l, [V.carried(k) for k, _i in e["pk"]], nc)
            for n, (h, l, e, nc, _w, lng) in RS.SCEN.items()
            if not lng and RS.IMAGE_OF.get(n, "dev") == "dev"]
    out += [(n, h, l, x, nc) for n, (h, l, x, nc) in SIG_EXTRA.items()]
    return out


def sigrok_cross(vvp, tmp, img, pool):
    """Row 3's INDEPENDENT DECODER: every scenario's device drive, captured
    from the simulation and concatenated into ONE wire capture, decoded by
    sigrok (usb_signalling -> usb_packet) and compared packet by packet with
    what each reply must carry. Must-fires: a stuffed bit flipped on the wire
    (S1) and a payload byte planted wrong in the expectation, each red.
    -> (problems, packets compared)"""
    probs = []
    jobs = []
    for name, host, loads, exp, ncyc in sigrok_scenarios():
        hf, lf = V.write_scripts(tmp, "sig_%s" % name.split()[0], host, loads)
        jobs.append((name, exp, ncyc, pool.submit(V.sim, vvp, img, hf, lf, ncyc)))
    cap, segs, wins = bytearray(), [], {}
    for name, exp, ncyc, fut in jobs:
        r = fut.result()
        if not r["end"]:
            probs.append("sigrok cross-check: %s: no END (%s)" % (name, r["tail"]))
            continue
        base = len(cap)
        cap += V.wire_capture(r["tx"], ncyc)
        segs.append((name, base, len(cap), exp))
        wins[name] = V.drive_windows(r["tx"], base)
    path = os.path.join(tmp, "usbdev_wire.bin")
    with open(path, "wb") as fh:
        fh.write(bytes(cap))
    rc, ev = V.sigrok_usb(path)
    pk = V.decoded_packets(ev)
    n_exp = sum(len(e) for _n, _a, _b, e in segs)
    print("  S   sigrok (usb_signalling %s -> usb_packet) on the chip's wire: rc %d, "
          "%d packet(s) decoded, %d expected over %d scenario(s)"
          % (V.SIGROK_SPEED[clock.USB_LS_RATE], rc, len(pk), n_exp, len(segs)))
    if rc != 0:
        probs.append("sigrok cross-check: sigrok-cli rc %d: %s" % (rc, [t for _s, _c, t in ev][-3:]))
        return probs, 0
    sp = V.sigrok_judge(segs, pk)
    print("      every reply == what it must carry (PID, payload), no sigrok error: %s"
          % ("exact" if not sp else "*** " + sp[0]))
    probs += sp
    if not any(p["pid"] for p in pk):
        probs.append("sigrok cross-check: no packet decoded at all")
    # must-fire 1: the FIRST stuffed bit of S1's reply inverted on the wire
    s1 = [s for s in segs if s[0] == "S1 stuffed"]
    if not s1:
        probs.append("sigrok cross-check: S1 did not run")
    else:
        name, a, b, exp = s1[0]
        bad, at_ = V.stuff_bit_flip(cap, wins[name])
        if at_ is None:
            probs.append("must-fire: S1's reply carries no stuffed bit to flip")
        else:
            mpath = os.path.join(tmp, "usbdev_wire_stuffflip.bin")
            with open(mpath, "wb") as fh:
                fh.write(bytes(bad[a:b]))
            mrc, mev = V.sigrok_usb(mpath)
            mp = V.sigrok_judge([(name, 0, b - a, exp)], V.decoded_packets(mev))
            print("  Sm1 a stuffed bit flipped on S1's wire (sample %d) -> %s"
                  % (at_ - a, ("red  ok: " + mp[0][:70]) if mp else "*** STAYED GREEN"))
            if mrc != 0 or not mp:
                probs.append("must-fire: the flipped stuffed bit stayed green (rc %d)" % mrc)
    # must-fire 2: one payload byte planted wrong in the expectation
    dseg = [s for s in segs if any(d for _p, d in s[3])]
    if not dseg:
        probs.append("must-fire: no scenario carries a payload to plant")
    else:
        name, a, b, exp = dseg[0]
        k = next(i for i, (_p, d) in enumerate(exp) if d)
        wrong = list(exp)
        wrong[k] = (exp[k][0], [exp[k][1][0] ^ 0x01] + list(exp[k][1][1:]))
        mp = V.sigrok_judge([(name, a, b, wrong)], pk)
        print("  Sm2 %s's first DATA byte planted wrong in the golden -> %s"
              % (name, ("red  ok") if mp else "*** STAYED GREEN"))
        if not mp:
            probs.append("must-fire: the planted DATA byte stayed green")
    return probs, sum(1 for p in pk if p["pid"])


def write_dev(path, nm, im):
    """the device image is an IMAGE OF RECORD (Wilson 11-15 stamp ruling): written
    --require-cert with its stamp sidecar (an uncertified device image raises, nothing
    written); every other image as before"""
    if nm == "dev":
        import cert_stamp as CS
        CS.write(path, im, require_cert=True)
    else:
        I.write_image(path, im)


def write_img(tmp, nm, im):
    path = os.path.join(tmp, IMAGE_FILES.get(nm, "usbaddr_%s.hex" % nm))
    write_dev(path, nm, im)
    sim_run.scratch_image(GEN, path)
    return path


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("The USB device address, the token check, decisions after the packet (bundle 6)")
    print("=" * 78)
    probs = V.premise_problems()
    print("  golden premises (CRC5 residual 01100, SETUP-to-0 = 2D 00 10): %s"
          % ("hold" if not probs else "*** " + probs[0]))
    im = V.image()
    pr = I.branch_problems(im)
    if pr:
        probs.append("the device image refused by pe_isa: %s" % pr)
    print("  device program: %d words" % len(V.device_program()))
    q2 = I.branch_problems(V.image_q2())
    print("  Q2  pe_isa on a USB image drawing queue 2: %s" % ("refused" if q2 else "*** ACCEPTED"))
    # correction A (Wilson 11-14), GENERATED: the FALLTHROUGH window's latest
    # expiry + the timeout path to TOP's arm_sop <= the host's earliest next token
    wp = V.resp_window_problems()
    print("  W1  response window: walk %d + window %d + to TOP %d <= host %d: %s"
          % (V.rtop_walk_max(), V.resp_window(), V.rtop_to_top_max(),
             clock.usb_host_next_min_cycles(), "ok" if not wp else "*** " + wp[0]))
    probs += wp
    # must-fire: the host's TIMEOUT taken as the window (the error correction A
    # names) must be red
    wm = V.resp_window_problems(window=clock.USB_HOST_RESP_WAIT_BITS * V.D)
    print("  W1m the host's 18-bit timeout as the window -> %s" % ("red  ok" if wm else "*** STAYED GREEN"))
    if not wm:
        probs.append("must-fire: the host-timeout window stayed green")
    # POS-4 (Wilson 12-01, OD-12 route (b)): the handshake window clears before the host's
    # next token, and the ready-by-edge bound, each with a must-fire
    hp = V.hs_window_problems()
    print("  W2  handshake window: walk %d + window %d + to TOP %d <= host %d: %s"
          % (V.hs_walk_max(), V.resp_window(), V.rtop_to_top_max(),
             clock.usb_host_next_min_cycles(), "ok" if not hp else "*** " + hp[0]))
    probs += hp
    hm = V.hs_window_problems(window=clock.USB_HOST_RESP_WAIT_BITS * V.D)
    print("  W2m the host's 18-bit timeout as the handshake window -> %s" % ("red  ok" if hm else "*** STAYED GREEN"))
    if not hm:
        probs.append("must-fire: the host-timeout handshake window stayed green")
    b = V.hs_edge_bound()
    eb = V.hs_edge_problems()
    print("  W3  ready-by-edge bound: FT ARM captured <= E + %d, edge word <= E + %d, host SOP >= E + %d "
          "(TIPD): margin %d: %s" % (b["cap_ft"], b["edge_word"], b["tipd"], b["margin"],
                                    "ok" if not eb else "*** " + eb[0]))
    probs += eb
    for kw, what in (({"n_other_arm_lanes": 3}, "three other ARM lanes (outside the lift)"),
                     ({"tipd": 0}, "a host SOP at our EOP (no turnaround)")):
        mb = V.hs_edge_problems(**kw)
        print("  W3m %-44s -> %s" % (what, "red  ok" if mb else "*** STAYED GREEN"))
        if not mb:
            probs.append("must-fire: the bound stayed green with %s" % what)
    if not any("queue 2" in x for x in q2):
        probs.append("pe_isa accepted a USB image drawing queue 2")
    for v in ("M_SYNC_ABORT_REARM", "M_PID_ANY", "M_HS_PLAIN"):
        pv = I.branch_problems(V.image(v))
        if pv:
            probs.append("program mutant %s refused by pe_isa (it must assemble): %s" % (v, pv))
    tmp = tempfile.mkdtemp(prefix="pe_usbaddr_")
    img = write_img(tmp, "dev", im)
    vvp = os.path.join(tmp, "usbaddr.vvp")
    V.build(vvp)
    with ThreadPoolExecutor(max_workers=8) as pool:
        res, sops, jits = run_all(vvp, tmp, "base", pool, img)
        print("\n  A7-A13d")
        for name, p in res.items():
            print("    %-18s %s" % (name, "exact" if not p else "*** " + p[0]))
            probs += p
        print("    M19 MEASURED: device SOP after the host's EOP: %d..%d cycles over %d replies "
              "(window %d..%d); worst %d" % (min(sops), max(sops), len(sops), V.TURN_LO, V.TURN_HI,
                                             max(sops)))
        print("    MEASURED: worst device edge lateness off the bit grid: %d cycle(s) (J = %d)"
              % (max(jits or [0]), V.J_MAX))
        # POS-4 MEASURED: every handshake FT ARM's edge word against its arming / its edge
        fm = list(V.FT_MARGINS)
        ems = [e for _n, _a, e in fm if e is not None]
        print("    W3 MEASURED: %d handshake FT ARM(s), %d edge(s): edge word before arming by "
              "%s..%s cycles; before the edge by min %s"
              % (len(fm), len(ems), min((a for _n, a, _e in fm), default="-"),
                 max((a for _n, a, _e in fm), default="-"), min(ems, default="-")))
        if not ems or min(ems) <= 0:
            probs.append("POS-4: no positive measured edge margin (%s)" % (ems or "no edge"))
        # RTL-14 MEASURED: the RTOP FT ARM's deadline (T6)
        for n, d, a, ed in T6_MEAS:
            print("    T6 MEASURED: %-14s RTOP ARM armed E + %d; reply edge at deadline %+d -> %s"
                  % (n, a, d, ("FT edge, armed + %d (window %d)" % (ed, V.resp_window()))
                     if ed is not None else "timeout to TOP"))
        if len(T6_MEAS) != 3:
            probs.append("T6: %d of 3 measurements" % len(T6_MEAS))
        print("\n  must-fires (each red in its target scenario)")
        for d, what, target, prog in MUTANTS:
            if prog:
                mimg = write_img(tmp, d, V.image(d))
                mv = vvp
            else:
                mimg = img
                mv = os.path.join(tmp, "usbaddr_%s.vvp" % d)
                try:
                    V.build(mv, [d])
                except RuntimeError as exc:
                    probs.append("%s: %s" % (d, exc))
                    continue
            r, _s, _j = run_all(mv, tmp, d, pool, mimg)
            red = [(n, p[0]) for n, p in r.items() if p]
            hit = target in dict(red)
            print("    %-20s %-40s %s" % (d, what, ("RED in %d of %d; target %s: %s" % (
                len(red), len(r), target, dict(red)[target][:60])) if hit else
                "*** target %s GREEN (red: %s)" % (target, [n for n, _ in red])))
            if not hit:
                probs.append("%s did not turn its target %s red" % (d, target))
        print("\n  row 3's independent decoder (sigrok, Wilson 11-14)")
        sg, n_sig = sigrok_cross(vvp, tmp, img, pool)
        probs += sg
        print("    MEASURED: %d device packet(s) compared against sigrok's decode" % n_sig)
    print()
    if probs:
        print("  GATE usbaddr: FAILED (%d)" % len(probs))
        for x in probs:
            print("    - %s" % x)
        return 1
    print("  GATE usbaddr: PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
