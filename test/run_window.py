#!/usr/bin/env python3
"""run_window -- the WINDOW COUNTER gate (v2 step 2; design draft 1, 12-01; Wilson's §6 rulings
owed before merge).

One chip, test/tb_within.v: lane 0 drops CS (A), opens a window (WIN lo, prescale), arms a
WINDOWED ARM on B (uio3 fall, hi in the ARM's delay), then toggles SCK and raises CS. The peer
pulls B low DLY cycles after each CS fall. Every other lane is parked.

  PASS ARMS (plain ARM -- a fired window HALTS the lane, l_timeout, ovr):
    x1 / x16 / x256 / x4096:  inside [lo, hi) -> no timeout, live, the first SCK after B
                               early (< lo)    -> timeout AT B (early), lane halted
                               late  (> hi)    -> timeout at the window's hi, lane halted
    x1 never (no B)                            -> timeout at hi
  PASS ARMS (FALLTHROUGH ARM -- a fired window RETIRES to PC+1, a marker word with a long delay):
    x1 inside -> SCK right after B (the edge path, PC+2)
    x1 early  -> live, no timeout, SCK only after the marker's delay (the timeout path)
    x1 late   -> live, no timeout, SCK after hi
  TOP OF RANGE (RTL-15, timer T8): hi = 1023 at x4096 (~4.19 M cycles, ~70 ms at 60 MHz), judged
    to the cycle against the derivation in `top_late`: top_inside (B reaches the ARM one cycle
    before count 1023) is a hit; top_at_hi (on the 1023 cycle) and top_never are LATE exactly
    there, once (one notice), the lane halted. Each top run is the real length (no bench
    prescale override exists): NCYC_TOP cycles, ~10 min of vvp each -- so these arms (TOP_CASES)
    and their must-fire M_WIN_HI_GT (TOP_MUTANTS) run in test/run_window_top.py, a CI-only gate,
    not here; their judging, images and derivation live HERE and that runner imports them.
  NO-WINDOW ARM: a windowed ARM with no WIN before it (past pe_isa, a test-only image) is
    refused at dispatch: config_err, the lane halts, no timeout.
  MUST-FIRES (each a planted RTL mutant; its arm must go RED):
    M_WIN_NO_EARLY      x1 early is accepted as a hit
    M_WIN_LATE_PASS     x1 late never times out at hi
    M_WIN_PRESCALE_X1   x16 inside times out (the window ran 16x fast)
    M_WIN_STALE         the no-window ARM is judged against the old window instead of refused
    M_WIN_NOTE_SIDE     the host notice says LATE for an early verdict
    M_WIN_NO_BLIND      an early B inside the blind interval reads LATE at hi (Wilson 12-01)
    M_WIN_HI_GT         the hi compare as > (RTL-15): at hi = 1023 the saturated count never
                        passes it, so top_never never closes (the lane hangs armed) --
                        run by test/run_window_top.py (TOP_MUTANTS), not here
  BLIND INTERVAL (Wilson 12-01): WIN names B and snapshots it; a B edge between WIN's writeback and
    the ARM being armed fires EARLY at the arming (arm "blind"); a B RESTING at the target level
    never fires (arm "rest", bench +BLOW). A B that toggles out and back inside the interval, or
    moves before WIN's writeback, is invisible -- documented, not detected. Arm "blind_a": WIN placed
    BEFORE A's LEVEL (WIN, A, ARM -- agent 2 / Wilson 12-01), B falls 5 cycles after A: EARLY.
  NOTICE: every fired window frames RX kind 6 = {early, 0000, lane} to the host (Wilson 12-01:
    early and late distinguishable without a status bit); a hit or a refusal frames none.
  STATIC: pe_isa refuses a windowed ARM with no WIN before it, a WIN with no windowed ARM after
    it, hi <= lo, delay 0, and a windowed two-pin LEVEL ARM; accepts the gate's own images.

iverilog on Windows. Every run under a psutil watchdog. POSITIVE TOKEN: `GATE window: PASSED`.
"""
from __future__ import annotations

import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import pe_isa as I            # noqa: E402
import run_within_mf as W     # noqa: E402  (its watchdog runner, build and log reader)
from toolchain import banner, tool   # noqa: E402

CS, SCK, B = 0, 1, 3          # uo_out[0] = A's wire, uo_out[1] = SCK, uio3 = B
GAP = 20                      # every LEVEL / WIN delay (D*)
MARK = 60                     # the FT timeout word's delay: SCK on that path comes >= MARK after it
NCYC = 40000
#: prescale -> (lo, hi) in ticks. The prescaler is shared and free-running, so a window's first
#: tick comes up to (ps - 1) cycles early: lo ends in [w0 + (lo-1)*ps + 1, w0 + lo*ps] and hi
#: in [w0 + (hi-1)*ps + 1, w0 + hi*ps] (w0 = the WIN's writeback, ~A + GAP). lo >= 2 ticks at
#: x256 / x4096 so an early B is early whatever the prescaler's phase.
WIN = {1: (100, 300), 16: (10, 30), 256: (2, 5), 4096: (2, 4)}
#: prescale -> B's delay after A (cycles) for early / inside / late: each clear of the band
DLY = {1: (70, 220, 420), 16: (100, 320, 600), 256: (170, 790, 1500),
       4096: (2020, 10020, 16900)}
MUTANTS = ("M_WIN_NO_EARLY", "M_WIN_LATE_PASS", "M_WIN_PRESCALE_X1", "M_WIN_STALE",
           "M_WIN_NOTE_SIDE", "M_WIN_NO_BLIND")
#: the top-of-range must-fire: run by test/run_window_top.py (a ~4.2 M-cycle arm)
TOP_MUTANTS = ("M_WIN_HI_GT",)
#: each must-fire's arm (case, prescale): the mutant must turn it RED
MF_ARM = {"M_WIN_NO_EARLY": ("early", 1), "M_WIN_LATE_PASS": ("late", 1),
          "M_WIN_PRESCALE_X1": ("inside", 16), "M_WIN_STALE": ("nowin", 1),
          "M_WIN_NOTE_SIDE": ("early", 1), "M_WIN_NO_BLIND": ("blind", 1),
          "M_WIN_HI_GT": ("top_never", 4096)}
#: RTL-15 (timer T8): the TOP of the range, hi = 1023 ticks at x4096 (lo 2). The count is 10 bits
#: and saturates at 1023, LATE = (count >= hi), the windowed ARM has no timeout of its own
#: (notmo), so LATE is the only way out. Derived: WIN's writeback w0 = A + GAP - 1 opens the
#: count at 0; the shared prescaler reads win_pre = cyc - PRE0 (PRE0 = the bench cycle the engine
#: left reset, measured 3 for this image); a x4096 tick is a cycle with win_pre % 4096 == 0, the
#: count is k one cycle after the k-th tick, so count == 1023 (the LATE verdict) at
#: tick1 + 1022 * 4096 + 1, tick1 = the first tick cycle after w0 (outward band: within one tick
#: of w0 + 1023 * 4096). The lane's T (timeout sticky) follows the verdict by T_LAG cycles; a B
#: edge reaches the ARM's compare B_LAG cycles after the peer drives it.
TOP = (2, 1023)
PRE0, T_LAG, B_LAG = 3, 2, 3       # measured 12-01 (probe): verdict 4,190,212, T 4,190,214
#: each top run is ~4.2 M cycles, ~10 min of vvp: the watchdog's time cap is raised for them only
TOP_CAP_S = 1800
TOP_A = 122                   # A (lane 0's CS fall) in the top image, measured; judged below
NCYC_TOP = 4200000
#: the sim_run scratch-image generator these images are recorded under (run_window_top sets its own)
GENERATOR = "run_window"


def top_late(a):
    """the cycle the top window's LATE verdict is due (count reaches 1023), from A"""
    w0 = a + GAP - 1
    t1 = w0 + 1 + (-(w0 + 1 - PRE0)) % 4096
    return t1 + 1022 * 4096 + 1


def image(ps, ft=False, second_arm=False, control=False, win_first=False, win=None):
    """`control`: the same program with NO window -- WIN replaced by a non-driving LEVEL of the
    same delay, the ARM unwindowed with a long timeout -- the edge path's reference timing."""
    lo, hi = win or WIN[ps]
    l0 = I.ACT_BASE
    cs0 = I.act(I.OP_LEVEL, I.UO0 + CS, 0, GAP)
    if control:
        win = I.act(I.OP_LEVEL, I.UO0 + 3, 0, GAP)
        arm = I.act(I.OP_ARM, B, 0, (1 << I.DLY_W) - 1, mod=I.ARM_MOD_FT if ft else 0)
    else:
        win = I.act_win(lo, ps, GAP, pin=B, level=0)          # WIN names B (the blind interval)
        arm = I.act(I.OP_ARM, B, 0, hi, count=I.ARM_CNT_WIN, mod=I.ARM_MOD_FT if ft else 0)
    body = [I.act(I.OP_LEVEL, I.UO0 + SCK, 1, GAP), I.act(I.OP_LEVEL, I.UO0 + SCK, 0, GAP)]
    if second_arm:     # a windowed ARM with no WIN of its own (the no-window arm)
        body += [I.act(I.OP_ARM, B, 1, hi, count=I.ARM_CNT_WIN)]
    body += [I.act(I.OP_LEVEL, I.UO0 + CS, 1, 400), I.act(I.OP_REARM, 0, 1, 12)]
    prog = ([win, cs0, arm] if win_first else [cs0, win, arm]) + ([I.act(I.OP_LEVEL, I.UO0 + 2, 1, MARK)] if ft else []) + body
    lp = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    headers = [I.hdr(I.UO0, I.UO0, 1, 12, 0, 24, 36, l0)]
    for n in range(1, I.N_LANES):
        headers.append(I.hdr(n + 3, n + 3, 0, 500, 0, 200, 240, lp))   # uio4..7, off B
    return I.join_image(headers, prog)


def run_case(vvp, tmp, tag, img, dly, blow=False, ncyc=NCYC):
    import sim_run
    cap = W.CAP_S
    if ncyc > NCYC:
        W.CAP_S = max(cap, TOP_CAP_S)
    try:
        return _run_case(vvp, tmp, tag, img, dly, blow, ncyc, sim_run)
    finally:
        W.CAP_S = cap


def _run_case(vvp, tmp, tag, img, dly, blow, ncyc, sim_run):
    ip =os.path.join(tmp, "win_%s.hex" % tag)
    I.write_image(ip, img)
    sim_run.scratch_image(GENERATOR, ip)
    fp = os.path.join(tmp, "win_%s.feed" % tag)
    with open(fp, "w", encoding="ascii", newline="\n") as fh:
        fh.write("5a\n" * 16)
    op = os.path.join(tmp, "win_%s.log" % tag)
    rc, out = W.run(sim_run.vvp(["-n", vvp, "+IMG=%s" % ip, "+NBYTES=%d" % I.STORE_BYTES,
                                 "+OUT=%s" % op, "+FEED=%s" % fp, "+CS=%d" % CS, "+SCK=%d" % SCK,
                                 "+B=%d" % B, "+DLY=%d" % dly, "+NCYC=%d" % ncyc]
                                + (["+BLOW"] if blow else []), images=[ip]))
    if not os.path.isfile(op):
        raise RuntimeError("tb_within wrote no log (%s): %s" % (tag, out[-400:]))
    ev = {"A": [], "B": [], "K": [], "T": [], "N": []}
    st = {}
    with open(op, encoding="ascii") as fh:
        for ln in fh:
            t = ln.split()
            if t and t[0] == "N":
                ev["N"].append((int(t[1]), int(t[2])))     # (cycle, notice data byte)
            elif t and t[0] in ev:
                ev[t[0]].append(int(t[1]))
            elif t and t[0] == "S":
                st = {k: int(v) for k, v in (kv.split("=") for kv in t[1:])}
    return ev, st


#: the edge path's reference gap (first SCK - B) from the unwindowed control, per FT kind
REF = {}


def judge(case, ps, ev, st):
    """-> None if the arm behaved as the window says, else the reason. An in-window edge must
    give EXACTLY the control's edge-path timing (REF): the window changes nothing on a hit."""
    lo, hi = TOP if case.startswith("top_") else WIN[ps]
    if not st or not ev["A"]:
        return "no frame / no status"
    a = ev["A"][0]
    t = ev["T"][0] if ev["T"] else None
    b = next((x for x in ev["B"] if x >= a), None)
    k = next((x for x in ev["K"] if x > a), None)
    # the window opens at the WIN's writeback, ~GAP after A; one tick of band each side
    w0 = a + GAP
    # the window verdict notice (RX kind 6, Wilson 12-01): {early, 0000, lane}; lane 0 here
    want = {"early": 0x80, "ft_early": 0x80, "late": 0x00, "never": 0x00, "ft_late": 0x00,
            "blind": 0x80, "rest": 0x00, "blind_a": 0x80, "top_at_hi": 0x00, "top_never": 0x00}
    notes = [d for _c, d in ev["N"]]
    if case in want:
        if not notes or notes[0] != want[case]:
            return "notice %s, want kind-6 data 0x%02x (%s on lane 0)" \
                % (["0x%02x" % d for d in notes[:3]] or "none", want[case],
                   "EARLY" if want[case] & 0x80 else "LATE")
    elif notes:
        return "a window notice %s on a %s (no window fired)" % (["0x%02x" % d for d in notes[:3]], case)
    if case in ("top_at_hi", "top_never"):
        # exactly one verdict, LATE, at the derived cycle; one notice; the lane halted
        due = top_late(a)
        if a != TOP_A:
            return "A at %d, the top arms are derived for A = %d" % (a, TOP_A)
        if len(notes) != 1:
            return "%d window notices, want exactly 1" % len(notes)
        if t is None or t != due + T_LAG or st["live0"] != 0 or st["ovr"] != 1:
            return "top LATE: T %s (want %d = verdict %d + %d), live %s ovr %s"                 % (t, due + T_LAG, due, T_LAG, st["live0"], st["ovr"])
        if k is not None and k < t:
            return "SCK at %d before the verdict at %d" % (k, t)
        if case == "top_at_hi" and (b is None or b + B_LAG != due):
            return "top_at_hi: B %s does not reach the ARM on the verdict cycle %d" % (b, due)
    elif case == "top_inside":
        # the edge reaches the ARM one cycle before count == 1023: a hit, the edge path's timing
        due = top_late(a)
        if a != TOP_A:
            return "A at %d, the top arms are derived for A = %d" % (a, TOP_A)
        if b is None or b + B_LAG != due - 1:
            return "top_inside: B %s does not reach the ARM at verdict - 1 (%d)" % (b, due - 1)
        if t is not None or st["live0"] != 1:
            return "timeout %s / live %s on the last in-window tick" % (t, st["live0"])
        if k is None or k - b != REF[False]:
            return "first SCK %s - B %s != the control's edge-path gap %s" % (k, b, REF[False])
    elif case == "inside":
        if t is not None or st["live0"] != 1:
            return "timeout %s / live %s on an in-window B" % (t, st["live0"])
        if b is None or k is None or k - b != REF[False]:
            return "first SCK %s - B %s != the control's edge-path gap %s" % (k, b, REF[False])
    elif case in ("blind", "blind_a"):
        # B fell between WIN's snapshot and the ARM being armed: EARLY at the arming, lane halted
        if t is None or st["live0"] != 0 or not t <= a + 4 * GAP:
            return "blind-interval B: verdict %s, live %s (want EARLY by ~A + %d)" % (t, st["live0"], 4 * GAP)
    elif case == "rest":
        # B rests LOW at the target from the start: no edge, no EARLY -- the window closes LATE at hi
        if t is None or not (w0 + (hi - 1) * ps <= t <= w0 + hi * ps + 40):
            return "resting B: verdict %s, want LATE at hi %d" % (t, w0 + hi * ps)
    elif case in ("early", "late", "never"):
        if t is None or st["live0"] != 0 or st["ovr"] != 1:
            return "no halt: timeout %s, live %s, ovr %s" % (t, st["live0"], st["ovr"])
        if k is not None and k < t:
            return "SCK at %d before the verdict at %d" % (k, t)
        if case == "early" and not (b is not None and b <= t <= b + 10):
            return "early verdict at %s, B at %s" % (t, b)
        if case in ("late", "never") and not (w0 + (hi - 1) * ps <= t <= w0 + hi * ps + 40):
            return "late verdict at %d, window hi at %d" % (t, w0 + hi * ps)
    elif case == "ft_inside":
        if t is not None or st["live0"] != 1 or b is None or k is None or k - b != REF[True]:
            return "FT inside: timeout %s live %s B %s SCK %s (control gap %s)" \
                % (t, st["live0"], b, k, REF[True])
    elif case == "ft_early":
        if t is not None or st["live0"] != 1 or b is None or k is None or not k >= b + MARK:
            return "FT early: timeout %s live %s B %s SCK %s (timeout path needs SCK >= B + %d)" \
                % (t, st["live0"], b, k, MARK)
    elif case == "ft_late":
        if t is not None or st["live0"] != 1 or k is None or not k >= w0 + (hi - 1) * ps + MARK:
            return "FT late: timeout %s live %s SCK %s (hi at %d)" % (t, st["live0"], k, w0 + hi * ps)
    elif case == "nowin":
        if t is not None or st["live0"] != 0:
            return "no-window ARM: timeout %s live %s (expected the config_err halt)" \
                % (t, st["live0"])
    return None


def dly_of(case, ps):
    if case.startswith("top_"):     # A + DLY = B; B + B_LAG = the verdict cycle (- 1 inside)
        a0 = TOP_A
        return {"top_inside": top_late(a0) - 1 - B_LAG - a0,
                "top_at_hi": top_late(a0) - B_LAG - a0, "top_never": 0}[case]
    e, n, l = DLY[ps]
    span = {"early": e, "inside": n, "late": l, "never": 0,
            "blind": GAP + 5, "rest": 0,
            "blind_a": 5}                    # WIN placed BEFORE A: B falls 5 cycles after A     # blind: after WIN's snapshot (~A + GAP + 2), before arming
    if case.startswith("ft_"):
        return span[case[3:]]
    if case == "nowin":
        return span["inside"]
    return span[case]


def cases():
    out = []
    for ps in (1, 16, 256, 4096):
        for c in ("inside", "early", "late"):
            out.append((c, ps))
    out += [("never", 1), ("ft_inside", 1), ("ft_early", 1), ("ft_late", 1), ("nowin", 1),
            ("blind", 1), ("rest", 1), ("blind_a", 1)]
    return out


#: the top-of-range arms (RTL-15): run by test/run_window_top.py, not by this gate's main()
TOP_CASES = [("top_inside", 4096), ("top_at_hi", 4096), ("top_never", 4096)]


def img_for(case, ps):
    return image(ps, ft=case.startswith("ft_"), second_arm=(case == "nowin"),
                 win_first=(case == "blind_a"), win=TOP if case.startswith("top_") else None)


def own_image_problems(case_list):
    """pe_isa must accept every image the gate runs (the no-window arm is refused on purpose)"""
    probs = []
    for c, ps in case_list:
        if c == "nowin":
            continue
        p = I.arm_problems(img_for(c, ps))
        if p:
            probs.append("pe_isa refuses the gate's own %s x%d image: %s" % (c, ps, p[:2]))
    return probs


def static_checks():
    probs = own_image_problems(cases())
    must = {
        "windowed ARM with no WIN": image(1, second_arm=True),
        "WIN with no windowed ARM": I.join_image(
            [I.hdr(I.UO0, I.UO0, 1, 12, 0, 24, 36, I.ACT_BASE)] * I.N_LANES,
            [I.act_win(5, 1, GAP), I.act(I.OP_LEVEL, I.UO0, 1, GAP), I.act(I.OP_REARM, 0, 1, 12)]),
        "hi <= lo": I.join_image(
            [I.hdr(I.UO0, I.UO0, 1, 12, 0, 24, 36, I.ACT_BASE)] * I.N_LANES,
            [I.act_win(50, 1, GAP), I.act(I.OP_ARM, B, 0, 50, count=I.ARM_CNT_WIN),
             I.act(I.OP_REARM, 0, 1, 12)]),
        "windowed two-pin LEVEL ARM": I.join_image(
            [I.hdr(I.UO0, I.UO0, 1, 12, 0, 24, 36, I.ACT_BASE)] * I.N_LANES,
            [I.act_win(5, 1, GAP), I.act(I.OP_ARM, B, 0, 50, pinb=2, count=I.ARM_CNT_WIN,
                                         mod=I.ARM_MOD_LEVEL2), I.act(I.OP_REARM, 0, 1, 12)]),
    }
    for name, img in must.items():
        if not I.arm_problems(img):
            probs.append("pe_isa ACCEPTS a %s" % name)
    print("  static: pe_isa refuses %d planted window images, accepts the gate's own: %s"
          % (len(must), "ok" if not probs else "*** NO"))
    return probs


def build(tmp, name, define=None):
    """-> (the vvp path, None) or (None, the build log tail)"""
    import run_pit_capture as RP
    vvp = os.path.join(tmp, name)
    rc, out = W.run([tool("iverilog"), "-g2012", "-I", ROOT] + (["-D%s" % define] if define else [])
                    + ["-o", vvp, "-s", W.TOP, W.BENCH] + RP.RTL)
    return (vvp, None) if rc == 0 else (None, out)


def measure_refs(vvp, tmp, fts=(False, True)):
    """the unwindowed control's edge-path gap into REF, per FT kind -> problems"""
    probs = []
    for ft in fts:
        ev, st = run_case(vvp, tmp, "control_%s" % ("ft" if ft else "plain"),
                          image(1, ft=ft, control=True), DLY[1][1])
        b = next((x for x in ev["B"] if ev["A"] and x >= ev["A"][0]), None)
        k = next((x for x in ev["K"] if b is not None and x > b), None)
        REF[ft] = (k - b) if (b is not None and k is not None) else None
        print("  control %-5s (no window): B %s first SCK %s -> edge-path gap %s"
              % ("FT" if ft else "plain", b, k, REF[ft]))
        if REF[ft] is None or ev["T"]:
            probs.append("control %s: no edge path measured" % ("FT" if ft else "plain"))
    return probs


def ncyc_of(c):
    return NCYC_TOP if c.startswith("top_") else NCYC


def pass_arm(vvp, tmp, c, ps):
    """run + judge one pass arm, print its line -> problems"""
    ev, st = run_case(vvp, tmp, "%s_%d" % (c, ps), img_for(c, ps), dly_of(c, ps),
                      blow=(c == "rest"), ncyc=ncyc_of(c))
    why = judge(c, ps, ev, st)
    print("  pass  x%-5d %-10s DLY %6d  A %s B %s T %s first SCK %s live %s  %s"
          % (ps, c, dly_of(c, ps), ev["A"][:1], ev["B"][:1], ev["T"][:1],
             [x for x in ev["K"] if ev["A"] and x > ev["A"][0]][:1], st.get("live0"),
             "ok" if why is None else "*** " + why))
    return ["%s x%d: %s" % (c, ps, why)] if why else []


def must_fire(tmp, m):
    """build mutant m, run its MF_ARM arm, which must go RED -> problems"""
    mv, out = build(tmp, "tb_win_%s.vvp" % m, define=m)
    if mv is None:
        return ["%s: build failed" % m]
    c, ps = MF_ARM[m]
    ev, st = run_case(mv, tmp, "%s_%s_%d" % (m, c, ps), img_for(c, ps), dly_of(c, ps),
                      blow=(c == "rest"), ncyc=ncyc_of(c))
    why = judge(c, ps, ev, st)
    print("  must-fire %-18s on %s x%d: %s" % (m, c, ps, "red  ok -- " + why if why
                                              else "*** MUST-FIRE FAILED (the arm passed)"))
    return [] if why else ["%s: its arm passed" % m]


def finish(probs, gate):
    """the run summary and the GATE line -> exit code"""
    mx =max((mb for _n, mb, _s, _w in W.PEAK), default=0)
    print("  runs %d, peak RSS %.0f MB, wall %.1f s" % (len(W.PEAK), mx, sum(s for _n, _m, s, _w in W.PEAK)))
    for p in probs:
        print("  ***", p)
    print()
    print("GATE %s: %s" % (gate, "PASSED" if not probs else "FAILED (%d)" % len(probs)))
    return 1 if probs else 0


#: the coverage sweep's arms (Nathan 12-02, Q2): this gate's own pass cases on tb_within, written
#: under COV_DIR -- the sweep measures REACH, this gate judges. The top-of-range arms (TOP_CASES,
#: ~4.2 M cycles each) are left out on cost.
COV_DIR = "probe_cov_window"


def coverage_arms():
    """[(label, plusargs)] for test/benchset.py's tb_within; images under COV_DIR, "cwin_"-prefixed
    (the image universe keys images by name)."""
    import sim_run
    os.makedirs(os.path.join(ROOT, COV_DIR), exist_ok=True)
    feed = "%s/cwin.feed" % COV_DIR
    with open(os.path.join(ROOT, feed), "w", encoding="ascii", newline="\n") as fh:
        fh.write("5a\n" * 16)
    out = []
    for c, ps in cases():
        tag = "%s_%d" % (c, ps)
        f = "%s/cwin_%s.hex" % (COV_DIR, tag)
        I.write_image(os.path.join(ROOT, f), img_for(c, ps))
        sim_run.cov_image("run_window", os.path.join(ROOT, f))
        out.append(("win_" + tag, ["+IMG=" + f, "+NBYTES=%d" % I.STORE_BYTES,
                                   "+OUT=%s/cwin_%s.log" % (COV_DIR, tag), "+FEED=" + feed,
                                   "+CS=%d" % CS, "+SCK=%d" % SCK, "+B=%d" % B,
                                   "+DLY=%d" % dly_of(c, ps), "+NCYC=%d" % NCYC]
                    + (["+BLOW"] if c == "rest" else [])))
    return out


def main() -> int:
    banner("iverilog", "vvp")
    probs = static_checks()
    with tempfile.TemporaryDirectory(prefix="pe_window_") as tmp:
        vvp, out = build(tmp, "tb_win.vvp")
        if vvp is None:
            print("*** build failed: %s" % out[-600:])
            return 1
        probs += measure_refs(vvp, tmp)
        for c, ps in cases():
            probs += pass_arm(vvp, tmp, c, ps)
        for m in MUTANTS:
            probs += must_fire(tmp, m)
    return finish(probs, "window")


if __name__ == "__main__":
    sys.exit(main())
