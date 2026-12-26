"""run_flags -- the inter-lane event flags (Wilson 11-19, the 11-09 semantics) on
the RTL: POST counts, WAIT is an ENABLE that consumes one count.

Lane 1 POSTS: a no-op wait, POST on flag 1 (the WRONG flag: it must release
nothing), uio[1] high, POST on flag 5 (40 cycles later), ..., uio[1] low, POST on
flag 5 again. Lane 0 WAITS: WAIT on flag 5, uio[0] high, WAIT on flag 5, uio[0] low.
Flag 5 uses the third index bit (pinb[2]).

Judged on tb_pair's uio[1:0] change events: uio[1] rises, then uio[0] rises
POST_LAG..POST_LAG+SLACK after it (the POST is 40 cycles after the rise, plus the
pick / dispatch), then uio[1] falls, then uio[0] falls the same lag after that.
Must-fires: M_FLAG_NOGATE (WAIT does not hold the lane: uio[0] rises first) and
M_FLAG_NOCONSUME (WAIT never consumes: the second WAIT passes on the first count,
uio[0] falls before uio[1]). pe_isa refuses a flag word with pinb[3] set.
The lag bound (pe_isa.flag_lag_problems): the compiler proves posted - consumed <= 7
on every flag or refuses the image -- ping-pong and a burst of 7 accepted, a burst of
8 and a free-running poster refused; must-fire LAG_NO_CYCLE_MUT.
V2E4 (RTL-11, timer T10, docs/V2_DEFECTS.md), FIXED (Wilson 12-01, option 1): a POST
more than 2^15 cycles after the WAIT's release used to stall the waiter to release + 2^16
(the signed 16-bit release compare read the stale timestamp as future). A blocked head
WAIT's lateness is now capped at 2^14. Late arms at G = 32,741 / 32,841 / 40,001 / 105,001
/ 70,001 must resume at the pick alone, like a prompt POST; a WAIT 16,380 late (under the
cap) must give the M_WAIT_NO_CAP build's (= the old RTL's) pin trace event for event, and
one 16,400 late must not (the cap is live just past 2^14). Must-fire M_WAIT_NO_CAP: the
old stall, 2^16 - (G mod 2^16) + D, back on the three arms with G mod 2^16 >= 2^15.
T11 (RTL-10, the WAIT not late): tb_pair's +FLMON prints the flag counts' moves (FP: the
POST's writeback, FC: the WAIT's consume at its pick). A WAIT is picked at
max(its own release, the POST's writeback + 1): count 1 at its release (the POST 23 cycles
ahead, or landing the cycle before) -> on schedule; the POST landing on the release cycle
or later -> the very next pick. Arms t11 c1 / before / at / c0, judged exactly; the main
image's two POSTs FC - FP = 1 and its lags inside POST_LAG..+SLACK. Must-fire
M_FLAG_AV_LATE (the count seen one cycle late): before, at, c0 red.
OBSERVE (23) is neutral to the counts (12-26, rtl_contracts observe_no_consume /
observe_no_post, the JLane FLAG_WAIT closure's reading of setF / waitH): two POSTs, two
OBSERVEs, CMP_BRANCH on 2 taken. Must-fires M_OBSERVE_CONSUMES (the second look sees 1) and
S_OBSERVE_POSTS (a scratch copy of pe_engine.v: OBSERVE also POSTs, the second look sees 3).
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
from toolchain import banner, tool, scratch_sub  # noqa: E402
import pe_isa as I                      # noqa: E402
import sim_run                          # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

BENCH = "test/tb_pair.v"
RTL = ["src/pe_engine.v", "src/pe_store.v", "src/project.v"]
GEN = "run_flags"
PA, PB = 0, 1                 # uio[0] (the waiter's pin), uio[1] (the poster's)
D = 40                        # every word's delay: above D* = 20
F_WRONG, F = 1, 5             # the flag posted first (wrong), the flag waited on
POST_LAG = D                  # the POST follows the poster's edge by one word
SLACK = 12                    # pick + dispatch + pin register, cycles
NCYC = 2000
MUTANTS = [("M_FLAG_NOGATE", "WAIT does not hold the lane"),
           ("M_FLAG_NOCONSUME", "WAIT never consumes its count")]
#: judged by late_checks (the V2E4 arms), not by problems() on the POST / WAIT image
LATE_MUTANTS = [("M_WAIT_NO_CAP", "no lateness cap: the V2E4 stall (the RTL before 12-01)")]


def image(bad_index=False):
    l0 = I.ACT_BASE
    p0 = [I.act_wait(F, D), I.act(I.OP_LEVEL, PA, 1, D), I.act_wait(F, D),
          I.act(I.OP_LEVEL, PA, 0, D), I.act(I.OP_REARM, 0, 0, 500)]
    l1 = l0 + len(p0) * I.ACT_BYTES
    p1 = [I.act(I.OP_LEVEL, I.PIN_NONE, 0, 300), I.act_post(F_WRONG, D),
          I.act(I.OP_LEVEL, PB, 1, D), I.act_post(F, 300),
          I.act(I.OP_LEVEL, PB, 0, D), I.act_post(F, D), I.act(I.OP_REARM, 0, 0, 500)]
    lp = l1 + len(p1) * I.ACT_BYTES
    park = [I.act(I.OP_REARM, 0, 0, 500)]
    prog = p0 + p1 + park
    if bad_index:
        w = bytearray(I.act(I.OP_FLAG_SET, 0, 0, D, pinb=8))
        prog[l1 // I.ACT_BYTES - l0 // I.ACT_BYTES + 1] = bytes(w)
    hdrs = [I.hdr(PA, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l0),
            I.hdr(PB, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l1)]
    for n in range(2, I.N_LANES):
        hdrs.append(I.hdr(n + 2, n + 2, 0, 500, 0, 200, 240, lp))
    return I.join_image(hdrs, prog)


F_OBS = 3                     # the flag OBSERVE reads

#: scratch-built mutants this file kills (gate_mutant_kills' SCRATCH table). 12-26: OBSERVE is
#: neutral to the flag counts (JLane K6FlagProgP: setF / waitH read only POST and WAIT, so the
#: closure needs OBSERVE to move neither) -- M_OBSERVE_CONSUMES plants the consume half,
#: S_OBSERVE_POSTS the post half; the OBSERVE image catches both (the second look sees 1 / 3)
SCRATCH_MUTANTS = {
    "S_OBSERVE_POSTS": "OBSERVE also POSTs one count on its flag (fl_post + 1 at its writeback)",
}
OBS_LANDMARK = "              l_rx[cur] <= l_order[cur] ? obs_rev : obs_cnt;\n"


def observe_posts_engine(tmp):
    """a scratch copy of src/pe_engine.v with S_OBSERVE_POSTS planted (src/ is never edited)"""
    with open(os.path.join(ROOT, "src", "pe_engine.v"), encoding="utf-8", newline="") as fh:
        txt = fh.read().replace("\r\n", "\n")
    txt = scratch_sub(txt, OBS_LANDMARK, OBS_LANDMARK
                      + "              fl_post[a_pinb[FLW-1:0]] <= fl_post[a_pinb[FLW-1:0]]"
                      " + {{(FCW-1){1'b0}}, 1'b1};  // S_OBSERVE_POSTS\n", "S_OBSERVE_POSTS")
    out = os.path.join(tmp, "pe_engine_S_OBSERVE_POSTS.v")
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(txt)
    return out


def observe_image(rx_clobber=False, order=I.ORDER_LSB):
    """OBSERVE (Wilson 11-19): lane 1 POSTs flag 3 twice; lane 0 waits, OBSERVEs it
    TWICE (no consume: still 2), CMP_BRANCH on 2 -> taken drives uio[0] high, not
    taken drives uio[1] high. `rx_clobber`: a self-timed receive, then the OBSERVE,
    then the CMP -- the RX-liveness refusal's planted case (pe_isa only, not run)."""
    l0 = I.ACT_BASE
    taken = 6
    p0 = [I.act(I.OP_LEVEL, I.PIN_NONE, 0, 400),
          I.act_observe(F_OBS, D), I.act_observe(F_OBS, D),
          I.act_cmp_branch(2, taken, I.BR_W_MIN),
          I.act(I.OP_LEVEL, PB, 1, D), I.act(I.OP_REARM, 0, 0, 500),
          I.act(I.OP_LEVEL, PA, 1, D), I.act(I.OP_REARM, 0, 0, 500)]
    if rx_clobber:
        p0[0] = I.act_shiftin_timed(PB, D, 8)
    l1 = l0 + len(p0) * I.ACT_BYTES
    p1 = [I.act_post(F_OBS, D), I.act_post(F_OBS, D), I.act(I.OP_REARM, 0, 0, 500)]
    park = l0 + 5 * I.ACT_BYTES
    hdrs = [I.hdr(PA, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l0, order=order),
            I.hdr(I.PIN_NONE, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l1)]
    for n in range(2, I.N_LANES):
        hdrs.append(I.hdr(n + 2, n + 2, 0, 500, 0, 200, 240, park))
    return I.join_image(hdrs, p0 + p1)


F_ACK = 2                     # the acknowledgement flag of the lag-bound images


def lag_image(kind, n=1):
    """the lag bound's planted images (pe_isa only, not run), lanes 0 / 1 both LOOPING:
      "pingpong"  lane 1 POSTs F then WAITs F_ACK; lane 0 WAITs F then POSTs F_ACK (lag 1)
      "burst"     lane 1 POSTs F `n` times, then WAITs F_ACK; lane 0 WAITs F `n` times,
                  then POSTs F_ACK (lag n)
      "free"      lane 1 POSTs F every pass with no acknowledgement (no bound)"""
    l0 = I.ACT_BASE
    loop = I.act(I.OP_REARM, 0, 1, D)                # looping: back to the base
    nw = n if kind == "burst" else 1
    p0 = [I.act_wait(F, D) for _ in range(nw)] + [I.act_post(F_ACK, D), loop]
    l1 = l0 + len(p0) * I.ACT_BYTES
    if kind == "free":
        p1 = [I.act_post(F, D), I.act(I.OP_LEVEL, PB, 1, D), loop]
    else:
        p1 = [I.act_post(F, D) for _ in range(1 if kind == "pingpong" else n)]
        p1 += [I.act_wait(F_ACK, D), loop]
    park = l1 + len(p1) * I.ACT_BYTES
    hdrs = [I.hdr(PA, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l0),
            I.hdr(PB, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l1)]
    for k in range(2, I.N_LANES):
        hdrs.append(I.hdr(k + 2, k + 2, 0, 500, 0, 200, 240, park))
    return I.join_image(hdrs, p0 + p1 + [I.act(I.OP_REARM, 0, 0, 500)])


F_WRAP_ACK = 0                # the wrap arm's acknowledgement flag
WRAP_N = I.FLAG_LAG_MAX       # POSTs (and WAITs) per data flag per pass: the lag bound
WRAP_PASSES = 9               # flag 0 counts once per pass: 8 to wrap, one more to see it
WRAP_NCYC = 30000


def wrap_image():
    """THE FLAG ARM (Wilson 11-20): every flag's posted AND consumed count runs 0 -> 7 and
    wraps mod 8, under a lag the compiler proves. Both lanes LOOP:
      lane 1  POST flags 1..7, WRAP_N times each; uio[1] high; WAIT flag 0; uio[1] low
      lane 0  a 400-cycle start (lane 1 runs WRAP_N POSTs ahead on flag 1: the lag reaches
              the bound), WAIT flags 1..7 WRAP_N times each; uio[0] high; POST flag 0;
              uio[0] low
    pe_isa's R2: data flags lag <= 7 (a 1, b 7: k1 7 + k2 0), flag 0 lag <= 1. The data
    counts wrap on pass 2; flag 0 (one count a pass) after 8 passes."""
    l0 = I.ACT_BASE
    loop = I.act(I.OP_REARM, 0, 1, D)
    p0 = [I.act(I.OP_LEVEL, I.PIN_NONE, 0, 400)]
    p0 += [I.act_wait(f, D) for f in range(1, I.N_FLAGS) for _ in range(WRAP_N)]
    p0 += [I.act(I.OP_LEVEL, PA, 1, D), I.act_post(F_WRAP_ACK, D), I.act(I.OP_LEVEL, PA, 0, D), loop]
    l1 = l0 + len(p0) * I.ACT_BYTES
    p1 = [I.act_post(f, D) for f in range(1, I.N_FLAGS) for _ in range(WRAP_N)]
    p1 += [I.act(I.OP_LEVEL, PB, 1, D), I.act_wait(F_WRAP_ACK, D), I.act(I.OP_LEVEL, PB, 0, D), loop]
    park = l1 + len(p1) * I.ACT_BYTES
    hdrs = [I.hdr(PA, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l0),
            I.hdr(PB, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l1)]
    for k in range(2, I.N_LANES):
        hdrs.append(I.hdr(k + 2, k + 2, 0, 500, 0, 200, 240, park))
    return I.join_image(hdrs, p0 + p1 + [I.act(I.OP_REARM, 0, 0, 500)])


TS_HALF = 1 << 15             # pe_engine TS_W = 16: the signed window of the release compare
LATE_CHUNK = 1000             # one no-op word's delay (DLY_W = 10: at most 1023)


TRAIN_N = 255                 # the toggle train's LOOP count (its maximum)


def late_image(gap, train=False):
    """RTL-11 (timer T10, the timestamp wrap): a WAIT whose POST lands `gap` cycles after
    the WAIT's own release.
      lane 0  uio[0] high (D); WAIT flag F (D); uio[0] low (D); park
      lane 1  uio[1] high, then no-op words totalling ~gap + 2D; POST F (D); uio[1] low (D)
    The WAIT is released at rise0 + D; the POST writes back at fall1 - D. The waiter's
    fall should follow the POSTer's by the pick alone.
    `train`: after its fall, lane 0 runs TRAIN_N passes of [high D, low D, LOOP W] -- the
    catch-up burst (back to back while late) and the on-schedule edges after it, so the
    pin trace shows where the lane's stamp stood after the WAIT."""
    l0 = I.ACT_BASE
    p0 = [I.act(I.OP_LEVEL, PA, 1, D), I.act_wait(F, D), I.act(I.OP_LEVEL, PA, 0, D)]
    if train:
        p0 += [I.act(I.OP_LEVEL, PA, 1, D), I.act(I.OP_LEVEL, PA, 0, D),
               I.act_loop(TRAIN_N, 2, I.BR_W_MIN)]
    p0 += [I.act(I.OP_REARM, 0, 0, 500)]
    l1 = l0 + len(p0) * I.ACT_BYTES
    tot = gap + 2 * D
    dl = [LATE_CHUNK] * (tot // LATE_CHUNK) + ([tot % LATE_CHUNK] if tot % LATE_CHUNK else [])
    p1 = [I.act(I.OP_LEVEL, PB, 1, dl[0])]
    p1 += [I.act(I.OP_LEVEL, I.PIN_NONE, 0, x) for x in dl[1:]]
    if len(dl) == 1:
        p1.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, 1))
    p1 += [I.act_post(F, D), I.act(I.OP_LEVEL, PB, 0, D), I.act(I.OP_REARM, 0, 0, 500)]
    park = l1 + len(p1) * I.ACT_BYTES
    hdrs = [I.hdr(PA, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l0),
            I.hdr(PB, I.PIN_NONE, 1, D, 0, 2 * D, 3 * D, l1)]
    for n in range(2, I.N_LANES):
        hdrs.append(I.hdr(n + 2, n + 2, 0, 500, 0, 200, 240, park))
    return I.join_image(hdrs, p0 + p1 + [I.act(I.OP_REARM, 0, 0, 500)])


def late_measure(vvp, tmp, gap, tag=""):
    """(G, lat, faults) for one late arm: G = the POST's writeback minus the WAIT's release
    (measured), lat = the waiter's next edge minus the POST's writeback"""
    p = os.path.join(tmp, "flags_late%s_%d.hex" % (tag, gap))
    I.write_image(p, late_image(gap))
    sim_run.scratch_image(GEN, p)
    first, flt, _e = edges(vvp, p, ncyc=gap + 2 * TS_HALF + 3000)   # room for a stall
    r0, f0, f1 = first.get((PA, 1)), first.get((PA, 0)), first.get((PB, 0))
    if None in (r0, f0, f1):
        return None, None, flt
    return (f1 - D) - (r0 + D), f0 - (f1 - D), flt


#: the V2E4 arms: (name, gap) -- G (measured) is gap + 41 on tb_pair
LATE_ARMS = (("a", TS_HALF - 68), ("b", TS_HALF + 32), ("c", 40000 - 40),
             ("d", 105000 - 40), ("e", 70000 - 40))
LATE_PICK = 5                 # the waiter's fall after the POST's writeback: the pick alone
WCAP = 1 << 14                # the cap (pe_engine WCAP_LATE)
IDENT_GAP, EDGE_GAP = 16380 - 41, 16400 - 41   # G 16,380 (under the cap), 16,400 (over)


def late_stall(g):
    """the waiter's lat on the UNCAPPED RTL for a POST G after the release: the release reads
    as future while (G mod 2^16) >= 2^15, so the lane waits to release + 2^16 and its next
    word re-waits D from the same stamp; else the pick alone"""
    m = g % (2 * TS_HALF)
    return 2 * TS_HALF - m + D if m >= TS_HALF else LATE_PICK


def trace(vvp, img, ncyc):
    """every EV line (uio[1:0]'s drive and level, cycle by cycle) and the FLT line"""
    r = run(sim_run.vvp([vvp, "+IMG=%s" % img, "+NCYC=%d" % ncyc], images=[img]))
    out = r.stdout + r.stderr
    m = re.search(r"^FLT cfg=(\d) ovr=(\d)$", out, re.M)
    return (re.findall(r"^EV (\d+) (\d\d) (\d\d)$", out, re.M),
            (m.group(0) if m else "no FLT line"))


#: T11 (RTL-10): (arm, gap for late_image, what). The WAIT's on-schedule pick is FC = r0 + D - 1
#: (the LEVEL before it at stamp S shows its pin 2 cycles after its pick; the WAIT is picked at
#: S + D and its consume shows 1 cycle after), measured 12-02 on tb_pair.
T11_ARMS = (("c1", -79, "count 1 at the release: the POST 23 cycles ahead"),
            ("before", -46, "the POST's count visible on the release cycle"),
            ("at", -45, "the POST one cycle later: on the release edge"),
            ("c0", 40, "count 0: the WAIT blocked ~85 cycles"))
T11_PICK = 1                  # FC - FP when the WAIT waits on the POST: the next pick
T11_NEXT = 4                  # the late next word's pin after the WAIT's consume


def flag_moves(vvp, img, ncyc, f=F):
    """(EV list, FP cycles, FC cycles on flag f, FLT line) under +FLMON"""
    r = run(sim_run.vvp([vvp, "+IMG=%s" % img, "+FLMON", "+NCYC=%d" % ncyc], images=[img]))
    out = r.stdout + r.stderr
    fp = [int(c) for c, k in re.findall(r"^FP (\d+) (\d+)$", out, re.M) if int(k) == f]
    fc = [int(c) for c, k in re.findall(r"^FC (\d+) (\d+)$", out, re.M) if int(k) == f]
    m = re.search(r"^FLT cfg=(\d) ovr=(\d)$", out, re.M)
    return out, fp, fc, (m.group(0) if m else "no FLT line")


def t11_measure(vvp, tmp, gap):
    """{r0, f0, fp, fc, flt} for one T11 arm (late_image(gap) under +FLMON)"""
    p = os.path.join(tmp, "flags_t11_%d.hex" % (gap + 1000))
    if not os.path.isfile(p):
        I.write_image(p, late_image(gap))
        sim_run.scratch_image(GEN, p)
    out, fp, fc, flt = flag_moves(vvp, p, gap + 3000)
    first = {}
    for c, oe, o in re.findall(r"^EV (\d+) (\d\d) (\d\d)$", out, re.M):
        if oe[1] == "1":
            first.setdefault(int(o[1]), int(c))
    return dict(r0=first.get(1), f0=first.get(0), fp=fp, fc=fc, flt=flt)


def t11_problems(arm, m):
    """[problem] for one T11 arm, exact"""
    if m["flt"] != "FLT cfg=0 ovr=0" or None in (m["r0"], m["f0"]) or len(m["fp"]) != 1 \
            or len(m["fc"]) != 1:
        return ["T11 %s: edges / moves missing (%s, FP %s, FC %s)" % (arm, m["flt"], m["fp"], m["fc"])]
    r0, f0, fp, fc = m["r0"], m["f0"], m["fp"][0], m["fc"][0]
    sched = r0 + D - 1
    want = max(sched, fp + T11_PICK)
    p = []
    if fc != want:
        p.append("T11 %s: WAIT consumed at %d, want max(release %d, POST %d + %d) = %d"
                 % (arm, fc, sched, fp, T11_PICK, want))
    wf = r0 + 2 * D if fc <= sched + 2 else fc + T11_NEXT
    if arm in ("c1", "before", "c0") and f0 != wf:
        p.append("T11 %s: the next word's pin at %d, want %d" % (arm, f0, wf))
    return p


def t11_checks(vvp, tmp, p_main):
    """[problem]: T11 -- the WAIT's release latency when it is NOT late (the V2E4 cap is the
    >= 2^14 case, late_checks). Exact per arm (t11_problems); the shape c1 / before on
    schedule, at one cycle late, c0 at the POST + 1. Then the main POST / WAIT image: both
    flag-5 POSTs consumed one cycle after their writeback, its lags inside run_flags' bound."""
    out = []
    shape = {}
    for arm, gap, what in T11_ARMS:
        m = t11_measure(vvp, tmp, gap)
        pr = t11_problems(arm, m)
        ok = not pr
        fc, fp = (m["fc"] or [None])[0], (m["fp"] or [None])[0]
        rel = (fc - m["r0"] - (D - 1)) if None not in (fc, m["r0"]) else None
        shape[arm] = rel
        print("    %-6s %-48s POST %s, WAIT %s (FC - FP %s; %s the release)  %s"
              % (arm, what, fp, fc, (fc - fp) if None not in (fc, fp) else "-",
                 ("+%d after" % rel) if rel else "on", "ok" if ok else "*** " + pr[0]))
        out += pr
    if (shape.get("c1"), shape.get("before"), shape.get("at")) != (0, 0, 1):
        out.append("T11 shape: c1 / before / at %s cycles past the release, want 0 / 0 / 1"
                   % ((shape.get("c1"), shape.get("before"), shape.get("at")),))
    o, fp, fc, flt = flag_moves(vvp, p_main, NCYC)
    first, _f, _e = edges(vvp, p_main)
    lags = [first.get((PA, v), 0) - first.get((PB, v), 0) for v in (1, 0)]
    lag_ok = len(fp) == len(fc) == 2 and [c - q for c, q in zip(fc, fp)] == [T11_PICK] * 2
    print("    main   the POST / WAIT image: POSTs %s, WAITs consumed %s; lags %s (bound %d..%d)  %s"
          % (fp, fc, lags, POST_LAG, POST_LAG + SLACK, "ok" if lag_ok else "*** FC - FP"))
    if not lag_ok:
        out.append("T11 main image: POSTs %s, consumes %s, want each FC = FP + %d" % (fp, fc, T11_PICK))
    if not all(POST_LAG <= x <= POST_LAG + SLACK for x in lags):
        out.append("T11 main image lags %s outside %d..%d" % (lags, POST_LAG, POST_LAG + SLACK))
    return out


T11_MUTANTS = [("M_FLAG_AV_LATE", "the POST's count seen one cycle late", ("before", "at", "c0"))]


def late_checks(vvp, tmp):
    """[problem]: RTL-11, V2E4 (docs/V2_DEFECTS.md) -- FIXED, Wilson 12-01 option 1. The
    release compare reads `now - l_timestamp` as a signed 16-bit difference, and a head WAIT
    keeps its timestamp while it waits; the fix holds a blocked head WAIT's stamp at most
    2^14 behind `now`. Judged:
      (a) G 32,741  (b) G 32,841  (c) G 40,001  (d) G 105,001  (e) G 70,001
          lat == LATE_PICK (5) on every arm: the capped stamp is still released, so the
          waiter is picked as soon as its count is visible -- the same pick as a prompt POST
      identity: G 16,380 (under 2^14, the cap never fires) -- the full pin trace (every EV
          line, with a 255-pass toggle train after the WAIT) equals the M_WAIT_NO_CAP
          build's, event for event; boundary: G 16,400 (over) -- the traces DIFFER
      must-fire M_WAIT_NO_CAP: (b) (c) (d) back at the old stall, late_stall(G) +- 3;
          (a) and (e), whose G mod 2^16 < 2^15, at the pick (the old RTL's own luck)"""
    out = []
    for arm, gap in LATE_ARMS:
        g, lat, flt = late_measure(vvp, tmp, gap)
        if g is None:
            print("    (%s) *** an edge is missing (%s)" % (arm, flt))
            out.append("V2E4 arm %s: an edge is missing" % arm)
            continue
        print("    (%s) POST %6d cycles after release (G mod 2^16 %5d): waiter %5d cycles after "
              "the POST (want %d; uncapped RTL %d)  %s"
              % (arm, g, g % (2 * TS_HALF), lat, LATE_PICK, late_stall(g), flt))
        if flt != "FLT cfg=0 ovr=0":
            out.append("V2E4 arm %s faults: %s" % (arm, flt))
        if g < WCAP:
            out.append("V2E4 arm %s: G = %d is under the cap" % (arm, g))
        elif lat != LATE_PICK:
            out.append("V2E4 arm %s: lat %d, want %d (the pick alone)%s"
                       % (arm, lat, LATE_PICK, " -- the V2E4 stall is back"
                          if abs(lat - late_stall(g)) <= 3 else ""))
    mv = os.path.join(tmp, "flags_M_WAIT_NO_CAP.vvp")
    build(mv, ["M_WAIT_NO_CAP"])
    for what, gap, same in (("identity", IDENT_GAP, True), ("boundary", EDGE_GAP, False)):
        p = os.path.join(tmp, "flags_train_%d.hex" % gap)
        I.write_image(p, late_image(gap, train=True))
        sim_run.scratch_image(GEN, p)
        nc = gap + 3000 + TRAIN_N * (2 * D + I.BR_W_MIN)
        tf, ff = trace(vvp, p, nc)
        tm, fm = trace(mv, p, nc)
        diff = next((k for k in range(min(len(tf), len(tm))) if tf[k] != tm[k]),
                    None if len(tf) == len(tm) else min(len(tf), len(tm)))
        print("    %-8s G %d: %d / %d EV lines (fixed / M_WAIT_NO_CAP), %s%s  %s / %s"
              % (what, gap + 41, len(tf), len(tm), "identical" if diff is None else
                 "first difference at EV %d" % diff,
                 "" if diff is None else " (fixed %s, uncapped %s)"
                 % (tf[diff] if diff < len(tf) else "-", tm[diff] if diff < len(tm) else "-"),
                 ff, fm))
        if ff != "FLT cfg=0 ovr=0" or fm != "FLT cfg=0 ovr=0":
            out.append("V2E4 %s arm faults: %s / %s" % (what, ff, fm))
        if len(tf) < 2 * TRAIN_N:
            out.append("V2E4 %s arm: %d EV lines, the train did not run" % (what, len(tf)))
        if (diff is None) != same:
            out.append("V2E4 %s arm: G %d, traces %s -- want %s"
                       % (what, gap + 41, "identical" if diff is None else "differ",
                          "identical (under the cap)" if same else "a difference (the cap)"))
    for d, what in LATE_MUTANTS:
        print("    must-fire %s (%s):" % (d, what))
        red = 0
        for arm, gap in LATE_ARMS:
            g, lat, _f = late_measure(mv, tmp, gap, tag="_nocap")
            if g is None:
                out.append("%s arm %s: an edge is missing" % (d, arm))
                continue
            stall = late_stall(g)
            ok = abs(lat - stall) <= 3
            red += ok and lat != LATE_PICK
            print("      (%s) G %6d: waiter %5d cycles after the POST, the old stall %5d  %s"
                  % (arm, g, lat, stall, ("RED" if lat != LATE_PICK else "at the pick")
                     if ok else "*** NOT THE OLD RTL"))
            if not ok:
                out.append("%s arm %s: lat %d, the uncapped RTL gives %d" % (d, arm, lat, stall))
        if red != 3:
            out.append("%s: %d arms red, want 3 ((b) (c) (d))" % (d, red))
    return out


def wrap_checks(vvp, tmp):
    """[problem]: the flag arm proved and run. pe_isa accepts it with every flag's bound
    <= FLAG_LAG_MAX (data flags exactly 7: the arm is AT the bound); on the RTL both lanes
    complete >= WRAP_PASSES passes (uio[0] and uio[1] each rise that often), so every
    flag's posted and consumed counts have wrapped."""
    out = []
    img = wrap_image()
    q = I.flag_lag_problems(img)
    bds = [I.flag_lag_bound(img, f)[0] for f in range(I.N_FLAGS)]
    print("    lag proof: %s; bounds by flag %s" % ("accepted" if not q else "*** REFUSED %s" % q, bds))
    if q:
        out.append("flag arm refused by the lag proof: %s" % q)
    if bds[1:] != [WRAP_N] * (I.N_FLAGS - 1) or bds[F_WRAP_ACK] is None or bds[F_WRAP_ACK] > 1:
        out.append("flag arm bounds %s: want 7 on flags 1-7 and <= 1 on flag 0" % bds)
    p = os.path.join(tmp, "flags_wrap.hex")
    I.write_image(p, img)
    sim_run.scratch_image(GEN, p)
    r = run(sim_run.vvp([vvp, "+IMG=%s" % p, "+NCYC=%d" % WRAP_NCYC], images=[p]))
    txt = r.stdout + r.stderr
    ev = [(oe, o) for _c, oe, o in re.findall(r"^EV (\d+) (\d\d) (\d\d)$", txt, re.M)]
    rises = {0: 0, 1: 0}
    prev = {0: "0", 1: "0"}
    for oe, o in ev:
        for pin, ix in ((0, 1), (1, 0)):          # EV prints uio[1] uio[0]
            v = o[ix] if oe[ix] == "1" else prev[pin]
            if v == "1" and prev[pin] == "0":
                rises[pin] += 1
            prev[pin] = v
    flt = re.findall(r"^FLT .*$", txt, re.M)
    print("    RTL: %d / %d passes (uio[0] / uio[1] rises; want >= %d each) in %d cycles%s"
          % (rises[0], rises[1], WRAP_PASSES, WRAP_NCYC, (" " + flt[-1]) if flt else ""))
    if min(rises.values()) < WRAP_PASSES:
        out.append("flag arm: %s passes, want >= %d (a count did not wrap)" % (rises, WRAP_PASSES))
    return out


def lag_checks():
    """[problem]: the compiler's lag bound (Wilson 11-19: posted - consumed < 8 proved,
    else refused). Accepted with their bounds: this gate's two run images, the ping-pong
    (1) and a burst of FLAG_LAG_MAX (7). Refused: a burst of 8 (the boundary) and the
    free-running poster. Must-fire: LAG_NO_CYCLE_MUT (the positive-cycle check off)
    accepts the free-running poster."""
    out = []
    cases = [("the POST / WAIT image", image(), True),
             ("the OBSERVE image", observe_image(), True),
             ("ping-pong (lag 1)", lag_image("pingpong"), True),
             ("burst of %d" % I.FLAG_LAG_MAX, lag_image("burst", I.FLAG_LAG_MAX), True),
             ("burst of %d" % (I.FLAG_LAG_MAX + 1), lag_image("burst", I.FLAG_LAG_MAX + 1), False),
             ("free-running poster", lag_image("free"), False)]
    for what, img, want in cases:
        q = I.flag_lag_problems(img)
        b, how = I.flag_lag_bound(img, F)
        ok = (not q) == want
        print("    %-24s %-9s flag %d bound %s (%s)%s"
              % (what, "accepted" if not q else "refused", F, b, how or "-",
                 "" if ok else "  *** WRONG"))
        if not ok:
            out.append("lag bound: %s %s" % (what, "refused: %s" % q if q else "accepted"))
    I.LAG_NO_CYCLE_MUT = True
    try:
        mq = I.flag_lag_problems(lag_image("free"))
    finally:
        I.LAG_NO_CYCLE_MUT = False
    print("    must-fire LAG_NO_CYCLE_MUT (the positive-cycle check off): %s"
          % ("RED (the free-running poster accepted)" if not mq else "*** SURVIVED"))
    if mq:
        out.append("LAG_NO_CYCLE_MUT survived: the free-running poster still refused")
    return out


#: THE COVERAGE SWEEP'S flag ARMS (11-20): this gate's two run images on tb_pair --
#: POST / WAIT and OBSERVE -- so the flag lines are reached in the sweep. The sweep
#: measures REACH; the edge order and the OBSERVE branch stay judged by this runner.
COV_DIR = "probe_cov_flags"


def coverage_arms():
    """[(label, plusargs)] for test/benchset.py's tb_pair; images under COV_DIR,
    "flags_"-prefixed (the image universe keys images by name)."""
    os.makedirs(os.path.join(ROOT, COV_DIR), exist_ok=True)
    out = []
    # 11-20 (gate_coverage 4358): obs_msb, OBSERVE on an MSB-first lane (the count
    # lands bit-reversed, so the CMP takes the other arm; reach only)
    # 11-21 (Wilson 11-20, the flag arm): every flag's counts 0 -> 7 and the mod-8 wrap
    for k, img, nc in (("pw", image(), NCYC), ("obs", observe_image(), NCYC),
                       ("obs_msb", observe_image(order=I.ORDER_MSB), NCYC),
                       ("wrap", wrap_image(), WRAP_NCYC)):
        f = "%s/flags_%s.hex" % (COV_DIR, k)
        I.write_image(os.path.join(ROOT, f), img)
        sim_run.cov_image("run_flags", os.path.join(ROOT, f))
        out.append(("fl_" + k, ["+IMG=" + f, "+NCYC=%d" % nc]))
    return out


def run(cmd):
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")


def build(out, defines=(), eng=None):
    rtl = RTL if eng is None else [eng] + RTL[1:]
    r = run([tool("iverilog"), "-g2012", "-I", ROOT, "-o", out, "-s", "tb_pair"]
            + ["-D%s" % d for d in defines] + [BENCH] + rtl)
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (out, (r.stdout + r.stderr)[-400:]))


def edges(vvp, img, ncyc=NCYC):
    """{(pin, level): first cycle uio[pin] went to level while driven}, and the faults"""
    r = run(sim_run.vvp([vvp, "+IMG=%s" % img, "+NCYC=%d" % ncyc], images=[img]))
    out = r.stdout + r.stderr
    ev = [(int(c), oe, o) for c, oe, o in re.findall(r"^EV (\d+) (\d\d) (\d\d)$", out, re.M)]
    first, prev = {}, {0: None, 1: None}
    for c, oe, o in ev:
        for pin in (0, 1):
            if oe[1 - pin] != "1":
                continue
            v = int(o[1 - pin])
            # the first driven level counts as an edge (the pin was released before)
            if v != prev[pin]:
                first.setdefault((pin, v), c)
            prev[pin] = v
    m = re.search(r"^FLT cfg=(\d) ovr=(\d)$", out, re.M)
    return first, (m.group(0) if m else "no FLT line"), ("END" in out)


def problems(first):
    r1, f1 = first.get((PB, 1)), first.get((PB, 0))
    r0, f0 = first.get((PA, 1)), first.get((PA, 0))
    if None in (r1, f1, r0, f0):
        return ["an edge is missing: uio1 rise %s fall %s, uio0 rise %s fall %s"
                % (r1, f1, r0, f0)]
    p = []
    if not (r1 < r0 < f1 < f0):
        p.append("order: uio1 rise %d, uio0 rise %d, uio1 fall %d, uio0 fall %d -- want "
                 "rise1 < rise0 < fall1 < fall0" % (r1, r0, f1, f0))
    for what, a, b in (("rise", r1, r0), ("fall", f1, f0)):
        if not POST_LAG <= b - a <= POST_LAG + SLACK:
            p.append("%s: uio0 %d cycles after uio1 (want %d..%d: the POST, then the pick)"
                     % (what, b - a, POST_LAG, POST_LAG + SLACK))
    return p


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("FLAGS -- POST / WAIT (ENABLE, consumes one) on the RTL")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_flags_")
    img = image()
    p = os.path.join(tmp, "flags_pw.hex")
    I.write_image(p, img)
    sim_run.scratch_image(GEN, p)
    vvp = os.path.join(tmp, "flags.vvp")
    build(vvp)
    first, flt, ended = edges(vvp, p)
    print("    edges: %s   %s" % ({"%s%d" % ("uio1" if k[0] else "uio0", k[1]): v
                                  for k, v in sorted(first.items())}, flt))
    pr = problems(first) + ([] if flt == "FLT cfg=0 ovr=0" else ["faults: " + flt]) \
        + ([] if ended else ["the bench did not finish"])
    print("    %s" % ("POST / WAIT in order, each wait released by its POST" if not pr
                      else "*** " + "; ".join(pr)))
    probs += pr
    sp = I.flag_word_problems(image(bad_index=True))
    ok = bool(sp) and not I.flag_word_problems(img)
    print("    pe_isa: a POST with pinb[3] set %s; the valid image %s"
          % ("refused" if sp else "*** ACCEPTED",
             "accepted" if not I.flag_word_problems(img) else "*** REFUSED"))
    if not ok:
        probs.append("pe_isa's flag index refusal")
    print("\n  OBSERVE (Wilson 11-19): two POSTs, two OBSERVEs, CMP_BRANCH on 2")
    po = os.path.join(tmp, "flags_obs.hex")
    oimg = observe_image()
    I.write_image(po, oimg)
    sim_run.scratch_image(GEN, po)
    ofirst, oflt, _oe = edges(vvp, po)
    ook = (PA, 1) in ofirst and (PB, 1) not in ofirst and oflt == "FLT cfg=0 ovr=0"
    print("    %s  (edges %s, %s)" % ("taken: the count is 2 after two looks" if ook
                                     else "*** NOT TAKEN", sorted(ofirst), oflt))
    if not ook:
        probs.append("OBSERVE: CMP_BRANCH on 2 not taken after two POSTs and two OBSERVEs")
    mv = os.path.join(tmp, "flags_M_OBSERVE_CONSUMES.vvp")
    build(mv, ["M_OBSERVE_CONSUMES"])
    mfirst, _f, _e = edges(mv, po)
    mred = (PA, 1) not in mfirst
    print("    must-fire M_OBSERVE_CONSUMES (OBSERVE consumes): %s"
          % ("RED (not taken: the second look saw 1)" if mred else "*** SURVIVED"))
    if not mred:
        probs.append("M_OBSERVE_CONSUMES survived")
    pv = os.path.join(tmp, "flags_S_OBSERVE_POSTS.vvp")
    build(pv, eng=observe_posts_engine(tmp))
    pfirst, _f, _e = edges(pv, po)
    pred = (PA, 1) not in pfirst
    print("    must-fire S_OBSERVE_POSTS (OBSERVE posts): %s"
          % ("RED (not taken: the second look saw 3)" if pred else "*** SURVIVED"))
    if not pred:
        probs.append("S_OBSERVE_POSTS survived")
    rp = I.observe_rx_problems(observe_image(rx_clobber=True))
    cp = I.observe_rx_problems(oimg)
    print("    RX liveness: an OBSERVE between a receive and its CMP %s; the clean image %s"
          % (("refused (%s)" % rp[0]) if rp else "*** ACCEPTED",
             "accepted" if not cp else "*** REFUSED: %s" % cp))
    if not rp or cp:
        probs.append("pe_isa's OBSERVE RX-liveness refusal")

    print("\n  the lag bound: posted - consumed <= %d proved, else refused (Wilson 11-19)"
          % I.FLAG_LAG_MAX)
    probs += lag_checks()

    print("\n  the flag arm (Wilson 11-20): every flag's counts 0 -> 7 and the mod-8 wrap, "
          "at the lag bound")
    probs += wrap_checks(vvp, tmp)

    print("\n  RTL-11, timer T10 -- V2E4 FIXED (Wilson 12-01, option 1: a blocked WAIT's "
          "lateness capped at 2^14)")
    probs += late_checks(vvp, tmp)

    print("\n  RTL-10, timer T11 -- the WAIT not late: picked at max(release, POST + 1)")
    probs += t11_checks(vvp, tmp, p)
    for d, what, arms in T11_MUTANTS:
        mv = os.path.join(tmp, "flags_%s.vvp" % d)
        build(mv, [d])
        red = [a for a, g, _w in T11_ARMS if a in arms and t11_problems(a, t11_measure(mv, tmp, g))]
        print("    must-fire %-15s %-38s %s" % (d, what, ("RED on %s" % ", ".join(red))
                                                 if red else "*** SURVIVED"))
        if sorted(red) != sorted(arms):
            probs.append("%s survived on %s" % (d, sorted(set(arms) - set(red))))

    print("\n  the one-POST-per-cycle assertion (Wilson 11-19)")
    av = os.path.join(tmp, "flags_M_FLAG_POST2.vvp")
    build(av, ["M_FLAG_POST2"])
    r = run(sim_run.vvp([av, "+IMG=%s" % p, "+NCYC=%d" % NCYC], images=[p]))
    hit = [ln.strip() for ln in (r.stdout + r.stderr).splitlines()
           if ln.strip().startswith("*** ASSERT pe_engine FLAG1:")]
    print("    must-fire M_FLAG_POST2 (a POST counts two flags): %s"
          % (("RED: %s" % hit[0]) if hit else "*** SURVIVED"))
    if not hit:
        probs.append("M_FLAG_POST2 survived: the one-POST assertion did not fire")
    print("\n  must-fires")
    for d, what in MUTANTS:
        mv = os.path.join(tmp, "flags_%s.vvp" % d)
        build(mv, [d])
        mfirst, _f, _e = edges(mv, p)
        red = bool(problems(mfirst))
        print("    %-17s %-34s %s" % (d, what, "RED" if red else "*** SURVIVED"))
        if not red:
            probs.append("%s survived" % d)
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE flags: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
