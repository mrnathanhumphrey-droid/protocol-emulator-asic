#!/usr/bin/env python3
"""v2 PIT stages 1-2 gate (Wilson 10-31, Track 3): the per-wire RESULTS RECORDS,
bytes 40..119, BIT FOR BIT against the frozen golden model.

THE ONE CLAIM: for every case, the 10-byte record the RTL writes for wire w at
40 + 10w equals record(w), built from model/pit_golden.py at f19f2177 (LF)
-- classify_bus(the capture AS STORED) for the class, its condition and the R2
guard, and stage1(wire_ivs) for P_hat, the phase, the score and n. The capture
as stored is the bench's own edge log through pit_capture_golden.encode /
decode, exactly as gate pit-s0 builds it (its cases are reused).
Layout (src/project.v, pe_pit_s12):
  b0 {cls[2:0], why[2:0], cond, wh}   b1 {idle, p16[18:16], fb[12:9]}
  b2 p16[15:8]  b3 p16[7:0]  b4 {fb[8], phase[14:8]}  b5 phase[7:0]
  b6 score (sat 255, 0 unless stage 1 OK)  b7 n (sat 255)  b8 frames (sat 255)  b9 fb[7:0]
                                                    token: GATE pit-s12: PASSED
"""
from __future__ import annotations

import hashlib
import os
import shutil
import random
import sys
import tempfile
import time

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from toolchain import banner                # noqa: E402
import pe_isa as I                          # noqa: E402
import sim_run                              # noqa: E402
# ⭐ CI RUNS THIS ON VERILATOR (Wilson 11-12: the PIT's tier-1 evidence is CI-run);
# an explicit PE_SIM wins (iverilog nightly / at the lock). Set before
# run_pit_capture is imported, which reads it.
os.environ.setdefault("PE_SIM", "verilator")
import run_pit_capture as RP                # noqa: E402
import run_pit_s0 as R0                     # noqa: E402
import pit_s0_golden as S0                  # noqa: E402
import pit_pw_golden as PW                  # noqa: E402   v2.1: the width class, applied after the frozen rules

REC_AT, REC_BYTES = 40, 10

# ---------------------------------------------------------------------------
# the gate's OWN cases: one wire each (or one plus a busy neighbour), short --
# stages 1-2 walk the capture ~500 times per wire, so a long capture is a long
# simulation (gate pit-s0's uarts_2to1, 497 edges: 601 s under iverilog)
# ---------------------------------------------------------------------------
def clock(half=20, n=60, j=0, seed=1):
    r = random.Random(seed); return [(i & 1, half + (r.randint(-j, j) if j else 0)) for i in range(n)]
def manch(half=16, nbits=40, seed=2):
    r = random.Random(seed); lv = []
    for _ in range(nbits):
        b = r.randint(0, 1); lv += [b, 1 - b]
    # the leading idle is > 15 bit periods: a shorter one is stored as a BODY run
    # (201 cycles = m 13 at P 16), and {1, 2, 13} is not Manchester (measured)
    segs = [(1, 600)]
    for l in lv:
        if segs[-1][0] == l: segs[-1] = (l, segs[-1][1] + half)
        else: segs.append((l, half))
    segs.append((1, 600)); return segs
def uart(bit=24, data=(0x55, 0xA3, 0x0F, 0x81, 0x3C, 0xE7), gap=400):
    segs = [(1, gap)]
    def put(l, c):
        if segs[-1][0] == l: segs[-1] = (l, segs[-1][1] + c)
        else: segs.append((l, c))
    for d in data:
        put(0, bit)
        for k in range(8): put(d >> k & 1, bit)
        put(1, bit); put(1, gap)
    return segs
def level(bit=20, n=60, seed=0):
    r = random.Random(seed); return [(i & 1, bit * r.choice([1, 1, 2, 3, 4, 5, 8, 9])) for i in range(n)]
def nobody(P0=20, n=40, seed=1):
    """every interval 16..23 periods of P0: stage 1 is OK (P0), every run idle"""
    r = random.Random(seed); return [(i & 1, P0 * r.choice([16, 17, 18, 19, 21, 23])) for i in range(n)]
def irreg(half=20, n=64):
    """a clock with every 5th half-period stretched x3, at both levels"""
    return [(i & 1, half * (3 if i % 5 == 2 else 1)) for i in range(n)]
def span(bit=20, nfr=6, gap=40):
    """frames between long idle-high gaps: a 12-bit low run first, so every L in
    7..12 fails its stop bit -- the class comes from the SPAN fallback"""
    segs = [(1, bit * gap)]
    for f in range(nfr):
        segs += [(0, bit * 12), (1, bit), (0, bit), (1, bit), (0, bit * (1 + f % 3)), (1, bit * gap)]
    return segs
def span_long(bit=20, nfr=6, gap=40, pairs=4):
    """span()'s frames with `pairs` more single-bit high / low pairs: the 12-bit low run still
    fails every L in 7..12 (the SPAN fallback), and each frame's run sum is 12 + 2 x pairs + 1
    + (1..3) = 22..24 at pairs = 4 -- the span pass's longest run sets its bits 2 and 3 (measured 11-28)"""
    segs = [(1, bit * gap)]
    for f in range(nfr):
        segs += [(0, bit * 12)] + [(1, bit), (0, bit)] * pairs + [(1, bit), (0, bit * (1 + f % 3)), (1, bit * gap)]
    return segs
def ivs_wave(ivs, lead=100, tail=100):
    """one wire whose intervals are exactly `ivs`, levels alternating from 0 (the lead and the
    tail are the first and last segments, not intervals)"""
    return [(0, lead)] + [((i + 1) & 1, iv) for i, iv in enumerate(ivs)] + [((len(ivs) + 1) & 1, tail)]
def sm_top(n=118, long_iv=65532, every=5):
    """VER-3 (12-08): the bank's hit sum SM (acc_bk[74:52]) past 2^20. Long intervals (4 x 16383)
    on both levels, and every `every`-th odd-index interval short (12 / 20 / 28 in turn): only
    P = 4 hits all of them, so P_best = 4 and SM = sum of x / 4"""
    return [[12, 20, 28][(j // 2) % 3] if (j % 2 == 1 and (j // 2) % every == 0) else long_iv
            for j in range(n)]
def uart_gaps(bit=16, data=(0x55, 0x31, 0xA7, 0x0F, 0xC3, 0x5A, 0x99, 0x42, 0xE1, 0x17),
              gaps=(400, 700, 70000, 500, 900, 300, 600, 800, 450, 400)):
    """uart() with a gap per frame: one idle gap past 0xFFFF cycles is an OVF interval"""
    segs = [(1, 400)]
    def put(l, c):
        if segs[-1][0] == l: segs[-1] = (l, segs[-1][1] + c)
        else: segs.append((l, c))
    for d, g in zip(data, gaps):
        put(0, bit)
        for k in range(8): put(d >> k & 1, bit)
        put(1, bit); put(1, g)
    return segs
# ---- v2.1, the width class (model/pit_pw_golden.py; src/project.v S_PW0..S_PW2D) ----
def pw_dshot(frames=3, bit=100, gap=3000, seed=5):
    """DShot600-shaped: 16 bits a frame, high 37.5 (0) or 75 (1) of a 100-cycle bit, +/-3 cycles of
    jitter -> PW_BIN L 1 (the jitter is what a [a, 1.125a] band loses: M_S12_PW_C16's killer)"""
    r = random.Random(seed); s = []
    for _f in range(frames):
        for i in range(16):
            h = (75 if r.random() < .5 else 37 + (i & 1)) + r.randint(-3, 3)
            s += [(1, h), (0, bit - h)]
        s[-1] = (0, gap)
    return s
def pw_servo(n=24, per=6000, seed=7):
    """servo-shaped: high 300..600 at a fixed 6000-cycle period -> PW_VAL V1"""
    r = random.Random(seed); s = []
    for _k in range(n):
        h = 300 + r.randint(0, 300); s += [(1, h), (0, per - h)]
    return s
def pw_nec(seed=8):
    """NEC-shaped (pulse distance): fixed 56-cycle marks low, spaces 56 / 169 high -- the marks fail, the
    IDLE level carries the bits -> PW_BIN L 1 (the second level tried)"""
    r = random.Random(seed); s = [(0, 900), (1, 450)]
    for _k in range(32):
        s += [(0, 56), (1, 169 if r.random() < .5 else 56)]
    return s + [(0, 56), (1, 4000)]
def pw_v2(n=40, seed=10):
    """the other level fixed (40), the high varying, the period not fixed -> PW_VAL V2"""
    r = random.Random(seed); s = []
    for _k in range(n):
        s += [(1, 200 + r.randint(0, 200)), (0, 40)]
    return s
def pw_tri(n=48, seed=11):
    """three high widths a third each, the low random: no 7/8 for two populations, no fixed period or
    other level -> no width claim (the 7/8 rule's killer)"""
    r = random.Random(seed); s = []
    for _k in range(n):
        s += [(1, r.choice([30, 60, 120])), (0, 40 + r.randint(0, 160))]
    return s
def pw_ws2812(leds=3, seed=6):
    """WS2812-shaped: MANCHESTER today, and the width class runs after it -- unchanged (the placement's killer)"""
    r = random.Random(seed); s = []
    for _k in range(leds * 24):
        one = r.random() < .5; s += [(1, 48 if one else 24), (0, 27 if one else 51)]
    s[-1] = (0, 3000); return s
def pw_wide(n=18, seed=13):
    """V21-8: wide pulses, every width >= 25 890 (a >= PW_BMAX: no band divides) and a varying period"""
    r = random.Random(seed); s = []
    for _k in range(n):
        s += [(1, 26000 + r.choice([0, 14000]) + r.randint(0, 300)), (0, 27000 + r.randint(0, 9000))]
    return s
def pw_ws2812_jit(leds=3, seed=6, jit=6):
    """V21-9: WS2812 with +/-6 cycles (+/-100 ns) of jitter on the high -> PW_BIN L 1 (the old
    [0.984a, 1.266a] band lost it to PW_VAL: the jitter is the band's killer)"""
    r = random.Random(seed); s = []
    for _k in range(leds * 24):
        h = (48 if r.random() < .5 else 24) + r.randint(-jit, jit); s += [(1, h), (0, 75 - h)]
    s[-1] = (0, 3000); return s
def pw_spread(n=32, seed=1):
    """V21-9: PWM, high 40..120 (one even spread over 3x) at a fixed 400-cycle period -> PW_VAL V1:
    a spread is not two populations (the gap tests' killer)"""
    r = random.Random(seed); s = []
    for _k in range(n):
        h = r.randint(40, 120); s += [(1, h), (0, 400 - h)]
    return s
def pw_multi():
    """V21-8: three width-class attempts in one capture, in walk order -- servo (wire 0: sets bok, v1, v2),
    the short burst (wire 1: steps to its second level, 2nd = 1), wide pulses (wire 2: its attempt clears
    2nd, then computes bok = v1 = v2 = 0, so all four fall). The wide wire plays FIRST in time, so the
    coder's k comes from its long intervals and its records are not escapes (the capture fits all three)."""
    W = pw_wide(); tw = sum(c for _l, c in W) + 200
    return {0: [(0, tw)] + pw_servo(), 1: [(0, tw)] + pw_dshot(frames=1)[:20] + [(0, 3000)],
            2: W + [(0, 5000)]}
def noise(n=60, seed=3):
    r = random.Random(seed); return [(i & 1, r.randint(17, 400)) for i in range(n)]
def nrzi(bit=10, n=80, seed=4):
    r = random.Random(seed); segs = []
    for i in range(n):
        m = 7 if i % 9 == 4 else r.randint(1, 6)
        segs.append((i & 1, m * bit))
    return segs

S12_WAVES = {
  "s12_clock": {0: clock()},
  "s12_clock_jit": {0: clock(half=40, n=80, j=3, seed=9)},
  # refine 2 MOVES P_hat here (golden, ideal capture: refine 1 -> 389, refine 2 -> 397): M_S12_NO_REF2's target
  "s12_clock_ref2": {0: clock(half=24, n=70, j=3, seed=0)},
  "s12_level": {0: level()},
  "s12_manch": {0: manch()},
  "s12_uart": {0: uart()},
  "s12_uart_busy": {0: uart(), 1: clock(half=30, n=140)},
  "s12_noise": {0: noise()},
  "s12_short": {0: clock(n=12)},
  "s12_nrzi": {0: nrzi()},
  # Wilson 10-31: the three paths no case reached
  "s12_nobody": {0: nobody()},
  "s12_irreg": {0: irreg()},
  "s12_span": {0: span()},
  # the acc split (Wilson 11-27, b1): each pass's register must reach its own counters' top bits.
  # One shared acc toggled them through other passes' fields; split, they need these cases.
  #   s12_long: 89 hits of 50 000 cycles at P = 4 -> the bank's SI (acc_bk[51:27]) passes 2^22
  "s12_long": {0: clock(half=50000, n=90)},
  #   s12_many: 179 body intervals -> stage 2's BODY count (acc_s2[8:0]) passes 128, its
  #   low-level count (acc_s2[26:18]) 64; 180 jittered edges at half 30 fit the capture (a
  #   jitter-free clock is a non-harmonic rival for stage 1: no stage 2)
  "s12_many": {0: clock(half=30, n=180, j=3, seed=9)},
  #   s12_span_long: the span pass's longest run reaches 22..24 -> acc_s2[34:22] bits 2 and 3
  "s12_span_long": {0: span_long()},
  # VER-3 (12-08): the divider's high bits and the long-gap arm. The divisor passes 2^14 only by
  # p16 (refine) or SM (the bank's hit sum); its bits 21-22 are UNREACHABLE by the capacity bound
  # (gate_coverage's DIVIDER_BOUND_POINTS).
  #   s12_phat_top: 40 intervals of 16 400 -> P_best 16207 (the bank's last P), p16 262 400:
  #   dv_d[18] and the remainder / err bits below it (p16 262 144..268 800 leaves dv_d 14..16 clear)
  "s12_phat_top": {0: ivs_wave([16400] * 40)},
  #   s12_p16_mid: 40 intervals P x (1,2,1,3,1,1,2,3,2,1), P = 7517 (a bank grid point) -> p16
  #   120 272: dv_d[14..16] rise on refine 2's walk and fall on its divide (SM2 67). A constant
  #   interval near 7 500 is a non-harmonic rival for stage 1; the mixed multiples are not.
  "s12_p16_mid": {0: ivs_wave([7517 * (1, 2, 1, 3, 1, 1, 2, 3, 2, 1)[j % 10] for j in range(40)])},
  #   s12_sm_top: P_best 4, SM past 2^20 -> dv_d 19..20, dv_r 19, err / err_c 18..19
  #   (dv_r[20] is UNREACHABLE by the remainder bound: gate_coverage's DIVIDER_BOUND_POINTS)
  "s12_sm_top": {0: ivs_wave(sm_top())},
  #   s12_long_gap: a UART with one 70 000-cycle idle gap -> one OVF interval walked by PRE, the
  #   bank, refine 2, stage 2 and the ASYNC pass (the walk's OVF branches)
  "s12_long_gap": {0: uart_gaps()},
  # v2.1, the width class
  "s12_pw_dshot": {0: pw_dshot()},
  "s12_pw_servo": {0: pw_servo()},
  "s12_pw_nec": {0: pw_nec()},
  "s12_pw_v2": {0: pw_v2()},
  "s12_pw_tri": {0: pw_tri()},
  "s12_pw_ws2812": {0: pw_ws2812()},
  # V21-8 (12-12): the width class's rarer paths, and the capture prescaler s > 0 through stages 1-2
  #   s12_pw_short: an eligible wire (UNKNOWN why 2) of 17 intervals, under 16 on either level -> S_PW0
  #     ends below 16 samples on BOTH levels (`pw_c < 16`), no claim
  "s12_pw_short": {0: pw_dshot(frames=1)[:20] + [(0, 3000)]},
  #   s12_pw_ovf: DShot frames 70 000 cycles apart -> two OVF intervals inside the width passes (an OVF
  #     ends a pending T), still pulse width -- on level 0: the gaps are OVF, so stage 1's idle level is the
  #     longest DATA interval, a long high (~78), and the low level is tried first; DShot's lows (~25 / ~63,
  #     the bit's complement) are two populations as well
  "s12_pw_ovf": {0: pw_dshot(frames=3, gap=70000)},
  #   s12_pre4_servo: servo at 16x the cycles (period 96 000, past 0xFFFF) read at s = 4 -> the same
  #     ticks as s12_pw_servo, pulse value (the prescale's reason: a slow bus fits the 16-bit intervals)
  "s12_pre4_servo": {0: [(l, c * 16) for l, c in pw_servo()]},
  #   s12_pre15_fast: a 6-tick clock at s = 15 (the widest prescale) -> stage 0 refuses it, a clock too
  #     fast to resolve (a prescale too coarse for the bus is refused, not misread)
  "s12_pre15_fast": {0: [(l, c * 32768) for l, c in clock(half=6, n=40)]},
  #   s12_pw_multi: three width-class wires in one capture (pw_multi): the flags one attempt set fall in a
  #     later one (pw_2nd, pw_bok, pw_v1, pw_v2 1->0)
  "s12_pw_multi": pw_multi(),
  # V21-9: the band without its tolerance term, and the gap tests
  "s12_pw_ws2812_jit": {0: pw_ws2812_jit()},
  "s12_pw_spread": {0: pw_spread()},
}
#: ⭐ THE RELOAD ARM (V21-8, 12-12): case -> the prescale of a SECOND image loaded for run 2 (tb_pit +RUNS=2
#: +IMG2, no reset between). Run 1 is the case itself; run 2 replays its stimulus under the new image. The
#: prescale latch must be replaced: run 2's status byte 2 must echo the new s (the case alone echoes its own).
RELOAD = {"s12_pre15_fast": 0}
#: the capture prescale s per case (SNIFF image byte 2; tick = 2^s cycles); absent = 0, v2's
PRE = {"s12_pre4_servo": 4, "s12_pre15_fast": 15}

#: wire 0's width class per case (golden): the path each new case exists for; None = no claim.
PW_PATHS = {"s12_pw_dshot": ("BIN", 1), "s12_pw_servo": ("VAL", 1), "s12_pw_nec": ("BIN", 1),
            "s12_pw_v2": ("VAL", 1), "s12_pw_tri": None, "s12_pw_ws2812": None,
            "s12_pw_short": None, "s12_pw_ovf": ("BIN", 0), "s12_pre4_servo": ("VAL", 1),
            "s12_pre15_fast": None, "s12_pw_multi": ("VAL", 1),
            "s12_pw_ws2812_jit": ("BIN", 1), "s12_pw_spread": ("VAL", 1)}
#: ⭐ THE REVIEWED FLIPS (v2.1, 12-10): existing cases whose wire-0 record the width class changes.
#: Both are VER-3's synthetic divider cases; their stage 1-2 passes (what they cover) still run, and the
#: width claim is true of the waveform: p16_mid's level 1 holds two populations 2x apart (P, 2P; the 3P
#: intervals are misses), sm_top's short level is fixed while the long one varies. Any other flip is a failure.
PW_FLIPS = {"s12_p16_mid": "BIN", "s12_sm_top": "VAL"}

#: from gate pit-s0's set: the empty walk, and stage 0 refusing the bus
FROM_S0 = ["empty", "near_trip_D0_h4_m1", "k0", "frame2"]


def cases():
    """[(name, waves, mask, budget b, ncyc, None)] -- gate pit-s0's tuple shape"""
    out = []
    for name, wv in S12_WAVES.items():
        t_end = max(sum(c for _l, c in segs) for segs in wv.values())
        out.append((name, wv, 0x00, R0.budget_for(t_end + R0.T0 + 200), None, None))
    out += [c for c in R0.cases() if c[0] in FROM_S0]
    return out
C_NONE, C_CLOCK, C_MANCH, C_ASYNC, C_NRZI, C_LEVEL, C_UNK, C_ROLE = range(8)
CLS = {"CLOCK": C_CLOCK, "MANCHESTER": C_MANCH, "NRZ_ASYNC": C_ASYNC, "NRZI_STUFFED": C_NRZI,
       "LEVEL_CODE": C_LEVEL, "UNKNOWN": C_UNK}
#: the golden's `why` text -> the record's code (the first matching prefix)
WHY = [("%d intervals < " , 1), ("no candidate reaches", 2), ("non-harmonic rival", 3),
       ("no non-idle runs", 4), ("clock-shaped but irregular", 5), ("stage 0 refused", 6),
       ("sync-possible", 7)]


def why_code(text):
    for pre, code in WHY:
        if pre.startswith("%d"):
            if " intervals < " in text:
                return code
        elif text.startswith(pre):
            return code
    raise ValueError("unmapped why: %r" % text)


def sat(v):
    return min(int(v or 0), 255)


def record(cls, why=0, cond=0, wh=0, idle=0, p16=0, phase=0, score=0, n=0, frames=0, fb=0):
    return bytes([
        (cls << 5) | (why << 2) | (cond << 1) | wh,
        (idle << 7) | ((p16 >> 16) & 7) << 4 | ((fb >> 9) & 0xF),
        (p16 >> 8) & 0xFF, p16 & 0xFF,
        ((fb >> 8) & 1) << 7 | ((phase >> 8) & 0x7F), phase & 0xFF,
        sat(score), sat(n), sat(frames), fb & 0xFF])


def expect(cap, pw=True):
    """the 80 bytes of records for a stored capture (golden classify_bus + stage1), then the width
    class (v2.1) on an UNKNOWN 2..4 / LEVEL_CODE wire. res["_base"] = the records without it,
    res["_pw"] = {wire: "BIN" | "VAL"}."""
    G = S0.frozen_model()
    base, pwk = b"", {}
    act = [w for w in range(8) if len(G.wire_edges(cap, w)) >= 2]
    roles = G.stage0(cap)
    res = G.classify_bus(cap)
    out = b""
    for w in range(8):
        if w not in act:
            out += record(C_NONE); base += record(C_NONE)
            continue
        if "refused" in roles:
            out += record(C_UNK, why=6); base += record(C_UNK, why=6)
            continue
        if w in roles:
            out += record(C_ROLE); base += record(C_ROLE)
            continue
        iv = G.wire_ivs(cap, w, 0)
        s1 = G.stage1(iv)
        s2 = res[w]
        cls = CLS[s2["cls"]]
        why = wh = 0
        if s1["status"] != "OK":
            why = why_code(s1["why"])
        elif cls == C_UNK:
            why = why_code(s2["why"])
            wh = 1 if s2.get("withheld") == "NRZ_ASYNC" else 0
        ok = s1["status"] == "OK"
        rec = record(cls, why=why, cond=1 if "condition" in s2 else 0, wh=wh,
                     idle=s2.get("idle", 0) if cls == C_ASYNC else 0,
                     p16=s1["p16"] if ok else 0, phase=s1["phase"] if ok else 0,
                     score=s1["score"] if ok else 0, n=s1.get("n", 0),
                     frames=s2.get("frames") or 0, fb=s2.get("frame_bits", 0) if cls == C_ASYNC else 0)
        base += rec
        if pw and (cls == C_LEVEL or (cls == C_UNK and why in PW.ELIG_WHY)):
            r = PW.pw_class(iv)
            if r:
                rec = PW.record(*r)
                pwk[w] = r[0]
                res[w] = dict(res[w], pw=r)
        out += rec
    res["_base"], res["_pw"] = base, pwk
    return out, res


# ⭐ THE DUMP CACHE (Wilson 11-05, red-team 6): pit-s3's s3_uart is pit-s12's
# s12_uart, the same simulation run twice. PE_SIMCACHE=<dir> keeps each dump
# under the hash of EVERYTHING the run depends on -- the built binary's bytes
# (an iverilog .vvp, or the Verilator VLBIN line, which names a build keyed by
# the source snapshot + defines + flags), the image, the stimulus, NCYC, the
# simulator and the random start-up seed -- so a dump is reused only for the
# very same RTL and run. Unset (CI) = no cache.
def _cache_path(vvp, ip, sp, ncyc):
    d = os.environ.get("PE_SIMCACHE")
    if not d:
        return None
    h = hashlib.sha256()
    for f in (vvp, ip, sp):
        with open(f, "rb") as fh:
            h.update(fh.read() + b"\0")
    h.update(("%d|S0WAIT=2|%s|%s" % (ncyc, RP.SIM, RP.XINIT)).encode())
    os.makedirs(d, exist_ok=True)
    return os.path.join(d, "s12_%s.out" % h.hexdigest()[:32])


def sim(vvp, tmp, tag, img, stim, ncyc, img2=None):
    """gate pit-s0's sim, but run until stages 1-2 are done (+S0WAIT=2). img2: a second image, loaded
    for run 2 without a reset (+RUNS=2 +IMG2); the dump is then the store after run 2 (not cached)."""
    ip = os.path.join(tmp, "pitcap_s12_%s.hex" % tag)
    I.write_image(ip, img)
    sim_run.scratch_image(RP.GEN, ip)
    more, imgs = [], [ip]
    if img2 is not None:
        ip2 = os.path.join(tmp, "pitcap_s12_%s_run2.hex" % tag)
        I.write_image(ip2, img2)
        sim_run.scratch_image(RP.GEN, ip2)
        more, imgs = ["+RUNS=2", "+IMG2=%s" % ip2], [ip, ip2]
    sp = os.path.join(tmp, "s12_%s.stim" % tag)
    with open(sp, "w", encoding="ascii", newline="\n") as fh:
        for t, v in stim:
            fh.write("%d %02x\n" % (t, v))
    op = os.path.join(tmp, "s12_%s.out" % tag)
    cached = _cache_path(vvp, ip, sp, ncyc) if img2 is None else None
    if cached and os.path.isfile(cached):
        shutil.copyfile(cached, op)
        print("sim_run: cached dump %s" % os.path.basename(cached), flush=True)
    else:
        RP.run(RP.simcmd([vvp, "+IMG=%s" % ip, "+NBYTES=%d" % I.STORE_BYTES, "+STIM=%s" % sp,
                            "+OUT=%s" % op, "+NCYC=%d" % ncyc, "+S0WAIT=2"] + more, images=imgs))
        if cached and os.path.isfile(op):
            part = cached + ".part%d" % os.getpid()
            shutil.copyfile(op, part)
            os.replace(part, cached)
    log, mem, lv0, st, pre = [], {}, None, None, {}
    with open(op, encoding="ascii") as fh:
        for ln in fh:
            t = ln.split()
            if not t:
                continue
            if t[0] == "E":
                log.append((int(t[1]), int(t[2], 16)))
            elif t[0] in ("M", "P"):
                v = int(t[2], 16) if all(c in "0123456789abcdefABCDEF" for c in t[2]) else -1
                (mem if t[0] == "M" else pre)[int(t[1])] = v
            elif t[0] == "L":
                lv0 = int(t[1], 16)
            elif t[0] == "S":
                st = dict(kv.split("=") for kv in t[1:])
            elif t[0] == "R":
                pre.setdefault("_runs", []).append(int(t[1]))
    if st is not None:
        st["pre"] = pre          # the store as stage 3's record write started (pit-s3)
    return log, mem, lv0, st


#: PATH ASSERTS (Wilson 10-31): a case meant for a path must REACH it in the
#: golden's expected record -- the class alone would pass on the wrong reason.
#: name -> (cls, why) or (cls, "span"): the span fallback writes the frames byte
PATHS = {
    "s12_nobody": (C_UNK, 4),
    "s12_irreg": (C_UNK, 5),
    "s12_span": (C_ASYNC, "span"),
    "s12_span_long": (C_ASYNC, "span"),
    "s12_pw_short": (C_UNK, 2),                # eligible for the width class (why 2), which then claims nothing
    "s12_pre15_fast": (C_UNK, 6),              # stage 0 refused the bus
}


def path_problems(name, want, res):
    """[] if the golden's expected record for `name` reaches its intended path (the paths of stages 1-2
    are judged on the records WITHOUT the width class; the width class's own on PW_PATHS / PW_FLIPS)"""
    pwk = (res or {}).get("_pw", {})
    out = []
    if name in PW_PATHS:
        p = PW_PATHS[name]
        r = ((res.get(0) or {}).get("pw")) if res else None
        if p is None and r is not None:
            out.append("%s: the width class claims %s, the case exists for no claim" % (name, r[0]))
        if p is not None and (r is None or (r[0], r[1]["L"]) != p):
            out.append("%s: width class %s, not the path's %s" % (name, r and (r[0], r[1]["L"]), p))
    elif pwk and {0: PW_FLIPS.get(name)} != pwk:
        out.append("%s: UNREVIEWED width-class flip %s (reviewed: %s)" % (name, pwk, PW_FLIPS.get(name)))
    elif name in PW_FLIPS and not pwk:
        out.append("%s: the reviewed flip %s no longer happens" % (name, PW_FLIPS[name]))
    if res and "_base" in res:
        want = res["_base"]
    if name not in PATHS:
        return out
    cls, how = PATHS[name]
    rec = want[0:REC_BYTES]                    # wire 0
    got_cls, got_why = rec[0] >> 5, (rec[0] >> 2) & 7
    if got_cls != cls:
        return out + ["%s: the golden's class is %d, not the path's %d (%s)" % (name, got_cls, cls, res.get(0))]
    if how == "span":
        if not (res.get(0) or {}).get("frames") or rec[8] == 0:
            return out + ["%s: NRZ_ASYNC but NOT by the span fallback (frames %r, byte 8 = %d)"
                          % (name, (res.get(0) or {}).get("frames"), rec[8])]
    elif got_why != how:
        return out + ["%s: UNKNOWN for reason %d, not the path's %d (%s)" % (name, got_why, how, res.get(0))]
    return out


#: (define, what, the cases it must turn red)
MUTANTS = [
    ("M_S12_NO_RIVAL", "the rival check off", ["s12_clock"]),
    ("M_S12_NO_REF2", "refine 2 dropped", ["s12_clock_ref2"]),
    ("M_S12_NO_R2", "the R2 guard off", ["s12_uart_busy"]),
    ("M_S12_NO_BODYCHK", "no-non-idle-runs off", ["s12_nobody"]),
    ("M_S12_NO_IRREG", "stretched clock off", ["s12_irreg"]),
    ("M_S12_NO_SPAN", "span fallback off", ["s12_span"]),
    # v2.1, the width class
    ("M_S12_PW_POOL", "PW fold takes both levels", ["s12_pw_dshot"]),
    ("M_S12_PW_C16", "band p16 = 16a, not 18a", ["s12_pw_ws2812_jit"]),   # V21-9: its lows reach 1.67a
    ("M_S12_PW_NO_78", "PW 7/8 acceptance off", ["s12_pw_tri"]),
    ("M_S12_PW_ONE_LEVEL", "idle level never tried", ["s12_pw_nec"]),
    ("M_S12_PW_NO_V2", "PW_VAL's V2 off", ["s12_pw_v2"]),
    ("M_S12_PW_FIRST", "PW tried on every class", ["s12_pw_ws2812"]),
    ("M_S12_PW_NO_VAR", "VAL's width variation off", ["s12_clock"]),
    ("M_S12_PW_NO_GAP", "BIN's gap tests off", ["s12_pw_servo", "s12_pw_spread"]),
]


#: ⭐ THE COVERAGE SWEEP'S STAGE 1-2 ARMS (Wilson 11-13: the v2 benches join the
#: sweep). tb_pit's fixed arms stop at stage 0 (+S0WAIT=1), so pe_pit_s12's period /
#: phase / score paths read uncovered; these are this gate's own cases (same image,
#: stimulus and run length as run_case), run on to stages 1-2's end (+S0WAIT=2).
#: The sweep measures REACH; the records are judged here.
COV_DIR = "probe_cov_s12"


def coverage_arms():
    """[(label, plusargs)] for test/benchset.py's tb_pit; writes image + stimulus under COV_DIR."""
    os.makedirs(os.path.join(ROOT, COV_DIR), exist_ok=True)
    arms = []
    for case in cases():
        name, waves, mask, b, ncyc, _e = case
        stim = RP.waves_to_stim(waves, **R0.STIM_OPTS.get(name, {}))
        run_len = ncyc if (not b and name in RP.NCYC_FOR) else R0.NCYC_MAX * 40
        ip, sp = "%s/%s.hex" % (COV_DIR, name), "%s/%s.stim" % (COV_DIR, name)
        I.write_image(os.path.join(ROOT, ip), RP.sniff_image(mask, b, PRE.get(name, 0)))
        sim_run.cov_image("run_pit_s12", os.path.join(ROOT, ip))
        with open(os.path.join(ROOT, sp), "w", encoding="ascii", newline="\n") as fh:
            for t, v in stim:
                fh.write("%d %02x\n" % (t, v))
        arms.append((name, ["+IMG=" + ip, "+NBYTES=%d" % I.STORE_BYTES, "+STIM=" + sp,
                            "+OUT=%s/%s.out" % (COV_DIR, name), "+NCYC=%d" % run_len, "+S0WAIT=2"]))
        if name in RELOAD:
            ip2 = "%s/%s_run2.hex" % (COV_DIR, name)
            I.write_image(os.path.join(ROOT, ip2), RP.sniff_image(mask, b, RELOAD[name]))
            sim_run.cov_image("run_pit_s12", os.path.join(ROOT, ip2))
            arms.append((name + "_reload", ["+IMG=" + ip, "+IMG2=" + ip2, "+RUNS=2", "+NBYTES=%d" % I.STORE_BYTES,
                                            "+STIM=" + sp, "+OUT=%s/%s_reload.out" % (COV_DIR, name),
                                            "+NCYC=%d" % run_len, "+S0WAIT=2"]))
    return arms


def reload_problems(vvp, tmp, by):
    """[problem] for each RELOAD case: two runs, and run 2's status byte 2 echoes run 2's prescale"""
    out = []
    for name, s2 in RELOAD.items():
        _n, waves, mask, b, _nc, _e = by[name]
        stim = RP.waves_to_stim(waves, **R0.STIM_OPTS.get(name, {}))
        s1 = PRE.get(name, 0)
        _l, mem, _lv, st = sim(vvp, tmp, name + "_reload", RP.sniff_image(mask, b, s1), stim, R0.NCYC_MAX * 40,
                              img2=RP.sniff_image(mask, b, s2))
        runs = ((st or {}).get("pre") or {}).get("_runs", [])
        echo = mem.get(2, -1) & 0x0F if mem.get(2, -1) >= 0 else None
        ok = runs == [1, 2] and echo == s2 and s1 != s2
        print("  %-20s reload s %d -> %d: runs %s, status byte 2 echoes s = %s  %s"
              % (name, s1, s2, runs, echo, "ok" if ok else "***"))
        if not ok:
            out.append("%s: the reload to s = %d -- runs %s, echoed s = %s" % (name, s2, runs, echo))
    return out


def run_case(vvp, tmp, case, tag):
    name, waves, mask, b, ncyc, _e = case
    stim = RP.waves_to_stim(waves, **R0.STIM_OPTS.get(name, {}))
    run_len = ncyc if (not b and name in RP.NCYC_FOR) else R0.NCYC_MAX * 40
    img = RP.sniff_image(mask, b, PRE.get(name, 0))
    log, mem, lv0, st = sim(vvp, tmp, tag, img, stim, run_len)
    cap = S0.stored_capture(log, lv0, RP.PG.budget_cycles(b), R0.NCYC_MAX, PRE.get(name, 0))
    got = bytes((mem.get(REC_AT + i, -1) & 0xFF) for i in range(8 * REC_BYTES))
    if cap is None:
        want = bytes(img[REC_AT:REC_AT + 8 * REC_BYTES]) if len(img) >= REC_AT + 80 else bytes(80)
        res = {}
    else:
        want, res = expect(cap)
    return log, st, cap, got, want, res


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("PIT STAGES 1-2 -- per-wire records 40..119, bit for bit against frozen classify_bus")
    print("=" * 78)
    S0.frozen_model()
    only = set(filter(None, os.environ.get("PE_S12_CASES", "").split(",")))
    tmp = tempfile.mkdtemp(prefix="pe_pits12_")
    vvp = os.path.join(tmp, "s12.vvp")
    RP.build(vvp)
    probs, seen = [], set()
    for case in cases():
        name, waves, mask, b, ncyc, _e = case
        if only and name not in only:
            continue
        t0 = time.time()
        log, st, cap, got, want, res = run_case(vvp, tmp, case, name)
        probs += path_problems(name, want, res)
        if cap is not None and (st or {}).get("s12done") != "1":
            probs.append("%s: stages 1-2 never finished (pc %s)" % (name, (st or {}).get("pc")))
        for w in range(8):
            seen.add(want[w * REC_BYTES] >> 5)
        bad = [w for w in range(8) if got[w * 10:(w + 1) * 10] != want[w * 10:(w + 1) * 10]]
        print("  %-20s edges %4d  %5.1fs pc %-9s %s" % (
            name, len(log), time.time() - t0, (st or {}).get("pc"),
            "bit-exact " + " ".join("%d:%s%s" % (w, res[w].get("cls", "-"), ("(" + res[w].get("why", "")[:28] + ")") if res[w].get("cls") == "UNKNOWN" else "") for w in range(8) if res.get(w))
            if not bad else "*** wires %s" % bad))
        for w in bad:
            probs.append("%s wire %d: RTL %s, golden %s (%s)" % (
                name, w, got[w * 10:(w + 1) * 10].hex(), want[w * 10:(w + 1) * 10].hex(), res.get(w)))
    print("  classes exercised: %s" % sorted(seen))
    if not only or set(RELOAD) & only:
        probs += reload_problems(vvp, tmp, {c[0]: c for c in cases()})
    print()
    print("  must-fires")
    by = {c[0]: c for c in cases()}
    for define, what, targets in MUTANTS:
        mv = os.path.join(tmp, "s12_%s.vvp" % define.lower())
        RP.build(mv, [define])
        red = []
        for tname in targets:
            _l, _st, _c, got, want, _r = run_case(mv, tmp, by[tname], "%s_%s" % (tname, define))
            if got != want:
                red.append(tname)
        ok = len(red) == len(targets)
        print("    %-16s %-22s %s" % (define, what, ("red on %s  ok" % red) if ok else "*** NOT KILLED on %s" % sorted(set(targets) - set(red))))
        if not ok:
            probs.append("%s (%s) not killed" % (define, what))
    for p in probs:
        print("  *** " + p)
    print("  GATE pit-s12: %s" % ("FAILED" if probs else "PASSED"))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
