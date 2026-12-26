"""tier1 -- V21-9 ON THE LOCKED v2.1 CHIP: WS2812, SENT, DShot150 / DShot300 (and DShot600 for
reference) through the PIT, and which rule claims each wire. Written 12-14 by agent 2's build
subagent (agent 2 took V21-9 over from agent 1). NOT YET RUN ON THE BOARD.

WHAT V21-9 IS (docs/V2_PLAN.md V21-9; a local design note (pit_width/DESIGN.md, not in the repo) 3.2, 7.1, Q1). The v2.1
width class (pe_pit_s12 S_PW0..S_PW2D) runs AFTER v2's stage 1-2 rules: only a wire they leave
UNKNOWN (why 2..4) or LEVEL_CODE is tried (src/project.v `pw_elig`; model/pit_pw_golden.ELIG_WHY).
"Tier 1" (DESIGN 3.2 option (b)) would test the width class BEFORE MANCHESTER / NRZ_ASYNC; the chip
was locked with the after-only placement (the RTL's M_S12_PW_FIRST is the must-fire that turns that
placement into "first": run_pit_s12 holds it red on s12_pw_ws2812). So on the LOCKED chip V21-9
cannot move the rule; it is done here at the image / program / bench level:
  1. which rule claims each protocol FIRST under v2's rules, measured on the golden and the RTL
     (fpga/sim/run_pit_tier1.py), nominal and at the protocol's tolerance edges;
  2. the one image-level lever the locked chip has, the capture prescale s (SNIFF image byte 2):
     at a tick of 2^s cycles a protocol's intervals no longer sit on a grid stage 1's bank accepts,
     and the width class gets the wire -- where it does, and where it does not (the map);
  3. bench tests that witness both on the board (fpga/host/pitw.py TESTS pitw_t1_*).

THE FRAMES are real ones, built by fpga/bench/pico/pulse_sweep.py's functions (the Pico plays the
same code in PIO cycles; here they run in board cycles for the glue's loopback): WS2812 GRB MSB first
with the reset low, DShot 16-bit words with the CRC, SENT with the J2716 recommended CRC-4.
"""
from __future__ import annotations

import importlib.util
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _p in (os.path.join(ROOT, "model"), os.path.join(ROOT, "test")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import clock as _clock                           # noqa: E402  the one clock source (fpga/board.yaml)

BOARD_HZ = _clock.target_hz("fpga")


def _pulse_sweep():
    spec = importlib.util.spec_from_file_location(
        "pulse_sweep_t1", os.path.join(ROOT, "fpga", "bench", "pico", "pulse_sweep.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


PS = _pulse_sweep()
PIO_HZ = PS.PIO_HZ


def cyc(us):
    """microseconds -> board cycles (float)"""
    return us * BOARD_HZ / 1e6


def ns_int(segs_us):
    """[(level, us)] -> [(level, board cycles)] with every EDGE on the nearest cycle (cumulative
    rounding: no drift over a frame)"""
    out, t, prev = [], 0.0, 0
    for l, us in segs_us:
        t += cyc(us)
        e = int(round(t))
        out.append((l, e - prev))
        prev = e
    return out


# ------------------------------------------------------------------------------- the protocols
# Every builder returns [(level, MICROSECONDS)]; `rate` scales every time (an oscillator off by
# (rate - 1)); the loopback's integer cycles come from ns_int.
def ws2812_us(t0h=0.40, t0l=0.85, t1h=0.80, t1l=0.45, reset=300.0, rate=1.0, leds=None):
    """WS2812B datasheet: T0H 0.4, T0L 0.85, T1H 0.8, T1L 0.45 us (+-150 ns each), reset >= 280 us
    (WS2812B-V5; the older WS2812 50 us)"""
    return [(l, d * rate) for l, d in PS.ws2812_frame(leds or PS.WS_LEDS, t0h, t0l, t1h, t1l, reset)]


def dshot_us(kbit, frames=4, period_us=None, t0=0.375, t1=0.75, rate=1.0, words=None):
    """DShot`kbit` (150 / 300 / 600): bit 1000 / kbit us, T0H t0 x bit, T1H t1 x bit (37.5 / 75 %:
    the common description; Betaflight's timer gives 35 / 70 %: MOTOR_BIT_0 7, MOTOR_BIT_1 14 of
    MOTOR_BITLENGTH 20), frames `period_us` start to start"""
    bit = 1000.0 / kbit
    per = period_us or 16 * bit * 2.5
    ws = words or PS.dshot_words(frames)
    return [(l, d * rate) for l, d in PS.dshot_frames(ws, bit, t0 * bit, t1 * bit, per)]


def sent_us(tick_us=3.0, frames=3, low=5, pause=0, lead=0):
    """SAE J2716 SENT: tick 3..90 us (TLE4998S3: 3 us), the transmitter's clock within +-20 %
    (`tick_us` carries the offset); sync 56 ticks, status + 6 data nibbles + CRC (TLE4998S3-like
    fast channel: 16-bit Hall + 8-bit temperature), a low of `low` ticks (>= 4; 5 typical) on every
    pulse, idle high (open drain + pull-up)"""
    return PS.sent_frames(PS.tle4998_frames(frames), tick_us, low, pause, lead)


# ------------------------------------------------------------------- the golden on a waveform
W = 3                       # the sniffed wire (pitw.WIRE): uio[3]


def log_of(segs_cyc, lead=500.0, sync=2, phase=0.0, jitter=0, seed=0):
    """[(level, cycles)] from level 0 -> the PIT's toggle log on wire W. Each edge is sampled on the
    next board cycle after its true time (+ `phase`, a fraction of a cycle) and the synchroniser's
    `sync` cycles; `jitter` adds a uniform +-jitter cycles per edge (another clock domain)."""
    r = random.Random(seed)
    log, lv, t = [], 0, float(lead) + phase
    last = -1
    for l, c in segs_cyc:
        if l != lv:
            e = int(-(-t // 1)) + sync + (r.randint(-jitter, jitter) if jitter else 0)
            e = max(e, last + 1)
            log.append((e, 1 << W))
            last = e
            lv = l
        t += c
    return log


def claim(segs_cyc, s, b, **kw):
    """-> (claim, detail): claim = 'BIN' / 'VAL' (the width class), or the v2 class name
    (MANCHESTER, NRZ_ASYNC, CLOCK, NRZI_STUFFED, LEVEL_CODE), or 'UNKNOWN<why>'; detail = the
    golden's dict for the wire (+ 'pw')"""
    import pit_s0_golden as S0
    import run_pit_s12 as R12
    log = log_of(segs_cyc, **kw)
    cap = S0.stored_capture(log, 0, 1 << b, (1 << b) + 10, s)
    if cap is None:
        return "NO-STOP", {}
    try:
        _rec, res = R12.expect(cap)
    except ZeroDivisionError:
        return "GOLDEN-A0", {}
    r = res.get(W, {})
    if r.get("pw"):
        return r["pw"][0], r
    c = r.get("cls")
    if c == "UNKNOWN":
        why = r.get("why", "")
        for code, pre in ((6, "stage 0 refused"), (2, "no candidate"), (3, "non-harmonic"),
                          (4, "no non-idle"), (5, "clock-shaped"), (1, "")):
            if pre in why:
                return "UNKNOWN%d" % code, r
        return "UNKNOWN?", r
    return c or "NONE", r


def budget_b(segs_cyc, lead=500.0):
    """the smallest power-of-two budget past the waveform's end (+ 4,096 cycles)"""
    t = lead + sum(c for _l, c in segs_cyc) + 4096
    b = 1
    while (1 << b) <= t:
        b += 1
    return b


# ------------------------------------------------------------------------------- the map
#: (name, builder -> [(level, us)], parameter label, parameter values, prescales)
def _ws_corners():
    """WS2812B's +-150 ns: T0H 0.25 / 0.40 / 0.55 with T0L making the 1.25 us bit; T1H 0.65 / 0.80 / 0.95"""
    out = []
    for h0 in (0.25, 0.40, 0.55):
        for h1 in (0.65, 0.80, 0.95):
            out.append(("T0H%.2f_T1H%.2f" % (h0, h1),
                        (lambda h0=h0, h1=h1: lambda rate: ws2812_us(h0, 1.25 - h0, h1, 1.25 - h1, rate=rate))()))
    out.append(("picosdk_0.375_0.75", lambda rate: ws2812_us(0.375, 0.875, 0.75, 0.5, rate=rate)))
    return out


RATES = [0.95 + 0.01 * k for k in range(11)]           # +-5 % oscillator offset
SENT_TICKS = [3.0 * (0.80 + 0.04 * k) for k in range(11)]   # 2.4 .. 3.6 us (+-20 %)


def map_rows():
    """[(protocol, variant, param, value, s, builder-closure)] -- the map's grid"""
    rows = []
    for var, f in _ws_corners():
        for r in RATES:
            for s in range(0, 4):
                rows.append(("WS2812", var, "rate", r, s, (lambda f=f, r=r: f(r))))
    for kbit in (150, 300, 600):
        for var, t0, t1 in (("37.5/75", 0.375, 0.75), ("bf35/70", 0.35, 0.70)):
            for r in RATES:
                for s in range(0, 6):
                    rows.append(("DShot%d" % kbit, var, "rate", r, s,
                                 (lambda kbit=kbit, t0=t0, t1=t1, r=r: dshot_us(kbit, t0=t0, t1=t1, rate=r))))
    for low in (5, 4):
        for tk in SENT_TICKS:
            for s in range(0, 7):
                rows.append(("SENT", "low%d" % low, "tick_us", tk, s,
                             (lambda tk=tk, low=low: sent_us(tk, low=low))))
    return rows


def run_map(phases=(0.0, 0.37, 0.71), only=None, out=None):
    """the golden over the grid, each point at `phases` (fractions of a cycle: where the true edges
    fall between the board's clock edges) -> {(protocol, variant, s): {claim: count}} and the rows"""
    res, rows = {}, []
    for proto, var, pname, val, s, fb in map_rows():
        if only and proto not in only:
            continue
        segs = ns_int(fb())
        b = budget_b(segs)
        got = {}
        for ph in phases:
            c, _d = claim(segs, s, b, phase=ph)
            got[c] = got.get(c, 0) + 1
        rows.append((proto, var, pname, round(val, 4), s, got))
        k = (proto, var, s)
        agg = res.setdefault(k, {})
        for c, n in got.items():
            agg[c] = agg.get(c, 0) + n
        if out:
            out((proto, var, pname, round(val, 4), s, got))
    return res, rows


# ---------------------------------------------------------------- the chip's own generators
def chip_ws2812(first=3, pixels=5):
    """the v2 chip's ws2812 program (fpga/sim/bench_progs.Ws2812, the symbol generator): slots
    (20, 24, 35) with A = [HIGH, D, LOW] -> a 0 = high 20 / low 59, a 1 = high 44 / low 35 cycles,
    8 pixels GRB, the latch low LATCH_US -- cycle-exact, so the glue's GEN replays the chip's OUTPUT"""
    sys.path.insert(0, os.path.join(ROOT, "fpga", "sim"))
    import bench_progs as BP                     # noqa: E402
    a, d, c = BP.Ws2812.SLOTS
    grb = [(g << 16) | (r << 8) | b for r, g, b in BP.Ws2812.COLOURS[first:first + pixels]]
    return PS.ws2812_frame(grb, a, d + c, a + d, c, int(round(cyc(BP.Ws2812.LATCH_US))))


def chip_dshot600(packets=4):
    """the v2 chip's dshot600 program (bench_progs.DShot600): slots (38, 37, 25), [HIGH, D, LOW]
    -> a 0 = high 38 / low 62, a 1 = high 75 / low 25; VALUE 0 (MOTOR_STOP, no telemetry: the
    word 0x0000, every bit a 0), one packet every PERIOD cycles. DShot300 / 150 are NOT in the
    chip's reach: a bit needs slots > 63 cycles (bench_progs.DShot600's note; the symbol
    generator's slot field is 6 bits)"""
    sys.path.insert(0, os.path.join(ROOT, "fpga", "sim"))
    import bench_progs as BP                     # noqa: E402
    a, d, c = BP.DShot600.SLOTS
    w = PS.dshot_word(BP.DShot600.VALUE)
    return PS.dshot_frames([w] * packets, BP.DShot600.BIT, a, a + d, BP.DShot600.PERIOD // 8)


# ---------------------------------------------------------------- the representative traces
#: the V21-9 TRACE SET judged on the golden AND the RTL (fpga/sim/run_pit_tier1.py): name ->
#: (segments in board cycles, s, the claim the LOCKED chip must make, what it shows). The claim
#: is the golden's on this exact trace (tb_pit's start, wire 0); None = recorded, not asserted.
def traces():
    T = {}
    ws = ns_int(ws2812_us())
    T["t1_ws2812_s0"] = (ws, 0, "MANCHESTER", "WS2812B nominal, s 0: v2's MANCHESTER claims it first")
    T["t1_ws2812_s2"] = (ws, 2, "BIN", "the same wire at s 2: off stage 1's grid -> the width class, 6 / 12 ticks")
    T["t1_ws2812_c1_s0"] = (ns_int(ws2812_us(0.25, 1.0, 0.95, 0.30)), 0, "BIN",
                            "WS2812B at the corner T0H 0.25 / T1H 0.95 us, s 0: no grid -> the width class")
    T["t1_ws2812_c2_s0"] = (ns_int(ws2812_us(0.55, 0.70, 0.65, 0.60)), 0, None,
                            "WS2812B at the corner T0H 0.55 / T1H 0.65 us (1.18x apart: under BIN's 1.5x), s 0")
    T["t1_ws2812_c3_s0"] = (ns_int(ws2812_us(0.45, 0.80, 0.62, 0.63)), 0, "VAL",
                            "WS2812B-shaped, highs 0.45 / 0.62 us (1.38x: inside V21-9's band [0.5625a, 1.6875a), "
                            "one population), s 0: VAL (fixed period)")
    T["t1_chipws_s0"] = (chip_ws2812(), 0, "BIN", "the chip's own ws2812 program's output (20/59, 44/35), s 0")
    T["t1_chipws_s2"] = (chip_ws2812(), 2, "BIN", "the chip's own ws2812 program's output, s 2")
    d300 = ns_int(dshot_us(300, frames=4, period_us=125.0))
    T["t1_dshot300_s0"] = (d300, 0, "NRZ_ASYNC", "DShot300 at s 0: v2's NRZ_ASYNC (P 25 cycles) claims it first")
    T["t1_dshot300_s2"] = (d300, 2, "BIN", "DShot300 at s 2: 18.75 / 37.5 ticks, the width class")
    T["t1_dshot300_bf_s0"] = (ns_int(dshot_us(300, frames=4, period_us=125.0, t0=0.35, t1=0.70)), 0, "MANCHESTER",
                              "DShot300 with Betaflight's 35 / 70 % highs, s 0: v2's MANCHESTER")
    d150 = ns_int(dshot_us(150, frames=4, period_us=250.0))
    T["t1_dshot150_s0"] = (d150, 0, "NRZ_ASYNC", "DShot150 at s 0: v2's NRZ_ASYNC (P 50 cycles) claims it first")
    T["t1_dshot150_s3"] = (d150, 3, "BIN", "DShot150 at s 3: 18.75 / 37.5 ticks, the width class")
    d600 = ns_int(dshot_us(600, frames=4, period_us=62.5))
    T["t1_dshot600_s0"] = (d600, 0, None, "DShot600 (reference) at s 0: the claim moves with the rate (map)")
    T["t1_dshot600_s2"] = (d600, 2, "BIN", "DShot600 (reference) at s 2: the width class")
    T["t1_chipdshot_s0"] = (chip_dshot600(), 0, "NRZ_ASYNC", "the chip's own dshot600 program (value 0: one width), s 0")
    sent = ns_int(sent_us(3.0, frames=3))
    T["t1_sent_s0"] = (sent, 0, "NRZ_ASYNC", "SENT tick 3 us at s 0: v2's NRZ_ASYNC (P = the tick) claims it first")
    T["t1_sent_s6"] = (sent, 6, "VAL", "SENT tick 3 us at s 6: the width class, VAL V2 (the 5-tick low fixed)")
    T["t1_sent24_s6"] = (ns_int(sent_us(2.4, frames=3)), 6, "VAL", "SENT tick 2.4 us (-20 %), s 6")
    T["t1_sent36_s6"] = (ns_int(sent_us(3.6, frames=3)), 6, "VAL", "SENT tick 3.6 us (+20 %), s 6")
    # (12-15) an LED dimmer fading: 20 kHz PWM (3,000 cycles), duty spread evenly 10..30 % (highs
    # 300..900 cycles, 3x) -- ONE spread, not two populations: VAL (the fixed period). V21-9's gap
    # tests (b + a >= 2 Lmax, 2b >= Hmax + Lmax) refuse to cut it into a BIN: M_S12_PW_NO_GAP's target
    r = random.Random(1215)
    pwm = []
    for _k in range(32):
        h = r.randint(300, 900)
        pwm += [(1, h), (0, 3000 - h)]
    T["t1_pwmfade_s0"] = (pwm, 0, "VAL", "LED dimmer fade, 20 kHz PWM, highs spread 300..900 cycles (3x), s 0: "
                                         "VAL -- M_S12_PW_NO_GAP's target")
    return T


# ------------------------------------------------------------------- the bench tests (pitw)
#: expectations: kind BIN / VAL (pitw's), CLS = a v2 class claims the wire (no width record), ONEOF =
#: any of a list (a source whose claim the desk study showed moving: judged, and recorded which).
#: Widths in board cycles; a list = a range [min, max].
#: the analysis budget a capture edge (cycles from the budget's end to stages 1-3 done, per edge) for
#: every tier-1 test; see pitw.analysis_cycles. MEASURED 12-14 (switchboard): a v2-claimed wire 29.4 k
#: (pitw_t1_lb_ws2812_s0, MANCHESTER, 145 edges -> 4.26 M) and 30.6 k (pitw_t1_lb_dshot300_s0, NRZ_ASYNC,
#: 129 edges -> 3.94 M) a capture edge; a width-class wire ~16.5 k. 45 k = ~1.5x the worst.
ANA_PER_EDGE = 45000


def _ana(expect):
    """a test expecting a v2 class (CLS, or ONEOF that allows one) gets ANA_PER_EDGE; a width claim keeps
    pitw's 25 k (measured ~16.5 k a width-class edge)"""
    k = (expect or {}).get("kind")
    return ANA_PER_EDGE if k in ("CLS", "ONEOF") else 25000


def bench_tests():
    t = {}
    K = BOARD_HZ / PIO_HZ

    def lb(name, segs, s, expect, note):
        t[name] = dict(src="loop", s=s, b=budget_b(segs, 1000.0), segs=segs, expect=expect, note=note,
                       ana_per_edge=_ana(expect))

    ws = ns_int(ws2812_us())
    lb("pitw_t1_lb_ws2812_s0", ws, 0, dict(kind="CLS", cls="MANCHESTER"),
       "WS2812B 0.4/0.85, 0.8/0.45 us at s 0: v2's MANCHESTER claims it first")
    lb("pitw_t1_lb_ws2812_s2", ws, 2, dict(kind="BIN", L=1, lo=[24], hi=[48]),
       "the same WS2812B frames at s 2: the width class, 6 / 12 ticks")
    lb("pitw_t1_lb_chipws_s0", chip_ws2812(), 0, dict(kind="BIN", L=1, lo=[20], hi=[44]),
       "CHIP OUT -> CHIP IN: the chip's own ws2812 program's output (20/59, 44/35 cycles: off v2's grid), "
       "replayed cycle for cycle by GEN, at s 0: the width class, 20 / 44 cycles")
    d300 = ns_int(dshot_us(300, frames=4, period_us=125.0))
    lb("pitw_t1_lb_dshot300_s0", d300, 0, dict(kind="CLS", cls="NRZ_ASYNC"),
       "DShot300 at s 0: v2's NRZ_ASYNC claims it first")
    lb("pitw_t1_lb_dshot300_s2", d300, 2, dict(kind="BIN", L=1, lo=[75], hi=[150]),
       "DShot300 at s 2: the width class, 18.75 / 37.5 ticks")
    d150 = ns_int(dshot_us(150, frames=4, period_us=250.0))
    lb("pitw_t1_lb_dshot150_s0", d150, 0, dict(kind="CLS", cls="NRZ_ASYNC"),
       "DShot150 at s 0: v2's NRZ_ASYNC claims it first")
    lb("pitw_t1_lb_dshot150_s3", d150, 3, dict(kind="BIN", L=1, lo=[150], hi=[300]),
       "DShot150 at s 3: the width class, 18.75 / 37.5 ticks")
    d600 = ns_int(dshot_us(600, frames=4, period_us=62.5))
    lb("pitw_t1_lb_dshot600_s2", d600, 2, dict(kind="BIN", L=1, lo=[37, 38], hi=[75]),
       "DShot600 (reference) at s 2: the width class")
    lb("pitw_t1_lb_chipdshot_s0", chip_dshot600(), 0, dict(kind="CLS", cls="NRZ_ASYNC"),
       "CHIP OUT -> CHIP IN: the chip's own dshot600 program (value 0: every bit a 0, ONE width) at s 0: "
       "v2's NRZ_ASYNC -- one population is not a width code (honest)")
    sent = sent_us(3.0, frames=3, lead=8)
    sent = ns_int(sent)
    lb("pitw_t1_lb_sent_s0", sent, 0, dict(kind="CLS", cls="NRZ_ASYNC"),
       "SENT tick 3 us at s 0: v2's NRZ_ASYNC claims it first")
    lb("pitw_t1_lb_sent_s6", sent, 6, dict(kind="VAL", L=1, V2=1, wmin=7 * 180, wmax=51 * 180, tmin=12 * 180),
       "SENT tick 3 us at s 6: the width class, VAL V2")

    def pico(name, step, s, b, expect, note, part=None):
        t[name] = dict(src="pico", s=s, b=b, segs=PS.STEPS[step](), step=step, expect=expect, note=note,
                       ana_per_edge=_ana(expect))
        if part:
            t[name]["part"] = part

    P = lambda n: n * K                    # PIO cycles -> board cycles
    pico("pitw_t1_pico_dshot300_s0", "dshot300", 0, 17, dict(kind="CLS", cls="NRZ_ASYNC"),
         "the Pico's DShot300 at s 0: NRZ_ASYNC (40 / 40 in the desk study)")
    pico("pitw_t1_pico_dshot300_s2", "dshot300", 2, 17, dict(kind="BIN", L=1, lo=[P(188)], hi=[P(375)]),
         "the Pico's DShot300 at s 2: BIN (40 / 40)")
    pico("pitw_t1_pico_dshot150_s3", "dshot150", 3, 17, dict(kind="BIN", L=1, lo=[P(375)], hi=[P(750)]),
         "the Pico's DShot150 at s 3: BIN (40 / 40); at s 0 the claim moves (NRZ_ASYNC 12 / BIN 28 of 40)")
    pico("pitw_t1_pico_sent_s0", "sent3us", 0, 17, dict(kind="CLS", cls="NRZ_ASYNC"),
         "the Pico's SENT (tick 3 us) at s 0: NRZ_ASYNC (40 / 40)")
    pico("pitw_t1_pico_sent_s6", "sent3us", 6, 17,
         dict(kind="VAL", L=1, V2=1, wmin=P(7 * 450), wmax=P(51 * 450), tmin=P(12 * 450)),
         "the Pico's SENT at s 6: VAL V2 (40 / 40)")
    pico("pitw_t1_pico_ws2812_s1", "ws2812", 1, 15,
         dict(kind="ONEOF", of=[dict(kind="BIN", L=1, lo=[P(60)], hi=[P(120)]), dict(kind="CLS", cls="MANCHESTER")]),
         "the Pico's WS2812 at s 1: BIN 36 / 40, MANCHESTER 4 / 40 in the desk study -- the claim moves "
         "with the sampling phase (WS2812 needs the width class FIRST: v2.2's tier 1)")
    # (B26, 12-15) THE FULL LOOP's SNIFF (fpga/host/loop_ws2812.py): the Pico's b26 frame (3 pixels, the
    # ws2812 step's timing) at s 1 as B22, budget 2^16 -- the store fills first (~211 records); 2^15 cut a
    # reset short when the capture opened inside one (desk study, loop_ws2812: 58 % of sniffs give BIN + a
    # whole frame at 2^16, 28 % at 2^15). BIN ONLY: a MANCHESTER / VAL claim leaves no T0H / T1H (and a v2
    # data class re-uses the capture area), so for B26 it is a failed sniff, and the loop sniffs again
    pico("pitw_t1_pico_b26_s1", "b26", 1, 16, dict(kind="BIN", L=1, lo=[P(50)], hi=[P(109)]),
         "B26 the full loop's SNIFF: the Pico's b26 frame (RED, GREEN, BLUE) at s 1: BIN 0.333 / 0.727 us (retimed 12-15 inside both tables); "
         "loop_ws2812 builds the chip's WS2812 program from this run's record alone")
    # ---- the real parts (the Pico's steps with a part on the line, or the part's own output)
    pico("pitw_t1_part_esc300_s2", "esc_safe300", 2, 18, dict(kind="BIN", L=1, lo=[P(188)], hi=[P(375)]),
         "a real ESC's signal line, DShot300 stop + beacon frames (no throttle), s 2: BIN (40 / 40)",
         part="esc")
    pico("pitw_t1_part_esc150_s3", "esc_safe150", 3, 18, dict(kind="BIN", L=1, lo=[P(375)], hi=[P(750)]),
         "a real ESC's signal line, DShot150 stop + beacon frames, s 3: BIN (40 / 40)", part="esc")
    # (12-20) A BORROWED FLIGHT CONTROLLER's motor wire (SpeedyBee F405 Mini, Betaflight 4.4.2, DShot300,
    # on USB only, no ESC, motor test value 1100 over MSP): Betaflight's T0H 35 % / T1H 70 % of the bit,
    # measured 1.17 / 2.33 us (pulse_sweep STEP_FC300, the Pico's stand-in, plays exactly that)
    # The golden over 62 sampling phases: s 0..2 v2's MANCHESTER claims it first (Betaflight's 35 / 70 %
    # widths, 60 / 70 / 130 / 140 cycles, sit on a 1 : 2 grid, unlike the Pico's 37.5 / 75 %); s 3 BIN 62 / 62
    # (8.5-9.0 / 17.5 ticks); s 4 BIN 62 / 62; s 5 UNKNOWN. So s 3
    pico("pitw_t1_part_fc300_s3", "fc300", 3, 18, dict(kind="BIN", L=1, lo=[P(175)], hi=[P(350)]),
         "a real flight controller's motor wire (Betaflight DShot300, throttle 246 frames), s 3: BIN "
         "(at s 0..2 v2's MANCHESTER claims it first: the golden, 62 / 62 phases each)",
         part="fc")
    tk = (cyc(3.0 * 0.8), cyc(3.0 * 1.2))         # the sensor's tick, +-20 %
    pico("pitw_t1_part_tle4998_s6", "sent3us", 6, 18,
         dict(kind="VAL", L=1, V2=1, wmin=[6 * tk[0], 23 * tk[1]], wmax=[51 * tk[0], 768 * tk[1]],
              tmin=[12 * tk[0], 27 * tk[1]]),
         "a TLE4998S3's own SENT output (its tick within +-20 % of 3 us; a pause pulse allowed), s 6: VAL V2 "
         "(66 / 66 map points, low 4 or 5 ticks)", part="tle4998")
    ws_lo, ws_hi = [cyc(0.22), cyc(0.55)], [cyc(0.58), cyc(1.0)]
    pico("pitw_t1_part_ws2812_dout_s1", "ws2812", 1, 15,
         dict(kind="ONEOF", of=[dict(kind="BIN", L=1, lo=ws_lo, hi=ws_hi), dict(kind="CLS", cls="MANCHESTER")]),
         "LED 1's DOUT (the WS2812's own re-timed output, its oscillator's tolerance), s 1: BIN or MANCHESTER, "
         "recorded which", part="ws2812")
    # (B24 on the SKC6812 stick, 12-16): the stick's DOUT is LED 8's (pulse_sweep stick_dout: 11 LEDs' worth,
    # 3 forwarded), and an SK6812 re-times a 1 to ~0.6 us -- 20 ns inside the WS2812B T1H window's floor.
    # So the claim is BIN inside ONE table, the SK6812's (T0H 0.15-0.45, T1H 0.45-0.75 us) or the
    # WS2812B's, or MANCHESTER; the run records which. Budget 2^16 (1.09 ms > one 0.65 ms pass, as B26).
    # pitw_t1_part_ws2812_dout_s1 (a real WS2812B strip, the pad after LED 1) is unchanged.
    sk_lo, sk_hi = [cyc(0.15), cyc(0.45)], [cyc(0.45), cyc(0.75)]
    dout_either = dict(kind="ONEOF", of=[dict(kind="BIN", L=1, lo=sk_lo, hi=sk_hi),
                                         dict(kind="BIN", L=1, lo=ws_lo, hi=ws_hi),
                                         dict(kind="CLS", cls="MANCHESTER")])
    pico("pitw_t1_part_sk6812_dout_s1", "stick_dout", 1, 16, dout_either,
         "B24 on the SKC6812 stick: LED 8's DOUT (the stick's DOUT pad; its own oscillator), s 1: BIN in the "
         "SK6812 or the WS2812B tables, or MANCHESTER, recorded which", part="ws2812")
    # (12-26) THE STAND-IN'S KNOWN RESULT, PINNED. Its wire is an exact 300 ns grid (0.3 / 0.6 us, no
    # oscillator jitter), and v2's own rules claim exactly timed pulses before the width class is tried (the
    # v2 limit in V2_STATUS): the sim gives NRZ_ASYNC, the board gave VAL (record 12-16, verdict FAIL;
    # e4bc372e "stand-in FAIL kept"). The real stick (pitw_t1_part_sk6812_dout_s1, B24) is the BIN claim.
    # Pinned so the slow gate is green on the known result and red if the class ever moves.
    pico("pitw_t1_pico_sk6812_s1", "sk6812_fwd", 1, 16, dict(kind="CLS", cls="NRZ_ASYNC"),
         "B24's stand-in: the Pico plays LED 8's DOUT at SK6812 typical timing (0.3 / 0.6 us, an exact 300 ns "
         "grid) into J11 B20, s 1: NRZ_ASYNC, v2's own class on exactly timed pulses (the known v2 limit; the "
         "board gave VAL, 12-16). The width class on this part is the stick's run")
    return t


if __name__ == "__main__":
    import json
    import time
    only = set(sys.argv[1].split(",")) if len(sys.argv) > 1 and sys.argv[1] != "-" else None
    t0 = time.time()
    res, rows = run_map(only=only, out=lambda r: print("ROW %s" % json.dumps(r), flush=True))
    for (p, v, s), agg in sorted(res.items()):
        print("AGG %-8s %-20s s=%d %s" % (p, v, s, agg))
    print("map: %d rows, %.1f s" % (len(rows), time.time() - t0))
