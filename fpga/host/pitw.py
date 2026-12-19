"""pitw -- THE v2.1 PIT WIDTH TESTS on the bench switchboard (EN_PITW: the capture prescaler, SNIFF
image byte 2 = s, and the pulse-width class). Shared by fpga/sim/bench_feed.py (export: the image,
the feed, the table), fpga/sim/run_bench_core.py (the simulation arms) and fpga/host/bench.py (the
bench run's judge). Written 12-14 (agent 2's build subagent). NOT YET RUN ON THE BOARD.

WHAT THE CHIP REPORTS (docs/HOST_INTERFACE.md "SNIFF: the prescale and the width record"; the RTL,
src/project.v pe_pit_s12 S_WR, is canon): results byte 2 = {TRUNCATED, 000, s}; wire w's 10-byte
record at 40 + 10 w; class 6 with why 0 = a WIDTH RECORD, byte 0 bit 0 its kind:
  kind 0 BIN (pulse width, two populations): b1[7] = L (the carrier level), b4..b5 = mu_lo16[15:0],
         b6..b7 = mu_hi16[15:0], b8 = {mu_lo16[18:16], mu_hi16[18:16], 00}, b9 = misses;
         mu16 = 16 x the population's mean width, IN TICKS (16.4 fixed point).
  kind 1 VAL (pulse value): b1 = {L, 000, V2, 0, Tmin[16], 0}, b4..b5 = Wmin, b6..b7 = Wmax,
         b8..b9 = Tmin[15:0] (the shortest carrier + following other-level period), all in ticks.
A tick is 2^s board cycles (60 MHz). The class rules (model/pit_pw_golden.py; V21-9 = v2.2, LOCKED
12-15): c >= 16 carrier pulses; BIN iff b < 25,890 ticks (a = the shortest pulse, b = the shortest
outside a's band, which V21-9 widened to m = round(16x / 18a) == 1 alone: [0.5625 a, 1.6875 a), so
b >= 1.6875 a; the v2.1 test b > a + a/2 and its [0.984 a, 1.266 a] band are gone), each population
>= max(2, c/16), misses <= c/8, and the GAP TESTS b + a >= 2 Lmax, 2b >= Hmax + Lmax (Lmax / Hmax =
each band's widest member: two populations, not one spread cut in two); VAL iff not BIN, Xmax >
a + a/4 and the period (or the other level) is fixed to 1/8. Only a wire stages 1-2 leave UNKNOWN
(why 2..4) or LEVEL_CODE is tried.

THE TWO TESTS
  LOOPBACK (pitw_lb_*): the glue's pulse generator (pe_bench_core.v GEN: LEVEL feed entries drive a
    board pad push-pull; the same pad, read back through its input buffer, is the routed uio input).
    NOTHING WIRED. Board pin 2 (AA20, the sniffer's CLK pad) -> uio[3]. Cycle-exact: the sampled edges are
    deterministic, so the board must reproduce the simulation's record BYTE FOR BYTE (`sim_record`
    in the config) as well as pass the tolerance judge.
  PICO SWEEP (pitw_pico_*): fpga/bench/pico/pulse_sweep.py drives pulses from PIO (150 MHz, exact
    PIO-cycle counts) into J11 B20 -> uio[3], free-running (the step's pattern repeats until the
    host's run ends; a capture's intervals run edge to edge, so the phase it starts at does not
    matter). Judged by tolerance only (another clock domain).

TOLERANCE (ticks) of one reported width W (board cycles, nominal):
  loopback:   1 tick (each sampled width is exactly W cycles; its ticks are floor or ceil of W/2^s)
  pico:       1 + (EDGE_CYC + W x PPM x 1e-6) / 2^s, EDGE_CYC = 2 (each edge sampled on the next
              board clock: +-1 cycle on a width; +1 for the 330 ohm / pad rise-fall skew), PPM = 100
              (the Pico's crystal + the board's oscillator, a stated budget, not measured)
  a BIN mean (mu16 / 16) adds 1/16 (its rounding). A Pico width is count x (60 / 150) board cycles.
"""
from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

sys.path.insert(0, os.path.join(ROOT, "model"))
sys.path.insert(0, os.path.join(ROOT, "test"))
import clock as _clock                           # noqa: E402  the one clock source (fpga/board.yaml)
from pe_isa import STORE_BYTES                   # noqa: E402  the store size from the one encoder

#: the board's clock (the switchboard runs the chip at the FPGA board's 60 MHz)
BOARD_HZ = _clock.target_hz("fpga")
#: the Pico 2's PIO state machine: RP2350's 150 MHz system clock, divider 1 (pulse_sweep.py)
PIO_HZ = 150_000_000
PPM = 100
EDGE_CYC = 2
REC_AT, REC_BYTES = 40, 10
#: the feed entry's LEVEL flag (pe_bench_core.v GEN): bit 5 of the flags byte
LVL = 0x20
LVL_CYC = 4
#: the wire sniffed (uio[3]) and the board pin routed into it: the Pico's on J11 B20 (board pin 0);
#: the loopback's GEN on AA20 (board pin 2, the sniffer's CLK pad) -- a DIFFERENT pad, so a Pico
#: still wired to J11 B20 can never fight the glue's push-pull drive
WIRE = 3
BOARD_PIN_PICO, BOARD_PIN_LB = 0, 2
GEN_BIT = 0x40
#: the loopback's first LEVEL entry (cycles after the release): the line idles low before it
LB_START = 1000
#: cycles from the capture's end (its budget) to stages 1-3 done, budgeted for the run's mark:
#: ANALYSIS_BASE + ANALYSIS_PER_EDGE x the edges the capture holds. MEASURED 12-14 (switchboard sim,
#: pitw_lb_sep_in_s2): 49 edges -> stages 1-3 done 822,266 cycles after the budget (~16.8 k an edge:
#: stages 1-2 walk the capture ~500 times). The budget below is ~1.9x that; every arm checks its
#: PITDONE against it (PITHELD = the mark came too early, red)
ANALYSIS_BASE, ANALYSIS_PER_EDGE = 300_000, 25_000
#: the capture's store holds at most this many records (3,072 bits at >= ~10 bits a record)
EDGES_MAX = 320


def _prng(seed):
    x = seed & 0xFFFFFFFF or 1
    while True:                                   # xorshift32: the same sequence on the Pico
        x ^= (x << 13) & 0xFFFFFFFF
        x ^= x >> 17
        x ^= (x << 5) & 0xFFFFFFFF
        yield x


def alt_pattern(n, short, long_, lo_min, lo_max, seed, fixed_period=None, frame=None, gap=0):
    """n carrier (HIGH) pulses, each `short` or `long_` (pseudo-random), each followed by a LOW of
    lo_min..lo_max (or fixed_period - high); with `frame`, every frame-th LOW is `gap` instead (an
    idle between frames, as DShot's). -> [(level, length)]"""
    r = _prng(seed)
    segs = []
    for k in range(n):
        v = next(r)
        w = short if (v & 1) else long_
        if k < 2:
            w = (short, long_)[k]                 # both populations present from the start
        lo = (fixed_period - w) if fixed_period else lo_min + (v >> 8) % (lo_max - lo_min + 1)
        if frame and (k + 1) % frame == 0 and k < n - 1:
            lo = gap
        segs += [(1, w), (0, lo)]
    return segs


def val_pattern(n, wmin, wmax, period, seed):
    """n HIGH pulses of wmin..wmax (wmin and wmax both present) at a fixed period"""
    r = _prng(seed)
    segs = []
    for k in range(n):
        w = wmin + next(r) % (wmax - wmin + 1)
        if k == 0:
            w = wmin
        elif k == 1:
            w = wmax
        segs += [(1, w), (0, period - w)]
    return segs


# --------------------------------------------------------------------------------- the tests
# expect: kind BIN -> lo / hi = the nominal widths of each population (cycles); VAL -> wmin, wmax,
# tmin (cycles); None -> NO width record on the wire (the class must not claim it).
# segs: [(level, cycles)] for the loopback; [(level, PIO cycles at 150 MHz)] for the Pico.
def _tests():
    t = {}
    # ---- LOOPBACK (the glue's generator) ----
    # s = 0: DShot600-shaped (37 / 75 cycles of a 100-cycle bit: DShot's 0 / 1 highs at 60 MHz),
    # two 16-bit frames 3,000 cycles apart (the idle low makes LOW the idle level, as on a DShot
    # line) -> BIN on the highs, mu_lo16 = 16 x 37, mu_hi16 = 16 x 75
    t["pitw_lb_bin_s0"] = dict(src="loop", s=0, b=14,
                               segs=alt_pattern(32, 37, 75, 0, 0, 0x1D, 100, frame=16, gap=3000),
                               expect=dict(kind="BIN", L=1, lo=[37], hi=[75]))
    # s = 3 (8 cycles a tick): servo-shaped at 1/8 scale -- highs 2400..4800 cycles (300..600
    # ticks), period 48,000 (6,000 ticks) -> VAL V1, Wmin 300, Wmax 600, Tmin 6000
    t["pitw_lb_val_s3"] = dict(src="loop", s=3, b=20, segs=val_pattern(18, 2400, 4800, 48000, 0x5E),
                               expect=dict(kind="VAL", L=1, wmin=2400, wmax=4800, tmin=48000))
    # THE v2.1 SEPARATION BOUNDARY (b > a + a/2), s = 2 (4 cycles a tick), widths multiples of 4 (exact
    # ticks): a = 40 ticks; b = 61 ticks -> BIN on v2.1; b = 60 ticks = a + a/2 exactly -> NOT BIN, and
    # the lows vary (no fixed period / other level) -> no width record at all.
    # (V21-9 = v2.2, LOCKED 12-15) a's band is now [0.5625 a, 1.6875 a) = [22.5, 67.5) ticks: 61 AND 60
    # are both inside it (one population), so BOTH configs now give NO width record (record c8...2f0000,
    # class 6 why 2, byte-identical to sep_out's); sep_in's expectation moved BIN -> None (the golden
    # and the RTL, 12-15). The patterns are unchanged (the feeds are the v2.1 ones): neither config sits on
    # V21-9's boundary any more (b >= 1.6875 a plus the gap tests); the names are kept for the records
    t["pitw_lb_sep_in_s2"] = dict(src="loop", s=2, b=15,
                                  segs=alt_pattern(24, 160, 244, 200, 440, 0x3A),
                                  expect=None)
    t["pitw_lb_sep_out_s2"] = dict(src="loop", s=2, b=15,
                                   segs=alt_pattern(24, 160, 240, 200, 440, 0x3A),
                                   expect=None)
    # (12-15) THE V21-9 BOUNDARY, both sides, ONE TICK apart (the loopback is cycle-exact): a = 40 ticks,
    # a's band [0.5625 a, 1.6875 a) = [22.5, 67.5) ticks. b = 68 ticks (272 cycles): outside the band,
    # the gap tests hold (b + a = 108 >= 80, 2b = 136 >= 108) -> BIN 40 / 68; b = 67 ticks (268 cycles):
    # inside the band, one population, lows vary -> NO width record. Golden desk 12-15: 66 / 67 UNKNOWN 2,
    # 68 / 69 / 70 BIN. Same lows / seed as the sep pair
    t["pitw_lb_bdry_in_s2"] = dict(src="loop", s=2, b=15,
                                   segs=alt_pattern(24, 160, 272, 200, 440, 0x3A),
                                   expect=dict(kind="BIN", L=1, lo=[160], hi=[272]))
    t["pitw_lb_bdry_out_s2"] = dict(src="loop", s=2, b=15,
                                    segs=alt_pattern(24, 160, 268, 200, 440, 0x3A),
                                    expect=None)
    # ---- PICO SWEEP (PIO cycles at 150 MHz; x 0.4 = board cycles) ----
    # s = 0: 10 us / 20 us highs (600 / 1200 board cycles), lows 10..30 us -> BIN
    t["pitw_pico_bin_s0"] = dict(src="pico", s=0, b=16,
                                 segs=alt_pattern(32, 1500, 3000, 1500, 4500, 0x11),
                                 expect=dict(kind="BIN", L=1, lo=[600], hi=[1200]))
    # s = 3, AT THE v2.1 BOUNDARY, inside: a = 40 ticks (320 cycles = 800 PIO), b = 63 ticks (504 cycles =
    # 1260 PIO) = 1.575 a, 3 ticks inside the separation (b > 60) -> BIN on v2.1.
    # (V21-9 = v2.2, LOCKED 12-15) 63 ticks is inside a's band [0.5625 a, 1.6875 a) = [22.5, 67.5): one
    # population -> NO width record (the golden 40 / 40 over Pico phases at the board's start, UNKNOWN 2 or
    # LEVEL_CODE; the v2.1 golden: BIN 40 / 40). Expectation moved BIN -> None; the step is unchanged
    t["pitw_pico_edge_in_s3"] = dict(src="pico", s=3, b=15,
                                     segs=alt_pattern(32, 800, 1260, 1250, 3750, 0x22),
                                     expect=None)
    # s = 3, outside: b = 57 ticks (456 cycles = 1140 PIO) < 60 -> no width record (V21-9: inside a's band,
    # one population -> still no width record)
    t["pitw_pico_edge_out_s3"] = dict(src="pico", s=3, b=15,
                                      segs=alt_pattern(32, 800, 1140, 1250, 3750, 0x22),
                                      expect=None)
    # (12-15) THE V21-9 BOUNDARY from a REAL SOURCE, +-1.5 ticks (the Pico's phase is free: 1 tick =
    # 8 cycles at s 3): a = 40 ticks (800 PIO); b = 69 ticks (552 cycles = 1380 PIO) -> BIN; b = 66 ticks
    # (528 cycles = 1320 PIO) -> NO width record. Golden over 40 random Pico phases (12-15): 69 BIN 40 / 40,
    # 66 UNKNOWN 2 40 / 40 (65: 29 / 40 UNKNOWN 2, 11 LEVEL_CODE -- both no record; 70 / 71 BIN 40 / 40)
    t["pitw_pico_bdry_in_s3"] = dict(src="pico", s=3, b=15,
                                     segs=alt_pattern(32, 800, 1380, 1250, 3750, 0x22),
                                     expect=dict(kind="BIN", L=1, lo=[320], hi=[552]))
    t["pitw_pico_bdry_out_s3"] = dict(src="pico", s=3, b=15,
                                      segs=alt_pattern(32, 800, 1320, 1250, 3750, 0x22),
                                      expect=None)
    # OVERFLOW: servo-shaped, highs 1.1..1.9 ms (66,000..114,000 board cycles), period 3 ms. At s = 0
    # every high is past 0xFFFF cycles -> OVF, dropped -> fewer than 16 pulses: no width record. The
    # SAME Pico step at s = 1 (2 cycles a tick: 33,000..57,000 ticks, Tmin 90,000 ticks = 17 bits)
    # -> VAL. The prescaler is what turns a no-claim into a claim.
    srv = val_pattern(20, 165_000, 285_000, 450_000, 0x33)
    t["pitw_pico_ovf_s0"] = dict(src="pico", s=0, b=22, segs=srv, expect=None, step="servo3ms")
    t["pitw_pico_val_s1"] = dict(src="pico", s=1, b=22, segs=srv, step="servo3ms",
                                 expect=dict(kind="VAL", L=1, wmin=66000, wmax=114000, tmin=180000))
    # BELOW THE MINIMUM: at s = 6 (64 cycles a tick) highs of 0.5 us (30 cycles < 1 tick) and
    # 1.0 us (60 cycles < 1 tick): every carrier pulse is 0 or 1 tick -> no width record may claim
    # them (a = 0 / 1 tick; the bands cannot separate two widths below the resolution)
    t["pitw_pico_below_s6"] = dict(src="pico", s=6, b=16,
                                   segs=alt_pattern(32, 75, 150, 3000, 6000, 0x44),
                                   expect=None)
    # (V21-9, 12-14) THE TIER-1 TESTS: WS2812, DShot150 / 300 / 600, SENT -- which rule claims each wire
    # on the locked chip, and the prescale that moves it into the width class (fpga/host/tier1.py)
    import tier1 as _t1                          # noqa: E402  (fpga/host, next to this file)
    t.update(_t1.bench_tests())
    for k, v in t.items():
        v.setdefault("step", k[len("pitw_pico_"):] if v["src"] == "pico" else None)
    return t


TESTS = _tests()
#: the tests with an arm in the switchboard simulation (fpga/sim/run_bench_core.py). The 3 ms servo
#: steps (pitw_pico_ovf_s0 / _val_s1: 4.2 M-cycle captures) are desk-checked by `main` (the golden on
#: the nominal pattern) and run on the bench only.
SIM_ARMS = ["pitw_lb_bin_s0", "pitw_lb_val_s3", "pitw_lb_sep_in_s2", "pitw_lb_sep_out_s2",
            "pitw_pico_bin_s0", "pitw_pico_edge_in_s3", "pitw_pico_edge_out_s3", "pitw_pico_below_s6",
            "pitw_lb_bdry_in_s2", "pitw_lb_bdry_out_s2", "pitw_pico_bdry_in_s3", "pitw_pico_bdry_out_s3"]
#: (V21-9) the tier-1 tests with a simulation arm: every loopback and Pico test, and the real-part
#: configs' Pico stand-ins where the part's line is the Pico's step (the ESC). The WS2812 DOUT and the
#: TLE4998S3 are the PARTS' own timing: bench only (their sim stand-ins are pitw_t1_pico_ws2812_s1 /
#: pitw_t1_pico_sent_s6)
T1_ARMS = [n for n in TESTS if n.startswith("pitw_t1_") and TESTS[n].get("part") not in ("ws2812", "tle4998")]
SIM_ARMS += T1_ARMS
#: the Pico steps (pulse_sweep.py modes): step name -> the segments (level, PIO cycles)
PICO_STEPS = {}
for _n, _t in TESTS.items():
    _t["name"] = _n
    if _t["src"] == "pico":
        PICO_STEPS.setdefault(_t["step"], _t["segs"])


def cycles(test, n):
    """a segment length in board cycles (float for the Pico)"""
    return n if test["src"] == "loop" else n * BOARD_HZ / PIO_HZ


def segs_cycles(test):
    return [(l, cycles(test, n)) for l, n in test["segs"]]


def span_cycles(test):
    return sum(c for _l, c in segs_cycles(test))


def budget_cycles(test):
    return 1 << test["b"]


def edges_est(test):
    """the edges the capture holds: the pattern's (looped, for the Pico) inside the budget"""
    n, t, lv, start = 0, 0.0, 0, (LB_START if test["src"] == "loop" else 0)
    segs = segs_cycles(test)
    while start + t < budget_cycles(test) and n < EDGES_MAX:
        for l, c in segs:
            if l != lv:
                n += 1
                lv = l
            t += c
            if start + t >= budget_cycles(test) or n >= EDGES_MAX:
                break
        if test["src"] == "loop":
            break
    return n


def analysis_cycles(test):
    """(V21-9) a test may carry its own per-edge budget `ana_per_edge`: a wire v2's stages 1-2 CLAIM
    (MANCHESTER / NRZ_ASYNC) walks the capture more than one they leave to the width class -- measured
    12-14 on the switchboard (pitw_t1_lb_ws2812_s0 held at 3.94 M cycles under the 25 k default)"""
    return ANALYSIS_BASE + test.get("ana_per_edge", ANALYSIS_PER_EDGE) * edges_est(test)


def mark_cycles(test):
    """the once-run's end: the capture's budget, then stages 1-3 (analysis_cycles)"""
    return budget_cycles(test) + analysis_cycles(test) + 4096


def image(test):
    """the SNIFF image: byte 0 = the mask (wire 3 only), byte 1 = the budget b, byte 2 = s, 'S' 'N'"""
    sys.path.insert(0, os.path.join(ROOT, "test"))
    import run_pit_capture as RP                 # noqa: E402  (the gate's own builder)
    return RP.sniff_image(1 << WIRE, test["b"], test["s"])


def table(test):
    """board pin 0 (J11 B20) IN -> uio[3]; the loopback's with the GEN bit (its pad driven by the
    glue's generator)"""
    t = [0] * 8
    if test["src"] == "loop":
        t[BOARD_PIN_LB] = GEN_BIT | (1 << 4) | WIRE
    else:
        t[BOARD_PIN_PICO] = (1 << 4) | WIRE
    return t


def feed_entries(test):
    """bench_feed entries (off, tag, byte, mark): the loopback's LEVEL entries (tag = LVL, byte =
    the level), then the mark; the Pico's: the mark alone (no host data)"""
    out = []
    if test["src"] == "loop":
        t = LB_START
        for lvl, n in test["segs"]:
            out.append((t, LVL, lvl, 0))
            t += n
        if t + 4096 > budget_cycles(test):
            raise ValueError("%s: the pattern (%d cycles) does not end inside the budget 2^%d"
                             % (test.get("name"), t, test["b"]))
    return out + [(mark_cycles(test), 0, 0, 1)]


# ------------------------------------------------------------------------- the results image
def parse(store):
    """the store after the run (>= 136 bytes: the results image) -> dict"""
    b2 = store[2]
    out = dict(s=b2 & 0x0F, truncated=bool(b2 & 0x80), b2_mid=(b2 >> 4) & 7,
               records=store[28] << 8 | store[29], wires={})
    for w in range(8):
        r = store[REC_AT + REC_BYTES * w: REC_AT + REC_BYTES * (w + 1)]
        cls, why, cond, kind = r[0] >> 5, (r[0] >> 2) & 7, (r[0] >> 1) & 1, r[0] & 1
        d = dict(cls=cls, why=why, cond=cond, raw=bytes(r).hex())
        if cls == 6 and why == 0:
            if kind == 0:
                d.update(width="BIN", L=r[1] >> 7,
                         mu_lo16=((r[8] >> 5) & 7) << 16 | r[4] << 8 | r[5],
                         mu_hi16=((r[8] >> 2) & 7) << 16 | r[6] << 8 | r[7], misses=r[9])
            else:
                d.update(width="VAL", L=r[1] >> 7, V2=(r[1] >> 3) & 1,
                         wmin=r[4] << 8 | r[5], wmax=r[6] << 8 | r[7],
                         tmin=((r[1] >> 1) & 1) << 16 | r[8] << 8 | r[9])
        out["wires"][w] = d
    return out


def tol_ticks(test, w_cyc, mean=False, ppm=None):
    """the tolerance (ticks) of one reported width of nominal w_cyc board cycles"""
    s = test["s"]
    if test["src"] == "loop":
        t = 1.0
    else:
        t = 1.0 + (EDGE_CYC + w_cyc * (PPM if ppm is None else ppm) * 1e-6) / (1 << s)
    return t + (1.0 / 16 if mean else 0.0)


#: (V21-9) v2's stage 1-2 class codes (results byte 0 bits 7..5; src/project.v pe_pit_s12)
CLS_CODE = {"NONE": 0, "CLOCK": 1, "MANCHESTER": 2, "NRZ_ASYNC": 3, "NRZI_STUFFED": 4, "LEVEL_CODE": 5,
            "UNKNOWN": 6, "ROLE": 7}
CLS_NAME = {v: k for k, v in CLS_CODE.items()}


def claim_of(store):
    """the wire's claim as one word: BIN / VAL (a width record) or the v2 class name (UNKNOWN<why>)"""
    w = parse(store)["wires"][WIRE]
    if w.get("width"):
        return w["width"]
    n = CLS_NAME.get(w["cls"], "?")
    return n + ("%d" % w["why"] if n == "UNKNOWN" else "")


def judge(store, test, shift_ticks=0.0):
    """-> (problems, details). shift_ticks moves every EXPECTED width (the must-fire: a wrong
    expectation must be red). (V21-9) expect kinds: BIN / VAL (a width record; a width given as a
    list is a RANGE [min, max]; VAL's V2 checked if given), CLS (a v2 class claims the wire and there
    is NO width record), ONEOF (any of a list; det["oneof"] = the one that passed)."""
    ex = test["expect"]
    if ex is not None and ex.get("kind") == "ONEOF":
        tried = []
        for k, sub in enumerate(ex["of"]):
            p, det = judge(store, dict(test, expect=sub), shift_ticks)
            if not p:
                det["oneof"] = "%d:%s" % (k, sub.get("cls") or sub["kind"])
                return p, det
            tried.append("[%s] %s" % (sub.get("cls") or sub["kind"], "; ".join(p)))
        return ["none of the %d expectations holds: %s" % (len(ex["of"]), " | ".join(tried))], det
    p = []
    r = parse(store)
    s = test["s"]
    tick = 1 << s
    w = r["wires"][WIRE]
    det = dict(s=r["s"], truncated=r["truncated"], wire=WIRE, record=w["raw"], width=w.get("width"),
               claim=claim_of(store))
    if r["s"] != s or r["b2_mid"]:
        p.append("results byte 2 = %02X: s %d, want %d (bits 6..4 zero)" % (store[2], r["s"], s))
    for o in range(8):
        if o != WIRE and r["wires"][o]["cls"] != 0:
            p.append("wire %d (not sniffed) has class %d" % (o, r["wires"][o]["cls"]))
    if ex is not None and ex.get("kind") == "CLS":
        want = CLS_CODE[ex["cls"]]
        if w.get("width") or w["cls"] != want:
            p.append("wire %d: claim %s (record %s), want v2's %s with no width record"
                     % (WIRE, det["claim"], w["raw"], ex["cls"]))
        det["verdict"] = "v2's %s claims the wire" % CLS_NAME.get(w["cls"], "?")
        return p, det
    if ex is None:
        if w.get("width"):
            p.append("wire %d: a %s width record (%s) where the class must claim nothing"
                     % (WIRE, w["width"], w["raw"]))
        det["verdict"] = "no width record (as expected)" if not w.get("width") else "claimed"
        return p, det
    if w.get("width") != ex["kind"]:
        p.append("wire %d: record %s (class %d why %d), want a %s width record"
                 % (WIRE, w["raw"], w["cls"], w["why"], ex["kind"]))
        return p, det
    if w["L"] != ex["L"]:
        p.append("carrier level L = %d, want %d" % (w["L"], ex["L"]))

    def chk(name, got_ticks, nominal_cycles, mean=False):
        lo_c, hi_c = min(nominal_cycles), max(nominal_cycles)
        t = tol_ticks(test, hi_c, mean)
        lo, hi = lo_c / tick + shift_ticks - t, hi_c / tick + shift_ticks + t
        det[name] = dict(got_ticks=round(got_ticks, 4), want_ticks=[round(lo_c / tick + shift_ticks, 4),
                         round(hi_c / tick + shift_ticks, 4)], tol=round(t, 4),
                         got_us=round(got_ticks * tick / BOARD_HZ * 1e6, 4))
        if not lo <= got_ticks <= hi:
            p.append("%s %.4f ticks, want %.4f..%.4f (nominal %s cycles / 2^%d +- %.3f)"
                     % (name, got_ticks, lo, hi, nominal_cycles, s, t))
    L_ = lambda v: list(v) if isinstance(v, (list, tuple)) else [v]
    if ex["kind"] == "BIN":
        chk("mu_lo", w["mu_lo16"] / 16.0, L_(ex["lo"]), True)
        chk("mu_hi", w["mu_hi16"] / 16.0, L_(ex["hi"]), True)
        det["misses"] = w["misses"]
    else:
        chk("wmin", w["wmin"], L_(ex["wmin"]))
        chk("wmax", w["wmax"], L_(ex["wmax"]))
        chk("tmin", w["tmin"], L_(ex["tmin"]))
        det["V2"] = w["V2"]
        if "V2" in ex and w["V2"] != ex["V2"]:
            p.append("VAL V2 = %d, want %d" % (w["V2"], ex["V2"]))
    return p, det


def mustfire(store, test):
    """THE JUDGE'S MUST-FIRE: the same result against a WRONG expected width -- every expected
    width moved up by (its tolerance + 1) ticks -- must be red. [] = red (good)."""
    ex = test["expect"]
    if ex is None:
        fake = dict(test, expect=dict(kind="BIN", L=1, lo=[1 << test["s"]], hi=[2 << test["s"]]))
        p, _d = judge(store, fake)
        return [] if p else ["must-fire: a BIN expectation on a no-claim result passed"]
    if ex["kind"] == "CLS":
        # (V21-9) the claim the width class would make if it ran FIRST (tier 1), or another v2 class:
        # either expectation against this result must be red
        p1, _d = judge(store, dict(test, expect=dict(kind="BIN", L=1, lo=[1 << test["s"]], hi=[2 << test["s"]])))
        other = "NRZ_ASYNC" if ex["cls"] != "NRZ_ASYNC" else "MANCHESTER"
        p2, _d = judge(store, dict(test, expect=dict(kind="CLS", cls=other)))
        return [] if (p1 and p2) else ["must-fire: a %s expectation on a %s result passed"
                                       % ("BIN" if not p1 else other, ex["cls"])]
    if ex["kind"] == "ONEOF":
        _p, det = judge(store, test)
        k = int((det.get("oneof") or "0:").split(":")[0])
        return mustfire(store, dict(test, expect=ex["of"][k]))
    biggest = max(v if isinstance(v, (int, float)) else max(v) for k, v in ex.items()
                  if k in ("lo", "hi", "wmin", "wmax", "tmin"))
    # (V21-9) a RANGE expectation [min, max] moves by its own width too, so no value inside it survives
    span = max([0.0] + [(max(v) - min(v)) / (1 << test["s"]) for k, v in ex.items()
                        if k in ("lo", "hi", "wmin", "wmax", "tmin") and isinstance(v, (list, tuple))])
    sh = tol_ticks(test, biggest, True) + 1.0 + span
    p, _d = judge(store, test, shift_ticks=sh)
    return [] if p else ["must-fire: an expected width %.2f ticks too high still passed" % sh]


# ------------------------------------------------------------------ the golden (simulation side)
def golden_records(log, lv0, test, ncyc):
    """the 80 record bytes model/pit_golden + pit_pw_golden predict for the capture the chip SAW
    (tb_bench_core's PITE / PITL lines: the masked synchronised bus) -> (bytes, res)"""
    sys.path.insert(0, os.path.join(ROOT, "test"))
    sys.path.insert(0, os.path.join(ROOT, "model"))
    import pit_capture_golden as PG               # noqa: E402
    import pit_s0_golden as S0                    # noqa: E402
    import run_pit_s12 as R12                     # noqa: E402
    cap = S0.stored_capture(log, lv0, PG.budget_cycles(test["b"]), ncyc, test["s"])
    if cap is None:
        return None, {"error": "the capture never stopped"}
    try:
        return R12.expect(cap)
    except ZeroDivisionError:
        # ⚠ FOUND 12-14: model/pit_pw_golden._band divides by 18 a, and a = 0 when the shortest
        # carrier pulse is narrower than one tick (only possible at s > 0: two edges in one tick).
        # The golden does not define that case; the RTL divides by p16 = 0. Reported, not patched
        # (model/ is agent 1's lane): the arm states it and judges the chip on the no-claim rule.
        return None, {"error": "golden undefined: a = 0 (a carrier pulse narrower than one tick)"}


def store_capture(store):
    """(V21-9) the capture as the CHIP stored it, read back from its own store ('B'): bytes 128..511,
    WHOLE records {28[5:0], 29}, the starting levels at byte 39 -> [(t, mask, levels)] as stage 0
    reads it (pit_s0_golden.stored_capture's output shape), or None if it never stopped"""
    sys.path.insert(0, os.path.join(ROOT, "model"))
    import pit_capture_golden as PG               # noqa: E402
    n = ((store[28] & 0x3F) << 8) | store[29]
    if not (store[28] & 0xC0) and not (store[2] & 0x80) and n == 0:
        return None
    recs, _k = PG.decode(bytes(store[PG.CAP_BASE:PG.CAP_BASE + PG.CAP_BYTES]), n)
    out, lv = [], store[PG.SLV_AT]
    for t, mask in recs:
        lv ^= mask
        out.append((t, mask, lv))
    return out


#: ⚠ FOUND 12-14 (the HW-SB4 bench stores of pitw_lb_val_s3 / _sep_out_s2, agent 2): stage 3 writes 8
#: bytes at store 128..135 on EVERY run (src/project.v pe_pit_s12 S3_CAP = 128: 06 00 00 00 00 00 00 00),
#: over the head of the first capture -- its first two raw records and the third record's interval are
#: gone (bytes 136..511 equal the golden encoder's, byte for byte, on all four bench stores). They cannot
#: be rebuilt from the store, so the golden on the stored capture is NOT an exact judge: it agreed with
#: the chip on bin_s0 / sep_in_s2 only because their lost head did not change the result.
S3_HEAD = 8


def selfcheck(store):
    """(V21-9) INFORMATION ONLY, never a pass criterion: the golden on the capture as read back by 'B'
    against the chip's records 40..119. The store's first S3_HEAD capture bytes are stage 3's (above),
    and a wire v2 classes as data has its whole capture area re-used by stage 3's second capture, so
    the comparison is partial by construction. -> ([], detail)"""
    sys.path.insert(0, os.path.join(ROOT, "test"))
    import run_pit_s12 as R12                     # noqa: E402
    # ⚠ MEASURED 12-14 (switchboard, pitw_t1_lb_ws2812_s0 / _dshot300_s0): stage 3 decodes the frames of a
    # wire v2 classes as data (CLOCK / MANCHESTER / NRZ_ASYNC / NRZI) from a SECOND capture written over
    # 128..511 (src/project.v pe_pit's "second capture", ck_wp = CAP_BASE)
    s3 = [w for w in range(8) if (store[REC_AT + REC_BYTES * w] >> 5) in (1, 2, 3, 4)]
    if s3:
        return [], {"selfcheck": "n/a: wire(s) %s hold a v2 data class; stage 3's second capture re-used "
                                 "the capture area" % s3}
    cap = store_capture(store)
    if cap is None:
        return [], {"selfcheck": "n/a: the capture never stopped"}
    try:
        want, _res = R12.expect(cap)
    except ZeroDivisionError:
        return [], {"selfcheck": "n/a: golden undefined (a = 0)"}
    got = bytes(store[REC_AT:REC_AT + 80])
    return [], {"selfcheck": ("agrees" if got == want else "differs (expected: the first 2 records + the 3rd "
                              "interval are stage 3's bytes 128..135)") + " -- information only"}


#: THE GLUE'S START, MEASURED 12-14 (switchboard sim, PITL / PITE): the PIT starts at the PROG fall
#: with uio still showing the load byte (0xFF: the glue's `loading` drops 4 cycles later), so the
#: sniffed wire starts at 1 and falls at PIT cycle LOAD_TAIL_FALL; a LEVEL entry at feed offset k
#: reaches the PIT at cycle k + LB_LAT. Deterministic on the board as in the simulation.
LOAD_TAIL_FALL, LB_LAT = 4, 1


def predict(test, lead=500, sync=2):
    """the expected record from the nominal segments (no simulation). The LOOPBACK's is exact: the
    glue's start (LOAD_TAIL_FALL, LB_LAT) modelled as measured -- the export's `sim_record`, which
    run_bench_core checks against the chip's. The Pico's is a desk check only (its phase is free)."""
    log, lv, lv0 = [], 0, 0
    if test["src"] == "loop":
        t, lv0, sync = float(LB_START), 1 << WIRE, LB_LAT
        log.append((LOAD_TAIL_FALL, 1 << WIRE))
    else:
        t = float(lead)
    for l, c in segs_cycles(test):
        if l != lv:
            if t + sync < budget_cycles(test):
                log.append((int(round(t)) + sync, 1 << WIRE))
            lv = l
        t += c
    rec, res = golden_records(log, lv0, test, budget_cycles(test) + 10)
    return rec, res


def main():
    """desk check: every test's predicted record against its expectation (the golden, no RTL)"""
    bad = 0
    for name, t in TESTS.items():
        try:
            feed_entries(t)                       # the export's own checks (the pattern inside the budget)
        except ValueError as e:
            print("%-24s *** %s" % (name, e))
            bad += 1
            continue
        rec, res = predict(t)
        if rec is None:
            print("%-24s *** %s" % (name, res.get("error")))
            bad += 1
            continue
        store = bytearray(136)
        store[2] = t["s"]
        store[REC_AT:REC_AT + 80] = rec
        p, det = judge(bytes(store), t)
        mf = mustfire(bytes(store), t)
        base = res.get(WIRE, {})
        print("%-27s s=%d span %9.0f cyc budget 2^%d  %-10s %s  stage1-2 %s %s%s"
              % (name, t["s"], span_cycles(t), t["b"], det.get("claim") or "-",
                 "PASS" if not p else "*** " + "; ".join(p), base.get("cls"), base.get("why", "")[:30],
                 "" if not mf else "  *** " + mf[0]))
        bad += bool(p) + bool(mf)
    return 1 if bad else 0


def pico_check():
    """[problem]: the Pico script's steps (fpga/bench/pico/pulse_sweep.py, imported here with rp2 /
    machine absent) generate exactly PICO_STEPS -- the judge's nominal widths are the Pico's"""
    import importlib.util
    path = os.path.join(ROOT, "fpga", "bench", "pico", "pulse_sweep.py")
    spec = importlib.util.spec_from_file_location("pulse_sweep", path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    p = []
    if set(m.STEPS) != set(PICO_STEPS):
        p.append("steps %s != pitw's %s" % (sorted(m.STEPS), sorted(PICO_STEPS)))
    for k in set(m.STEPS) & set(PICO_STEPS):
        if m.STEPS[k]() != PICO_STEPS[k]:
            p.append("step %s: the Pico's segments differ from pitw's" % k)
        try:
            m.words(m.STEPS[k]())
        except ValueError as e:
            p.append("step %s: %s" % (k, e))
    if m.PIO_HZ != PIO_HZ:
        p.append("PIO_HZ %d != %d" % (m.PIO_HZ, PIO_HZ))
    return p


if __name__ == "__main__":
    if "--pico-check" in sys.argv:
        _p = pico_check()
        print("pico-check: %s" % ("; ".join(_p) if _p else "the Pico's %d steps == pitw's" % len(PICO_STEPS)))
        sys.exit(1 if _p else 0)
    sys.exit(main())
