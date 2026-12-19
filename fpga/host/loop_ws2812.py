"""loop_ws2812 -- B26 THE FULL LOOP ON ONE WIRE, WS2812 (docs/HW_VALIDATION_PLAN.md B26; Nathan 12-15).

THE CHAIN (nothing hand-set between the Pico and the stick):
  1 SNIFF   the Pico 2 (fpga/bench/pico/pulse_sweep.py step `b26`) sends WS2812 frames into J11 B20 ->
            uio[3]; the chip runs the SNIFF image of `pitw_t1_pico_b26_s1` (prescale s 1, budget 2^15):
            the v2.1 width class gives a BIN record (T0H / T1H means) and the store holds the capture.
  2 SPEC    THIS FILE, from that run's record ONLY: the widths T0H / T1H from the chip's width record
            (mu_lo16 / mu_hi16), the lows T0L / T1L, the bit period and the reset from the chip's own
            stored capture, and the BITS (hence the pixels and colours) from the same capture.
  3 PROGRAM the spec -> a WS2812 program: bench_progs.Ws2812.variant (the symbol generator's slots
            [a, d, c] with A = [HIGH, D, LOW]: a = T0H, a + d = T1H, a + d + c = the bit period), the
            frame's GRB bytes as its feed, exported by the same path as every bench program
            (fpga/host/bench.py export -> fpga/sim/bench_feed.derive: the push schedule recorded on
            tb_t0).
  4 SPEAK   the chip, loaded with that image (the same bitstream), drives the frame on uo_out[1] ->
            J11 A20 (the pad B14's ws2812 program uses) -> a level shifter -> a WS2812B stick's DIN.
  5 STICK   the LEDs show the Pico's colours; the DSLogic holds the Pico's wire (probe 0, J11 B20) and
            the chip's (probe 1, J11 A20): `capture` judges the chip's bits == the Pico's bits.

WHAT THE SNIFF STORE HOLDS (measured on the B22 hardware store, records/pico_width_2026-12-14_hwsb4/
dma_chained/pitw_t1_pico_ws2812_s1.json, and the RTL / goldens): bytes 40..119 the width records
(wire 3's at 70: BIN = mu_lo16 / mu_hi16 / misses); byte 39 the starting levels; {28[5:0], 29} the WHOLE
capture records; 128..511 the capture itself (model/pit_capture_golden.encode: 16 raw records of 16-bit
interval + 8-bit mask, then k and Rice-coded intervals, each interval in ticks of 2^s cycles).
  * Stage 3 writes 8 bytes over 128..135 on every run (pitw.S3_HEAD): records 0 and 1 and record 2's
    interval are gone. Every record is ONE toggle of uio[3] (the only sniffed wire), so the levels are
    still known; the intervals from record 3 on are the chip's, exactly.
  * A wire v2's stages 1-2 claim as data (MANCHESTER, ...) has its capture area re-used by stage 3's
    second capture: NO bits then. Only a BIN width record on uio[3] is a sniff this file uses.
  * THE CAPACITY: the store fills (TRUNCATED) after ~211 records at s 1 (~13.5 bits a bit-edge, 40 a
    reset): ~100 WS2812 bits, i.e. ~1.4 frames of 3 pixels. A frame counts only if the capture holds
    it WHOLE: a reset, every bit, the next reset (the frame's length is then measured, not assumed).
    With 3 pixels (144 edges a frame) that needs the first visible reset within the capture's first
    ~66 edges: ~44 % of the Pico's (free) phases -- `run --tries N` sniffs again until one does, and
    the record keeps every try. 2 pixels would always fit; 4 would fit ~8 % of the time.

THE WS2812B TABLES (bench_progs.Ws2812.WIN: the V5 datasheet and the older WS2812B one; their RES 280 /
50 us). ⚠ B22's widths -- the Pico's 0.40 / 0.80 / 0.85 / 0.45 us -- are the OLDER table's nominal
values: T0H 400 > V5's 380 and T1L 453 < V5's 580. A both-tables rule would refuse the Pico's own sniff.
So the rule here is PER TABLE: the sniffed widths name the table(s) they are inside (none -> refused),
and the generated program must be inside EVERY table the sniff is inside (the program never leaves the
sender's datasheet). Ws2812 (B14) keeps its both-tables rule.

USAGE (cwd = the worktree):
  python fpga/host/loop_ws2812.py selftest
  python fpga/host/loop_ws2812.py spec <sniff record.json>              the spec from a sniff record
  python fpga/host/loop_ws2812.py run COM6 --prog-log <log> [--tries N] [--dry-run] [--date YYYY-MM-DD]
        1 SNIFF -> 2 SPEC -> 3 PROGRAM (export) -> 4 SPEAK; one folder records/loop_ws2812_<date>[_n]/
        with every try's sniff record, the spec, the generated program, the speak record and loop.json
        (the linking record). Refuses to speak if no sniff passed.
  python fpga/host/loop_ws2812.py capture <loop.json> <capture.dsl>     after DSView saves: the capture
        judge on the speak record (both wires), and the loop record's verdict
Written 12-15 (agent 2's build subagent). NOT YET RUN ON THE BOARD.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _d in (HERE, os.path.join(ROOT, "fpga", "sim"), os.path.join(ROOT, "model"), os.path.join(ROOT, "test")):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import pitw as PW                                # noqa: E402  the store's layout, the width record
import bench_progs as BP                         # noqa: E402  Ws2812 (the program, its tables)

#: the program this file generates, and the sniff config it reads
PROG = "loop_ws2812"
SNIFF = "pitw_t1_pico_b26_s1"
PICO_STEP = "b26"
BOARD_HZ = PW.BOARD_HZ
#: the speak pad: uo_out[1] -> J11 A20 (board pin 1), as B14's ws2812; the Pico's wire J11 B20 (0)
SPEAK_BOARD_PIN, PICO_BOARD_PIN = 1, PW.BOARD_PIN_PICO
#: the WS2812B tables, ns: (lo, hi) per width and the reset (RES, minimum), from bench_progs.Ws2812.WIN
#: (index 0 = WS2812B-V5, 1 = the older WS2812B) and its docstring's RES
TABLES = {name: dict({w: BP.Ws2812.WIN[w][k] for w in ("T0H", "T1H", "T0L", "T1L")}, RES=res)
          for k, (name, res) in enumerate((("WS2812B-V5", 280000), ("WS2812B", 50000)))}
#: the WS2812B tables alone: the data-low / opening bounds below are theirs (unchanged 12-15)
WS_TABLES = dict(TABLES)
#: (12-15) THE BENCH'S STICK IS AN SK6812: Adafruit 1426 "8 NeoPixel Stick with SKC6812" (Nathan's photo).
#: The SK6812 datasheet's table, ns: T0H 0.3 / T1H 0.6 / T0L 0.9 / T1L 0.6 us, each +-150 ns; RES >= 80 us.
#: (The SK6812 RGB 5050 sheet's values; the SKC6812 part's own sheet is not checked here.) A sniff inside
#: it obliges the generated program to stay inside it too (the per-table rule above)
TABLES["SK6812"] = dict(T0H=(150, 450), T1H=(450, 750), T0L=(750, 1050), T1L=(450, 750), RES=80000)
#: a low this long ends a frame (the older table's RES: the shortest reset any WS2812B latches on)
RESET_NS_MIN = 50000
#: records 0..2 of a stored capture carry stage 3's bytes (pitw.S3_HEAD = 8 bytes = 2 raw records + an
#: interval): the first interval the chip's own
FIRST_GOOD = 3
#: the capture's highs against the chip's own width record: within this many ticks (1 for the
#: quantisation, + the record's 1/16 rounding)
MEAN_TOL_TICKS = 1.0 + 1.0 / 16
#: the longest DATA low either table allows (T0L / T1L hi), ns: every stored low must be at most this
#: (+ DATA_LOW_SLACK_NS: the sampling's +-1 cycle and the pad's skew) or a reset (>= RESET_NS_MIN)
DATA_LOW_MAX_NS = max(tb[w][1] for tb in WS_TABLES.values() for w in ("T0L", "T1L"))
DATA_LOW_SLACK_NS = 100
#: THE OPENING (12-15, measured on the B22 hardware store): a capture that starts inside a reset has the
#: reset's remainder in interval 1 and the first bit's high in interval 2 -- both under stage 3's bytes.
#: The 4-bit k the RTL stored after record 15 is a function of the MEAN of the first 16 raw intervals
#: (model/pit_capture_golden.k_of), so with intervals 3..15 stored it bounds interval 1 from below. When
#: that bound is over OPEN_GAP_NS (twice the longest data low) and every stored low is a data low or a
#: reset, interval 1 was a reset: the frame opens at bit 0, whose value its stored LOW tells (T0L / T1L).
OPEN_GAP_NS = 2 * DATA_LOW_MAX_NS


def _sha(b):
    return hashlib.sha256(b).hexdigest()


def ns_of(cycles):
    return cycles * 1e9 / BOARD_HZ


# ============================================================================== 2 SPEC (the store)
def stored_segments(store):
    """the chip's stored capture of uio[3] -> (segments [(level, ticks)], info, intervals). Interval i
    (from record i - 1 to record i) is the level between them; segments = intervals FIRST_GOOD..
    (pitw.S3_HEAD). Every record from FIRST_GOOD - 1 on must toggle uio[3] alone (a one-wire SNIFF:
    records 0 and 1 are under stage 3's bytes, but each was one toggle too), else ValueError."""
    import pit_capture_golden as PG
    n = ((store[28] & 0x3F) << 8) | store[29]
    recs, k = PG.decode(bytes(store[PG.CAP_BASE:PG.CAP_BASE + PG.CAP_BYTES]), n)
    bad = [i for i, (_t, m) in enumerate(recs) if i >= FIRST_GOOD - 1 and m != 1 << PW.WIRE]
    if bad:
        raise ValueError("capture records %s do not toggle uio[%d] alone (masks %s): not a one-wire sniff"
                         % (bad[:4], PW.WIRE, [recs[i][1] for i in bad[:4]]))
    lv0 = (store[PG.SLV_AT] >> PW.WIRE) & 1
    iv = [None] * min(FIRST_GOOD, len(recs)) + [recs[i][0] - recs[i - 1][0] for i in range(FIRST_GOOD, len(recs))]
    # the level BEFORE record i: lv0 toggled once by each of records 0 .. i-1
    segs = [((lv0 ^ i) & 1, iv[i]) for i in range(FIRST_GOOD, len(recs))]
    info = dict(records=n, decoded=len(recs), k=k if len(recs) > PG.N_RAW else None, start_level=lv0,
                truncated=bool(store[2] & 0x80),
                stop=("overrun" if store[28] & 0x80 else "budget" if store[28] & 0x40 else
                      "full" if store[2] & 0x80 else "?"), first_good=FIRST_GOOD, segments=len(segs))
    return segs, info, iv


def _k_mean_lo(k):
    """the least mean of the first 16 raw intervals for which pit_capture_golden.k_of gives k"""
    import pit_capture_golden as PG
    if k <= 0:
        return 0
    lo, hi = 0, 1 << 20                          # k_of is monotone in the mean
    while lo < hi:
        m = (lo + hi) // 2
        if PG.k_of([m] * 16) >= k:
            hi = m
        else:
            lo = m + 1
    return lo


def opening(iv, info, segs, tick_ns):
    """THE OPENING PROOF (see OPEN_GAP_NS) -> dict: proven (bool), interval 1's lower bound (ticks, us),
    and how. Needs: interval 1 a LOW and interval 2 a HIGH (start level 1, the glue's load byte), k
    stored (>= 17 records), intervals 3..15 stored."""
    import pit_capture_golden as PG
    out = dict(proven=False)
    if info["k"] is None or len(iv) <= PG.N_RAW:
        out["why"] = "fewer than %d records: k is not stored" % (PG.N_RAW + 1)
        return out
    if not segs or segs[0][0] != 0:
        out["why"] = "interval 3 is not a low (start level %d)" % info["start_level"]
        return out
    known = sum(iv[FIRST_GOOD:PG.N_RAW])
    highs = [t for lv, t in segs if lv == 1]
    hmax = max(highs) + 2 if highs else 0     # interval 0 (a high's rest, or the load byte's 4 cycles) and
    lo1 = 16 * _k_mean_lo(info["k"]) - known - 2 * hmax  # interval 2 (bit 0's high): data highs
    out.update(k=info["k"], sum_known_3_15=known, high_bound_ticks=hmax, interval1_min_ticks=lo1,
               interval1_min_us=round(lo1 * tick_ns / 1e3, 3), need_us=OPEN_GAP_NS / 1e3)
    if lo1 * tick_ns >= OPEN_GAP_NS:
        out["proven"] = True
        out["why"] = ("k = %d -> the first 16 intervals sum >= %d ticks; intervals 3..15 hold %d and intervals 0 "
                      "and 2 <= %d each -> interval 1 (a low) >= %d ticks = %.2f us > %.1f us: not a data low"
                      % (info["k"], 16 * _k_mean_lo(info["k"]), known, hmax, lo1, lo1 * tick_ns / 1e3,
                         OPEN_GAP_NS / 1e3))
    else:
        out["why"] = "interval 1 >= %.2f us only (k = %d): not proven over %.1f us" % (
            lo1 * tick_ns / 1e3, info["k"], OPEN_GAP_NS / 1e3)
    return out


def frames_of(segs, split_ticks, reset_ticks, first_bit=None):
    """[(level, ticks)] -> (whole frames, pieces). A piece = the bits between two resets (or a capture
    end): dict(bits, highs, lows, whole, opened, start_seg). `whole` = opened by a reset (or the
    proven opening: `first_bit` = bit 0's value from its low, its high not stored) AND closed by a
    stored reset. A high > split_ticks is a 1."""
    pieces, cur, opened = [], None, False
    if first_bit is not None:
        cur = dict(bits=[first_bit], highs=[None], lows=[], whole=False, opened=True, start_seg=-1)
    for j, (lv, t) in enumerate(segs):
        if lv == 1:
            if cur is None:
                cur = dict(bits=[], highs=[], lows=[], whole=False, opened=opened, start_seg=j)
            cur["bits"].append(1 if t > split_ticks else 0)
            cur["highs"].append(t)
        else:
            if t >= reset_ticks:
                if cur is not None:
                    cur["whole"] = cur["opened"]
                    cur["reset_after"] = t
                    pieces.append(cur)
                    cur = None
                opened = True
            elif cur is not None:
                cur["lows"].append((cur["bits"][-1], t))
            # (a low before the capture's first stored high, not opened: its bit's high is not stored)
    if cur is not None:
        pieces.append(cur)                       # cut by the capture's end: never whole
    return [p for p in pieces if p["whole"]], pieces


def tables_inside(w_ns, res_ns=None):
    """{T0H, T1H, T0L, T1L: ns} (+ the reset) -> [the table names every width is inside], {table: [miss]}"""
    ok, miss = [], {}
    for name, tb in TABLES.items():
        m = ["%s %.0f ns outside %d-%d" % (k, w_ns[k], tb[k][0], tb[k][1])
             for k in ("T0H", "T1H", "T0L", "T1L") if not tb[k][0] <= w_ns[k] <= tb[k][1]]
        if res_ns is not None and res_ns < tb["RES"]:
            m.append("reset %.1f us < %.0f us" % (res_ns / 1e3, tb["RES"] / 1e3))
        if m:
            miss[name] = m
        else:
            ok.append(name)
    return ok, miss


def _mean(x):
    return sum(x) / len(x) if x else None


def spec_from_store(store):
    """THE SPEC from the chip's store ('B' after the sniff run) -> (spec, problems). problems = the
    refusals (spec None when there is one). Uses NOTHING but the store."""
    p = []
    r = PW.parse(store)
    w = r["wires"][PW.WIRE]
    s = r["s"]
    tick = 1 << s
    if w.get("width") != "BIN":
        return None, ["the sniff's record on uio[%d] is %s (record %s), not a BIN width record: no T0H / T1H, and "
                      "(a v2 data class) stage 3 re-used the capture area -- nothing to build from"
                      % (PW.WIRE, PW.claim_of(store), w["raw"])]
    if w["L"] != 1:
        return None, ["the BIN record's carrier level is %d: a WS2812 line's pulses are HIGH" % w["L"]]
    mu0, mu1 = w["mu_lo16"] / 16.0, w["mu_hi16"] / 16.0         # ticks
    try:
        segs, info, iv = stored_segments(store)
    except ValueError as e:
        return None, [str(e)]
    tick_ns = tick * 1e9 / BOARD_HZ
    reset_ticks = RESET_NS_MIN / tick_ns
    split = (mu0 + mu1) / 2.0
    # every stored low: a data low or a reset (the opening proof and the frame boundaries rest on it)
    odd = [t for lv, t in segs if lv == 0 and (DATA_LOW_MAX_NS + DATA_LOW_SLACK_NS) / tick_ns < t < reset_ticks]
    if odd:
        return None, ["stored lows of %s us are neither a data low (<= %.1f us) nor a reset (>= %.0f us): not a "
                      "WS2812 stream" % ([round(t * tick_ns / 1e3, 2) for t in odd[:4]],
                                         DATA_LOW_MAX_NS / 1e3, RESET_NS_MIN / 1e3)]
    # the lows after a 0 and after a 1 (pieces with stored highs), then THE OPENING: bit 0 from its low
    _w, pre = frames_of(segs, split, reset_ticks)
    l0 = [t for q in pre for b, t in q["lows"] if b == 0]
    l1 = [t for q in pre for b, t in q["lows"] if b == 1]
    op = opening(iv, info, segs, tick_ns)
    first_bit = None
    if op["proven"] and l0 and l1 and segs[0][1] < reset_ticks:
        m0, m1 = _mean(l0), _mean(l1)
        if abs(m0 - m1) >= 2:
            first_bit = 0 if abs(segs[0][1] - m0) < abs(segs[0][1] - m1) else 1
            op.update(bit0=first_bit, bit0_low_ticks=segs[0][1], lows_mean_ticks=[round(m0, 3), round(m1, 3)])
        else:
            op.update(proven=False, why="the lows after a 0 and after a 1 are not apart (%.2f / %.2f ticks)" % (m0, m1))
    elif op["proven"]:
        op.update(proven=False, why=op["why"] + "; but interval 3 is %s" % (
            "a reset" if segs[0][1] >= reset_ticks else "unclassifiable (no 0-low / 1-low populations)"))
    whole, pieces = frames_of(segs, split, reset_ticks, first_bit)
    info.update(pieces=[dict(bits=len(q["bits"]), whole=q["whole"], first_segment=q["start_seg"]) for q in pieces],
                opening=op)
    if not whole:
        return None, ["the capture holds no WHOLE frame (opened by a reset, every bit, closed by a stored reset): "
                      "pieces of %s bits (%d records, the store %s; opening: %s) -- the Pico's phase; sniff again"
                      % ([len(q["bits"]) for q in pieces], info["records"], info["stop"], op["why"])]
    frame = whole[0]["bits"]
    for q in whole[1:]:
        if q["bits"] != frame:
            p.append("two whole frames differ (%d / %d bits): the sender's frames are not one pattern"
                     % (len(frame), len(q["bits"])))
    # the cut pieces must agree with the whole frame (the Pico repeats it): a tail before the first reset,
    # a head after the last
    for q in pieces:
        if q["whole"] or not q["bits"]:
            continue
        b = q["bits"]
        if q["opened"] and b != frame[:len(b)]:
            p.append("the piece after the last reset (%d bits) is not the frame's head" % len(b))
        if not q["opened"] and b != frame[len(frame) - len(b):]:
            p.append("the piece before the first reset (%d bits) is not the frame's tail" % len(b))
    if len(frame) % 24:
        p.append("the frame has %d bits: not whole pixels (24 bits a pixel)" % len(frame))
    # THE WIDTHS: T0H / T1H from the chip's width record; the lows, the bit period and the reset from the capture
    hi0 = [t for q in pieces for b, t in zip(q["bits"], q["highs"]) if b == 0 and t is not None]
    hi1 = [t for q in pieces for b, t in zip(q["bits"], q["highs"]) if b == 1 and t is not None]
    lo0 = [t for q in pieces for b, t in q["lows"] if b == 0]
    lo1 = [t for q in pieces for b, t in q["lows"] if b == 1]
    resets = [q["reset_after"] for q in pieces if "reset_after" in q]
    if not (hi0 and hi1 and lo0 and lo1):
        p.append("the capture lacks a population (0-highs %d, 1-highs %d, 0-lows %d, 1-lows %d)"
                 % (len(hi0), len(hi1), len(lo0), len(lo1)))
        return None, p
    cap_mu0, cap_mu1 = _mean(hi0), _mean(hi1)
    for name, rec_v, cap_v in (("T0H", mu0, cap_mu0), ("T1H", mu1, cap_mu1)):
        if abs(rec_v - cap_v) > MEAN_TOL_TICKS:
            p.append("%s: the width record says %.3f ticks, the stored capture's highs %.3f (> %.3f apart)"
                     % (name, rec_v, cap_v, MEAN_TOL_TICKS))
    per = [h + l for q in pieces for h, (_b, l) in zip(q["highs"], q["lows"]) if h is not None]
    cyc = lambda t: t * tick
    w_cyc = dict(T0H=cyc(mu0), T1H=cyc(mu1), T0L=cyc(_mean(lo0)), T1L=cyc(_mean(lo1)))
    period = cyc(_mean(per))
    reset = cyc(min(resets))
    w_ns = {k: round(ns_of(v), 1) for k, v in w_cyc.items()}
    tabs, miss = tables_inside(w_ns, ns_of(reset))
    if not tabs:
        p.append("the sniffed widths are outside EVERY table (WS2812B-V5, WS2812B, SK6812): %s"
                 % "; ".join("%s: %s" % (k, ", ".join(v)) for k, v in miss.items()))
    pix = [frame[24 * i:24 * i + 24] for i in range(len(frame) // 24)]
    byte = lambda bb: sum(b << (7 - i) for i, b in enumerate(bb))
    grb = [[byte(px[0:8]), byte(px[8:16]), byte(px[16:24])] for px in pix]
    spec = dict(
        s=s, tick_cycles=tick,
        record=dict(raw=w["raw"], mu_lo16=w["mu_lo16"], mu_hi16=w["mu_hi16"], misses=w["misses"],
                    T0H_ticks=mu0, T1H_ticks=mu1),
        capture=dict(info, split_ticks=split, reset_min_ticks=round(reset_ticks, 1),
                     highs0_mean=round(cap_mu0, 3), highs1_mean=round(cap_mu1, 3), n_bits=len(hi0) + len(hi1),
                     lows0_mean=round(_mean(lo0), 3), lows1_mean=round(_mean(lo1), 3),
                     resets_ticks=resets, whole_frames=len(whole)),
        widths_cycles={k: round(v, 3) for k, v in w_cyc.items()}, widths_ns=w_ns,
        period_cycles=round(period, 3), period_ns=round(ns_of(period), 1),
        reset_cycles=reset, reset_us=round(ns_of(reset) / 1e3, 2),
        tables=tabs, tables_missed=miss,
        bits="".join(map(str, frame)), n_bits=len(frame), pixels=len(pix),
        grb=["%02X%02X%02X" % tuple(c) for c in grb],
        colours=[dict(r=c[1], g=c[0], b=c[2]) for c in grb])
    return (None if p else spec), p


# ============================================================================== 3 PROGRAM
def program_from_spec(spec):
    """the spec -> (program dict, problems): the symbol generator's slots [a, d, c] (a = T0H, a + d =
    T1H, a + d + c = the bit period, each 1..63 cycles), the colours (r, g, b), the latch (the sniffed
    reset), the generated widths and the tables they are inside (must include every table the sniff is in)"""
    p = []
    w = spec["widths_cycles"]
    a = int(round(w["T0H"]))
    d = int(round(w["T1H"])) - a
    c = int(round(spec["period_cycles"])) - a - d
    for name, v in (("a (T0H)", a), ("d (T1H - T0H)", d), ("c (period - T1H)", c)):
        if not 1 <= v <= 63:
            p.append("slot %s = %d cycles: outside the symbol generator's 1..63" % (name, v))
    gen_cyc = dict(T0H=a, T1H=a + d, T0L=d + c, T1L=c)
    gen_ns = {k: round(ns_of(v), 1) for k, v in gen_cyc.items()}
    latch = int(round(spec["reset_cycles"]))
    tabs, miss = tables_inside(gen_ns, ns_of(latch))
    lost = [t for t in spec["tables"] if t not in tabs]
    if not spec["tables"]:
        p.append("the sniff is inside no WS2812B table")
    if lost:
        p.append("the generated widths leave the sniff's table(s) %s: %s"
                 % (lost, "; ".join("%s: %s" % (t, ", ".join(miss[t])) for t in lost)))
    prog = dict(slots=[a, d, c], bit_cycles=a + d + c, latch_cycles=latch,
                colours=[[x["r"], x["g"], x["b"]] for x in spec["colours"]], pixels=spec["pixels"],
                widths_cycles=gen_cyc, widths_ns=gen_ns, tables=tabs, tables_missed=miss,
                bits=spec["bits"])
    return (None if p else prog), p


def ws2812_class(prog):
    """the generated program as a bench_progs.Ws2812 variant (the B14 program with these numbers)"""
    return BP.Ws2812.variant("LoopWs2812", prog["slots"], prog["colours"], prog["latch_cycles"],
                             "bench_%s.hex" % PROG)


def export(spec, prog, out_root, source):
    """3 PROGRAM: the variant registered with fpga/sim/bench_feed and exported by `fpga/host/bench.py
    export`'s own code (derive -> the push schedule recorded on tb_t0, iverilog, ~10 s) into
    out_root/loop_ws2812/{image.hex, feed.hex, config.json}; the config gains `b26` (the spec, the
    program, its source). -> (config path, {image_sha256, feed_sha256, config_sha256}) -- the image /
    feed hashes as `bench.py run` computes them, so the speak record links by value."""
    import bench_feed as BF
    import bench as B
    BF.register(PROG, BF.ws2812_entry(ws2812_class(prog)))
    if B.cmd_export(argparse.Namespace(prog=PROG, out=out_root)):
        raise RuntimeError("the export of %s failed (schedule problems: see above)" % PROG)
    cfgp = os.path.join(out_root, PROG, "config.json")
    with open(cfgp, encoding="utf-8") as fh:
        cfg = json.load(fh)
    cfg["b26"] = dict(
        what="B26 THE FULL LOOP: this program was GENERATED by fpga/host/loop_ws2812.py from a sniff's record "
             "alone (the chip's width record + its stored capture); nothing in it is hand-set",
        source=source, spec=spec, program=prog, tables=spec["tables"], program_tables=prog["tables"],
        speak_board_pin=SPEAK_BOARD_PIN, pico_board_pin=PICO_BOARD_PIN,
        probes="capture: probe 0 = J11 B20 (the Pico's wire), probe 1 = J11 A20 (the chip's wire)")
    cfg["note"] = ("a GENERATED WS2812 program (B26, fpga/host/loop_ws2812.py), exported by fpga/host/bench.py's "
                   "export path; judged on the pins by `loop_ws2812.py capture` (capture_judge spec loop_ws2812)")
    with open(cfgp, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(cfg, fh, indent=2)
        fh.write("\n")
    _c, img, feed, _t = B.load_config(cfgp)
    return cfgp, dict(image_sha256=_sha(img), feed_sha256=_sha(feed), config_sha256=B.sha256_text(cfgp))


# ============================================================================== 5 THE SPEAK JUDGE (the wires)
def runs_of(edges, l0, lo, hi):
    """a wire's edges (sample indices, ascending) and its level before the first -> [(level, start, end)]
    covering [lo, hi]"""
    import bisect
    e = [int(x) for x in edges]
    k = bisect.bisect_right(e, lo)
    lv = (l0 + k) & 1                            # the level at lo
    out, t = [], lo
    for x in e[k:]:
        if x >= hi:
            break
        out.append((lv, t, x))
        lv ^= 1
        t = x
    out.append((lv, t, hi))
    return out


def _inside(w, ns, tables):
    return bool(tables) and all(TABLES[t][w][0] <= ns <= TABLES[t][w][1] for t in tables)


def wire_frames(runs, sr, tables):
    """WS2812 frames on one wire, split at lows >= RESET_NS_MIN -> [dict(bits, bad, opened, closed,
    reset_ns, t_us, highs_ns, lows_ns)]: a high inside every table's T0H window is a 0, T1H a 1, else
    None (in `bad`); a low inside a frame must be in T0L (after a 0) / T1L (after a 1). `opened` /
    `closed` = a reset (or a low reaching the window's end that is that long) before / after it."""
    ns = lambda a, b: (b - a) * 1e9 / sr
    frames, cur, opened = [], None, False
    for j, (lv, a, b) in enumerate(runs):
        d = ns(a, b)
        if lv == 1:
            if cur is None:
                cur = dict(bits=[], bad=[], opened=opened, closed=False, t_us=round(a / sr * 1e6, 3),
                           highs_ns=[], lows_ns=[])
            if j == 0:
                cur["opened"] = False             # a high at the window's start: its rise is not in it
            bit = 0 if _inside("T0H", d, tables) else 1 if _inside("T1H", d, tables) else None
            if bit is None:
                cur["bad"].append("bit %d: a high of %.0f ns is neither T0H nor T1H of %s" % (len(cur["bits"]), d, tables))
            cur["bits"].append(bit)
            cur["highs_ns"].append(round(d, 1))
        else:
            if d >= RESET_NS_MIN:
                if cur is not None:
                    cur.update(closed=True, reset_ns=round(d, 1))
                    frames.append(cur)
                    cur = None
                opened = True
            elif cur is not None:
                if j == len(runs) - 1:
                    cur["closed"] = False        # the window ends inside a data low
                    continue
                last = cur["bits"][-1]
                w = "T0L" if last == 0 else "T1L" if last == 1 else None
                if w and not _inside(w, d, tables):
                    cur["bad"].append("bit %d: %s %.0f ns outside %s" % (len(cur["bits"]) - 1, w, d, tables))
                cur["lows_ns"].append(round(d, 1))
            else:
                opened = False                     # a short low before any high: not a reset
    if cur is not None:
        frames.append(cur)
    return frames


def _grb(bits):
    if None in bits or len(bits) % 24:
        return None
    return ["%06X" % int("".join(map(str, bits[24 * i:24 * i + 24])), 2) for i in range(len(bits) // 24)]


def speak_judge(pico_runs, chip_runs, sr, tables, spec_bits=None, spec_reset_tables=True):
    """THE SPEAK JUDGE on the two wires (a DSLogic capture on the bench, the switchboard's dump in the
    simulation): the Pico's whole frames (all one pattern) and the chip's frame(s) -> (problems, details).
    PASS: the chip's every whole frame == the Pico's frame, bit for bit; every chip high / low inside
    every table in `tables` (the SNIFF's, 12-16), its latch >= their RES; (with spec_bits) the Pico's frame ==
    the spec's bits (the sniff decoded the Pico right) -- so the chip spoke the bits the Pico sent."""
    p = []
    pf = wire_frames(pico_runs, sr, tables)
    cf = wire_frames(chip_runs, sr, tables)
    pw = [f for f in pf if f["opened"] and f["closed"]]
    det = dict(tables=tables, pico_frames=len(pf), pico_whole=len(pw), chip_frames=len(cf))
    # the chip's pre-frame high: uo_out idles HIGH after the load (the program then drives it low for the
    # pre-frame reset) -- one high outside every window, then a reset: skipped, recorded
    if cf and len(cf[0]["bits"]) == 1 and cf[0]["bits"][0] is None and cf[0]["closed"]:
        det["chip_pre_high_ns"] = cf[0]["highs_ns"][0]
        cf = cf[1:]
    if not pw:
        p.append("the Pico's wire holds no whole frame (a reset, the bits, a reset): %d pieces" % len(pf))
        return p, det
    ref = pw[0]["bits"]
    det["pico_bits"] = len(ref)
    det["pico_grb"] = _grb(ref)
    for f in pw:
        if f["bad"]:
            p.append("the Pico's frame at %.1f us: %s" % (f["t_us"], f["bad"][0]))
        if f["bits"] != ref:
            p.append("the Pico's frames differ (at %.1f us): not one pattern" % f["t_us"])
    if spec_bits is not None:
        sb = [int(c) for c in spec_bits]
        det["spec_grb"] = _grb(sb)
        if ref != sb:
            p.append("the Pico's frame on the wire (%s) != the spec's bits from the sniff (%s)" % (det["pico_grb"], det["spec_grb"]))
    cw = [f for f in cf if f["closed"]]
    det["chip_whole"] = len(cw)
    if not cw:
        p.append("the chip's wire holds no frame closed by a reset (%d pieces)" % len(cf))
    for f in cw:
        g = _grb(f["bits"])
        det.setdefault("chip_grb", g)
        if f["bad"]:
            p.append("the chip's frame at %.1f us: %s" % (f["t_us"], "; ".join(f["bad"][:3])))
        if f["bits"] != ref:
            k = next((i for i, (x, y) in enumerate(zip(f["bits"], ref)) if x != y), min(len(f["bits"]), len(ref)))
            p.append("the chip's frame at %.1f us: bit %d is %s, the Pico's is %s (%d bits, the Pico's %d): the chip "
                     "did NOT speak the bits the Pico sent" % (f["t_us"], k, f["bits"][k] if k < len(f["bits"]) else None,
                                                               ref[k] if k < len(ref) else None, len(f["bits"]), len(ref)))
        res_min = max(TABLES[t]["RES"] for t in tables) if tables else RESET_NS_MIN
        if spec_reset_tables and f.get("reset_ns", 0) < res_min:
            p.append("the chip's latch %.1f us < %.0f us (the tables' RES)" % (f.get("reset_ns", 0) / 1e3, res_min / 1e3))
        det.setdefault("chip_latch_us", round(f.get("reset_ns", 0) / 1e3, 2))
    mean = lambda x: round(sum(x) / len(x), 1) if x else None
    for name, fr in (("pico", pw[:1]), ("chip", cw[:1])):
        for f in fr:
            det[name + "_widths_ns"] = dict(
                T0H=mean([h for b, h in zip(f["bits"], f["highs_ns"]) if b == 0]),
                T1H=mean([h for b, h in zip(f["bits"], f["highs_ns"]) if b == 1]),
                T0L=mean([l for b, l in zip(f["bits"], f["lows_ns"]) if b == 0]),
                T1L=mean([l for b, l in zip(f["bits"], f["lows_ns"]) if b == 1]))
    return p, det


def capture_edges_judge(sr, ed, a0, b0, n, cfg):
    """capture_judge's EDGE_SPECS entry for `loop_ws2812`: ed {board pin: (edges, first level)} -- J11 B20
    (the Pico's wire) and J11 A20 (the chip's) -- the burst [a0, b0] (+ 1 ms after, for the chip's latch)"""
    b26 = cfg.get("b26") or {}
    # (12-16, Nathan) THE SNIFF'S TABLE(S): the loop's rule is "the program stays inside the table(s) the
    # sniff is in". A table the generated widths fall inside only by accident (V5 by 3 ns on 12-16:
    # T1L 583.3 designed, 578.8 measured -- the bench's lows read ~15 ns short) is not a claim the loop makes
    tables = (b26.get("spec") or {}).get("tables") or b26.get("tables") or list(TABLES)
    need = [pin for pin in (PICO_BOARD_PIN, SPEAK_BOARD_PIN) if pin not in ed]
    if need:
        return ["board pin(s) %s have no probe: B26 needs probe 0 on J11 B20 (the Pico) and probe 1 on J11 A20 "
                "(the chip)" % need], {}
    lo, hi = max(0, a0 - int(sr * 1e-3)), min(n, b0 + int(sr * 1e-3))
    runs = {pin: runs_of(ed[pin][0], ed[pin][1], lo, hi) for pin in (PICO_BOARD_PIN, SPEAK_BOARD_PIN)}
    return speak_judge(runs[PICO_BOARD_PIN], runs[SPEAK_BOARD_PIN], sr, tables,
                       (b26.get("spec") or {}).get("bits"))


def dump_runs(dump, pin, sr=None):
    """the switchboard simulation's dump (one byte a cycle, bit i = board pin i) -> one pin's runs"""
    with open(dump, "rb") as fh:
        raw = fh.read()
    a = [(x >> pin) & 1 for x in raw]
    e = [i for i in range(1, len(a)) if a[i] != a[i - 1]]
    return runs_of(e, a[0] if a else 0, 0, len(a))


# ============================================================================== THE ORCHESTRATOR (filming)
RECORDS = os.path.join(ROOT, "fpga", "bench", "switchboard", "records")
PROGS = os.path.join(ROOT, "fpga", "bench", "switchboard", "progs")
SNIFF_CFG = os.path.join(PROGS, SNIFF, "config.json")
#: (12-16, Nathan) stage 0 GO DARK: bench_progs.Ws2812Dark, every pixel 000000 -- the stick starts dark
DARK_CFG = os.path.join(PROGS, "ws2812_dark", "config.json")
#: the reference program (generated from the switchboard simulation's sniff by fpga/sim/run_loop_ws2812.py):
#: the B26 wiring sheet's config, and --dry-run's default sniff record
REF_DIR = os.path.join(PROGS, PROG)
REF_SNIFF = os.path.join(REF_DIR, "sim_sniff.json")


def banner(text, sub=None):
    bar = "=" * 78
    print("\n" + bar + "\n  " + text + ("\n  " + sub if sub else "") + "\n" + bar, flush=True)


def rel(path):
    try:
        r = os.path.relpath(os.path.abspath(path), ROOT)
    except ValueError:
        return os.path.basename(path)
    return os.path.basename(path) if r.startswith("..") else r.replace(os.sep, "/")


def file_sha(path):
    with open(path, "rb") as fh:
        return _sha(fh.read())


def colour_words(spec):
    """the pixels as words for the terminal and the camera: '1 RED (G 00 R 3C B 00)' ..."""
    out = []
    for i, c in enumerate(spec["colours"]):
        r, g, b = c["r"], c["g"], c["b"]
        m = max(r, g, b) or 1
        name = {(1, 0, 0): "RED", (0, 1, 0): "GREEN", (0, 0, 1): "BLUE", (1, 1, 0): "YELLOW", (0, 1, 1): "CYAN",
                (1, 0, 1): "MAGENTA", (1, 1, 1): "WHITE"}.get(tuple(int(v * 2 >= m) for v in (r, g, b)), "MIXED")
        out.append("%d %s (R %02X G %02X B %02X)" % (i + 1, name if max(r, g, b) else "OFF", r, g, b))
    return out


def pico_frame_check(spec):
    """INFORMATION AND A VERDICT ITEM, never an input: the sniffed frame against the b26 step's own list
    (fpga/bench/pico/pulse_sweep.py B26_LEDS) -- the Pico ran the step the sheet names"""
    import tier1 as T1
    want = ["%06X" % w for w in T1.PS.B26_LEDS]
    return dict(want=want, got=spec["grb"], verdict="PASS" if spec["grb"] == want else "FAIL")


def _bench_run(port, config, record, a, peer=None):
    import bench as B
    ns = argparse.Namespace(port=port, config=config, loop=False, seconds=None, bit=a.bit, record=record,
                            prog_log=a.prog_log, data=None, build_log=a.build_log, fault=None, peer=peer,
                            dry_run=a.dry_run)
    return B.cmd_run(ns)


def loop_verdict(L):
    """the loop record's verdict: every step PASS; the capture (both wires) PASS, or PENDING-CAPTURE"""
    v = L["verdicts"]
    hard = [k for k in ("sniff", "spec", "program", "speak_run", "image_link", "pico_frame") if v.get(k) != "PASS"]
    hard += [k for k in ("dark",) if k in v and v[k] != "PASS"]       # (12-16) stage 0, when it ran
    if hard:
        return "FAIL" if not L.get("dry_run") else "DRY-RUN"
    return {"PASS": "PASS", "FAIL": "FAIL"}.get(v.get("capture"), "PENDING-CAPTURE")


def write_loop(path, L):
    L["verdict"] = loop_verdict(L)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(L, fh, indent=2)
        fh.write("\n")


def cmd_run(a):
    import bench as B
    import tempfile
    date = a.date or time.strftime("%Y-%m-%d")
    if a.dry_run:
        out = tempfile.mkdtemp(prefix="pe_loop_ws2812_dry_")
    else:
        if not a.prog_log:
            print("*** run: --prog-log is required (only --dry-run runs without it)")
            return 2
        base = os.path.join(RECORDS, "%s_%s" % (PROG, date))
        out, n = base, 1
        while os.path.exists(out):
            n += 1
            out = "%s_%d" % (base, n)
        os.makedirs(out)
    loop_path = os.path.join(out, "loop.json")
    L = dict(test="B26 THE FULL LOOP on one wire, WS2812", program=PROG, when=time.strftime("%Y-%m-%dT%H:%M:%S"),
             port=a.port, dry_run=a.dry_run, folder=rel(out), provenance=B.provenance(),
             chain="0 DARK (ws2812_dark) -> 1 SNIFF (%s) -> 2 SPEC (the sniff record alone) -> 3 PROGRAM (export) -> 4 SPEAK -> 5 the stick "
                   "+ the capture (both wires)" % SNIFF,
             sniff=dict(config=rel(SNIFF_CFG), config_sha256=B.sha256_text(SNIFF_CFG), tries=[]),
             verdicts={})
    banner("B26  THE FULL LOOP ON ONE WIRE  --  WS2812",
           "the Pico sends -> the chip sniffs -> the host builds -> the chip speaks -> the stick shows%s"
           % ("   (DRY RUN: no port)" if a.dry_run else ""))
    print("  Pico: running `pulse_sweep.main('b26', 600)` (GP15 -> 330 ohm -> J11 B20), stall 0 at its end")
    print("  DSView: armed on probe 0 = J11 B20 (the Pico), probe 1 = J11 A20 (the chip)")
    print("  folder: %s" % (out if a.dry_run else rel(out)))
    # ------------------------------------------------------------------ 0 DARK (12-16, Nathan)
    banner("0  DARK    every pixel off",
           "the chip sends 8 pixels of 000000 (ws2812_dark, SK6812 timing): the stick starts dark")
    rpd = os.path.join(out, "dark.json")
    rc = _bench_run(a.port, DARK_CFG, rpd, a)
    L["dark"] = dict(config=rel(DARK_CFG), config_sha256=B.sha256_text(DARK_CFG), record=rel(rpd), rc=rc)
    L["verdicts"]["dark"] = "PASS" if rc == 0 else "FAIL"
    if rc != 0:
        print("  *** the DARK run did not pass (rc %s): the stick may still hold an older frame" % rc)
    # ------------------------------------------------------------------ 1 SNIFF
    spec, rec_used = None, None
    for k in range(1, a.tries + 1):
        banner("1  SNIFF   (try %d of %d)" % (k, a.tries),
               "the chip listens to J11 B20: SNIFF image %s, prescale s 1, budget 2^16" % SNIFF)
        rp = os.path.join(out, "sniff_try%d.json" % k)
        rc = _bench_run(a.port, SNIFF_CFG, rp, a, peer={"step": PICO_STEP})
        t = dict(attempt=k, record=rel(rp))
        if a.dry_run:
            src = a.from_record or REF_SNIFF
            print("  (dry run: the spec is built from %s)" % rel(src))
            rp = src
            t.update(record=rel(src), note="dry run: the sniff record given by --from-record")
        if not os.path.isfile(rp):
            t.update(verdict="FAIL", why="no record written (bench.py exit %s)" % rc)
            L["sniff"]["tries"].append(t)
            continue
        with open(rp, encoding="utf-8") as fh:
            rec = json.load(fh)
        t.update(sha256=file_sha(rp), bench_verdict=rec.get("verdict"),
                 claim=((rec.get("pitw") or {}).get("judge") or {}).get("claim"))
        if rec.get("verdict") not in ("PASS",) and not a.dry_run:
            t.update(verdict="FAIL", why="the sniff run: %s" % "; ".join(rec.get("problems") or ["no pitw result"]))
            L["sniff"]["tries"].append(t)
            if not (rec.get("pitw") or {}).get("store"):
                # the run never reached 'B' (provenance, a refused frame, the port): no new phase changes that
                print("  *** sniff try %d FAILED before the store was read: %s -- stop" % (k, t["why"]))
                break
            print("  *** sniff try %d FAILED: %s -- %s" % (k, t["why"], "sniffing again" if k < a.tries else "no tries left"))
            continue
        store = bytes.fromhex(rec["pitw"]["store"])
        spec, sp = spec_from_store(store)
        if spec is None:
            hard = not any("no WHOLE frame" in x for x in sp)
            t.update(verdict="FAIL", why="the spec refused: %s" % "; ".join(sp))
            L["sniff"]["tries"].append(t)
            print("  *** try %d: %s" % (k, t["why"]))
            if hard:
                print("  *** a refusal no new phase can change: stop")
                break
            print("  -> %s" % ("sniffing again" if k < a.tries else "no tries left"))
            continue
        t.update(verdict="PASS", store_sha256=_sha(store))
        L["sniff"]["tries"].append(t)
        rec_used = rp
        break
    L["verdicts"]["sniff"] = "PASS" if spec else "FAIL"
    if spec is None:
        L["verdicts"]["spec"] = "FAIL"
        write_loop(loop_path, L)
        banner("REFUSED TO SPEAK: no sniff gave a spec (%d tries)" % len(L["sniff"]["tries"]),
               "loop record: %s" % rel(loop_path))
        return 1
    L["sniff"]["used"] = rel(rec_used)
    L["sniff"]["used_sha256"] = file_sha(rec_used)
    # ------------------------------------------------------------------ 2 SPEC
    w = spec["widths_ns"]
    banner("2  SPEC   (from the sniff record alone)",
           "T0H %.0f ns   T1H %.0f ns   T0L %.0f ns   T1L %.0f ns   bit %.0f ns   reset %.1f us"
           % (w["T0H"], w["T1H"], w["T0L"], w["T1L"], spec["period_ns"], spec["reset_us"]))
    print("  T0H / T1H from the chip's width record %s (BIN, s %d); the rest from its stored capture"
          % (spec["record"]["raw"], spec["s"]))
    print("  %d pixels (%d bits) decoded from the chip's own capture:" % (spec["pixels"], spec["n_bits"]))
    for c in colour_words(spec):
        print("      pixel %s" % c)
    print("  WS2812B tables the sniff is inside: %s%s" % (spec["tables"], "" if not spec["tables_missed"] else
          "   (not: %s)" % "; ".join("%s %s" % (t, m) for t, m in spec["tables_missed"].items())))
    print("  opening: %s" % spec["capture"]["opening"]["why"])
    L["spec"] = spec
    L["verdicts"]["spec"] = "PASS"
    pf = pico_frame_check(spec)
    L["pico_frame"] = pf
    L["verdicts"]["pico_frame"] = pf["verdict"]
    print("  the sniffed frame vs the b26 step's own list (a check, never an input): %s" % pf["verdict"])
    # ------------------------------------------------------------------ 3 PROGRAM
    prog, pp = program_from_spec(spec)
    if prog is None:
        L["verdicts"]["program"] = "FAIL"
        L["program"] = dict(problems=pp)
        write_loop(loop_path, L)
        banner("REFUSED TO SPEAK: the program cannot be built", "; ".join(pp))
        return 1
    try:
        cfgp, shas = export(spec, prog, out, dict(sniff_record=rel(rec_used), sniff_sha256=file_sha(rec_used)))
    except (RuntimeError, ValueError) as e:
        L["verdicts"]["program"] = "FAIL"
        L["program"] = dict(problems=[str(e)])
        write_loop(loop_path, L)
        banner("REFUSED TO SPEAK: the export failed", str(e))
        return 1
    L["program"] = dict(prog, config=rel(cfgp), **shas)
    L["verdicts"]["program"] = "PASS"
    gw = prog["widths_ns"]
    banner("3  PROGRAM  built: image sha256 %s...  feed sha256 %s..." % (shas["image_sha256"][:12],
                                                                          shas["feed_sha256"][:12]),
           "slots [a d c] = %s cycles at 60 MHz -> T0H %.1f  T1H %.1f  T0L %.1f  T1L %.1f ns, latch %.1f us"
           % (prog["slots"], gw["T0H"], gw["T1H"], gw["T0L"], gw["T1L"], ns_of(prog["latch_cycles"]) / 1e3))
    print("  inside the WS2812B table(s) %s; the colours ride in the FEED (GRB bytes), the timing in the IMAGE; %s"
          % (prog["tables"], rel(cfgp)))
    # ------------------------------------------------------------------ 4 SPEAK
    banner("4  SPEAK   the chip drives J11 A20 -> the level shifter -> the stick's DIN",
           "the same bitstream, the generated image; one frame, then the latch")
    sp_path = os.path.join(out, "speak.json")
    rc = _bench_run(a.port, cfgp, sp_path, a)
    if a.dry_run:
        L["speak"] = dict(note="dry run: the frames above, no record")
        L["verdicts"]["speak_run"] = "DRY-RUN"
    else:
        with open(sp_path, encoding="utf-8") as fh:
            srec = json.load(fh)
        L["speak"] = dict(record=rel(sp_path), sha256=file_sha(sp_path), verdict=srec.get("verdict"),
                          image_sha256=srec.get("image_sha256"), feed_sha256=srec.get("feed_sha256"),
                          problems=srec.get("problems"))
        L["verdicts"]["speak_run"] = "PASS" if srec.get("verdict") == "PASS" else "FAIL"
        L["verdicts"]["image_link"] = ("PASS" if srec.get("image_sha256") == shas["image_sha256"]
                                       and srec.get("feed_sha256") == shas["feed_sha256"] else "FAIL")
    L["capture"] = dict(status="pending", how="DSView: save the capture into fpga/bench/switchboard/captures/, then "
                        "`python fpga/host/loop_ws2812.py capture %s <capture.dsl>`" % rel(loop_path))
    L["verdicts"]["capture"] = "PENDING"
    write_loop(loop_path, L)
    banner("LOOP  %s" % L["verdict"],
           "sniff %s -> spec %d pixels %s -> program %s... -> speak %s; the capture judge: pending"
           % (L["verdicts"]["sniff"], spec["pixels"], " ".join(spec["grb"]), shas["image_sha256"][:12],
              L["verdicts"]["speak_run"]))
    print("  the stick should show: %s" % ", ".join(colour_words(spec)))
    print("  loop record: %s" % (loop_path if a.dry_run else rel(loop_path)))
    if not a.dry_run:
        print("  next: save the DSView capture, then: python fpga/host/loop_ws2812.py capture %s <capture.dsl>"
              % rel(loop_path))
    return 0 if L["verdict"] in ("PENDING-CAPTURE", "PASS", "DRY-RUN") else 1


def cmd_capture(a):
    """the DSView capture of the run (both wires) -> capture_judge on the speak record, then the loop's verdict"""
    import capture_judge as CJ
    lp = a.loop if os.path.isabs(a.loop) else os.path.join(ROOT, a.loop)
    with open(lp, encoding="utf-8") as fh:
        L = json.load(fh)
    if not L.get("speak", {}).get("record"):
        print("*** capture: the loop record has no speak record (it refused to speak, or a dry run)")
        return 2
    sp = os.path.join(ROOT, L["speak"]["record"])
    cfgp = os.path.join(ROOT, L["program"]["config"])
    with open(cfgp, encoding="utf-8") as fh:
        cfg = json.load(fh)
    with open(sp, encoding="utf-8") as fh:
        srec = json.load(fh)
    cfg["_record"] = srec
    r = CJ.judge_capture(a.capture, cfg, probes=CJ.parse_probes(a.probes))
    CJ.attach(srec, a.capture, r, note="B26: the loop's capture (both wires)")
    CJ.write_json(sp, srec)
    b = (r.get("bursts") or [{}])[0]
    L["capture"] = dict(file=rel(a.capture), sha256=file_sha(a.capture), verdict=r["verdict"],
                        bursts=len(r.get("bursts") or []), first_burst={k: v for k, v in b.items()},
                        speak_record_sha256=file_sha(sp))
    L["verdicts"]["capture"] = r["verdict"]
    write_loop(lp, L)
    banner("5  THE WIRES: %s" % r["verdict"],
           "the Pico's frame %s, the chip's %s" % (b.get("pico_grb"), b.get("chip_grb")))
    for x in b.get("problems") or []:
        print("  *** " + x)
    banner("LOOP  %s" % L["verdict"], "loop record: %s" % rel(lp))
    return 0 if L["verdict"] == "PASS" else 1


def cmd_spec(a):
    with open(a.record, encoding="utf-8") as fh:
        rec = json.load(fh)
    spec, p = spec_from_store(bytes.fromhex(rec["pitw"]["store"]))
    if spec is None:
        print("REFUSED: %s" % "; ".join(p))
        return 1
    prog, pp = program_from_spec(spec)
    print(json.dumps(dict(spec=spec, program=prog, program_problems=pp), indent=2))
    return 0 if prog else 1


# ============================================================================== SELFTEST (desk: no port, no sim)
#: the B22 hardware sniff (HW-SB4, 12-14, chained DMA): REAL CHIP DATA, the B22 ws2812 step's frame
B22_RECORD = os.path.join(RECORDS, "pico_width_2026-12-14_hwsb4", "dma_chained", "pitw_t1_pico_ws2812_s1.json")


def synthetic_store(segs_cyc, start, s=1, b=16, mu_ticks=None, sync=2):
    """the store the chip would hold for the line `segs_cyc` [(level, cycles)] (looped forever) entered
    `start` cycles into the pattern: uio[3] = 1 from the load byte and, if the line is low, falling at
    PIT cycle 4 (pitw.LOAD_TAIL_FALL); every true edge seen on the next cycle + `sync`;
    pit_capture_golden.encode; stage 3's 8 bytes over 128..135 (pitw.S3_HEAD); a BIN width record from
    mu_ticks (T0H, T1H) -- the selftest's stand-in for the chip (the sim arm runs the chip itself)"""
    import pit_capture_golden as PG
    W = 1 << PW.WIRE
    tot = sum(c for _l, c in segs_cyc)
    log, lv, t, first = [], 1, -float(start), True
    end = (1 << b) + 10
    while t < end:
        for l, c in segs_cyc:
            if first:
                if t + c <= PW.LOAD_TAIL_FALL:
                    t += c
                    continue
                first = False
                if l != lv:
                    log.append((PW.LOAD_TAIL_FALL, W))
                    lv = l
                t += c
                continue
            if l != lv:
                log.append((max(int(-(-t // 1)) + sync, log[-1][0] + 1 if log else 0), W))
                lv = l
            t += c
            if t >= end:
                break
    cap, n, _ovf, why = PG.encode(log, 1 << b, end, s)
    st = bytearray(512)
    for k, v in PG.status(n, why, s).items():
        st[k] = v
    st[PG.CAP_BASE:PG.CAP_BASE + PG.CAP_BYTES] = cap
    st[PG.SLV_AT] = W
    st[PG.CAP_BASE:PG.CAP_BASE + PW.S3_HEAD] = bytes([6] + [0] * (PW.S3_HEAD - 1))
    m0, m1 = (int(round(16 * x)) for x in mu_ticks)
    r = PW.REC_AT + PW.REC_BYTES * PW.WIRE
    st[r:r + 10] = bytes([0xC2, 0x80, 0, 0, (m0 >> 8) & 0xFF, m0 & 0xFF, (m1 >> 8) & 0xFF, m1 & 0xFF,
                          ((m0 >> 16) & 7) << 5 | ((m1 >> 16) & 7) << 2, 0])
    return bytes(st), tot


def _pico_segs_cycles(leds, extra_pio=1):
    """the b26-style frame in board cycles, every PIO segment extra_pio longer (the PIO loop's x + 7)"""
    import tier1 as T1
    k = BOARD_HZ / T1.PS.PIO_HZ
    return [(l, (n + extra_pio) * k) for l, n in T1.PS.ws2812_frame(leds, 60, 128, 120, 68, 45_000)]


def _edges_runs(segs_ns, sr, start_ns=0.0, level0=0):
    """[(level, ns)] -> runs [(level, a, b)] in samples at sr"""
    out, t = [], start_ns
    for lv, d in segs_ns:
        a, b = int(round(t * sr / 1e9)), int(round((t + d) * sr / 1e9))
        if out and out[-1][0] == lv:
            out[-1] = (lv, out[-1][1], b)
        else:
            out.append((lv, a, b))
        t += d
    return out


def selftest():
    import tier1 as T1
    p = []
    want26 = ["%06X" % w for w in T1.PS.B26_LEDS]
    # 1. REAL CHIP DATA: the B22 hardware store -> the B22 frame, the older table, the opening proof
    with open(B22_RECORD, encoding="utf-8") as fh:
        st = bytes.fromhex(json.load(fh)["pitw"]["store"])
    spec, sp = spec_from_store(st)
    if spec is None:
        p.append("B22 store: refused %s" % sp)
    else:
        if spec["grb"] != ["%06X" % w for w in T1.PS.WS_LEDS]:
            p.append("B22 store: frame %s, the Pico's ws2812 step sent %s" % (spec["grb"], T1.PS.WS_LEDS))
        if spec["tables"] != ["WS2812B"] or not spec["capture"]["opening"]["proven"]:
            p.append("B22 store: tables %s opening %s" % (spec["tables"], spec["capture"]["opening"]))
        prog, pp = program_from_spec(spec)
        if not prog or prog["slots"] != [24, 24, 28] or prog["tables"] != ["WS2812B"]:
            p.append("B22 store: program %s %s" % (prog and prog["slots"], pp))
    # 2. the b26 frame at chosen phases (the golden encoder as the chip's capture)
    segs = _pico_segs_cycles(T1.PS.B26_LEDS)
    frame = sum(c for _l, c in segs[:-1]) + segs[-1][1] - 45_001 * BOARD_HZ / T1.PS.PIO_HZ
    mu = (61 * BOARD_HZ / T1.PS.PIO_HZ / 2, 121 * BOARD_HZ / T1.PS.PIO_HZ / 2)
    cases = [("inside the reset (the opening proof)", frame + 3000, True),
             ("in the frame's last 20 bits (a reset, then a whole frame)", frame - 20 * 76, True),
             ("at the frame's 3rd bit (no whole frame)", 2 * 76.0 + 10, False)]
    for what, start, ok in cases:
        st, _tot = synthetic_store(segs, start, mu_ticks=mu)
        spec, sp = spec_from_store(st)
        if ok and (spec is None or spec["grb"] != want26):
            p.append("b26 %s: %s" % (what, spec["grb"] if spec else sp))
        if not ok and (spec is not None or not any("no WHOLE frame" in x for x in sp)):
            p.append("b26 %s: not refused (%s)" % (what, spec and spec["grb"]))
    good, _tot = synthetic_store(segs, frame + 3000, mu_ticks=mu)
    # 3. REFUSALS: the width record's T0H moved to 0.10 us (outside EVERY table: V5 >= 220, WS2812B >= 250,
    # SK6812 >= 150 ns; 12-15: 0.20 us is inside SK6812's); a VAL record; a 25-bit frame
    bad = bytearray(good)
    r = PW.REC_AT + PW.REC_BYTES * PW.WIRE
    bad[r + 4:r + 6] = bytes([0, 16 * 3])                    # mu_lo16 = 3 ticks = 100 ns
    spec, sp = spec_from_store(bytes(bad))
    if spec is not None or not any("outside EVERY" in x for x in sp):
        p.append("a T0H of 100 ns was not refused: %s" % sp)
    val = bytearray(good)
    val[r] = 0xC3                                            # kind 1: VAL
    spec, sp = spec_from_store(bytes(val))
    if spec is not None or not any("not a BIN width record" in x for x in sp):
        p.append("a VAL record was not refused: %s" % sp)
    odd = [(l, (n + 1) * BOARD_HZ / T1.PS.PIO_HZ)
           for l, n in T1.PS.ws2812_frame([0x003C00, 0x3C0000], 60, 128, 120, 68, 45_000)]
    odd = odd[:-2] + [(0, odd[-1][1])]                       # 47 bits
    st, _t = synthetic_store(odd, sum(c for _l, c in odd) - 200 * 30, mu_ticks=mu)
    spec, sp = spec_from_store(st)
    if spec is not None or not any("not whole pixels" in x for x in sp):
        p.append("a 47-bit frame was not refused: %s" % (sp or spec["grb"]))
    # 4. the program: leaving the sniff's table, a slot over 63
    s0, _ = spec_from_store(good)
    for what, w, per, want in (("T1L 616.7 ns out of the older table", dict(T0H=24, T1H=48), 85.0, "leave the sniff"),
                               ("a 70-cycle d slot", dict(T0H=24, T1H=94), 120.0, "outside the symbol generator")):
        sx = dict(s0, widths_cycles=dict(s0["widths_cycles"], **w), period_cycles=per)
        prog, pp = program_from_spec(sx)
        if prog is not None or not any(want in x for x in pp):
            p.append("program from a spec with %s: not refused (%s)" % (what, pp))
    # 5. THE SPEAK JUDGE on two wires (100 MS/s): the chip == the Pico; its must-fires
    sr = 100e6
    pk = lambda leds, h0, l0, h1, l1, res: [(l, d) for l, d in T1.PS.ws2812_frame(leds, h0, l0, h1, l1, res)]
    pico = [(0, 100000.0)] + pk(T1.PS.B26_LEDS, 406.7, 860.0, 806.7, 460.0, 300470.0) * 3
    chip_ok = pk(T1.PS.B26_LEDS, 400.0, 866.7, 800.0, 466.7, 300466.7)
    pre = [(0, 50000.0), (1, 2033.0), (0, 300466.7)]
    pr = _edges_runs(pico, sr)
    end = pr[-1][2]

    def chip(seq):
        c = _edges_runs(pre + seq, sr)
        return c[:-1] + [(c[-1][0], c[-1][1], max(c[-1][2], end))] if c[-1][0] == 0 else c
    bits26 = "".join("1" if (w >> k) & 1 else "0" for w in T1.PS.B26_LEDS for k in range(23, -1, -1))
    jp, jd = speak_judge(pr, chip(chip_ok), sr, ["WS2812B"], bits26)
    if jp or jd.get("chip_grb") != want26 or "chip_pre_high_ns" not in jd:
        p.append("speak judge, the chip == the Pico: %s %s" % (jp, jd))
    flip = list(chip_ok)
    _lv, h = flip[10]                                        # bit 5's high: a 0 becomes a 1 (or back)
    flip[10] = (1, 800.0) if h == 400.0 else (1, 400.0)
    flip[11] = (0, 466.7) if h == 400.0 else (0, 866.7)
    for what, seq, want in (("a flipped bit", flip, "did NOT speak"),
                            ("a 600 ns high", chip_ok[:6] + [(1, 600.0)] + chip_ok[7:], "neither T0H nor T1H"),
                            ("no chip frame", [], "no frame closed")):
        jp, _jd = speak_judge(pr, chip(seq), sr, ["WS2812B"], bits26)
        if not any(want in x for x in jp):
            p.append("speak judge must-fire (%s) did not fire: %s" % (what, jp))
    jp, _jd = speak_judge(pr, chip(chip_ok), sr, ["WS2812B"], "0" + bits26[1:] if bits26[0] == "1" else "1" + bits26[1:])
    if not any("!= the spec's bits" in x for x in jp):
        p.append("speak judge: a spec that is not the Pico's frame was not caught: %s" % jp)
    for x in p:
        print("  *** " + x)
    print("LOOP-WS2812 selftest: %s" % ("ok" if not p else "FAILED (%d)" % len(p)))
    return 1 if p else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest")
    s = sub.add_parser("spec")
    s.add_argument("record", help="a sniff record (bench.py run of %s)" % SNIFF)
    r = sub.add_parser("run")
    r.add_argument("port")
    r.add_argument("--prog-log", help="the JTAG programming log (bench.py run's --prog-log); required but --dry-run")
    r.add_argument("--build-log")
    import bench as B
    r.add_argument("--bit", default=B.DEFAULT_BIT)
    r.add_argument("--tries", type=int, default=6,
                   help="sniff runs until one gives a spec (default 6: ~58 %% each, desk study)")
    r.add_argument("--date", help="the record folder's date (default today)")
    r.add_argument("--from-record", help="--dry-run only: the sniff record to build from (default %s)" % rel(REF_SNIFF))
    r.add_argument("--dry-run", action="store_true")
    c = sub.add_parser("capture")
    c.add_argument("loop", help="the run's loop.json")
    c.add_argument("capture", help="the DSView .dsl (in fpga/bench/switchboard/captures/)")
    c.add_argument("--probes", help="probe=board pin, default 0=0,1=1")
    a = ap.parse_args()
    return {"selftest": lambda _a: selftest(), "spec": cmd_spec, "run": cmd_run, "capture": cmd_capture}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
