"""blind -- THE BLIND INFERENCE TEST, the PC side (12-26; NOT YET RUN ON THE BOARD).

The Pico (fpga/bench/pico/blind_src.py) plays a signal it drew at random and tells nobody what it is.
This file finds out from the chip's own listening results, writes the claim down, and only then may
the answer be read and scored. `identify` never sees the answer: it is handed a `sniff` function only.

  sniff(mask, s) -> the chip's 512 store bytes after one SNIFF run (wire mask, prescale s)

THE RULE (fixed here, before any trial that counts):
  1. SWEEP: one capture of all wires at each prescale s = 0..6, then the same again if step 2 is open.
  2. A capture VOTES for a kind only on these exact claims of the chip:
       spi / i2c   the bus line of that kind
       uart        an NRZ_ASYNC wire with a 10-bit frame, idle high (8N1)
       pulse       a PULSE_WIDTH wire (two widths)
     Anything else the chip says (another frame length, a pulse value, a clock alone) is no vote.
     The kind is named when it has >= MIN_VOTES votes and NO other kind has one. Else: UNKNOWN.
  3. A capture with fewer than MIN_RECORDS edges is no signal; a sweep of those is NO SIGNAL, never
     UNKNOWN (12-24: "no claim" tests passed on a dead wire).
  4. A CRC is claimed when two captures give the same one, and no capture gives another.
"""
from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _d in (os.path.join(ROOT, "model"), os.path.join(ROOT, "test"), os.path.join(ROOT, "fpga", "bench", "pico")):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import clock                                     # noqa: E402
import pit_capture_golden as PG                  # noqa: E402
import pit_emit as E                             # noqa: E402

SWEEP = tuple(range(7))
BUDGET_B = 22                                    # 2^22 cycles, 70 ms at 60 MHz
MIN_VOTES, MIN_RECORDS, MORE = 2, 32, 8
LONE = 3                                         # votes that outweigh one single capture's other vote
#: THE START OF EVERY CAPTURE IS NOT THE WIRE (first bench run, 12-26): the chip's inputs are also its load
#: pins, and the board's loader holds them at FF for ~5 cycles past the release. A capture so begins at FF
#: and records a fall on every low wire a moment later: a select with the clock high, for one. So nothing
#: here rests on a capture's start, and the Model starts the same way.
LOADER = (2, 8)                                  # cycles, drawn a run
#: pulse-width protocols by their datasheet windows, ns: (short lo, hi, long lo, hi). None overlap.
PULSES = {"WS2812 / SK6812": (150, 450, 580, 950), "DShot600": (560, 690, 1120, 1380),
          "DShot300": (1120, 1380, 2250, 2750), "DShot150": (2250, 2750, 4500, 5500)}
HZ = clock.hz()


class Listen:
    """one run's captures, with what each one claims"""

    def __init__(self, sniff):
        self.sniff, self.caps = sniff, []

    def take(self, s, mask=0):
        st = bytes(self.sniff(mask, s))
        c = dict(s=s, mask=mask, store=st, n=(st[28] & 0x3F) << 8 | st[29], cl=E.claims(st, HZ))
        c["vote"] = vote(c["cl"]) if c["n"] >= MIN_RECORDS else None
        if mask == 0:
            self.caps.append(c)
        return c


def vote(cl):
    """-> (kind, wire) or None"""
    if cl["bus"]:
        return cl["bus"]["kind"], cl["bus"]["wire"]
    for w, v in sorted(cl["wires"].items()):
        if v["cls"] == "NRZ_ASYNC" and v["fb"] == 10 and v["idle"] == 1:
            return "uart", w
    for w, v in sorted(cl["pw"].items()):
        if v["kind"] == "BIN":
            return "pulse", w
    return None


def agreed(items):
    """the one value given twice or more with no other value given; None otherwise"""
    if len(items) >= 2 and all(x == items[0] for x in items):
        return items[0]
    return None


def crc_key(c):
    return (c["width"], c["poly"], c["reflected"])


def identify(sniff):
    """-> the claim: {"kind": ..., "why": ..., and the kind's fields}"""
    L = Listen(sniff)
    votes = {}
    for _pass in range(3):
        for s in SWEEP:
            L.take(s)
        votes = {}
        for c in L.caps:
            if c["vote"]:
                votes.setdefault(c["vote"], []).append(c)
        if len(votes) == 1 and len(list(votes.values())[0]) >= MIN_VOTES or not votes and _pass:
            break
    tally = {"%s on uio%d" % k: len(v) for k, v in votes.items()}
    if all(c["n"] < MIN_RECORDS for c in L.caps):
        return dict(kind="NO SIGNAL", why="no capture held %d edges" % MIN_RECORDS, votes=tally, captures=len(L.caps))
    if len(votes) == 2:                          # one capture against LONE or more: a cut start, dropped
        few, most = sorted(votes, key=lambda k: len(votes[k]))
        if len(votes[few]) == 1 and len(votes[most]) >= LONE:
            del votes[few]
    if len(votes) != 1 or len(list(votes.values())[0]) < MIN_VOTES:
        return dict(kind="UNKNOWN", votes=tally, captures=len(L.caps),
                    why="no kind had %d votes" % MIN_VOTES if len(votes) < 2 else "the votes disagree")
    (kind, w), good = list(votes.items())[0]
    out = dict(kind=kind, wire=w, votes=tally, why="%d agreeing captures" % len(good))
    good.sort(key=lambda c: c["s"])
    if kind == "pulse":
        pulses(L, w, good, out)
    else:
        if kind == "uart":
            out["bit_cycles"] = bit_time(L, w, good)
        else:
            bus(L, w, good, out)
        crc(L, (kind, w), good, out)
    out["captures"] = len(L.caps)
    return out


def bit_time(L, w, good):
    """a UART's bit in cycles: the finest capture's that a second capture gives within half a percent (one cut
    start can shift a single capture's by more than 1 %); None if no two agree"""
    pool, extra = list(good), 0
    while True:
        v = [c["cl"]["wires"][w]["p16"] / 16.0 for c in pool]
        for i, x in enumerate(v):
            if any(abs(x - y) * 200 <= x for j, y in enumerate(v) if j != i):
                return x
        if extra >= MORE:
            return None
        c = L.take(good[extra % len(good)]["s"])
        extra += 1
        if c["vote"] == ("uart", w):
            pool.append(c)


def bus(L, w, good, out):
    """the clock wire, SPI's mode and select, and the clock rate from one more capture of the clock alone"""
    cl = good[0]["cl"]
    ck = cl["roles"][w]["of"]
    out["clock"] = ck
    if out["kind"] == "spi":
        out["cs"] = next((x for x, v in sorted(cl["roles"].items()) if v["role"] == "FRAME" and v["of"] == ck), None)
        out["mode"] = None
        edge = agreed([c["cl"]["bus"]["edge"] for c in good])
        out["cs_active"] = agreed([c["cl"]["bus"]["cs"] for c in good])
    # the clock alone: its stored intervals are the half periods (and the gaps). The mean of those
    # within an eighth of the median
    c = L.take(0, 1 << ck)
    iv = sorted(n for _lv, n in intervals(c, ck))
    mid = iv[len(iv) // 2] if iv else 0
    near_mid = [n for n in iv if abs(n - mid) <= mid // 8 + 1]
    out["half_cycles"] = sum(near_mid) / float(len(near_mid)) if len(near_mid) >= 16 else None
    if out["kind"] == "spi" and edge:
        # CPOL is the clock's level in the gaps between frames, from two captures of the clock alone (the
        # chip's own CPOL counts the capture's false start as one more select)
        rest = [set(lv for lv, n in intervals(x, ck) if n > 4 * mid) for x in (c, L.take(0, 1 << ck)) if mid]
        if len(rest) == 2 and rest[0] == rest[1] and len(rest[0]) == 1:
            out["mode"] = E.SPI_MODE[(rest[0].pop(), 1 if edge == "rise" else 0)]


def crc(L, want, good, out):
    """the CRC two captures agree on; init and xorout from the captures that solved them"""
    seen, extra = [c["cl"]["crc"] for c in good if c["cl"]["crc"]], 0
    ss = [c["s"] for c in good]
    while extra < MORE and not (agreed([crc_key(c) for c in seen]) and any(c["init"] is not None for c in seen)):
        c = L.take(ss[extra % len(ss)])
        if c["vote"] == want and c["cl"]["crc"]:
            seen.append(c["cl"]["crc"])
        extra += 1
    k = agreed([crc_key(c) for c in seen])
    if k is None:
        out["crc"] = None
        out["crc_why"] = "no capture gave one" if not seen else "%d captures, not agreed" % len(seen)
        return
    full = [c for c in seen if c["init"] is not None]
    out["crc"] = dict(width=k[0], poly=k[1], reflected=k[2], init=full[0]["init"] if full else None,
                      xorout=full[0]["xorout"] if full else None, name=full[0]["source"] if full else None)
    out["frame"] = seen[0]["frame"]


# ---- pulse width: the two widths, the protocol they fit, and the data in the stored capture --------
def intervals(cap, w):
    """[(level, ticks)] of the one active wire from the stored capture. Store bytes 128..135 (the first
    records) are stage 3's when it runs: the first four records are dropped, the levels follow from the
    count (every record is one toggle of wire w)."""
    st = cap["store"]
    recs, _k = PG.decode(st[PG.CAP_BASE:PG.CAP_BASE + PG.CAP_BYTES], cap["n"])
    lv = st[PG.SLV_AT] >> w & 1
    out = []
    for i, (t, m) in enumerate(recs):
        if i >= 4:
            if m != 1 << w:
                return []
            out.append((lv, t - recs[i - 1][0]))
        lv ^= 1
    return out


def frames_of(iv, level, cut, gap):
    """the whole frames in a capture: bits by `cut`, a frame ends at an off-time of `gap` ticks or more;
    the first and the last (cut by the capture) are dropped"""
    fr, cur, seen_gap = [], [], False
    for lv, n in iv:
        if lv == level:
            cur.append(1 if n > cut else 0)
        elif n >= gap:
            if seen_gap and cur:
                fr.append(cur)
            cur, seen_gap = [], True
    return fr


def pulses(L, w, good, out):
    v = good[0]["cl"]["pw"][w]
    lo, hi = v["lo16"] / 16.0, v["hi16"] / 16.0
    ns = 1e9 / HZ
    out.update(level=v["level"], short_cycles=lo, long_cycles=hi, protocol=None, frames=[])
    # the widths may be on the IDLE level (the other level's two widths too close for the chip's rule):
    # a true claim, but not the pulses a protocol's table names
    # from here on the wire alone: the false start then adds a record only if THIS wire was low, so the
    # levels that follow from the count are the wire's
    good = [L.take(c["s"], 1 << w) for c in good]
    iv = intervals(good[0], w)
    if not iv or max(iv, key=lambda x: x[1])[0] == v["level"]:
        out["why"] += "; the widths are on the idle level"
        return
    for name, (a, b, c, d) in PULSES.items():
        if a <= lo * ns <= b and c <= hi * ns <= d:
            out["protocol"] = name
    found, extra, pool = [], 0, list(good)
    while True:
        for c in pool:
            sc = 1 << c["s"]
            iv = intervals(c, w)
            off = sorted(n for lv, n in iv if lv != v["level"])
            if not off:
                continue
            for f in frames_of(iv, v["level"], (lo + hi) / 2 / sc, 4 * off[len(off) // 2]):
                found.append(f)
            on = [n * sc for lv, n in iv if lv == v["level"]]
            if "bit_cycles" not in out and on:
                tot = [(iv[i][1] + iv[i + 1][1]) * sc for i in range(len(iv) - 1)
                       if iv[i][0] == v["level"] and iv[i + 1][1] < 4 * off[len(off) // 2]]
                out["bit_cycles"] = sum(tot) / float(len(tot)) if tot else None
        if found or extra >= 2 * MORE:           # a whole frame needs a gap on both its sides in one capture
            break
        pool = [L.take(good[extra % len(good)]["s"], 1 << w)]
        pool = [c for c in pool if c["vote"] == ("pulse", w)]
        extra += 1
    for f in found:
        if f not in out["frames"]:
            out["frames"].append(f)


# ---- the score: only after the claim is written down -------------------------------------------------
def crc_same(found, truth, lens):
    """the found CRC gives the sender's check bytes on fresh frames of both lengths (two parameter sets
    can be the same CRC: what counts is the bytes)"""
    import blind_src as B
    import run_pit_s3 as R3
    g = B.Rng(0x5EED)
    if found["init"] is None or found["width"] != truth["width"]:
        return False
    for n in lens:
        for _ in range(12):
            d = [g.next() >> 7 & 0xFF for _ in range(n - truth["width"] // 8)]
            a = d + B.crc_of(d, truth["width"], truth["poly"], truth["init"], truth["xorout"], truth["refl"])
            if list(R3.frame(d, found["width"], found["poly"], found["init"], found["xorout"], found["reflected"])) != a:
                return False
    return True


def near(a, b, pct):
    return a is not None and abs(a - b) <= max(0.6, b * pct / 100.0)


def near_width(a, b):
    """a pulse width in cycles: within 4 % or 1.6 cycles, the larger (the playback judge's 1.6). Set 12-26 in
    practice, before the freeze, after a miss on the board: 22.25 read for 21.2, and 4 % of that is under one
    clock. On the bench's wires a high pulse reads 0.4 to 1 cycle long."""
    return abs(a - b) <= max(0.04 * b, 1.6)


def score(claim, ans):
    """-> {"kind_ok", "wrong": [a false claim], "missing": [something true it did not find]}"""
    import blind_src as B
    cyc = HZ / float(B.PIO_HZ)
    k, want = claim["kind"], ans["kind"]
    out = dict(kind_ok=False, wrong=[], missing=[])
    if want in B.DECOYS:
        out["kind_ok"] = k == "UNKNOWN"
        if not out["kind_ok"]:
            out["wrong"].append("claimed %s on a decoy" % k)
        return out
    fam = {"ws2812": "pulse", "dshot": "pulse", "uart_crc": "uart"}.get(want, want)
    if k in ("UNKNOWN", "NO SIGNAL"):
        out["missing"].append("the kind (%s)" % k)
        return out
    if k != fam:
        out["wrong"].append("claimed %s, it was %s" % (k, want))
        return out
    out["kind_ok"] = True
    wr = ans["wires"]

    def chk(ok, what):
        if not ok:
            out["wrong"].append(what)
    if fam == "pulse":
        name = "WS2812 / SK6812" if want == "ws2812" else "DShot%d" % ans["rate"]
        chk(claim["wire"] == wr[0], "wire")
        if claim["protocol"] is None:
            out["missing"].append("the protocol's name")
        else:
            chk(claim["protocol"] == name, "named %s, it was %s" % (claim["protocol"], name))
        t0l, t1l = (ans["t0l"], ans["t1l"]) if want == "ws2812" else (ans["bit"] - ans["t0h"], ans["bit"] - ans["t1h"])
        lo, hi = (ans["t0h"], ans["t1h"]) if claim["level"] else (t1l, t0l)
        chk(near_width(claim["short_cycles"], lo * cyc), "short width")
        chk(near_width(claim["long_cycles"], hi * cyc), "long width")
        nb = 24 if want == "ws2812" else 16
        if want == "ws2812":
            truth = [[d >> (nb - 1 - i) & 1 for d in ans["data"] for i in range(nb)]]
        else:
            truth = [[d >> (nb - 1 - i) & 1 for i in range(nb)] for d in ans["data"]]
        if not claim["frames"]:
            out["missing"].append("the data")
        chk(all(f in truth for f in claim["frames"]), "data")
        return out
    if fam == "uart":
        chk(claim["wire"] == wr[0], "wire")
        if claim["bit_cycles"] is None:
            out["missing"].append("the bit time")
        else:
            chk(near(claim["bit_cycles"], ans["bit"] * cyc, 1), "bit time")
    else:
        chk(claim["wire"] == wr[1] and claim["clock"] == wr[0], "wires")
        if claim["half_cycles"] is None:
            out["missing"].append("the clock rate")
        else:
            chk(near(claim["half_cycles"], ans["half"] * cyc, 2), "clock rate")
        if fam == "spi":
            chk(claim["cs"] == wr[2] and claim["cs_active"] == "low", "chip select")
            if claim["mode"] is None:
                out["missing"].append("the SPI mode")
            else:
                chk(claim["mode"] == ans["mode"], "SPI mode")
    if ans["crc"] is None:
        chk(claim["crc"] is None, "claimed a CRC, there was none")
    elif claim["crc"] is None:
        out["missing"].append("the CRC")
    elif claim["crc"]["init"] is None:
        out["missing"].append("the CRC's init / xorout")
    else:
        chk(crc_same(claim["crc"], ans["crc"], (ans["frame"], ans["frame"] + 1)), "CRC")
    return out


# ---- the chip's reference model as the listener (bit-exact with the RTL in the PIT gates) -----------
class Model:
    """sniff(mask, s) on a trial's segments: a random start phase each run, the board's clock against
    the Pico's within +-40 ppm. Inputs 3..7 read 1 (the glue's default)."""

    def __init__(self, segs, seed=1):
        import random
        import pit_s0_golden
        self.segs, self.r, self.S0 = segs, random.Random(seed), pit_s0_golden
        self.G = pit_s0_golden.frozen_model()
        self.rate = HZ / 150e6 * (1 + self.r.uniform(-40e-6, 40e-6))

    def edges(self, ncyc, limit=20000):
        """wire_edges as the chip's pins see it: FF until the loader lets go"""
        log, now = self.wire_edges(ncyc, limit)
        k, rest = self.r.randint(*LOADER), []
        for t, m in log:
            if t <= k:
                now ^= m
            else:
                rest.append((t, m))
        return ([(k, now ^ 7)] if now != 7 else []) + rest, 7

    def wire_edges(self, ncyc, limit=20000):
        """-> ([(cycle, changed mask)], the starting levels), from a random point of the loop"""
        segs = self.segs
        off, ph, k, acc = self.r.randrange(sum(n for _l, n in segs)), self.r.random(), 0, 0
        while acc + segs[k][1] <= off:
            acc += segs[k][1]
            k += 1
        lv0 = lv = segs[k][0]
        t, out = acc + segs[k][1] - off, []
        while len(out) < limit:
            k = (k + 1) % len(segs)
            c = max(1, int(t * self.rate + ph))
            if c >= ncyc:
                break
            m = lv ^ segs[k][0]
            if m and out and out[-1][0] == c:
                out[-1] = (c, out[-1][1] ^ m)
            elif m:
                out.append((c, m))
            lv = segs[k][0]
            t += segs[k][1]
        return [e for e in out if e[1]], lv0

    def masked(self, mk, ncyc, start=True):
        log, lv = (self.edges if start else self.wire_edges)(ncyc)
        return [(t, m & mk) for t, m in log if m & mk], (lv | 0xF8) & mk

    def sniff(self, mask, s):
        mk, n = mask or 0xFF, 1 << BUDGET_B
        log, lv0 = self.masked(mk, n)
        return golden(log, lv0, s, n, lambda: self.masked(mk, n, False))


def golden(log, lv0, s, budget, second):
    """the store the chip must leave: results 0..135 and the capture. log = the edges of the first capture
    from its cycle 0; second() -> (edges, starting levels) of a clocked bus's second capture"""
    import pit_s0_golden as S0
    import run_pit_s12 as R12
    G = S0.frozen_model()
    raw, nr, _ovf, why = PG.encode(log, budget, budget, s)
    cap, lv = [], lv0
    for t, m in PG.decode(raw, nr)[0]:
        lv ^= m
        cap.append((t, m, lv))
    r = bytearray(512)
    r[PG.CAP_BASE:PG.CAP_BASE + PG.CAP_BYTES] = raw
    for a, v in PG.status(nr, why, s).items():
        r[a] = v
    r[PG.SLV_AT] = lv0
    r[32:39] = S0.table(G.stage0(cap))
    try:
        r[40:120] = R12.expect(cap)[0]
    except ZeroDivisionError:
        # the width class's golden divides by the shortest interval, 0 ticks when an interval is under one
        # tick: undefined in the model, so no width claim here (run_blind asks the RTL about this case)
        r[40:120] = R12.expect(cap, pw=False)[0]
    cls = G.classify_bus(cap, lv0)
    r[3] = G.clocked_desc(cap, lv0, cls)
    log2, lv2 = second() if r[3] else ([], 0)
    r[120:136] = G.stage3_clocked_rc(cap, lv0, cls, log2, lv2, budget, budget)[0]
    return bytes(r)
