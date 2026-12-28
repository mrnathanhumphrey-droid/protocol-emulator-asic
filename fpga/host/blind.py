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
  4. A CRC is claimed when two captures give the same one, and no capture gives another. When they do not
     settle it, the messages the chip decoded are pooled over the captures and solved together (added with 5).
  5. SECOND READING (added 12-26 after the first 40 blind trials, which missed 3 of 28 signals): when step 2
     leaves no kind, the PC reads the EDGES the chip stored, under rules of its own (`edge_pulses`,
     `edge_spi`). It never overrides a vote for another kind, and every edge it looks at must fit, or the
     answer stays UNKNOWN. A pulse kind's widths and data come from the edges too, where that reading succeeds.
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
import pit_golden                                # noqa: E402

SWEEP = tuple(range(7))
BUDGET_B = 22                                    # 2^22 cycles, 70 ms at 60 MHz
MIN_VOTES, MIN_RECORDS, MORE = 2, 32, 8
LONE = 3                                         # votes that outweigh one single capture's other vote
#: THE START OF EVERY CAPTURE IS NOT THE WIRE (first bench run, 12-26): the chip's inputs are also its load
#: pins, and the board's loader holds them at FF for ~5 cycles past the release. A capture so begins at FF
#: and records a fall on every low wire a moment later: a select with the clock high, for one. So nothing
#: here rests on a capture's start, and the Model starts the same way.
LOADER = (2, 8)                                  # cycles, drawn a run
#: the Model's wires, cycles, as the bench showed them (12-26): one wire up to DELAY later than another (data that
#: left the Pico 2.4 cycles after its clock edge arrived from 1 before it to 1 after), and a high pulse up to
#: LONG longer than sent (0.4 to 1 measured)
DELAY, LONG = 3.0, 1.2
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
        for k in [k for k in votes if k[0] in ("pulse", "uart") and moving(L) - {k[1]}]:
            del votes[k]                         # a one-wire kind, but other wires move with it: no vote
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
        got = second_reading(L, votes)
        if got:
            return dict(got, votes=tally, captures=len(L.caps))
        return dict(kind="UNKNOWN", votes=tally, captures=len(L.caps),
                    why="no kind had %d votes" % MIN_VOTES if len(votes) < 2 else "the votes disagree")
    (kind, w), good = list(votes.items())[0]
    out = dict(kind=kind, wire=w, votes=tally, why="%d agreeing captures" % len(good))
    good.sort(key=lambda c: c["s"])
    if kind == "pulse":
        # the edges first: the chip's own widths may come from a coarse prescale (a tick of 4 cycles or more)
        got = edge_pulses(L, w)
        if got:
            out.update(got, why=out["why"] + "; " + got["why"])
        else:
            pulses(L, w, good, out)
    else:
        if kind == "uart":
            out["bit_cycles"] = bit_time(L, w, good)
        else:
            bus(L, w, good, out)
            if kind == "spi" and (out["mode"] is None or out["half_cycles"] is None or out["cs"] is None):
                got = second_reading(L, votes)
                if got and got["wire"] == w and got["clock"] == out["clock"]:
                    return dict(got, votes=tally, captures=len(L.caps))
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
    ss, pool, done = [c["s"] for c in good], [], False

    def settled():
        return agreed([crc_key(c) for c in seen]) and any(c["init"] is not None for c in seen)
    for c in good:
        pool += [m for m in messages(c) if m not in pool]
    # the chip solves each capture alone; when that does not settle it, the messages it decoded are pooled over
    # the captures and solved together (`frames_crc`), which may also say there is NO CRC
    while not settled():
        got, why, done = frames_crc(pool)
        if done or extra >= 2 * MORE:
            break
        c = L.take(ss[extra % len(ss)])
        extra += 1
        if c["vote"] == want:
            pool += [m for m in messages(c) if m not in pool]
            if c["cl"]["crc"]:
                seen.append(c["cl"]["crc"])
    if done and not settled():
        out["crc"] = got
        if got is None:
            out["crc_why"] = why
        else:
            lens = [len(m) for m in pool]
            out["frame"] = max(set(lens), key=lens.count)
        return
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
def intact(cap):
    """is the capture still in the store? When stage 3 decodes (a UART wire, or a named bus's second capture) its
    messages take the place of the edges. Its record alone does not mean that: with the reason "frame shorter
    than start + 8 data bits" it stopped before decoding (36 of 36 such captures from the board were whole)"""
    st = cap["store"]
    if st[3] & 0x80:
        return False
    return not st[120] & 8 or st[123] == 0 and st[120 + pit_golden.WHY3_AT] & 15 == 1


def intervals(cap, w):
    """[(level, ticks)] of the one active wire from the stored capture. Store bytes 128..135 (the first
    records) are stage 3's when it runs: the first four records are dropped, the levels follow from the
    count (every record is one toggle of wire w)."""
    st = cap["store"]
    if not intact(cap):
        return []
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
    for f in found or whole_frames(L, w, v["level"], lo, hi):
        if f not in out["frames"]:
            out["frames"].append(f)


# ---- the second reading: the stored edges, by rules of the PC's own ---------------------------------
def moving(L):
    """the wires that change in two whole captures or more"""
    n = [0] * 8
    for c in L.caps:
        m = 0
        for _t, x, _lv in edges_of(c):
            m |= x
        for w in range(8):
            n[w] += m >> w & 1
    return set(w for w in range(8) if n[w] >= 2)


def second_reading(L, votes):
    """-> a claim, or None. Only where the chip's own claims leave room for it: no vote, or one kind's alone"""
    kinds, act = set(votes), moving(L)
    if len(act) == 1:
        w = act.pop()
        return edge_pulses(L, w) if kinds <= {("pulse", w)} else None
    if len(act) == 3:
        # a clock moves twice a bit, data at most once, a select twice a frame: the edge counts order the three
        # wires, and `edge_spi` then checks every edge against those parts
        n = {w: sum(m >> w & 1 for c in L.caps for _t, m, _lv in edges_of(c)) for w in act}
        cs, d, ck = sorted(act, key=lambda w: n[w])
        if kinds <= {("spi", d)}:
            return edge_spi(L, d, ck, cs)
    return None


def edges_of(c):
    """[(tick, changed mask, levels after it)] of a capture from its FOURTH record on: the chip's analysis has
    written over the first 8 bytes (records 0, 1 and part of 2). So the levels start from 0 on every wire and
    are only RELATIVE; `edge_spi` finds each wire's true level from captures of that wire alone, where every
    record is one toggle and the count gives it"""
    st, lv, out = c["store"], 0, []
    if not intact(c):
        return []
    for t, m in PG.decode(st[PG.CAP_BASE:PG.CAP_BASE + PG.CAP_BYTES], c["n"])[0][3:]:
        lv ^= m
        out.append((t, m, lv))
    return out


def two_widths(x):
    """the short and the long mean of a list that is two tight groups, at least 1.25 apart; None otherwise"""
    x = sorted(x)
    if len(x) < 12:
        return None
    k = max(range(1, len(x)), key=lambda i: x[i] - x[i - 1])
    a, b = x[:k], x[k:]
    wide = max(a[-1] - a[0], b[-1] - b[0])       # the space between the groups: 3 ticks, and more than either is wide
    if min(len(a), len(b)) < 3 or b[0] < 1.25 * a[-1] or b[0] - a[-1] < max(3, wide + 1):
        return None
    if any(g[-1] - g[0] > max(4, g[0] // 16) for g in (a, b)):
        return None
    return sum(a) / float(len(a)), sum(b) / float(len(b))


def pulse_read(iv):
    """one capture's intervals -> (short, long, bit, whole frames) of a train of high pulses, or None. Every bit
    must be a short high with a long low or a long high with a short low; the last bit's low is the gap"""
    med_ = sorted(n for lv, n in iv if not lv)
    if not med_:
        return None
    gap = 4 * med_[len(med_) // 2]
    iv = iv[1:]                                  # the first may be cut
    on = two_widths([n for lv, n in iv if lv])
    off = two_widths([n for lv, n in iv if not lv and n < gap])
    if not on or not off:
        return None
    cut, cutl, tot = sum(on) / 2, sum(off) / 2, []
    for (l1, a), (l0, b) in zip(iv, iv[1:]):
        if l1 and not l0 and b < gap:
            if (a > cut) == (b > cutl):
                return None
            tot.append(a + b)
    fr = frames_of(iv, 1, cut, gap)
    if any(len(f) % 8 for f in fr):
        return None
    return on[0], on[1], sum(tot) / float(len(tot)), fr


def edge_pulses(L, w):
    """a pulse protocol read off the edges of one wire: three captures must each fit, give the same widths and
    the same protocol's table"""
    got, frames, name, ns = [], [], set(), 1e9 / HZ
    # the finest prescale whose captures the chip leaves whole (it may take a pulse train for a UART at one)
    s = next((x for x in (0, 1, 2) if intact(L.take(x, 1 << w))), 0)
    for _ in range(3):
        r = pulse_read([(lv, n << s) for lv, n in intervals(L.take(s, 1 << w), w)])
        if r is None:
            return None
        got.append(r)
        name.add(next((p for p, (a, b, c, d) in PULSES.items() if a <= r[0] * ns <= b and c <= r[1] * ns <= d), None))
        frames += [f for f in r[3] if f not in frames]
    if len(name) != 1 or None in name or any(abs(r[i] - got[0][i]) > 1.6 * (1 << s)
                                                    for r in got for i in (0, 1)):
        return None
    lo, hi, bit = (sum(r[i] for r in got) / 3.0 for i in range(3))
    frames = frames or whole_frames(L, w, 1, lo, hi)
    if len(set(len(f) for f in frames)) > 1:
        return None
    return dict(kind="pulse", wire=w, level=1, protocol=name.pop(), frames=frames, short_cycles=lo, long_cycles=hi,
                bit_cycles=bit, why="read off the edges of 3 captures")


def whole_frames(L, w, level, lo, hi):
    """a whole frame when the finest captures end before one: a signal at rest most of the time starts the
    capture in its gap, which makes every later record long. Coarser ticks make them short again; the two widths
    must stay 3 ticks apart. -> the first capture's whole frames, or []"""
    s = next((x for x in (2, 1) if (hi - lo) >= 3 << x), 0)
    for _ in range(6 * MORE):
        iv = intervals(L.take(s, 1 << w), w)
        off = sorted(n for lv, n in iv if lv != level)
        fr = frames_of(iv, level, (lo + hi) / 2 / (1 << s), 4 * off[len(off) // 2]) if off else []
        if fr:
            return [f for i, f in enumerate(fr) if f not in fr[:i]] if not any(len(f) % 8 for f in fr) else []
    return []


def spans(ev, d, ck, cs):
    """[(select's level, ticks, clock edges, [record])] between the select's edges; the cut ends left out"""
    out, cur = [], None
    for t, m, lv in ev:
        if m >> cs & 1:
            if cur:
                out.append((cur[0], t - cur[1], cur[2], cur[3]))
            cur = [lv >> cs & 1, t, 0, []]
        elif cur:
            cur[2] += m >> ck & 1
            cur[3].append((m >> ck & 1, m >> d & 1, lv >> ck & 1, lv >> d & 1, t))
    return out


def true_levels(L, ev, d, ck, cs, polar):
    """-> the mask that turns this capture's relative levels into the wires' own, or None. `polar` = what the
    captures of one wire alone said: the clock's resting level, the select's intervals, the data's runs"""
    sp = spans(ev, d, ck, cs)
    busy = [x for x in sp if x[2]]
    if not busy or len(set(x[0] for x in busy)) != 1 or any(x[2] == 0 and x[0] == busy[0][0] for x in sp):
        return None
    s = polar["s"]
    # the select: which level lasts as long as the spans that hold the clock (and the other as long as the
    # empty ones). 8 to 1, not all: a sender's one odd gap can be as long as a select
    fit = [0, 0]
    for l, n in polar["cs"]:
        for x in sp:
            if abs(n - (x[1] << s)) <= 4 << s:
                fit[l if x[2] else 1 - l] += 1
    on = 0 if fit[0] > fit[1] else 1
    if fit[on] < 8 or fit[on] < 8 * fit[1 - on]:
        return None
    # the clock: its level outside the select (the last one inside it is the same: whole bytes only)
    rest = set(x[3][-1][2] for x in busy)
    if len(rest) != 1:
        return None
    # the data: runs of 11 of its intervals found in the captures of the data alone, one level 8 to 1 over the
    # other (a run of alternating bits fits at both)
    at_, seen = [(t, l >> d & 1) for t, m, l in ev if m >> d & 1], [0, 0]
    for i in range(0, len(at_) - 12, 2):
        want = [(at_[j + 1][0] - at_[j][0]) << s for j in range(i, i + 11)]
        for run in polar["d"]:
            for j in range(len(run) - 11):
                if all(abs(run[j + q][1] - want[q]) <= 2 << s for q in range(11)):
                    seen[at_[i][1] ^ run[j][0]] += 1
    flip = 0 if seen[0] > seen[1] else 1
    if not seen[flip] or seen[flip] < 8 * seen[1 - flip]:
        return None
    return (on ^ busy[0][0]) << cs | (polar["rest"] ^ rest.pop()) << ck | flip << d


def spi_read(ev, d, ck, cs):
    """one capture's edges, true levels -> (select's active level, CPOL, the data's change edge, whole frames);
    None if any edge breaks SPI: a clock edge outside the select, or a select that is not whole bytes"""
    sp = spans(ev, d, ck, cs)
    busy = [x for x in sp if x[2]]
    if not busy or len(set(x[0] for x in busy)) != 1 or any(not x[2] and x[0] == busy[0][0] for x in sp):
        return None
    if any(x[2] % 16 for x in busy):
        return None
    pol = set(x[3][-1][2] for x in busy)
    chg = {0: 0, 1: 0}
    for x in busy:
        clk = [(t, k) for c, _m, k, _v, t in x[3] if c]
        half = sorted(b[0] - a[0] for a, b in zip(clk, clk[1:]))[len(clk) // 2]
        for _c, moved, _k, _v, t in x[3]:
            if not moved:
                continue
            # the clock edge it belongs to is the NEAREST: on the board's wires the data arrives up to a cycle
            # before the edge that moved it (blind trial 14), not only after
            n, k = min((abs(t - u), k) for u, k in clk)
            if 3 * n <= half:
                chg[k] += 1
            elif clk[0][0] < t < clk[-1][0]:     # between clock edges: not SPI (the first bit may come
                return None                      # with the select, the last level may end with it)
    e = 1 if chg[1] > chg[0] else 0
    if len(pol) != 1 or chg[1 - e] or chg[e] < 4:
        return None
    frames = []
    for x in busy:                               # the other edge samples: the level just before that record
        bits = [v ^ moved for c, moved, k, v, _t in x[3] if c and k != e]
        if len(bits) % 8:
            return None
        frames.append([sum(b << (7 - i) for i, b in enumerate(bits[j:j + 8])) for j in range(0, len(bits), 8)])
    return busy[0][0], pol.pop(), e, frames


def edge_spi(L, d, ck, cs):
    """SPI read off the edges when a capture holds too few selects for the chip's own rule. Every capture that
    holds a whole select must fit and agree; the CRC comes from the repo's solver on all the whole frames"""
    alone = L.take(0, 1 << ck)
    iv = sorted(n for _lv, n in intervals(alone, ck))
    mid = iv[len(iv) // 2] if iv else 0
    near_mid = [n for n in iv if abs(n - mid) <= mid // 8 + 1]
    rest = set(lv for c in (alone, L.take(0, 1 << ck)) for lv, n in intervals(c, ck) if n > 4 * mid)
    if len(near_mid) < 16 or len(rest) != 1:
        return None
    half = sum(near_mid) / float(len(near_mid))
    s = next(x for x in (2, 1, 0) if x == 0 or half >= 8 << x)
    polar = dict(s=s, rest=rest.pop(), cs=intervals(L.take(0, 1 << cs), cs),
                 d=[intervals(L.take(0, 1 << d), d) for _ in range(2 * MORE)])
    same, frames, used, n, done = set(), [], 0, 0, False
    while n < 8 * MORE and not done:
        ev = edges_of(L.take(s, 1 << d | 1 << ck | 1 << cs))
        n += 1
        sp = spans(ev, d, ck, cs)
        if not any(x[2] for x in sp):            # no whole select in this capture
            continue
        if spi_read(ev, d, ck, cs) is None:      # (the rules do not depend on the levels)
            return None
        flip = true_levels(L, ev, d, ck, cs, polar)
        if flip is None:
            continue
        r = spi_read([(t, m, lv ^ flip) for t, m, lv in ev], d, ck, cs)
        used += 1
        same.add(r[:3])
        if len(same) > 1:
            return None
        frames += [f for f in r[3] if f not in frames]
        done = used >= 3 and frames_crc(frames)[2]
    if used < 3 or len(frames) < 4:
        return None
    on, pol, e = same.pop()
    c_, why, done = frames_crc(frames)
    if not done:                                 # neither a CRC nor enough frames to say there is none
        return None
    lens = sorted(set(map(len, frames)), key=lambda x: -sum(len(f) == x for f in frames))
    out = dict(kind="spi", wire=d, clock=ck, cs=cs, cs_active="high" if on else "low", half_cycles=half,
               mode=E.SPI_MODE[(pol, 1 - e)], crc=c_, frame=lens[0],
               why="read off the edges: %d whole frames in %d captures" % (len(frames), used))
    if c_ is None:
        out["crc_why"] = why
    return out


def messages(c):
    """whole messages stage 3 decoded and left in the store: [length][bytes] from 128, their number in byte 123.
    Its record's last 8 bytes lie over the first ones, so every length those could have had is tried; the
    lengths must be within one of each other, but for the first and the last message, which the capture may cut.
    -> the messages every such walk agrees on, without the first and the last"""
    st, n, got = c["store"], c["store"][123], []
    if not st[120] & 8 or n < 4 or n == 255:
        return []

    def walk(at_, k, lens, out):
        if k == n:
            got.append(out[1:-1])
            return
        for ln in range(1, 17) if at_ < 136 else (st[at_],):
            ls = lens + [ln] if 0 < k < n - 1 else lens
            if 1 <= ln <= 16 and (not ls or max(ls) - min(ls) <= 1) and at_ + ln < 512:
                m = tuple(st[at_ + 1:at_ + 1 + ln]) if at_ >= 136 else None
                walk(at_ + 1 + ln, k + 1, ls, out + [(at_, m)])
    walk(128, 0, [], [])
    if not got:
        return []
    same = set(got[0]).intersection(*got[1:])
    return [list(m) for at_, m in sorted((x for x in same if x[1]), key=lambda x: x[0])]


def common(group, lsb):
    """the polynomial that divides every difference of same-length frames, without its factors of x"""
    G, g = pit_golden, 0
    p = [G.bits_to_poly(G.msg_bits(m, lsb)) for m in group]
    for a in p[1:]:
        g = G.pgcd(g, a ^ p[0]) if g else a ^ p[0]
    while g and not g & 1:
        g >>= 1
    return g


def frames_crc(frames):
    """-> (the CRC in the claim's form or None, why, decided). A CRC: the polynomial from 5 same-length
    differences or more, dividing every one at both lengths, with init and xorout solved. NO CRC: 8 frames of
    one length whose differences share nothing of degree 8 or more, in either bit order. Else: more frames"""
    G = pit_golden
    by = {}
    for f in frames:
        by.setdefault(len(f), []).append(f)
    big = max(by.values(), key=len) if by else []
    if len(big) < 6:
        return None, "%d frames of one length" % len(big), False
    deg = max(G.deg(common(big, lsb)) for lsb in (False, True))
    if deg < min(G.WIDTHS):
        return None, "the frames' differences share nothing: no CRC", len(big) >= 8
    res = G.crc_poly_gcd_s3(frames)
    if res["status"] != "OK" or res["diffs_used"] < 5:
        return None, "a common factor of degree %d, no CRC width yet" % deg, False
    ev = G.io_evidence(frames + [frames[0]], res)
    if len(ev) < sum(len(g) for g in by.values() if len(g) > 1):
        return None, "one length does not fit the polynomial", False
    io = G.canonical_member(ev, res, G.crc_init_xorout(ev, res))
    out = dict(width=res["width"], poly=res["poly"], reflected=res["reflected"], init=io.get("init"),
               xorout=io.get("xorout"), name=None)
    if out["init"] is None:
        return out, "init and xorout need two lengths", False
    key = (out["width"], out["poly"], out["init"], out["xorout"], out["reflected"])
    out["name"] = next((k for k, v in G.CATALOGUE.items() if v == key), "data")
    if out["reflected"]:
        out["xorout"] = int(bin(out["xorout"])[2:].zfill(out["width"])[::-1], 2)
    return out, "", True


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
        up = [self.r.uniform(0, DELAY) for _ in range(3)]
        self.late = [(u + self.r.uniform(0, LONG), u) for u in up]       # (fall, rise)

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
        t, at_, n = acc + segs[k][1] - off, {}, 0
        while n < limit:
            k = (k + 1) % len(segs)
            now = t * self.rate + ph
            if now >= ncyc:
                break
            m = lv ^ segs[k][0]
            lv = segs[k][0]
            for w in range(3):
                if m >> w & 1:
                    c = max(1, int(now + self.late[w][lv >> w & 1]))
                    if c < ncyc:
                        at_[c] = at_.get(c, 0) ^ 1 << w
            n += bool(m)
            t += segs[k][1]
        return [(c, at_[c]) for c in sorted(at_) if at_[c]], lv0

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
    rec, out = G.stage3_clocked_rc(cap, lv0, cls, log2, lv2, budget, budget)
    r[120:136] = rec
    if not intact(dict(store=r)):                # stage 3's messages in place of the capture; what follows them
        dec = b"".join(bytes([len(m)]) + bytes(m) for m in out.get("msgs", []))    # on the chip is the solver's
        r[136:512] = (dec + b"\xA5" * 512)[8:384]                                  # scratch: junk here
    return bytes(r)
