"""PIT width class golden (v2.1): the pulse-width / time-encoded claims of
stages 1-2, bit for bit with src/project.v's pe_pit_s12 (S_PW0..S_PW2D).

model/pit_golden.py's stage 0-2 rules are frozen (pit_s0_golden checks the
prefix hash), so the width class lives here and is applied AFTER them: a wire
whose stage 1-2 result is UNKNOWN (why 2..4) or LEVEL_CODE is tried; every
other class is untouched by construction.

On a carrier level L (the active level = not the idle one first, then the idle
level): x = L's non-OVF intervals, o = the other level's, T = an x plus the o
right after it (an OVF interval ends a pending x).
  PW0  a = min x, Xmax = max x, Omin = min o, Tmin = min T
  PW1  band(a): m = round(16 x / 18a) == 1 (V21-9: no tolerance term).
       c_lo, mu_lo16 = (16 SI + c_lo / 2) / c_lo, Lmax = max member, b = least non-member;
       n_T = #T <= Tmin + Tmin / 8, n_O = #o <= Omin + Omin / 4
  PW2  band(b) and x > Lmax: c_hi, mu_hi16, Hmax = max member
  PW_BIN  c >= 16, a < 25,890, b < 25,890 (b >= 1.6875a by band(a): V21-9 dropped b > a + a/2), c_lo, c_hi >= max(2, c / 16),
          c_lo + c_hi >= c - c / 8, b + a >= 2 Lmax and 2b >= Hmax + Lmax (V21-9: the gap
          b - Lmax at least each band's spread)
  PW_VAL  else c >= 16, Xmax > a + a/4 and (n_T >= c - c / 8, or #o >= 16 and n_O >= #o - #o / 8)
Integer arithmetic throughout, as the RTL.
"""
from __future__ import annotations

OVF = 0xFFFF
BMAX = 25890          # b < BMAX: mu16 <= 20.25 b < 2^19 and 18 b < 2^19
NONE16 = 0xFFFF
NONE17 = 0x1FFFF

# why codes of the stage 1-2 record that enter the width class (UNKNOWN), and LEVEL_CODE
ELIG_WHY = (2, 3, 4)          # not 5: a possible stretched clock (v2 refuses a data code)


def _band(x, a):
    """V21-9: m = round(16x / 18a) == 1 alone (x in [0.5625a, 1.6875a)); the gap tests in _level
    replace the old |16x - 18a m| * 8 <= 18a tolerance, which lost jittered WS2812 / DShot"""
    d = 18 * a
    m = (16 * x + d // 2) // d
    return m == 1


def _mean16(xs):
    c = len(xs)
    return (16 * sum(xs) + c // 2) // c if c else 0


def _level(ivs, lc, n, n1):
    """-> ("BIN", rec) / ("VAL", rec) / None for carrier level lc."""
    c = n1 if lc else n - n1
    co = n - c
    a, xmax, omin, tmin = NONE16, 0, NONE16, NONE17
    xp = None
    for i, l in ivs:                                # PW0
        if i >= OVF:
            xp = None
        elif l == lc:
            a = min(a, i)
            xmax = max(xmax, i)
            xp = i
        else:
            omin = min(omin, i)
            if xp is not None:
                tmin = min(tmin, xp + i)
            xp = None
    if c < 16:
        return None
    bok = a < BMAX
    lo, b, n_t, n_o = [], NONE16, 0, 0
    tthr = tmin + (tmin >> 3)
    othr = omin + (omin >> 2)
    xp = None
    for i, l in ivs:                                # PW1
        if i >= OVF:
            xp = None
        elif l == lc:
            if bok:
                if _band(i, a):
                    lo.append(i)
                elif i < b:
                    b = i
            xp = i
        else:
            if i <= othr:
                n_o += 1
            if xp is not None and xp + i <= tthr:
                n_t += 1
            xp = None
    pmin = max(2, c >> 4)
    v1 = n_t >= c - (c >> 3)
    v2 = co >= 16 and n_o >= co - (co >> 3)
    lmax = max(lo) if lo else 0
    # V21-9 gap tests: the gap b - lmax is at least each band's own spread (two populations, not a spread)
    if bok and b < BMAX and len(lo) >= pmin and b + a >= 2 * lmax:
        hi = [i for i, l in ivs if i < OVF and l == lc and _band(i, b) and i > lmax]    # PW2
        hmax = max(hi) if hi else 0
        s = len(lo) + len(hi)
        if len(hi) >= pmin and s >= c - (c >> 3) and 2 * b >= hmax + lmax:
            miss = 0 if s >= c else min(c - s, 255)
            return "BIN", {"L": lc, "mu_lo16": _mean16(lo), "mu_hi16": _mean16(hi),
                           "misses": miss, "c": c, "c_lo": len(lo), "c_hi": len(hi)}
    if (v1 or v2) and xmax > a + (a >> 2):
        return "VAL", {"L": lc, "V2": 0 if v1 else 1, "wmin": a, "wmax": xmax, "tmin": tmin, "c": c}
    return None


def pw_class(ivs):
    """ivs: the wire's [(interval, level)] as stages 1-2 see it (wire_ivs of the
    capture as stored). -> ("BIN" | "VAL", detail) or None. The caller decides
    eligibility (stage 1-2 result UNKNOWN why 2..5 or LEVEL_CODE)."""
    data = [(i, l) for i, l in ivs if i < OVF]
    n = len(data)
    n1 = sum(1 for _i, l in data if l)
    if n < 16:
        return None
    idle = max(data, key=lambda x: x[0])[1]         # stage 1's idle level (first longest)
    for lc in (1 - idle, idle):
        r = _level(ivs, lc, n, n1)
        if r:
            return r
    return None


def record(kind, d):
    """the 10-byte s12 record (40 + 10w) of a width-class wire."""
    if kind == "BIN":
        lo, hi = d["mu_lo16"], d["mu_hi16"]
        return bytes([(6 << 5) | (0 << 2) | (1 << 1) | 0,
                      d["L"] << 7, 0, 0,
                      (lo >> 8) & 0xFF, lo & 0xFF, (hi >> 8) & 0xFF, hi & 0xFF,
                      ((lo >> 16) & 7) << 5 | ((hi >> 16) & 7) << 2, d["misses"] & 0xFF])
    t = d["tmin"]
    return bytes([(6 << 5) | (0 << 2) | (1 << 1) | 1,
                  d["L"] << 7 | d["V2"] << 3 | ((t >> 16) & 1) << 1, 0, 0,
                  (d["wmin"] >> 8) & 0xFF, d["wmin"] & 0xFF,
                  (d["wmax"] >> 8) & 0xFF, d["wmax"] & 0xFF,
                  (t >> 8) & 0xFF, t & 0xFF])
