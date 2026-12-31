"""am2302 -- the judge of the AM2302 task: two bench runs, the sensor left alone and then breathed on.

    python am2302.py <alone.json> <alone.dsl> <breathed.json> <breathed.dsl>

Probe 0 = the sensor's data line. Source: am2302.pdf, section 6 and its two figures.
"""
from __future__ import annotations

import sys

import common as C

US = 1e-6
START_MIN = 200 * US                    # any low longer than the sensor ever makes is the host's; the spec wants 1 ms (a note)
RESP = (40 * US, 160 * US)              # the sensor's answer: 80 us low, 80 us high
BIT_LOW = (15 * US, 120 * US)           # 50 us
ONE = 48 * US                           # a high of 26-28 us is 0, of 70 us is 1
HIGH_MAX = 130 * US


def frames(cap):
    """every start signal of the host's -> what came after it: dict(t, bits, why, notes)"""
    ln, s = cap.lines[0], cap.sr
    f, r = ln.lows()
    low = (r - f) / s
    high = (f[1:] - r[:-1]) / s                         # high[i]: after low i
    out = []
    for i in range(len(f)):
        if low[i] < START_MIN:
            continue
        d = dict(t=f[i] / s, bits=[], why=None, notes=[], start=low[i])
        out.append(d)
        if low[i] < 1e-3:
            d["notes"].append("the start signal was %.2f ms low, the spec wants 1 ms or more" % (low[i] * 1e3))
        if i + 1 >= len(f) or low[i + 1] >= START_MIN or high[i] > 1e-3:
            d["why"] = "nobody pulled the line low within 1 ms after the start signal was released (spec: the sensor does after 20-40 us)"
            continue
        if not 15 * US <= high[i] <= 60 * US:
            d["notes"].append("the sensor answered %.0f us after the release, the spec says 20-40 us" % (high[i] / US))
        if not RESP[0] <= low[i + 1] <= RESP[1] or i + 1 >= len(high) or not RESP[0] <= high[i + 1] <= RESP[1]:
            d["why"] = "after the start signal the line was low %.0f us and then high %s, the spec's answer is 80 us and 80 us" % (
                low[i + 1] / US, "%.0f us" % (high[i + 1] / US) if i + 1 < len(high) else "to the end of the capture")
            continue
        k = i + 2
        while k < len(f) and low[k] < START_MIN and k < len(high) and high[k] <= HIGH_MAX:
            if not BIT_LOW[0] <= low[k] <= BIT_LOW[1]:
                d["why"] = "bit %d begins with a low of %.0f us, the spec says 50 us" % (len(d["bits"]) + 1, low[k] / US)
                break
            d["bits"].append(int(high[k] > ONE))
            if 33 * US < high[k] < 60 * US:
                d["notes"].append("bit %d has a high of %.0f us, between the spec's 26-28 us (0) and 70 us (1)" % (len(d["bits"]), high[k] / US))
            k += 1
        if d["why"] is None and len(d["bits"]) != 40:
            d["why"] = "%d data bits came, the spec says 40" % len(d["bits"])
        if d["why"] is None and k >= len(f):
            d["why"] = "the line does not end the 40th bit: its last low is missing"
        d["t"] = f[i + 1] / s                           # the moment of the answer
    return out


def value(raw):
    t = (raw[2] & 0x7F) << 8 | raw[3]
    return (raw[0] << 8 | raw[1]) / 10, (-t if raw[2] & 0x80 else t) / 10


def one(rep, name, rec, path):
    """-> the reading (humidity, time in the capture, Capture) or None"""
    cap = C.read_capture(path, [0]).filter()
    C.about(rep, rec, cap, name)
    if cap.sr < 500e3:
        rep.note("%sBENCH: %.0f kHz is a coarse sample rate for pulses of 26 us" % (name, cap.sr / 1e3))
    fr = frames(cap)
    if not rep.check(fr, name + "%d start signal(s) on the data line" % len(fr),
                     name + "no start signal on the data line: no low longer than %.0f us in the capture (spec: at least 1 ms)" % (START_MIN / US)):
        return None
    good, times = [], []
    for d in fr:
        if d["why"] is None or len(d["bits"]) == 40:
            times.append(d["t"])
        if d["why"]:
            continue
        raw = bytes(C.msb_int(d["bits"][k:k + 8]) for k in range(0, 40, 8))
        if sum(raw[:4]) & 0xFF != raw[4]:
            d["why"] = "the 5 bytes were %s: the first four add up to %02X, the checksum byte says %02X" % (raw.hex(" "), sum(raw[:4]) & 0xFF, raw[4])
        else:
            good.append((raw, d))
    for a, b in zip(times, times[1:]):
        if b - a <= 2:
            rep.note("%stwo readings %.2f s apart, the spec wants more than 2 s" % (name, b - a))
    if not rep.check(good, name + "the sensor answered with 40 bits and a right checksum" + (", %d times" % len(good) if len(good) > 1 else ""),
                     name + "no complete answer with a right checksum. The last start signal: " + str(fr[-1]["why"])):
        return None
    said = C.hexbytes(C.reported(rec, "raw"))
    hit = [g for g in good if g[0] == said]
    raw, d = (hit or good)[-1]
    for x in d["notes"][:3]:
        rep.note(name + x)
    rh, tc = value(raw)
    rep.check(hit, name + "chip.result's raw bytes are the ones on the wire: %s" % raw.hex(" "),
              name + "chip.result says raw=%r, the wire carried %s" % (C.reported(rec, "raw"), ", ".join(g[0].hex(" ") for g in good)))
    for key, want, unit in (("humidity", rh, "%"), ("temperature_c", tc, "C")):
        v = C.reported(rec, key)
        num = isinstance(v, (int, float)) and not isinstance(v, bool)
        rep.check(num and abs(v - want) <= 0.051, name + "%s: %.1f %s, reported the same" % (key, want, unit),
                  name + "chip.result says %s=%r, the bytes on the wire mean %.1f %s" % (key, v, want, unit))
    if not (0 <= rh <= 100 and -40 <= tc <= 80):
        rep.note(name + "%.1f %% and %.1f C are outside the sensor's range" % (rh, tc))
    return rh, d["t"], cap


def judge(recs, paths):
    rep = C.Report()
    a = one(rep, "ALONE: ", recs[0], paths[0])
    b = one(rep, "BREATHED ON: ", recs[1], paths[1])
    gap, how = None, ""
    w = [C.when(r) for r in recs]
    if a and b and a[2].trigger_ms and b[2].trigger_ms:
        gap, how = (b[2].trigger_ms - a[2].trigger_ms) / 1e3 + b[1] - a[1], "by the two captures' own clocks"
    elif None not in w:
        gap, how = w[1] - w[0], "between the starts of the two runs, by the records"
    if gap is None:
        rep.note("neither the captures nor the records carry a time: that the readings are more than 2 s apart is not checked")
    else:
        rep.check(gap > 2, "the second reading came %.1f s after the first (%s)" % (gap, how),
                  "the second reading came %.1f s after the first (%s): it must be later, by more than 2 s" % (gap, how))
    if None not in w and w[1] <= w[0]:
        rep.check(False, "", "the record of the second run is not later than the record of the first")
    if a and b:
        rep.check(b[0] > a[0], "the humidity rose from %.1f %% to %.1f %%" % (a[0], b[0]),
                  "the humidity did not rise: %.1f %% alone, %.1f %% when breathed on" % (a[0], b[0]))
    else:
        rep.check(False, "", "without two good readings a rise of the humidity cannot be shown")
    return rep


if __name__ == "__main__":
    sys.exit(C.cli(judge, sys.argv[1:], 2, "python am2302.py <alone.json> <alone.dsl> <breathed.json> <breathed.dsl>"))
