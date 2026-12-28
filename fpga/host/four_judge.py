"""four_judge -- reads four.py's eight lines (edges, from a simulation or an analyser) and judges them against the bytes
sent. It has its own SPI, I2C and UART readers and takes nothing from the program but its published numbers (12-27)."""
from __future__ import annotations

import numpy as np

import four as F


class Wire:
    """one line: the samples where it changes, and its first level"""

    def __init__(self, e, first):
        self.e, self.first = np.asarray(e, np.int64), int(first)
        self.rise, self.fall = self.e[self.first::2], self.e[1 - self.first::2]

    def at(self, t):
        return self.first ^ (int(np.searchsorted(self.e, t, "right")) & 1)


def wires(samples):
    """one byte a sample, bit = board pin -> [Wire]"""
    s = np.asarray(samples, np.uint8)
    d = s[1:] ^ s[:-1]
    return [Wire(np.nonzero(d >> b & 1)[0] + 1, s[0] >> b & 1) for b in range(8)]


def within(a, lo, hi):
    return a[np.searchsorted(a, lo, "left"):np.searchsorted(a, hi, "right")]


def spi(w):
    """[(start, end, MOSI bytes, MISO bytes)] a chip select, mode 0"""
    out, L = [], F.LINE
    for f in w[L["CS"]].fall:
        r = within(w[L["CS"]].rise, f, 1 << 60)
        if not len(r):
            break
        ck = within(w[L["SCK"]].rise, f, r[0])
        b = [[w[L[x]].at(t) for t in ck] for x in ("MOSI", "MISO")]
        out.append((int(f), int(r[0])) + tuple(bytes(int("".join(map(str, v[k:k + 8])), 2) for k in range(0, len(v) // 8 * 8, 8)) for v in b))
        if len(ck) % 8:
            out[-1] = out[-1][:2] + (b"", b"")
    return out


def i2c(w, hz):
    """START and STOP: SDA moves with SCL high for 0.3 us on both sides. Data may move in the same sample as SCL falls
    (12-27: an analyser's one-sample skew made false STARTs of those). [(start, stop, [part, ...])], a part = [(byte, acknowledged), ...]; a repeated start begins a new part"""
    c, d, out, cur, bits = w[F.LINE["SCL"]], w[F.LINE["SDA"]], [], None, []
    ev = sorted([(int(t), 0, 0) for t in c.rise] + [(int(t), 1, int(d.at(t))) for t in d.e])
    m = 0.3e-6 * hz
    for t, what, lv in ev:
        if what and c.at(t) and not len(within(c.e, t - m, t + m)):
            if not lv:
                cur, bits = cur or (t, []), []
                cur[1].append([])
            elif cur:
                out.append((cur[0], t, cur[1]))
                cur = None
        elif not what and cur:
            bits.append(d.at(t))
            if len(bits) == 9:
                cur[1][-1].append((int("".join(map(str, bits[:8])), 2), bits[8] == 0))
                bits = []
    return out


def uart(w, hz):
    """[(start, byte or None for a bad stop bit)], 8N1 at 115200, each bit read at its middle"""
    x, out, t, bit = w[F.LINE["TX"]], [], -1, hz / 115200
    for f in x.fall:
        if f >= t:
            v = [x.at(f + (k + 0.5) * bit) for k in range(1, 10)]
            out.append((int(f), sum(b << k for k, b in enumerate(v[:8])) if v[8] else None))
            t = f + 9.5 * bit
    return out


def judge(w, hz, sent, period=F.PERIOD, tol=None):
    """`sent`: [(three bytes, command)] a frame -> (problems, one dict a frame). `tol`: cycles a servo edge may be off"""
    k = hz / 60e6
    tol = 16 * k + 2 if tol is None else tol
    p, rows = [], []
    sp, ic, ua, sv = spi(w), i2c(w, hz), uart(w, hz), w[F.LINE["SERVO"]]
    r = [int(t) for t in sv.rise]
    if len(r) != len(sent):
        p.append("%d servo pulses, want %d" % (len(r), len(sent)))
    if len(sp) != 2 * len(sent):
        p.append("%d flash reads, want %d" % (len(sp), 2 * len(sent)))
    if len(ic) != 2 * len(sent):
        p.append("%d I2C transactions, want %d" % (len(ic), 2 * len(sent)))
    if len(ua) != F.NCHAR * len(sent):
        p.append("%d serial characters, want %d" % (len(ua), F.NCHAR * len(sent)))
    if p:
        return p, rows
    a = [(F.DEV << 1, True), (F.ADDR >> 8, True), (F.ADDR & 255, True)]
    long_, done = False, 0
    for n, (data, cmd) in enumerate(sent):
        q = []
        d = bytes(data) + bytes([cmd])
        s1, s2 = sp[2 * n:2 * n + 2]
        wr, rd = ic[2 * n:2 * n + 2]
        u = ua[F.NCHAR * n:F.NCHAR * (n + 1)]
        text = bytes(c if c is not None else 0 for _t, c in u)
        for s in (s1, s2):
            if s[2][:1] != b"\x9f" or s[3][1:] != bytes(F.FLASH_ID):
                q.append("the flash read shows %s -> %s" % (s[2].hex(), s[3].hex()))
        if wr[2] != [a + [(b, True) for b in d]]:
            q.append("the memory write shows %s" % wr[2])
        back = bytes(b for b, _k in rd[2][-1][1:])
        if rd[2] != [a, [(F.DEV << 1 | 1, True)] + [(b, i < F.NDATA - 1) for i, b in enumerate(d)]]:
            q.append("the memory read shows %s, written %s" % (rd[2], d.hex()))
        if text != F.frame_bytes(n, data, cmd)[2]:
            q.append("the serial line says %r" % text)
        # the order: flash, then the pulse, then the three together; nothing of the next frame before this one's reports
        uend = u[-1][0] + 9.5 * hz / 115200
        if not done < s1[0] < s1[1] < r[n]:
            q.append("the first flash read is not between the last frame's end and the pulse")
        if any(not r[n] < t < r[n] + 600 * k for t in (s2[0], wr[0], u[0][0])):
            q.append("flash, memory and serial start %s cycles after the pulse" % [round((t - r[n]) / k) for t in (s2[0], wr[0], u[0][0])])
        together = min(s2[1], rd[1], uend) - max(s2[0], wr[0], u[0][0])
        if together < 1000 * k:
            q.append("the three run together for only %d cycles" % (together / k))
        done = max(rd[1], uend)
        width = int(within(sv.fall, r[n], 1 << 60)[0]) - r[n]
        want = F.LONG if long_ else F.SHORT
        if abs(width - want * k) > tol:
            q.append("the pulse is %.1f cycles, want %d" % (width / k, want))
        gap = (r[n] - r[n - 1]) / k if n else None
        if n and abs(gap - period - (0 if was else F.SKIP)) > tol / k:
            q.append("the pulse came %.1f cycles after the last one" % gap)
        rows.append(dict(frame=n, command=chr(cmd), memory=back.hex(), text=text.decode("latin-1").strip(), pulse_us=round(width / hz * 1e6, 3),
                         gap_us=round(gap / 60, 3) if n else None, together_us=round(together / hz * 1e6, 2),
                         memory_and_serial_us=round((min(rd[1], uend) - max(wr[0], u[0][0])) / hz * 1e6, 1)))
        p += ["frame %d: %s" % (n, x) for x in q]
        was, long_ = long_, back[-1:] == b"R"    # what the MEMORY said decides the next pulse
    return p, rows


def pc_bytes(got, sent):
    """the bytes the chip handed the PC, in order: a flash identity; another; 7 acknowledges; 4 more; the 4 bytes read"""
    p, n = [], 3 + 3 + 7 + 4 + F.NDATA
    if len(got) != n * len(sent):
        return ["the PC got %d bytes, want %d" % (len(got), n * len(sent))]
    for k, (data, cmd) in enumerate(sent):
        g = got[n * k:n * k + n]
        if g[:6] != bytes(F.FLASH_ID) * 2:
            p.append("frame %d: the PC's flash bytes are %s" % (k, g[:6].hex()))
        if any(x & 1 for x in g[6:17]):
            p.append("frame %d: the PC sees a missing acknowledge: %s" % (k, g[6:17].hex()))
        if g[17:] != bytes(data) + bytes([cmd]):
            p.append("frame %d: the PC's memory bytes are %s" % (k, g[17:].hex()))
    return p
