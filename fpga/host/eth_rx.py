"""eth_rx -- an Ethernet frame out of the chip's own capture (12-26).

A LAN8720 set to 10 Mb/s turns the cable's signal into RMII: RXD0 and RXD1 on the chip's uio[0] and uio[1]. CRS_DV is not
wired: the preamble marks the start, the CRC-32 the end.
At 10 Mb/s a dibit (two bits, RXD0 the earlier) is held ten 50 MHz clocks = 200 ns = 12 chip cycles, so the
SNIFF capture holds every change of a short frame. The PHY's 50 MHz clock is NOT wired to the chip: the dibit
grid is found from the edges.

  frame_of(store) -> {"frame": bytes with its FCS, or None, "why": ..., "edges": n}

A frame is returned ONLY if its CRC-32 is good: a capture cut short, a missing wire or a wrong bit gives None.
"""
from __future__ import annotations

import math
import os
import struct
import sys
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import blind as H                                # noqa: E402

PG = H.PG
DIBIT = 12                                       # cycles, 200 ns at 60 MHz
RXD0, RXD1 = 1, 2                                # uio[0], uio[1]
MASK = RXD0 | RXD1
S = 2                                            # the prescale the runs use: 4-cycle ticks, room for ~245 changes
#: THE PRIMER. The capture picks one code length from its first 16 intervals. A quiet wait among them makes every
#: later record long, and a frame of 70 bytes no longer fits. So the first 16 changes are ours: the switchboard's
#: GEN line toggles uio[3] from the release on, PRIME_N times, PRIME_D cycles apart. The wait then comes 17th.
PRIME, PRIME_T0, PRIME_D, PRIME_N = 8, 40, 36, 16
#: and one toggle near the listening window's end: the capture never writes its last 0..7 bits, which cuts the last
#: record. That must be the primer's, not the frame's last change
PRIME_END = (1 << H.BUDGET_B) - 40_000
PRIME_AT = [PRIME_T0 + PRIME_D * k for k in range(PRIME_N)] + [PRIME_END]
SNIFF_MASK = MASK | PRIME
MIN, MAX = 64, 1518
RESIDUE = 0x2144DF1C


def records(store):
    """[(cycle, changed mask)] of the capture. The chip's own analysis writes over the capture's first 8 bytes, so
    records 0..2 are not usable: they are the primer's"""
    n, s = (store[28] & 0x3F) << 8 | store[29], store[2] & 0x0F
    recs, _k = PG.decode(store[PG.CAP_BASE:PG.CAP_BASE + PG.CAP_BYTES], n)
    return [(t << s, m) for t, m in recs]


def dibits(recs, j):
    """the dibits from record j on, both wires high just after it: sampled mid-dibit on the 200 ns grid that
    fits the data edges best (12 cycles a dibit: +-100 ppm over a whole short frame is under one cycle)"""
    t0 = recs[j][0]
    d = [t - t0 for t, m in recs[j + 1:] if m & (RXD0 | RXD1) and t - t0 < MAX * 4 * DIBIT]
    if len(d) < 8:
        return None, "only %d data edges" % len(d)
    x = sum(math.cos(2 * math.pi * t / DIBIT) for t in d)
    y = sum(math.sin(2 * math.pi * t / DIBIT) for t in d)
    if math.hypot(x, y) < 0.4 * len(d):
        return None, "the edges fit no 200 ns grid"
    ph = math.atan2(y, x) * DIBIT / (2 * math.pi)            # the grid's offset from t0, -6 .. 6 cycles
    out, i, lv, t = [], j, MASK, ph + DIBIT / 2.0
    end = d[-1] + 4 * MIN * DIBIT                # past the last kept record the wires hold (zeros: the padding)
    while t < end:
        while i + 1 < len(recs) and recs[i + 1][0] - t0 <= t:
            i += 1
            lv ^= recs[i][1]
        out.append(lv & 3)
        t += DIBIT
    return out, None


def frame_of(store):
    """A frame starts where RXD1 rises after the preamble's quiet (RXD0 high, RXD1 low for 31 dibits): the SFD's last
    dibit, both wires high. Every such place is tried in order; the CRC-32 decides."""
    out = dict(frame=None, why="no frame", edges=(store[28] & 0x3F) << 8 | store[29])
    recs = records(store)
    for j in range(3, len(recs)):
        if not recs[j][1] & RXD1 or recs[j][0] - recs[j - 1][0] < 24 * DIBIT:
            continue
        d, why = dibits(recs, j)
        if d is None:
            out["why"] = why
            continue
        if d[0] != 3:
            out["why"] = "no start-of-frame"
            continue
        d = d[1:]
        by = bytes(sum(x << 2 * i for i, x in enumerate(d[k:k + 4])) for k in range(0, len(d) - 3, 4))
        c = zlib.crc32(by[:MIN - 1])
        for n in range(MIN, min(len(by), MAX) + 1):
            c = zlib.crc32(by[n - 1:n], c)
            if c == RESIDUE:
                out.update(frame=by[:n], why="FCS good", at=recs[j][0])
                return out
        out["why"] = "FCS bad"
    return out


# ---- the chip's transmitter (test/run_10baset.py's program: preamble, frame, the FCS made on the chip) ----
def tx(body):
    """-> (image, feed bytes, cycles until the frame and its link pulse are out) for a frame without its FCS"""
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(HERE)), "test"))
    import run_10baset as E
    if not 60 <= len(body) <= 74:
        raise ValueError("%d bytes: the transmit program holds 60 .. 74" % len(body))
    keep, E.FRAME = E.FRAME, body
    try:
        return E.image(), E.feed(), (len(body) + 12) * E.BYTE + 700
    finally:
        E.FRAME = keep


# ---- the answers (ARP and ping), the host's part -------------------------------------------------------
def ipsum(b):
    b = bytes(b) + b"\0" * (len(b) % 2)
    s = sum(struct.unpack("!%dH" % (len(b) // 2), b))
    while s >> 16:
        s = (s & 0xFFFF) + (s >> 16)
    return ~s & 0xFFFF


def reply(fr, mac, ip):
    """the frame WITHOUT its FCS (the chip computes that) that answers `fr`, or None: an ARP request for `ip`,
    or an ICMP echo request to `ip` whose own checksums are right"""
    b = fr[:-4]
    if b[12:14] == b"\x08\x06" and b[14:22] == bytes.fromhex("0001080006040001") and b[38:42] == ip:
        p = bytes.fromhex("0001080006040002") + mac + ip + b[22:32]
        return (b[6:12] + mac + b"\x08\x06" + p).ljust(60, b"\0")
    if b[:6] == mac and b[12:14] == b"\x08\x00" and b[14] == 0x45 and b[23] == 1 and b[30:34] == ip:
        n = struct.unpack("!H", b[16:18])[0]
        frag = struct.unpack("!H", b[20:22])[0] & 0x3FFF
        ic = b[34:14 + n]
        if frag or 14 + n > len(b) or ipsum(b[14:34]) or ipsum(ic) or ic[:2] != b"\x08\x00":
            return None
        h = bytearray(b[14:34])
        h[8], h[10:12], h[12:16], h[16:20] = 64, b"\0\0", ip, b[26:30]
        h[10:12] = struct.pack("!H", ipsum(h))
        r = bytearray(ic)
        r[0], r[2:4] = 0, b"\0\0"
        r[2:4] = struct.pack("!H", ipsum(r))
        return (b[6:12] + mac + b"\x08\x00" + bytes(h) + bytes(r)).ljust(60, b"\0")
    return None
