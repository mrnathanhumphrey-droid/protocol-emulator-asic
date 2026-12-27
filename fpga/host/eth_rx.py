"""eth_rx -- an Ethernet frame out of the chip's own capture (12-26).

A LAN8720 set to 10 Mb/s turns the cable's signal into RMII: RXD0 and RXD1 on the chip's uio[0] and uio[1]. CRS_DV is not
wired: the first edge after quiet marks the start, the CRC-32 the end.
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
#: THE SWITCHBOARD'S TABLES, by board pin: 0 J11 B20, 1 J11 A20, 2 CLK, 3 CMD, 4 DAT0, 5 DAT1, 6 DAT2, 7 DAT3
#: (a byte = mode << 4 | chip pin; mode 1 in, 2 out, 3 open drain; bit 6 = the GEN pad, on DAT3 with nothing wired)
RX_TABLE = [0, 0, 0, 0, 0x10, 0x11, 0, 0x40 | 0x13]
TX_TABLE = [0, 0x20 | 9, 0x20 | 10, 0, 0, 0, 0, 0]
RX_END = (1 << H.BUDGET_B) + 2_600_000           # the window, then the chip's analysis (run_blind.AFTER)


def rx_run(s=S):
    """-> (image, table, entries, cycles) of one listening window: the primer's levels, then the end"""
    import run_pit_capture as RP
    lv = [(t, 0x20, (k + 1) & 1, 0) for k, t in enumerate(PRIME_AT)]
    return RP.sniff_image(SNIFF_MASK, H.BUDGET_B, s), RX_TABLE, lv + [(RX_END, 0, 0, 1)], RX_END


RESIDUE = 0x2144DF1C


def records(store):
    """[(cycle, changed mask)] of the capture. The chip's own analysis writes over the capture's first 8 bytes, so
    records 0..2 are not usable: they are the primer's"""
    n, s = (store[28] & 0x3F) << 8 | store[29], store[2] & 0x0F
    recs, _k = PG.decode(store[PG.CAP_BASE:PG.CAP_BASE + PG.CAP_BYTES], n)
    return [(t << s, m) for t, m in recs]


def dibits(recs, j, lv):
    """the dibits from record j on, the wires at `lv` just after it: sampled mid-dibit on the 200 ns grid that
    fits the data edges best (12 cycles a dibit: +-100 ppm over a whole short frame is under one cycle)"""
    t0 = recs[j][0]
    d = [t - t0 for t, m in recs[j + 1:] if m & MASK and t - t0 < MAX * 4 * DIBIT]
    if len(d) < 8:
        return None, "only %d data edges" % len(d)
    x = sum(math.cos(2 * math.pi * t / DIBIT) for t in d)
    y = sum(math.sin(2 * math.pi * t / DIBIT) for t in d)
    if math.hypot(x, y) < 0.4 * len(d):
        return None, "the edges fit no 200 ns grid"
    ph = math.atan2(y, x) * DIBIT / (2 * math.pi)            # the grid's offset from t0, -6 .. 6 cycles
    out, i, t = [], j, ph + DIBIT / 2.0
    end = d[-1] + 4 * MIN * DIBIT                # past the last kept record the wires hold (zeros: the padding)
    while t < end:
        while i + 1 < len(recs) and recs[i + 1][0] - t0 <= t:
            i += 1
            lv ^= recs[i][1]
        out.append(lv & 3)
        t += DIBIT
    return out, None


def frame_of(store):
    """A frame starts at a data edge after quiet. WHAT COMES FIRST DEPENDS ON THE PHY: the LAN8720A at 10 Mb/s holds
    RXD low until the SFD byte (its datasheet, the CRS_DV pin), so the wires go 01 01 01 11 and then the data; a PHY
    that shows the preamble holds 01 for 31 dibits before that 11; one that hides the SFD as well starts with the
    data. All three are read, and the CRC-32 decides."""
    out = dict(frame=None, why="no frame", edges=(store[28] & 0x3F) << 8 | store[29])
    recs = records(store)
    for j in range(3, len(recs)):
        m = recs[j][1] & MASK
        if not m or (recs[j][0] - recs[j - 1][0] < 24 * DIBIT and recs[j - 1][1] & MASK):
            continue
        for lv in {m, MASK}:                     # after quiet the wires were low; after a preamble, RXD1's rise = 11
            d, why = dibits(recs, j, lv)
            if d is None:
                out["why"] = why
                continue
            for k in ([d.index(3) + 1] if 3 in d[:40] else []) + [0]:
                n = whole(d[k:])
                if n:
                    out.update(frame=n, why="FCS good", at=recs[j][0], sfd=k)
                    return out
            out["why"] = "FCS bad"
    return out


def whole(d):
    """the frame at the front of these dibits, found by its CRC-32, or None"""
    by = bytes(sum(x << 2 * i for i, x in enumerate(d[k:k + 4])) for k in range(0, len(d) - 3, 4))
    c = zlib.crc32(by[:MIN - 1])
    for n in range(MIN, min(len(by), MAX) + 1):
        c = zlib.crc32(by[n - 1:n], c)
        if c == RESIDUE:
            return by[:n]
    return None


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


def schedule(n):
    """the cycle of each push of a frame of `n` bytes: the transmit program's own pops, which do not depend on the data.
    fpga/sim/run_eth_rx.py `sched` checks it against the recording, for every length. The recording's one push more
    is the next loop's first byte: these runs end before it"""
    o = [3, 18] + [283 + 48 * k for k in range(n + 8)]
    o[30] += 2                                   # the word that starts the CRC
    return o


def tx_run(body):
    """-> (image, table, 'F' entries (cycle, tag, byte, mark), cycles) for the switchboard"""
    img, feed, ncyc = tx(body)
    at = schedule(len(body))
    feed = (list(feed) * 2)[:len(at)]
    return img, TX_TABLE, [(t, 0, b, 0) for t, b in zip(at, feed)] + [(ncyc, 0, 0, 1)], ncyc


# ---- the answers (ARP and ping), the host's part -------------------------------------------------------
def ipsum(b):
    b = bytes(b) + b"\0" * (len(b) % 2)
    s = sum(struct.unpack("!%dH" % (len(b) // 2), b))
    while s >> 16:
        s = (s & 0xFFFF) + (s >> 16)
    return ~s & 0xFFFF


def reply(fr, mac, ip, src=None):
    """the frame WITHOUT its FCS (the chip computes that) that answers `fr`, or None: an ARP request for `ip`,
    or an ICMP echo request to `ip` whose own checksums are right. `src`: the Ethernet source address, when it is not
    to be `mac` (through a switch: the reply leaves by another jack than the one that listens, and a switch that saw
    `mac` there would send the PC's pings to the jack that cannot hear)"""
    src = src or mac
    b = fr[:-4]
    if b[12:14] == b"\x08\x06" and b[14:22] == bytes.fromhex("0001080006040001") and b[38:42] == ip:
        p = bytes.fromhex("0001080006040002") + mac + ip + b[22:32]
        return (b[6:12] + src + b"\x08\x06" + p).ljust(60, b"\0")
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
        return (b[6:12] + src + b"\x08\x00" + bytes(h) + bytes(r)).ljust(60, b"\0")
    return None
