"""run_eth_rx -- Ethernet frames off a LAN8720's RMII pins (10 Mb/s) through the chip's SNIFF capture (12-26).

  python fpga/sim/run_eth_rx.py model [n]     n frames of each kind and prescale through the reference model
  python fpga/sim/run_eth_rx.py rtl [seed]    ARP, two pings and a random frame on the RTL (test/tb_pit.v): results
        and capture == the model byte for byte, frame_of gives the exact frame; then the must-fires on the RTL
  python fpga/sim/run_eth_rx.py ping [seed]   THE WHOLE PING on the RTL: ARP request in, the reply out of the chip's
        10BASE-T transmitter; the echo request in, the echo reply out. The replies are decoded off the chip's pins by
        run_manch's decoder and checked by zlib and by this file's own ICMP reader, not by eth_rx

The PHY here: dibits on a 50 MHz clock of its own (+-50 ppm, a random phase), 0..5 ns of skew a wire, 2 us .. 40 ms of idle first, the primer on uio[3] (none of it in `no primer`), and the loader's FF start (blind.LOADER)."""
from __future__ import annotations

import os
import random
import struct
import sys
import tempfile
import time
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run_blind as RB                           # noqa: E402
import blind as H                                # noqa: E402
import eth_rx as X                               # noqa: E402

MAC, IP = bytes.fromhex("020000000001"), bytes((192, 168, 77, 2))
PC_MAC, PC_IP = bytes.fromhex("0a1b2c3d4e5f"), bytes((192, 168, 77, 1))


def fcs(b):
    b = b.ljust(60, b"\0")
    return b + struct.pack("<I", zlib.crc32(b))


def arp(_r):
    return fcs(b"\xff" * 6 + PC_MAC + bytes.fromhex("0806" "0001080006040001") + PC_MAC + PC_IP + b"\0" * 6 + IP)


def ping(r, data):
    ic = bytearray(struct.pack("!BBHHH", 8, 0, 0, 1, r.randrange(65536)) + data)
    ic[2:4] = struct.pack("!H", X.ipsum(ic))
    ip = bytearray(struct.pack("!BBHHHBBH4s4s", 0x45, 0, 28 + len(data), r.randrange(65536), 0, 128, 1, 0, PC_IP, IP))
    ip[10:12] = struct.pack("!H", X.ipsum(ip))
    return fcs(MAC + PC_MAC + b"\x08\x00" + bytes(ip) + bytes(ic))


KINDS = dict(arp=arp, ping0=lambda r: ping(r, b""), ping32=lambda r: ping(r, b"abcdefghijklmnopqrstuvwabcdefghi"),
             ping32r=lambda r: ping(r, bytes(r.randrange(256) for _ in range(32))),
             random46=lambda r: fcs(MAC + PC_MAC + b"\x88\xb5" + bytes(r.randrange(256) for _ in range(46))))


def wire(frames, r, idle=None, dead=0, flip=None, mbps=10, gap=9600, prime=True, swap=False):
    """[(cycle, changed mask)] and the start levels: the frames on RXD0 / RXD1; `swap`: the two wires crossed"""
    ns = 200.0 if mbps == 10 else 20.0
    rate = H.HZ * 1e-9 * (1 + r.uniform(-50e-6, 50e-6))
    skew = [r.uniform(0, 5) for _ in range(3)]
    t, ev = (r.uniform(2e3, 40e6) if idle is None else idle), []
    lv = 0
    for f in frames:
        d = [1] * 28 + [1, 1, 1, 3] + [b >> k & 3 for b in f for k in (0, 2, 4, 6)]
        if flip is not None:
            d[32 + flip // 2] ^= 1 << flip % 2
        for x in d:
            for w in (0, 1):
                if (x ^ lv) >> w & 1:
                    ev.append((t, 1 << w))
            lv = x
            t += ns
        ev += [(t, 1 << w) for w in (0, 1) if lv >> w & 1]
        lv = 0
        t += gap
    ph, cyc = r.random(), {}
    for t, m in ev:
        m = 3 - m if swap else m
        if m & ~dead:
            c = max(1, int((t + skew[m >> 1]) * rate + ph))
            cyc[c] = cyc.get(c, 0) ^ m
    for c in X.PRIME_AT if prime else ():
        cyc[c] = cyc.get(c, 0) ^ X.PRIME
    return sorted((c, m) for c, m in cyc.items() if m), 0


class Src:
    """in place of blind.Model's looped signal: the wire once"""
    _ev = _lv = None

    def set(self, evlv):
        self._ev, self._lv = evlv
        return self

    def wire_edges(self, ncyc, limit=20000):
        return [e for e in self._ev if e[0] < ncyc][:limit], self._lv


class Mod(Src, H.Model):
    pass


class Rtl(Src, RB.Rtl):
    pass


SEG0 = [(0, 1000)]


def model(n):
    bad = 0
    for s in (0, 1, 2):
        for k, mk in KINDS.items():
            why, good, wrong = {}, 0, 0
            for i in range(n):
                r = random.Random("%s/%d" % (k, i))
                f = mk(r)
                q = X.frame_of(Mod(SEG0, i).set(wire([f], r)).sniff(X.SNIFF_MASK, s))
                good += q["frame"] == f
                wrong += q["frame"] not in (None, f)
                if q["frame"] != f:
                    why[q["why"]] = why.get(q["why"], 0) + 1
            bad += wrong
            print("  s %d %-9s %3d bytes: %d of %d whole, %d wrong %s" % (s, k, len(f), good, n, wrong, why or ""), flush=True)
    return 1 if bad else 0


def rtl(seed):
    t0, tmp, bad = time.time(), tempfile.mkdtemp(prefix="pe_ethrx_"), []
    m = Rtl(SEG0, seed, tmp)

    def one(name, want, evlv, say):
        t1, nb = time.time(), len(m.bad)
        q = X.frame_of(m.set(evlv).sniff(X.SNIFF_MASK, X.S))
        ok = q["frame"] == want and len(m.bad) == nb
        if not ok:
            bad.append(name)
        print("  %-10s %s: %s, %d edges, RTL %s  %.1fs" % (name, "ok " if ok else "***", say if ok else q["why"], q["edges"],
              "== model" if len(m.bad) == nb else m.bad[-1], time.time() - t1), flush=True)
    for k, mk in KINDS.items():
        r = random.Random("%s/%d" % (k, seed))
        f = mk(r)
        one(k, f, wire([f], r), "the exact %d bytes" % len(f))
    r = random.Random(seed)
    f = KINDS["ping0"](r)
    g = KINDS["arp"](r)
    one("two", g, wire([g, f], r), "the first of two frames 9.6 us apart, %d bytes" % len(g))
    print("  must-fires (each must give NO frame)")
    one("bit flip", None, wire([f], random.Random(1), flip=8 * 30 + 3), "refused")
    one("no RXD1", None, wire([f], random.Random(2), dead=2), "refused")
    one("no RXD0", None, wire([f], random.Random(3), dead=1), "refused")
    one("swapped", None, wire([f], random.Random(6), swap=True), "refused")
    one("no primer", None, wire([KINDS["ping32"](random.Random(5))], random.Random(5), prime=False), "refused")
    one("100 Mb/s", None, wire([f], random.Random(4), mbps=100), "refused")
    print("ETH-RX RTL: %s  %d runs, %.0fs" % ("FAILED " + str(bad) if bad else "PASSED", m.k, time.time() - t0))
    return 1 if bad else 0


def icmp_ok(req, rep):
    """this file's own reading of an echo reply (not eth_rx's): the addresses swapped, both checksums zero-sum, the
    identifier, sequence and data of the request"""
    def z(b):
        t = sum(int.from_bytes(b[i:i + 2].ljust(2, b"\0"), "big") for i in range(0, len(b), 2))
        return t % 65535 == 0
    n = int.from_bytes(req[16:18], "big")
    return (rep[:6] == PC_MAC and rep[6:12] == MAC and rep[12:14] == b"\x08\x00" and rep[16:18] == req[16:18]
            and rep[26:30] == IP and rep[30:34] == PC_IP and rep[23] == 1 and z(rep[14:34]) and z(rep[34:14 + n])
            and rep[34:36] == b"\0\0" and rep[38:14 + n] == req[38:14 + n])


def arp_ok(_req, rep):
    return rep[:42] == PC_MAC + MAC + bytes.fromhex("0806" "0001080006040002") + MAC + IP + PC_MAC + PC_IP


def ping_rtl(seed):
    import run_10baset as E
    import t0_common as T
    t0, tmp, bad = time.time(), tempfile.mkdtemp(prefix="pe_t0eth_"), []
    m, vvp = Rtl(SEG0, seed, tmp), os.path.join(tmp, "t0.vvp")
    T.build(vvp)
    for k, name in enumerate(("arp", "ping0", "ping32r")):
        r = random.Random("%s/%d" % (name, seed))
        req = KINDS[name](r)
        q = X.frame_of(m.set(wire([req], r)).sniff(X.SNIFF_MASK, X.S))
        why = [] if q["frame"] == req else ["request not received: %s" % q["why"]]
        body = X.reply(q["frame"], MAC, IP) if q["frame"] else None
        if body:
            img, feed, ncyc = X.tx(body)
            fd, dump = os.path.join(tmp, "f%d.hex" % k), os.path.join(tmp, "d%d.bin" % k)
            with open(fd, "w", encoding="ascii") as fh:
                fh.write("".join("%02x\n" % b for b in feed))
            res = T.sim(vvp, T.write(E.GEN, tmp, "eth_i%d.hex" % k, img), ncyc,
                        ["+PEER=8", "+FN=%d" % len(feed), "+FEEDHEX=%s" % fd], dump=dump)
            why += T.common_problems(res)
            frs, pair, err = E.frames(dump, first=True)
            if err or pair or len(frs) != 1:
                why.append("%d frames out, pair errors %s, %s" % (len(frs), pair, err))
            else:
                if not E.fcs_ok(frs[0]):
                    why.append("the reply's FCS is bad")
                if not (arp_ok if name == "arp" else icmp_ok)(req, frs[0]):
                    why.append("not the right answer: %s" % frs[0].hex())
        elif not why:
            why.append("no reply was made")
        bad += why + m.bad
        print("  %-8s %d bytes in, %s  %.0fs" % (name, len(req), "*** " + "; ".join(why + m.bad) if why or m.bad else
              "the right answer out of the chip, %d bytes, FCS good" % len(frs[0]), time.time() - t0), flush=True)
    r = random.Random(seed)
    other = bytearray(KINDS["ping0"](r)[:-4])
    other[33] ^= 1                                # another machine's address, its checksum put right
    other[24:26] = b"\0\0"
    other[24:26] = struct.pack("!H", X.ipsum(other[14:34]))
    if X.reply(fcs(bytes(other)), MAC, IP) is not None:
        bad.append("answered a ping that was not for us")
    print("ETH-PING RTL: %s  %.0fs" % ("FAILED" if bad else "PASSED", time.time() - t0))
    return 1 if bad else 0


if __name__ == "__main__":
    c, a = sys.argv[1], [int(x) for x in sys.argv[2:]]
    sys.exit(model(a[0] if a else 40) if c == "model" else (ping_rtl if c == "ping" else rtl)(a[0] if a else 1))
