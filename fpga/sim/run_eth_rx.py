"""run_eth_rx -- Ethernet frames off a LAN8720's RMII pins (10 Mb/s) through the chip's SNIFF capture (12-26).

  python fpga/sim/run_eth_rx.py model [n]     n frames of each kind and prescale through the reference model
  python fpga/sim/run_eth_rx.py rtl [seed]    ARP, two pings and a random frame on the RTL (test/tb_pit.v): results
        and capture == the model byte for byte, frame_of gives the exact frame; then the must-fires on the RTL
  python fpga/sim/run_eth_rx.py ping [seed]   THE WHOLE PING on the RTL: ARP request in, the reply out of the chip's
        10BASE-T transmitter; the echo request in, the echo reply out. The replies are decoded off the chip's pins by
        run_manch's decoder and checked by zlib and by this file's own ICMP reader, not by eth_rx
  python fpga/sim/run_eth_rx.py sched         eth_rx.schedule == the transmit program's recorded pops, all 15 lengths
  python fpga/sim/run_eth_rx.py glue 1 | 2    through the switchboard's own RTL (tb_bench_core): two replies, the primer
        on its pad, and the LAN8720 set-up, whose writes the PHY model must see
  python fpga/sim/run_eth_rx.py loop [seed]   eth_ping's loop against a made-up PC: ARP first, other traffic, lost
        windows; must-fires: a stranger at our address, a deaf chip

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


def wire(frames, r, idle=None, dead=0, flip=None, mbps=10, gap=9600, prime=True, swap=False, pre="sfd"):
    """[(cycle, changed mask)] and the start levels: the frames on RXD0 / RXD1; `swap`: the two wires crossed.
    `pre`: what the PHY shows before the data: "sfd" = the LAN8720A at 10 Mb/s (RXD low until the SFD byte),
    "all" = the preamble too, "none" = the data alone"""
    ns = 200.0 if mbps == 10 else 20.0
    rate = H.HZ * 1e-9 * (1 + r.uniform(-50e-6, 50e-6))
    skew = [r.uniform(0, 5) for _ in range(3)]
    t, ev = (r.uniform(2e3, 40e6) if idle is None else idle), []
    lv = 0
    for f in frames:
        d = {"sfd": [0] * 28 + [1, 1, 1, 3], "all": [1] * 31 + [3], "none": [0] * 32}[pre] + [b >> k & 3 for b in f for k in (0, 2, 4, 6)]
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
    for pre, s in (("sfd", 0), ("sfd", 1), ("sfd", 2), ("all", 2), ("none", 2)):
        for k, mk in KINDS.items():
            why, good, wrong = {}, 0, 0
            for i in range(n):
                r = random.Random("%s/%d" % (k, i))
                f = mk(r)
                q = X.frame_of(Mod(SEG0, i).set(wire([f], r, pre=pre)).sniff(X.SNIFF_MASK, s))
                good += q["frame"] == f
                wrong += q["frame"] not in (None, f)
                if q["frame"] != f:
                    why[q["why"]] = why.get(q["why"], 0) + 1
            bad += wrong
            print("  %-4s s %d %-9s %3d bytes: %d of %d whole, %d wrong %s" % (pre, s, k, len(f), good, n, wrong, why or ""), flush=True)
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
    one("preamble", g, wire([g], random.Random(9), pre="all"), "a PHY that shows the preamble, %d bytes" % len(g))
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


def sched(_n):
    import bench_feed as BF
    import run_10baset as E
    import t0_common as T
    tmp, bad = tempfile.mkdtemp(prefix="pe_t0eth_"), 0
    v, r = os.path.join(tmp, "t0.vvp"), random.Random(1)
    BF.build_logger(v)
    for n in range(60, 75) if _n < 60 else (_n,):
        img, feed, cyc = X.tx(bytes(r.randrange(256) for _ in range(n)))
        old, _o, _rx = BF.record(v, T.write(E.GEN, tmp, "eth_i%d.hex" % n, img), cyc,
                                 ["+PEER=8", "+FN=%d" % len(feed), "+FEEDHEX=" + BF._hexfeed(tmp, "f.hex", feed)])
        ok = len(old) == len(feed) + 2 and old[:-1] == list(zip(X.schedule(n), [0] * 99, (list(feed) * 2)))
        bad += not ok
        dif = [(k, a[0], b) for k, (a, b) in enumerate(zip(old, X.schedule(n))) if a[0] != b]
        print("  %d bytes: %d pushes %s" % (n, len(old), "== the rule" if ok else "*** DIFFER %s" % dif), flush=True)
    print("ETH-SCHED: %s" % ("FAILED" if bad else "PASSED"))
    return bool(bad)


def glue(part):
    import re
    import bench_feed as BF
    import eth_ping as EP
    import numpy as np
    import run_10baset as E
    import run_bench_core as RC
    import t0_common as T
    tmp, bad, r = tempfile.mkdtemp(prefix="pe_t0eth_"), [], random.Random(5)
    core = RC.build(tmp, 0)

    def go(name, gen, run, plus=()):
        img, table, ent, cyc = run
        d = dict(table=table, ncyc=cyc, bench_plus=list(plus))
        dump = os.path.join(tmp, name + ".bin")
        q = RC.sim(core, T.write(gen, tmp, name + ".hex", EP.full(img)), RC.run_args(
            d, BF.write_hex(os.path.join(tmp, "f_%s.hex" % name), ent), len(ent), ["+DUMP=" + dump]), RC.est_cycles(cyc, 1))
        return q, dump, RC.bench_problems(q)
    for k, req in (("arp", arp(r)), ("ping32", ping(r, bytes(range(32))))) if part == 1 else ():
        q, dump, p = go("eth_" + k, E.GEN, X.tx_run(X.reply(req, MAC, IP)))
        frs, _pair, err = E.frames(dump, first=True)
        if err or len(frs) != 1 or not E.fcs_ok(frs[0]) or not (arp_ok if k == "arp" else icmp_ok)(req, frs[0]):
            p.append("the pads: %s %d frames" % (err, len(frs)))
        bad += p
        print("  reply to %-7s %s" % (k, "*** " + "; ".join(p) if p else "right on the board's pads, %d bytes" % len(frs[0])), flush=True)
    if part == 1:
        print("ETH-GLUE 1: %s" % ("FAILED" if bad else "PASSED"))
        return bool(bad)
    img, table, ent, _c = X.rx_run()
    q, dump, p = go("rt_ethprime_emu", "run_pit_rt", (img, table, ent[:X.PRIME_N] + [(2000, 0, 0, 1)], 2000))
    pad = np.fromfile(dump, np.uint8) >> 7 & 1
    at = (np.nonzero(np.diff(pad))[0] + 1).tolist()
    if len(at) < X.PRIME_N or {b - a for a, b in zip(at[:16], at[1:16])} != {X.PRIME_D} or abs(at[0] - X.PRIME_T0) > 8:
        p.append("the primer's pad: %s" % at[:18])
    bad += p
    print("  the primer     %s" % ("*** " + "; ".join(p) if p else "16 toggles, %d cycles apart, the first at %d" % (X.PRIME_D, at[0])), flush=True)
    q, dump, p = go("mdio_eth", "run_mdio", EP.mdio_run(EP.SETUP), ["+PEER=12", "+PHYAD=1"])
    seen = re.findall(r"^MDIO \d+ ([RW]) (\d+) (\d+) ([0-9a-f]{4})$", q["out"], re.M)
    if [x for x in seen if x[0] == "W"] != [("W", "1", "0", "0000")] * 8 or [int(x[2]) for x in seen if x[0] == "R"] != [
            x[2] for x in EP.SETUP]:
        p.append("the PHY saw %s" % seen)
    jp, v, _l = EP.phy_judge(bytes(q["pcrx"]), EP.SETUP)
    if v.get(2) != 7 or not jp:                  # this model has no speed register: the judge must refuse it
        p.append("the judge: %s %s" % (jp, v))
    bad += p
    print("  the set-up     %s" % ("*** " + "; ".join(p) if p else "8 writes of 0 to register 0, 8 reads; no speed shown: refused"), flush=True)
    print("ETH-GLUE 2: %s" % ("FAILED" if bad else "PASSED"))
    return bool(bad)


class PC:
    """a made-up Windows: asks ARP first, sends the waiting ping at once when it is answered, then plain pings; now and
    then a frame of its own first. `stranger`: another machine answers the pings too"""

    def __init__(self, r, noise=0.3, stranger=False, deaf=False):
        self.r, self.noise, self.stranger, self.deaf = r, noise, stranger, deaf
        self.knows, self.air, self.got = False, [], None

    def echo(self, data):
        pc = self

        class E:
            def start(self):
                fr = ping(pc.r, data) if pc.knows else arp(pc.r)
                junk = [fcs(b"\xff" * 6 + PC_MAC + b"\x08\x00\x45" + bytes(50))] if pc.r.random() < pc.noise else []
                pc.air, pc.got = junk + [fr], None
                self.req = fr if pc.knows else None

            def result(self):
                ok = bool(pc.stranger or (self.req and pc.got and icmp_ok(self.req, pc.got)))
                return dict(ok=ok, status=0 if ok else 11010, ms=1 if ok else None, data_ok=ok)
        return E()

    # the board
    def listen(self, during=None):
        self.air = []
        during()
        return Mod(SEG0, self.r.randrange(1 << 30)).set(wire([] if self.deaf else self.air, self.r)).sniff(X.SNIFF_MASK, X.S)

    def transmit(self, body):
        b = fcs(body)
        self.got = b[:6] + MAC + b[12:]          # icmp_ok wants one source; Windows does not look at it
        self.knows |= b[12:14] == b"\x08\x06" and b[22:28] == MAC and b[6:12] == __import__("eth_ping").SRC


def loop(seed):
    import eth_ping as EP
    bad = []
    for name, kw, want in (("a quiet line", dict(noise=0), 1), ("other traffic", dict(noise=0.4), 1),
                           ("a stranger", dict(noise=0, stranger=True), 0), ("a deaf chip", dict(deaf=True), 0)):
        pc, st = PC(random.Random("%s/%d" % (name, seed)), **kw), []
        print("  -- %s" % name)
        out = EP.run_ping(pc, 5, 2, pc.echo, st)
        good, p = EP.verdict(out, 5, 2)
        if (not p) != bool(want):
            bad.append(name)
        print("  %s%s: %d answered of %d requests, %s" % ("" if (not p) == bool(want) else "*** ", name, good,
              sum(not x["control"] for x in out), "; ".join(p) or "pass"), flush=True)
    print("ETH-LOOP: %s" % ("FAILED " + str(bad) if bad else "PASSED"))
    return bool(bad)


if __name__ == "__main__":
    c, a = sys.argv[1], [int(x) for x in sys.argv[2:]]
    if c in ("sched", "glue", "loop"):
        sys.exit(dict(sched=sched, glue=glue, loop=loop)[c](a[0] if a else 1))
    sys.exit(model(a[0] if a else 40) if c == "model" else (ping_rtl if c == "ping" else rtl)(a[0] if a else 1))
