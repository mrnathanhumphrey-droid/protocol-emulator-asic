"""eth_ping -- THE TWO-WAY ETHERNET PING ON THE BENCH (12-27; rehearsed on the board, the real link NOT YET).

  python fpga/host/eth_ping.py rehearse [--n 4] --prog-log <log>   no Ethernet part: the Pico plays a LAN8720's two wires
        and records the chip's answer (the blind test's wiring, unchanged)
  python fpga/host/eth_ping.py phy --prog-log <log>                the chip sets the LAN8720 to 10 Mb/s over MDIO, reads it back
  python fpga/host/eth_ping.py ping [--n 20] --prog-log <log>      THE PING: Windows' own ping function asks, the chip answers
  python fpga/host/eth_ping.py selftest                            no hardware

ONE PING:
  1 the chip opens a 70 ms listening window (SNIFF); 2 ms into it Windows sends an echo request with 16 random bytes
  2 PC -> cable -> LAN8720 -> two wires -> the chip's capture. This script reads the capture and finds the frame
  3 this script works out the answer's bytes; the chip builds the frame (preamble, Manchester, the CRC-32) and sends it on
    its own two pins -> MagJack -> cable -> PC
  4 Windows says whether the answer came, how long it took, and whether the 16 bytes are the ones it sent
Windows asks for the chip's address first (ARP): the chip answers that the same way, and the ping waiting behind it is
lost, because the chip is still sending. Every request sent is in the record, answered or not.

WHO DOES WHAT, for any write-up: the LAN8720 turns the cable's signal into logic levels. The chip captures those and sends
every frame. This script (the chip's host) works out the answers. The Pico sends link pulses only, never a frame: the
chip's engine is halted while it listens. THE CONTROL: the last pings are heard and NOT answered; each must time out.

THE RECORD: the PC's own MAC address is private. The record holds 0A0000000001 in its place and the captures' sha256;
--raw <folder> keeps the untouched ones outside the repository.
"""
from __future__ import annotations

import argparse
import contextlib
import ctypes
import hashlib
import io
import json
import os
import random
import socket
import struct
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _d in (os.path.join(ROOT, "test"), os.path.join(ROOT, "fpga", "sim"), HERE):
    sys.path.insert(0, _d)
import bench as BE                               # noqa: E402
import bench_feed as BF                          # noqa: E402
import eth_rx as X                               # noqa: E402
import part_judges as PJ                         # noqa: E402

MAC, IP = bytes.fromhex("020000000001"), "192.168.77.2"
SRC = bytes.fromhex("020000000003")              # the answers' Ethernet source address, see eth_rx.reply
PC_IP = "192.168.77.1"
HIDDEN = bytes.fromhex("0a0000000001")
OUT = os.path.join(ROOT, "fpga", "bench", "switchboard", "records")
PHY = 1                                          # the module's address (12-13)


# ---- the board ----------------------------------------------------------------------------------------------
class Board:
    def __init__(self, port):
        self.L = BE.Link(port)

    def run(self, img, table, entries, cyc, during=None):
        """one run: load, go, `during()` while it runs -> the bytes the program sent the PC"""
        table, feed = list(table), BF.wire(entries)
        with contextlib.redirect_stdout(io.StringIO()):
            p = BE.load_route_feed(self.L, img, table, feed)
        p += BE.check_readback(self.L.readback(), img, table, feed, False)
        if p:
            raise RuntimeError("; ".join(p))
        self.L.send("G", BE.frame_g(False))
        if self.L.read(1) != b"K":
            raise RuntimeError("G refused")
        if during:
            during()
        got = self.L.drain(first_s=cyc / 60e6 + 2.0) if table[3] else self.L.read(2, cyc / 60e6 + 2.0)
        if len(got) < 2 or got[-2:-1] != b"S":
            raise RuntimeError("the run did not end with its status: %r" % got)
        p = BE.check_readback(self.L.readback(), img, table, feed, True)
        if p:
            raise RuntimeError("; ".join(p))
        return got[:-2]

    def listen(self, during=None, s=X.S):
        self.run(*X.rx_run(s), during=during)
        self.L.send("B", b"B")
        return BE.parse_store(self.L.read(514, 3.0))

    def transmit(self, body):
        img, table, entries, cyc = X.tx_run(body)
        self.run(full(img), table, entries, cyc)

    def close(self):
        self.L.close()


def full(img):
    import pe_isa as I
    return bytes(I.full_store(img))


# ---- the LAN8720's registers over MDIO: the bench-proven lan8720 program (12-13), other registers ---------------
#: (register written, value, register read). Written again on every pass: the program is one write and one read, looped
SETUP = [(0, 0x0000, r) for r in (2, 3, 0, 18, 0, 31, 1, 1)]
STATUS = [(30, 0x0000, r) for r in (2, 3, 0, 18, 0, 31, 1, 1)]


def mdio_run(passes):
    """-> (image, table, entries, cycles): the exported program with its own push times, other bytes"""
    import run_mdio as MD
    d = os.path.join(ROOT, "fpga", "bench", "switchboard", "progs", "lan8720")
    cfg = json.load(open(os.path.join(d, "config.json"), encoding="utf-8"))
    img = BE.read_hex_bytes(os.path.join(d, "image.hex"))
    w = BE.read_hex_bytes(os.path.join(d, "feed.hex"))
    by = b"".join(bytes(MD.to_bytes(MD.frame_bits(1, 1, PHY, wr, 2, v) + [1, 1] + MD.frame_bits(1, 2, PHY, rd, None)))
                  for wr, v, rd in passes)
    assert len(by) == 48
    e = [(w[i] << 16 | w[i + 1] << 8 | w[i + 2], w[i + 3] & 3, w[i + 4], w[i + 3] >> 7) for i in range(0, len(w), 5)]
    e = [(t, tag, b if mark else by[k % 48], mark) for k, (t, tag, b, mark) in enumerate(e)]
    table = [BE.tbyte(BE.MODES[m], p) for m, p in cfg["table"]]
    return bytes(img), table, e, cfg["run_cycles"]


def phy_judge(pc, passes):
    """-> (problems, {register: value}, link)"""
    rd = PJ.mdio_reads(pc)[:len(passes)]
    if len(rd) < len(passes):
        return ["%d register reads, want %d" % (len(rd), len(passes))], {}, False
    v = {r: x for (_w, _v, r), (_ta, x) in zip(passes, rd)}
    if any(ta[1] for ta, _x in rd):
        return ["no answer from the LAN8720 at address %d" % PHY], v, False
    p = []
    if v[2] != 0x0007 or v[3] & 0xFFF0 != 0xC0F0:
        p.append("not a LAN8720A: identity %04X %04X" % (v[2], v[3]))
    if v[0] != 0:
        p.append("register 0 reads %04X, want 0000 (10 Mb/s, half duplex, no negotiation)" % v[0])
    if v[31] >> 2 & 7 != 1:
        p.append("register 31 reads %04X: its speed field is %d, want 1 (10BASE-T half duplex)" % (v[31], v[31] >> 2 & 7))
    return p, v, bool(v[1] >> 2 & 1)


def phy(board, passes, what):
    p, v, link = phy_judge(board.run(*mdio_run(passes)), passes)
    print("  LAN8720 %s: %s, link %s%s" % (what, " ".join("r%d=%04X" % x for x in sorted(v.items())), "up" if link else "down",
                                          "" if not p else "  *** " + "; ".join(p)), flush=True)
    return dict(what=what, registers={str(k): "%04X" % x for k, x in v.items()}, link=link, problems=p)


# ---- the Pico -------------------------------------------------------------------------------------------------
class Pico:
    def __init__(self, port, files=("eth_pico.py",)):
        from mpremote.transport_serial import SerialTransport
        self.t = SerialTransport(port, 115200)
        self.t.enter_raw_repl(soft_reset=True)
        for f in files:
            with open(os.path.join(ROOT, "fpga", "bench", "pico", f), encoding="utf-8") as fh:
                self.do("\n".join(x for x in fh.read().split("\n") if not x.lstrip().startswith("#")))

    def do(self, code):
        return self.t.exec(code).decode()

    def say(self, code, want):
        out = self.do(code)
        if want not in out:
            raise RuntimeError("the Pico answered %r, want %r" % (out[-200:], want))
        return out

    def close(self):
        try:
            self.t.exit_raw_repl()
        finally:
            self.t.close()


def rmii_words(frame):
    """what a LAN8720 at 10 Mb/s puts on RXD1:RXD0, 16 dibits a word: low, the SFD byte, the data, low"""
    d = [0] * 28 + [1, 1, 1, 3] + [b >> k & 3 for b in frame for k in (0, 2, 4, 6)]
    d += [0] * (32 - len(d) % 16)
    return b"".join(struct.pack("<I", sum(x << 2 * i for i, x in enumerate(d[k:k + 16]))) for k in range(0, len(d), 16))


# ---- Windows' own ping (iphlpapi): the operating system sends, matches and times the echo --------------------------
class _Opt(ctypes.Structure):
    _fields_ = [("ttl", ctypes.c_ubyte), ("tos", ctypes.c_ubyte), ("flags", ctypes.c_ubyte), ("size", ctypes.c_ubyte),
                ("data", ctypes.c_void_p)]


class _Reply(ctypes.Structure):
    _fields_ = [("address", ctypes.c_uint32), ("status", ctypes.c_uint32), ("rtt", ctypes.c_uint32),
                ("size", ctypes.c_uint16), ("reserved", ctypes.c_uint16), ("data", ctypes.c_void_p), ("options", _Opt)]


class Echo(threading.Thread):
    """one echo request; .result() -> dict(ok, status, ms, data_ok)"""

    def __init__(self, src, dst, data, ms=4000, wait=0.002):
        super().__init__(daemon=True)
        self.a, self.out = (src, dst, data, ms, wait), None

    def run(self):
        src, dst, data, ms, wait = self.a
        time.sleep(wait)                         # past the primer's first toggles
        W, V, D = ctypes.WinDLL("iphlpapi", use_last_error=True), ctypes.c_void_p, ctypes.c_uint32
        W.IcmpCreateFile.restype = V
        W.IcmpCloseHandle.argtypes = [V]
        W.IcmpSendEcho2Ex.argtypes = [V, V, V, V, D, D, V, ctypes.c_uint16, V, V, D, D]
        W.IcmpSendEcho2Ex.restype = D
        h, buf = W.IcmpCreateFile(), ctypes.create_string_buffer(ctypes.sizeof(_Reply) + len(data) + 64)
        ip = [struct.unpack("<I", socket.inet_aton(x))[0] for x in (src, dst)]
        n = W.IcmpSendEcho2Ex(h, None, None, None, ip[0], ip[1], data, len(data), None, buf, len(buf), ms)
        err = ctypes.get_last_error()
        r = _Reply.from_buffer(buf)
        if n:
            got = ctypes.string_at(r.data, r.size) if r.status == 0 and r.size else b""
            self.out = dict(ok=r.status == 0 and got == data and r.address == ip[1], status=r.status, ms=r.rtt,
                            data_ok=got == data)
        else:
            self.out = dict(ok=False, status=err, ms=None, data_ok=False)
        W.IcmpCloseHandle(h)

    def result(self):
        self.join(self.a[3] / 1000 + 5)
        return self.out or dict(ok=False, status="no answer from Windows", ms=None, data_ok=False)


def adapter():
    """the PC's port at PC_IP: its state and speed, or None. Nothing is changed"""
    ps = ("$a=Get-NetIPAddress -IPAddress %s -ErrorAction SilentlyContinue; if($a){Get-NetAdapter -InterfaceIndex "
          "$a.InterfaceIndex | Select-Object Status,LinkSpeed | ConvertTo-Json -Compress}" % PC_IP)
    r = subprocess.run(["powershell", "-NoProfile", "-Command", ps], capture_output=True, text=True, timeout=30)
    return json.loads(r.stdout) if r.stdout.strip() else None


# ---- one listening window and its answer ------------------------------------------------------------------------
def kind_of(fr):
    if fr[12:14] == b"\x08\x06":
        return "ARP"
    if fr[12:14] == b"\x08\x00" and fr[23] == 1:
        return "ping"
    return "type %s" % fr[12:14].hex()


def step(board, during, answer=True, src=SRC):
    """-> (the step's record, the raw capture)"""
    t0 = time.time()
    st = board.listen(during)
    q = X.frame_of(st)
    r = dict(edges=q["edges"], heard=None, why=q["why"], answered=False, capture_sha256=hashlib.sha256(bytes(st)).hexdigest())
    if q["frame"]:
        body = X.reply(q["frame"], MAC, socket.inet_aton(IP), src)
        r.update(heard=kind_of(q["frame"]), frame=q["frame"], for_us=body is not None)
        if body and answer:
            board.transmit(body)
            r.update(answered=True, reply=body)
    r["seconds"] = round(time.time() - t0, 3)
    return r, bytes(st)


def hide(rec, macs):
    """the record without the PC's MAC address, and bytes as hex"""
    def f(x):
        if isinstance(x, (bytes, bytearray)):
            x = bytes(x)
            for m in macs:
                x = x.replace(m, HIDDEN)
            return x.hex()
        if isinstance(x, dict):
            return {k: f(v) for k, v in x.items()}
        return [f(v) for v in x] if isinstance(x, (list, tuple)) else x
    return f(rec)


def write(rec, macs, raw, stores):
    os.makedirs(OUT, exist_ok=True)
    p = os.path.join(OUT, "eth_%s_%s.json" % (rec["mode"], time.strftime("%Y-%m-%d_%H%M%S")))
    for path, x in [(p, hide(rec, macs))] + ([(os.path.join(raw, os.path.basename(p)), dict(
            hide(rec, []), captures=[s.hex() for s in stores]))] if raw else []):
        with open(path, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(x, fh, indent=1)
            fh.write("\n")
    print("  record: %s" % os.path.relpath(p, ROOT).replace("\\", "/"))


# ---- the modes ------------------------------------------------------------------------------------------------
def run_ping(board, n, control, echo, steps, src=SRC):
    """n answered pings wanted, at most 3 n + 5 requests; then `control` requests heard and NOT answered. `echo(data)`
    makes one request with .start and .result -> [one dict a request]"""
    out, good = [], 0
    while good < n and len(out) < 3 * n + 5:
        e = echo(os.urandom(16))
        r, st = step(board, e.start, src=src)
        steps.append(st)
        ping = r["heard"] == "ping" and r["answered"]
        r["windows"] = e.result() if ping else dict(ok=False, status="not waited for", ms=None, data_ok=False)
        good += r["windows"]["ok"]
        out.append(dict(r, control=False))
        print("  %2d: heard %-9s %s" % (len(out), r["heard"] or "nothing", "answered by the chip; Windows: %s" % (
            "GOT IT, %s ms, the same 16 bytes" % r["windows"]["ms"] if r["windows"]["ok"] else r["windows"]["status"])
            if ping else "answered by the chip" if r["answered"] else "(%s)" % r["why"]), flush=True)
    c = tries = 0
    while c < control and tries < 3 * control + 3:
        tries += 1
        e = echo(os.urandom(16))
        r, st = step(board, e.start, answer=False, src=src)
        steps.append(st)
        r["windows"] = e.result()
        c += r["heard"] == "ping"
        out.append(dict(r, control=True))
        print("  control: heard %s, NOT answered; Windows: %s" % (r["heard"] or "nothing", "*** GOT AN ANSWER" if
              r["windows"]["ok"] else "no answer, as it must be"), flush=True)
    return out


def verdict(out, n, control):
    p = []
    good = sum(r["windows"]["ok"] for r in out if not r["control"])
    ctl = [r for r in out if r["control"]]
    if good < n:
        p.append("%d pings answered, want %d" % (good, n))
    if sum(r["heard"] == "ping" for r in ctl) < control:
        p.append("the control heard too few pings")
    if any(r["windows"]["ok"] for r in ctl):
        p.append("a ping the chip did NOT answer was answered: something else is at %s" % IP)
    return good, p


def cmd_ping(a, prov):
    ad = adapter()
    if not ad:
        print("*** no port of this PC has the address %s" % PC_IP)
        return 2
    board, pico, stores, rec = Board(a.board), None, [], dict(mode="ping", when=time.strftime("%Y-%m-%dT%H:%M:%S"), provenance=prov)
    out, bad = [], ["the run did not finish"]
    try:
        rec["phy"] = [phy(board, SETUP, "set to 10 Mb/s")]
        if rec["phy"][0]["problems"]:
            bad = rec["phy"][0]["problems"]
            return 1
        pico = Pico(a.pico)
        pico.say("nlp = Nlp()\nnlp.start()", "NLP on")
        for _ in range(10):
            time.sleep(1)
            ad = adapter()
            if ad and ad["Status"] == "Up":
                break
        rec["phy"].append(phy(board, STATUS, "after the link pulses"))
        rec["pc_port"] = ad
        print("  the PC's port: %s" % ad)
        if not rec["phy"][1]["link"] or not ad or ad["Status"] != "Up":
            bad = ["no link: the LAN8720 says %s, the PC says %s" % ("up" if rec["phy"][1]["link"] else "down", ad)]
            return 1
        time.sleep(3)                            # the PC's own chatter after a link comes up
        src = MAC if a.same_source else SRC
        out = run_ping(board, a.n, a.control, lambda d: Echo(PC_IP, IP, d), stores, src)
        good, bad = verdict(out, a.n, a.control)
        rec["answered"], rec["requests"] = good, sum(not r["control"] for r in out)
        return 1 if bad else 0
    finally:
        if pico:
            with contextlib.suppress(Exception):
                pico.do("nlp.stop()")
            pico.close()
        board.close()
        rec.update(steps=out, problems=bad)
        macs = {bytes(r["frame"][6:12]) for r in out if r.get("frame")} - {MAC, SRC}
        write(rec, macs, a.raw, stores)
        print("ETH-PING: %s" % ("FAIL: " + "; ".join(bad) if bad else "PASS, %d of %d requests answered, control silent" % (
            rec["answered"], rec["requests"])))


def cmd_phy(a, prov):
    board = Board(a.board)
    try:
        r = phy(board, SETUP, "set to 10 Mb/s")
    finally:
        board.close()
    write(dict(mode="phy", when=time.strftime("%Y-%m-%dT%H:%M:%S"), provenance=prov, phy=[r]), [], None, [])
    print("ETH-PHY: %s" % ("FAIL" if r["problems"] else "PASS"))
    return 1 if r["problems"] else 0


#: the rehearsal's recorder (blind_rec.py): J11 A20 = TD+ on its bit 1, CLK = TD- on its bit 2, 75 MHz
def pair_of(samples):
    """TD+ minus TD-, as a receiver sees the pair, 4 points a sample -> 0 / 1. On a breadboard each wire's rise and fall
    are late by different amounts, up to a sample (12-27); where the two wires disagree in passing, the crossing is the
    middle"""
    import numpy as np
    s = np.asarray(samples[:12_000], np.uint8)
    d = np.repeat((s >> 1 & 1).astype(np.int8) - (s >> 2 & 1).astype(np.int8), 4)
    cut = np.concatenate([[0], np.nonzero(np.diff(d))[0] + 1, [len(d)]])
    for x, y in zip(cut[1:-2], cut[2:-1]):
        if d[x] == 0 and y - x <= 8 and d[x - 1] and d[y]:
            m = (x + y + 1) // 2
            d[x:m], d[m:y] = d[x - 1], d[y]
    # each interval to the nearer of one and two half bits, as a receiver sorts them; the frame's CRC-32 judges the result
    d = (d > 0).astype(np.uint8)
    cut = np.concatenate([[0], np.nonzero(np.diff(d))[0] + 1, [len(d)]])
    n = np.diff(cut)
    return np.repeat(d[cut[:-1]], np.where((n >= 8) & (n <= 37), 15 * np.maximum(1, (n + 7) // 15), n))


def frames_of(samples, tmp):
    """the frames on the recorded pair, by run_10baset's own decoder: a half bit = 15 points"""
    import run_10baset as E
    import run_manch as MAN
    p = os.path.join(tmp, "pair.bin")
    d = pair_of(samples)
    (d << 1 | (1 - d) << 2).tofile(p)
    out, _pair, err = MAN.decode(p, 15)
    fr = [bytes(f[1:]) for f in out or [] if f and len(f) >= 65]
    return [f[:64 if len(f) < 78 else 78] for f in fr if E.fcs_ok(f[:64 if len(f) < 78 else 78])], err


def pulses_of(fine, coarse):
    """the Pico's TD+ pulses as the chip heard them on DAT1, in two captures -> (problems, what): 100 ns = 6 cycles wide
    (prescale 0) and 16 ms apart (prescale 4: one interval of a capture holds at most 65,536 ticks, 1.09 ms at 0)"""
    t, u = ([c for c, m in q[3:] if m & X.RXD1] for q in (fine, coarse))
    if len(t) % 2 or not 6 <= len(t) <= 10 or len(u) % 2 or not 6 <= len(u) <= 10:
        return ["%d and %d edges, want 3 to 5 whole pulses" % (len(t), len(u))], ""
    w, gap = [b - a for a, b in zip(t[::2], t[1::2])], [(b - a) / 60e3 for a, b in zip(u[::2], u[2::2])]
    what = "%d of them, %s cycles wide, %s ms apart" % (len(w), sorted(set(w)), sorted({round(g, 3) for g in gap}))
    ok = all(5 <= x <= 8 for x in w) and all(15.9 < g < 16.1 for g in gap)
    return ([] if ok else ["the wrong pulses: " + what]), what


def cmd_rehearse(a, prov):
    import tempfile
    import numpy as np
    import blind_bench as BB                     # the recorder's transfer, as the blind test used it
    import run_eth_rx as R
    pico = BB.Pico.__new__(BB.Pico)
    Pico.__init__(pico, a.pico, ("blind_rec.py", "eth_pico.py"))
    pico.do("rec = Recorder()")
    board, stores, out = Board(a.board), [], []
    r = random.Random(a.seed)
    try:
        with tempfile.TemporaryDirectory(prefix="pe_ethreh_") as tmp:
            Pico.say(pico, "nlp = Nlp()\nnlp.start()", "NLP on")
            st = [bytes(board.listen(s=q)) for q in (0, 4)]
            stores += st
            why, seen = pulses_of(*map(X.records, st))
            Pico.say(pico, "nlp.stop()", "NLP off")
            out.append(dict(kind="pulses", seen=seen, problems=why))
            print("  link pulses: %s" % ("*** " + "; ".join(why) if why else seen), flush=True)
            pico.do("rm = Rmii()")
            for k in range(a.n):
                name = ("arp", "ping0", "ping16", "deaf")[k % 4]
                req = R.arp(r) if name == "arp" else R.ping(r, bytes(r.randrange(256) for _ in range({"ping0": 0}.get(name, 16))))
                Pico.say(pico, "rm.load('%s')" % rmii_words(req).hex(), "RMII loaded")
                say = (lambda: None) if name == "deaf" else (lambda: Pico.say(pico, "rm.go()", "RMII sent"))
                st = board.listen(say)
                stores.append(bytes(st))
                q, why, fr = X.frame_of(st), [], []
                if name == "deaf":               # must-fire: nothing played, so nothing may be heard
                    why = ["heard a frame nobody played"] if q["frame"] else []
                elif q["frame"] != req:
                    why = ["the request was not heard: %s, %d edges" % (q["why"], q["edges"])]
                else:
                    body = X.reply(q["frame"], MAC, socket.inet_aton(IP), MAC)
                    pico.say("rec.arm()", "REC armed")
                    board.transmit(body)
                    if pico.say("rec.finish(200)", "REC") != "full lost 0":
                        why = ["the recorder"]
                    s = pico.record()
                    fr, err = frames_of(s, tmp)
                    if len(fr) != 1:
                        why.append("%d good frames on the pair (%s)" % (len(fr), err))
                        out.append(dict(recorded=[int(s[0])] + [[int(i) + 1, int(s[i + 1])] for i in np.nonzero(np.diff(s))[0]]))
                    elif not (R.arp_ok if name == "arp" else R.icmp_ok)(req, fr[0]):
                        why.append("not the right answer")
                out.append(dict(kind=name, request=req, heard=q["frame"], edges=q["edges"], sfd=q.get("sfd"),
                                reply=fr[0] if fr else None, problems=why))
                print("  %d %-7s %s" % (k + 1, name, "*** " + "; ".join(why) if why else "nothing played, nothing heard" if
                      name == "deaf" else "%d bytes heard whole, the right answer recorded, %d bytes, CRC good" % (
                          len(req), len(fr[0]))), flush=True)
    finally:
        with contextlib.suppress(Exception):
            pico.do("rm.stop()")
        pico.close()
        board.close()
        bad = sum(bool(x.get("problems")) for x in out) or (sum("kind" in x for x in out) < a.n + 1)
        write(dict(mode="rehearse", when=time.strftime("%Y-%m-%dT%H:%M:%S"), provenance=prov, seed=a.seed, steps=out), [], a.raw, stores)
        print("ETH-REHEARSAL: %s" % ("FAIL" if bad else "PASS, %d of %d" % (a.n, a.n)))
    return 1 if bad else 0


def selftest():
    """no hardware: Windows' ping function on this PC itself, the register judge, the record's privacy, the loop's rules"""
    e = Echo("127.0.0.1", "127.0.0.1", os.urandom(16), 1000)
    e.start()
    assert e.result()["ok"], e.result()
    e = Echo("127.0.0.1", "127.0.0.1", os.urandom(16), 300)
    e.a = e.a[:1] + ("192.0.2.1",) + e.a[2:]     # a documentation address: nobody there
    e.start()
    assert not e.result()["ok"], e.result()

    def pc(regs, ta=0):
        bits = "".join("1%d" % ta + format(regs.get(r, 0), "016b") + "111111" for _w, _v, r in SETUP)
        return bytes(int(bits[i:i + 8], 2) for i in range(0, len(bits), 8))
    ok = {2: 7, 3: 0xC0F1, 0: 0, 31: 0x0044, 1: 0x782D & ~4, 18: 0x6081}
    assert phy_judge(pc(ok), SETUP)[0] == []
    assert phy_judge(pc(dict(ok)), SETUP)[2] is False and phy_judge(pc({**ok, 1: 4}), SETUP)[2] is True
    for x in ({**ok, 0: 0x3000}, {**ok, 31: 0x0048}, {**ok, 3: 0x1234}):
        assert phy_judge(pc(x), SETUP)[0], x
    assert phy_judge(pc({r: 0xFFFF for r in ok}, 1), SETUP)[0] and phy_judge(b"", SETUP)[0]
    m = bytes.fromhex("aabbccddeeff")
    assert "aabbccddeeff" not in json.dumps(hide(dict(a=[dict(frame=b"\0" * 6 + m)]), {m}))
    good = dict(control=False, heard="ping", windows=dict(ok=True))
    ctl = dict(control=True, heard="ping", windows=dict(ok=False))
    assert verdict([good, ctl], 1, 1)[1] == [] and verdict([ctl], 1, 1)[1] and verdict([good], 1, 1)[1]
    assert verdict([good, dict(ctl, windows=dict(ok=True))], 1, 1)[1]
    for i, t in enumerate((SETUP, STATUS)):
        assert BF.problems(mdio_run(t)[2]) == []
    for n in (60, 74):
        assert BF.problems(X.tx_run(bytes(n))[2]) == []
    assert BF.problems(X.rx_run()[2]) == []
    print("ETH-PING SELFTEST: PASS")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for c in ("rehearse", "phy", "ping"):
        s = sub.add_parser(c)
        s.add_argument("--prog-log", required=True)
        s.add_argument("--bit", default=BE.DEFAULT_BIT)
        s.add_argument("--board", default="COM9")
        s.add_argument("--pico", default="COM4")
        s.add_argument("--raw", help="a folder OUTSIDE the repository for the untouched captures")
        if c != "phy":
            s.add_argument("--n", type=int, default=20 if c == "ping" else 4)
        if c == "rehearse":
            s.add_argument("--seed", type=int, default=1)
        if c == "ping":
            s.add_argument("--control", type=int, default=2)
            s.add_argument("--same-source", action="store_true", help="answer from the listening address (a cut cable, no switch)")
    sub.add_parser("selftest")
    a = ap.parse_args()
    if a.cmd == "selftest":
        return selftest()
    plog, pp = BE.prog_log_check(a.prog_log, a.bit)
    if pp:
        print("*** " + "; ".join(pp))
        return 2
    prov = dict(bench=BE.provenance(), program_log=plog, bitstream_sha256=BE.sha256(a.bit))
    return dict(rehearse=cmd_rehearse, phy=cmd_phy, ping=cmd_ping)[a.cmd](a, prov)


if __name__ == "__main__":
    sys.exit(main())
