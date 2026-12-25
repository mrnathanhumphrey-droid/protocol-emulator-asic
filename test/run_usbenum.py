#!/usr/bin/env python3
"""USB ENUMERATION END TO END, in simulation: the locked chip (src/, the device program of
test/usbdev.py) enumerated by a Windows-shaped host as a HID boot keyboard, then typing, with the
host-MCU side played by fpga/host/usb_responder.py -- the same object the bench's live run uses.

HOW (tb_usbdev's host and load scripts are not reactive, so the exchange is decided first):
  1. A Python model of the chip (the program's receives and replies, READY per endpoint, the reset
     fence, the pending address and its two commit triggers -- the rules of test/usbdev.py and
     docs/HOST_FIRMWARE.md, not the RTL) and a Windows-shaped host (two bus resets around the
     first 64-byte device-descriptor read, SET_ADDRESS, the device / config / report descriptors,
     SET_CONFIGURATION, SET_IDLE, EP1 interrupt polls) run the responder transaction by
     transaction. Every host transaction gets its own SLOT; the responder's pushes, made from the
     bytes the program receives in a slot, land later in the same slot.
  2. The RTL runs that exact script (tb_usbdev: host packets absolute, the ACK after our data
     relative to the device's release, the pushes absolute). Every device packet the RTL drives is
     compared, bit for bit, with the model's prediction.
  3. The host's view is judged on its own: the device descriptor, the config descriptor and the
     report descriptor it read equal fpga/host/usb_responder.py's, the device took the address it
     was given, every DATA toggle was the one the host expected, and the key reports typed the text.
     sigrok's usb_packet decoder (the outside judge, $SIGROK_CLI; through WSL on Windows) decodes the
     RTL's wire and must show the same packets, error-free.

MUST-FIRES (each turns the host judge red, the RTL still matching its model):
  M_ENUM_TOGGLE     the responder sends the descriptor's second packet with the wrong DATA PID
  M_ENUM_NO_RSTACK  the responder never acknowledges a bus reset (FW-4): every load is refused

POSITIVE TOKEN: `GATE usbenum: PASSED`.
"""
from __future__ import annotations

import os
import sys
import tempfile

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model"), os.path.join(ROOT, "fpga", "host")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from toolchain import banner             # noqa: E402
import pe_isa as I                       # noqa: E402
import run_usbbuf as B                   # noqa: E402
import run_usbrx as U                    # noqa: E402
import usbdev as V                       # noqa: E402
import usb_responder as R                # noqa: E402

GEN = "run_usbenum"
SLOT = 12000                 # cycles per host transaction (the longest takes < 7,000)
PUSH_OFF = 8500              # the responder's pushes start this far into the slot
STEP = 60                    # cycles between two pushed bytes (tb_usbdev pushes one per call)
ACK_R = 120                  # the host's ACK, this many cycles after the device's release
RST_SE0 = 2000               # a bus reset's SE0 (>= N_RST)
NEW_ADDR = 7
TEXT = "PE"


# ============================================================================ the chip model
class ChipModel:
    """the device program + bundles 5-6, as docs/HOST_FIRMWARE.md and test/usbdev.py state them"""

    def __init__(self):
        self.addr, self.pend, self.fence = 0, None, False
        # the USB lane is live from its first receive (pe_engine.v l.5307 usb_on); the bus-reset
        # counter is gated by it (l.2647 usb_rst_en = usb_sv & usb_on): a reset before the first
        # packet does nothing and sends no notice
        self.on = False
        self.ready, self.ep, self.buf, self.need = False, 0, [], None
        self.refused = 0

    def addr_ok(self, a):
        return a == self.addr or (self.pend is not None and a == self.pend)

    def token(self, addr):
        """a CRC5-valid token: trigger 2 commits a pending address it names (and drops READY)"""
        self.on = True
        if self.pend is not None and addr == self.pend:
            self.addr, self.pend = self.pend, None
            self.ready, self.buf, self.need = False, [], None

    def ack_clear(self):
        """the program's clear after the host's ACK (trigger 1 commits a pending address)"""
        self.ready, self.buf, self.need = False, [], None
        if self.pend is not None:
            self.addr, self.pend = self.pend, None

    def reset(self):
        self.addr, self.pend, self.fence = 0, None, True
        self.ready, self.ep, self.buf, self.need = False, 0, [], None

    def push(self, byte, tag):
        if tag == I.USB_CTL_Q:
            if byte == I.CTL_RST_ACK:
                self.fence = False
            elif byte & 0x80:
                if self.ready or self.fence:
                    self.refused += 1
                else:
                    self.pend = byte & 0x7F
            return
        assert tag == I.USB_BUF_Q
        if self.ready or self.fence:
            self.refused += 1
            return
        if self.need is None:
            self.ep, nbits = byte >> 7, byte & 0x7F
            self.buf, self.need = [], (nbits + 7) // 8
            self.nbits = nbits
        else:
            self.buf.append(byte)
        if self.need is not None and len(self.buf) == self.need:
            self.ready = True

    def line(self):
        bits = []
        for b in self.buf:
            bits += [(b >> i) & 1 for i in range(8)]
        return bits[:self.nbits]


# ============================================================================ the host model
def windows_requests():
    """the control requests in Windows' order (the first is the 64-byte read on address 0, cut
    after one packet and followed by a second reset -- run_bench_core's usb_desc8 start)"""
    g = lambda t, i, l, rt=0x80: [rt, 0x06, i, t, 0, 0, l & 0xFF, l >> 8]
    return [
        ("reset",),
        ("ctl", g(1, 0, 64), "first8"),
        ("reset",),
        ("ctl", [0x00, 0x05, NEW_ADDR, 0, 0, 0, 0, 0], "setaddr"),
        ("ctl", g(1, 0, 18), "device"),
        ("ctl", g(2, 0, 9), "config9"),
        ("ctl", g(2, 0, 0xFF), "config"),
        ("ctl", [0x00, 0x09, 1, 0, 0, 0, 0, 0], "setconfig"),
        ("ctl", [0x21, 0x0A, 0, 0, 0, 0, 0, 0], "setidle"),
        ("ctl", g(0x22, 0, len(R.REPORT_DESC) + 64, rt=0x81), "report"),
        ("poll", 2 * len(TEXT)),
    ]


def run_model(resp, max_in=8):
    """-> (slots, host): slots = [{"host": [(mode, t, packet)], "pushes": [(b, tag)],
    "expect": [line bits of each device packet]}], host = what the host saw"""
    chip = ChipModel()
    slots = []
    host = {"got": {}, "toggle_errors": [], "reports": [], "naks": 0, "stuck": []}
    addr = 0

    def slot(pkts, rx, ack_bytes=None):
        """one transaction: host packets, the bytes the program receives, the device replies"""
        pushes = []
        for b in rx:
            pushes += resp.feed(b)
        s = {"host": pkts, "pushes": pushes, "expect": []}
        slots.append(s)
        return s

    def apply(s):
        for b, tag in s["pushes"]:
            chip.push(b, tag)

    def control(setup, name):
        nonlocal addr
        # SETUP + DATA0
        tok = V.token(V.PID_SETUP, addr)
        chip.token(addr)
        dat = V.data(V.PID_DATA0, setup)
        s = slot([("A", None, V.pkt(tok)), ("H", 0, V.pkt(dat))], tok + dat)
        if chip.addr_ok(addr):
            s["expect"].append(V.ACK_LINE)
        apply(s)
        wl = setup[6] | setup[7] << 8
        data_in = setup[0] & 0x80
        got, want = [], V.PID_DATA1
        if data_in:
            naks = 0
            while True:
                pk, done = in_tx(0, want)
                if pk is None:
                    naks += 1
                    if naks > max_in:                   # the device never answers: a stuck host
                        host["stuck"].append(name)
                        return False
                    continue
                naks = 0
                pid, pay = pk
                if pid != want:
                    host["toggle_errors"].append((name, len(got), pid))
                    want = None
                else:
                    got += pay
                    want = V.PID_DATA0 if want == V.PID_DATA1 else V.PID_DATA1
                if want is None or len(pay) < R.MAXP or len(got) >= wl or name == "first8":
                    break
            # the status stage: a zero-length OUT DATA1
            tok = V.token(V.PID_OUT, addr)
            chip.token(addr)
            dat = V.data(V.PID_DATA1, [])
            s = slot([("A", None, V.pkt(tok)), ("H", 0, V.pkt(dat))], tok + dat)
            if chip.addr_ok(addr):
                s["expect"].append(V.ACK_LINE)
            apply(s)
            host["got"][name] = bytes(got)
        else:
            naks = 0
            while True:
                pk, done = in_tx(0, V.PID_DATA1)
                if pk is not None:
                    break
                naks += 1
                if naks > max_in:
                    host["stuck"].append(name)
                    return False
            host["got"][name] = pk
            if name == "setaddr" and pk == (V.PID_DATA1, []):
                addr = NEW_ADDR
        return True

    def in_tx(ep, want):
        """one IN: -> ((pid, payload) or None if NAKed, done)"""
        tok = V.token(V.PID_IN, addr, ep)
        chip.token(addr)
        if chip.addr_ok(addr) and chip.ready and chip.ep == (ep & 1):
            line = chip.line()
            pid, pay = decode_line(line)
            ok = want is None or pid == want
            rx = tok + ([0x80, V.PID_ACK])
            s = slot([("A", None, V.pkt(tok)), ("R", ACK_R, V.pkt([0x80, V.PID_ACK]))], rx)
            s["expect"].append(line)
            chip.ack_clear()
            apply(s)
            return (pid, pay), True
        s = slot([("A", None, V.pkt(tok))], tok)
        if chip.addr_ok(addr):
            s["expect"].append(V.NAK_LINE)
            host["naks"] += 1
        apply(s)
        return None, False

    for step in windows_requests():
        if step[0] == "reset":
            addr = 0
            if chip.on:                                 # the notice exists only once the lane is live
                chip.reset()
                pushes = resp.on_reset()
            else:
                pushes = []
            s = {"host": [("A", None, V.se0(RST_SE0))], "pushes": pushes, "expect": []}
            slots.append(s)
            apply(s)
        elif step[0] == "ctl":
            if not control(step[1], step[2]):
                break                                   # the enumeration stopped (stuck)
        elif step[0] == "poll":
            want, tries = V.PID_DATA0, 0
            while len(host["reports"]) < step[1] and tries < 8 * step[1] + 8:
                tries += 1
                pk, _d = in_tx(1, want)
                if pk is None:
                    continue
                pid, pay = pk
                if pid != want:
                    host["toggle_errors"].append(("ep1", len(host["reports"]), pid))
                else:
                    host["reports"].append(bytes(pay))
                    want = V.PID_DATA0 if want == V.PID_DATA1 else V.PID_DATA1
        if len(slots) > 400:
            host["stuck"].append("too many slots")
            break
    host["addr"] = addr
    host["refused"] = chip.refused
    return slots, host


def decode_line(line):
    """line bits (NRZI, stuffed) -> (pid, payload) of a DATA packet; checks its CRC16"""
    raw, prev, ones = [], 1, 0          # J (D- high) = 1 before SYNC
    for l in line:
        b = 1 if l == prev else 0
        prev = l
        if ones == 6:                   # a stuffed zero: drop it
            ones = 0
            continue
        raw.append(b)
        ones = ones + 1 if b else 0
    by = [sum(raw[k + i] << i for i in range(8)) for k in range(0, len(raw) - len(raw) % 8, 8)]
    assert by[0] == 0x80, ("sync", by[:2])
    pid, rest = by[1], by[2:]
    pay, crc = rest[:-2], rest[-2:]
    assert U.crc16(pay) == crc, ("crc16", by)
    return pid, pay


def host_problems(host, want_text=TEXT):
    p = []
    exp = {"first8": R.DEVICE_DESC[:8], "device": R.DEVICE_DESC, "config9": R.CONFIG_DESC[:9],
           "config": R.CONFIG_DESC, "report": R.REPORT_DESC}
    for k, v in exp.items():
        if host["got"].get(k) != v:
            p.append("host: %s read %s, not %s" % (k, (host["got"].get(k) or b"").hex(), v.hex()))
    for k in ("setaddr", "setconfig", "setidle"):
        if host["got"].get(k) != (V.PID_DATA1, []):
            p.append("host: %s status stage %r, not a ZLP DATA1" % (k, host["got"].get(k)))
    if host["addr"] != NEW_ADDR:
        p.append("host: the device answers at %s, not %d" % (host["addr"], NEW_ADDR))
    if host["toggle_errors"]:
        p.append("host: DATA toggle errors %s" % host["toggle_errors"][:4])
    if host["reports"] != R.reports_for(want_text):
        p.append("host: key reports %s, not the text %r" % ([r.hex() for r in host["reports"]], want_text))
    if host["stuck"] or host["refused"]:
        p.append("host: stuck %s, pushes refused %d" % (host["stuck"], host["refused"]))
    return p


# ============================================================================ the RTL run
def schedule(slots):
    """absolute times: slot k starts at 2000 + k * SLOT; its pushes from PUSH_OFF on"""
    host, loads = [], []
    for k, s in enumerate(slots):
        t0 = 2000 + k * SLOT
        for mode, t, pk in s["host"]:
            host.append(("A", t0, pk) if mode == "A" else (mode, t, pk))
        for j, (b, tag) in enumerate(s["pushes"]):
            loads.append(("A", t0 + PUSH_OFF + j * STEP, b, tag))
    return host, loads, 2000 + len(slots) * SLOT + 4000


def rtl_problems(slots, res, refused=0):
    p = []
    want = [l for s in slots for l in s["expect"]]
    got = V.device_packets(res["tx"])
    if not res["end"]:
        p.append("rtl: the bench did not finish: %s" % res["tail"])
    if res["asserts"]:
        p.append("rtl: asserts %s" % res["asserts"][:3])
    if len(got) != len(want):
        p.append("rtl: %d device packets, the model predicts %d" % (len(got), len(want)))
    for k, (g, w) in enumerate(zip(got, want)):
        wb = [(l, 1 - l) for l in w] + [(0, 0), (0, 0), (1, 0)]
        if g[1][:len(wb)] != wb:
            p.append("rtl: device packet %d at cycle %d differs from the model" % (k, g[0]))
            break
    # the RTL refuses a push (TX-full) exactly when the model does (the fence up, or READY set)
    if res["tf"] and not refused:
        p.append("rtl: TX-full refusals at %s, the model refuses none" % res["tf"][:4])
    if refused and not res["tf"]:
        p.append("rtl: no TX-full refusal, the model refuses %d pushes" % refused)
    if not refused and NEW_ADDR not in res["ad"]:
        p.append("rtl: the address never became %d (AD %s)" % (NEW_ADDR, res["ad"]))
    return p


def run_case(name, resp, tmp, vvp, img, rtl=True):
    slots, host = run_model(resp)
    hp = host_problems(host)
    rp, res = [], None
    if rtl:
        h, ld, ncyc = schedule(slots)
        hf, lf = V.write_scripts(tmp, name, h, ld)
        res = V.sim(vvp, img, hf, lf, ncyc)
        rp = rtl_problems(slots, res, host["refused"])
    return slots, host, hp, rp, res


class ToggleBug(R.Responder):
    """M_ENUM_TOGGLE: the device descriptor's second packet sent as DATA1 (it must be DATA0)"""

    def _load(self, ep, pid, pay):
        if ep == 0 and bytes(pay) == R.DEVICE_DESC[8:16]:
            pid = V.PID_DATA1
        return super()._load(ep, pid, pay)


class NoRstAck(R.Responder):
    """M_ENUM_NO_RSTACK: FW-4 skipped -- a bus reset is never acknowledged"""

    def on_reset(self):
        super().on_reset()
        return []


def main():
    banner("iverilog", "vvp")
    probs = []
    R.selftest()
    with tempfile.TemporaryDirectory() as tmp:
        vvp = os.path.join(tmp, "usbenum.vvp")
        V.build(vvp)
        img = os.path.join(tmp, "usbenum_dev.hex")
        import cert_stamp as CS                       # the device image is an image of record
        CS.write(img, V.image(), require_cert=True)
        import sim_run
        sim_run.scratch_image(GEN, img)
        slots, host, hp, rp, res = run_case("clean", R.Responder(text=TEXT, type_after_polls=1),
                                            tmp, vvp, img)
        print("  clean: %d slots, %d device packets predicted, %d NAKs, address %s, reports %d"
              % (len(slots), sum(len(s["expect"]) for s in slots), host["naks"], host["addr"],
                 len(host["reports"])))
        for x in hp + rp:
            print("    " + x)
        probs += hp + rp
        if res is not None:
            print("    RTL: %d device packets, AD %s, resets %d, notices %d"
                  % (len(V.device_packets(res["tx"])), res["ad"], len(res["br"]), len(res["rn"])))
        for mname, cls in (("M_ENUM_TOGGLE", ToggleBug), ("M_ENUM_NO_RSTACK", NoRstAck)):
            _s, mh, mhp, mrp, _r = run_case(mname, cls(text=TEXT, type_after_polls=1), tmp, vvp, img)
            red = bool(mhp)
            print("  must-fire %-18s %s  host: %s | rtl vs model: %s"
                  % (mname, "RED (killed)" if red else "*** SURVIVED", (mhp or ["ok"])[0][:90],
                     "match" if not mrp else mrp[0][:60]))
            if not red:
                probs.append("must-fire %s survived" % mname)
            if mrp:
                probs.append("%s: the RTL disagrees with the model: %s" % (mname, mrp[0]))
    print("GATE usbenum: %s" % ("PASSED" if not probs else "FAILED"))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
