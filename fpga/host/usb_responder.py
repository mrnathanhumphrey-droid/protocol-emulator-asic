"""The USB device's HOST-MCU side: the role the RP2040 plays on the real board (docs/HOST_FIRMWARE.md
FW-4..FW-7), written once, with no I/O, so the same object runs in simulation (test/run_usbenum.py
schedules its pushes) and on the bench (fpga/host/bench.py's live run feeds it the chip's receive
stream and sends its pushes). The chip is the locked v2.2 RTL with the device program of
test/usbdev.py; nothing here changes either.

WHAT THE CHIP DOES (src/project.v bundles 5-6, test/usbdev.py's program) and what is left to us:
  * the program receives every packet: a token as 4 bytes (80 PID a b), a SETUP's DATA0 as 12
    (80 C3 + 8 + CRC16), an OUT's zero-length DATA as 4 (80 PID + CRC16), and -- only after the
    chip sent our loaded packet -- the host's handshake as 2 (80 D2). It ACKs a good SETUP and a
    good zero-length OUT itself, answers an IN with our loaded packet when READY is set for that
    endpoint (the buffer's endpoint bit vs the token's ENDP[0]), else NAKs. No STALL exists;
    an OUT carrying data is never ACKed (so the HID descriptor has no output report).
  * we load ONE packet at a time on TX tag 3 (length byte with the endpoint bit, then the LINE
    bits: SYNC, PID, payload, CRC16, stuffed, NRZI -- we build all of it, DATA0/DATA1 included).
    READY sets when the load lands and clears only on the program's clear after the host's ACK,
    a reload, the hardware address commit, or a bus reset -- never on a SETUP, never by us. So
    the responder LOADS LAZILY: a packet is loaded only after an IN to its endpoint has been seen
    with nothing loaded (that IN was NAKed; the host retries it), so a stale packet can never sit
    READY in front of a new transfer. Cost: one NAK per packet (Windows retries every 1 ms).
  * tag 2 carries control: 0x01 acknowledges a bus reset (FW-4: until then tag-3 and pending-
    address writes are refused), 1aaaaaaa writes the pending address (FW-6: the hardware commits
    it on the ACK of the status ZLP, or on a token to that address).

THE DEVICE we present: a USB 1.1 low-speed HID boot keyboard, VID 0x1209 / PID 0x0001 (pid.codes'
test PID, as bench_progs.UsbDesc8), self-powered, no remote wakeup (FW-7: bmAttributes 0xC0,
bMaxPower 0), no strings (every string index 0), one interface, EP1 IN interrupt 8 bytes every
10 ms, an input-only boot-keyboard report (no LED output report: see above). After
SET_CONFIGURATION it types `text` once: each character a press report, then a release.
"""
from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _p in (os.path.join(ROOT, "test"), os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import pe_isa as I                       # noqa: E402
import run_usbbuf as B                   # noqa: E402
import run_usbrx as U                    # noqa: E402
import usbdev as V                       # noqa: E402

PID_OUT, PID_IN, PID_SETUP = V.PID_OUT, V.PID_IN, V.PID_SETUP
PID_DATA0, PID_DATA1, PID_ACK, PID_NAK = V.PID_DATA0, V.PID_DATA1, V.PID_ACK, V.PID_NAK
TOKENS = (PID_OUT, PID_IN, PID_SETUP)
MAXP = 8                                 # low speed: EP0 and EP1 max packet 8

VID, PID_ = 0x1209, 0x0001

#: the HID boot-keyboard report descriptor, INPUT ONLY (HID 1.11 Appendix B.1 without its LED output
#: items): 8 modifier bits, 1 reserved byte, 6 key codes 0..101
REPORT_DESC = bytes([
    0x05, 0x01,        # Usage Page (Generic Desktop)
    0x09, 0x06,        # Usage (Keyboard)
    0xA1, 0x01,        # Collection (Application)
    0x05, 0x07,        #   Usage Page (Key Codes)
    0x19, 0xE0,        #   Usage Minimum (224)
    0x29, 0xE7,        #   Usage Maximum (231)
    0x15, 0x00,        #   Logical Minimum (0)
    0x25, 0x01,        #   Logical Maximum (1)
    0x75, 0x01,        #   Report Size (1)
    0x95, 0x08,        #   Report Count (8)
    0x81, 0x02,        #   Input (Data, Variable, Absolute): the modifier byte
    0x95, 0x01,        #   Report Count (1)
    0x75, 0x08,        #   Report Size (8)
    0x81, 0x01,        #   Input (Constant): the reserved byte
    0x95, 0x06,        #   Report Count (6)
    0x75, 0x08,        #   Report Size (8)
    0x15, 0x00,        #   Logical Minimum (0)
    0x25, 0x65,        #   Logical Maximum (101)
    0x05, 0x07,        #   Usage Page (Key Codes)
    0x19, 0x00,        #   Usage Minimum (0)
    0x29, 0x65,        #   Usage Maximum (101)
    0x81, 0x00,        #   Input (Data, Array): the key codes
    0xC0,              # End Collection
])

DEVICE_DESC = bytes([
    18, 0x01,          # bLength, DEVICE
    0x10, 0x01,        # bcdUSB 1.10 (no device qualifier asked)
    0x00, 0x00, 0x00,  # class / subclass / protocol: per interface
    MAXP,              # bMaxPacketSize0
    VID & 0xFF, VID >> 8, PID_ & 0xFF, PID_ >> 8,
    0x00, 0x01,        # bcdDevice 1.00
    0, 0, 0,           # iManufacturer, iProduct, iSerialNumber: none
    1,                 # bNumConfigurations
])

_CFG_BODY = bytes([
    # interface 0: HID, boot subclass, keyboard
    9, 0x04, 0, 0, 1, 0x03, 0x01, 0x01, 0,
    # HID 1.11, country 0, one report descriptor
    9, 0x21, 0x11, 0x01, 0x00, 1, 0x22, len(REPORT_DESC) & 0xFF, len(REPORT_DESC) >> 8,
    # EP1 IN, interrupt, 8 bytes, 10 ms
    7, 0x05, 0x81, 0x03, MAXP, 0x00, 10,
])
CONFIG_DESC = bytes([9, 0x02, (9 + len(_CFG_BODY)) & 0xFF, (9 + len(_CFG_BODY)) >> 8,
                     1, 1, 0, 0xC0, 0]) + _CFG_BODY     # FW-7: self-powered, 0 mA
HID_DESC = _CFG_BODY[9:18]

#: ASCII -> (modifier, HID usage) for the characters the demo types
_SHIFT = 0x02


def keycode(ch):
    if "a" <= ch <= "z":
        return 0, 0x04 + ord(ch) - ord("a")
    if "A" <= ch <= "Z":
        return _SHIFT, 0x04 + ord(ch) - ord("A")
    if "1" <= ch <= "9":
        return 0, 0x1E + ord(ch) - ord("1")
    table = {"0": (0, 0x27), "\n": (0, 0x28), " ": (0, 0x2C), "-": (0, 0x2D), ".": (0, 0x37),
             "!": (_SHIFT, 0x1E), "?": (_SHIFT, 0x38), "'": (0, 0x34), ",": (0, 0x36)}
    if ch in table:
        return table[ch]
    raise ValueError("no key for %r" % ch)


#: (12-25, Nathan's pick: draft A) THE NOTE THE CHIP TYPES for the B17 demo: written by Claude (the
#: Anthropic model working as agent 2 on this project), to Jane Street, in its own words
JS_NOTE = ("Hi Jane Street. I'm Claude, an AI model made by Anthropic, one of the AI agents Nathan "
           "Humphrey built this chip with. I wrote proofs and tests and ran this bench with him. "
           "The chip is typing this.")


def reports_for(text):
    out = []
    for ch in text:
        mod, key = keycode(ch)
        out.append(bytes([mod, 0, key, 0, 0, 0, 0, 0]))
        out.append(bytes(8))
    return out


def data_line(pid, payload):
    """the line bits of a DATA packet (SYNC, PID, payload, CRC16; stuffed, NRZI)"""
    return B.line_bits(V.data(pid, list(payload)))


def token_fields(b2, b3):
    """(addr, ep) of a token from its two bytes after the PID; None if its CRC5 fails"""
    addr = b2 & 0x7F
    ep = (b2 >> 7) | ((b3 & 0x07) << 1)
    if V.token(PID_IN, addr, ep)[2:] != [b2, b3]:
        return None
    return addr, ep


class Responder:
    """feed(byte) / on_reset() -> pushes [(byte, tag)] to send to the chip, in order.
    `log` keeps every decision (what a record and the sim judge read)."""

    def __init__(self, text="PE chip\n", type_after_polls=3, polls_per_report=2):
        self.text = text
        self.polls_per_report = polls_per_report   # EP1 polls a key report takes (2 = the fastest)
        self.type_after_polls = type_after_polls
        self.log = []
        self._reset_state()
        self.resets = 0

    # ------------------------------------------------------------------ state
    def _reset_state(self):
        self.addr = 0                    # the address the chip answers
        self.pend_addr = None            # written on tag 2, not yet committed
        self.configured = False
        self.ep0 = []                    # queued EP0 packets: [(pid, payload)]
        self.ep1 = []                    # queued key reports (payloads)
        self.tog1 = PID_DATA0            # EP1's next toggle
        self.loaded = None               # (ep, pid, payload) loaded and not yet taken
        self.polls = 0                   # EP1 INs seen since configured
        self.since = 0                   # EP1 INs since the last report was taken (the typing pace)
        self.typed = False
        self._buf = []                   # receive-stream bytes not yet parsed
        self._want = 4                   # bytes the program's next receive takes
        self._ctx = "TOP"                # what that receive is
        self._last_tok = None            # (pid, addr, ep)

    def on_reset(self):
        """a bus-reset notice (RX kind 5): acknowledge it (FW-4); the chip has emptied its buffer
        and set the address to 0"""
        self.resets += 1
        self._reset_state()
        self.log.append(("reset", self.resets))
        return V.ctl(I.CTL_RST_ACK)

    # ------------------------------------------------------------------ the stream
    def feed(self, byte):
        self._buf.append(byte & 0xFF)
        out = []
        while True:
            if self._ctx == "AFTER_IN":
                # the program receives the host's handshake only after it SENT our packet; a token
                # otherwise. The handshake is 80 D2 (a host never ACKs anything else)
                if len(self._buf) < 2:
                    break
                if self._buf[1] == PID_ACK:
                    self._buf = self._buf[2:]
                    out += self._acked()
                    self._ctx, self._want = "TOP", 4
                    continue
                self._ctx, self._want = "TOP", 4
            if len(self._buf) < self._want:
                break
            pk, self._buf = self._buf[:self._want], self._buf[self._want:]
            out += self._packet(pk)
        return out

    def _packet(self, pk):
        ctx = self._ctx
        if ctx == "TOP":
            pid = pk[1]
            f = token_fields(pk[2], pk[3]) if pid in TOKENS else None
            self._last_tok = (pid, f[0], f[1]) if f else None
            if f and self.pend_addr is not None and f[0] == self.pend_addr:
                self._commit("token")                  # trigger 2: a token to the pending address
            if pid == PID_SETUP:
                self._ctx, self._want = "SETUP_DATA", 12
            elif pid == PID_OUT:
                self._ctx, self._want = "OUT_DATA", 4
            elif pid == PID_IN:
                self._ctx, self._want = "AFTER_IN", 2
                return self._in(f)
            else:
                self._ctx, self._want = "TOP", 4
                self.log.append(("unexpected", list(pk)))
            return []
        self._ctx, self._want = "TOP", 4
        if ctx == "SETUP_DATA":
            return self._setup(pk)
        if ctx == "OUT_DATA":
            # a status stage (zero-length OUT): the control transfer is over, even if the host
            # read fewer packets than queued (Windows' first 64-byte read takes one)
            self.log.append(("out_zlp", pk[1]))
            if self._last_tok and self._ours(self._last_tok[1:]) and self._last_tok[2] == 0:
                self.ep0 = []
            return []
        return []

    def _ours(self, f):
        return f is not None and f[0] in (self.addr,) + (() if self.pend_addr is None else (self.pend_addr,))

    # ------------------------------------------------------------------ control
    def _setup(self, pk):
        tok = self._last_tok
        pay = pk[2:10]
        if pk[1] != PID_DATA0 or U.crc16(pay) != pk[10:12] or not tok or not self._ours(tok[1:]):
            self.log.append(("setup_ignored", list(pk)))
            return []                                  # not ACKed by the chip: the host retries
        if self.loaded and self.loaded[0] == 0:
            self.log.append(("setup_over_loaded", self.loaded[1]))
        rt, rq = pay[0], pay[1]
        wv, wi, wl = pay[2] | pay[3] << 8, pay[4] | pay[5] << 8, pay[6] | pay[7] << 8
        self.log.append(("setup", rt, rq, wv, wi, wl))
        out = []
        self.ep0 = []
        if rt & 0x80:                                  # device-to-host: a data stage
            d = self._in_data(rt, rq, wv, wl)
            self._queue_in(d, wl)
        else:
            if rt == 0x00 and rq == 0x05:              # SET_ADDRESS (FW-6): pending address first
                self.pend_addr = wv & 0x7F
                out += V.ctl(I.ctl_pending_addr(self.pend_addr))
            elif rt == 0x00 and rq == 0x09:            # SET_CONFIGURATION
                self.configured = wv & 0xFF != 0
                self.tog1, self.polls = PID_DATA0, 0
            self.ep0 = [(PID_DATA1, b"")]              # the status stage: a ZLP DATA1
        return out

    def _in_data(self, rt, rq, wv, wl):
        if rq == 0x06:                                 # GET_DESCRIPTOR
            typ, _idx = wv >> 8, wv & 0xFF
            return {0x01: DEVICE_DESC, 0x02: CONFIG_DESC, 0x21: HID_DESC,
                    0x22: REPORT_DESC}.get(typ, b"")   # strings, qualifier, others: empty
        if rq == 0x00:                                 # GET_STATUS: self-powered (bit 0) for the device
            return bytes([1 if rt == 0x80 else 0, 0])
        if rq == 0x08:                                 # GET_CONFIGURATION
            return bytes([1 if self.configured else 0])
        if rt == 0xA1 and rq == 0x01:                  # HID GET_REPORT
            return bytes(8)
        return b""

    def _queue_in(self, d, wl):
        d = bytes(d[:wl])
        chunks = [d[k:k + MAXP] for k in range(0, len(d), MAXP)] or [b""]
        if len(d) % MAXP == 0 and 0 < len(d) < wl:
            chunks.append(b"")                         # a full last packet short of wLength: end with a ZLP
        tog = PID_DATA1
        for c in chunks:
            self.ep0.append((tog, c))
            tog = PID_DATA0 if tog == PID_DATA1 else PID_DATA1

    # ------------------------------------------------------------------ IN, loads, ACKs
    def _in(self, f):
        if not self._ours(f):
            return []
        _addr, ep = f
        if self.loaded is not None:
            return []                                  # a load is out; this IN takes it or is NAKed
        if ep == 0 and self.ep0:
            pid, pay = self.ep0[0]
            return self._load(0, pid, pay)
        if ep == 1 and self.configured:
            self.polls += 1
            self.since += 1
            if not self.typed and self.polls >= self.type_after_polls:
                self.ep1 = reports_for(self.text)
                self.typed = True
                self.log.append(("typing", self.text))
            if self.ep1 and not self.ep0 and self.since >= self.polls_per_report - 1:
                return self._load(1, self.tog1, self.ep1[0])
        return []

    def _load(self, ep, pid, pay):
        self.loaded = (ep, pid, bytes(pay))
        self.log.append(("load", ep, pid, bytes(pay).hex()))
        return V.load(data_line(pid, pay), ep)

    def _acked(self):
        """the host ACKed the packet the chip just sent (the program clears READY)"""
        if self.loaded is None:
            self.log.append(("ack_unloaded",))
            return []
        ep, pid, pay = self.loaded
        self.loaded = None
        self.log.append(("acked", ep, pid, pay.hex()))
        if ep == 0:
            if self.ep0:
                self.ep0.pop(0)
            if not self.ep0 and self.pend_addr is not None:
                self._commit("ack")                    # trigger 1: the status ZLP's ACK
        else:
            self.ep1.pop(0)
            self.since = 0
            self.tog1 = PID_DATA0 if pid == PID_DATA1 else PID_DATA1
        return []

    def _commit(self, how):
        self.addr, self.pend_addr = self.pend_addr, None
        self.log.append(("address", self.addr, how))


def selftest():
    """the encoders against the spec's own numbers"""
    assert len(DEVICE_DESC) == 18 and len(CONFIG_DESC) == 34, (len(DEVICE_DESC), len(CONFIG_DESC))
    assert CONFIG_DESC[2] == 34 and HID_DESC[0] == 9 and HID_DESC[1] == 0x21
    assert len(REPORT_DESC) == 45, len(REPORT_DESC)
    assert len(reports_for(JS_NOTE)) == 2 * len(JS_NOTE)          # every character has a key
    assert token_fields(*V.token(PID_SETUP, 0, 0)[2:]) == (0, 0)
    assert V.token(PID_SETUP, 0, 0)[2:] == [0x00, 0x10]            # USB 2.0's published SETUP to 0
    assert token_fields(*V.token(PID_IN, 5, 1)[2:]) == (5, 1)
    for pid, pay in ((PID_DATA1, DEVICE_DESC[:8]), (PID_DATA0, bytes(8)), (PID_DATA1, b"")):
        assert len(data_line(pid, pay)) <= I.USB_BUF_MAX_BITS
    return True


if __name__ == "__main__":
    print("usb_responder selftest:", selftest())
