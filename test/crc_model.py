"""crc_model -- THE GOLDEN MODEL of the programmable CRC unit (opcode 15, `CRC`; Nathan
12-06, docs/CRC_DESIGN.md). The RTL (src/pe_engine.v, the `crc_*` block) is judged
against it byte for byte on the wire by test/run_crc.py.

The unit sees BYTES IN WIRE ORDER (bit 0 = the first bit on the wire, the way `l_tx`
and the RX accumulator hold them) and folds each one in SERIALLY, one bit per cycle,
first wire bit first -- exactly the RTL's 8-cycle fold:

    reflected (dir 1):   fb = crc[0] ^ b;     crc = (crc >> 1) ^ (fb ? poly : 0)
    MSB-first (dir 0):   fb = crc[W-1] ^ b;   crc = ((crc << 1) ^ (fb ? poly : 0)) & mask

so a reflected CRC is programmed with the REFLECTED polynomial (CRC-32: 0xEDB88320) and an
MSB-first CRC with the normal one (CRC-16/CCITT: 0x1021). On an LSB-first lane a reflected
CRC sees the data bytes as pushed; on an MSB-first lane an MSB-first CRC sees them MSB
first -- the two conventional pairings.

EMIT / CHECK (byte k = 0, 1, ...), in wire order, from the register:
    reflected:  crc[8k+7 : 8k]
    MSB-first:  bit-reverse of crc[W-1-8k -: 8]   (the CRC's MSB goes out first)
each XORed with 0xFF when xorout is set. Bytes emitted or checked are NOT folded in.
Index arithmetic is the RTL's: the byte is crc[8*sel +: 8] with sel = k (reflected) or
(W/8 - 1 - k) mod 4 (MSB-first), so an index past the width reads a zero byte (pe_isa
refuses a count past W/8).

The self-test (run this file) checks the bit-serial model against an independent
table-free reference and the published check values over "123456789":
    CRC-32 (reflected 0xEDB88320, init ones, xorout ones)     0xCBF43926
    CRC-8/SMBUS (0x07, MSB-first, init 0, no xorout)          0xF4
    CRC-16/CCITT-FALSE (0x1021, MSB-first, init FFFF, none)   0x29B1
    CRC-32C (reflected 0x82F63B78, init ones, xorout ones)    0xE3069283
and that emit-then-check of a frame through the model round-trips.
"""
from __future__ import annotations

import sys

#: width codes (START's 2-bit field) -> bits
WIDTHS = {0: 8, 1: 16, 2: 32}
WCODE = {v: k for k, v in WIDTHS.items()}


def bitrev8(b: int) -> int:
    return int("{:08b}".format(b & 0xFF)[::-1], 2)


class Crc:
    """The unit's architectural state and its four operations."""

    def __init__(self, width=32, poly=0, reflected=True, init_ones=False, xorout=False):
        if width not in WCODE:
            raise ValueError("width %r: one of 8, 16, 32" % (width,))
        self.width = width
        self.mask = (1 << width) - 1
        if poly & ~self.mask:
            raise ValueError("poly 0x%X wider than %d bits" % (poly, width))
        self.poly = poly
        self.reflected = bool(reflected)
        self.init_ones = bool(init_ones)
        self.xorout = bool(xorout)
        self.start()

    # ---- the operations ------------------------------------------------------
    def start(self):
        """START: load the initial value, accumulation on, no emit / check pending."""
        self.crc = self.mask if self.init_ones else 0
        self.acc = True
        self.idx = 0
        self.bad = False

    def fold_bit(self, b: int):
        w = self.width
        top = (self.crc >> (w - 1)) & 1
        fb = ((self.crc & 1) if self.reflected else top) ^ (b & 1)
        sh = (self.crc >> 1) if self.reflected else (self.crc << 1)
        self.crc = (sh ^ (self.poly if fb else 0)) & self.mask

    def fold_wire_byte(self, byte: int):
        """one byte in wire order, its bit 0 first (the RTL's 8 fold cycles)"""
        for i in range(8):
            self.fold_bit((byte >> i) & 1)

    def out_byte(self, k: int) -> int:
        """byte k of the CRC, in wire order, xorout applied (the RTL's staged byte)"""
        nb = self.width // 8
        sel = k % 4 if self.reflected else (nb - 1 - k) % 4
        seg = (self.crc >> (8 * sel)) & 0xFF
        wire = seg if self.reflected else bitrev8(seg)
        return wire ^ (0xFF if self.xorout else 0x00)

    def emit(self, n=None):
        """the next n bytes the lane transmits (wire order), from byte self.idx"""
        n = self.width // 8 if n is None else n
        out = [self.out_byte(self.idx + k) for k in range(n)]
        self.idx += n
        return out

    def check(self, rx_wire_bytes):
        """compare received wire-order bytes with the CRC's; returns CRC_OK"""
        self.bad = False
        for k, b in enumerate(rx_wire_bytes):
            if (b & 0xFF) != self.out_byte(self.idx + k):
                self.bad = True
        self.idx += len(rx_wire_bytes)
        return not self.bad

    def value(self) -> int:
        """the conventional CRC value (register ^ xorout), for the check-value self-test"""
        return self.crc ^ (self.mask if self.xorout else 0)


def lane_wire(data, msb_lane: bool):
    """data bytes (as pushed) -> wire-order bytes on a lane of that order"""
    return [bitrev8(b) if msb_lane else b & 0xFF for b in data]


def run_frame(cfg: dict, data, msb_lane: bool):
    """-> (the wire-order data bytes, the wire-order CRC bytes) for one frame"""
    c = Crc(**cfg)
    wire = lane_wire(data, msb_lane)
    for b in wire:
        c.fold_wire_byte(b)
    return wire, c.emit()


# ---- an independent reference (byte-wise, the textbook form) ---------------------
def ref_crc(data, width, poly_normal, refin, refout, init, xorout):
    """the Rocksoft model: poly in NORMAL form, refin / refout reflect input / output"""
    mask = (1 << width) - 1
    crc = init & mask
    top = 1 << (width - 1)
    for byte in data:
        if refin:
            byte = bitrev8(byte)
        crc ^= byte << (width - 8)
        for _ in range(8):
            crc = ((crc << 1) ^ poly_normal) & mask if crc & top else (crc << 1) & mask
    if refout:
        crc = int("{:0{w}b}".format(crc, w=width)[::-1], 2)
    return crc ^ xorout


def reflect(v, width):
    return int("{:0{w}b}".format(v, w=width)[::-1], 2)


#: the three published checks: (name, model cfg, lane is MSB-first, Rocksoft params, check)
CHECKS = (
    ("CRC-32", dict(width=32, poly=0xEDB88320, reflected=True, init_ones=True, xorout=True),
     False, (32, 0x04C11DB7, True, True, 0xFFFFFFFF, 0xFFFFFFFF), 0xCBF43926),
    ("CRC-8/SMBUS", dict(width=8, poly=0x07, reflected=False, init_ones=False, xorout=False),
     True, (8, 0x07, False, False, 0x00, 0x00), 0xF4),
    ("CRC-16/CCITT-FALSE", dict(width=16, poly=0x1021, reflected=False, init_ones=True,
                                xorout=False),
     True, (16, 0x1021, False, False, 0xFFFF, 0x0000), 0x29B1),
    # 12-07: run_crc's q_reconf arm uses it (iSCSI / SCTP / ext4)
    ("CRC-32C", dict(width=32, poly=0x82F63B78, reflected=True, init_ones=True, xorout=True),
     False, (32, 0x1EDC6F41, True, True, 0xFFFFFFFF, 0xFFFFFFFF), 0xE3069283),
)
CHECK_DATA = b"123456789"


def self_test() -> list:
    probs = []
    for name, cfg, msb, rk, want in CHECKS:
        c = Crc(**cfg)
        for b in lane_wire(CHECK_DATA, msb):
            c.fold_wire_byte(b)
        got = c.value()
        ref = ref_crc(CHECK_DATA, *rk)
        print("  %-19s model 0x%0*X  reference 0x%0*X  published 0x%0*X  %s"
              % (name, cfg["width"] // 4, got, cfg["width"] // 4, ref, cfg["width"] // 4,
                 want, "ok" if got == ref == want else "***"))
        if not got == ref == want:
            probs.append("%s: model 0x%X, reference 0x%X, published 0x%X" % (name, got, ref, want))
        # the emitted bytes, read back as a wire, are the CRC in the protocol's own order:
        # reflected -> LSB byte first, LSB first; MSB-first -> MSB byte first, MSB first
        wire = c.emit()
        bits = [(b >> i) & 1 for b in wire for i in range(8)]
        w = cfg["width"]
        val = sum(bit << i for i, bit in enumerate(bits)) if cfg["reflected"] else \
            sum(bit << (w - 1 - i) for i, bit in enumerate(bits))
        if val != want:
            probs.append("%s: the emitted wire reads 0x%X, want 0x%X" % (name, val, want))
        # check passes on the true bytes, fails on a one-bit flip (non-vacuity)
        c2 = Crc(**cfg)
        for b in lane_wire(CHECK_DATA, msb):
            c2.fold_wire_byte(b)
        if not c2.check(wire):
            probs.append("%s: CHECK refused the model's own CRC" % name)
        c3 = Crc(**cfg)
        for b in lane_wire(CHECK_DATA, msb):
            c3.fold_wire_byte(b)
        if c3.check([wire[0] ^ 0x10] + wire[1:]):
            probs.append("%s: CHECK passed a corrupted CRC" % name)
    # every width x direction x init x xorout against the reference, on random frames
    import random
    rnd = random.Random(15)
    n = 0
    for w in (8, 16, 32):
        for refl in (False, True):
            for ones in (False, True):
                for xo in (False, True):
                    for _ in range(20):
                        pn = rnd.getrandbits(w) | 1
                        data = bytes(rnd.getrandbits(8) for _ in range(rnd.randint(1, 12)))
                        c = Crc(w, reflect(pn, w) if refl else pn, refl, ones, xo)
                        for b in lane_wire(data, not refl):
                            c.fold_wire_byte(b)
                        m = (1 << w) - 1
                        ref = ref_crc(data, w, pn, refl, refl, m if ones else 0, m if xo else 0)
                        n += 1
                        if c.value() != ref:
                            probs.append("w%d refl%d ones%d xo%d poly 0x%X: model 0x%X ref 0x%X"
                                         % (w, refl, ones, xo, pn, c.value(), ref))
    print("  %d random frames (every width x direction x init x xorout) agree with the "
          "reference: %s" % (n, "yes" if not probs else "NO"))
    return probs


if __name__ == "__main__":
    print("crc_model self-test")
    p = self_test()
    for x in p:
        print("  *** " + x)
    print("  CRC MODEL: %s" % ("PASSED" if not p else "FAILED"))
    sys.exit(1 if p else 0)
