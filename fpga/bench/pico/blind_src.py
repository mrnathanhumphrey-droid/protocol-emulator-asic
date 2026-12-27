# blind_src.py -- the Pico 2 as the HIDDEN SIGNAL SOURCE of the blind inference test (fpga/host/blind.py).
# MicroPython 1.29, RP2350 (150 MHz). The PC imports this same file (rp2 / machine absent), so the signals
# simulated and the signals on the bench come from one code. Desk-written 12-26; NOT YET RUN ON THE PICO.
#
# ONE TRIAL = one 32-bit seed. trial(seed) picks the KIND, its timing, its data and which of the three
# wires carries what, and returns the wire pattern plus the answer. On the bench the Pico draws the seed
# from its hardware random source, plays the pattern in a loop, and tells nobody until `reveal`.
#
# THE KINDS: ws2812, dshot, uart, uart_crc, spi, i2c; and two DECOYS the chip has no class for: sent, noise.
# Every signal is a list of (levels, length): the three wires' levels together, held for `length` PIO
# cycles (6.667 ns). One PIO program plays them all.
#
# WIRING (three wires, once for every trial): GP13 / GP14 / GP15 (Pico pins 17 / 19 / 20, LEFT side), GND pin 18.
# All three pins are outputs and are never driven by the chip while the Pico plays.
try:
    import rp2
    from machine import Pin, mem32
    import time
except ImportError:                     # imported on the PC
    rp2 = None

PIO_HZ = 150_000_000
FIRST_PIN = 13                          # GP13, GP14, GP15 = source wires 0, 1, 2
OVERHEAD = 3                            # PIO cycles a segment costs beyond its x (see `player`)
MIN_SEG = 6                             # the shortest segment: 40 ns (2.4 chip cycles)
KINDS = ("ws2812", "dshot", "uart", "uart_crc", "spi", "i2c", "sent", "noise")
DECOYS = ("sent", "noise")


class Rng:
    """xorshift32, the same numbers on the Pico and the PC"""

    def __init__(self, seed):
        self.x = (seed & 0xFFFFFFFF) or 1
        for _ in range(8):
            self.next()

    def next(self):
        x = self.x
        x ^= (x << 13) & 0xFFFFFFFF
        x ^= x >> 17
        x ^= (x << 5) & 0xFFFFFFFF
        self.x = x
        return x

    def rng(self, lo, hi):
        """a whole number in lo..hi, both included"""
        return lo + (self.next() >> 4) % (hi - lo + 1)

    def pick(self, seq):
        return seq[self.rng(0, len(seq) - 1)]

    def octaves(self, lo, hi):
        """lo..hi with every octave about equally likely (a rate has no natural linear scale)"""
        n = 0
        while (lo << (n + 1)) <= hi:
            n += 1
        a = lo << self.rng(0, n)
        return min(hi, self.rng(a, 2 * a - 1))


# ---- CRC, one bit at a time (width 8 or 16) ----------------------------------------------------------
def crc_of(data, width, poly, init, xorout, refl):
    """MSB-first register; refl = the bytes go in LSB first and the result is bit-reversed (Rocksoft
    refin = refout). -> the CRC's bytes in the order they are sent (refl: low byte first)"""
    top, mask, r = 1 << (width - 1), (1 << width) - 1, init
    for b in data:
        for i in range(8):
            d = (b >> i) & 1 if refl else (b >> (7 - i)) & 1
            r = ((r << 1) & mask) ^ (poly if ((r & top) != 0) != (d != 0) else 0)
    if refl:
        v = 0
        for i in range(width):
            v |= ((r >> i) & 1) << (width - 1 - i)
        r = v
    r ^= xorout
    if width == 8:
        return [r]
    return [r & 0xFF, r >> 8] if refl else [r >> 8, r & 0xFF]


def draw_crc(g, widths, may_reflect):
    w = g.pick(widths)
    m = (1 << w) - 1
    return dict(width=w, poly=(g.next() >> 3) & m | 1, init=g.next() >> 5 & m, xorout=g.next() >> 5 & m,
                refl=bool(may_reflect and g.next() >> 9 & 1))


def draw_frames(g, n, L, crc):
    """n frames of L, L + 1, L, ... bytes on the wire, the CRC (if any) inside the length"""
    out = []
    for k in range(n):
        total = L + (1 if k % 3 == 1 else 0)
        body = [g.next() >> 7 & 0xFF for _ in range(total - (crc["width"] // 8 if crc else 0))]
        if crc:
            body = body + crc_of(body, crc["width"], crc["poly"], crc["init"], crc["xorout"], crc["refl"])
        out.append(body)
    return out


class Segs:
    """the pattern in ONE block, a word a segment (length << 3 | levels). A list of pairs does not work on the Pico:
    beside the recorder's buffer its thousands of small objects leave no 2 KB hole in the heap (measured 12-26)"""
    CAP = 9000

    def __init__(self):
        from array import array
        self.a, self.n = array("I", bytes(4 * self.CAP)), 0

    def __len__(self):
        return self.n

    def __getitem__(self, i):
        i = i + self.n if i < 0 else i
        if not 0 <= i < self.n:
            raise IndexError
        return self.a[i] & 7, self.a[i] >> 3

    def __setitem__(self, i, v):
        self.a[i + self.n if i < 0 else i] = v[1] << 3 | v[0]

    def append(self, v):
        self.a[self.n] = v[1] << 3 | v[0]
        self.n += 1

    def __iadd__(self, more):
        for v in more:
            self.append(v)
        return self


# ---- the wire patterns. Each returns (segments, answer); levels are bit masks of LOGICAL wires ------
def one_wire(s):
    return s                                # (a level is already 0 or 1, on logical wire 0)


def gen_ws2812(g):
    """widths drawn inside the older WS2812B table AND SK6812's; 2 pixels, random colours
    (the chip's store holds ~100 bits: a 2-pixel frame is always whole in it, a 3-pixel one ~4 times in 10)"""
    t0h, t1h = g.rng(40, 62), g.rng(98, 112)            # 267..413 ns / 653..747 ns
    t0l, t1l = g.rng(114, 146), g.rng(68, 89)           # 760..973 ns / 453..593 ns
    leds = [(g.next() >> 5) & 0xFFFFFF for _ in range(2)]
    s = Segs()
    for c in leds:
        for k in range(23, -1, -1):
            s += [(1, t1h), (0, t1l)] if c >> k & 1 else [(1, t0h), (0, t0l)]
    s[-1] = (0, s[-1][1] + g.rng(45_000, 60_000))
    return one_wire(s), dict(t0h=t0h, t1h=t1h, t0l=t0l, t1l=t1l, data=leds)


def gen_dshot(g):
    rate = g.pick((150, 300, 600))
    bit = {150: 1000, 300: 500, 600: 250}[rate]
    bit += g.rng(-(bit // 50), bit // 50)               # the sender's clock, within 2 %
    t0h, t1h = bit * 3 // 8, bit * 3 // 4
    words, s = [], Segs()
    for _ in range(8):
        v = (g.rng(48, 2047) << 1) | (g.next() >> 9 & 1)
        words.append((v << 4) | ((v ^ (v >> 4) ^ (v >> 8)) & 0xF))
    gap = g.rng(8, 40) * bit
    for w in words:
        for k in range(15, -1, -1):
            h = t1h if w >> k & 1 else t0h
            s += [(1, h), (0, bit - h)]
        s[-1] = (0, s[-1][1] + gap)
    return one_wire(s), dict(rate=rate, bit=bit, t0h=t0h, t1h=t1h, data=words)


def uart_segs(frames, bit, gap_bits):
    s = Segs()
    for f in frames:
        for b in f:
            s.append((0, bit))
            for i in range(8):
                s.append((b >> i & 1, bit))
            s.append((1, bit))
        s.append((1, gap_bits * bit))
    return one_wire(s)


def gen_uart(g, with_crc=False):
    bit = g.octaves(60, 2500)                           # 2.5 MBd .. 60 kBd, any rate between (a chip delay
    #                                                     is at most 1,023 cycles: slower needs another program)
    crc = draw_crc(g, (8, 16), True) if with_crc else None
    L = g.rng(3, 5) if with_crc else g.rng(3, 6)
    fr = draw_frames(g, 24, L, crc)
    return uart_segs(fr, bit, g.rng(24, 40)), dict(bit=bit, frame=L, crc=crc, data=fr)


def gen_spi(g):
    """logical wires: 0 = SCK, 1 = MOSI, 2 = CS (active low); data changes just after the change edge"""
    mode, H = g.rng(0, 3), g.octaves(50, 375)           # SCK 1.5 MHz .. 200 kHz
    cpol, cpha = mode >> 1, mode & 1
    crc = draw_crc(g, (8, 16), False) if g.next() >> 9 & 1 else None
    L = g.rng(3, 5)
    fr = draw_frames(g, 40, L, crc)
    gap, sk, mo, s = g.rng(12, 40) * H, cpol, 0, Segs()

    def hold(n, cs):
        s.append((sk | mo << 1 | cs << 2, n))
    hold(gap, 1)
    for f in fr:
        bits = [b >> (7 - i) & 1 for b in f for i in range(8)]
        if cpha == 0:
            hold(MIN_SEG, 0)
            for i, b in enumerate(bits):
                mo = b
                hold(H - MIN_SEG, 0)
                sk = 1 - cpol
                hold(H, 0)
                sk = cpol
                hold(MIN_SEG, 0)
        else:
            hold(H, 0)
            for b in bits:
                sk = 1 - cpol
                hold(MIN_SEG, 0)
                mo = b
                hold(H - MIN_SEG, 0)
                sk = cpol
                hold(H, 0)
        hold(H, 0)
        hold(gap, 1)
    return s, dict(mode=mode, half=H, frame=L, crc=crc, data=fr)


def gen_i2c(g):
    """logical wires: 0 = SCL, 1 = SDA; each frame START .. STOP, every byte acknowledged"""
    H = g.octaves(195, 750)                             # SCL 385 kHz .. 100 kHz (Fast mode's low time)
    crc = draw_crc(g, (8,), False) if g.next() >> 9 & 1 else None
    L = g.rng(3, 5)
    fr = draw_frames(g, 40, L, crc)
    gap, s = g.rng(12, 40) * H, Segs()
    s.append((3, gap))
    for f in fr:
        s.append((1, H))                                # START: SDA falls, SCL high
        for b in f:
            for i in range(9):
                d = b >> (7 - i) & 1 if i < 8 else 0    # the ninth bit: ACK
                prev = s[-1][0] >> 1 & 1
                s += [(prev << 1, H // 4), (d << 1, H - H // 4), (d << 1 | 1, H)]
        prev = s[-1][0] >> 1 & 1
        s += [(prev << 1, H // 4), (0, H - H // 4), (1, H), (3, gap)]    # STOP: SDA rises, SCL high
    return s, dict(half=H, frame=L, crc=crc, data=fr)


SENT_CRC4 = (0, 13, 7, 10, 14, 3, 9, 4, 1, 12, 6, 11, 15, 2, 8, 5)


def gen_sent(g):
    """DECOY: SAE J2716 frames, tick 2.7..3.3 us, random status and data"""
    tick, s = g.rng(405, 495), Segs()
    for _ in range(8):
        nib = [g.next() >> 9 & 15 for _ in range(6)]
        c = 5
        for n in nib + [0]:
            c = SENT_CRC4[c] ^ n
        for n in [56, 12 + (g.next() >> 9 & 15)] + [12 + d for d in nib] + [12 + c]:
            s += [(0, 5 * tick), (1, (n - 5) * tick)]
    return one_wire(s), dict(tick=tick)


def gen_noise(g):
    """DECOY: one wire changing at random times, 0.5 .. 16 us apart, no bit period at all"""
    s = Segs()
    for k in range(400):
        s.append((k & 1, g.octaves(75, 2400)))
    return one_wire(s), dict()


GEN = dict(ws2812=gen_ws2812, dshot=gen_dshot, uart=gen_uart, uart_crc=lambda g: gen_uart(g, True),
           spi=gen_spi, i2c=gen_i2c, sent=gen_sent, noise=gen_noise)
N_WIRES = dict(spi=3, i2c=2)
PERMS = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))


def trial(seed, kind=None):
    """-> (segments [(levels of source wires 0..2, PIO cycles)], answer). kind = a PRACTICE trial of one kind;
    None = the blind draw. Logical wire k goes out on source wire perm[k]; an unused wire sits at a level."""
    g = Rng(seed)
    drawn = g.pick(KINDS)
    kind = kind or drawn
    perm, rest = g.pick(PERMS), g.rng(0, 3)
    segs, ans = GEN[kind](g)
    n = N_WIRES.get(kind, 1)
    idle = 0
    for k in range(n, 3):
        idle |= (rest >> (k - 1) & 1) << perm[k]
    m = 0                                   # in place, no second copy
    for i in range(len(segs)):
        lv, ln = segs[i]
        v = idle
        for k in range(n):
            v |= (lv >> k & 1) << perm[k]
        if m and segs[m - 1][0] == v:
            segs[m - 1] = (v, segs[m - 1][1] + ln)
        else:
            segs[m] = (v, ln)
            m += 1
    segs.n = m
    ans.update(kind=kind, seed=seed, wires=list(perm[:n]))
    return segs if rp2 else list(segs), ans


def words(segs):
    """one 32-bit word a segment: bits 2..0 the levels, bits 31..3 the PIO count"""
    out = []
    for lv, n in segs:
        if n < MIN_SEG:
            raise ValueError("segment %d PIO cycles < %d" % (n, MIN_SEG))
        out.append((n - OVERHEAD) << 3 | lv)
    return out


if rp2 is not None:
    @rp2.asm_pio(out_init=(rp2.PIO.OUT_LOW,) * 3, out_shiftdir=rp2.PIO.SHIFT_RIGHT, autopull=True,
                 pull_thresh=32, fifo_join=rp2.PIO.JOIN_TX)
    def player():
        # out pins (1) + out x (1) + x + 1 turns of jmp = x + 3 cycles a segment. autopull refills the OSR
        # during the jmp turns. TO BE MEASURED on the DSLogic before any trial counts: pulse_sweep.py's
        # count was one cycle out until it was measured (12-15).
        wrap_target()
        out(pins, 3)
        out(x, 29)
        label("cnt")
        jmp(x_dec, "cnt")
        wrap()

PIO0_BASE, FDEBUG, TXF0, DMA_BASE = 0x50200000, 0x008, 0x010, 0x50000000


class Source:
    """on the Pico: s = Source(); s.start(); ... ; s.reveal(); s.stop()"""

    def __init__(self):
        self.ans = None

    def start(self, seed=None, kind=None):
        """seed None = the blind draw: from the hardware random source. Only a COMMITMENT is printed: the
        sha256 of the answer's text behind 16 random bytes (without them 2^32 seeds could be tried)"""
        import binascii
        import gc
        import hashlib
        import json
        import os
        import uctypes
        gc.threshold(60000)
        from array import array
        blind = seed is None
        if blind:
            seed = int.from_bytes(os.urandom(4), "little")
        gc.collect()
        segs, ans = trial(seed, None if blind else kind)
        self.buf, n = segs.a, len(segs)
        for i in range(n):                      # words(), in place
            self.buf[i] -= OVERHEAD << 3
        segs = None
        self.ans = binascii.hexlify(os.urandom(16)).decode() + " " + json.dumps(ans)
        ans = None
        gc.collect()
        self.sm = rp2.StateMachine(0, player, freq=PIO_HZ, out_base=Pin(FIRST_PIN))
        self.data, self.ctl = rp2.DMA(), rp2.DMA()
        self.head = array("I", [uctypes.addressof(self.buf)])
        self.data.config(read=self.buf, write=PIO0_BASE + TXF0, count=n, trigger=False,
                         ctrl=self.data.pack_ctrl(size=2, inc_read=True, inc_write=False, treq_sel=0,
                                                  chain_to=self.ctl.channel))
        self.ctl.config(read=self.head, write=DMA_BASE + 0x40 * self.data.channel + 0x03C, count=1,
                        trigger=False, ctrl=self.ctl.pack_ctrl(size=2, inc_read=False, inc_write=False))
        self.sm.active(1)
        self.data.active(1)
        time.sleep_ms(2)
        mem32[PIO0_BASE + FDEBUG] = 1 << 24
        print("BLIND playing " + binascii.hexlify(hashlib.sha256(self.ans.encode()).digest()).decode())

    def stop(self):
        """-> prints whether the pattern ever stalled (a stalled trial does not count)"""
        stall = mem32[PIO0_BASE + FDEBUG] >> 24 & 1
        self.sm.active(0)
        self.ctl.active(0)
        self.data.active(0)
        self.ctl.close()
        self.data.close()
        for p in range(3):
            Pin(FIRST_PIN + p, Pin.OUT).value(0)
        self.buf = None
        print("BLIND stopped stall %d" % stall)

    def reveal(self):
        print("BLIND answer " + self.ans)
