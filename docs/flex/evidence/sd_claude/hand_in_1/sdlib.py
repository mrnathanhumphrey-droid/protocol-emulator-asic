"""SD card (native 1-bit bus) on the protocol emulator: program builders and decoders.

Three unclocked lanes share one time grid of T cycles per SD clock:
  lane 1  free-running clock on CLK (fall at grid+0, rise at grid+LOW)
  lane 0  CMD: commands as SHIFTI immediates (bits change TXPH after a fall), responses by self-timed SHIFTIN
  lane 2  DAT0: write data from TX queue 1, read data by self-timed SHIFTIN
All lanes are LSB-first, so every byte here is bit-reversed to get SD's MSB-first order.
"""
import pe_isa as I

CLK, CMD, DAT = I.UO1, 3, 4          # chip pins
T = 200                              # cycles per SD clock: 300 kHz
LOW = 130                            # clock low time
TXPH = 20                            # CMD bits change this long after a clock fall
RXPH = 120                           # sample phase of bit 0 of a byte (drifts to RXPH-35 at bit 7)
DTXPH = 5                            # DAT0 write: bit 0 changes this long after a fall (bit 7: 35 earlier)
DS, WL = 195, 40                     # 8*DS + WL = 8*T: a byte and its LOOP stay on the grid
assert 8 * DS + WL == 8 * T

PINS = {2: ("PP", CLK), 3: ("OD", CMD), 4: ("IN", DAT)}
PINS_WR = {2: ("PP", CLK), 3: ("OD", CMD), 4: ("OD", DAT)}

H_CMD = dict(pin=CMD, clkpin=15, mode=1, t=T, dsched=40, dtol=120)
H_CLK = dict(pin=CLK, clkpin=15, mode=1, t=T, dsched=20, dtol=60)
H_DAT = dict(pin=DAT, clkpin=15, mode=1, t=T, dsched=40, dtol=120)

rev = I.bitrev8


def crc7(data):
    c = 0
    for b in data:
        for i in range(7, -1, -1):
            fb = ((c >> 6) & 1) ^ ((b >> i) & 1)
            c = (c << 1) & 0x7F
            if fb:
                c ^= 0x09
    return c


def crc16(data):
    c = 0
    for b in data:
        c ^= b << 8
        for _ in range(8):
            c = ((c << 1) ^ 0x1021) & 0xFFFF if c & 0x8000 else (c << 1) & 0xFFFF
    return c


def cmd_bytes(idx, arg):
    b = [0x40 | idx, (arg >> 24) & 255, (arg >> 16) & 255, (arg >> 8) & 255, arg & 255]
    return b + [(crc7(b) << 1) | 1]


class P:
    """a lane's words, with image-wide word indices for branch targets"""

    def __init__(self, first):
        self.first, self.w, self.t = first, [], 0   # t: cycles from the lane's start (fixed-time parts only)

    def here(self):
        return self.first + len(self.w)

    def add(self, word, dt):
        self.w.append(word)
        self.t += dt

    def nop(self, d):
        while d > 0:
            x = d if d <= 1000 else (1000 if d - 1000 >= 20 else d - 500)
            self.add(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x), x)
            d -= x

    def level(self, pin, lv, d):
        self.add(I.act(I.OP_LEVEL, pin, lv, d), d)

    def release(self, pin, d):
        """READBIT: the lane stops driving the pin, so that the chip reads the wire and not its own output"""
        self.add(I.act(I.OP_READBIT, pin, 0, d), d)

    def clocks(self, n):
        """n clock periods of nothing, n = k*6 with a LOOP (2 words) when large"""
        if n >= 12 and n % 6 == 0 and n // 6 <= 255:
            h = self.here()
            self.add(I.act(I.OP_LEVEL, I.PIN_NONE, 0, 1000), 0)
            self.add(I.act_loop(n // 6, h, 200), n * T)
        else:
            self.nop(n * T)

    def command(self, idx, arg):
        for b in cmd_bytes(idx, arg):
            self.add(I.act_shifti(rev(b), CMD, T), 8 * T)

    def wait_low(self, pin, lv=0):
        """sample `pin` once a clock, 20 cycles after the phase this is entered at, until it reads `lv`;
        the next word is released at the entry phase, in the clock after that sample"""
        h = self.here()
        self.add(I.act(I.OP_LEVEL, I.PIN_NONE, 0, 20), 0)
        self.add(I.act_branch_bit(pin, 1 - lv, h, T - 20), 0)

    def wait_high(self, pin):
        self.wait_low(pin, 1)

    def rx(self, pin, n):
        """n bytes, one bit a clock, to the host"""
        while n > 0:
            k = min(n, 255)
            h = self.here()
            self.add(I.act_shiftin_timed(pin, DS, 8), 0)
            self.add(I.act_loop(k, h, WL), 8 * T * k)
            n -= k

    def response(self, nbytes):
        """after a command: release CMD, find the start bit, read the bits after it; ends at phase RXPH"""
        self.release(CMD, RXPH - TXPH)
        self.wait_low(CMD)
        self.rx(CMD, nbytes)

    def park(self):
        self.add(I.act(I.OP_REARM, 0, 0, 500), 0)


def clock_lane(first):
    return [I.act(I.OP_LEVEL, CLK, 0, LOW), I.act(I.OP_LEVEL, CLK, 1, T - LOW - 20), I.act(I.OP_REARM, 0, 1, 20)]


GAP = 2000 - (RXPH - TXPH)           # from the end of a response read back to the TX phase: 9.5 clocks


def init_image(acmd41_arg=0x40FF8000):
    """CMD0, CMD8, (CMD55, ACMD41) until ready, CMD2, CMD3. To the host: R7 6 bytes, then 12 bytes a poll
    (R1, R3), then R2 17 bytes, R6 6 bytes; each is the bits AFTER the start bit."""
    def lane0(first):
        p = P(first)
        p.level(CMD, 1, T + TXPH)
        p.clocks(120)
        p.command(0, 0)
        p.level(CMD, 1, 1000)
        p.nop(1000)
        p.command(8, 0x1AA)
        p.release(CMD, RXPH - TXPH)
        p.wait_low(CMD)
        p.add(I.act_shiftin_timed(CMD, DS, 8), 0)
        p.nop(WL)
        loop = p.here()
        p.rx(CMD, 5)                                  # the rest of R7 or of a not-ready R3
        p.clocks(1530)                                # 5.1 ms between polls, the clock running
        p.nop(GAP)
        p.command(55, 0)
        p.response(6)
        p.nop(GAP)
        p.command(41, acmd41_arg)
        p.release(CMD, RXPH - TXPH)
        p.wait_low(CMD)
        p.add(I.act_shiftin_timed(CMD, DS, 8), 0)     # 0 111111 ready, first bit in bit 0
        p.add(I.act_cmp_branch(0xFE, loop, WL, inv=True), 0)
        p.rx(CMD, 5)
        p.nop(GAP)
        p.command(2, 0)
        p.response(17)
        p.nop(GAP)
        p.command(3, 0)
        p.response(6)
        p.park()
        return p.w
    return {0: (H_CMD, lane0), 1: (H_CLK, clock_lane)}


def cmd_image(cmds, lead=60, marker=False):
    """a list of (index, argument, response bytes or 0) sent one after another, after waiting for DAT0 high.
    Every image starts with at least 48 idle clocks, which end any command frame that an earlier run cut short.
    marker: one byte of DAT0 (FF) to the host when DAT0 is high"""
    def lane0(first):
        p = P(first)
        p.level(CMD, 1, T + RXPH)
        p.clocks(lead)
        p.wait_high(DAT)
        if marker:
            p.rx(DAT, 1)
        p.nop(T - RXPH + TXPH)
        for idx, arg, n in cmds:
            p.command(idx, arg)
            if n:
                p.response(n)
                p.nop(GAP)
            else:
                p.level(CMD, 1, 1000)
                p.nop(1000)
        p.park()
        return p.w
    return {0: (H_CMD, lane0), 1: (H_CLK, clock_lane)}


WR_BYTES = 515                        # FE, 512 data, 2 CRC; the end bit is a LEVEL
WR_CLOCKS = 264                       # clock periods before the data lane starts to send


def write_image(block_arg, pattern=None):
    """CMD24 and its data block. To the host: R1 6 bytes; 3 bytes of DAT0 that hold the CRC status; FF when busy ends.
    The block comes from TX queue 1 (515 bytes: FE, the data, the CRC16), or, with `pattern` (4 bytes), it is those
    4 bytes 128 times, sent from the program itself with no pushes."""
    def lane0(first):
        p = P(first)
        p.level(CMD, 1, T + RXPH)
        p.clocks(60)
        p.wait_high(DAT)
        p.nop(T - RXPH + TXPH)
        p.command(24, block_arg)
        p.response(6)
        p.park()
        return p.w

    def lane2(first):
        p = P(first)
        p.nop(T + DTXPH)
        p.clocks(WR_CLOCKS)
        if pattern is None:
            n = WR_BYTES
            while n > 0:
                k = min(n, 255)
                h = p.here()
                p.add(I.act_shift_timed(DAT, DS, 8, q=1), 0)
                p.add(I.act_loop(k, h, WL), 8 * T * k)
                n -= k
        else:
            crc = crc16(bytes(pattern) * 128)
            p.add(I.act_shifti(rev(0xFE), DAT, T), 8 * T)
            h = p.here()
            for i, b in enumerate(pattern):
                p.add(I.act_shifti(rev(b), DAT, DS if i == 3 else T), 0)
            p.add(I.act_loop(128, h, WL), 32 * T * 128)
            p.add(I.act_shifti(rev(crc >> 8), DAT, T), 8 * T)
            p.add(I.act_shifti(rev(crc & 255), DAT, T), 8 * T)
        p.level(DAT, 1, RXPH - DTXPH)                 # the end bit; then sample from the same clock on
        p.rx(DAT, 3)
        p.wait_high(DAT)
        p.rx(DAT, 1)
        p.park()
        return p.w
    return {0: (H_CMD, lane0), 1: (H_CLK, clock_lane), 2: (H_DAT, lane2)}


WR_START = (T + DTXPH) + WR_CLOCKS * T   # lane 2's cycles before the first data byte, from the first dispatch


def read_image(block_arg, nbytes=515):
    """CMD17; the data lane finds the start bit on DAT0 and sends the 512 bytes, the CRC and one byte more"""
    def lane0(first):
        p = P(first)
        p.level(CMD, 1, T + RXPH)
        p.clocks(60)
        p.wait_high(DAT)
        p.nop(T - RXPH + TXPH)
        p.command(17, block_arg)
        p.level(CMD, 1, 500)
        p.park()
        return p.w

    def lane2(first):
        p = P(first)
        p.nop(T + RXPH)
        p.clocks(72)                                  # past the CMD lane's wait for DAT0 high
        p.wait_low(DAT)
        p.rx(DAT, nbytes)
        p.park()
        return p.w
    return {0: (H_CMD, lane0), 1: (H_CLK, clock_lane), 2: (H_DAT, lane2)}


def resp_bits(raw, nbits):
    """the chip's bytes for a response (bits after the start bit, first bit in bit 0) -> the response's bytes"""
    bits = [0]
    for b in raw:
        bits += [(b >> i) & 1 for i in range(8)]
    bits = bits[:nbits]
    return bytes(sum(bits[i + j] << (7 - j) for j in range(8)) for i in range(0, nbits, 8))


def r48_ok(r):
    return len(r) == 6 and (crc7(r[:5]) << 1 | 1) == r[5]
