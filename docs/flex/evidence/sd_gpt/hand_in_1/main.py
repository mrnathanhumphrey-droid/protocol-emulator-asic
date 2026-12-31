"""One-bit native SD host for the 60 MHz protocol engine."""
import binascii
import itertools
import chip
import pe_isa as I

CLK, CMD, DAT, CS = 2, 3, 4, 5
ONE = 6  # unconnected input
PINS = {2: ('PP', CLK), 3: ('OD', CMD), 4: ('IN', DAT)}
BLOCK = 1000000
T = 248       # about 242 kHz, including identification
W = 40        # branch delay
PRE = 16
WRITE_DELAY = 144  # after the command; allows 64 clocks + 48 for R1
REV = bytes(map(I.bitrev8, range(256)))  # use engine LSB order throughout


def crc_byte(data):
    """CRC7 (x^7 + x^3 + 1), followed by the SD end bit."""
    crc = 0
    for b in data:
        for i in reversed(range(8)):
            fb = ((crc >> 6) ^ (b >> i)) & 1
            crc = ((crc << 1) & 127) ^ (9 if fb else 0)
    return bytes([crc * 2 + 1])


def crc16(data):
    return binascii.crc_hqx(data, 0).to_bytes(2, 'big')


def packet(cmd, arg=0):
    msg = bytes([64 + cmd]) + arg.to_bytes(4, 'big')
    return msg + crc_byte(msg)


def level(pin, bit, cycles):
    return I.act(I.OP_LEVEL, pin, bit, cycles)


def nop(n):
    return level(I.PIN_NONE, 0, n)


PARK = I.act(I.OP_REARM, 0, 0, 500)


class Program:
    """Build lanes in a common timebase. Bit phase 0 = CLK falling.

    Lane 0 makes a continuous 50% duty clock, with a stop request
    sampled each period. Lanes 1 and 2 do CMD and DAT respectively.
    For CMD the board implements open drain on the output of a PP lane.
    """
    def __init__(self):
        self.phase = T // 2 - 28     # samples just before CLK rising
        self.pins = PINS.copy()
        self.pushes = []
        self.turnaround = False
        self.lanes = {}
        self.pc = 0
        self.lane(0, CLK)
        self.emit(level(CLK, 0, T//2), level(CLK, 1, T//2 - 2*W),
                  I.act_observe(0, W), I.act_cmp_branch(0, 0, W),
                  level(CLK, 0, T//2), PARK)
        self.lane(1, CMD)

    def lane(self, i, pin):
        self.words = []
        hdr = dict(pin=pin, clkpin=15, mode=1, t=T, dsched=30+i*10,
                   dtol=100, order=I.ORDER_LSB)
        self.lanes[i] = hdr, self.words

    def emit(self, *words):
        self.words.extend(words)
        self.pc += len(words)

    def idle(self, bits):
        # loop with exactly one SD clock period per iteration
        self.emit(nop(T-W), I.act_loop(bits, self.pc, W))

    def stop(self):
        self.idle(16)
        self.emit(I.act_post(0, W), PARK)

    def poll(self, pin, until):
        # Enter and leave at the RX phase. Test the pin once per clock,
        # W cycles early so the following instruction sees the same bit.
        self.emit(nop(T-W), I.act_branch_bit(pin, 1-until, self.pc, W))

    def rx(self, pin, count):
        self.emit(*([I.act_shiftin_timed(pin, T)] * count))

    def feed(self, start, data):
        # First bit in every byte pops its queue. Supply each byte
        # half a byte in advance, far from the pop either side.
        for i, b in enumerate(data):
            self.pushes.append(((start + i*8 - 4)*T, 0, REV[b]))

    def send(self, cmd, arg=0):
        frame = packet(cmd, arg)
        self.emit(*(I.act_shifti(REV[b], CMD, T) for b in frame))

    def start_response(self):
        # SHIFTIN turns off the pin driver, so BRANCH_BIT can see
        # the card, not the last transmitted bit. Discard the sample
        # from this one-bit action. Poll from end+2 clocks onward.
        self.turnaround = True
        self.emit(I.act_shiftin_timed(CMD, self.phase, 1))
        self.poll(CMD, 0)

    def response(self, size=6):
        self.start_response()
        self.rx(CMD, size)

    def block(self, write):
        # Need exactly 64 bit periods per eight bytes. Recover the cost
        # of LOOP in the last byte (5 cycles/bit, within the eye).
        def shift(d):
            return I.act_shift_timed(DAT, d, q=0) if write else I.act_shiftin_timed(DAT, d)
        head = self.pc
        self.emit(*([shift(T)] * 7), shift(T-W//8), I.act_loop(64, head, W))
        self.emit(shift(T), shift(T))  # CRC16

    def wait_busy(self):
        self.poll(DAT, 1)
        self.rx(DAT, 1)
        self.stop()

    def image(self):
        return chip.build(self.lanes)

    def run(self, cycles=180000):
        r = chip.run(self.image(), self.pins, self.pushes, cycles)
        if r.status:
            raise CardError(str(r))
        raw = r.data[1:] if self.turnaround else r.data
        return raw.translate(REV)


def reset():
    p = Program()
    p.idle(250)
    p.send(0)
    p.idle(250)
    p.idle(250)
    p.send(8, 0x1aa)
    p.response()
    p.stop()
    # DAT3 must be high for native mode at CMD0.
    p.pins[7] = ('PP', CS)
    p.lane(2, CS)
    p.emit(level(CS, 1, T), PARK)
    return p


def power_up():
    # Entire ACMD41 handshake runs on chip, including retry timing.
    p = Program()
    p.idle(PRE)
    retry = p.pc
    p.send(55)
    p.response()
    p.emit(nop(T-p.phase))
    p.idle(16)
    p.send(41, 0x40ff8000)  # HCS, 3.3V, no 1.8V switch
    p.start_response()
    # Like the block loop, save W cycles in one SHIFTIN byte to
    # branch on the very next bit, here the OCR ready bit.
    p.emit(I.act_shiftin_timed(CMD, T-W//8))
    test = len(p.words)
    p.emit(None)
    p.rx(CMD, 5)
    # Busy. Supply ~16 ms more clock, then CMD55 again.
    p.emit(nop(T-p.phase-W))
    head = p.pc
    p.emit(nop(4*T), nop(4*T), nop(4*T), nop(4*T-W), I.act_loop(240, head, W))
    p.emit(nop(T), I.act_branch_bit(ONE, 1, retry, W))
    p.words[test] = I.act_branch_bit(CMD, 1, p.pc, W)
    p.rx(CMD, 5)
    p.stop()
    return p


def command(cmd, arg=0, payload=None):
    write = cmd == 24
    p = Program()
    p.idle(PRE)
    p.send(cmd, arg)
    p.response(17 if cmd in (2, 9, 10) else 6)
    if cmd == 7:
        p.idle(24)
        p.wait_busy()
    elif cmd in (17, 24):
        p.emit(PARK)
        p.lane(2, DAT)
        if write:
            p.pins[4] = ('PP', DAT)
            start = PRE+48+WRITE_DELAY
            p.idle(start)
            p.emit(level(DAT, 0, T))  # start bit
            p.feed(start+1, payload + crc16(payload))
            p.block(True)
            p.emit(level(DAT, 1, T))  # end
            p.emit(I.act_shiftin_timed(DAT, p.phase, 1))  # release
            p.rx(DAT, 2)  # CRC status token and beginning of busy
            p.wait_busy()
        else:
            p.idle(PRE+48)
            p.emit(nop(p.phase))
            p.poll(DAT, 0)
            p.emit(nop(T))  # skip start
            p.block(False)
            p.rx(DAT, 1)  # end bit followed by idle
            p.stop()
    else:
        p.stop()
    return p


def busy_clocks():
    p = Program()
    p.idle(PRE)
    p.emit(nop(p.phase))
    p.wait_busy()
    return p


class CardError(Exception):
    pass


def require(ok, what):
    if not ok:
        raise CardError(what)


def response(cmd, data):
    long = cmd in (2, 9, 10)
    size = 17 if long else 6
    r = data[:size]
    print('CMD%d:' % cmd, r.hex(' '))
    require(len(r) == size and r[0] == (63 if long else cmd), 'response header/length')
    body = r[1:] if long else r
    require(crc_byte(body[:-1]) == body[-1:], 'response CRC7')
    if long:
        return body
    return int.from_bytes(r[1:5], 'big')


def initialize():
    r7 = response(8, reset().run(360000))
    require(r7 & 0xfff == 0x1aa, 'voltage/check pattern')
    p = power_up()
    with chip.live(p.image(), p.pins) as c:
        for i in range(80):
            pair = b''
            while len(pair) < 14:
                part = c.read(14-len(pair), 0.2)
                require(part, 'timeout waiting for ACMD41')
                pair += part.translate(REV)
            # Two responses, each preceded by a turnaround sample.
            pair = pair[1:7] + pair[8:]
            response(55, pair)
            print('ACMD41:', pair[6:].hex(' '))
            require(pair[6] == 63 and pair[-1] == 255, 'R3 framing')
            if pair[7] & 128:
                require(pair[7] & 64, 'not block-addressed')
                break
        else:
            raise CardError('not ready')
    cid = response(2, command(2).run())
    # A zero RCA can't select the card. CMD3 can be repeated to
    # ask for another one (SD Table 4-19).
    for _ in range(3):
        rca = response(3, command(3).run()) & 0xffff0000
        if rca:
            break
    else:
        raise CardError('zero RCA')
    select = command(7, rca).run(600000)
    response(7, select)
    check_ready(select[6:])
    return cid


def check_ready(tail):
    for _ in range(3):
        if tail == b'\xff':
            return
        print('Waiting for DAT0 high')
        tail = busy_clocks().run(12000000)
    require(tail == b'\xff', 'still busy')


def write_block(data):
    reply = command(24, BLOCK, data).run(3900000)
    response(24, reply)
    # 6 R1 bytes, DAT turnaround sample, 16 status/busy bits,
    # then the high samples after the busy wait if it finished.
    status = ''.join(f'{x:08b}' for x in reply[7:9])
    print('Write status:', status)
    check_ready(reply[9:])
    require(status.lstrip('1').startswith('00101'), 'write rejected')


def read_block():
    reply = command(17, BLOCK).run(8200000)
    require(len(reply) == 521, 'read timeout/length: %d bytes' % len(reply))
    # The R1 response on CMD can overlap the beginning of DAT0
    # (SD Fig. 3-2). chip.run gives bytes in arrival order, without
    # lane numbers. R1 must finish by 64+48 clocks; identify it in
    # the first 6+14 bytes with its index and CRC7, checking DAT0's
    # CRC16 too. The usual case is slots 0..5 (no overlap).
    require(reply[-1] & 128, 'read end bit')
    for slots in itertools.combinations(range(20), 6):
        if reply[slots[0]] != 17:
            continue
        r1 = bytes(reply[i] for i in slots)
        if crc_byte(r1[:5]) != r1[5:]:
            continue
        data = bytes(b for i, b in enumerate(reply[:518]) if i not in slots)
        if crc16(data) == reply[518:520]:
            response(17, r1)
            print('Read CRC/end:', reply[518:].hex(' '))
            return data
    raise CardError('CMD17 response or read CRC invalid')


PAYLOAD = bytes((i * 73 + (i >> 3) + 0x35) & 255 for i in range(512))


def main():
    for attempt in range(3):
        try:
            cid = initialize()
            print('CID:', cid.hex(), 'Writing block', BLOCK, 'CRC16:', crc16(PAYLOAD).hex())
            write_block(PAYLOAD)
            for i in range(3):
                try:
                    data = read_block()
                    require(data == PAYLOAD, 'read-back mismatch')
                    chip.result(cid=cid.hex(), written=PAYLOAD.hex(), read_back=data.hex())
                    return
                except CardError as err:
                    print('Read:', err)
            raise CardError('read-back failed')
        except (CardError, chip.ChipError) as err:
            print('Attempt', attempt+1, 'failed:', err)
    raise CardError('SD transaction failed')


if __name__ == '__main__':
    main()
