"""ATtiny10 TPI signature reader. One continuous transaction per reset."""
import chip
import pe_isa as I

CLK, DATA, RESET, SAMPLE_STROBE = 9, 3, 10, 11
PINS = {2: ('PP', CLK), 3: ('OD', DATA), 4: ('PP', RESET)}


def lsb(byte):
    return [(byte >> i) & 1 for i in range(8)]


def pack(bits):
    return sum(b << i for i, b in enumerate(bits))


def frame(byte):
    data = lsb(byte)
    return [0] + data + [sum(data) % 2, 1, 1]


def transaction():
    # Ones mean release, including during the entire read turnaround.
    bits = [1] * 32  # enable: at least 16 clocks of mark after reset
    windows = {}

    def send(*values):
        for b in values:
            bits.extend(frame(b) + [1] * 4)

    def read(opcode, name):
        bits.extend(frame(opcode))
        # Leave TPIPCR at reset default. Allow for 128+2 idle clocks,
        # the reply, and ample idle before taking back the bus.
        start = len(bits)
        bits.extend([1] * 180)
        windows[name] = slice(start, len(bits))

    read(0x8F, 'TPIIR')                         # SLDCS 15
    send(0xE0, *int.to_bytes(0x1289AB45CDD888FF, 8, 'little'))  # SKEY
    bits.extend([1] * 160)
    read(0x80, 'TPISR1')                        # two polls of NVMEN
    read(0x80, 'TPISR2')
    send(0x68, 0xC0, 0x69, 0x3F)                # SSTPR low, high: 0x3FC0
    for name in ('manufacturer', 'id1', 'id2'):
        read(0x24, name)                        # SLD data, PR+
    send(0xC0, 0)                               # SSTCS TPISR: disable NVM
    bits.extend([1] * 32)
    return bits, windows


# All three lanes have the same timing grid, grouped into octets. The LOOP
# adds a small extension to the clock high time after every eighth bit.
LOOP_WAIT = 120
RESET_US = 1000
START = 1500 + 60 * RESET_US


def program(n, period):
    half = period // 2

    def level(pin, value, delay):
        return I.act(I.OP_LEVEL, pin, value, delay)

    def nop(delay):
        return level(I.PIN_NONE, 0, delay)

    def lane(pin, phase, body, clock=False):
        h = dict(pin=pin, clkpin=CLK if clock else I.PIN_NONE,
                 mode=1, t=period, dsched=60, dtol=120, order=I.ORDER_LSB)

        def words(base):
            if clock:
                w = [level(CLK, 1, 1000), level(RESET, 0, 500)]
            else:
                w = [level(pin, 1, 1000), nop(500 + phase)]
            # Stay quiet for 1 ms with reset asserted before clocking.
            w += [nop(900), I.act_loop(RESET_US * 60 // 1000, base + len(w), 100)]
            head = base + len(w)
            w += body + [I.act_loop(n, head, LOOP_WAIT)]
            if clock:
                w.append(level(RESET, 1, 1000))
            w.append(I.act(I.OP_REARM, 0, 0, 500))
            return w
        return h, words

    # The board's OD mapping turns data ones into high impedance. A third
    # lane samples the actual wire near the rising edge. DRIVE_SAMPLE writes
    # only to a spare, *unrouted* output, so it cannot affect TPIDATA.
    return chip.build({
        0: lane(RESET, 0, [level(CLK, 0, half), level(CLK, 1, half)] * 8, True),
        1: lane(DATA, 60, [I.act_shift_timed(DATA, period)]),
        2: lane(SAMPLE_STROBE, half + 40,
                [I.act_drive_sample(SAMPLE_STROBE, DATA, period, level=1)]),
    })


def transfer(bits, period):
    assert len(bits) % 8 == 0
    tx = [pack(bits[i:i+8]) for i in range(0, len(bits), 8)]
    image = program(len(tx), period)
    stride = 8 * period + LOOP_WAIT
    # Supply each byte about half an octet before its first bit is due.
    pushes = [(START - stride // 2 + i * stride, 0, b) for i, b in enumerate(tx)]
    result = chip.run(image, PINS, pushes, START + len(tx) * stride + 6000)
    print('TPI:', period, 'cycles/bit;', len(result.data), 'octets;', result.status)
    # The captured stream includes our own transmissions. Use their
    # low bits to check which end of a capture byte arrived first.
    def missed_lows(samples):
        return sum(bool(b & ~a) for a, b in zip(tx, samples))

    direct = result.data
    mirrored = bytes(I.bitrev8(b) for b in direct)
    capture = min((direct, mirrored), key=missed_lows)
    if missed_lows(capture):
        print('Readback mismatch on transmitted zeros')
    return [bit for b in capture for bit in lsb(b)]


def decode(rx, windows):
    values = {}
    for name, span in windows.items():
        samples = rx[span]
        # Synchronize to the start bit, not a presumed turnaround count.
        if 0 not in samples:
            print(name, 'no response')
            continue
        start = samples.index(0)
        reply = samples[start:start+12]
        byte = pack(reply[1:9])
        if reply != frame(byte):
            print(name, 'bad frame:', reply)
            continue
        print(name, '0x%02X after %d idle bits' % (byte, start))
        values[name] = byte
    keys = ('manufacturer', 'id1', 'id2')
    if all(k in values for k in keys):
        return bytes(values[k] for k in keys)
    return b''


def main():
    bits, windows = transaction()
    for period in (720, 960):
        rx = transfer(bits, period)
        sig = decode(rx, windows)
        if sig:
            break
        print('Incomplete read; sampled bus:', bytes(pack(rx[i:i+8]) for i in range(0, len(rx), 8)).hex())
    chip.result(signature=sig.hex().upper())


if __name__ == '__main__':
    main()
