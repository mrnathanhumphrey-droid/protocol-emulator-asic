"""ATtiny10 TPI signature reader. One continuous transaction per reset."""
import chip
import pe_isa as I

CLK, DATA, RESET = 9, 3, 10
UNROUTED = 5  # OD headers require a uio clock pin, even for manual shifts
SIGNATURE = ('manufacturer', 'id1', 'id2')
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
    for name in SIGNATURE:
        read(0x24, name)                        # SLD data, PR+
    send(0xC0, 0)                               # SSTCS TPISR: disable NVM
    bits.extend([1] * 32)
    return bits, windows


# Both lanes run on the same time grid. Assert reset, wait 1 ms, then
# clock eight bits per loop iteration. Include the loop instruction in the
# last bit's time so that TPICLK remains periodic even across octets.
RESET_TICKS = 60  # units of 1000 cycles at 60 MHz
START = 1500 + 1000 * RESET_TICKS
LOOP_WAIT = 120


def program(n, period):
    half = period // 2

    def level(pin, value, delay):
        return I.act(I.OP_LEVEL, pin, value, delay)

    def header(pin, clkpin, mode):
        return dict(pin=pin, clkpin=clkpin, mode=mode, t=period,
                    dsched=60, dtol=120, order=I.ORDER_LSB)

    def lane(prefix, octet, suffix):
        def words(base):
            w = list(prefix)
            w += [level(I.PIN_NONE, 0, 900),
                  I.act_loop(RESET_TICKS, base + len(w), 100)]
            w += octet + [I.act_loop(n, base + len(w), LOOP_WAIT)]
            return w + suffix + [I.act(I.OP_REARM, 0, 0, 500)]
        return words

    # The clock lane samples DATA on each TPICLK rise. The OD lane
    # changes DATA about 1 us after the fall, leaving ~5 us to settle.
    # Both SHIFT (manual) and DRIVE_SAMPLE take one word per bit.
    clocks, shifts = [], []
    for i in range(8):
        overhead = LOOP_WAIT if i == 7 else 0
        clocks.append(level(CLK, 0, half))
        clocks.append(I.act_drive_sample(CLK, DATA, half - overhead, level=1))
        shifts.append(I.act(I.OP_SHIFT, DATA, 0, period - overhead, count=7))

    return chip.build({
        0: (header(CLK, I.PIN_NONE, 1),
            lane([level(CLK, 1, 1000), level(RESET, 0, 500)],
                 clocks, [level(RESET, 1, 1000)])),
        1: (header(DATA, UNROUTED, 0),
            lane([level(DATA, 1, 1000), level(I.PIN_NONE, 0, 560)],
                 shifts, [])),
    })


def transfer(bits, period):
    assert len(bits) % 8 == 0
    tx = [pack(bits[i:i+8]) for i in range(0, len(bits), 8)]
    image = program(len(tx), period)
    stride = 8 * period
    # Supply each byte about half an octet before its first bit is due.
    pushes = [(START - stride // 2 + i * stride, 0, b) for i, b in enumerate(tx)]
    result = chip.run(image, PINS, pushes, START + len(tx) * stride + 6000)
    print('TPI:', period, 'cycles/bit;', len(result.data), 'octets;', result.status)
    if len(result.data) != len(tx) or result.status:
        return []
    return [bit for b in result.data for bit in lsb(b)]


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
    if not ((values.get('TPISR1', 0) | values.get('TPISR2', 0)) & 2):
        print('NVMEN not confirmed')
    elif all(k in values for k in SIGNATURE):
        return bytes(values[k] for k in SIGNATURE)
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
