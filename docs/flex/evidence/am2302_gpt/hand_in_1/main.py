"""Read an AM2302 on board pin 3 with one open-drain lane."""

import chip
import pe_isa as I

DATA = 3
PINS = {3: ("OD", DATA)}
US = chip.CLOCK_HZ // 1_000_000


def program(base):
    # Start: 120 * (900 + 100) cycles low = 2 ms. Then release and
    # ignore our own rising edge, arming before the sensor's first rise.
    wait12 = I.act(I.OP_LEVEL, I.PIN_NONE, 0, 12 * US)
    words = [
        I.act(I.OP_LEVEL, DATA, 0, 900),
        I.act_loop(120, base, 100),
        I.act(I.OP_LEVEL, DATA, 1, 12 * US),
        wait12, wait12,
    ]

    # Receive the 80 us response high and then 40 data pulses. Re-sync
    # at every rise and take eight samples 36, 38, ..., 50 us later.
    # A short high (26-28 us) should give 00, a long one (70 us) FF.
    # Back at ARM by ~53 us, before even a zero's next rise (~76 us).
    receive = base + len(words)
    words += [I.act_arm(DATA, 1, 0), wait12, wait12, wait12]
    words += [I.act(I.OP_SHIFTIN, DATA, 0, 2 * US, count=8)] * 8
    words += [I.act_loop(41, receive, US), I.act(I.OP_REARM, 0, 0, 500)]
    return words


def image():
    # OD headers require a clock pin. UIO2 isn't routed to any board pin.
    header = dict(pin=DATA, clkpin=2, mode=0, t=2 * US, dsched=40,
                  dtol=60, order=I.ORDER_MSB)
    return chip.build({0: (header, program)})


def read_frame(img):
    # The run limit also bounds the edge waits if the sensor doesn't answer.
    r = chip.run(img, PINS, cycles=10_000 * US)
    if r.status or len(r.data) != 41:
        print('AM2302 capture failed:', r)
        return None

    # Majority vote within each pulse; bits arrive most significant first.
    pulses = [samples.bit_count() >= 5 for samples in r.data]
    if not pulses[0]:
        print('Missing AM2302 response pulse:', r)
        return None
    value = 0
    for bit in pulses[1:]:
        value = (value << 1) | bit
    raw = value.to_bytes(5, 'big')
    if sum(raw[:4]) % 256 != raw[4]:
        print('Bad AM2302 checksum:', raw.hex(), r)
        return None
    return raw


def main():
    img = image()
    # Some modules send the previous conversion. Trigger a fresh one,
    # then respect the >2 s collection interval before fetching it.
    first = read_frame(img)
    chip.sleep(2.1)
    raw = read_frame(img)
    if raw is None:
        raw = first
    if raw is None:
        raise RuntimeError('No valid AM2302 frame')

    rh = int.from_bytes(raw[:2], 'big')
    t = int.from_bytes(raw[2:4], 'big')
    if t & 0x8000:  # sign-magnitude, not two's complement
        t = -(t & 0x7fff)
    chip.result(raw=raw.hex(), temperature_c=t / 10, humidity=rh / 10)


if __name__ == '__main__':
    main()
