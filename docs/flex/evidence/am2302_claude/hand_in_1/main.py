"""Read an AM2302 (DHT22) on board pin 3 with the protocol emulator.

The chip pulls the data line low for a few milliseconds (the start signal),
releases it and then samples the line every 5 us for about 7.4 ms.  The
samples come back as bytes; the pulse widths are decoded here.

The AM2302 answers a start signal with the measurement it made at the
PREVIOUS start signal, so one execution reads the sensor two or three times,
more than 2 s apart, and reports the last reading it took.
"""
import sys

import chip
import pe_isa as I

BOARD_PIN = 3            # the sensor's data line
CHIP_PIN = 3             # uio[3]
CLK = chip.CLOCK_HZ      # 60 MHz
GAP_S = 2.1              # the sensor wants more than 2 s between transfers
RUN_CYCLES = 1_800_000   # 30 ms: start pulse, 7.4 ms of samples, time for the bytes to drain
MAX_ATTEMPTS = 9
PINS = {BOARD_PIN: ("OD", CHIP_PIN)}


def start_words(first, pin, loops):
    """The start signal: the line low for sum(n) * 1200 cycles (n * 20 us)."""
    w = []
    for n in loops:
        head = first + len(w)
        w.append(I.act(I.OP_LEVEL, pin, 0, 1000))
        w.append(I.act_loop(n, head, 200))
    return w


def image_a(loops=(120,), d=267, wait=33, clk=CHIP_PIN):
    """Open-drain lane; one sample per SHIFTIN action, every d + wait cycles."""
    pin = CHIP_PIN

    def words(first):
        w = start_words(first, pin, loops)
        w.append(I.act(I.OP_LEVEL, pin, 1, d))                  # release: the pull-up takes the line high
        for _ in range(6):                                      # 6 * 248 samples = 186 bytes
            head = first + len(w)
            w.append(I.act(I.OP_SHIFTIN, pin, 0, d, count=8))
            w.append(I.act_loop(248, head, wait))
        w.append(I.act(I.OP_REARM, 0, 0, 500))                  # park, line released
        return w

    hdr = dict(pin=pin, clkpin=clk, mode=0, t=300, dsched=40, dtol=60, order=I.ORDER_LSB)
    return chip.build({0: (hdr, words)}), (d + wait) * 1e6 / CLK


def image_b(loops=(120,), d=300, wait=33):
    """Push-pull lane without a clock (the board pin is open drain anyway);
    self-timed SHIFTIN, 8 samples an action."""
    pin = CHIP_PIN

    def words(first):
        w = start_words(first, pin, loops)
        w.append(I.act(I.OP_LEVEL, pin, 1, d))
        head = first + len(w)
        w.append(I.act_shiftin_timed(pin, d, 8))
        w.append(I.act_loop(186, head, wait))
        w.append(I.act(I.OP_REARM, 0, 0, 500))
        return w

    hdr = dict(pin=pin, clkpin=I.PIN_NONE, mode=1, t=300, dsched=40, dtol=60, order=I.ORDER_LSB)
    return chip.build({0: (hdr, words)}), (8 * d + wait) / 8.0 * 1e6 / CLK


STRATEGIES = [                                       # all three ways work in the simulator
    ("A", image_a, dict()),
    ("B", image_b, dict()),
    ("A2", image_a, dict(clk=2)),                    # uio[2] is not connected to anything
    ("A-long", image_a, dict(loops=(200, 200))),     # an 8 ms start signal
    ("B-long", image_b, dict(loops=(200, 200))),
]


# ---------------------------------------------------------------- decoding

def to_samples(data, msb_first):
    out = []
    for b in data:
        for i in range(8):
            out.append((b >> (7 - i if msb_first else i)) & 1)
    return out


def to_runs(samples):
    runs = []
    for s in samples:
        if runs and runs[-1][0] == s:
            runs[-1][1] += 1
        else:
            runs.append([s, 1])
    return runs


def frame_ok(b):
    if len(b) != 5 or ((b[0] + b[1] + b[2] + b[3]) & 0xFF) != b[4]:
        return False
    if not any(b):
        return False
    hum = (b[0] << 8) | b[1]
    tmp = ((b[2] & 0x7F) << 8) | b[3]
    return hum <= 1000 and tmp <= 1250


def decode_samples(samples, period_us):
    """The sensor's frame from line samples: answer low, answer high, then 40 times
    (low 50 us, high 26 us = 0 or 70 us = 1), a last low, then idle high."""
    runs = to_runs(samples)
    if runs and runs[0][0] == 0:
        runs = runs[1:]                      # the tail of our own start signal
    highs = [n for k, (lv, n) in enumerate(runs) if lv == 1 and 0 < k < len(runs) - 1]
    lows = [n for k, (lv, n) in enumerate(runs) if lv == 0]
    if len(highs) < 40:
        return None
    windows = [highs[-40:]]
    if len(highs) > 41:
        windows.append(highs[1:41])
    for h in windows:
        thresholds = [48.0 / period_us]
        if max(h) >= min(h) + 2:
            thresholds.append((min(h) + max(h)) / 2.0)
        if lows:
            thresholds.append(sorted(lows)[len(lows) // 2] * 0.96)
        for thr in thresholds:
            bits = [1 if n > thr else 0 for n in h]
            b = [0] * 5
            for k, bit in enumerate(bits):
                b[k // 8] = (b[k // 8] << 1) | bit
            if frame_ok(b):
                return bytes(b)
    return None


def median3(samples):
    """Removes one-sample glitches."""
    out = list(samples)
    for k in range(1, len(samples) - 1):
        out[k] = 1 if samples[k - 1] + samples[k] + samples[k + 1] >= 2 else 0
    return out


def decode(data, period_us):
    for filt in (False, True):
        for msb_first in (False, True):
            samples = to_samples(data, msb_first)
            if filt:
                samples = median3(samples)
            frame = decode_samples(samples, period_us)
            if frame is not None:
                return frame
    return None


def convert(frame):
    hum = ((frame[0] << 8) | frame[1]) / 10.0
    t = (((frame[2] & 0x7F) << 8) | frame[3]) / 10.0
    if frame[2] & 0x80:
        t = -t
    return t, hum


# ---------------------------------------------------------------- one transfer

def transfer(strategy):
    name, make, kw = strategy
    try:
        img, period_us = make(**kw)
        r = chip.run(img, PINS, cycles=RUN_CYCLES)
    except Exception as e:                      # a refused call: try another way
        print("transfer %s: error %r" % (name, e))
        return None
    data = r.data
    frame = decode(data, period_us)
    print("transfer %s: %d bytes, status %s, frame %s" %
          (name, len(data), r.status, frame.hex() if frame else None))
    print("  samples: " + data.hex())
    return frame


def main(argv):
    only = [s for s in STRATEGIES if s[0] in argv] or STRATEGIES
    gap = GAP_S
    for a in argv:
        if a.startswith("gap="):
            gap = float(a[4:])
    good = None            # the strategy that worked
    fails = 0
    frames = []
    for attempt in range(MAX_ATTEMPTS):
        if attempt:
            chip.sleep(gap)
        strategy = good or only[fails % len(only)]
        frame = transfer(strategy)
        if frame is None:
            fails += 1
            continue
        good = strategy
        frames.append(frame)
        t, hum = convert(frame)
        print("  reading %d: %s  %.1f C  %.1f %%RH" % (len(frames), frame.hex(), t, hum))
        if len(frames) >= 3:
            break
        if len(frames) == 2 and hum > convert(frames[0])[1] + 1.0:
            break                               # the fresh measurement is in
    if frames:
        frame = frames[-1]                      # the last transfer on the wire
        t, hum = convert(frame)
        print("result: %s  %.1f C  %.1f %%RH" % (frame.hex(), t, hum))
        chip.result(raw=frame.hex(), temperature_c=t, humidity=hum)
    else:
        print("result: no valid frame")
        chip.result(raw="", temperature_c=None, humidity=None)


if __name__ == "__main__":
    main(sys.argv[1:])
