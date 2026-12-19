# can_frames.py -- the Pico 2 as a SECOND CAN NODE through the second SN65HVD230 (HW-9's faults:
# a bad CRC15, a stuff error, +-1.5 % bit rate; HW_BENCH §6 row 9). MicroPython 1.29, RP2350.
# Desk-written 12-11, NOT YET RUN.
#
# It sends the bench's frame (ID 123h, DLC 2, data A5 5A: fpga/sim/bench_progs.CanAck) as a raw
# bit stream from PIO, and reads the bus (its transceiver's R) at the ACK slot's 75 % point to see
# whether the CHIP acknowledged. A correct frame must be ACKed; a bad-CRC or stuff-error frame
# must NOT be (the chip's program ACKs only on CRC15_OK). Run it with the USB-CAN dongle in
# LISTEN-ONLY mode (it must not ACK the Pico's frames itself) or unplugged from the bus.
#
# PIO: one SM sends the stuffed frame (each bit = 16 SM cycles); a second SM samples RXD at the
# ACK slot. Simpler and exact: the sender SM pushes the bus level it READ at 75 % of each bit
# into its RX FIFO (an `in_` from the RXD pin), so the script gets the whole frame as the bus
# saw it, and the ACK slot's sample is one of them.
#
# WIRING (sheet B10 `can_ack`, setup 2; config `can_frames`): Pico GP2 (pin 4, LEFT row 5) -> row 31
# = transceiver 2 D (TXD), 4.7k from row 31 to J11 3V3; transceiver 2 R (RXD) -> row 32 -> Pico GP3
# (pin 5, LEFT row 6); transceiver 2 VCC <- J11 3V3 (NEVER the Pico's 3V3: rule S1); Pico GND (pin 3,
# LEFT row 4) to the GND row; its CANH / CANL onto the same bus rows as the chip's transceiver.
# RUN (the Pico FIRST, with n large enough to outlast the chip's 279.6 ms window):
#       mpremote connect COM4 cp fpga/bench/pico/can_frames.py :can_frames.py
#       mpremote connect COM4 exec "import can_frames; can_frames.main('ok', 1000)"
#   (a frame every ~10 ms for ~10 s), then `bench.py run` the can_frames config within those ~10 s
#   (--fault <mode> for every mode but 'ok'). Only the ~25 frames inside the run can be ACKed: the
#   rest print `ACK no ... *** UNEXPECTED` (nothing else ACKs with the dongle in LISTEN-ONLY).
# MODES: 'ok' | 'badcrc' (a data bit flipped after the CRC was computed) | 'stuff' (6 equal bits)
#        | 'fast' (+1.5 % bit rate) | 'slow' (-1.5 %)
import rp2
import time
from machine import Pin

TX_PIN, RX_PIN = 2, 3
BITRATE = 500_000
CAN_ID, DATA = 0x123, (0xA5, 0x5A)


def crc15(bits):
    c = 0
    for b in bits:
        top = (c >> 14) & 1
        c = ((c << 1) & 0x7FFF) ^ (0x4599 if (b ^ top) else 0)
    return c


def stuff(bits):
    out, run, last = [], 0, None
    for b in bits:
        out.append(b)
        run = run + 1 if b == last else 1
        last = b
        if run == 5:
            out.append(1 - b)
            last, run = 1 - b, 1
    return out


def frame(mode="ok"):
    """-> (wire bits, index of the ACK slot)"""
    b = [0] + [(CAN_ID >> (10 - i)) & 1 for i in range(11)] + [0, 0, 0] + \
        [(len(DATA) >> (3 - i)) & 1 for i in range(4)]
    for x in DATA:
        b += [(x >> (7 - i)) & 1 for i in range(8)]
    c = crc15(b)
    b += [(c >> (14 - k)) & 1 for k in range(15)]
    if mode == "badcrc":
        b[25] ^= 1                         # a data bit, after the CRC was computed
    w = stuff(b)
    if mode == "stuff":
        k = 14
        w = w[:k] + [w[k - 1]] * 6 + w[k:]  # 6 equal bits: a stuff error
    ack = len(w) + 1                       # after the CRC delimiter
    return w + [1, 1, 1] + [1] * 7 + [1] * 3, ack


@rp2.asm_pio(set_init=rp2.PIO.OUT_HIGH, out_init=rp2.PIO.OUT_HIGH, in_shiftdir=rp2.PIO.SHIFT_LEFT,
             out_shiftdir=rp2.PIO.SHIFT_LEFT, autopull=True, pull_thresh=32, autopush=True,
             push_thresh=32)
def can_tx():
    # 16 SM cycles a bit: drive at 0, sample the bus at 12 (75 %)
    out(pins, 1)[11]
    in_(pins, 1)[3]


def run_frame(sm, wire):
    words = []
    w = list(wire) + [1] * (-len(wire) % 32)
    for i in range(0, len(w), 32):
        words.append(sum(b << (31 - j) for j, b in enumerate(w[i:i + 32])))
    seen = []
    for x in words:
        sm.put(x)
    for _ in words:
        v = sm.get()
        seen += [(v >> (31 - j)) & 1 for j in range(32)]
    return seen[:len(wire)]


def main(mode="ok", n=10):
    rate = BITRATE * (1.015 if mode == "fast" else 0.985 if mode == "slow" else 1.0)
    tx, rx = Pin(TX_PIN, Pin.OUT, value=1), Pin(RX_PIN, Pin.IN)
    sm = rp2.StateMachine(0, can_tx, freq=int(16 * rate), out_base=tx, set_base=tx, in_base=rx)
    sm.active(1)
    wire, ack = frame(mode if mode in ("badcrc", "stuff") else "ok")
    want_ack = mode not in ("badcrc", "stuff")
    acks = 0
    for k in range(n):
        seen = run_frame(sm, wire)
        got = seen[ack] == 0
        acks += got
        print("CAN-FRAMES %s frame %d: ACK %s (bus at the slot %d)%s"
              % (mode, k, "yes" if got else "no", seen[ack], "" if got == want_ack else "  *** UNEXPECTED"))
        time.sleep_ms(10)
    sm.active(0)
    print("CAN-FRAMES %s: %d/%d ACKed, want %s" % (mode, acks, n, "all" if want_ack else "none"))
