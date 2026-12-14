# pulse_sweep.py -- the Pico 2 as the PULSE SOURCE for the v2.1 PIT width sweep (pitw_pico_*:
# the capture prescaler + the pulse-width class, fpga/host/pitw.py). MicroPython 1.29, RP2350
# (150 MHz). Desk-written 12-14, NOT YET RUN.
#
# One PIO state machine at the full 150 MHz (no fractional divider: no divider jitter). Each FIFO
# word is one segment: bit 0 = the level, bits 31..1 = its length in PIO cycles - 6. The program
# takes EXACTLY x + 6 cycles from one `set pins` to the next (pull, out, out, jmp, set, jmp/nop, then
# x + 1 turns of `jmp x--`), so a segment of N PIO cycles is N x 6.667 ns at the pin, every time.
# The step's pattern REPEATS until the run is over (the chip's capture runs edge to edge, so the
# phase it starts at does not matter). The words are fed from a C loop (sm.put of an array) into
# the 8-deep joined TX FIFO; every segment of every step is >= 75 PIO cycles and each pair of
# segments >= 20 us, so the FIFO holds >= 80 us of pattern -- the Python loop's turn-around is
# far shorter. A FIFO underrun would stretch a segment: the PIO's TXSTALL flag is read at the end
# and printed (`stall`); a run with `stall 1` does not count.
#
# THE STEPS are generated here by the SAME code as fpga/host/pitw.py (`alt_pattern`, `val_pattern`,
# xorshift32): `python fpga/host/pitw.py --pico-check` imports this file on the PC (rp2 / machine
# stubbed) and checks every step's segments equal pitw.PICO_STEPS -- the judge's nominal widths
# are the Pico's own.
#
# WIRING (sheet `pitw_pico` in docs/HW_BENCH.md §9): Pico GP15 (pin 20, left row 21) -> 330 ohm ->
# J11 B20 (board pin 0: the switchboard routes it IN to the chip's uio[3]); Pico GND (pin 18, row 19)
# to J11 pin 1 (GND). NO 3V3 link (rule S1: the Pico's 3V3 is never joined to J11 3V3).
# RUN (one step per bench run; start the Pico FIRST, then `bench.py run` the step's config):
#   mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py
#   mpremote connect COM4 exec "import pulse_sweep; pulse_sweep.main('bin_s0', 20)"
# STEPS (mode -> the configs that use it):
#   bin_s0       pitw_pico_bin_s0        10 us / 20 us highs, lows 10..30 us        (s = 0: BIN)
#   edge_in_s3   pitw_pico_edge_in_s3    5.333 / 8.4 us highs = 40 / 63 ticks at s = 3   (BIN)
#   edge_out_s3  pitw_pico_edge_out_s3   5.333 / 7.6 us highs = 40 / 57 ticks: < 1.5 a   (no claim)
#   servo3ms     pitw_pico_ovf_s0 AND pitw_pico_val_s1: 1.1..1.9 ms highs, 3 ms period
#                                        (s = 0: every high overflows, no claim; s = 1: VAL)
#   below_s6     pitw_pico_below_s6      0.5 / 1.0 us highs, under one 64-cycle tick (no claim)
try:
    import rp2
    from machine import Pin, mem32
    import time
except ImportError:                     # imported on the PC by pitw.py --pico-check
    rp2 = None

OUT_PIN = 15
PIO_HZ = 150_000_000
OVERHEAD = 6                            # PIO cycles a segment costs beyond its x + 0
PIO0_BASE = 0x50200000                  # RP2350 PIO0
FDEBUG = 0x008                          # TXSTALL = bits 27..24 (one per SM), write 1 to clear


def _prng(seed):
    x = seed & 0xFFFFFFFF or 1
    while True:
        x ^= (x << 13) & 0xFFFFFFFF
        x ^= x >> 17
        x ^= (x << 5) & 0xFFFFFFFF
        yield x


def alt_pattern(n, short, long_, lo_min, lo_max, seed, fixed_period=None, frame=None, gap=0):
    r = _prng(seed)
    segs = []
    for k in range(n):
        v = next(r)
        w = short if (v & 1) else long_
        if k < 2:
            w = (short, long_)[k]
        lo = (fixed_period - w) if fixed_period else lo_min + (v >> 8) % (lo_max - lo_min + 1)
        if frame and (k + 1) % frame == 0 and k < n - 1:
            lo = gap
        segs += [(1, w), (0, lo)]
    return segs


def val_pattern(n, wmin, wmax, period, seed):
    r = _prng(seed)
    segs = []
    for k in range(n):
        w = wmin + next(r) % (wmax - wmin + 1)
        if k == 0:
            w = wmin
        elif k == 1:
            w = wmax
        segs += [(1, w), (0, period - w)]
    return segs


# PIO cycles at 150 MHz; the same arguments as fpga/host/pitw.py's tests
STEPS = {
    "bin_s0": lambda: alt_pattern(32, 1500, 3000, 1500, 4500, 0x11),
    "edge_in_s3": lambda: alt_pattern(32, 800, 1260, 1250, 3750, 0x22),
    "edge_out_s3": lambda: alt_pattern(32, 800, 1140, 1250, 3750, 0x22),
    "servo3ms": lambda: val_pattern(20, 165_000, 285_000, 450_000, 0x33),
    "below_s6": lambda: alt_pattern(32, 75, 150, 3000, 6000, 0x44),
}


def words(segs):
    out = []
    for lvl, n in segs:
        if n < OVERHEAD + 1:
            raise ValueError("segment %d PIO cycles < %d" % (n, OVERHEAD + 1))
        out.append(((n - OVERHEAD) << 1) | (lvl & 1))
    return out


if rp2 is not None:
    @rp2.asm_pio(set_init=rp2.PIO.OUT_LOW, out_shiftdir=rp2.PIO.SHIFT_RIGHT,
                 fifo_join=rp2.PIO.JOIN_TX)
    def pulses():
        wrap_target()
        pull(block)
        out(y, 1)                       # bit 0: the level
        out(x, 31)                      # the length - 6
        jmp(not_y, "lo")
        set(pins, 1)
        jmp("cnt")
        label("lo")
        set(pins, 0)
        nop()                           # the jmp's cycle on the other path
        label("cnt")
        jmp(x_dec, "cnt")
        wrap()


def main(step="bin_s0", seconds=20):
    """play `step` in a loop for `seconds`, then stop with the pin low; print the TXSTALL verdict"""
    from array import array
    buf = array("I", words(STEPS[step]()))
    sm = rp2.StateMachine(0, pulses, freq=PIO_HZ, set_base=Pin(OUT_PIN))
    total = sum(n for _l, n in STEPS[step]())
    print("PULSE-SWEEP step %s: %d segments, pattern %.1f us, %d s" % (step, len(buf), total / 150, seconds))
    sm.put(buf[:8])                     # prime the FIFO before the SM starts
    sm.active(1)
    sm.put(buf[8:])
    mem32[PIO0_BASE + FDEBUG] = 1 << 24          # clear SM0's TXSTALL (set while it waited to start)
    t_end = time.ticks_add(time.ticks_ms(), int(seconds * 1000))
    n = 1
    while time.ticks_diff(t_end, time.ticks_ms()) > 0:
        sm.put(buf)
        n += 1
    stall = (mem32[PIO0_BASE + FDEBUG] >> 24) & 1
    time.sleep_ms(int(total / 150_000) + 2)      # let the last pattern out
    sm.active(0)
    Pin(OUT_PIN, Pin.OUT).value(0)
    print("PULSE-SWEEP done: %d patterns, stall %d%s" % (n, stall, "" if not stall else
          "  *** the FIFO ran dry: a segment was stretched -- this run does not count"))
