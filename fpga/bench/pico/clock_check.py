# clock_check.py -- HW-5 BOARD CLOCK ACCURACY, the Pico's half (OD-7: "the Pico's clock on a second
# channel as an analyser-independent cross-check"). MicroPython 1.29, RP2350. Desk-written 12-11,
# NOT YET RUN.
#
# The chip runs `clockout` (fpga/sim/bench_progs.ClockOut): exactly 60,000 board-clock cycles a
# period, i.e. 1 kHz if the board's oscillator is exactly 60 MHz. A PIO state machine on the Pico
# counts the rising edges for a GATE of N Pico-system-clock cycles (the RP2350's 150 MHz from its
# 12 MHz crystal); f_board = 60,000 x f_in, and its error in ppm against 60 MHz is printed with the
# Pico's own crystal tolerance (the Pico 2's crystal: +-30 ppm class, UNVERIFIED for your board:
# the ratio is board/Pico, so the result is "board ppm relative to the Pico's crystal").
# The DSLogic measures the same pin on its own timebase (its stated accuracy recorded beside).
#
# How: an SM waits for a rising edge and pushes the SM's free-running count? MicroPython PIO has no
# timer, so: SM 0 counts edges (jmp on pin), the CPU reads time.ticks_us() at the first and the last
# of K counted edges -- ticks_us is the RP2350's 1 MHz timer from the crystal: K = 10,000 edges
# (10 s) gives +-1 us / 10 s = 0.1 ppm of resolution. Several runs; the spread is printed.
#
# WIRING: J11 A20 (board pin 1) -> 1 kohm -> Pico GP16 (pin 21, right side row 21); Pico GND to
# J11 pin 1. NO 3V3 link (rule S1).
# RUN:  bench.py run COM6 .../progs/clockout/config.json --seconds 60 ... (a LOOP config), and
#       mpremote connect COM4 cp fpga/bench/pico/clock_check.py :clock_check.py
#       mpremote connect COM4 exec "import clock_check; clock_check.main(10000, 3)"
import rp2
import time
from machine import Pin

IN_PIN = 16
NOMINAL_HZ = 60_000_000
DIV = 60_000                     # ClockOut.PERIOD


@rp2.asm_pio()
def edge_irq():
    # one IRQ (and one FIFO word) per rising edge of the input
    wrap_target()
    wait(0, pin, 0)
    wait(1, pin, 0)
    push(noblock)
    wrap()


def measure(k):
    sm = rp2.StateMachine(0, edge_irq, freq=50_000_000, in_base=Pin(IN_PIN, Pin.IN))   # clock-ok: the Pico PIO state machine's own rate, not the chip's or the board's clock
    sm.active(1)
    while sm.rx_fifo():
        sm.get()
    sm.get()                                   # the first edge
    t0 = time.ticks_us()
    for _ in range(k):
        sm.get()
    t1 = time.ticks_us()
    sm.active(0)
    dt = time.ticks_diff(t1, t0) * 1e-6
    f_in = k / dt
    f_board = f_in * DIV
    return f_in, f_board, (f_board / NOMINAL_HZ - 1) * 1e6


def main(k=10000, runs=3):
    out = []
    for r in range(runs):
        f_in, f_b, ppm = measure(k)
        out.append(ppm)
        print("CLOCK-CHECK run %d: %d edges, %.4f Hz -> board %.1f Hz, %+.2f ppm (vs the Pico's crystal)"
              % (r, k, f_in, f_b, ppm))
    print("CLOCK-CHECK: mean %+.2f ppm, spread %.2f ppm over %d runs" % (sum(out) / len(out),
                                                                      max(out) - min(out), len(out)))
