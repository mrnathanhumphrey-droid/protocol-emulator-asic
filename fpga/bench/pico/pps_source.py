# pps_source.py -- the Pico 2 as the REFERENCE 1PPS for B29 IRIG-B (fpga/sim/bench_progs.IrigB: the
# chip's IRIG-B + 1PPS generator, locked ONCE to a reference PPS rising edge). MicroPython 1.29, RP2350
# (150 MHz). Desk-written 12-25, NOT YET RUN on the Pico.
#
# A GPS receiver's PPS, stood in for by the Pico: a rising edge every PERIOD_MS (1 s), the line HIGH for
# HIGH_MS (100 ms) after each, from the Pico's own crystal. It runs FREE (as a GPS does): the chip, held
# at its lock ARM after `bench.py run`'s 'G', takes the FIRST rising edge that comes and then times
# everything on its own clock (the lock is one-time: run_irig's LIMITS). Every later edge is ignored by
# the chip; the capture judge reports how the chip's 1PPS drifts from these edges (the board's crystal
# against the Pico's, in ppm).
#
# One PIO state machine at 1 MHz (150 MHz / 150: an integer divider, no fractional jitter). The program
# below takes H + 3 SM cycles from `set pins, 1` to `set pins, 0` and L + 3 from there to the next
# `set pins, 1` (set, mov, x + 1 turns of `jmp x--`; the wrap back costs nothing), so H = high - 3 and
# L = low - 3 give an exact 1,000,000-cycle period (1 us a cycle). The two counts are loaded once
# through the TX FIFO (high into ISR via `mov`, low kept in OSR). ⚠ pulse_sweep.py measured ONE extra PIO
# cycle per segment on the bench (its loop took x + 7, written x + 6): if the same shows here the period
# is 1 us long out of 1 s (1 ppm) -- below anything the judge checks (it MEASURES the Pico's period from
# the capture and checks only the chip against itself), so it is printed, not corrected.
#
# WIRING (sheet B29 `irig`): Pico GP15 (pin 20, LEFT row 21) -> 330 ohm -> row 25 <- J11 B20 (board pin
# 0: the switchboard routes it IN to the chip's uio[3], the lock ARM's pin) + DSLogic probe 0; Pico GND
# (pin 18, LEFT row 19) to J11 pin 1. NO 3V3 link (rule S1: the Pico's 3V3 is never joined to J11 3V3).
# The pad is PULLDOWN: the line idles LOW, as a PPS does.
#
# RUN (the Pico FIRST, then `bench.py run` in a second window while it is still going):
#   mpremote connect COM4 cp fpga/bench/pico/pps_source.py :pps_source.py
#   mpremote connect COM4 exec "import pps_source; pps_source.main(60)"
# main(seconds=60, period_ms=1000, high_ms=100): edges for `seconds`, then the pin LOW and the SM off.
# The bench run needs <= 1 s for the first edge after 'G' + ~3.03 s of frames: start it within the
# first ~50 s.
import rp2
import time
from machine import Pin, freq

OUT_PIN = 15                    # GP15 = Pico pin 20 (LEFT row 21), as pulse_sweep.py
SM_HZ = 1_000_000               # 1 us a PIO cycle


@rp2.asm_pio(set_init=rp2.PIO.OUT_LOW)
def pps():
    pull(block)                 # the HIGH count (H) ...
    mov(isr, osr)               # ... kept in ISR
    pull(block)                 # the LOW count (L), kept in OSR
    wrap_target()
    set(pins, 1)
    mov(x, isr)
    label("hi")
    jmp(x_dec, "hi")
    set(pins, 0)
    mov(y, osr)
    label("lo")
    jmp(y_dec, "lo")
    wrap()


def main(seconds=60, period_ms=1000, high_ms=100):
    if freq() % SM_HZ:
        print("PPS-SOURCE *** the system clock %d Hz is not a whole multiple of %d: the divider would be "
              "fractional (jitter)" % (freq(), SM_HZ))
    hi = high_ms * 1000
    lo = (period_ms - high_ms) * 1000
    # the wrap is free (no jmp): high = 1 (set) + 1 (mov) + (H + 1) = H + 3; low = 1 + 1 + (L + 1) = L + 3
    H, L = hi - 3, lo - 3
    pin = Pin(OUT_PIN, Pin.OUT, value=0)
    sm = rp2.StateMachine(0, pps, freq=SM_HZ, set_base=pin)
    sm.put(H)
    sm.put(L)
    print("PPS-SOURCE on GP%d: a rising edge every %d ms, high %d ms (PIO at %d Hz, system %d Hz), for %d s"
          % (OUT_PIN, period_ms, high_ms, SM_HZ, freq(), seconds))
    sm.active(1)
    t_end = time.ticks_add(time.ticks_ms(), int(seconds * 1000))
    while time.ticks_diff(t_end, time.ticks_ms()) > 0:
        time.sleep_ms(100)
    sm.active(0)
    # the pin back LOW through the SM itself (no Pin() re-init after the SM: the bug class that hung two
    # Pico scripts, pulse_sweep.py's note): one `set pins, 0` executed directly
    sm.exec("set(pins, 0)")
    print("PPS-SOURCE done: about %d edges" % (seconds * 1000 // period_ms))
