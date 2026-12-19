# window_peer.py -- the Pico 2 as the WINDOW PEER for HW-7: it drives the chip's lane-B input (B)
# a set delay after each falling edge of the chip's A, so a window's lower and upper bounds can be
# hit "just inside" and "just outside". MicroPython 1.29, RP2350 (150 MHz). Desk-written 12-11,
# NOT YET RUN.
#
# The chip runs `window` (fpga/sim/bench_progs.WindowPeer): per pass it drops A (uo_out[0], CS),
# opens a window [lo, hi) of x1 ticks, arms a FALLTHROUGH windowed ARM on B's fall; a hit takes the
# edge path (SCK pulses at once); a fired window (early or late) retires to the marker word, which
# raises MARK (uo_out[2]) -- so every pass's verdict is on the pins, and the DSLogic capture of
# A / SCK / MARK / B is judged by fpga/host/capture_judge.py (`window`). The bounds IN CHIP CYCLES
# from A's fall to B's fall, measured in the switchboard simulation, are in the config
# (window_lo_cycles / window_hi_cycles): a B at or before lo is EARLY, at or after hi is LATE.
#
# One PIO state machine at 150 MHz: per pass it pulls a delay word D, waits for A high then A low,
# counts D (one PIO cycle each), drives B LOW, waits for A to rise (the pass's end), drives B HIGH.
# B's fall lands (D + C0) PIO cycles after A's fall at the Pico's pin, C0 = the PIO's own latency
# (2-cycle input synchroniser + the wait + the set: ~4 cycles, 27 ns). D for a target delay of N
# CHIP cycles: D = round(N x 150 / 60) - C0. The DSLogic measures what really happened (B - A at
# the board pins, the 330 ohm and the pads' latency included): the capture judge uses THOSE, so C0
# only has to be close enough to land on the intended side of a bound (the offsets below are
# MARGIN chip cycles from each bound).
#
# WIRING (sheet `window`): J11 B20 (A, board pin 0) -> 1 kohm -> Pico GP14 (pin 19, left row 20);
# Pico GP15 (pin 20, left row 21) -> 330 ohm -> AB18 (B, board pin 4); Pico GND (pin 18, row 19)
# to J11 pin 1. NO 3V3 link (rule S1).
# RUN:  mpremote connect COM4 cp fpga/bench/pico/window_peer.py :window_peer.py
#       mpremote connect COM4 exec "import window_peer; window_peer.main(LO, HI, 3, 20)"
#   (LO, HI = the config's window_lo_cycles / window_hi_cycles), then `bench.py run`.
import rp2
from machine import Pin

A_PIN, B_PIN = 14, 15
PIO_HZ, CHIP_HZ = 150_000_000, 60_000_000
C0 = 11       # measured on HW-SB5 12-16 (window_2026-12-16_hwsb5): with 4 every offset landed +2..+3 chip
              # cycles late at the board pins (the 330 / 1k, the pads, the synchronisers): 7 PIO cycles more


@rp2.asm_pio(set_init=rp2.PIO.OUT_HIGH)
def wpeer():
    wrap_target()
    pull(block)
    out(x, 32)
    wait(1, pin, 0)                # A high (between passes)
    wait(0, pin, 0)                # A falls: the pass starts
    label("d")
    jmp(x_dec, "d")                # D + 1 cycles
    set(pins, 0)                   # B falls
    wait(1, pin, 0)                # A rises: the pass ends
    set(pins, 1)                   # B released high
    wrap()


def pio_delay(chip_cycles):
    return max(0, round(chip_cycles * PIO_HZ / CHIP_HZ) - C0)


def plan(lo, hi, margin):
    """the offsets, chip cycles after A's fall: well early, just early, just inside lo, the
    middle, just inside hi, just late, well late"""
    return [lo - 30, lo - margin, lo + margin, (lo + hi) // 2, hi - margin, hi + margin, hi + 60]


def main(lo, hi, margin=3, repeats=20):
    offs = plan(lo, hi, margin)
    sm = rp2.StateMachine(0, wpeer, freq=PIO_HZ, set_base=Pin(B_PIN), in_base=Pin(A_PIN, Pin.IN, Pin.PULL_DOWN))
    # A is pulled down: until 'G' the chip's pads are OFF, and a floating A must not start a pass
    # (the SM waits for A HIGH first: the chip's outputs idle high after the load).
    # B: the StateMachine gives GP15 to the PIO and set_init=OUT_HIGH drives it high from here on.
    # NO Pin(B_PIN, ...) after this line: a Pin() re-init hands the pad back to the CPU (SIO), and
    # the PIO's set(pins, 0) would never reach it (every pass LATE) -- the 12-15 desk-check bug.
    sm.active(1)
    print("WINDOW-PEER bounds lo %d hi %d chip cycles; offsets %s, %d rounds" % (lo, hi, offs, repeats))
    for r in range(repeats):
        for n in offs:
            sm.put(pio_delay(n))
    print("WINDOW-PEER queued %d passes (the SM takes one per A fall; the TX FIFO holds 4 (not "
          "joined): the queueing blocks until the chip runs)" % (repeats * len(offs)))
