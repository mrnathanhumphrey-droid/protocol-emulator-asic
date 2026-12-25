# jtag_tap.py -- the Pico 2 as an IEEE 1149.1 TAP for B32 (fpga/sim/bench_progs.JtagIdcode: the chip, as the TAP
# MASTER, runs test/run_jtag.py's program and reads IDCODE). MicroPython 1.29, RP2350 (150 MHz). Desk-written
# 12-25, NOT RUN.
#
# The chip's walk (test/run_jtag.py:5-19), TMS at each TCK rise: 1 1 1 1 1 (Test-Logic-Reset), 0 (Run-Test/Idle),
# 1 (Select-DR), 0 (Capture-DR), 0 (Shift-DR: the IDCODE captured at this rise), 31 x 0 + 1 (32 TDO bits, the
# 32nd rise into Exit1-DR), 1 (Update-DR), 0 (Run-Test/Idle); REARM. This TAP answers it as tb_t0 PEER 2
# (test/tb_t0.v:228-294): Test-Logic-Reset selects IDCODE (no IR scan is needed); TDO changed at each TCK FALL
# in Shift-DR, LSB first, released (high-Z) otherwise.
#
# ONE PIO STATE MACHINE (29 of PIO0's 32 instructions) following the TAP controller on TCK (in_base = GP18:
# `wait(..., pin, 0)`) and TMS (jmp_pin = GP17: `jmp(pin, ...)` at each rise):
#   reset  5 consecutive TMS ones = Test-Logic-Reset from ANY state (1149.1's own rule), then stays on ones;
#   0 -> Run-Test/Idle (stays on 0s), 1 -> Select-DR, 0 -> Capture-DR, 0 -> Shift-DR: `pull` the IDCODE word
#   (the CPU keeps the TX FIFO full), then per FALL out one bit (pindirs 1), per RISE `jmp pin`: TMS 1 = Exit1-DR
#   -> at the next fall TDO released, push (a report), back to `reset`.
#   ⚠ A SUBSET of the 16 states: Select-IR (an IR scan) and Capture-DR -> Exit1-DR (an empty scan) go back to
#   waiting for 5 ones, and Exit1-DR -> Pause-DR is not followed -- the program never uses them (the sim's
#   PEER 2 is the full controller). More than 32 Shift-DR bits would shift out 0s (TDI is not looped through;
#   the program shifts exactly 32).
#
# CLOCK (bench_progs.JtagIdcode.tck, at the board's 60 MHz): TCK 1 MHz inside each self-clocked word, 500 ns a
# phase; the SM drives TDO ~30 ns after the fall it sees (2-cycle synchroniser + wait + out), ~470 ns before the
# chip's sampling rise. No slower bench image is needed.
# PULLS: none needed -- the chip drives TCK / TMS / TDI push-pull; TDO released reads AA18's pad pull-down (0),
# and the chip samples it only in Shift-DR, where this TAP drives it. The Pico's pads get NO pull (pull=None).
#
# WIRING (sheet `jtag`): B12's rows: AA20 (TCK, board pin 2) -> 330 ohm -> GP18 (pin 24, RIGHT row 18);
# AB18 (TMS, board pin 4) -> 330 ohm -> GP17 (pin 22, RIGHT row 20); GP16 (TDO, pin 21, RIGHT row 21) -> 330 ohm
# -> AA18 (board pin 5); AB22 (TDI, board pin 6): to the DSLogic only (this TAP ignores TDI); Pico GND (pin 23,
# RIGHT row 19) to J11 pin 1 (GND). NO 3V3 link (rule S1).
# RUN:  mpremote connect COM4 cp fpga/bench/pico/jtag_tap.py :jtag_tap.py
#       mpremote connect COM4 exec "import jtag_tap; jtag_tap.main('ok', 30)"     -- FIRST; then bench.py run
# MODES: 'ok' (IDCODE 4BA00477) | 'bypass' (the reset instruction BYPASS: a 1-bit register capturing 0 that
#        shifts TDI's 1s: the chip reads FFFFFFFE) | 'wrongid' (IDCODE 6BA00477). The bench's `--fault <mode>`
#        has the same names (bench.FAULTS["jtag"]).
import machine
import rp2
import time
from machine import Pin

TCK, TMS, TDO = 18, 17, 16
IDCODE, BYPASS_READ, WRONG_IDCODE = 0x4BA00477, 0xFFFFFFFE, 0x6BA00477


@rp2.asm_pio(set_init=rp2.PIO.IN_LOW, out_init=rp2.PIO.IN_LOW, out_shiftdir=rp2.PIO.SHIFT_RIGHT)
def tap():
    wrap_target()
    label("reset")
    set(x, 4)
    label("ones")
    wait(0, pin, 0)
    wait(1, pin, 0)                      # TCK rises: TMS sampled
    jmp(pin, "one")
    jmp("reset")                         # a 0: count again
    label("one")
    jmp(x_dec, "ones")                   # 5 ones: Test-Logic-Reset (IR = IDCODE)
    label("tlr")
    wait(0, pin, 0)
    wait(1, pin, 0)
    jmp(pin, "tlr")                      # 1: stays in Test-Logic-Reset
    label("rti")                         # 0: Run-Test/Idle
    wait(0, pin, 0)
    wait(1, pin, 0)
    jmp(pin, "seldr")                    # 1: Select-DR-Scan
    jmp("rti")                           # 0: stays
    label("seldr")
    wait(0, pin, 0)
    wait(1, pin, 0)
    jmp(pin, "reset")                    # 1: Select-IR-Scan -- not followed: wait for a reset
    wait(0, pin, 0)                      # 0: Capture-DR
    wait(1, pin, 0)
    jmp(pin, "reset")                    # 1: Exit1-DR (an empty scan) -- not followed
    pull(block)                          # 0: Shift-DR -- the register captured at this rise
    label("shift")
    wait(0, pin, 0)                      # TCK falls: the next bit on TDO
    out(pins, 1)
    set(pindirs, 1)
    wait(1, pin, 0)                      # TCK rises: the chip samples TDO; TMS decides
    jmp(pin, "exit1")                    # 1: Exit1-DR
    jmp("shift")
    label("exit1")
    wait(0, pin, 0)
    set(pindirs, 0)                      # released at the fall in Exit1-DR (tb_t0: driven in Shift-DR only)
    push(noblock)                        # report
    wrap()


def main(mode="ok", seconds=30):
    vals = dict(ok=IDCODE, bypass=BYPASS_READ, wrongid=WRONG_IDCODE)
    if mode not in vals:
        print("JTAG-TAP: mode %r (ok, bypass, wrongid)" % (mode,))
        return
    v = vals[mode]
    # the pads first, no pull; NO Pin(TDO, ...) after the StateMachine line (a Pin() re-init hands the pad back
    # to the CPU: window_peer.py's 12-15 desk-check bug)
    tck = Pin(TCK, Pin.IN, pull=None)
    tms = Pin(TMS, Pin.IN, pull=None)
    tdo = Pin(TDO, Pin.IN, pull=None)
    hz = machine.freq()
    sm = rp2.StateMachine(0, tap, freq=hz, in_base=tck, jmp_pin=tms, out_base=tdo, set_base=tdo)
    for _ in range(4):
        sm.put(v)                        # the TX FIFO full: one word per Shift-DR entry
    sm.active(1)
    print("JTAG-TAP mode %s: DR 0x%08X after Capture-DR, TCK GP%d / TMS GP%d / TDO GP%d, PIO at %d Hz; %d s -- "
          "start the run now" % (mode, v, TCK, TMS, TDO, hz, seconds))
    t_end = time.ticks_add(time.ticks_ms(), seconds * 1000)
    scans = 0
    # nothing printed inside the loop: it only refills the FIFO and counts the reports
    while time.ticks_diff(t_end, time.ticks_ms()) > 0:
        if sm.tx_fifo() < 4:
            sm.put(v)
        while sm.rx_fifo():
            sm.get()
            scans += 1
    sm.active(0)
    Pin(TDO, Pin.IN, pull=None)          # released
    print("JTAG-TAP %s: %d Shift-DR scan(s) answered with 0x%08X" % (mode, scans, v))
