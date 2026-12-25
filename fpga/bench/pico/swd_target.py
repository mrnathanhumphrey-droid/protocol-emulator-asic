# swd_target.py -- the Pico 2 as a SINGLE-DROP ARM SW-DP for B28 (fpga/sim/bench_progs.SwdDpidr: the chip, as the
# SWD HOST, runs test/run_swd.py's program and reads DPIDR). MicroPython 1.29, RP2350 (150 MHz). Desk-written
# 12-25, NOT RUN.
#
# ⛔ WHY AN EMULATOR, NOT A REAL PICO: an RP2040 / RP2350's own debug port is a MULTI-DROP SW-DP (DPv2): after a
# line reset it needs the dormant wake-up (the selection alert) and a TARGETSEL write before it answers anything.
# The chip's program (src/ is locked; test/run_swd.py:5-13) sends line reset, JTAG-to-SWD E79Eh, line reset,
# 4 idle, the request A5h (DP read of address 0 = DPIDR) -- the single-drop sequence. This script answers it
# as tb_t0 PEER 1 (test/tb_t0.v:139-226) does: ACK OK (001), DPIDR 2BA01477 LSB first, its parity; SWDIO
# driven AT each SWCLK rise from the rise after the turnaround, released at the rise after the parity bit.
#
# TWO PIO STATE MACHINES on PIO0 (one block: they share IRQ flag 0; 8 + 17 = 25 of its 32 instructions), both
# sampling SWDIO (in_base = GP19) at every SWCLK rise (GP20 = in_base + 1: `wait(..., pin, 1)`), shifting the
# bit into the ISR (left: the newest bit in bit 0) and comparing the last 32 bits with Y (`mov x, isr`,
# `jmp x != y`) -- a 32-bit window, loaded into Y by the CPU before the start (exec pull / mov):
#   swd_switch  Y = 16 ones + E79Eh's 16 bits: the JTAG-TO-SWD sequence after a line reset's tail. On a match
#               it reports (push) and then holds IRQ 0 SET forever (`irq 0` in a loop): SWD mode is
#               persistent, as tb_t0's sw_mode.
#   swd_dp      Y = 20 ones + 4 zeros + A5h's 8 bits: a line reset's tail, the program's 4 idle cycles and the
#               request, its park bit at this rise. Then `wait 1 irq 0` (in JTAG mode -- no switch seen --
#               a target never answers: it waits here), and the response from the TX FIFO by autopull: 6
#               bits = the count - 1 (35), then ACK 1 0 0, DPIDR, parity, one bit out at each of the next 36
#               rises (pindirs 1 from the first), 22 padding bits dropped (64 bits a response = 2 FIFO words),
#               released at the 37th rise; push (a report; it also empties the ISR for a fresh window).
#   ⚠ A PATTERN MATCHER, not tb_t0's full decoder: it needs >= 16 ones before E79Eh and EXACTLY 20 ones + 4
#   zeros before the request (the program's line reset is 56 ones, its idle 4) -- what this program sends; a
#   valid request of another shape is not answered (the sim's PEER 1 is the strict ADIv5 judge; this is the
#   bench's stand-in part). Every later loop's E79Eh (sent to a target already in SWD mode) is simply not a
#   request window here; tb_t0's peer refuses it as a malformed request -- either way, no answer.
#
# CLOCK (bench_progs.SwdDpidr.swclk, at the board's 60 MHz): SWCLK periods 1.55 us (plain) / 2.05 us (data),
# high 1.05 us, low >= 0.5 us; the chip samples SWDIO ~1.55 us after the rise the target changed it at. The SM
# sees an edge 2 PIO cycles late (the input synchroniser) and drives ~2 cycles after: ~30 ns at 150 MHz. No
# slower bench image is needed.
# PULLS: AB21's on-board 4.7k (R80) is the SWDIO pull-up (the turnaround / released level reads 1 at the chip).
# The Pico's GP19 / GP20 pads get NO pull (pull=None): an RP2350 pad's reset pull-down on SWDIO would pull
# against the 4.7k (and RP2350 erratum E9 is about pull-downs).
#
# WIRING (sheet `swd`): B12's rows: AB21 (SWDIO, board pin 3) <-> 330 ohm <-> GP19 (pin 25, RIGHT row 17);
# AB22 (SWCLK, board pin 6) -> 330 ohm -> GP20 (pin 26, RIGHT row 16); Pico GND (pin 23, RIGHT row 19) to J11
# pin 1 (GND). NO 3V3 link (rule S1).
# RUN:  mpremote connect COM4 cp fpga/bench/pico/swd_target.py :swd_target.py
#       mpremote connect COM4 exec "import swd_target; swd_target.main('ok', 30)"     -- FIRST; then bench.py run
# MODES: 'ok' | 'badpar' (the parity bit inverted) | 'wrongid' (DPIDR 0BC12477, the RP2040's own SW-DP's) |
#        'jtagmode' (swd_switch never started: the target stays in JTAG mode and never answers: ACK 111).
#        The bench's `--fault <mode>` has the same names (bench.FAULTS["swd"]).
import machine
import rp2
import time
from machine import Pin

SWDIO, SWCLK = 19, 20                    # SWCLK MUST be SWDIO + 1 (the SMs wait on in_base + 1)
DPIDR, WRONG_DPIDR = 0x2BA01477, 0x0BC12477
NBITS = 36                               # ACK 3 + DPIDR 32 + parity 1
E79E = [(0xE79E >> i) & 1 for i in range(16)]
A5 = [(0xA5 >> i) & 1 for i in range(8)]


@rp2.asm_pio(in_shiftdir=rp2.PIO.SHIFT_LEFT)
def swd_switch():
    label("look")
    wait(0, pin, 1)
    wait(1, pin, 1)                      # SWCLK rises: the host's bit is on SWDIO
    in_(pins, 1)
    mov(x, isr)
    jmp(x_not_y, "look")                 # not yet (16 ones, E79Eh)
    push(noblock)                        # report: the switch
    label("swd")
    irq(0)                               # SWD mode, held: swd_dp's `wait 1 irq 0` clears it, this sets it again
    jmp("swd")


@rp2.asm_pio(set_init=rp2.PIO.IN_HIGH, out_init=rp2.PIO.IN_HIGH, in_shiftdir=rp2.PIO.SHIFT_LEFT,
             out_shiftdir=rp2.PIO.SHIFT_RIGHT, autopull=True, pull_thresh=32)
def swd_dp():
    label("look")
    wait(0, pin, 1)
    wait(1, pin, 1)                      # SWCLK rises
    in_(pins, 1)
    mov(x, isr)
    jmp(x_not_y, "look")                 # not yet (20 ones, 4 zeros, A5h: its park bit at this rise)
    wait(1, irq, 0)                      # in SWD mode (else: never answers)
    out(x, 6)                            # the bit count - 1 (35), from the response stream
    label("bit")
    wait(0, pin, 1)
    wait(1, pin, 1)                      # the rise: ACK 1 0 0, DPIDR LSB first, parity (tb_t0: AT the rise)
    out(pins, 1)
    set(pindirs, 1)                      # driven from the first ACK bit (the turnaround cycle was released)
    jmp(x_dec, "bit")
    out(null, 22)                        # the padding: 64 bits a response
    wait(0, pin, 1)
    wait(1, pin, 1)
    set(pindirs, 0)                      # released at the rise after the parity bit (tb_t0's turnaround)
    push(noblock)                        # report (and a fresh ISR window)


def window(bits):
    """the ISR after shifting `bits` (oldest first) in to the left: the oldest in bit 31"""
    v = 0
    for b in bits[-32:]:
        v = (v << 1) | b
    return v


def response(dpidr, parity):
    """the 64-bit response stream (LSB first, out_shiftdir right) -> two FIFO words"""
    bits = [((NBITS - 1) >> i) & 1 for i in range(6)] + [1, 0, 0] + [(dpidr >> i) & 1 for i in range(32)] \
        + [parity] + [0] * 22
    return [sum(bits[32 * k + i] << i for i in range(32)) for k in (0, 1)]


def main(mode="ok", seconds=30):
    if mode not in ("ok", "badpar", "wrongid", "jtagmode"):
        print("SWD-TARGET: mode %r (ok, badpar, wrongid, jtagmode)" % (mode,))
        return
    dpidr = WRONG_DPIDR if mode == "wrongid" else DPIDR
    par = (bin(dpidr).count("1") & 1) ^ (1 if mode == "badpar" else 0)
    w0, w1 = response(dpidr, par)
    # the pads first, no pull (see PULLS); the same Pin objects go to both SMs -- NO Pin(SWDIO, ...) after the
    # StateMachine lines (a Pin() re-init hands the pad back to the CPU: window_peer.py's 12-15 desk-check bug)
    dio = Pin(SWDIO, Pin.IN, pull=None)
    Pin(SWCLK, Pin.IN, pull=None)
    hz = machine.freq()
    sw = rp2.StateMachine(0, swd_switch, freq=hz, in_base=dio)
    dp = rp2.StateMachine(1, swd_dp, freq=hz, in_base=dio, out_base=dio, set_base=dio)
    for sm, y in ((sw, window([1] * 16 + E79E)), (dp, window([1] * 20 + [0] * 4 + A5))):
        sm.put(y)
        sm.exec("pull()")
        sm.exec("mov(y, osr)")
    dp.exec("out(null, 32)")             # dp autopulls: empty its OSR, or its first `out` takes Y's bits
    dp.exec("irq(clear, 0)")
    dp.put(w0)
    dp.put(w1)
    dp.put(w0)
    dp.put(w1)                           # two responses queued (the TX FIFO's 4 words)
    dp.active(1)
    if mode != "jtagmode":
        sw.active(1)
    print("SWD-TARGET mode %s: DPIDR 0x%08X parity %d, SWDIO GP%d / SWCLK GP%d, PIO at %d Hz; %d s -- start "
          "the run now" % (mode, dpidr, par, SWDIO, SWCLK, hz, seconds))
    t_end = time.ticks_add(time.ticks_ms(), seconds * 1000)
    switched, answered = 0, 0
    # NOTHING printed inside the loop: a print takes ms and the FIFO holds 2 responses (a run's 8 reads are
    # ~390 us apart); the loop only refills it, a pair at a time, and counts the reports
    while time.ticks_diff(t_end, time.ticks_ms()) > 0:
        if dp.tx_fifo() <= 2:
            dp.put(w0)
            dp.put(w1)
        while sw.rx_fifo():
            sw.get()
            switched += 1
        while dp.rx_fifo():
            dp.get()
            answered += 1
    dp.active(0)
    sw.active(0)
    Pin(SWDIO, Pin.IN, pull=None)        # released (the PIO stopped; the pad back to the CPU as an input)
    print("SWD-TARGET %s: switch seen %d time(s), %d request(s) answered with DPIDR 0x%08X parity %d"
          % (mode, switched, answered, dpidr, par))
