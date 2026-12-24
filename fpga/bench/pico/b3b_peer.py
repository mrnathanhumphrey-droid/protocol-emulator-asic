# b3b_peer.py -- the Pico 2 as B3b's two OUTSIDE peers (fpga/sim/bench_progs.B3bBench, the five-lane
# contention image test/b3b_a_image.hex on the switchboard): the SPI MASTER of lane 0 (the chip's SPI
# target: 1 MHz, mode 0, MISO only -- spitgt_1m's master) and the UART SENDER into lane 4 (115200 8N1).
# MicroPython 1.29, RP2350. Desk-written 12-23, NOT RUN. Needs spi_master.py on the Pico too (its spi16).
#
# THE TRIGGER (no READY lane: b3b's five lanes are all used): GP20 <- AB22 = lane 1's SPI-master CS
# (uo_out[3]). It is LOW before the run (the pad's pull-down); the release drives it HIGH (its idle) about
# 2 us before the lane's first frame takes it low (simulated 12-23: the rise at 2 cycles after the
# release). That FIRST RISE is the trigger. A 2 us pulse can slip past a MicroPython poll, so a third
# PIO SM watches the pin (wait 0, wait 1, push: one SM cycle at the CPU clock) and the CPU reads its
# FIFO. Then transaction k at trigger + D0 + k x PERIOD (1 ms, 1 ms) and, from trigger + U_START, U_N
# UART frames back to back on GP19 (spitgt's MOSI wire, now into AB21 = lane 4's input). (Even if the
# release pulse were missed, the next rise -- the end of frame 1 -- is ~28 us later: the chip's feed
# has its transaction-k bytes 0.5 ms before transaction k.)
# CLOCK: machine.freq(160 MHz) first, so the SPI SM's 4 MHz is an exact divider (40); at the default
# 150 MHz it is 37.5 and the 12-23 spitgt_1m captures saw SCK low 490 ns / a 996 ns period.
# The results are printed AFTER the run (a print inside the 1 ms loop could make a transaction late).
# WIRING (sheet `b3b`): spitgt's five wires, unchanged: GP18 SCK -> AA20, GP19 -> AB21 (now the UART),
# GP17 CS -> AB18, GP16 MISO <- AA18, GP20 <- AB22 (now lane 1's CS); 330 ohm in each line; Pico GND to
# J11 pin 1. NO 3V3 link (rule S1). GP21 is the SPI SM's MOSI and goes NOWHERE (the target is MISO-only).
# RUN: mpremote connect COM4 cp fpga/bench/pico/spi_master.py :spi_master.py
#      mpremote connect COM4 cp fpga/bench/pico/b3b_peer.py :b3b_peer.py
#      mpremote connect COM4 exec "import b3b_peer; b3b_peer.main()"     -- FIRST; then bench.py run
import machine
import rp2
import time
from machine import Pin

import spi_master as S

N, D0_US, PERIOD_US = 6, 1000, 1000          # bench_progs.B3bBench N, D0, PERIOD (60,000 cycles = 1 ms)
U_START_US, U_N = 100, 64                    # B3bBench U_START (6,000 cycles), U_N
SCK_HZ, BAUD = 1_000_000, 115_200
SCK, MISO, CS, TRIG, UTX, MOSI_SINK = 18, 16, 17, 20, 19, 21


@rp2.asm_pio(out_init=rp2.PIO.OUT_HIGH, set_init=rp2.PIO.OUT_HIGH, out_shiftdir=rp2.PIO.SHIFT_RIGHT)
def uart8n1():
    # 8 SM cycles a bit, no side-set (OUT and SET drive the same pin): start = set [6] + set x (8),
    # each data bit out [6] + jmp (8), stop = set [6] + the next frame's pull (8); idles HIGH on pull
    pull()
    set(pins, 0)            [6]
    set(x, 7)
    label("bit")
    out(pins, 1)            [6]
    jmp(x_dec, "bit")
    set(pins, 1)            [6]


@rp2.asm_pio()
def rise20():
    wait(0, gpio, 20)                        # TRIG = GP20 (a literal: asm_pio does not see module names)
    wait(1, gpio, 20)
    in_(pins, 1)
    push(block)
    label("halt")
    jmp("halt")


def uart_byte(k):
    return 0x20 + (37 * k + 5) % 95          # B3bBench.uart_rx_bytes: printable, never FF / FE


def main(timeout_s=30, freq=160_000_000):
    if freq:
        machine.freq(freq)
    cs = Pin(CS, Pin.OUT, value=1)
    # RP2350 erratum E9 (spi_master.py): discharge the trigger input before listening
    Pin(TRIG, Pin.OUT, value=0)
    time.sleep_ms(1)
    trig = Pin(TRIG, Pin.IN)
    tw = rp2.StateMachine(2, rise20, in_base=trig)
    spi = rp2.StateMachine(0, S.spi16, freq=4 * SCK_HZ, out_base=Pin(MOSI_SINK), sideset_base=Pin(SCK),
                           in_base=Pin(MISO, Pin.IN))
    ut = rp2.StateMachine(1, uart8n1, freq=8 * BAUD, out_base=Pin(UTX), set_base=Pin(UTX))
    spi.active(1)
    ut.active(1)
    tw.active(1)
    print("B3B-PEER: SCK %d Hz (SM at %d Hz, 4 cycles a bit), SPI mode 0, MISO only; UART %d baud, %d frames; "
          "CPU %d Hz" % (SCK_HZ, 4 * SCK_HZ, BAUD, U_N, machine.freq()))
    t_end = time.ticks_add(time.ticks_ms(), timeout_s * 1000)
    while not tw.rx_fifo():                  # the SM saw LOW, then lane 1's CS first rise
        if time.ticks_diff(t_end, time.ticks_ms()) < 0:
            print("B3B-PEER: no trigger (lane 1's CS never rose; start the Pico before the run)")
            tw.active(0)
            return
    t0 = time.ticks_us()
    tw.get()
    tw.active(0)
    u_at = time.ticks_add(t0, U_START_US)
    sent, rx, late = 0, [], 0
    for k in range(N):
        due = time.ticks_add(t0, D0_US + k * PERIOD_US)
        if time.ticks_diff(due, time.ticks_us()) < 0:
            late += 1
        while time.ticks_diff(due, time.ticks_us()) > 0:
            if sent < U_N and time.ticks_diff(time.ticks_us(), u_at) >= 0 and ut.tx_fifo() < 4:
                ut.put(uart_byte(sent))
                sent += 1
        tx = ((0x30 + k) << 8) | (0xC0 + k)
        spi.put(tx << 16)
        time.sleep_us(2)
        cs.value(0)
        rx.append(spi.get() & 0xFFFF)
        cs.value(1)
    while sent < U_N:                        # the rest of the frames (none at these numbers)
        if ut.tx_fifo() < 4:
            ut.put(uart_byte(sent))
            sent += 1
    time.sleep_ms(2)                         # the FIFO's last frames out
    spi.active(0)
    ut.active(0)
    bad = 0
    for k, r in enumerate(rx):
        want = ((0xA0 + k) << 8) | (0x50 + k)
        bad += r != want
        print("B3B-PEER k %d: MISO %04x%s" % (k, r, "" if r == want else "  *** want %04x" % want))
    print("B3B-PEER: %d/%d transactions read the chip's feed; %d UART frames sent; %d transaction(s) late"
          % (N - bad, N, sent, late))
