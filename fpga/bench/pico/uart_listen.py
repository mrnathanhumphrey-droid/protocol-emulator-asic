# uart_listen.py -- the Pico 2 as a UART LISTENER for the video's UART HELLO (bench program
# `uart_hello`, bench_progs.UartHello): the chip sends one message line, looped, at 115200 8N1;
# the Pico reads it on ONE pin (a PIO receiver: it drives nothing, so no other Pico wiring is
# disturbed) and twice a second prints the line count, how many lines were EXACTLY the message,
# and the latest line.
#
# WIRING (sheet `uart_hello`): the chip's TX (J11 A20) -> 330 ohm -> Pico GP1 (pin 2); GND shared.
# RUN:  mpremote connect COM4 cp fpga/bench/pico/uart_listen.py :uart_listen.py
#       mpremote connect COM4 exec "import uart_listen; uart_listen.main(seconds=90)"
#   then, on the PC, `bench.py run COM9 .../progs/uart_hello/config.json ...` while it listens.
# The chip sends ~230 lines a second; a line that is not exact counts a framing error, a dropped
# byte on the Pico's side, or a wrong byte from the chip -- the sim judge has the chip's side.
import rp2
import time
from machine import Pin

_MSG = b"Hello, world! from a Tiny Tapeout chip (PE)"
EXPECT = _MSG + b" " * (48 - len(_MSG))   # bench_progs.UartHello.MESSAGE less CR LF (MicroPython bytes has no ljust)


@rp2.asm_pio(in_shiftdir=rp2.PIO.SHIFT_RIGHT, fifo_join=rp2.PIO.JOIN_RX)
def _uart_rx():
    # 8 SM cycles a bit (freq = 8 x baud): wait for the start bit, then sample mid-bit
    label("start")
    wait(0, pin, 0)
    set(x, 7)                 [10]
    label("bitloop")
    in_(pins, 1)
    jmp(x_dec, "bitloop")     [6]
    jmp(pin, "good_stop")
    wait(1, pin, 0)           # a framing error: wait for idle, push nothing
    jmp("start")
    label("good_stop")
    push(block)


def main(baud=115200, seconds=60, rx=1, every_ms=500):
    pin = Pin(rx, Pin.IN, Pin.PULL_UP)
    sm = rp2.StateMachine(0, _uart_rx, freq=8 * baud, in_base=pin, jmp_pin=pin)
    sm.active(1)
    print("listening on GP%d at %d baud for %d s; expect %r" % (rx, baud, seconds, EXPECT))
    buf, lines, exact, nbytes, last = bytearray(), 0, 0, 0, b""
    t0 = time.ticks_ms()
    t_show = t0
    try:
        while time.ticks_diff(time.ticks_ms(), t0) < seconds * 1000:
            while sm.rx_fifo():
                b = sm.get() >> 24
                nbytes += 1
                if b == 0x0A:
                    line = bytes(buf).rstrip(b"\r")
                    lines += 1
                    exact += line == EXPECT
                    last = line
                    buf = bytearray()
                elif len(buf) < 120:
                    buf.append(b)
            if time.ticks_diff(time.ticks_ms(), t_show) >= every_ms:
                t_show = time.ticks_ms()
                print("%7d lines  %7d exact  | %s" % (lines, exact, last.decode("ascii", "replace")))
    finally:
        sm.active(0)
    print("DONE: %d bytes, %d lines, %d exact (%.2f %%)"
          % (nbytes, lines, exact, 100.0 * exact / lines if lines else 0.0))
