# uart_sender.py -- the Pico 2 as the UART SENDER for HW-15 (UART receive at 0 / +-3 / +-5 % baud)
# and its faults (a bad stop bit, a break). MicroPython 1.29, RP2350. Desk-written 12-11;
# DRY-RUN-VERIFIED on the Pico 12-15 (no bench run yet).
#
# A PIO state machine sends 8N1 LSB first at 115200 x (1 + err): the SM runs at 8 x the bit rate
# (each bit = 8 SM cycles), so the bit time is set by the SM's fractional clock divider: at a
# 150 MHz system clock, 150e6 / (8 x 115200 x 1.03) = 158.0, resolution 1/256 of a cycle -- the
# rate is within 0.01 % of the one asked for. The script prints the rate it got (the SM's real
# divider) so the record holds the achieved offset, not the asked one.
# The bytes: k = (37 k + 5) & FF, k = 0, 1, 2, ... (part_judges.uart_pattern), each frame followed
# by GAP_BITS idle bits: the chip pushes two bytes a frame to the PC at 115200, so the line must
# be at most half busy (10 + 20 bits = 1/3).
#
# WIRING (sheets B9 `uartrx` / B9b `uartrec`): GP0 (Pico pin 1, left row 2) -> jumper -> row 25
# -> 1 kohm -> row 28 <- J11 B20 (board pin 0); Pico GND (pin 3, left row 4) <- J11 pin 1. The 1 k
# limits the current if the pin were ever driven by the board (it is IN in the table). NO 3V3
# connection (rule S1). (12-25) Sheet B9c `uartrx230`: the same rows with a 330 ohm (the bench's resistors) in
# place of the 1 kohm.
#
# RUN:  mpremote connect COM4 cp fpga/bench/pico/uart_sender.py :uart_sender.py
#       mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=3, seconds=20)"
#   then, on the PC, `bench.py run COM6 .../progs/uartrx/config.json ...` while it sends.
# MODES: main(err_pct=0|3|-3|5|-5, seconds, mode='ok'|'badstop'|'break', gap=20|30|50, baud=115200|230400)
#   +-5 % is the RECOVERED receive's (config `uartrec`, gap=30); `uartrx` (plain 8N1) is +-3 %.
#   (12-25) baud=230400, gap=50: config `uartrx230` (sheet B9c). The chip pushes two PC bytes a frame and the PC
#   link stays 115200, so at 230400 a frame needs >= 40 bit times (gap >= 30; >= 32 at +3 %): 50 keeps uartrx's
#   margin (fpga/sim/bench_progs.UartRx230). The SM runs at 8 x 230400 x (1 + err) = 1.84 MHz (divider ~81.4).
#   --peer on the PC side must say the same: err_pct=..,mode=..,gap=50,baud=230400 (the capture judge reads it).
#   'badstop'  every 50th frame has stop = 0 (a framing error the chip's stop byte must show)
#   'break'    a BREAK (the line low for 2 frame times) is INSERTED before every 50th frame; that
#              frame is still sent after it, so the byte sequence is not interrupted
import rp2
import time
from machine import Pin, freq

TX_PIN = 0
BAUD = 115200
GAP_BITS = 20
FAULT_EVERY = 50


@rp2.asm_pio(out_init=rp2.PIO.OUT_HIGH, set_init=rp2.PIO.OUT_HIGH,
             out_shiftdir=rp2.PIO.SHIFT_RIGHT, fifo_join=rp2.PIO.JOIN_TX)
def uart_tx():
    # each FIFO word: bits 0..9 = the frame's line levels in order (start, d0..d7, stop),
    # bits 10..31 = the idle bits after it, - 1; 8 SM cycles a bit (out [6] + jmp)
    pull(block)
    set(x, 9)
    label("bit")
    out(pins, 1)[6]
    jmp(x_dec, "bit")
    out(x, 22)
    label("idle")
    set(pins, 1)[6]
    jmp(x_dec, "idle")


def frame_word(byte, stop=1, gap=GAP_BITS):
    lv = [0] + [(byte >> i) & 1 for i in range(8)] + [stop]
    w = sum(b << i for i, b in enumerate(lv))
    return w | ((gap - 1) << 10)


def start_sm(rate):
    pin = Pin(TX_PIN, Pin.OUT, value=1)
    sm = rp2.StateMachine(0, uart_tx, freq=int(8 * rate), out_base=pin, set_base=pin)
    sm.active(1)
    return sm


def send_break(sm, rate, gap=GAP_BITS):
    """a BREAK: the line LOW for 2 frame times (2 x 30 bits), then idle: the SM stopped, the pin
    taken back as a plain output, then the SM restarted"""
    while sm.tx_fifo():
        pass
    # the last frame's bits + idle out of the SM: 40 bits (gap 20 / 30, as before 12-25), 10 + gap past that
    time.sleep_us(int(max(40, 10 + gap) * 1e6 / rate))
    sm.active(0)
    pin = Pin(TX_PIN, Pin.OUT, value=0)
    time.sleep_us(int(2 * 30 * 1e6 / rate))
    pin.value(1)
    time.sleep_us(int(20 * 1e6 / rate))
    return start_sm(rate)


def main(err_pct=0, seconds=20, mode="ok", gap=GAP_BITS, baud=BAUD):
    """gap: idle bits after each frame -- 20 for `uartrx` (2 PC bytes a frame), 30 for `uartrec`
    (the recovered receive pushes 3 bytes a frame: start, data, stop), (12-25) 50 for `uartrx230`.
    baud: the nominal rate (115200; 230400 for `uartrx230`), err_pct applied to it"""
    rate = baud * (1 + err_pct / 100.0)
    sm = start_sm(rate)
    # the achieved rate: the SM's divider is 16.8 fixed point (1/256 of a cycle)
    div = freq() / (8 * rate)
    div_q = round(div * 256) / 256
    got = freq() / (8 * div_q)
    print("UART-SENDER mode %s: nominal %d, gap %d: asked %+.2f %% -> %.1f baud, achieved %.1f baud (%+.3f %%)"
          % (mode, baud, gap, err_pct, rate, got, (got / baud - 1) * 100))
    t_end = time.ticks_add(time.ticks_ms(), int(seconds * 1000))
    k = 0
    while time.ticks_diff(t_end, time.ticks_ms()) > 0:
        b = (37 * k + 5) & 0xFF
        fault = k % FAULT_EVERY == FAULT_EVERY - 1
        if mode == "break" and fault:
            sm = send_break(sm, rate, gap)
        sm.put(frame_word(b, 0 if (mode == "badstop" and fault) else 1, gap))
        k += 1
    time.sleep_ms(50)
    sm.active(0)
    print("UART-SENDER done: %d frames" % k)
