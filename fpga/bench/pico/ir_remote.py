# ir_remote.py -- the Pico 2 as an NEC IR REMOTE (HW-12 IR receive; HW_BENCH §6 row 12's fault:
# a bad repeat code). MicroPython 1.29, RP2350. Desk-written 12-11, NOT YET RUN.
#
# ONE PIO state machine makes the 38 kHz carrier and the NEC envelope: each FIFO word is one
# element, bit 0 = mark (carrier) / space, bits 31..1 = its length in carrier cycles - 1. The SM
# runs at 988 kHz: a carrier cycle is 26 SM cycles (set 1 [12], set 0 [11], jmp) = 38.0 kHz,
# 50 % duty. NEC: leader 9 ms mark = 342 carrier cycles, 4.5 ms space = 171, a bit = 21 cycles
# mark (552.6 us, -1.8 % of 562.5) + 21 (0) or 64 (1) of space, stop mark 21; a repeat code =
# 342 mark, 86 space (2.25 ms), 21 mark; frames 108 ms apart (NEC).
#
# WIRING: GP15 (Pico pin 20, breadboard row 21) -- 220 ohm -- IR LED (TSAL6200) anode; cathode
# -- Pico GND (pin 18, row 19). (3.3 - 1.2 V) / 220 = 9.5 mA: inside the RP2350 pad's 12 mA.
# Point it at the TSOP38238 from 10-30 cm. The TSOP's OUT goes to the board (wiring sheet
# `nec_rx`): VS from J11 3V3, NOT from the Pico (safety rule S1); Pico GND and J11 GND joined.
#
# RUN (mpremote soft-resets the Pico on connect, so copy the file and call main):
#   mpremote connect COM4 cp fpga/bench/pico/ir_remote.py :ir_remote.py
#   mpremote connect COM4 exec "import ir_remote; ir_remote.main('ok', 20)"
# MODES: 'ok'         frame (address 00, command 45) every 108 ms, then repeat codes
#        'frames'     a full frame every 108 ms (no repeat codes)
#        'badrepeat'  frame, then repeat codes with a WRONG space (3.4 ms instead of 2.25):
#                     a receiver must reject them (the fault row)
#        'badcmd'     the command's complement wrong: the receiver's check must reject the frame
import rp2
import time
from machine import Pin

SM_HZ = 988_000                  # 26 SM cycles = one 38.0 kHz carrier cycle
LED_PIN = 15
CARRIER = 38_000
FRAME_PERIOD_MS = 108
ADDR, CMD = 0x00, 0x45


@rp2.asm_pio(set_init=rp2.PIO.OUT_LOW, out_shiftdir=rp2.PIO.SHIFT_RIGHT)
def nec_tx():
    wrap_target()
    label("top")
    pull(block)
    out(y, 1)                    # bit 0: mark?
    out(x, 31)                   # the length - 1, carrier cycles
    jmp(not_y, "space")
    label("mark")
    set(pins, 1)[12]
    set(pins, 0)[11]
    jmp(x_dec, "mark")
    jmp("top")                   # not a label past the last instruction: that jumped off the program
    label("space")
    set(pins, 0)[12]
    nop()[11]
    jmp(x_dec, "space")
    wrap()


def el(mark, cycles):
    return ((cycles - 1) << 1) | (1 if mark else 0)


def frame_words(addr=ADDR, cmd=CMD, badcmd=False):
    ncmd = (~cmd & 0xFF) ^ (0x01 if badcmd else 0)
    w = [el(1, 342), el(0, 171)]
    for byte in (addr, ~addr & 0xFF, cmd, ncmd):
        for i in range(8):
            w += [el(1, 21), el(0, 64 if (byte >> i) & 1 else 21)]
    return w + [el(1, 21), el(0, 21)]


def repeat_words(bad=False):
    return [el(1, 342), el(0, 129 if bad else 86), el(1, 21), el(0, 21)]


def send(sm, words):
    for x in words:
        sm.put(x)


def main(mode="ok", n=20):
    sm = rp2.StateMachine(0, nec_tx, freq=SM_HZ, set_base=Pin(LED_PIN))
    sm.active(1)
    print("IR-REMOTE mode %s, %d frames, carrier %.1f kHz" % (mode, n, SM_HZ / 26 / 1000))
    t = time.ticks_ms()
    for k in range(n):
        if mode in ("ok", "badrepeat") and k > 0:
            send(sm, repeat_words(bad=(mode == "badrepeat")))
        else:
            send(sm, frame_words(badcmd=(mode == "badcmd")))
        t = time.ticks_add(t, FRAME_PERIOD_MS)
        while time.ticks_diff(t, time.ticks_ms()) > 0:
            pass
    time.sleep_ms(200)
    sm.active(0)
    Pin(LED_PIN, Pin.OUT).value(0)
    print("IR-REMOTE done")
