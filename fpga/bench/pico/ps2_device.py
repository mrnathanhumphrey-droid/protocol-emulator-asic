# ps2_device.py -- the Pico 2 as a PS/2 DEVICE (a keyboard) for bench test B30 `ps2` (12-25): the chip is the
# HOST (test/run_ps2.py's program; fpga/sim/bench_progs.Ps2Host). MicroPython 1.29, RP2350. Desk-written 12-25;
# NOT yet run on the Pico (the simulation's stand-in is fpga/sim/tb_bench_core.v PEER 30).
#
# THE FRAME (PS/2, device to host): start 0, 8 data bits LSB first, odd parity, stop 1. The device clocks at
# 12.5 kHz (10-16.7 kHz allowed): CLK 40 us low, 40 us high; DATA changes in the middle of CLK high (20 us after
# the rise, 20 us before the fall: >= 5 us either side), and the host reads it on CLK falling.
# OPEN DRAIN: a line is pulled LOW (the pin an output at 0) or RELEASED (an input); the bench's 4.7 kohm pull-ups
# to J11 pin 2 (the BOARD's 3V3) pull it high. The Pico never drives a line high, never joins its 3V3 to the
# board (rule S1), and nothing on these lines is 5 V (the chip's pads are 3.3 V).
#
# A PIO STATE MACHINE at 1 MHz runs one instruction, `out pindirs, 2 [19]`: 20 us a QUARTER bit on two pins,
# bit 0 = CLK (GP2), bit 1 = DATA (GP3), 1 = pulled low. A data bit is 4 quarters: (DATA, CLK released), (DATA,
# CLK low) x 2, (DATA, CLK released) -- CLK rises, 20 us later DATA changes, 20 us later CLK falls. A frame is 11
# bits = 44 quarters + 20 idle quarters (both released: 5 bit times) = 64 quarters = 4 FIFO words (autopull at 32
# bits, 16 quarters a word) = 1.28 ms (bench_progs.Ps2Host.PICO_FRAME_CYC). An empty FIFO stalls the SM on `out`
# with both lines RELEASED (every frame ends idle): a late word only lengthens the idle, it never cuts a frame.
# THE STREAM: run_ps2.FRAMES = 1C F0 1C 5A AA, over and over; 5A (index BAD = 3) is sent with a WRONG parity bit
# on every pass (run_ps2's corrupted frame: part_judges.ps2_rx must see exactly those wrong). mode 'badstop'
# (`bench.py run --fault badstop`): F0 (index STOPBAD = 1) is also sent with stop 0.
#
# WIRING (sheet B30 `ps2`, docs/HW_BENCH.md): GP2 (Pico pin 4, LEFT row 5) -> jumper -> row 25 -> 330 ohm -> row
# 28 = the CLK node (J11 B20 = board pin 0; a 4.7 kohm from row 28 to row 29); GP3 (Pico pin 5, LEFT row 6) ->
# jumper -> row 33 -> 330 ohm -> row 30 = the DATA node (J11 A20 = board pin 1; a 4.7 kohm from row 30 to row 29);
# row 29 = J11 pin 2 (3V3); Pico GND (pin 3, LEFT row 4) <- J11 pin 1. The 330 ohm limits the current if a wire is
# ever wrong (the chip's pins are IN in the table).
#
# RUN:  mpremote connect COM4 cp fpga/bench/pico/ps2_device.py :ps2_device.py
#       mpremote connect COM4 exec "import ps2_device; ps2_device.main(seconds=30)"
#   then, on the PC, `bench.py run COM9 fpga/bench/switchboard/progs/ps2/config.json ...` while it sends.
# MODES: main(seconds, mode='ok'|'badstop')
import rp2
import time
from machine import Pin

CLK_PIN, DATA_PIN = 2, 3            # consecutive: out_base = CLK, `out pindirs, 2`
SM_HZ = 1_000_000                   # 20 cycles a quarter = 20 us; a bit = 80 us = 12.5 kHz
FRAMES = (0x1C, 0xF0, 0x1C, 0x5A, 0xAA)     # test/run_ps2.py FRAMES
BAD = 3                             # run_ps2.BAD: 5A with a wrong parity bit
STOPBAD = 1                         # mode 'badstop': F0 with stop 0
IDLE_QUARTERS = 20                  # 44 + 20 = 64 quarters = 4 words a frame


@rp2.asm_pio(out_init=(rp2.PIO.IN_LOW, rp2.PIO.IN_LOW), out_shiftdir=rp2.PIO.SHIFT_RIGHT,
             autopull=True, pull_thresh=32, fifo_join=rp2.PIO.JOIN_TX)
def ps2_tx():
    # each FIFO word: 16 quarters, LSB first, 2 bits each: bit 0 CLK, bit 1 DATA; 1 = the pin an OUTPUT (its
    # value is 0: pulled low), 0 = an input (released). 1 + 19 delay = 20 SM cycles = 20 us a quarter.
    out(pindirs, 2)[19]


def frame_words(byte, bad_parity=False, stop=1):
    """-> the 4 FIFO words of one frame: 11 bits x 4 quarters, then IDLE_QUARTERS released"""
    par = (bin(byte).count("1") + 1) & 1                      # odd parity
    if bad_parity:
        par ^= 1
    q = []
    for v in [0] + [(byte >> i) & 1 for i in range(8)] + [par, stop]:
        d = (1 - v) << 1                                        # DATA pulled low for a 0
        q += [d, d | 1, d | 1, d]                               # CLK released, low, low, released
    q += [0] * IDLE_QUARTERS
    assert len(q) == 64
    return [sum(q[16 * w + i] << (2 * i) for i in range(16)) for w in range(4)]


def main(seconds=30, mode="ok"):
    if mode not in ("ok", "badstop"):
        raise ValueError("mode is 'ok' or 'badstop'")
    clk = Pin(CLK_PIN, Pin.IN, pull=None)                       # released, no internal pull (the bench's 4.7k)
    dat = Pin(DATA_PIN, Pin.IN, pull=None)
    time.sleep_ms(5)
    if clk.value() != 1 or dat.value() != 1:
        print("*** PS2-DEVICE: CLK reads %d, DATA reads %d with the Pico released -- want 1 and 1 (a pull-up "
              "missing, the board off, or a short): nothing sent" % (clk.value(), dat.value()))
        return
    words = [frame_words(b, bad_parity=(i == BAD), stop=0 if (mode == "badstop" and i == STOPBAD) else 1)
             for i, b in enumerate(FRAMES)]
    sm = rp2.StateMachine(0, ps2_tx, freq=SM_HZ, out_base=clk)
    sm.active(1)
    print("PS2-DEVICE mode %s: CLK GP%d, DATA GP%d, %d Hz clock (SM %d Hz, 20 us a quarter), frames %s, "
          "%02X with a WRONG parity%s, a frame every 1.28 ms, for %d s"
          % (mode, CLK_PIN, DATA_PIN, SM_HZ // 80, SM_HZ, " ".join("%02X" % b for b in FRAMES), FRAMES[BAD],
             (", %02X with stop 0" % FRAMES[STOPBAD]) if mode == "badstop" else "", seconds))
    t_end = time.ticks_add(time.ticks_ms(), int(seconds * 1000))
    k = 0
    while time.ticks_diff(t_end, time.ticks_ms()) > 0:
        for w in words[k % len(FRAMES)]:
            sm.put(w)                                           # blocks while the 8-word FIFO is full
        k += 1
    while sm.tx_fifo():
        pass
    time.sleep_ms(3)                                            # the last frame (1.28 ms) out of the SM
    sm.active(0)
    Pin(CLK_PIN, Pin.IN, pull=None)                             # both released for good
    Pin(DATA_PIN, Pin.IN, pull=None)
    print("PS2-DEVICE done: %d frames (%d passes of the %d)" % (k, k // len(FRAMES), len(FRAMES)))
