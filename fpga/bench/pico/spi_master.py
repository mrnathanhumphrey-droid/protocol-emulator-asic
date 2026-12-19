# spi_master.py -- the Pico 2 as the SPI MASTER for HW-6 (the chip as SPI target; OD-11), and its
# faults (SCK above the limit, a CS glitch). MicroPython 1.29, RP2350. Desk-written 12-11, NOT RUN.
#
# The chip runs `spitgt` (fpga/sim/bench_progs.SpiTarget): it raises READY at its release; this
# script waits for READY, then runs N = 6 transactions D0 = 1 ms + k x 2 ms after it, mode 0,
# 2 bytes each: MOSI k = 30+k, C0+k; it reads MISO and expects A0+k, 50+k (the chip's feed).
# ⛔ WHY PIO, NOT machine.SPI (12-11 switchboard sim): the target samples its FIRST MOSI bit d
# (20 cycles) after CS falls (CPHA 0: the change edge of bit 7 is the CS fall), so the master must
# put bit 7 on MOSI BEFORE CS falls. A hardware SPI drives MOSI only once its transfer starts --
# after the CPU drops CS -- and the target read the previous transaction's last bit there. Here a
# PIO state machine sets bit 15 on MOSI, then waits for CS low, then clocks 16 bits.
# PICO_SPI_SCK (the certificate's arming premise): the SM runs at 4 x SCK, so SCK = SM_HZ / 4
# exactly as the divider gives it -- printed; the DSLogic measures it.
#
# WIRING (sheet `spitgt`): GP18 SCK -> AA20 (sniffer CLK), GP19 MOSI -> AB21 (sniffer CMD),
# GP17 CS -> AB18 (DAT0), GP16 MISO <- AA18 (DAT1), GP20 READY <- AB22 (DAT2); 330 ohm in each
# line; Pico GND to J11 pin 1. NO 3V3 link (rule S1).
# RUN:  start the Pico FIRST (it waits for READY), then `bench.py run` on the PC:
#       mpremote connect COM4 cp fpga/bench/pico/spi_master.py :spi_master.py
#       mpremote connect COM4 exec "import spi_master; spi_master.main('ok')"
# MODES: 'ok' (500 kHz) | 'fast' (2 MHz: above the 500 kHz MOSI-capture limit -- expected WRONG
#        bytes, the fault row) | 'glitch' (transaction 3: CS pulses high 2 us between its two bytes:
#        the target has no CS abort -- expected desync from there; a reload recovers)
import rp2
import time
from machine import Pin

N, D0_US, PERIOD_US = 6, 1000, 2000
SCK, MOSI, MISO, CS, READY = 18, 19, 16, 17, 20


@rp2.asm_pio(out_init=rp2.PIO.OUT_LOW, sideset_init=rp2.PIO.OUT_LOW,
             out_shiftdir=rp2.PIO.SHIFT_LEFT, in_shiftdir=rp2.PIO.SHIFT_LEFT)
def spi16():
    pull(block)            .side(0)
    set(x, 15)             .side(0)
    out(pins, 1)           .side(0)        # bit 15 on MOSI BEFORE CS falls
    wait(0, gpio, 17)      .side(0)        # CS = GP17 (a literal: asm_pio does not see module names)
    nop()                  .side(0)[7]     # tCSS margin (the target drives MISO 6 cycles after CS)
    label("bit")
    in_(pins, 1)           .side(1)[1]     # SCK rises: sample MISO (mode 0)
    out(pins, 1)           .side(0)        # SCK falls: the next MOSI bit
    jmp(x_dec, "bit")      .side(0)
    push(block)            .side(0)


def main(mode="ok", timeout_s=30):
    sck_hz = 2_000_000 if mode == "fast" else 500_000
    cs = Pin(CS, Pin.OUT, value=1)
    # RP2350 erratum E9 (12-15, measured on this bench): a GPIO input that was driven high keeps
    # reading high after the driver lets go (the chip's pads go OFF after a run). Discharge it:
    # drive GP20 low 1 ms (through the 330 ohm: <= 10 mA even if the chip drove it), then listen
    Pin(READY, Pin.OUT, value=0)
    time.sleep_ms(1)
    ready = Pin(READY, Pin.IN)
    # in_base: Pin(MISO, Pin.IN), not Pin(MISO): a bare Pin(id) leaves the pad as it was, and on the
    # RP2350 a pad nobody configured since reset has its input isolated (the PIO would read 0s)
    sm = rp2.StateMachine(0, spi16, freq=4 * sck_hz, out_base=Pin(MOSI), sideset_base=Pin(SCK),
                          in_base=Pin(MISO, Pin.IN))
    sm.active(1)
    print("SPI-MASTER mode %s: SCK %d Hz (SM at %d Hz, 4 cycles a bit)" % (mode, sck_hz, 4 * sck_hz))
    t_end = time.ticks_add(time.ticks_ms(), timeout_s * 1000)
    while ready.value():                     # a LOW first: a fresh run's READY rise
        if time.ticks_diff(t_end, time.ticks_ms()) < 0:
            print("SPI-MASTER: READY stayed high (start the Pico before the run)")
            return
    while not ready.value():
        if time.ticks_diff(t_end, time.ticks_ms()) < 0:
            print("SPI-MASTER: no READY")
            return
    t0 = time.ticks_us()
    bad = 0
    for k in range(N):
        while time.ticks_diff(time.ticks_add(t0, D0_US + k * PERIOD_US), time.ticks_us()) > 0:
            pass
        tx = ((0x30 + k) << 8) | (0xC0 + k)
        sm.put(tx << 16)
        time.sleep_us(2)                     # the SM has set bit 15 on MOSI
        cs.value(0)
        if mode == "glitch" and k == 3:
            time.sleep_us(20)                # inside the first byte (16 us at 500 kHz) ...
            cs.value(1)
            time.sleep_us(2)
            cs.value(0)
        rx = sm.get() & 0xFFFF
        cs.value(1)
        want = ((0xA0 + k) << 8) | (0x50 + k)
        bad += rx != want
        print("SPI-MASTER k %d: MOSI %04x MISO %04x%s" % (k, tx, rx, "" if rx == want else "  *** want %04x" % want))
    sm.active(0)
    print("SPI-MASTER %s: %d/%d transactions read the chip's feed" % (mode, N - bad, N))
