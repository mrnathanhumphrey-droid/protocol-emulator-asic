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
# ⭐ 12-20 (Nate's go: the 1 MHz mode-0 and 500 kHz mode-1 witnesses for PICO_SPI_SCK / _TCSS):
#   sck_hz=   overrides the mode's rate (None = as before: 'fast' 2 MHz, else 500 kHz -- the
#             'ok' / 'fast' / 'glitch' runs are unchanged). The SM runs at 4 x sck_hz; on the
#             RP2350's 150 MHz clock 500 kHz is divider 75, 1 MHz 37.5 (fractional: SM cycles
#             alternate 37 / 38 clocks, but every 2-cycle SCK phase is exactly 75 clocks = 500 ns).
#   spi_mode= 0 (spi16, as before) | 1 (spi16_m1: CPOL 0, CPHA 1 -- MOSI changes on SCK's RISE, both
#             sides sample on the FALL; the target drives MISO at the rise).
#   e.g. main('ok', sck_hz=1_000_000) (the 1 MHz mode-0 witness), main('ok', spi_mode=1) (500 kHz
#   mode 1). The print keeps `SCK <n> Hz` (spi_premise.witness() reads the rate from this log).
# ⭐ 12-23 (desk-written, NOT RUN): spi_mode= 2 (spi16_m2: CPOL 1, CPHA 0 -- spi16 with SCK inverted:
#   idles HIGH, bit 15 on MOSI before CS, both sides sample on the FALL, MOSI changes on the rise) |
#   3 (spi16_m3: CPOL 1, CPHA 1 -- spi16_m1 inverted: idles HIGH, MOSI changes on the FALL, both sides
#   sample on the RISE). SCK is HIGH at every CS fall (sideset_init OUT_HIGH; every non-bit word
#   side 1). Same preamble, so the same t_CSS (to the first edge, a FALL in modes 2 / 3). The chip
#   images: spitgt_m2 / spitgt_m3. Modes 0 / 1 (spi16, spi16_m1) are unchanged.
# ⭐ 1 MHz note (12-23 runs 2 / 3): at the default 150 MHz the 1 MHz divider is 37.5 (fractional) and
#   the capture saw SCK low 490 ns / a 996 ns period; `machine.freq(160_000_000)` before main() makes
#   it exact (160 MHz / 4 MHz = 40).
# t_CSS (CS fall -> the first SCK edge, a RISE in both modes; premises.PICO_SPI_TCSS): the CPU drops
#   CS; the SM's `wait` passes on its next tick (0-1 SM cycle + the 2-clock input synchroniser),
#   `nop [7]` takes 8 more, the bit loop's first word raises SCK on the 9th: t_CSS = 9-10 SM cycles
#   = 2.25-2.5 x the SCK period. 500 kHz: 4.5-5.0 us (measured 4.6 us min, B12 run 5); 1 MHz:
#   2.25-2.5 us; 2 MHz: 1.125-1.25 us; mode 1 has the same preamble: 4.5-5.0 us at 500 kHz.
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


@rp2.asm_pio(out_init=rp2.PIO.OUT_LOW, sideset_init=rp2.PIO.OUT_LOW,
             out_shiftdir=rp2.PIO.SHIFT_LEFT, in_shiftdir=rp2.PIO.SHIFT_LEFT)
def spi16_m1():
    # MODE 1 (CPOL 0, CPHA 1): no bit before CS -- bit 15 goes out on the FIRST rise. The preamble
    # is spi16's less its early `out`, so t_CSS is the same 9-10 SM cycles.
    pull(block)            .side(0)
    set(x, 15)             .side(0)
    wait(0, gpio, 17)      .side(0)        # CS = GP17
    nop()                  .side(0)[7]     # tCSS margin (as spi16)
    label("bit")
    out(pins, 1)           .side(1)[1]     # SCK rises: the next MOSI bit (mode 1: change on the rise)
    in_(pins, 1)           .side(0)        # SCK falls: sample MISO (the target drove it at the rise)
    jmp(x_dec, "bit")      .side(0)
    push(block)            .side(0)


@rp2.asm_pio(out_init=rp2.PIO.OUT_LOW, sideset_init=rp2.PIO.OUT_HIGH,
             out_shiftdir=rp2.PIO.SHIFT_LEFT, in_shiftdir=rp2.PIO.SHIFT_LEFT)
def spi16_m2():
    # MODE 2 (CPOL 1, CPHA 0): spi16 with every side-set inverted -- SCK idles HIGH
    pull(block)            .side(1)
    set(x, 15)             .side(1)
    out(pins, 1)           .side(1)        # bit 15 on MOSI BEFORE CS falls
    wait(0, gpio, 17)      .side(1)        # CS = GP17
    nop()                  .side(1)[7]     # tCSS margin (as spi16)
    label("bit")
    in_(pins, 1)           .side(0)[1]     # SCK falls: sample MISO (mode 2)
    out(pins, 1)           .side(1)        # SCK rises: the next MOSI bit
    jmp(x_dec, "bit")      .side(1)
    push(block)            .side(1)


@rp2.asm_pio(out_init=rp2.PIO.OUT_LOW, sideset_init=rp2.PIO.OUT_HIGH,
             out_shiftdir=rp2.PIO.SHIFT_LEFT, in_shiftdir=rp2.PIO.SHIFT_LEFT)
def spi16_m3():
    # MODE 3 (CPOL 1, CPHA 1): spi16_m1 with every side-set inverted -- SCK idles HIGH
    pull(block)            .side(1)
    set(x, 15)             .side(1)
    wait(0, gpio, 17)      .side(1)        # CS = GP17
    nop()                  .side(1)[7]     # tCSS margin (as spi16)
    label("bit")
    out(pins, 1)           .side(0)[1]     # SCK falls: the next MOSI bit (mode 3: change on the fall)
    in_(pins, 1)           .side(1)        # SCK rises: sample MISO (the target drove it at the fall)
    jmp(x_dec, "bit")      .side(1)
    push(block)            .side(1)


PROGS = {0: spi16, 1: spi16_m1, 2: spi16_m2, 3: spi16_m3}


def main(mode="ok", timeout_s=30, sck_hz=None, spi_mode=0):
    if sck_hz is None:
        sck_hz = 2_000_000 if mode == "fast" else 500_000
    if spi_mode not in PROGS:
        print("SPI-MASTER: spi_mode %r (0, 1, 2 or 3)" % (spi_mode,))
        return
    cs = Pin(CS, Pin.OUT, value=1)
    # RP2350 erratum E9 (12-15, measured on this bench): a GPIO input that was driven high keeps
    # reading high after the driver lets go (the chip's pads go OFF after a run). Discharge it:
    # drive GP20 low 1 ms (through the 330 ohm: <= 10 mA even if the chip drove it), then listen
    Pin(READY, Pin.OUT, value=0)
    time.sleep_ms(1)
    ready = Pin(READY, Pin.IN)
    # in_base: Pin(MISO, Pin.IN), not Pin(MISO): a bare Pin(id) leaves the pad as it was, and on the
    # RP2350 a pad nobody configured since reset has its input isolated (the PIO would read 0s)
    sm = rp2.StateMachine(0, PROGS[spi_mode], freq=4 * sck_hz, out_base=Pin(MOSI),
                          sideset_base=Pin(SCK), in_base=Pin(MISO, Pin.IN))
    sm.active(1)
    print("SPI-MASTER mode %s: SCK %d Hz (SM at %d Hz, 4 cycles a bit)%s"
          % (mode, sck_hz, 4 * sck_hz, (", SPI mode %d" % spi_mode) if spi_mode else ""))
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
        time.sleep_us(2)                     # the SM has set bit 15 on MOSI (mode 0)
        cs.value(0)
        if mode == "glitch" and k == 3:
            time.sleep_us(10_000_000 // sck_hz)   # 10 SCK periods: inside the first byte (20 us at 500 kHz) ...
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
