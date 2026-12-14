# vcheck.py -- THE BENCH VOLTMETER (no multimeter on the bench): the Pico 2's ADC0 (GP26, pin 31,
# breadboard row 11, right side) through a 2:1 divider reads a line up to ~6.6 V.
#
# WIRING (HW_BENCH safety rule S3; the module powered, NOTHING of it connected to an FPGA pad):
#   the line under test -- 10k -- row X -- 10k -- Pico GND (pin 38, row 4)
#   row X -- GP26 (pin 31, row 11)
#   the module's GND -- Pico GND (pin 38, row 4)
# Two EQUAL resistors (10k + 10k; any equal pair 4.7k..100k): V_line = 2 x V_adc.
# ⛔ The Pico's 3V3 (pin 36, row 6) is never wired to the module or the board.
#
# Run: mpremote connect COM4 run fpga/bench/pico/vcheck.py
# Prints 10 readings 0.2 s apart and a verdict: <= 3.6 V "OK for a 3.3 V pad", > 3.6 V "STOP".
# The ADC's own reference is the Pico's 3V3 (ADC_VREF); its error is a few percent: enough to tell
# 3.3 V from 5 V, not a calibration.
# Desk-written 12-11, NOT YET RUN.
import machine
import time

DIVIDER = 2.0          # 10k + 10k
VREF = 3.3
PAD_MAX = 3.6          # LVCMOS33 VIH max / the Artix-7 HR bank's abs. max is 3.75 V (VCCO + 0.55)

adc = machine.ADC(26)
vals = []
for i in range(10):
    raw = adc.read_u16()
    v = raw / 65535.0 * VREF * DIVIDER
    vals.append(v)
    print("VCHECK %d raw %5d line %.2f V" % (i, raw, v))
    time.sleep(0.2)
vmax = max(vals)
print("VCHECK max %.2f V min %.2f V -> %s" % (vmax, min(vals),
      "OK for a 3.3 V pad" if vmax <= PAD_MAX else "STOP: above %.1f V, do NOT connect to the board" % PAD_MAX))
