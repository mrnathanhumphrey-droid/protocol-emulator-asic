# SD-slot pin map: measured on the board, 2026-12-09

**Result: all six micro-SD slot balls confirmed against schematic sheet 10.**

| Sniffer pin | FPGA ball | SD signal | Recorded count (0.5 s) |
|---|---|---|---|
| CLK | AA20 | SD_CLK | LED (front, led0) |
| CMD | AB21 | SD_CMD (R80 4.7 kΩ pull-up) | 0x01F4 |
| DAT0 | AB18 | SD_DATA0 | 0x01F4 |
| DAT1 | AA18 | SD_DATA1 | 0x01F4 (+ LED, 4th from front) |
| DAT2 | AB22 | SD_DATA2 | 0x01F4 |
| CD (= DAT3) | AA21 | SD_DATA3 | 0x01F4 |

The sniffer's "CD" pin is micro-SD contact 2 (CD/DAT3), wired to SD_DATA3. Its "VCC" pin is the slot's 3.3 V.

## Method (listen-only: the FPGA never drives these balls)

- **FPGA:** `v1_uart/` (UART report) and `v2_leds/` (UART report + LEDs + a 6 s LED walk + a UART copy on J11 B20).
  Both set the six balls as LVCMOS33 inputs with PULLDOWN; `build.tcl` refuses to write a bitstream unless
  every SD ball sits on a plain IBUF. Each counts rising edges per 0.5 s and prints
  `AA20:hhhh AB21:hhhh AB18:hhhh AA18:hhhh AB22:hhhh AA21:hhhh` on the board UART (115200).
  Bitstreams (not tracked): v1 sha256 fa4bce06a35e5f36…, v2 14653ea0a9e9…. Built at 1 core with Vivado 2026.1.
- **Stimulus:** Pico 2, MicroPython 1.29.0, `pico_1khz.py` (1 kHz PWM on GP15), through 1 kΩ into one sniffer
  pin at a time; Pico GND to sniffer GND. `pico_tone_check2.py` verifies the tone by reading the SIO input
  register without reconfiguring the pin (100 edges / 100 ms measured). ⚠ Every `mpremote` connection
  soft-resets the Pico, which stops the PWM: re-run the tone script after any other mpremote command.
- **Breadboard:** the Pico sits in **row 2** (pin N = row N+1): GND (pin 18) = row 19, GP15 (pin 20) = row 21.
- **Record:** `pinmap_log.txt` (every reading, with the wire position Nathan reported). The all-zero lines
  before 20:46 were taken with the wiring one breadboard row off (rows 18/20 instead of 19/21).

## Side finding

The v2 LED on ball **H19** (3rd from front) did not light with DAT0 (AB18) toggling, while the UART showed AB18 at 0x01F4: the
LED ball map in `fpga/pa100t/pa100t_uart.xdc` has at least one wrong entry (the vendor README already warns
that schematic sheet 15's LED balls are stale). The UART report is the authority.
