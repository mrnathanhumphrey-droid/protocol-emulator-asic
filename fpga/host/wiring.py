"""wiring.py -- THE WIRING SHEET OF EVERY BENCH TEST, generated from its config.json
(docs/HW_VALIDATION_PLAN.md A5, audit PLAN_REDTEAM #4 / #5).

ONE SOURCE: the board-pin -> chip-pin routing comes from the exported config's `table` (the
switchboard routes exactly that); this file adds only what the config cannot know -- which
module pin each routed board pin goes to, the module's power and pull-ups, the jumper ends, the
DSLogic probes, and the pre-power checks. `python fpga/host/wiring.py` rewrites the generated
block of docs/HW_BENCH.md (between the WIRING-SHEETS markers); `--check` fails if it is stale.

BENCH FACTS (Nathan, 12-09/12-10; fpga/bench/sd_pinmap/README.md):
  * J11 (SIP4 male header on the board): pin 1 GND at the BOARD EDGE, pin 2 3V3, pin 3 B20
    (board pin 0), pin 4 A20 (board pin 1). Jumper end on J11: FEMALE.
  * The SD-slot sniffer (soldered; its pins carry the slot's signals): CLK AA20 (board pin 2),
    CMD AB21 (3, the board's R80 4.7k pull-up to 3V3), DAT0 AB18 (4), DAT1 AA18 (5), DAT2 AB22 (6),
    CD = DAT3 AA21 (7), VCC = the board's 3V3, GND. Jumper end on the sniffer: FEMALE (its header
    pins, as used for the 12-09 pin map -- check before the first wire of a session).
  * Every switchboard pad: LVCMOS33, DRIVE 8 mA, SLOW, PULLDOWN; OFF (input) until 'G'.
  * Breadboard: the Pico 2 in rows 2-21 (left side: row = Pico pin + 1; right side: row =
    42 - pin, so 3V3 pin 36 = row 6, GND pin 38 = row 4, GP26/ADC0 pin 31 = row 11). Modules go
    from row 30 down, one module per row range, never in rows 2-21. Jumper end on a breadboard
    row: MALE.

SAFETY RULES (every sheet repeats them; HW_BENCH §8):
  S1 NEVER join the Pico's 3V3 (row 6) to J11 pin 2 / the sniffer VCC: two regulators fighting.
     The Pico and the board share GND only (J11 pin 1 <-> Pico GND, row 19 or row 4).
  S2 NEVER drive an unpowered module, and never power a module whose pull-ups would feed an
     unpowered FPGA pad: board ON and module powered first, then `bench.py run` (the pads stay
     OFF until 'G'); after the session, BREAK (bench.py does) before unplugging.
  S3 A MODULE OF UNKNOWN LOGIC VOLTAGE is measured before any of its lines touches a pad: the Pico
     ADC through a 2:1 divider (two equal resistors, 10k + 10k, from the line to GND; the middle
     to GP26 = row 11), fpga/bench/pico/vcheck.py prints the line's voltage. Over 3.6 V: STOP.
  S4 A ground lead on J11 pin 4 while the chip drives it shorts the pad: count from the board edge.
"""
from __future__ import annotations

import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
PROGS = os.path.join(ROOT, "fpga", "bench", "switchboard", "progs")
DOC = os.path.join(ROOT, "docs", "HW_BENCH.md")
BEGIN, END = "<!-- WIRING-SHEETS BEGIN (fpga/host/wiring.py) -->", "<!-- WIRING-SHEETS END -->"

#: board pin -> (where it is, the jumper end there)
BOARD = ["J11 pin 3 (B20)", "J11 pin 4 (A20)", "sniffer CLK (AA20)", "sniffer CMD (AB21, 4.7k pull-up)",
         "sniffer DAT0 (AB18)", "sniffer DAT1 (AA18)", "sniffer DAT2 (AB22)", "sniffer CD/DAT3 (AA21)"]
BOARD_END = "F"                         # J11 and the sniffer: female jumper ends
MODES = {"PP": "push-pull out", "OD": "open drain", "IN": "input"}

SAFETY = ["S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.",
          "S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.",
          "S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one."]

#: per program: the bench test's name, the part, the module placement, per ROUTED board pin the
#: module pin it goes to (and the jumper end there), power, pull-ups, extra wires, checks, notes
SHEETS = {
    "spiflash": dict(
        test="B1 SPI flash JEDEC ID (HW-10)", part="Winbond W25Q128JV (SOIC-8 on a breakout)",
        place="breakout in rows 30-33 (pins 1-4 one side, 5-8 the other side of the gap)",
        pins={0: ("CLK (pin 6)", "M"), 1: ("DI / IO0 (pin 5)", "M"), 2: ("/CS (pin 1)", "M"),
              4: ("DO / IO1 (pin 2)", "M")},
        power="VCC (pin 8) <- J11 pin 2 (3V3); GND (pin 4) <- J11 pin 1",
        pullups="none needed: /WP (pin 3) and /HOLD (pin 7) tied to VCC (3V3) on the breadboard",
        extra=["/WP (pin 3) -> 3V3 row, /HOLD (pin 7) -> 3V3 row"],
        checks=["the part runs at 2.7-3.6 V: J11 3V3 only"],
        notes="PASSED 12-11 (records/spiflash1_2026-12-11.json)."),
    "i2cfram": dict(
        test="B3 I2C FRAM write + read-back (HW-2)", part="Adafruit #1895 MB85RC256V breakout (0x50)",
        place="breakout's 8-pin header in a row strip (order VCC, GND, WP, SCL, SDA, A2, A1, A0 per its silkscreen)",
        pins={0: ("SCL", "M"), 1: ("SDA", "M")},
        power="VCC <- J11 pin 2 (3V3); GND <- J11 pin 1",
        pullups="the breakout's own 10k on SCL and SDA ONLY (to its VCC = 3V3; J11 B20/A20 have no board "
                "resistor). NO extra resistor: the config is EDGE-PACED (HW-SB3, 12-13: the glue paces the feed "
                "on SCL's falls, so the 10k's slower rise no longer runs the feed out; simulated at the plain-10k "
                "and 3x rise). Needs the HW-SB3 bitstream. (12-13 on HW-SB2's time-paced feed: 10k + a 47k by "
                "mistake failed TX-full, 31 cycles a bit; 10k || 4.7k passed 21/21, 13 cycles a bit.)",
        extra=["A0, A1, A2, WP left open (the breakout pulls them low: address 0x50, writes enabled)"],
        checks=["VCC is the board's 3V3, so the pull-ups are 3V3: no voltage check needed"],
        notes="TO RERUN on HW-SB3 with the plain 10k (the edge-paced config, re-exported 12-13). "
              "PASSED 12-13 with the 4.7k pull-ups on HW-SB2's time-paced feed (records/i2cfram_2026-12-13_4k7_capture.json + "
              "records/i2cfram_repeats_2026-12-13/, 21/21; capture judge 97.4 kHz, UM10204 ok). The failed runs "
              "and their captures are kept (records/i2cfram_2026-12-13_fail*, captures/i2cfram_fail*). Fresh random "
              "bytes every run (bench.py data slots); the PC judge needs no capture, the capture judge adds UM10204 timing."),
    "ds18b20": dict(
        test="B4 1-Wire DS18B20, ROM + Convert T + scratchpad (HW-2)",
        part="DS18B20 waterproof probe (red VDD, black GND, yellow DQ: check the probe's own label)",
        place="probe leads into rows 30 (VDD), 31 (DQ), 32 (GND)",
        pins={3: ("DQ (yellow), row 31", "M"), 4: ("row 31 (the JUMPER: AB18 to the DQ row)", "M")},
        power="VDD (red) <- J11 pin 2 (3V3); GND (black) <- J11 pin 1 (VDD-powered, not parasitic)",
        pullups="AB21's on-board 4.7k (R80) to 3V3 is the 1-Wire pull-up: add NONE",
        extra=["⛔ the AB18 <-> AB21 JUMPER: sniffer DAT0 and sniffer CMD both to row 31 (the program "
               "drives DQ on AB21 and samples it on AB18; without the jumper every bit reads the "
               "pad's pull-down)"],
        checks=["probe VDD on 3V3 only"],
        notes="PASSED 12-13 (records/ds18b20_2026-12-13.json + records/ds18b20_repeats_2026-12-13/, 21/21, ROM "
              "28 8A 7A A9 11 00 00 30, 22.19-22.25 C) + a palm series (records/ds18b20_palm_2026-12-13/, "
              "fpga/host/ds18b20_series.py): HOLD 40/40 24.6 -> 33.9 C in 87 s, RELEASE 150/150 31.9 -> 23.4 C in "
              "329 s. The bench probe's leads: red VDD, yellow DQ, BLUE GND. Two phases with a 1.0 s host wait "
              "between them (Convert T, tCONV <= 750 ms)."),
    "spifram": dict(
        test="B2 SPI FRAM MB85RS64V: RDID + write / read-back (HW-10)",
        part="MB85RS64V (SOP-8 on a breakout: 1 /CS, 2 SO, 3 /WP, 4 VSS, 5 SI, 6 SCK, 7 /HOLD, 8 VDD)",
        place="breakout in rows 34-37 (the W25Q128's wiring, moved to the FRAM: same four signals)",
        pins={0: ("SCK (pin 6)", "M"), 1: ("SI (pin 5)", "M"), 2: ("/CS (pin 1)", "M"),
              4: ("SO (pin 2)", "M")},
        power="VDD (pin 8) <- J11 pin 2 (3V3); VSS (pin 4) <- J11 pin 1",
        pullups="/CS: 10k to 3V3 (keeps the part deselected while the chip is held and the pad is OFF "
                "with its pull-down); /WP (pin 3) and /HOLD (pin 7) to 3V3",
        extra=["/WP and /HOLD -> the 3V3 row", "10k from /CS to the 3V3 row"],
        checks=["the part is 3.0-3.6 V: J11 3V3 only"],
        notes="PASSED 12-13 (records/spifram_2026-12-13.json + records/spifram_repeats_2026-12-13/, 21/21 runs, "
              "RDID 04 7F 03 02). The bench part is the Adafruit breakout (VCC GND HOLD SCK MISO MOSI CS WP): "
              "HOLD and WP jumpered to its VCC row, 10k CS to VCC. The B1 wiring with the FRAM in the flash's "
              "place; fresh random data every run."),
    "w25q": dict(
        test="B1b SPI flash W25Q128 data: erase, program, SFDP + read-back (HW-10)",
        part="Winbond W25Q128JV (the B1 part, same breakout)",
        place="as B1 (rows 30-33)",
        pins={0: ("CLK (pin 6)", "M"), 1: ("DI / IO0 (pin 5)", "M"), 2: ("/CS (pin 1)", "M"),
              4: ("DO / IO1 (pin 2)", "M")},
        power="VCC (pin 8) <- J11 pin 2 (3V3); GND (pin 4) <- J11 pin 1",
        pullups="/CS: 10k to 3V3 (the run reloads the chip between its three phases; the pad is OFF "
                "with its pull-down meanwhile); /WP and /HOLD to 3V3",
        extra=["/WP (pin 3), /HOLD (pin 7) -> 3V3 row", "10k from /CS (pin 1) to the 3V3 row"],
        checks=["J11 3V3 only"],
        notes="PASSED 12-13 (records/w25q_2026-12-13.json + records/w25q_repeats_2026-12-13/, 21/21 runs, "
              "fresh bytes each). The bench part is a 6-pin breakout (VCC CS D0 GND SLK D1) with /WP, /HOLD "
              "tied on the board. Three images, one run: erase 7FF000h (1.0 s wait), program 4 fresh bytes "
              "(0.05 s), status + SFDP + read. Erases only the part's last 4 KB sector."),
    "lan8720": dict(
        test="B5 MDIO to the LAN8720A: ID registers + a write / read-back (HW-x MDIO)",
        part="LAN8720A module (its 50 MHz oscillator on board; pins per its silkscreen: VCC, GND, MDC, "
             "MDIO, ... -- the RMII pins stay unconnected)",
        place="module off the breadboard on the desk; FEMALE-FEMALE jumpers to its header",
        pins={0: ("MDC", "F"), 3: ("MDIO", "F")},
        power="VCC <- J11 pin 2 (3V3; the module is a 3.3 V part, check its silkscreen says 3V3); "
              "GND <- J11 pin 1",
        pullups="AB21's on-board 4.7k is the MDIO pull-up (802.3 22.2.4.5 wants one); the module may "
                "have its own (1.5k typical): both to 3V3, fine",
        extra=["nothing on the RMII pins (TXD0/1, TX_EN, RXD0/1, CRS_DV, REF_CLK)",
               "no Ethernet cable in the module's jack"],
        checks=["the module's VCC pin is 3V3 (some boards are 5 V-in with a regulator: then 5 V is "
                "NOT on any signal pin -- check with vcheck.py on MDIO with the module powered and "
                "unconnected: <= 3.6 V)"],
        notes="PASSED 12-13 (records/lan8720_2026-12-13.json + records/lan8720_repeats_2026-12-13/, 21/21): PHY at address 1, ID 0007 / C0F1 (LAN8720A rev 1), 00AA written and read back, 0000 restored; the turnaround samples read 00 except register 3 (10) on every run. Bench board: the black 'LAN8720 ETH Board', 2x7 right-angle header off the breadboard (F-F jumpers), rows from the VCC end: VCC, GND, MDC (edge-side pin) / MDIO (inner pin). addresses PHY 0 AND 1 (the PHYAD0 strap's two values); the judge wants one to answer "
              "0007 / C0Fx and the mask register to read back 00AA then 0000."),
    "i2s_tone": dict(
        test="B6 I2S tone to the PCM5102A, LOOPED (HW-13)",
        part="PCM5102A module (pins VIN, GND, LCK, DIN, BCK, SCK; back jumpers H1L FLT, H2L DEMP, "
             "H3L XSMT, H4L FMT -- check the labels on your board)",
        place="module in rows 40-45",
        pins={0: ("BCK", "M"), 1: ("DIN", "M"), 2: ("LCK (= WS)", "M")},
        power="VIN <- J11 pin 2 (3V3); GND <- J11 pin 1",
        pullups="none",
        extra=["SCK -> GND (the module's SCK pad bridged to GND, or a jumper SCK to the GND row): "
               "the DAC's 3-wire PLL mode", "jumpers: FMT (H4L) = L (I2S), XSMT (H3L) = H (unmuted), "
               "FLT (H1L) = L, DEMP (H2L) = L",
               "earbuds / an amplifier on the 3.5 mm jack, LOW volume first"],
        checks=["first power-up: the module alone on J11 3V3, nothing else connected: the board's "
                "3V3 must stay up (the board's power LED) -- no hidden short"],
        notes="PASSED 12-13: capture judge 864 words (records/i2s_tone_2026-12-13.json, captures/i2s_tone_2026-12-13.dsl); HEARD over a 30.0 s loop (records/i2s_tone_2026-12-13_heard.json). First power-up from the Pico 3V3 alone: LED on, Pico alive. The bench module: 6-pin header in the breadboard (VIN GND LCK DIN BCK SCK), SCK jumpered to GND; the 9 side holes need no pins (H1L-H4L set FLT/DEMP/XSMT/FMT). 48.08 kHz (BCK 1.538 MHz = 32 fS): the PLL mode has no 8 kHz entry (TI SLAS859C "
              "Table 11), so the 8 kHz `i2s` config can only be judged on the DSLogic. A 1 kHz "
              "square wave at -18 dBFS; the run loops (--seconds, default 30)."),
    "10baset_loop": dict(
        test="B8 10BASE-T into a PC, LOOPED (HW-8)",
        part="SparkFun 13021 MagJack breakout (RJ45 + magnetics); its TD+ / TD- pins per its silkscreen",
        place="breakout in rows 50-55",
        pins={1: ("220 ohm -> TD+ (series resistor in the breadboard row between)", "M"),
              2: ("220 ohm -> TD- (series resistor in the breadboard row between)", "M")},
        power="none: the magnetics are passive; the breakout's LEDs unconnected",
        pullups="none. The TX centre tap (TCT, if the breakout brings it out) UNCONNECTED: the drive "
                "is DC-coupled through the pads, so a grounded / powered centre tap would short them",
        extra=["GND of the breakout NOT needed (the transformer isolates); J11 GND only for the DSLogic",
               "SERIES RESISTORS, the calculation (audit #4): TD+ and TD- are driven in opposite levels, "
               "so the current runs pad -> R -> winding -> R -> pad. Pad limit 8 mA (DRIVE 8): "
               "2R >= 3.3 V / 8 mA = 412 ohm -> R = 220 ohm each (E12 above 206): I = 3.3 / 440 = "
               "7.5 mA. Level at the PC: the cable + the PC's 100 ohm termination reflect ~100 ohm "
               "through the 1:1 transformer: 3.3 x 100 / (440 + 100) = 0.61 V peak differential. "
               "802.3-2015 14.3.1.3.2: a receiver must REJECT below 300 mV peak; a compliant TX is 2.2-2.8 V "
               "into 100 ohm and the worst cable (11.5 dB) leaves ~0.58 V, so 0.61 V on a short cable is "
               "at the floor a compliant receiver must accept -- marginal by design; keep the cable short",
               "the RJ45 to the PC's port; the PC's port set to 10 Mb/s half duplex if it lets you; "
               "Wireshark on that interface, capture filter `ether proto 0x88b5`"],
        checks=["no voltage source on the MagJack side; nothing to check"],
        notes="see below"),
    "nec_carrier_full": dict(
        test="B7 NEC IR TX, the whole frame on the 38 kHz carrier (HW-12)",
        part="TSAL6200 IR LED (long lead = anode) + TSOP38238 receiver (pins, facing the dome: 1 OUT, "
             "2 GND, 3 VS)",
        place="LED in rows 60-61, TSOP in rows 63-65 facing the LED from 5-20 cm (or on another breadboard)",
        pins={1: ("270 ohm -> LED anode (row 60); LED cathode (row 61) -> GND", "M")},
        power="TSOP VS <- J11 pin 2 (3V3) through 100 ohm, with 0.1 uF from VS to GND at the TSOP "
              "(its datasheet's supply filter); TSOP GND <- J11 pin 1",
        pullups="none (the TSOP's output has its own pull-up to VS)",
        extra=["LED RESISTOR, the calculation: (3.3 V - ~1.2 V LED forward drop at under 10 mA) / 270 ohm = "
               "7.8 mA <= the pad's 8 mA (DRIVE 8). Range at 8 mA: tens of cm, enough for the desk",
               "DSLogic: probe 0 on J11 A20 (the carrier), probe 1 on the TSOP OUT (row 63): the capture "
               "judge reads probe 0; probe 1 is the receiver's view (active LOW)"],
        checks=["TSOP VS from J11 3V3 only"],
        notes="654 pushes: one whole frame (address 00, command 45) per run; repeat runs give repeat "
              "frames. A phone camera sees the LED flicker (most phone cameras see 940 nm)."),
    "nec_rx": dict(
        test="B7b NEC IR RECEIVE: the TSOP's output sampled by the chip (HW-12)",
        part="TSOP38238 (1 OUT, 2 GND, 3 VS) + the Pico 2 as the remote (fpga/bench/pico/ir_remote.py, "
             "its own IR LED on GP15 via 220 ohm)",
        place="TSOP in rows 63-65; the Pico in rows 2-21, its LED in rows 25-26",
        pins={0: ("TSOP OUT (row 63)", "M")},
        power="TSOP VS <- J11 pin 2 (3V3) via 100 ohm + 0.1 uF; TSOP GND <- J11 pin 1. The Pico from "
              "USB; Pico GND (row 19) joined to J11 pin 1 -- the ONLY Pico-board connection",
        pullups="the TSOP's internal pull-up (to its VS = the board's 3V3): no resistor",
        extra=["Pico: `mpremote connect COM4 exec \"import ir_remote; ir_remote.main('frames', 40)\"` "
               "(a frame every 108 ms), THEN `bench.py run` (a 279 ms window: two or three frames)",
               "fault run: mode 'badrepeat' -- the part judge must report the bad repeat codes"],
        checks=["S1: the Pico's 3V3 is not connected to anything on the board side"],
        notes="the chip samples every 140.6 us (a quarter NEC unit); the PC decodes."),
    "uartrx": dict(
        test="B9 UART receive at 0 / +-3 % baud from the Pico (HW-15)",
        part="the Pico 2 (fpga/bench/pico/uart_sender.py: PIO UART, 115200 x (1 + err))",
        place="the Pico in rows 2-21",
        pins={0: ("1 kohm -> Pico GP0 (pin 1, row 2)", "M")},
        power="the Pico from USB; Pico GND (pin 3, left row 4) joined to J11 pin 1",
        pullups="none (the Pico drives the line; the chip pin is IN)",
        extra=["`mpremote connect COM4 exec \"import uart_sender; uart_sender.main(err_pct=3, seconds=30)\"`, "
               "then `bench.py run` while it sends (once per offset: 0, +3, -3)",
               "faults: mode 'badstop' (one framing error per 50 frames: the stop byte shows it), "
               "mode 'break'"],
        checks=["S1"],
        notes="+-5 % is the recovered receive's (test/run_recv.py) claim, not this 8N1 program's "
              "(certified -3..+3 %): a +-5 % run here is expected to fail and is recorded as such."),
    "can_ack": dict(
        test="B10 CAN receive + OUR ACK, USB-CAN dongle at 500 kbit/s (HW-9)",
        part="SN65HVD230 module (3.3 V: VCC, GND, D = TXD, R = RXD, CANH, CANL; check for an on-board 120 ohm) "
             "+ the USB-CAN dongle",
        place="module in rows 70-74",
        pins={0: ("D (TXD) -- and 10k from D to 3V3", "M"), 1: ("R (RXD)", "M")},
        power="VCC <- J11 pin 2 (3V3); GND <- J11 pin 1; the dongle from the PC's USB",
        pullups="10k from D (TXD) to 3V3: recessive while the chip is held (the pad is released until "
                "the program's first LEVEL)",
        extra=["CANH / CANL to the dongle's CANH / CANL; 120 ohm across CANH-CANL at EACH end (the module's "
               "own counts as one; the dongle may have a switchable one)",
               "Rs pin (slope control) of the SN65HVD230 to GND (high speed) if the module brings it out",
               "the dongle: 500 kbit/s, NORMAL mode (not listen-only), sending ID 123h DLC 2 data A5 5A "
               "every 10 ms; its software's TX-OK / ACK-error counters are the validation"],
        checks=["the module is a 3.3 V part (SN65HVD230 VCC 3.0-3.6 V): J11 3V3"],
        notes="the ACK program certifies under model/lane_cert.py form A at 500 k / 1 m (max 48 m); a "
              "bad-CRC frame must get NO ACK (the dongle then retransmits / counts an error)."),
    "rs485": dict(
        test="B11 RS-485: TX with DE, back through a second transceiver (HW-11)",
        part="two MAX3485-type modules (A: DI, DE, /RE, RO; B: the same) -- check each module's chip "
             "marking: a MAX485 is a 5 V part (STOP: rule S3)",
        place="A in rows 80-83, B in rows 85-88",
        pins={0: ("A: DI", "M"), 1: ("B: RO", "M"), 2: ("A: DE and A: /RE (tied)", "M")},
        power="both VCC <- J11 pin 2 (3V3); both GND <- J11 pin 1",
        pullups="B: DE and /RE to GND (receive only). The bus A-A, B-B between the modules, 120 ohm at "
                "each end if the modules do not fit one; the modules' bias resistors keep an idle bus "
                "at 1 (check: without bias, B's RO is undefined while A is off)",
        extra=["DSLogic: probe 0 = DI, 1 = RO, 2 = DE: the DE lead / lag are judged off it"],
        checks=["each module's logic level with vcheck.py on RO (module powered, B receiving, A off): "
                "<= 3.6 V"],
        notes="message 52 53 34 38 every 100 bits; DE leads the start bit by one bit and falls at the "
              "last stop bit's end."),
}

SHEETS.update({
    "spitgt": dict(
        test="B12 SPI target, the Pico as master, mode 0 at 500 kHz (HW-6)",
        part="the Pico 2 (fpga/bench/pico/spi_master.py)",
        place="the Pico in rows 2-21; 330 ohm in each of the five lines, on the breadboard",
        pins={2: ("330 ohm -> Pico GP18 SCK (pin 24, right row 18)", "M"),
              3: ("330 ohm -> Pico GP19 MOSI (pin 25, right row 17)", "M"),
              4: ("330 ohm -> Pico GP17 CS (pin 22, right row 20)", "M"),
              5: ("330 ohm -> Pico GP16 MISO (pin 21, right row 21)", "M"),
              6: ("330 ohm -> Pico GP20 READY in (pin 26, right row 16)", "M")},
        power="the Pico from USB; Pico GND (pin 23, right row 19) to J11 pin 1",
        pullups="none (AB21's on-board 4.7k sits on MOSI: harmless, the Pico drives it)",
        extra=["start spi_master.py FIRST (it waits for READY), then `bench.py run`",
               "faults: mode 'fast' (2 MHz: wrong bytes expected), 'glitch' (desync expected)",
               "PICO_SPI_SCK: the DSLogic on SCK (probe 0) measures it; the script prints the SPI's rate"],
        checks=["S1"],
        notes="Pico pin numbers: GP16 = pin 21, GP17 = 22, GP18 = 24, GP19 = 25, GP20 = 26 (right side: "
              "row = 42 - pin). CHECK each row against the Pico's silkscreen before wiring."),
    "ina233": dict(
        test="B13 INA233EVM: PMBus with PEC (HW-14)",
        part="TI INA233EVM (its I2C header: SCL, SDA, GND; address jumpers A0 / A1 -- both to GND = 40h)",
        place="the EVM on the desk; FEMALE jumpers to its header pins (check the EVM user guide)",
        pins={0: ("EVM SCL", "F"), 1: ("EVM SDA", "F")},
        power="the EVM's own supply per its user guide; its GND to J11 pin 1",
        pullups="the EVM's I2C pull-ups go to ITS supply: vcheck.py on SCL and SDA FIRST (EVM powered, "
                "nothing to the board): over 3.6 V = STOP (then: cut its pull-ups to 3V3 per the guide)",
        extra=["the shunt NOT in the board's supply for this test (the protocol test reads the "
               "calibration register and TI_MFR_ID; a power measurement is a later step)"],
        checks=["rule S3 on SCL and SDA (the EVM's pull-up voltage is UNVERIFIED)"],
        notes="writes MFR_CALIBRATION (fresh X, bit 15 = 0), reads it back, restores 0001h, reads TI_MFR_ID "
              "5449h; every write PEC must be ACKed by the device, every read PEC checked on chip. EDGE-PACED "
              "config (12-13, as B3): needs the HW-SB3 bitstream; the EVM's unknown pull-ups no longer matter "
              "to the feed (simulated at the plain-10k rise)."),
    "ws2812": dict(
        test="B14 WS2812B NeoPixel Stick 8 (new)",
        part="Adafruit NeoPixel Stick 8 (5V, GND, DIN) + a level shifter",
        place="the stick off the breadboard; the shifter in rows 90-93",
        pins={1: ("the shifter's LV side -> its HV side -> the stick's DIN", "M")},
        power="the stick's 5V from a 5 V supply (USB 5 V), its GND joined to J11 pin 1",
        pullups="BSS138-type shifter: 10k LV pull-up to 3V3, 1k (NOT 10k) HV pull-up to 5 V",
        extra=["SPEED CHECK, the calculation: the HV side rises through its pull-up: with 10k and ~30 pF "
               "(DIN + wiring + the MOSFET) tau = 300 ns, 10-90 % = 660 ns -- longer than T0H (333 ns): "
               "unusable. With 1k: tau = 30 ns, 66 ns 10-90 %; the low side then sinks 5 V / 1k = 5 mA "
               "through the MOSFET into the pad (<= 8 mA). Or a 74AHCT125 (no pull-up), or the stick at "
               "~4.3 V (5 V through a diode: VIH 0.7 x 4.3 = 3.0 V, a direct 3.3 V drive)",
               "verify at the stick's DIN with the DSLogic (capture_judge `ws2812` reads T0H / T1H / T0L / "
               "T1L against both tables) -- ⛔ the DSLogic's input on a 5 V line: UNVERIFIED, check its "
               "spec first, else probe the LV side and the shifter's HV side through a 2:1 divider"],
        checks=["the 5 V never reaches a pad: the shifter's LV side on J11 A20 only"],
        notes="8 pixels, dim distinct colours (part of the judge is your eye: pixel 1 red, 2 green, 3 blue, "
              "4 yellow, 5 cyan, 6 magenta, 7 white, 8 orange)."),
    "dshot600": dict(
        test="B15 ESC: DShot600 zero-throttle packets, LOOPED (new) -- PROPS OFF",
        part="a salvaged ESC (BLHeli_S / BLHeli_32: DShot600 capable) + its motor, NO PROPELLER",
        place="ESC on the desk; its signal lead (and its signal GND) to the breadboard",
        pins={1: ("100 ohm -> the ESC's signal wire", "M")},
        power="the ESC's battery / bench supply with a current limit (<= 1 A); its BEC output UNUSED",
        pullups="none",
        extra=["⛔ FIRST, with the ESC powered and its signal NOT connected: vcheck.py on the signal "
               "wire -- some ESCs pull it to their 5 V BEC: over 3.6 V = STOP (a 3.3 V-tolerant buffer then)",
               "value 0 (disarmed) every 1 ms: the ESC should play its arming tones; the motor must not turn"],
        checks=["props OFF; current-limited supply; rule S3 on the signal"],
        notes="DShot300 does not fit the generator's 63-cycle slots; DShot600 does."),
    "servo": dict(
        test="B15b ESC / servo: standard PWM 1000 us every 20 ms, LOOPED (new) -- PROPS OFF",
        part="the same ESC (or a servo)",
        place="as B15",
        pins={1: ("100 ohm -> the ESC / servo signal", "M")},
        power="as B15",
        pullups="none",
        extra=["vcheck.py on the signal first (as B15)", "1000 us = an ESC's zero throttle: arming tones only"],
        checks=["props OFF; rule S3"],
        notes="no host data: the feed is the 20 ms mark."),
    "clockout": dict(
        test="B16 board clock accuracy: 1 kHz from the 60 MHz oscillator (HW-5)",
        part="the DSLogic + the Pico 2 (fpga/bench/pico/clock_check.py)",
        place="the Pico in rows 2-21",
        pins={1: ("1 kohm -> Pico GP16 (pin 21, right row 21); DSLogic probe 0 on J11 A20", "M")},
        power="the Pico from USB; Pico GND to J11 pin 1",
        pullups="none",
        extra=["a LOOP config: `bench.py run ... --seconds 120`; clock_check.main(10000, 3) meanwhile",
               "the DSLogic: a long capture (>= 10 s at a low rate: 10 MHz is enough to count edges), "
               "its timebase accuracy recorded beside the result"],
        checks=["S1"],
        notes="exactly 60,000 board cycles a period: f_board = 60,000 x f_measured."),
})

SHEETS["uartrec"] = dict(
    test="B9b UART receive with CLOCK RECOVERY at 0 / +-3 / +-5 % (HW-15)",
    part="the Pico 2 (fpga/bench/pico/uart_sender.py, gap=30)",
    place="the Pico in rows 2-21 (the B9 wiring)",
    pins={0: ("1 kohm -> Pico GP0 (pin 1, row 2)", "M")},
    power="the Pico from USB; Pico GND (pin 3, left row 4) joined to J11 pin 1",
    pullups="none (the Pico drives the line; the chip pin is IN)",
    extra=["`mpremote connect COM4 exec \"import uart_sender; uart_sender.main(err_pct=5, seconds=30, gap=30)\"` "
           "then `bench.py run`; once per offset 0, +3, -3, +5, -5",
           "faults: mode 'badstop' (one framing error per 50 frames), mode 'break' (a 00 frame with stop 0, "
           "then the pattern resumes)"],
    checks=["S1"],
    notes="run_recv's recovered receive (lane 1); the chip pushes 3 bytes a frame, so the sender's gap is 30 bits.")

SHEETS["window"] = dict(
    test="B18 WINDOW peer: lane-B edges just inside / just outside each bound (HW-7)",
    part="the Pico 2 (fpga/bench/pico/window_peer.py)",
    place="the Pico in rows 2-21 (the B9 wiring)",
    pins={0: ("A: 1 kohm -> Pico GP14 (pin 19, left row 20)", "M"),
          1: ("SCK (the hit marker): no module, DSLogic probe only", "-"),
          2: ("MARK (a fired window): no module, DSLogic probe only", "-"),
          4: ("B: 330 ohm -> Pico GP15 (pin 20, left row 21)", "M")},
    power="the Pico from USB; Pico GND (pin 18, left row 19) joined to J11 pin 1",
    pullups="none (the Pico drives B; A is the chip's push-pull output)",
    extra=["`bench.py export window` first: its config carries window_lo_cycles / window_hi_cycles "
           "(the sim's bounds, board cycles A fall -> B fall) and window_band",
           "`mpremote connect COM4 exec \"import window_peer; window_peer.main(LO, HI, 3, 20)\"` with "
           "LO / HI from the config (margin 3 > the band 2), THEN `bench.py run`: the Pico waits for A",
           "the DSLogic: all four probes at >= 200 MHz, triggered on probe 0 (A) falling, >= 10 ms "
           "(the Pico's 140 passes take ~3 ms; the passes after them have no B: all LATE)"],
    checks=["S1", "the 330 ohm on B (AB18) and the 1 kohm on A, not swapped"],
    notes="the judge is the capture (capture_judge `window`): every pass's verdict on the pins, "
          "monotone in the measured A -> B offset up to the 2-cycle band, early / hit / late all seen; "
          "the PC stream is empty.")

SHEETS["usb"] = dict(
    test="B17 USB keyboard on a PC (HW-3)",
    part="a USB-A (or micro-B) breakout cable to the PC: D+, D-, GND, VBUS",
    place="breakout in rows 95-98",
    pins={0: ("D+ (green)", "M"), 1: ("D- (white)", "M"), 4: ("1.5 kohm -> D- (the low-speed attach pull-up)", "M")},
    power="VBUS (5 V) NOT connected to anything on the board side; GND -> J11 pin 1",
    pullups="1.5k from AB18 (HI while the run is live) to D-: a LOW-speed device appears only while "
            "the chip runs",
    extra=["⛔ VBUS: 5 V never on a pad; leave it unconnected (or to a 5 V-tolerant monitor only)",
           "keep D+ / D- short (< 10 cm on the breadboard): 1.5 Mb/s low speed, the pads are DRIVE 8 SLOW"],
    checks=["the breakout's colours against its silkscreen; VBUS isolated"],
    notes="needs the rebuilt switchboard (PP feedback + the HI pin); the host's enumeration is the judge.")

# (12-14) THE v2.1 PIT WIDTH TESTS (fpga/host/pitw.py): one sheet per family; every config of the
# family has the same wiring (the notes list them and their Pico step)
SHEETS["pitw_lb_bin_s0"] = dict(
    test="B19 PIT width LOOPBACK: the glue's pulse generator into the PIT capture (v2.1 EN_PITW)",
    part="none: the switchboard's own generator (pe_bench_core.v GEN) drives the AA20 pad; the chip "
         "samples that pad (IN, uio[3]) through its input buffer",
    place="nothing on the breadboard",
    pins={2: ("NOTHING -- the glue drives this pad itself (push-pull, table bit 6 GEN): leave AA20 "
              "unconnected; a DSLogic probe on it is optional (it shows the generated pulses)", "-")},
    power="none",
    pullups="none",
    extra=["the four configs, one run each (`bench.py run` reads the results with 'B' and judges them): "
           "pitw_lb_bin_s0 (s 0: 37 / 75-cycle highs -> BIN), pitw_lb_val_s3 (s 3: 2,400..4,800-cycle "
           "highs at a 48,000-cycle period -> VAL), pitw_lb_sep_in_s2 (s 2: 40 / 61 ticks -> BIN, just "
           "inside b > 1.5 a), pitw_lb_sep_out_s2 (s 2: 40 / 60 ticks = 1.5 a -> NO width record)",
           "a Pico left wired to J11 B20 from the sweep does no harm here: the loopback uses AA20"],
    checks=["AA20 (sniffer CLK) has nothing attached: the glue drives it push-pull while the run is live"],
    notes="needs the HW-SB4 bitstream (the GEN generator and the 'B' readback are glue changes of 12-14). "
          "Cycle-exact: each run's width record must equal the config's sim_record byte for byte, and "
          "pass the tolerance judge (1 tick).")
SHEETS["pitw_pico_bin_s0"] = dict(
    test="B20 PIT width PICO SWEEP: PIO pulses across the prescaler range (v2.1 EN_PITW)",
    part="the Pico 2 (fpga/bench/pico/pulse_sweep.py: one PIO state machine at 150 MHz)",
    place="the Pico in rows 2-21; the 330 ohm in the breadboard between GP15's row and the jumper",
    pins={0: ("330 ohm -> Pico GP15 (pin 20, left row 21)", "M")},
    power="the Pico from USB; Pico GND (pin 18, left row 19) joined to J11 pin 1",
    pullups="none (the Pico drives the line push-pull; the chip pin is IN)",
    extra=["per step: start the Pico FIRST -- `mpremote connect COM4 exec \"import pulse_sweep; "
           "pulse_sweep.main('<step>', 20)\"` -- then `bench.py run` the step's config within its 20 s; "
           "the Pico prints `stall 0` at the end (stall 1: the run does not count)",
           "steps -> configs: bin_s0 -> pitw_pico_bin_s0; edge_in_s3 -> pitw_pico_edge_in_s3; edge_out_s3 -> "
           "pitw_pico_edge_out_s3; servo3ms -> pitw_pico_ovf_s0 AND pitw_pico_val_s1 (the same pulses at "
           "s 0 and s 1); below_s6 -> pitw_pico_below_s6",
           "copy the script once: `mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py`"],
    checks=["S1", "the 330 ohm in series on GP15 (a Pico pin against a pad that is OFF has no path; the "
            "resistor limits a wiring mistake to 10 mA)"],
    notes="needs the HW-SB4 bitstream ('B'). Judged by tolerance only: 1 + (2 + W x 100 ppm) / 2^s ticks "
          "(+1/16 on a BIN mean); a no-claim step passes only with NO width record on uio[3].")

# (12-14, V21-9) THE TIER-1 TESTS ON THE LOCKED CHIP (fpga/host/tier1.py, fpga/host/pitw.py TESTS
# pitw_t1_*): which rule claims WS2812 / DShot / SENT, and the prescale that moves each into the width
# class. One sheet per family; the notes list the family's configs.
SHEETS["pitw_t1_lb_ws2812_s0"] = dict(
    test="B21 V21-9 tier 1 LOOPBACK: real WS2812 / DShot / SENT frames and the chip's own outputs from GEN",
    part="none: the switchboard's generator (pe_bench_core.v GEN) plays the frames on the AA20 pad; the "
         "chip samples that pad (IN, uio[3]) through its input buffer",
    place="nothing on the breadboard",
    pins={2: ("NOTHING -- the glue drives this pad itself (push-pull, table bit 6 GEN): leave AA20 "
              "unconnected; a DSLogic probe on it is optional (it shows the frames)", "-")},
    power="none",
    pullups="none",
    extra=["the eleven configs, one run each (`bench.py run` reads the results with 'B' and judges them; "
           "every one is cycle-exact: its record must equal the config's sim_record): "
           "pitw_t1_lb_ws2812_s0 (MANCHESTER: v2 first), pitw_t1_lb_ws2812_s2 (BIN 24 / 48 cycles), "
           "pitw_t1_lb_chipws_s0 (the chip's own ws2812 output: BIN 20 / 44), pitw_t1_lb_dshot300_s0 "
           "(NRZ_ASYNC), pitw_t1_lb_dshot300_s2 (BIN 75 / 150), pitw_t1_lb_dshot150_s0 (NRZ_ASYNC), "
           "pitw_t1_lb_dshot150_s3 (BIN 150 / 300), pitw_t1_lb_dshot600_s2 (BIN 37.5 / 75), "
           "pitw_t1_lb_chipdshot_s0 (the chip's own dshot600 output, value 0: NRZ_ASYNC), "
           "pitw_t1_lb_sent_s0 (NRZ_ASYNC), pitw_t1_lb_sent_s6 (VAL V2: 7 / 51 / 12 ticks of 3 us)"],
    checks=["AA20 (sniffer CLK) has nothing attached: the glue drives it push-pull while the run is live"],
    notes="needs HW-SB4 (GEN + 'B'). A pass: the run prints `PIT width (...)` with the expected claim, the "
          "record == sim_record, and `self-check: bit-exact` (the golden on the chip's own stored capture).")
SHEETS["pitw_t1_pico_dshot300_s0"] = dict(
    test="B22 V21-9 tier 1 PICO FRAMES: real DShot300 / DShot150 / SENT / WS2812 frames from PIO",
    part="the Pico 2 (fpga/bench/pico/pulse_sweep.py: one PIO state machine at 150 MHz, DMA-fed)",
    place="the Pico in rows 2-21; the 330 ohm in the breadboard between GP15's row and the jumper",
    pins={0: ("330 ohm -> Pico GP15 (pin 20, left row 21)", "M")},
    power="the Pico from USB; Pico GND (pin 18, left row 19) joined to J11 pin 1",
    pullups="none (the Pico drives the line push-pull; the chip pin is IN)",
    extra=["copy the script once: `mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py`",
           "per config: start the Pico FIRST -- `mpremote connect COM4 exec \"import pulse_sweep; "
           "pulse_sweep.main('<step>', 20)\"` -- then `bench.py run` the config within its 20 s; the Pico "
           "prints `stall 0` at the end (stall 1: the run does not count)",
           "steps -> configs: dshot300 -> pitw_t1_pico_dshot300_s0 (NRZ_ASYNC) AND pitw_t1_pico_dshot300_s2 "
           "(BIN 75 / 150 cycles); dshot150 -> pitw_t1_pico_dshot150_s3 (BIN 150 / 300); sent3us -> "
           "pitw_t1_pico_sent_s0 (NRZ_ASYNC) AND pitw_t1_pico_sent_s6 (VAL V2); ws2812 -> "
           "pitw_t1_pico_ws2812_s1 (BIN 24 / 48 OR MANCHESTER: recorded which)",
           "⛔ NO ESC on this line: the dshot300 / dshot150 steps carry THROTTLE values up to 2047 (the ESC "
           "test, B23, uses the esc_safe steps)"],
    checks=["S1", "the 330 ohm in series on GP15"],
    notes="needs HW-SB4 ('B'). Judged by tolerance (1 + (2 + W x 100 ppm) / 2^s ticks, +1/16 on a BIN mean) "
          "AND the self-check (the golden on the chip's own stored capture == its records, byte for byte).")
SHEETS["pitw_t1_part_esc300_s2"] = dict(
    test="B23 V21-9 tier 1 on a REAL ESC's signal line: DShot300 / DShot150, stop + beacon frames only",
    part="one ESC (BLHeli_32 / AM32 / Bluejay, DShot) with its motor, mounted, NO PROPELLER; the Pico 2 "
         "as the flight controller (pulse_sweep.py steps esc_safe300 / esc_safe150)",
    place="the Pico in rows 2-21; the ESC's signal lead to a breadboard row of its own (row 30, node S); "
          "the 330 ohm from GP15's row (21) to row 30",
    pins={0: ("row 30 (node S: the ESC's signal wire, the 330 ohm from Pico GP15)", "M")},
    power="the ESC + motor from THEIR OWN supply (battery or bench supply at the ESC's rating, current-"
          "limited to ~1 A: the motor never turns); that supply's leads go to the ESC's power pads ONLY, "
          "never to the breadboard. The Pico from USB",
    pullups="none (the Pico drives push-pull through 330 ohm; the ESC's input has its own resistor)",
    extra=["the ESC's signal GROUND (the thin black lead beside the signal) -> the breadboard GND rail, "
           "joined to Pico GND (row 19) and J11 pin 1: the ONE shared ground; the ESC's power ground is "
           "not wired anywhere else",
           "the ESC's BEC / 5 V lead (red, on 3-wire signal leads) -> NOT CONNECTED: insulate it",
           "order: board on, Pico on, start the step (`pulse_sweep.main('esc_safe300', 60)`), THEN power "
           "the ESC (it must see zero-throttle frames at power-up to arm): it plays its power-up tones, the "
           "arming tone, then beeps on the BEACON1 frames -- the audible witness that it decodes our "
           "frames; then `bench.py run` the config",
           "configs: esc_safe300 -> pitw_t1_part_esc300_s2 (BIN 75 / 150 cycles); esc_safe150 -> "
           "pitw_t1_part_esc150_s3 (BIN 150 / 300). The frames are DShot commands 0 (MOTOR_STOP) and 1 "
           "(BEACON1), telemetry bit set: NO THROTTLE VALUE IS EVER SENT",
           "after the run: unplug the ESC's supply FIRST, then stop the Pico"],
    checks=["S1", "no propeller on the motor", "the ESC's supply current-limited; its leads only on the "
            "ESC power pads", "the BEC lead insulated", "the signal pair's ground is the thin lead beside "
            "the signal, not the power ground"],
    notes="needs HW-SB4 ('B'). Judged by tolerance and the self-check; the ESC's arming tone + beeps are "
          "recorded in the run's note (they show the frames are valid DShot to a real decoder).")
SHEETS["pitw_t1_part_ws2812_dout_s1"] = dict(
    test="B24 V21-9 tier 1 on a REAL WS2812B: LED 1's own re-timed DOUT",
    part="a short WS2812B strip (>= 2 LEDs; cut from the reel), the Pico 2 driving its DIN (step ws2812: "
         "3 LEDs of GRB data), a 1N4001 (or any silicon diode) and a 1 kohm + 2.2 kohm divider",
    place="the Pico in rows 2-21; the strip's leads to rows 30-32; the diode across rows 34-35; the divider "
          "in rows 36-38",
    pins={0: ("row 37 (the divider's middle: DOUT of LED 1 -> 1 kohm -> row 37 -> 2.2 kohm -> GND)", "M")},
    power="strip VDD from the Pico's VBUS (pin 40, right row 2: USB 5 V) THROUGH the diode (anode to "
          "VBUS): VDD ~4.3 V, so the Pico's 3.3 V DIN clears the WS2812B's 0.7 VDD = 3.0 V; strip GND "
          "to the GND rail",
    pullups="none; DOUT swings to VDD (~4.3 V): ONLY through the divider (2.2 / 3.2 x 4.3 = 2.96 V) to the pad",
    extra=["DIN of LED 1 <- 330 ohm <- Pico GP15 (row 21)",
           "the sniffed line is the pad BETWEEN LED 1 and LED 2 (DOUT 1 = DIN 2): solder a lead to it -> "
           "1 kohm -> row 37",
           "S3 FIRST: with the board's jumper NOT yet on row 37, run the step and measure row 37 with "
           "fpga/bench/pico/vcheck.py (the 2:1 divider on GP26): over 3.6 V -> STOP",
           "then `pulse_sweep.main('ws2812', 20)` and `bench.py run` pitw_t1_part_ws2812_dout_s1: LED 1 "
           "lights 0x10E040 (G 0x10, R 0xE0, B 0x40) and forwards LEDs 2-3's 48 bits, re-timed by ITS "
           "oscillator"],
    checks=["S1", "S3 (the divider's output measured <= 3.6 V before the jumper goes on)", "the diode's "
            "band toward the strip"],
    notes="needs HW-SB4 ('B'). The claim is BIN or MANCHESTER (the desk study: the claim moves with the "
          "timing; WS2812 needs the width class FIRST, v2.2's tier 1): the run records which, judges the "
          "widths against the WS2812B tables (T0H 0.22-0.55, T1H 0.58-1.0 us), and the self-check must be "
          "bit-exact.")
SHEETS["pitw_t1_part_tle4998_s6"] = dict(
    test="B25 V21-9 tier 1 on a REAL SENT sensor: TLE4998S3 (its own SENT output, tick 3 us +- its oscillator)",
    part="an Infineon TLE4998S3 (3-pin SSO; PIN TABLE FROM ITS DATASHEET BEFORE POWER: the desk assumption "
         "is 1 VDD, 2 GND, 3 OUT -- UNVERIFIED), a 4.7 kohm pull-up, a 100 nF across VDD-GND, a magnet",
    place="the sensor in rows 40-42 (its own rows; the Pico stays in rows 2-21 only for VBUS / vcheck)",
    pins={0: ("row 42 (the sensor's OUT, open drain; 4.7 kohm from row 42 to J11 pin 2 = the board's 3V3)", "M")},
    power="sensor VDD 5 V from the Pico's VBUS (pin 40, right row 2: USB 5 V) with 100 nF to GND at the "
          "sensor; sensor GND to the GND rail (Pico GND, J11 pin 1)",
    pullups="4.7 kohm from OUT to J11 pin 2 (3V3): the open drain is pulled to the BOARD's 3.3 V, never to 5 V",
    extra=["S3 FIRST: before the J11 B20 jumper goes on, power the sensor and measure OUT with "
           "fpga/bench/pico/vcheck.py: idle ~3.3 V, never over 3.6 V",
           "no Pico step plays on this line (pulse_sweep stays stopped; GP15 not connected to row 42)",
           "`bench.py run` pitw_t1_part_tle4998_s6 with the magnet still, then again with it moving (the "
           "Hall nibbles change; the claim and the self-check must hold on both)"],
    checks=["S1", "S3", "the pin table from the datasheet", "the pull-up to J11 pin 2 (3V3), NOT to VBUS"],
    notes="needs HW-SB4 ('B'). Judged: VAL V2 with Wmin / Wmax / Tmin inside the SENT ranges for a 3 us +- 20 % "
          "tick (a pause pulse allowed), and the self-check bit-exact. The sensor's tick is its own: the "
          "desk map has s 6 VAL at every tick 2.4-3.6 us and both 4- and 5-tick lows.")

SHEETS["10baset_loop"]["notes"] = (
    "the frame every 16 ms with an NLP each period (link pulses 8-24 ms apart, so the "
    "NIC brings the link up). Judge on the PC: Wireshark shows the frame dest ff:ff:ff:ff:ff:ff "
    "src 02:00:00:00:00:01 type 88b5 with a good FCS; on the DSLogic: capture_judge.")


def load(prog):
    with open(os.path.join(PROGS, prog, "config.json"), encoding="utf-8") as fh:
        return json.load(fh)


def sheet(prog):
    cfg, s = load(prog), SHEETS[prog]
    routed = [(i, m, p) for i, (m, p) in enumerate(cfg["table"]) if m != "OFF"]
    out = ["### %s -- `%s`" % (s["test"], prog), "",
           "Part: %s. Placement: %s." % (s["part"], s["place"]), "",
           "| Wire | Board end (%s) | Mode, chip pin | Module end | DSLogic probe |" % "jumper end",
           "|---|---|---|---|---|"]
    missing = []
    for k, (i, m, p) in enumerate(routed):
        dest = s["pins"].get(i)
        if dest is None:
            missing.append(i)
            dest = ("*** NOT IN THE SHEET", "?")
        chip = ("uio[%d]" % p) if p < 8 else ("uo_out[%d]" % (p - 8))
        out.append("| %d | %s (%s) | %s, %s | %s (%s) | %d |"
                   % (k + 1, BOARD[i], BOARD_END, MODES[m], chip, dest[0], dest[1], k))
    extra_pins = sorted(set(s["pins"]) - {i for i, _m, _p in routed})
    if extra_pins:
        missing += ["sheet names board pin %d, which the config does not route" % i for i in extra_pins]
    n = len(routed)
    out += ["| %d | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |" % (n + 1), "",
            "- **Power**: %s." % s["power"],
            "- **Pull-ups**: %s." % s["pullups"]]
    out += ["- **Also**: %s" % x for x in s.get("extra", [])]
    out += ["- **Before power**: %s." % x for x in s.get("checks", [])]
    out += ["- **Safety**: %s" % x for x in SAFETY]
    out += ["- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/%s/config.json "
            "--record fpga/bench/switchboard/records/%s_<date>.json --prog-log <program log>`; "
            "capture: `python fpga/host/capture_judge.py <capture.dsl> "
            "fpga/bench/switchboard/progs/%s/config.json --record <that record>`." % (prog, prog, prog)]
    if s.get("notes"):
        out.append("- **Notes**: %s" % s["notes"])
    return out, missing


def generate():
    lines, probs = [BEGIN, "", "## 9. Wiring sheets (generated from each config.json by "
                    "`fpga/host/wiring.py`; do not edit by hand)", "",
                    "Jumper ends: F = female, M = male. DSLogic probe k = the k-th routed board pin "
                    "(fpga/host/capture_judge.py's default map); threshold 1.5 V for 3.3 V lines.", ""], []
    for prog in sorted(SHEETS, key=lambda p: SHEETS[p]["test"]):
        if not os.path.isfile(os.path.join(PROGS, prog, "config.json")):
            probs.append("%s: no exported config" % prog)
            continue
        sl, miss = sheet(prog)
        lines += sl + [""]
        probs += ["%s: board pin %s routed but not in the sheet" % (prog, m) if isinstance(m, int)
                  else "%s: %s" % (prog, m) for m in miss]
    lines.append(END)
    return "\n".join(lines) + "\n", probs


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true", help="fail if docs/HW_BENCH.md is stale")
    a = ap.parse_args()
    block, probs = generate()
    for p in probs:
        print("*** " + p)
    with open(DOC, encoding="utf-8") as fh:
        doc = fh.read()
    if BEGIN in doc:
        pre, rest = doc.split(BEGIN, 1)
        post = rest.split(END, 1)[1].lstrip("\n")
        new = pre + block + ("\n" + post if post else "")
    else:
        new = doc.rstrip("\n") + "\n\n" + block
    if a.check:
        ok = new == doc and not probs
        print("WIRING-SHEETS: %s" % ("current" if ok else "STALE or incomplete"))
        return 0 if ok else 1
    with open(DOC, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(new)
    print("WIRING-SHEETS: %d sheets written to docs/HW_BENCH.md%s"
          % (block.count("### "), "" if not probs else " (%d problems)" % len(probs)))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
