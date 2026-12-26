"""wiring.py -- THE WIRING SHEET OF EVERY BENCH TEST, generated from its config.json
(docs/HW_VALIDATION_PLAN.md A5, audit PLAN_REDTEAM #4 / #5; re-laid 12-15 to Nathan's rule,
HW_BENCH §8: per setup ONE table, board pin -> breadboard row -> part pin, in J11 order, plus a
row map of the part and every jumper / resistor by row).

ONE SOURCE: the board-pin -> chip-pin routing comes from the exported config's `table` (the
switchboard routes exactly that); this file adds what the config cannot know -- the breadboard
row of every part pin, the jumpers and resistors by row, the DSLogic probes by row, the Pico's
commands in order, and the pre-power checks. `python fpga/host/wiring.py` rewrites the generated
block of docs/HW_BENCH.md (between the WIRING-SHEETS markers); `--check` fails if it is stale or
if a sheet breaks a rule below (a row outside 23..63, a routed pin with no wire, a row given to
two parts, a probe off its pin's row).

BENCH FACTS (Nathan, 12-09 .. 12-15; fpga/bench/sd_pinmap/README.md, pa100t_bench.xdc):
  * J11 (SIP4 male header on the board): pin 1 GND at the BOARD EDGE, pin 2 3V3, pin 3 B20
    (board pin 0), pin 4 A20 (board pin 1). Jumper end on J11: FEMALE.
  * The SD-slot sniffer (soldered; its pins carry the slot's signals): CLK AA20 (board pin 2),
    CMD AB21 (3, the board's R80 4.7k pull-up to 3V3), DAT0 AB18 (4), DAT1 AA18 (5), DAT2 AB22 (6),
    CD = DAT3 AA21 (7). Jumper end on the sniffer: FEMALE.
  * Every switchboard pad: LVCMOS33, DRIVE 8 mA, SLOW, PULLDOWN TRUE; OFF (input) until 'G'. The
    pull-down sinks 68..330 uA at 3.3 V (Xilinx DS181 IRPD): as strong as ~10 kohm. A weak, open-
    collector or internal-pull-up driver into a chip INPUT needs 4.7 kohm to J11 pin 2 (3V3):
    3.3 V x 10k / (10k + 4.7k) = 2.24 V >= VIH 2.0 V even against the strongest pull-down (B7b
    12-14: the TSOP38238's own pull-up lost to it; 4.7k from OUT to 3V3 fixed it).
  * Breadboard: rows 1..63 ONLY. Columns a-e of a row are one node, f-j another (the centre gap).
    The Pico 2 straddles the gap with pin 1 (GP0) at row 2 column c: left pins 1-20 in column c,
    row = pin + 1 (wire into hole a or b); right pins 21-40 in column h, row = 42 - pin (wire into
    hole i or j). Rows 2-21 are the Pico's. Parts go in rows 23-56, one part per row, every leg and
    wire of those rows in the LEFT half (a-e); rows 57-63 are the vcheck block (rule S3).
    Jumper end in a breadboard row: MALE.

SAFETY RULES (every sheet repeats them; HW_BENCH §8):
  S1 NEVER join the Pico's 3V3 (pin 36, RIGHT row 6) to J11 pin 2 / the sniffer VCC: two regulators
     fighting. The Pico and the board share GND only.
  S2 NEVER drive an unpowered module, and never power a module whose pull-ups would feed an
     unpowered FPGA pad: board ON and module powered first, then `bench.py run` (the pads stay
     OFF until 'G'); after the session, BREAK (bench.py does) before unplugging.
  S3 A MODULE OF UNKNOWN LOGIC VOLTAGE is measured before any of its lines touches a pad: the Pico
     ADC through a 2:1 divider (VCHECK below), fpga/bench/pico/vcheck.py prints the line's voltage.
     Over 3.6 V: STOP.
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

#: board pin -> where it is on the board (jumper end there: FEMALE)
BOARD = ["J11 pin 3 (B20)", "J11 pin 4 (A20, the inner pin)", "sniffer CLK (AA20)",
         "sniffer CMD (AB21, board 4.7k pull-up)", "sniffer DAT0 (AB18)", "sniffer DAT1 (AA18)",
         "sniffer DAT2 (AB22)", "sniffer CD/DAT3 (AA21)"]
J11_POWER = {"J1": "J11 pin 1 GND (the board EDGE pin)", "J2": "J11 pin 2 3V3"}
ORDER = ["J1", "J2", 0, 1, 2, 3, 4, 5, 6, 7]          # Nathan's table order: J11 1, 2, 3, 4, sniffer
MODES = {"PP": "push-pull out", "OD": "open drain", "IN": "input"}
ROW_MIN, ROW_PART_MAX, ROW_MAX = 23, 56, 63            # parts 23..56; 57..63 the vcheck block

#: the Pico 2's pins (Raspberry Pi Pico 2 pinout)
PICO_PINS = {1: "GP0", 2: "GP1", 3: "GND", 4: "GP2", 5: "GP3", 6: "GP4", 7: "GP5", 8: "GND",
             9: "GP6", 10: "GP7", 11: "GP8", 12: "GP9", 13: "GND", 14: "GP10", 15: "GP11", 16: "GP12",
             17: "GP13", 18: "GND", 19: "GP14", 20: "GP15", 21: "GP16", 22: "GP17", 23: "GND",
             24: "GP18", 25: "GP19", 26: "GP20", 27: "GP21", 28: "GND", 29: "GP22", 30: "RUN",
             31: "GP26/ADC0", 32: "GP27", 33: "AGND", 34: "GP28", 35: "ADC_VREF", 36: "3V3(OUT)",
             37: "3V3_EN", 38: "GND", 39: "VSYS", 40: "VBUS (USB 5 V)"}

SAFETY = ["S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.",
          "S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.",
          "S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one."]

#: rule S3's voltmeter, the same rows in every sheet (fpga/bench/pico/vcheck.py)
VCHECK = ("the VCHECK block (rows 57-63, nothing else in them): a jumper from the line's row to row 57; "
          "R from row 57 to row 60 and an equal R from row 60 to row 63; jumper row 60 -> Pico GP26 "
          "(pin 31, RIGHT row 11, hole i/j); jumper row 63 -> Pico GND (pin 38, RIGHT row 4, hole i/j); "
          "a jumper from the module's GND row to row 63; then `mpremote connect COM4 run "
          "fpga/bench/pico/vcheck.py`; take the block out again before the pad's jumper goes on")
VC_DRIVEN = "R = 10 kohm (a driven line)"
VC_PULLED = ("R = 100 kohm (a line with a PULL-UP: a 10k pair loads it with 20 kohm, and a 10k pull-up "
             "to 5 V would then read 3.3 V -- the wrong verdict)")


def P(pin):
    """a Pico pin as a breadboard place (its row is computed: rows 2-21)"""
    return ("P", pin)


def where(x):
    """a breadboard place -> its text"""
    if x is None:
        return "none"
    if isinstance(x, tuple) and x[0] == "P":
        pin = x[1]
        if pin <= 20:
            return "row %d LEFT (Pico pin %d %s; hole a/b)" % (pin + 1, pin, PICO_PINS[pin])
        return "row %d RIGHT (Pico pin %d %s; hole i/j)" % (42 - pin, pin, PICO_PINS[pin])
    if isinstance(x, int):
        return "row %d" % x
    return str(x)                                     # off the breadboard: a module pin, a terminal


def CP(script):
    return ("copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/%s.py :%s.py`"
            % (script, script))


def EXEC(code):
    return "`mpremote connect COM4 exec \"%s\"`" % code


def RUN(prog, tag="", opts="", port="COM6"):
    return ("`python fpga/host/bench.py run %s fpga/bench/switchboard/progs/%s/config.json%s --record "
            "fpga/bench/switchboard/records/%s_<date>%s.json --prog-log <program log>`" % (port, prog, opts, prog, tag))


SECOND = "in a SECOND PowerShell window, while the Pico is still going: "

# ------------------------------------------------------------------------------------------------
# THE SHEETS. Per program: test, part, setups (each: rows = the row map [(row, what goes in it)],
# wires = [(board end, place, part pin)] -- board end "J1" / "J2" / a board pin, place a row, a
# Pico pin P(n) or None (off the breadboard) --, extra = [(what, from, to, why)], probes =
# [(probe k or "GND", place)], dsview, steps, faults), power, pullups, checks, notes.
# ------------------------------------------------------------------------------------------------

_W25Q_SETUP = dict(
    rows=[(25, "breakout VCC"), (26, "breakout CS (/CS)"), (27, "breakout D0 (= DO, the flash's data OUT)"),
          (28, "breakout GND"), (29, "breakout SLK (= CLK)"), (30, "breakout D1 (= DI, the flash's data IN)")],
    wires=[("J1", 28, "GND"), ("J2", 25, "VCC"), (0, 29, "SLK (CLK)"), (1, 30, "D1 (DI)"),
           (2, 26, "CS"), (4, 27, "D0 (DO)")],
    extra=[("10 kohm", 26, 25, "/CS pull-up: the part stays deselected while the pad is OFF; B1b needs it, "
                               "harmless for B1")],
    probes=[(0, 29), (1, 30), (2, 26), (3, 27), ("GND", 28)],
    dsview="100 MHz, 1M samples (10 ms; start it, then the run)")

SHEETS = {
    "spiflash": dict(
        test="B1 SPI flash JEDEC ID (HW-10)",
        part="Winbond W25Q128JV on the bench's 6-pin breakout: silkscreen VCC, CS, D0, GND, SLK, D1 "
             "(D0 = DO, D1 = DI); /WP and /HOLD tied on the breakout. Its six pins in rows 25-30 in that "
             "order -- check the order against the silkscreen before plugging it in",
        setups=[_W25Q_SETUP],
        power="VCC (row 25) <- J11 pin 2 (3V3); GND (row 28) <- J11 pin 1",
        pullups="the 10k on /CS only",
        checks=["the part runs at 2.7-3.6 V: J11 3V3 only"],
        notes="PASSED 12-11 and on HW-SB4 12-14 (records/spiflash1_2026-12-11.json, "
              "records/spiflash_2026-12-14_hwsb4.json)."),
    "w25q": dict(
        test="B1b SPI flash W25Q128 data: erase, program, SFDP + read-back (HW-10)",
        part="Winbond W25Q128JV, the B1 breakout in the B1 rows (25-30), the B1 wiring unchanged",
        setups=[_W25Q_SETUP],
        power="VCC (row 25) <- J11 pin 2 (3V3); GND (row 28) <- J11 pin 1",
        pullups="/CS: 10k to 3V3 (the run reloads the chip between its three phases; the pad is OFF "
                "with its pull-down meanwhile); /WP and /HOLD are tied on the breakout",
        checks=["J11 3V3 only"],
        notes="PASSED 12-13 and on HW-SB4 12-14 (records/w25q_2026-12-14_hwsb4.json + "
              "records/w25q_repeats_2026-12-14_hwsb4/, 1 + 21 runs, fresh bytes each). Three images, one run: "
              "erase 7FF000h (1.0 s wait), program 4 fresh bytes (0.05 s), status + SFDP + read. Erases only "
              "the part's last 4 KB sector."),
    "spifram": dict(
        test="B2 SPI FRAM MB85RS64V: RDID + write / read-back (HW-10)",
        part="MB85RS64V on the Adafruit breakout, header VCC GND HOLD SCK MISO MOSI CS WP in rows 25-32 "
             "(the HW_BENCH §8 model)",
        setups=[dict(
            rows=[(25, "VCC"), (26, "GND"), (27, "HOLD"), (28, "SCK"), (29, "MISO"), (30, "MOSI"),
                  (31, "CS"), (32, "WP")],
            wires=[("J1", 26, "GND"), ("J2", 25, "VCC"), (0, 28, "SCK"), (1, 30, "MOSI"), (2, 31, "CS"),
                   (4, 29, "MISO")],
            extra=[("jumper", 27, 25, "HOLD to VCC"), ("jumper", 32, 25, "WP to VCC"),
                   ("10 kohm", 31, 25, "CS pull-up: deselected while the chip is held and the pad is OFF")],
            probes=[(0, 28), (1, 30), (2, 31), (3, 29), ("GND", 26)],
            dsview=None)],
        power="VCC (row 25) <- J11 pin 2 (3V3); GND (row 26) <- J11 pin 1",
        pullups="the 10k on CS; HOLD and WP jumpered to VCC",
        checks=["the part is 3.0-3.6 V: J11 3V3 only"],
        notes="PASSED 12-13 and on HW-SB4 12-14 (records/spifram_2026-12-14_hwsb4.json + "
              "records/spifram_repeats_2026-12-14_hwsb4/, 1 + 21 runs, RDID 04 7F 03 02); fresh random data every run."),
    "i2cfram": dict(
        test="B3 I2C FRAM write + read-back (HW-2)",
        part="Adafruit #1895 MB85RC256V breakout (0x50), header VCC, GND, WP, SCL, SDA, A2, A1, A0 in rows "
             "25-32 (its silkscreen order)",
        setups=[dict(
            title="THE FRAM RUN",
            rows=[(25, "VCC"), (26, "GND"), (27, "WP (open)"), (28, "SCL"), (29, "SDA"), (30, "A2 (open)"),
                  (31, "A1 (open)"), (32, "A0 (open)")],
            wires=[("J1", 26, "GND"), ("J2", 25, "VCC"), (0, 28, "SCL"), (1, 29, "SDA")],
            extra=[],
            probes=[(0, 28), (1, 29), ("GND", 26)],
            dsview="100 MHz, 1M samples (10 ms; the run is 2.7 ms) -- the 12-14 capture"),
              dict(
            title="FAULT RUNS: the Pico 2 as the I2C target (fpga/bench/pico/i2c_target.py), the FRAM "
                  "breakout OUT of the board",
            rows=[(25, "3V3 node: J11 pin 2 and the two 4.7 kohm tops"), (26, "SCL node"), (27, "SDA node")],
            wires=[("J1", P(3), "Pico GND (pin 3)"), ("J2", 25, "the pull-ups' 3V3"),
                   (0, 26, "SCL -> Pico GP5"), (1, 27, "SDA -> Pico GP4")],
            extra=[("4.7 kohm", 26, 25, "SCL pull-up to the BOARD's 3V3 (never the Pico's: S1)"),
                   ("4.7 kohm", 27, 25, "SDA pull-up"),
                   ("jumper", 26, P(7), "SCL to Pico GP5 (I2C0 SCL)"),
                   ("jumper", 27, P(6), "SDA to Pico GP4 (I2C0 SDA)")],
            probes=[(0, 26), (1, 27), ("GND", P(3))],
            dsview="100 MHz, 1M samples (the stretches show on SCL)",
            steps=["first, once: `mpremote connect COM4 exec \"import machine; print(machine.I2CTarget)\"` must "
                   "print a class (MicroPython >= 1.25); if it raises, stop here",
                   CP("i2c_target"),
                   "start the Pico FIRST: " + EXEC("import i2c_target; i2c_target.main('ok', 60)") +
                   " (a FRAM look-alike at 50h for 60 s)",
                   SECOND + RUN("i2cfram", "_pico_ok") + " -- expect PASS"],
            faults=[dict(name=None, tag="_pico_nack", pico="import i2c_target; i2c_target.main('nack', 60)",
                         expect="the target answers 51h only: every ACK slot reads NACK -> the part judge is "
                                "RED (that red is the result; bench.py has no --fault for i2cfram)"),
                    dict(name=None, tag="_pico_stretch", pico="import i2c_target; i2c_target.main('stretch', 60)",
                         expect="~50 us of SCL held low at each address match (the DSLogic shows them) -> the "
                                "part judge must still PASS. Unverified on the Pico: whether its I2CTarget "
                                "fires IRQ_READ_REQ / IRQ_WRITE_REQ with mem= given (if t.irq raises, only "
                                "the address matches can stretch)")])],
        power="VCC (row 25) <- J11 pin 2 (3V3); GND (row 26) <- J11 pin 1",
        pullups="the breakout's own 10k on SCL and SDA ONLY (to its VCC = J11 3V3; J11 B20/A20 have no board "
                "resistor). Against the pads' pull-down this is the proven setting: PASS 23/23 on HW-SB4 "
                "(edge-paced feed). If a run ever reads FF / NACKs, fit 4.7 kohm from rows 28 and 29 to row 25 "
                "(the 12-13 4.7k runs passed too)",
        checks=["VCC is the board's 3V3, so the pull-ups are 3V3: no voltage check needed"],
        notes="PASSED on HW-SB4 12-14 with the plain 10k (records/i2cfram_2026-12-14_hwsb4_10k.json, "
              "_10k_capture.json, records/i2cfram_repeats_2026-12-14_hwsb4/: 23/23; capture judge 93.5 kHz, "
              "UM10204 ok). Fresh random bytes every run (bench.py data slots)."),
    "ds18b20": dict(
        test="B4 1-Wire DS18B20, ROM + Convert T + scratchpad (HW-2)",
        part="DS18B20 waterproof probe: the bench probe's leads are red VDD, yellow DQ, BLUE GND",
        setups=[dict(
            rows=[(30, "red lead (VDD)"), (31, "yellow lead (DQ)"), (32, "blue lead (GND)")],
            wires=[("J1", 32, "GND (blue)"), ("J2", 30, "VDD (red)"), (3, 31, "DQ (yellow)"),
                   (4, 31, "DQ again: the AB18 <-> AB21 JUMPER (the program drives DQ on AB21 and samples it "
                           "on AB18; without it every bit reads the pad's pull-down)")],
            extra=[],
            probes=[(0, 31), (1, 31), ("GND", 32)],
            dsview=None)],
        power="VDD (row 30) <- J11 pin 2 (3V3); GND (row 32) <- J11 pin 1 (VDD-powered, not parasitic)",
        pullups="AB21's on-board 4.7k (R80) to 3V3 is the 1-Wire pull-up: add NONE",
        checks=["probe VDD on 3V3 only"],
        notes="PASSED 12-13 (records/ds18b20_2026-12-13.json, 21/21; palm series records/ds18b20_palm_2026-12-13/) "
              "on the pre-HW-SB4 bitstream a9ecd16f (see the plan §6). Two phases with a 1.0 s host wait "
              "between them (Convert T, tCONV <= 750 ms)."),
    "lan8720": dict(
        test="B5 MDIO to the LAN8720A: ID registers + a write / read-back (HW-x MDIO)",
        part="the black 'LAN8720 ETH Board' OFF the breadboard on the desk (2x7 right-angle header: from "
             "the VCC end VCC, GND, MDC (edge-side pin) / MDIO (inner pin)); FEMALE-FEMALE jumpers straight "
             "from the board to its header -- no breadboard row",
        setups=[dict(
            rows=[],
            wires=[("J1", None, "module GND (F-F)"), ("J2", None, "module VCC (F-F)"), (0, None, "MDC (F-F)"),
                   (3, None, "MDIO (F-F)")],
            extra=[],
            probes=[],
            dsview=None)],
        power="VCC <- J11 pin 2 (3V3; the module is a 3.3 V part); GND <- J11 pin 1",
        pullups="AB21's on-board 4.7k is the MDIO pull-up (802.3 22.2.4.5 wants one); the module may "
                "have its own (1.5k typical): both to 3V3, fine",
        checks=["nothing on the RMII pins (TXD0/1, TX_EN, RXD0/1, CRS_DV, REF_CLK); no Ethernet cable in the jack"],
        notes="PASSED 12-13 (records/lan8720_2026-12-13.json, 21/21: PHY at address 1, ID 0007 / C0F1, 00AA "
              "written and read back, 0000 restored) on the pre-HW-SB4 bitstream a9ecd16f."),
    "i2s_tone": dict(
        test="B6 I2S tone to the PCM5102A, LOOPED (HW-13)",
        part="PCM5102A module, its 6-pin header VIN GND LCK DIN BCK SCK in rows 40-45 (the 9 side holes need "
             "no pins: H1L-H4L set FLT / DEMP / XSMT / FMT)",
        setups=[dict(
            rows=[(40, "VIN"), (41, "GND"), (42, "LCK (= WS)"), (43, "DIN"), (44, "BCK"), (45, "SCK")],
            wires=[("J1", 41, "GND"), ("J2", 40, "VIN"), (0, 44, "BCK"), (1, 43, "DIN"), (2, 42, "LCK")],
            extra=[("jumper", 45, 41, "SCK to GND: the DAC's 3-wire PLL mode")],
            probes=[(0, 44), (1, 43), (2, 42), ("GND", 41)],
            dsview="100 MHz, 1M samples -- the 12-13 capture")],
        power="VIN (row 40) <- J11 pin 2 (3V3); GND (row 41) <- J11 pin 1",
        pullups="none",
        checks=["first power-up: the module alone on J11 3V3, nothing else connected: the board's 3V3 must stay "
                "up (its power LED) -- no hidden short",
                "jumpers: FMT (H4L) = L (I2S), XSMT (H3L) = H (unmuted), FLT (H1L) = L, DEMP (H2L) = L; "
                "earbuds / an amplifier on the 3.5 mm jack, LOW volume first"],
        notes="PASSED 12-13 (records/i2s_tone_2026-12-13.json capture judge 864 words; _heard.json, 30.0 s loop) "
              "on the pre-HW-SB4 bitstream a9ecd16f. 48.08 kHz (BCK 1.538 MHz = 32 fS); a 1 kHz square wave at "
              "-18 dBFS; the run loops (--seconds, default 30)."),
}

#: B7 / B7b's receiver block, as wired for B7b's PASS (12-14): the TSOP38238 in rows 38-40, the LED in 34-35
_TSOP_ROWS = [(34, "IR LED (TSAL6200) LONG leg = anode"), (35, "IR LED SHORT leg = cathode"),
              (38, "TSOP38238 pin 3 VS"), (39, "TSOP38238 pin 2 GND"), (40, "TSOP38238 pin 1 OUT")]
_TSOP_PART = ("TSOP38238 receiver: facing its dome with the legs down, the pins are 1 OUT, 2 GND, 3 VS (left to "
              "right): legs in rows 40 (OUT), 39 (GND), 38 (VS), the DOME TOWARD THE LED; TSAL6200 IR LED: long "
              "leg (anode) row 34, short leg (cathode) row 35")

SHEETS.update({
    "nec_carrier_full": dict(
        test="B7 NEC IR TX, the whole frame on the 38 kHz carrier (HW-12): the CHIP drives the LED",
        part=_TSOP_PART + "; the B7b receiver block, with the chip driving the LED through 270 ohm",
        setups=[dict(
            rows=[(30, "J11 A20's jumper + the 270 ohm's pad-side leg")] + _TSOP_ROWS,
            wires=[("J1", 39, "TSOP pin 2 GND (and the LED's return)"), ("J2", 38, "TSOP pin 3 VS"),
                   (1, 30, "270 ohm -> the LED's anode (row 34)")],
            extra=[("270 ohm", 30, 34, "the LED's series resistor: (3.3 - 1.2 V) / 270 = 7.8 mA <= the pad's 8 mA"),
                   ("jumper", 35, 39, "LED cathode to J11 GND"),
                   ("4.7 kohm", 40, 38, "TSOP OUT pull-up to VS: the B7b block (here OUT goes only to the "
                                        "DSLogic; harmless, and the board stays the same for B7b)")],
            probes=[(0, 30), (1, 40), ("GND", 39)],
            dsview="100 MHz (the carrier judge: 1580 +- 6 cycles a period), 20M samples (0.2 s; the run is "
                   "68.6 ms), as the 12-14 PASS capture; probe 0 = the chip's carrier at the pad, probe 1 = the "
                   "TSOP's view (active LOW, decoded too)",
            steps=["DSView: arm the capture (settings above)", RUN("nec_carrier_full")])],
        power="TSOP VS (row 38) <- J11 pin 2 (3V3); TSOP GND (row 39) <- J11 pin 1",
        pullups="4.7k from TSOP OUT (row 40) to VS (row 38), as B7b",
        checks=["TSOP VS from J11 3V3 only", "the LED's long leg in row 34 (anode toward the 270 ohm)"],
        notes="PASSED on HW-SB4 12-14 (ab36531; records/nec_carrier_full_2026-12-14_hwsb4_100m.json): the TSOP "
              "decoded address 00 / FF, command 45 / BA; carrier mean 1579.99 cycles. One whole frame per run. "
              "A phone camera sees the LED flicker."),
    "nec_rx": dict(
        test="B7b NEC IR RECEIVE: the TSOP's output sampled by the chip (HW-12); the Pico 2 is the remote",
        part=_TSOP_PART + "; the Pico 2 (fpga/bench/pico/ir_remote.py) drives the LED from GP14 through 220 ohm. "
                          "THE 12-14 PASS LAYOUT, unchanged",
        setups=[dict(
            rows=[(25, "the 220 ohm's far leg (its other leg in row 20 = Pico GP14) + a jumper to row 34")]
                 + _TSOP_ROWS,
            wires=[("J1", 39, "TSOP pin 2 GND"), ("J2", 38, "TSOP pin 3 VS"), (0, 40, "TSOP pin 1 OUT")],
            extra=[("4.7 kohm", 40, 38, "TSOP OUT pull-up to VS (= J11 3V3): beats B20's pull-down; the TSOP's "
                                        "own pull-up does NOT (12-14 runs 2-8 failed without it)"),
                   ("220 ohm", P(19), 25, "the LED's series resistor from Pico GP14: (3.3 - 1.2 V) / 220 = 9.5 mA"),
                   ("jumper", 25, 34, "to the LED's long leg (anode)"),
                   ("jumper", 35, P(18), "the LED's short leg (cathode) to Pico GND")],
            probes=[(0, 40), ("GND", 39)],
            dsview="10 MHz, 5M samples (0.5 s >= the 279.6 ms run); the witness capture",
            steps=[CP("ir_remote"),
                   "start the Pico FIRST: " + EXEC("import ir_remote; ir_remote.LED_PIN=14; ir_remote.main('frames', 100)")
                   + " -- a whole frame (00 / 45) every 108 ms for 10.8 s. 'frames', not 'ok': 'ok' sends one "
                   "frame, then only repeat codes",
                   "DSView: start the capture",
                   SECOND + RUN("nec_rx") + " -- within the 10.8 s (the run's 279.6 ms window holds 2-3 frames)"],
            faults=[dict(name="badrepeat", tag="_badrepeat",
                         pico="import ir_remote; ir_remote.LED_PIN=14; ir_remote.main('badrepeat', 100)",
                         expect="one frame, then repeat codes with a 3.4 ms space (not 2.25): the part judge "
                                "must report the bad repeats")])],
        power="TSOP VS (row 38) <- J11 pin 2 (3V3); TSOP GND (row 39) <- J11 pin 1. The Pico from USB. NO wire "
              "between the Pico and the board: the IR light is the link (the grounds meet at the PC's USB)",
        pullups="4.7k from TSOP OUT (row 40) to VS (row 38): REQUIRED (the pads' pull-down)",
        checks=["S1: the Pico's 3V3 is not connected to anything", "the TSOP's dome faces the LED",
                "the 220 ohm's Pico leg in row 20 LEFT (GP14), not row 21 (GP15)"],
        notes="PASSED on HW-SB4 12-14 (c308710; records/nec_rx_2026-12-14_hwsb4.json, _run2_witness.json: 2 whole "
              "frames 00 / 45, none wrong). The chip samples every 140.6 us (a quarter NEC unit); the PC decodes."),
    "10baset_loop": dict(
        test="B8 10BASE-T into a PC, LOOPED (HW-8)",
        part="SparkFun 13021 MagJack breakout (RJ45 + magnetics) OFF the breadboard on the desk; M-F jumpers "
             "from rows 29 / 35 to its header pins P2 (TD+) / P1 (TD-) -- the header is silkscreened SH G- G+ Y- Y+ "
             "P8..P1, no TD labels; P n = jack pin n; P2 = TD+ / P1 = TD- found on the bench 12-20 (the "
             "reverse gave link but 0 frames)",
        setups=[dict(
            rows=[(26, "J11 A20's jumper + 220 ohm (TD+ leg, pad side)"),
                  (29, "220 ohm (TD+ leg) + M-F jumper to the breakout's P2 (TD+)"),
                  (32, "sniffer CLK's jumper + 220 ohm (TD- leg, pad side)"),
                  (35, "220 ohm (TD- leg) + M-F jumper to the breakout's P1 (TD-)"),
                  (38, "GND for the DSLogic only")],
            wires=[("J1", 38, "the DSLogic's GND only (the breakout's GND is NOT wired: the transformer "
                              "isolates)"),
                   (1, 26, "220 ohm -> TD+"), (2, 32, "220 ohm -> TD-")],
            extra=[("220 ohm", 26, 29, "TD+ series resistor"), ("220 ohm", 32, 35, "TD- series resistor"),
                   ("M-F jumper", 29, "the breakout's P2 (TD+)", ""),
                   ("M-F jumper", 35, "the breakout's P1 (TD-)", "")],
            probes=[(0, 26), (1, 32), ("GND", 38)],
            dsview="250 MHz, >= 40 ms (two 16 ms loop periods)",
            steps=["the RJ45 to the PC's port (10 Mb/s half duplex if it lets you); Wireshark on that "
                   "interface, capture filter `ether proto 0x88b5`", "DSView: arm the capture",
                   RUN("10baset_loop", opts=" --seconds 30")])],
        power="none: the magnetics are passive; the breakout's LEDs unconnected",
        pullups="none. The TX centre tap (TCT, if the breakout brings it out) UNCONNECTED: the drive is DC-coupled "
                "through the pads, so a grounded / powered centre tap would short them",
        checks=["no voltage source on the MagJack side",
                "SERIES RESISTORS, the calculation (audit #4): TD+ and TD- are driven in opposite levels, so the "
                "current runs pad -> R -> winding -> R -> pad. Pad limit 8 mA: 2R >= 3.3 V / 8 mA = 412 ohm -> "
                "220 ohm each (7.5 mA). At the PC: 3.3 x 100 / (440 + 100) = 0.61 V peak differential -- at the "
                "floor a compliant receiver must accept (802.3-2015 14.3.1.3.2): keep the cable short"],
        notes="the frame every 16 ms with an NLP each period. Judge on the PC: Wireshark shows the frame dest "
              "ff:ff:ff:ff:ff:ff src 02:00:00:00:00:01 type 88b5 with a good FCS; on the DSLogic: capture_judge."),
})

_UART_SETUP = dict(
    rows=[(25, "jumper from Pico GP0 (row 2) + the 1 kohm's Pico-side leg"),
          (28, "the 1 kohm's board-side leg + J11 B20's jumper")],
    wires=[("J1", P(3), "Pico GND (pin 3)"), (0, 28, "1 kohm -> Pico GP0")],
    extra=[("jumper", P(1), 25, "Pico GP0 down to the part rows"),
           ("1 kohm", 25, 28, "series resistor (limits a wiring mistake)")],
    probes=[(0, 28), ("GND", P(3))],
    dsview="10 MHz, 5M samples (0.5 s >= the 279.6 ms run)")


def _uart(prog, offsets, gap):
    g = "" if gap == 20 else ", gap=30"
    s = dict(_UART_SETUP)
    s["steps"] = [CP("uart_sender"),
                  "start the Pico FIRST: " + EXEC("import uart_sender; uart_sender.main(err_pct=0, seconds=30%s)" % g)
                  + " -- sends for 30 s",
                  SECOND + RUN(prog, "_0pct", " --peer err_pct=0,mode=ok,gap=%d" % gap) + " -- within the 30 s "
                  "(--peer: the Pico's asked settings, recorded for the capture judge)",
                  "steps 2-3 again for each other offset, one record each, the Pico's err_pct AND the run's "
                  "--peer err_pct the same: "
                  + "; ".join("err_pct=%d -> record tag _%s%d, --peer err_pct=%d,mode=ok,gap=%d"
                              % (o, "p" if o > 0 else "m", abs(o), o, gap) for o in offsets if o)]
    s["faults"] = [dict(name="badstop", tag="_badstop", peer="err_pct=0,mode=badstop,gap=%d" % gap,
                        pico="import uart_sender; uart_sender.main(err_pct=0, seconds=30, mode='badstop'%s)" % g,
                        expect="every 50th frame has stop = 0: framing errors the judge must count"),
                   dict(name="break", tag="_break", peer="err_pct=0,mode=break,gap=%d" % gap,
                        pico="import uart_sender; uart_sender.main(err_pct=0, seconds=30, mode='break'%s)" % g,
                        expect="a BREAK inserted before every 50th frame (that frame still follows)")]
    return [s]


SHEETS.update({
    "uartrx": dict(
        test="B9 UART receive at 0 / +-3 % baud from the Pico (HW-15)",
        part="the Pico 2 (fpga/bench/pico/uart_sender.py: PIO UART, 115200 x (1 + err)); one 1 kohm",
        setups=_uart("uartrx", (0, 3, -3), 20),
        power="the Pico from USB; Pico GND (pin 3, LEFT row 4) <- J11 pin 1",
        pullups="none (the Pico drives the line push-pull; the chip pin is IN)",
        checks=["S1"],
        notes="+-5 % is the recovered receive's (B9b) claim, not this 8N1 program's (certified -3..+3 %). "
              "uart_sender.py was dry-run on the Pico 12-15."),
    "uartrec": dict(
        test="B9b UART receive with CLOCK RECOVERY at 0 / +-3 / +-5 % (HW-15)",
        part="the Pico 2 (fpga/bench/pico/uart_sender.py, gap=30); the B9 wiring unchanged",
        setups=_uart("uartrec", (0, 3, -3, 5, -5), 30),
        power="the Pico from USB; Pico GND (pin 3, LEFT row 4) <- J11 pin 1",
        pullups="none (the Pico drives the line; the chip pin is IN)",
        checks=["S1"],
        notes="run_recv's recovered receive (lane 1); the chip pushes 3 bytes a frame, so the sender's gap is 30 bits."),
})

_CAN_ROWS = [(25, "3V3 node: J11 pin 2; module 1 VCC (M-F)"),
             (26, "GND node: J11 pin 1; module 1 GND (M-F); the dongle's GND terminal if it has one"),
             (27, "TXD node: J11 B20's jumper; module 1 D (= TXD / CTX, M-F)"),
             (28, "RXD node: J11 A20's jumper; module 1 R (= RXD / CRX, M-F)"),
             (29, "CANH node: module 1 CANH; the dongle's CANH"),
             (30, "CANL node: module 1 CANL; the dongle's CANL")]
_CAN_WIRES = [("J1", 26, "GND node"), ("J2", 25, "3V3 node (module VCC)"), (0, 27, "module 1 D (TXD)"),
              (1, 28, "module 1 R (RXD)")]
_CAN_TXD_PU = ("4.7 kohm", 27, 25, "TXD pull-up: keeps module 1's D recessive while the pad is OFF (see Pull-ups)")

SHEETS["can_ack"] = dict(
    test="B10 CAN receive + OUR ACK at 500 kbit/s (HW-9): the ACK run (dongle NORMAL), then the fault runs "
         "(dongle LISTEN-ONLY, the Pico as a second node)",
    part="SN65HVD230 module(s) (3.3 V: VCC, GND, D = TXD, R = RXD, CANH, CANL; maybe Rs; check for an on-board "
         "120 ohm) OFF the breadboard, M-F jumpers from their pins to the rows; the USB-CAN dongle (its CANH / "
         "CANL / GND screw terminals: a jumper's bare male end in each)",
    setups=[dict(
        title="THE ACK RUN: the chip's transceiver (module 1) + the dongle in NORMAL mode",
        rows=_CAN_ROWS,
        wires=_CAN_WIRES,
        extra=[_CAN_TXD_PU,
               ("jumper", "module 1 Rs (if it has one)", 26, "Rs to GND: high-speed slope"),
               ("120 ohm", 29, 30, "ONLY if module 1 has no on-board 120 ohm (two terminators in all: module "
                                   "1's and the dongle's, switched ON)")],
        probes=[(0, 27), (1, 28), ("GND", 26)],
        dsview="10 MHz, 5M samples (0.5 s >= the 279.6 ms run)",
        steps=["the dongle's software: 500 kbit/s, NORMAL mode (not listen-only), sending ID 123h DLC 2 data "
               "A5 5A every 10 ms (it retries without an ACK: that is expected until the run)",
               "DSView: arm the capture", RUN("can_ack"),
               "the validation: the dongle's TX-OK count rises during the run's 279.6 ms (the chip's ACK); "
               "outside the run it counts ACK errors"]),
            dict(
        title="THE PICO RUNS (config `can_frames`: 'ok', then the faults): the dongle LISTEN-ONLY, the Pico 2 "
              "(fpga/bench/pico/can_frames.py) through a SECOND SN65HVD230 (module 2) on the same bus",
        prog="can_frames",
        rows=[(25, "3V3 node: J11 pin 2; module 1 VCC; module 2 VCC (both M-F; J11 3V3, NEVER the Pico's: S1)"),
              (26, "GND node: J11 pin 1; module 1 GND; module 2 GND; the dongle's GND if any; jumper from Pico GND"),
              (27, "TXD node: J11 B20's jumper; module 1 D (M-F)"),
              (28, "RXD node: J11 A20's jumper; module 1 R (M-F)"),
              (29, "CANH node: module 1 CANH; module 2 CANH; the dongle's CANH"),
              (30, "CANL node: module 1 CANL; module 2 CANL; the dongle's CANL"),
              (31, "module 2 D (M-F) + jumper from Pico GP2"),
              (32, "module 2 R (M-F) + jumper to Pico GP3")],
        wires=_CAN_WIRES,
        extra=[_CAN_TXD_PU,
               ("4.7 kohm", 31, 25, "module 2's D recessive until can_frames drives GP2 (the Pico pin idles "
                                    "with its own pull-down)"),
               ("jumper", P(4), 31, "Pico GP2 (CAN TX) -> module 2 D"),
               ("jumper", P(5), 32, "Pico GP3 (CAN RX) <- module 2 R. LEFT row 6: the RIGHT row 6 is the "
                                    "Pico's 3V3 (S1)"),
               ("jumper", P(3), 26, "Pico GND to the GND node"),
               ("jumper", "each module's Rs (if any)", 26, ""),
               ("120 ohm terminators", 29, 30, "two in all: if both modules carry a 120 ohm, switch the dongle's OFF; "
                                       "else one 120 ohm from row 29 to row 30 and the dongle's ON")],
        probes=[(0, 27), (1, 28), ("GND", 26)],
        dsview="10 MHz, 5M samples (0.5 s)",
        steps=["the dongle's software: 500 kbit/s, LISTEN-ONLY (it must not ACK the Pico's frames)",
               CP("can_frames"),
               "start the Pico FIRST: " + EXEC("import can_frames; can_frames.main('ok', 1000)")
               + " -- ID 123h A5 5A every ~10 ms for ~10 s",
               SECOND + RUN("can_frames", "_ok") + " -- within the ~10 s",
               "the Pico prints `ACK yes` for the ~25 frames inside the run's 279.6 ms (the chip's ACK) and "
               "`ACK no ... *** UNEXPECTED` for the rest (nothing ACKs outside the run): the result is the "
               "block of `ACK yes` lines + the record"],
        faults=[dict(name="badcrc", tag="_badcrc", pico="import can_frames; can_frames.main('badcrc', 1000)",
                     expect="a data bit flipped after the CRC: NO `ACK yes` at all"),
                dict(name="stuff", tag="_stuff", pico="import can_frames; can_frames.main('stuff', 1000)",
                     expect="6 equal bits: NO `ACK yes`"),
                dict(name="fast", tag="_fast", pico="import can_frames; can_frames.main('fast', 1000)",
                     expect="+1.5 % bit rate: still ACKed (resync)"),
                dict(name="slow", tag="_slow", pico="import can_frames; can_frames.main('slow', 1000)",
                     expect="-1.5 % bit rate: still ACKed")])],
    power="each module's VCC (row 25) <- J11 pin 2 (3V3); GND (row 26) <- J11 pin 1; the dongle from the PC's USB",
    pullups="4.7 kohm from TXD (row 27) to 3V3: while the chip is held the pad is OFF with its pull-down "
            "(68..330 uA at 3.3 V, as strong as 10 kohm); the SN65HVD230's D needs VIH 2.0 V for recessive: "
            "3.3 x 10 / (10 + 4.7) = 2.24 V >= 2.0 even then, where the old 10k gave only 1.65 V (a dominant "
            "bus while held). Driven low by the pad it costs 0.7 mA of the 8. RXD (row 28) needs none: R is "
            "push-pull",
    checks=["the modules are 3.3 V parts (SN65HVD230 VCC 3.0-3.6 V): J11 3V3 only",
            "setup 2: the Pico on USB (powered) whenever the board is on: module 2's R drives GP3"],
    notes="the ACK program certifies under model/lane_cert.py form A at 500 k / 1 m (max 48 m). The fault "
          "runs use the `can_frames` config (bench.py --fault NAME: badcrc / stuff / fast / slow).")

SHEETS["rs485"] = dict(
    test="B11 RS-485: TX with DE, back through a second transceiver (HW-11)",
    part="two MAX3485 boards marked 'RS485 V2.05' (MusRock 5-pack; chip MAX3485 ESA = 3.3 V), OFF the breadboard. "
         "5-pin header EN, VCC, RXD, TXD, GND (RXD = the MIDDLE pin); 3-pin header GND, A, B. THE LABELS ARE FROM "
         "THE CONTROLLER'S SIDE: RXD = data INTO the board (the MAX3485's DI), TXD = data OUT (its RO); EN = DE and "
         "/RE together (high = talk). Each board carries its own 120 ohm and bias: no resistors. Tape on module 1 "
         "(the sender). F-F + M-M pairs from the module pins to the rows; A to A and B to B module to module (F-F)",
    setups=[dict(
        rows=[(25, "3V3 node: J11 pin 2; module 1 VCC; module 2 VCC"),
              (27, "GND node: J11 pin 1; module 1 GND; module 2 GND; module 2 EN (module 2 only ever listens)"),
              (29, "the chip's data: J11 B20's jumper + module 1 RXD (its input)"),
              (31, "the data back: module 2 TXD (its output) + J11 A20's jumper"),
              (33, "the chip's on/off: the sniffer CLK's jumper + module 1 EN")],
        wires=[("J1", 27, "GND node"), ("J2", 25, "3V3 node"), (0, 29, "module 1 RXD (DI)"), (1, 31, "module 2 TXD (RO)"),
               (2, 33, "module 1 EN (DE + /RE)")],
        extra=[],
        probes=[(0, 29), (1, 31), (2, 33), ("GND", 27)],
        dsview="THRESHOLD 1.5 V, 100 MHz, 1M samples (10 ms; the run is 2.3 ms), probes 0, 1, 2 only, trigger "
               "probe 2 (EN) RISING, pre-trigger 10 %",
        steps=["DSView: arm the triggered capture (settings above)", RUN("rs485")])],
    power="both VCC (row 25) <- J11 pin 2 (3V3); both GND (row 27) <- J11 pin 1; both LEDs on",
    pullups="none to add: module 2's TXD (RO) is push-pull; the boards' own 120 ohm + bias resistors. Module 1 "
            "TXD, module 2 RXD and both 3-pin GND pins: nothing. Rows 26, 28, 30, 32 empty (room to work)",
    checks=["both module LEDs on; module 2 EN on GND (row 27), NEVER on row 33: on 33 both boards talk at once "
            "and module 2 stops listening (12-17 runs 3-4: the data back high between messages, low during them)"],
    notes="message 52 53 34 38, 3 times; DE leads the start bit by one bit (the FIRST message by 668 cycles: the "
          "locked RTL's, sim and board agree) and falls at the last stop bit's end. PASSED on HW-SB5 12-17 (run 5): "
          "12 / 12 frames. Runs 1-2: the labels read backwards; runs 3-4: module 2 EN on the on/off row.")

SHEETS["dmx"] = dict(
    test="B27 DMX512 to a real stage light (12-19): the chip sends DMX frames (~44 a second) through a MAX3485 "
         "into a 36-LED PAR light's DMX IN and sets its colour",
    part="ONE MAX3485 board 'RS485 V2.05' (5-pin header EN, VCC, RXD, TXD, GND -- labels from the CONTROLLER's "
         "side: RXD = data IN; 3-pin header GND, A, B), OFF the breadboard; a FEMALE 3-pin XLR (a screw-terminal "
         "adapter, or a cut XLR cable) into the light's DMX IN. DMX pins: 1 = GND, 2 = Data- (to the module's B), "
         "3 = Data+ (to the module's A). The light on its own wall power, its DMX address 001",
    setups=[dict(
        rows=[(25, "3V3 node: J11 pin 2 + module VCC + module EN (EN high = always talk)"),
              (28, "GND node: J11 pin 1 + module GND (5-pin side) + the XLR's pin 1 wire + DSLogic GND"),
              (31, "the chip's DMX data: J11 A20's jumper + module RXD (its DI) + DSLogic probe 0")],
        wires=[("J1", 28, "GND node"), ("J2", 25, "3V3 node: module VCC + EN"), (1, 31, "module RXD (DI)")],
        extra=[("wire", "module A", "XLR pin 3", "Data+ (not on the breadboard)"),
               ("wire", "module B", "XLR pin 2", "Data- (not on the breadboard)")],
        probes=[(0, 31), ("GND", 28)],
        dsview="THRESHOLD 1.5 V, 10 MHz, 5M samples (0.5 s: about 20 frames), probe 0 only, trigger probe 0 "
               "FALLING, pre-trigger 10 %",
        steps=["the light ON (wall power), its menu at DMX address 001 (A001)",
               "DSView: arm the triggered capture", RUN("dmx", opts=" --seconds 30")])],
    power="the module from J11 3V3 (row 25); the light from the wall, its DMX ground only shared (XLR pin 1)",
    pullups="none: the module drives the line; its own 120 ohm and bias resistors. Module TXD and its 3-pin GND: "
            "nothing. Rows 26-27, 29-30 empty",
    checks=["the module's EN on row 25 (3V3): EN low would make it listen, and nothing reaches the light",
            "XLR pin 3 from the module's A, pin 2 from its B (swapped = inverted data, the light ignores it)"],
    notes="channels from address 1 = bench_progs.DmxLight.CHANNELS (default 255 255 0 0 0 0 0: dimmer full, red "
          "full, on a 7-channel PAR), set from the light's channel map before the run; frame = a 171-byte "
          "pattern x 3 (start code 00 first). Built 12-19; sim passed 12-20 (worst error 2 cycles); PASSED on HW-SB5 "
          "12-20 (run 2: solid red at address d001; run 1 flashed, the light not in DMX mode).")

SHEETS["eth_hello"] = dict(
    SHEETS["10baset_loop"],
    test="10BASE-T HELLO (12-20, the video): the chip sends a readable message in every frame to the PC's NIC; "
         "Wireshark shows it",
    setups=[dict(SHEETS["10baset_loop"]["setups"][0],
                 steps=["the RJ45 to the PC's port (as B8 run 3); Wireshark on that interface, display filter "
                        "`eth.type == 0x88b5`; the screen recorder on", RUN("eth_hello", opts=" --seconds 60")],
                 dsview="none needed (B8 passed on the capture; the judge here is Wireshark)")],
    notes="NO wiring change from `10baset_loop` (B8, PASSED HW-SB5 12-20 run 3). The payload = "
          "bench_progs.EthHello.MESSAGE, space-padded to 46 bytes; the FCS computed on chip.")

SHEETS["uart_hello"] = dict(
    test="UART HELLO (12-20, the video): the chip sends a message line at 115200, looped; the Pico listens on "
         "one pin and prints the line count, the exact count and the text",
    part="the Pico 2 (fpga/bench/pico/uart_listen.py: a PIO receiver on GP1, it drives nothing); one 330 ohm",
    setups=[dict(
        rows=[(25, "J11 A20's jumper + the 330 ohm's chip-side leg + DSLogic probe 0"),
              (28, "the 330 ohm's other leg + a jumper to Pico GP1 (pin 2)")],
        wires=[("J1", P(3), "Pico GND (pin 3)"), (1, 25, "the chip's TX")],
        extra=[("330 ohm", 25, 28, "series, chip TX -> Pico GP1"),
               ("jumper", 28, P(2), "row 28 to Pico GP1 (pin 2), the Pico's receive pin")],
        probes=[(0, 25), ("GND", P(3))],
        dsview="optional: 10 MHz, 1M samples, probe 0 (the sim judge has the chip's side)",
        steps=[CP("uart_listen"),
               "start the Pico FIRST: " + EXEC("import uart_listen; uart_listen.main(seconds=90)")
               + " -- it prints `listening on GP1`; the screen recorder on that window",
               SECOND + RUN("uart_hello", opts=" --seconds 60")])],
    power="the Pico from USB",
    pullups="none (the chip drives the line push-pull; the Pico pin is an input with its weak pull-up)",
    checks=["nothing else on Pico GP1"],
    notes="the message = bench_progs.UartHello.MESSAGE + CR LF; ~230 lines a second, so the Pico prints a "
          "status line every 0.5 s. A non-exact line = a framing error, a Pico-side drop or a wrong chip byte.")

SHEETS["dmx_green"] = dict(
    SHEETS["dmx"],
    test="B27 THE COLOUR SET (12-20): the same DMX program, one run per colour, for the video -- the chip sets "
         "every channel of the light's 7CH map",
    setups=[dict(SHEETS["dmx"]["setups"][0],
                 steps=["the light ON, its menu at d001 (as B27 run 2)"]
                 + ["run %d, %s: %s" % (k + 1, n[4:], RUN(n, opts=" --seconds 30"))
                    for k, n in enumerate(("dmx_green", "dmx_blue", "dmx_white", "dmx_purple", "dmx_amber",
                                           "dmx_strobe", "dmx_audio"))],
                 dsview="none needed (B27 passed on the capture; the judge here is the light)")],
    notes="NO wiring change from `dmx` (B27). Channels from address 1 (dimmer, R, G, B, strobe, mode, speed): "
          "green 255 0 255 0 0 0 0, blue 255 0 0 255 0 0 0, white 255 255 255 255 0 0 0, purple 255 255 0 255 0 0 0, "
          "amber 255 255 100 0 0 0 0, strobe 255 255 255 255 128 0 0 (white, mid-speed strobe), audio 255 0 0 0 0 "
          "230 0 (mode 211-255: the light's sound-active show). The colour check is a PHONE "
          "PHOTO per run, read by agent 2.")

SHEETS["av_jump"] = dict(
    test="AV DEMO (12-21, the video): the chip plays a 500 Hz tone through the PCM5102A AND drives the DMX "
         "light, at the same time, one looped run",
    part="TWO PARTS. (1) the PCM5102A module exactly as `i2s_tone` (B6): its 6-pin header VIN GND LCK DIN BCK SCK "
         "in rows 40-45 (the 9 side holes need no pins: H1L-H4L set FLT / DEMP / XSMT / FMT). (2) ONE MAX3485 "
         "board 'RS485 V2.05' as `dmx` (B27) (5-pin header EN, VCC, RXD, TXD, GND -- labels from the CONTROLLER's "
         "side: RXD = data IN; 3-pin header GND, A, B), OFF the breadboard, its RXD (DI) now from AB18 (the "
         "sniffer DAT0), not J11 A20; a FEMALE 3-pin XLR into the light's DMX IN: 1 = GND, 2 = Data- (module B), "
         "3 = Data+ (module A). The light on its own wall power, DMX address 001",
    setups=[dict(
        rows=[(25, "3V3 node: the jumper from row 40 + module VCC + module EN (EN high = always talk)"),
              (28, "GND node: the jumper from row 41 + module GND (5-pin side) + the XLR's pin 1 wire"),
              (31, "the chip's DMX data: AB18's jumper (sniffer DAT0) + module RXD (its DI) + DSLogic probe 3"),
              (40, "VIN"), (41, "GND"), (42, "LCK (= WS)"), (43, "DIN"), (44, "BCK"), (45, "SCK")],
        wires=[("J1", 41, "GND"), ("J2", 40, "VIN"), (0, 44, "BCK"), (1, 43, "DIN"), (2, 42, "LCK"),
               (4, 31, "module RXD (DI)")],
        extra=[("jumper", 45, 41, "SCK to GND: the DAC's 3-wire PLL mode"),
               ("jumper", 40, 25, "3V3 to the MAX3485 node (module VCC + EN)"),
               ("jumper", 41, 28, "GND to the MAX3485 node (module GND + XLR pin 1)"),
               ("wire", "module A", "XLR pin 3", "Data+ (not on the breadboard)"),
               ("wire", "module B", "XLR pin 2", "Data- (not on the breadboard)")],
        probes=[(0, 44), (1, 43), (2, 42), (3, 31), ("GND", 41)],
        dsview="optional (both halves sim-passed in one run): THRESHOLD 1.5 V, 100 MHz, 1M samples, probes 0-3",
        steps=["the light ON (wall power), its menu at DMX address 001 (A001); earbuds / the amplifier on the "
               "3.5 mm jack, LOW volume first",
               "run 1, jump (the base): " + RUN("av_jump", opts=" --seconds 120"),
               "run 2, gradient: " + RUN("av_gradient", opts=" --seconds 120"),
               "run 3, red: " + RUN("av_red", opts=" --seconds 120"),
               "run 4, blue: " + RUN("av_blue", opts=" --seconds 120"),
               "run 5, white: " + RUN("av_white", opts=" --seconds 120")])],
    power="VIN (row 40) <- J11 pin 2 (3V3); GND (row 41) <- J11 pin 1 (as `i2s_tone`); the MAX3485 from rows 40 / "
          "41 by two jumpers (rows 25 / 28); the light from the wall, its DMX ground only shared (XLR pin 1)",
    pullups="none: every chip pin push-pull; the MAX3485 has its own 120 ohm and bias resistors. Module TXD and "
            "its 3-pin GND: nothing. Rows 26-27, 29-30, 32-39 empty",
    checks=["first power-up: both modules on J11 3V3, nothing else connected: the board's 3V3 must stay up (its "
            "power LED) -- no hidden short",
            "PCM5102A jumpers: FMT (H4L) = L (I2S), XSMT (H3L) = H (unmuted), FLT (H1L) = L, DEMP (H2L) = L",
            "the MAX3485's EN on row 25 (3V3): EN low would make it listen, and nothing reaches the light",
            "XLR pin 3 from the module's A, pin 2 from its B (swapped = inverted data, the light ignores it)"],
    notes="ONE image (bench_progs.AvDemo): lane 0 = I2STone's I2S lane (48.08 kHz, BCK 1.538 MHz), the tone 500.8 Hz "
          "square at -24.1 dBFS (96 frames a period); lane 1 = DMX on uio[5] -> AB18: BREAK 100 us, MAB 12 us, the "
          "start code + 40 channels, one frame a loop (break-to-break 1.997 ms, ~500 frames a second). The loop = "
          "119,808 cycles, 384 I2S + 41 DMX feed entries. Channels from address 1 (dimmer, R, G, B, strobe, mode, "
          "speed): jump 255 0 0 0 0 185 128 (mode 161-210, the light's own colour jumps), gradient 255 0 0 0 0 85 "
          "128, red 255 255 0 0 0 0 0, blue 255 0 0 255 0 0 0, white 255 255 255 255 0 0 0. The same image for all "
          "five; only the DMX bytes differ. The colour check is a PHONE PHOTO per run.")

SHEETS["spitgt"] = dict(
    test="B12 SPI target, the Pico as master, mode 0 at 500 kHz (HW-6)",
    part="the Pico 2 (fpga/bench/pico/spi_master.py), its RIGHT-side pins GP16-GP20; one 330 ohm in each of "
         "the five lines",
    setups=[dict(
        rows=[(24, "jumper from Pico GP18 (SCK) + 330 ohm"), (27, "330 ohm + the sniffer CLK's jumper (SCK)"),
              (29, "jumper from Pico GP19 (MOSI) + 330 ohm"), (32, "330 ohm + the sniffer CMD's jumper (MOSI)"),
              (34, "jumper from Pico GP17 (CS) + 330 ohm"), (37, "330 ohm + the sniffer DAT0's jumper (CS)"),
              (39, "jumper from Pico GP16 (MISO) + 330 ohm"), (42, "330 ohm + the sniffer DAT1's jumper (MISO)"),
              (44, "jumper from Pico GP20 (READY) + 330 ohm"), (47, "330 ohm + the sniffer DAT2's jumper (READY)")],
        wires=[("J1", P(23), "Pico GND (pin 23)"), (2, 27, "SCK <- 330 <- Pico GP18"),
               (3, 32, "MOSI <- 330 <- Pico GP19"), (4, 37, "CS <- 330 <- Pico GP17"),
               (5, 42, "MISO -> 330 -> Pico GP16"), (6, 47, "READY -> 330 -> Pico GP20")],
        extra=[("jumper", P(24), 24, "GP18 SCK"), ("330 ohm", 24, 27, ""),
               ("jumper", P(25), 29, "GP19 MOSI"), ("330 ohm", 29, 32, ""),
               ("jumper", P(22), 34, "GP17 CS"), ("330 ohm", 34, 37, ""),
               ("jumper", P(21), 39, "GP16 MISO"), ("330 ohm", 39, 42, ""),
               ("jumper", P(26), 44, "GP20 READY"), ("330 ohm", 44, 47, "")],
        probes=[(0, 27), (1, 32), (2, 37), (3, 42), (4, 47), ("GND", P(23))],
        dsview="100 MHz, 2M samples (20 ms >= the 13 ms run); probe 0 measures PICO_SPI_SCK",
        steps=[CP("spi_master"),
               "start the Pico FIRST: " + EXEC("import spi_master; spi_master.main('ok')")
               + " -- it waits up to 30 s for READY; until it starts, the chip would see CS LOW (the pad's pull-down)",
               "DSView: arm the capture",
               SECOND + RUN("spitgt", "_ok") + " -- within the 30 s; the Pico prints 6 lines MOSI / MISO and "
               "`6/6 transactions read the chip's feed`"],
        faults=[dict(name=None, tag="_fast", pico="import spi_master; spi_master.main('fast')",
                     expect="SCK 2 MHz, above the 500 kHz limit: WRONG bytes -- the part judge RED is the result "
                            "(bench.py has no --fault for spitgt)"),
                dict(name=None, tag="_glitch", pico="import spi_master; spi_master.main('glitch')",
                     expect="CS pulses high 2 us inside transaction 3: desync from there (RED expected)")])],
    power="the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1",
    pullups="none to add: the Pico drives SCK / MOSI / CS push-pull, the chip drives MISO / READY "
            "(AB21's on-board 4.7k sits on MOSI: harmless)",
    checks=["S1", "every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there"],
    notes="Pico pins: GP16 = pin 21 (row 21), GP17 = 22 (row 20), GND = 23 (row 19), GP18 = 24 (row 18), "
          "GP19 = 25 (row 17), GP20 = 26 (row 16), all RIGHT side. CHECK each against the Pico's silkscreen.")

SHEETS["spitgt_1m"] = dict(
    SHEETS["spitgt"],
    test="B12 SPI target, the PICO_SPI_SCK / _TCSS WITNESS at 1 MHz, mode 0, MISO only (12-20)",
    setups=[dict(SHEETS["spitgt"]["setups"][0], faults=[],
                 steps=[CP("spi_master") + " -- the 12-20 copy (sck_hz / spi_mode)",
                        "start the Pico FIRST: " + EXEC("import spi_master; spi_master.main('ok', sck_hz=1_000_000)")
                        + " -- it prints `SCK 1000000 Hz`; it waits up to 30 s for READY",
                        "DSView: arm the capture (100 MHz, 2M samples)",
                        SECOND + RUN("spitgt_1m", "_ok") + " -- within the 30 s; the Pico prints 6 lines and "
                        "`6/6 transactions read the chip's feed`; save the Pico's output beside the record as "
                        "<record>_pico.log"])],
    notes="NO wiring change from `spitgt` (same five lines, 330 ohm each, same probes 0-4). The chip does not "
          "capture MOSI at 1 MHz (certified to 500 kHz): the PC stream is empty; MOSI is judged off the wire.")

SHEETS["spitgt_m1"] = dict(
    SHEETS["spitgt"],
    test="B12 SPI target, the PICO_SPI_SCK / _TCSS WITNESS in mode 1 at 500 kHz (12-20)",
    setups=[dict(SHEETS["spitgt"]["setups"][0], faults=[],
                 steps=[CP("spi_master") + " -- the 12-20 copy (sck_hz / spi_mode)",
                        "start the Pico FIRST: " + EXEC("import spi_master; spi_master.main('ok', spi_mode=1)")
                        + " -- it prints `SCK 500000 Hz ..., SPI mode 1`; it waits up to 30 s for READY",
                        "DSView: arm the capture (100 MHz, 2M samples)",
                        SECOND + RUN("spitgt_m1", "_ok") + " -- within the 30 s; 6/6 as spitgt; save the Pico's "
                        "output beside the record as <record>_pico.log"])],
    notes="NO wiring change from `spitgt`.")

# (12-24, Nathan's go) the mode-1 witness at the lane's declared 1 MHz, MISO only (bench_progs.SpiTargetM1_1M)
SHEETS["spitgt_m1_1m"] = dict(
    SHEETS["spitgt"],
    test="B12 SPI target, the PICO_SPI_SCK_M1 / _TCSS_M1 WITNESS in mode 1 at 1 MHz, MISO only (12-24)",
    setups=[dict(SHEETS["spitgt"]["setups"][0], faults=[],
                 steps=[CP("spi_master") + " -- the 12-23 copy (sck_hz / spi_mode 0-3)",
                        "start the Pico FIRST: " + EXEC("import machine; machine.freq(160_000_000); import spi_master; "
                                                        "spi_master.main('ok', sck_hz=1_000_000, spi_mode=1)")
                        + " -- it prints `SCK 1000000 Hz (SM at 4000000 Hz, 4 cycles a bit), SPI mode 1`; it waits up "
                          "to 30 s for READY",
                        "DSView: arm the capture (100 MHz, 2M samples)",
                        SECOND + RUN("spitgt_m1_1m", "_hwsb5_ok", port="COM9") + " -- within the 30 s; the Pico prints 6 "
                        "lines and `6/6 transactions read the chip's feed`; it ends `BENCH-RUN: PENDING-CAPTURE` (the "
                        "chip side passed; PASS needs the capture); save the Pico's output beside the record as "
                        "<record>_pico.log",
                        "DSView: **save** the capture as "
                        "`fpga/bench/switchboard/captures/spitgt_m1_1m_<date>_hwsb5_ok.dsl`"],
                 capture_line="- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py "
                              "fpga/bench/switchboard/captures/spitgt_m1_1m_<date>_hwsb5_ok.dsl "
                              "fpga/bench/switchboard/progs/spitgt_m1_1m/config.json --record "
                              "fpga/bench/switchboard/records/spitgt_m1_1m_<date>_hwsb5_ok.json` -- it must print "
                              "`CAPTURE-JUDGE spitgt_m1_1m: ... PASS`.")],
    notes="NO wiring change from `spitgt` (same five lines, 330 ohm each, same probes 0-4). `machine.freq(160_000_000)` "
          "first: the SM's 4 MHz is then an exact divider (40); at the default 150 MHz it is 37.5 and the 12-23 "
          "spitgt_1m captures saw SCK low 490 ns / a 996 ns period. The chip does not capture MOSI at 1 MHz "
          "(certified to 500 kHz): the PC stream is empty; MOSI is judged off the wire.")


def _spitgt_cpol1(prog, m):
    """(12-23) spitgt_m2 / spitgt_m3: spitgt's rows, wires and probes; the Pico in mode m (SCK idles HIGH); the
    record is PENDING-CAPTURE until capture_judge judges the DSLogic capture (it proves the mode)"""
    cap = "fpga/bench/switchboard/captures/%s_<date>_hwsb5_ok.dsl" % prog
    rec = "fpga/bench/switchboard/records/%s_<date>_hwsb5_ok.json" % prog
    return dict(
        SHEETS["spitgt"],
        test="B12 SPI target, the Pico as master, MODE %d (CPOL 1, CPHA %d) at 500 kHz (12-23)" % (m, m & 1),
        setups=[dict(SHEETS["spitgt"]["setups"][0], faults=[],
                     dsview="100 MHz, 2M samples (20 ms >= the 13 ms run), trigger probe 2 (CS) FALLING, pre-trigger "
                            "10 %%; THE PROOF: SCK (probe 0) HIGH at every CS fall, data steady at every SCK %s"
                            % ("fall" if m == 2 else "rise"),
                     steps=[CP("spi_master") + " -- the 12-23 copy (spi_mode 0-3)",
                            "start the Pico FIRST: " + EXEC("import spi_master; spi_master.main('ok', spi_mode=%d)" % m)
                            + " -- it prints `SCK 500000 Hz ..., SPI mode %d`; it waits up to 30 s for READY" % m,
                            "DSView: arm the capture (the settings above); wait for **waiting for trigger**",
                            SECOND + RUN(prog, "_hwsb5_ok", port="COM9") + " -- within the 30 s; 6/6 as spitgt; it ends "
                            "`BENCH-RUN: PENDING-CAPTURE` (the chip side passed; PASS needs the capture); save the "
                            "Pico's output beside the record as <record>_pico.log",
                            "DSView: **save** the capture as `%s`" % cap],
                     capture_line="- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py "
                                  "%s fpga/bench/switchboard/progs/%s/config.json --record %s` -- it must print "
                                  "`CAPTURE-JUDGE %s: ... PASS`." % (cap, prog, rec, prog))],
        notes="NO wiring change from `spitgt` (the same five lines, 330 ohm each, the same probes 0-4). Only the "
              "Pico's mode differs: SCK parked HIGH (CPOL 1), data taken on the SCK %s (CPHA %d). Simulated 12-23: "
              "fpga/sim/run_bench_core.py --arm %s and its must-fire %s." % ("fall" if m == 2 else "rise", m & 1, prog,
                                                                           "m2_img0" if m == 2 else "m3_img1"))


# (12-23, Nathan's go: B3b option 1) THE FIVE-LANE CONTENTION IMAGE on the bench: spitgt's five Pico lines
# (two of them re-purposed) + two chip outputs to the DSLogic only. The I2C lane and lane 1's MOSI / MISO
# are NOT routed (the glue reads an unrouted chip input as 1).
_B3B_CAP = "fpga/bench/switchboard/captures/b3b_<date>_hwsb5.dsl"
_B3B_REC = "fpga/bench/switchboard/records/b3b_<date>_hwsb5.json"
SHEETS["b3b"] = dict(
    test="B3b on the bench: the FIVE-LANE CONTENTION image (SPI target + SPI master + I2C + UART tx / rx), "
         "7 lines routed (12-23)",
    part="the Pico 2 (fpga/bench/pico/b3b_peer.py + spi_master.py), its RIGHT-side pins GP16-GP20, one 330 ohm in "
         "each of its five lines; two chip outputs (J11 pin 3, the sniffer CD/DAT3) to the DSLogic only",
    setups=[dict(
        rows=[(24, "jumper from Pico GP18 (SCK) + 330 ohm"), (27, "330 ohm + the sniffer CLK's jumper (SCK)"),
              (29, "jumper from Pico GP19 (UART to the chip) + 330 ohm"),
              (32, "330 ohm + the sniffer CMD's jumper (lane 4's UART in)"),
              (34, "jumper from Pico GP17 (CS) + 330 ohm"), (37, "330 ohm + the sniffer DAT0's jumper (CS)"),
              (39, "jumper from Pico GP16 (MISO) + 330 ohm"), (42, "330 ohm + the sniffer DAT1's jumper (MISO)"),
              (44, "jumper from Pico GP20 (TRIGGER) + 330 ohm"),
              (47, "330 ohm + the sniffer DAT2's jumper (lane 1's CS = the trigger)"),
              (50, "the sniffer CD/DAT3's jumper (lane 3's UART tx; the DSLogic only)"),
              (53, "the J11 pin 3 jumper (lane 1's SCLK; the DSLogic only)")],
        wires=[("J1", P(23), "Pico GND (pin 23)"), (0, 53, "lane 1 SCLK -> the DSLogic"),
               (2, 27, "SCK <- 330 <- Pico GP18"), (3, 32, "lane 4 UART in <- 330 <- Pico GP19"),
               (4, 37, "CS <- 330 <- Pico GP17"), (5, 42, "MISO -> 330 -> Pico GP16"),
               (6, 47, "lane 1 CS -> 330 -> Pico GP20 (the trigger)"), (7, 50, "lane 3 UART tx -> the DSLogic")],
        extra=[("jumper", P(24), 24, "GP18 SCK"), ("330 ohm", 24, 27, ""),
               ("jumper", P(25), 29, "GP19 UART"), ("330 ohm", 29, 32, ""),
               ("jumper", P(22), 34, "GP17 CS"), ("330 ohm", 34, 37, ""),
               ("jumper", P(21), 39, "GP16 MISO"), ("330 ohm", 39, 42, ""),
               ("jumper", P(26), 44, "GP20 TRIGGER"), ("330 ohm", 44, 47, "")],
        probes=[(0, 27), (1, 32), (2, 37), (3, 42), (4, 47), (5, 50), (6, 53), ("GND", P(23))],
        # capture_judge.PROBE_MAPS["b3b"] (probe -> board pin; its selftest checks the two agree)
        probe_map={0: 2, 1: 3, 2: 4, 3: 5, 4: 6, 5: 7, 6: 0},
        dsview="100 MHz, 2M samples (20 ms >= the 6.5 ms run), trigger probe 4 (lane 1's CS) RISING, pre-trigger "
               "10 %; arm it BEFORE the run",
        steps=[CP("spi_master") + " -- the 12-23 copy",
               "copy b3b_peer.py too (once a session): `mpremote connect COM4 cp fpga/bench/pico/b3b_peer.py "
               ":b3b_peer.py`",
               "start the Pico FIRST: " + EXEC("import b3b_peer; b3b_peer.main()") + " -- it prints `B3B-PEER: SCK "
               "1000000 Hz ...`; it waits up to 30 s for lane 1's CS to rise",
               "DSView: arm the capture (the settings above); wait for **waiting for trigger**",
               SECOND + RUN("b3b", "_hwsb5", port="COM9") + " -- within the 30 s; it ends `BENCH-RUN: "
               "PENDING-CAPTURE` (PASS needs the capture); the Pico prints 6 lines and `6/6 transactions read the "
               "chip's feed; 64 UART frames sent`; save its output beside the record as <record>_pico.log",
               "DSView: **save** the capture as `%s`" % _B3B_CAP],
        capture_line="- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py %s "
                     "fpga/bench/switchboard/progs/b3b/config.json --record %s` -- it must print `CAPTURE-JUDGE b3b: "
                     "... PASS`." % (_B3B_CAP, _B3B_REC))],
    power="the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1",
    pullups="none to add: AB21's on-board 4.7k idles lane 4's UART line high; the I2C lane is NOT routed (the "
            "glue reads its pins as 1: every ACK a NACK, as in the simulation)",
    checks=["S1", "every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there",
            "rows 50 and 53 hold ONE jumper each and the probe: nothing else"],
    notes="spitgt's five Pico lines, two re-purposed: GP19 -> AB21 carries the Pico's UART INTO the chip (lane 4), "
          "GP20 <- AB22 is lane 1's SPI-master CS (the Pico's trigger, its first rise). Simulated 12-23: "
          "fpga/sim/run_bench_core.py --arm b3b (+ must-fires b3b_early, b3b_mode1).")

SHEETS["spitgt_m2"] = _spitgt_cpol1("spitgt_m2", 2)
SHEETS["spitgt_m3"] = _spitgt_cpol1("spitgt_m3", 3)


# (12-25) B31 SWD / B32 JTAG: THE CHIP AS THE DEBUG HOST, the Pico 2 emulating the target (bench_progs.SwdDpidr /
# JtagIdcode; fpga/bench/pico/swd_target.py / jtag_tap.py). Both use B12's (spitgt's) rows and 330 ohm lines --
# a subset of them, so a B12 layout is mostly kept; each sheet is still wired and checked from a clear board.
def _tap_steps(prog, script, pico_print, run_note, end_note):
    cap = "fpga/bench/switchboard/captures/%s_<date>_hwsb5_ok.dsl" % prog
    rec = "fpga/bench/switchboard/records/%s_<date>_hwsb5_ok.json" % prog
    return dict(
        steps=[CP(script),
               "start the Pico FIRST: " + EXEC("import %s; %s.main('ok', 30)" % (script, script)) + " -- it prints `%s`; "
               "it listens for 30 s" % pico_print,
               "DSView: the settings above, then **Start**; wait until it shows **waiting for trigger**",
               SECOND + RUN(prog, "_hwsb5_ok", port="COM9") + " -- within the 30 s; %s" % run_note,
               "after the 30 s the Pico prints %s; save its output beside the record as <record>_pico.log" % end_note,
               "DSView: **save** the capture as `%s` (the .dsl only)" % cap],
        capture_line="- **Capture judge**: `python fpga/host/capture_judge.py %s fpga/bench/switchboard/progs/%s/config.json "
                     "--record %s` -- it must print `CAPTURE-JUDGE %s: ... PASS`." % (cap, prog, rec, prog))


_SWD_FAULTS = [
    dict(name="badpar", tag="_hwsb5_badpar", port="COM9", pico="import swd_target; swd_target.main('badpar', 30)",
         expect="every read ACK OK and DPIDR 2BA01477 with the parity bit WRONG: PASS under --fault badpar (the part "
                "judge wants exactly that; the same run with no --fault is RED on parity)"),
    dict(name="wrongid", tag="_hwsb5_wrongid", port="COM9", pico="import swd_target; swd_target.main('wrongid', 30)",
         expect="every read DPIDR 0BC12477: PASS under --fault wrongid"),
    dict(name="jtagmode", tag="_hwsb5_jtagmode", port="COM9", pico="import swd_target; swd_target.main('jtagmode', 30)",
         expect="the Pico never takes the JTAG-to-SWD switch: no answer, every read's 40 samples 1 (ACK 111): PASS under "
                "--fault jtagmode; the Pico prints `switch seen 0 time(s), 0 request(s) answered`")]

SHEETS["swd"] = dict(
    test="B31 SWD: the chip as the debug host reads DPIDR; the Pico 2 is a single-drop SW-DP (12-25)",
    part="the Pico 2 (fpga/bench/pico/swd_target.py: PIO, an emulated ARM SW-DP answering DPIDR 2BA01477), its RIGHT-side "
         "pins GP19 (SWDIO) and GP20 (SWCLK), one 330 ohm in each of the two lines. A real Pico's own debug port will "
         "NOT answer: RP2040 / RP2350 are multi-drop SW-DPs (dormant wake-up + TARGETSEL first)",
    grab=[("the Pico 2 on the breadboard", "pin 1 (GP0) at row 2 column c, as every sheet", "the SW-DP: swd_target.py"),
          ("**3** F-M jumpers", "female end on J11 / the sniffer, male end in a breadboard row",
           "J11 pin 1 (GND) to the Pico GND row; sniffer CMD and DAT2 to their rows"),
          ("**2** M-M jumpers", "male both ends", "Pico GP19 / GP20 rows to rows 29 / 44"),
          ("**2** x 330 ohm resistor", "read by the meter: **330 ohm**", "one in each line (rows 29-34, 44-49)"),
          ("DSLogic, probe leads **0-1** + its GND lead", "the logic analyser on USB, DSView open",
           "the capture judge decodes SWD off the pins")],
    change=("from a clear board: the rows are 5 apart (12-26), not B12's"),
    setups=[dict(
        rows=[(29, "jumper from Pico GP19 (SWDIO) + 330 ohm"), (34, "330 ohm + the sniffer CMD's jumper (SWDIO)"),
              (44, "jumper from Pico GP20 (SWCLK) + 330 ohm"), (49, "330 ohm + the sniffer DAT2's jumper (SWCLK)")],
        wires=[("J1", P(23), "Pico GND (pin 23)"), (3, 34, "SWDIO <-> 330 <-> Pico GP19"),
               (6, 49, "SWCLK -> 330 -> Pico GP20")],
        extra=[("jumper", P(25), 29, "GP19 SWDIO"), ("330 ohm", 29, 34, ""),
               ("jumper", P(26), 44, "GP20 SWCLK"), ("330 ohm", 44, 49, "")],
        probes=[(0, 34), (1, 49), ("GND", P(23))],
        fmt="from_to", dsview="see the DSLogic block",
        dslogic=["Rate **100 MHz**, depth **2M samples** (20 ms; the run is about 3.2 ms: 8 loops)",
                 "Trigger: **probe 0 (SWDIO) FALLING**, probe 1's trigger OFF, pre-trigger 10 % (it catches the clocks "
                 "before the first fall); arm it BEFORE the run. Not SWCLK: idle, it picks up 10 ns noise pulses that "
                 "fire the trigger (12-26)"],
        faults=_SWD_FAULTS,
        **_tap_steps("swd", "swd_target", "SWD-TARGET mode ok: DPIDR 0x2BA01477 parity 0, SWDIO GP19 / SWCLK GP20 ...",
                     "the PC gets 40 bytes (8 reads of 5) and it ends `BENCH-RUN: PASS` (part judge swd_dpidr: every "
                     "read ACK OK, DPIDR 2BA01477, parity right)",
                     "`switch seen 1 time(s), 8 request(s) answered with DPIDR 0x2BA01477 parity 0` (one switch: the "
                     "target stays in SWD mode; one more per extra run)"))],
    power="the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1",
    pullups="AB21's on-board 4.7k (R80) is SWDIO's pull-up (the turnaround reads 1): add NONE; the Pico's two pads "
            "have no pull (swd_target.py)",
    checks=["S1", "every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there",
            "GP19 and GP20 next to each other (pins 25 and 26): the PIO needs SWCLK = SWDIO + 1"],
    notes="the program is test/run_swd.py's, byte for byte, 8 loops (SWCLK 488-645 kHz at 60 MHz: the Pico's PIO "
          "follows it with > 10x margin). The table: SWCLK uo_out[1] -> AB22 PP, SWDIO uio[2] <-> AB21 OD. Simulated "
          "(pending): fpga/sim/run_bench_core.py --arm swd + must-fires swd_badpar, swd_noswitch.")

SHEETS["jtag"] = dict(
    test="B32 JTAG: the chip as the TAP master reads IDCODE; the Pico 2 is the TAP (12-25)",
    part="the Pico 2 (fpga/bench/pico/jtag_tap.py: PIO, an emulated IEEE 1149.1 TAP, IDCODE 4BA00477 after "
         "Test-Logic-Reset), its RIGHT-side pins GP18 (TCK), GP17 (TMS), GP16 (TDO), one 330 ohm in each; TDI to "
         "the DSLogic only",
    grab=[("the Pico 2 on the breadboard", "pin 1 (GP0) at row 2 column c, as every sheet", "the TAP: jtag_tap.py"),
          ("**5** F-M jumpers", "female end on J11 / the sniffer, male end in a breadboard row",
           "J11 pin 1 (GND) to the Pico GND row; sniffer CLK, DAT0, DAT1, DAT2 to their rows"),
          ("**3** M-M jumpers", "male both ends", "Pico GP18 / GP17 / GP16 rows to rows 24 / 34 / 44"),
          ("**3** x 330 ohm resistor", "read by the meter: **330 ohm**", "one in each Pico line"),
          ("DSLogic, probe leads **0-3** + its GND lead", "the logic analyser on USB, DSView open",
           "the capture judge walks the TAP off the pins")],
    change=("from a clear board: the rows are 5 apart (12-26), not B12's"),
    setups=[dict(
        rows=[(24, "jumper from Pico GP18 (TCK) + 330 ohm"), (29, "330 ohm + the sniffer CLK's jumper (TCK)"),
              (34, "jumper from Pico GP17 (TMS) + 330 ohm"), (39, "330 ohm + the sniffer DAT0's jumper (TMS)"),
              (44, "jumper from Pico GP16 (TDO) + 330 ohm"), (49, "330 ohm + the sniffer DAT1's jumper (TDO)"),
              (54, "the sniffer DAT2's jumper (TDI; the DSLogic only)")],
        wires=[("J1", P(23), "Pico GND (pin 23)"), (2, 29, "TCK -> 330 -> Pico GP18"),
               (4, 39, "TMS -> 330 -> Pico GP17"), (5, 49, "TDO <- 330 <- Pico GP16"), (6, 54, "TDI -> the DSLogic only")],
        extra=[("jumper", P(24), 24, "GP18 TCK"), ("330 ohm", 24, 29, ""),
               ("jumper", P(22), 34, "GP17 TMS"), ("330 ohm", 34, 39, ""),
               ("jumper", P(21), 44, "GP16 TDO"), ("330 ohm", 44, 49, "")],
        probes=[(0, 29), (1, 39), (2, 49), (3, 54), ("GND", P(23))],
        fmt="from_to", dsview="see the DSLogic block",
        dslogic=["Rate **100 MHz**, depth **1M samples** (10 ms; the run is about 1-2 ms: 8 loops)",
                 "Trigger, three probes together: **probe 0 (TCK) RISING, probe 1 (TMS) HIGH, probe 3 (TDI) HIGH**, probe "
                 "2's OFF, pre-trigger 10 %; arm it BEFORE the run. Not TCK alone: idle, it picks up noise (12-26)"],
        faults=[dict(name="bypass", tag="_hwsb5_bypass", port="COM9", pico="import jtag_tap; jtag_tap.main('bypass', 30)",
                     expect="every read FFFFFFFE (BYPASS: 0, then TDI's 1s): PASS under --fault bypass; RED without it"),
                dict(name="wrongid", tag="_hwsb5_wrongid", port="COM9",
                     pico="import jtag_tap; jtag_tap.main('wrongid', 30)",
                     expect="every read 6BA00477: PASS under --fault wrongid")],
        **_tap_steps("jtag", "jtag_tap", "JTAG-TAP mode ok: DR 0x4BA00477 after Capture-DR, TCK GP18 / TMS GP17 / TDO GP16 ...",
                     "the PC gets 40 bytes (8 reads of 5) and it ends `BENCH-RUN: PASS` (part judge jtag_idcode: every "
                     "read 4BA00477)",
                     "`8 Shift-DR scan(s) answered with 0x4BA00477`"))],
    power="the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1",
    pullups="none to add: the chip drives TCK / TMS / TDI push-pull; TDO released reads AA18's pad pull-down (the chip "
            "samples it only in Shift-DR, where the Pico drives it)",
    checks=["S1", "every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there",
            "row 54 holds ONE jumper (TDI) and the probe: nothing else"],
    notes="the program is test/run_jtag.py's, byte for byte, 8 loops (TCK 1 MHz inside each word at 60 MHz: the Pico's "
          "PIO follows it with > 10x margin). The table: TCK uo_out[1] -> AA20, TMS uo_out[2] -> AB18, TDI uo_out[3] -> "
          "AB22 (PP), TDO uio[0] <- AA18 (IN); AB21 OFF. Simulated (pending): fpga/sim/run_bench_core.py --arm jtag + "
          "must-fires jtag_bypass, jtag_short.")

# (12-22) SPI MASTER MODE 3 on the W25Q128JV: B1's / B1b's part, rows and wires UNCHANGED; the programs park
# SCK HIGH before every CS fall. The part reads mode 0 too, so the DSLogic capture is what proves mode 3:
# bench.py writes PENDING-CAPTURE, and only capture_judge (SCK = 1 at every CS fall) turns it into PASS.
_M3_GRAB = [
    ("W25Q128JV breakout (the B1 part)", "6-pin breakout board, silkscreen **VCC, CS, D0, GND, SLK, D1**",
     "the flash under test; if B1 / B1b are still wired it is already in rows 25-30"),
    ("**6** F-M jumpers", "female end on J11 / the sniffer, male end in a breadboard row",
     "J11 pins 1-4 and sniffer CLK + DAT0 to the breakout's rows"),
    ("**1** x 10 kohm resistor", "5-band, 1 % (read by the meter: **10.0 kohm**)", "/CS pull-up, row 26 to row 25"),
    ("DSLogic, probe leads **0-3** + its GND lead", "the logic analyser on USB, DSView open",
     "THE PROOF: the flash also answers in mode 0, so only SCK = 1 at every CS fall, off the capture, shows mode 3"),
]
_M3_CHANGE = ("**NONE** -- the B1 / B1b breakout, rows 25-30 and the 10k, as they are. Only the program differs: "
              "SCK is parked HIGH before every CS fall (CPOL 1), data still taken on the SCK rise (CPHA 1).")


def _m3_setup(prog, dslogic, wait):
    cap = "fpga/bench/switchboard/captures/%s_<date>_hwsb5.dsl" % prog
    rec = "fpga/bench/switchboard/records/%s_<date>_hwsb5.json" % prog
    return dict(_W25Q_SETUP, fmt="from_to", dslogic=dslogic, dsview="see the DSLogic block",
                steps=["DSView: the settings above, then **Start**; wait until it shows **waiting for trigger**",
                       RUN(prog, "_hwsb5", port="COM9") + " -- %s; it ends `BENCH-RUN: PENDING-CAPTURE` (the "
                       "chip side passed; PASS needs the capture)" % wait,
                       "DSView: **save** the capture as `%s` (the .dsl only)" % cap],
                capture_line="- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py "
                             "%s fpga/bench/switchboard/progs/%s/config.json --record %s` -- it must print "
                             "`CAPTURE-JUDGE %s: ... PASS` and the record's verdict becomes PASS (or FAIL)."
                             % (cap, prog, rec, prog))


SHEETS["spiflash_m3"] = dict(
    test="B1c SPI flash JEDEC ID in SPI MODE 3 (HW-10)",
    part="Winbond W25Q128JV, the B1 breakout in the B1 rows (25-30), the B1 wiring unchanged",
    grab=_M3_GRAB, change=_M3_CHANGE,
    setups=[_m3_setup("spiflash_m3", [
        "Rate **100 MHz**, depth **1M samples** (10 ms; the run is 0.15 ms)",
        "Trigger: **probe 2 (CS) FALLING**, pre-trigger 10 %; arm it BEFORE the run"],
        "the PC prints EF 40 18 at least 3 times")],
    power="VCC (row 25) <- J11 pin 2 (3V3); GND (row 28) <- J11 pin 1",
    pullups="the 10k on /CS only",
    checks=["J11 3V3 only (the part runs at 2.7-3.6 V)"],
    notes="run_spimodes' mode-3 image (SCK parked HIGH by one LEVEL word before each CS fall). Simulated 12-22: "
          "fpga/sim/run_bench_core.py --arm spiflash_m3 (SCK 1 at all 5 CS falls, EF 40 18 x 4) and its must-fire "
          "m3_nopark (the mode-0 image: SCK 0 at every CS fall, RED; the ID still reads). Capture judge: SCK = 1 at "
          "every CS fall, every data change >= 100 ns from an SCK rise, sigrok spi cpol 1 cpha 1 + spiflash: "
          "EF 40 18 x >= 3.")

SHEETS["w25q_m3"] = dict(
    test="B1d SPI flash W25Q128 data in SPI MODE 3: erase, program, SFDP + read-back (HW-10)",
    part="Winbond W25Q128JV, the B1 breakout in the B1 rows (25-30), the B1 wiring unchanged",
    grab=_M3_GRAB, change=_M3_CHANGE,
    setups=[_m3_setup("w25q_m3", [
        "Rate **10 MHz**, depth **20M samples** (2 s; the run is about 1.2 s: erase, the 1.0 s wait, program, "
        "the 0.05 s wait, read -- the capture must hold ALL THREE phases)",
        "Trigger: **probe 2 (CS) FALLING**, pre-trigger 1 %; arm it BEFORE the run"],
        "three phases, about 1.2 s; the PC prints the status, 53 46 44 50 and the four bytes it wrote")],
    power="VCC (row 25) <- J11 pin 2 (3V3); GND (row 28) <- J11 pin 1",
    pullups="/CS: 10k to 3V3 (the run reloads the chip between its three phases; the pad is OFF with its "
            "pull-down meanwhile); /WP and /HOLD are tied on the breakout",
    checks=["J11 3V3 only"],
    notes="B1b's three images with SCK parked HIGH before each of the 8 CS frames. Erases only the part's last "
          "4 KB sector (7FF000h), as B1b. Simulated 12-22: fpga/sim/run_bench_core.py --arm w25q_m3. Capture "
          "judge: per phase burst SCK = 1 at every CS fall, the data margin, sigrok spi cpol 1 cpha 1: every "
          "frame's MOSI the program's, status not BUSY, SFDP 53 46 44 50, the read == the run's bytes; the WHOLE "
          "capture must hold the three phases in order (8 CS falls). SCK is LOW at the CS rise of the status / "
          "SFDP / read frames (a SHIFTIN's collect phase): not the textbook mode-3 idle, harmless (the part acts "
          "on CS rise only for the erase / program frames, which end high).")

SHEETS["ina233"] = dict(
    test="B13 INA233EVM: PMBus with PEC (HW-14)",
    part="TI INA233EVM REV B (SBOU299) OFF the breadboard, NO SCB controller on it. Its J3 (2 x 6, right angle): "
         "columns left to right, label side up = 1 SDA, 2 SCL, 3 ALERT, 4 3V3, 5 GND, 6 5V; the signals are the "
         "EVEN pins (pin 1 = the square pad at the board edge, that row is NC) -- beep each column to its loop "
         "(SDA, SCL, VS, GND) before wiring. SW0 / SW1 (the address) both at the GND end = 40h. M-F jumpers from "
         "J3 to the rows. NO resistors: the EVM's own 1k pull-ups (R5, R6) to its 3V3",
    setups=[dict(
        rows=[(25, "3V3 node: J11 pin 2 + EVM J3 column 4 (3V3: the INA233's VS and the 1k pull-ups)"),
              (26, "GND node: J11 pin 1 + EVM J3 column 5 (GND)"),
              (27, "SCL node: J11 B20's jumper + EVM J3 column 2 (SCL)"),
              (28, "SDA node: J11 A20's jumper + EVM J3 column 1 (SDA)")],
        wires=[("J1", 26, "EVM GND"), ("J2", 25, "EVM 3V3"), (0, 27, "EVM SCL"), (1, 28, "EVM SDA")],
        extra=[],
        probes=[(0, 27), (1, 28), ("GND", 26)],
        dsview="THRESHOLD 1.5 V, 100 MHz, 1M samples (10 ms; the run is 2.45 ms), probes 0 and 1 only, trigger probe 1 "
               "(SDA) FALLING (the first START), pre-trigger 10 %; arm it BEFORE the run",
        steps=["DSView: arm the triggered capture (settings above)", RUN("ina233")])],
    power="the EVM from J11 pin 2 (3V3, row 25) on its J3 column 4; its GND on row 26 (J11 pin 1). J3 column 6 "
          "(5V) and column 3 (ALERT): nothing",
    pullups="the EVM's own 1k (R5 SDA, R6 SCL) to its 3V3 = J11 3V3: no 4.7k (they were for an unknown EVM; "
            "1k already beats the pads' pull-down)",
    checks=["S3, the board on, before the run: the EVM's POWER LED (D1) lit; meter rows 27 and 28 to row 26: "
            "about 3.3 V each -- over 3.6 V: STOP"],
    notes="writes MFR_CALIBRATION (fresh X, bit 15 = 0), reads it back, restores 0001h, reads TI_MFR_ID 5449h; "
          "every write PEC must be ACKed by the device, every read PEC checked on chip. EDGE-PACED config (as B3). "
          "PASSED on HW-SB5 12-17 (run 2, records/ina233_2026-12-17_hwsb5_run2.json; capture: 4 transactions, "
          "each closed by a STOP). Run 1 PASS too, but its capture had no last STOP (the run's window; fixed 0f410e9).")

SHEETS["ws2812"] = dict(
    test="B14 WS2812B NeoPixel Stick 8 (new)",
    part="Adafruit 1426 NeoPixel Stick 8, SKC6812 LEDs (its DIN-end header: GND, DIN, 5VDC, GND -- one GND lead "
         "is enough) + a BSS138-type 4-channel level shifter (top row HV1 HV2 HV GND HV3 HV4, bottom row LV1 LV2 LV "
         "GND LV3 LV4), both OFF the breadboard, M-F jumpers to the rows; 5 V from the Pico's VBUS. THE B26 LAYOUT "
         "(re-laid 12-16, rows 3 apart): B14 is B26 without the Pico's wire",
    setups=[dict(
        rows=[(30, "3V3 node: J11 pin 2 + the shifter's LV"),
              (33, "GND node: J11 pin 1 + the shifter's GND (top) + the shifter's GND (bottom) + the stick's GND + "
                   "jumper from Pico GND"),
              (36, "LV data: J11 A20's jumper + the shifter's LV1 + DSLogic probe 0"),
              (39, "5 V node: jumper from Pico VBUS + the shifter's HV + the stick's 5VDC + the 1 kohm's top"),
              (42, "HV data: the shifter's HV1 + the stick's DIN + the 1 kohm's bottom")],
        wires=[("J1", 33, "GND node"), ("J2", 30, "shifter LV"), (1, 36, "shifter LV1")],
        extra=[("jumper", P(40), 39, "the Pico's VBUS = USB 5 V for the stick and the shifter's HV"),
               ("jumper", P(18), 33, "Pico GND to the GND node"),
               ("1 kohm", 42, 39, "the HV pull-up (NOT 10k): see the speed check")],
        probes=[(0, 36), ("GND", P(18))],
        dsview="THRESHOLD 1.0 V (the 1.8 V-logic setting), 100 MHz, 1M samples, trigger probe 0 FALLING; probe 0 "
               "on the LV side (row 36) ONLY. 1.0 V: with J11 A20 OFF (before the run) LV1 idles ~1.7 V through "
               "the BSS138 -- marginal at 1.5 V",
        steps=["DSView: arm the capture", RUN("ws2812")])],
    power="the stick and the shifter's HV from the Pico's VBUS (pin 40, RIGHT row 2: USB 5 V) on row 39; the "
          "shifter's LV from J11 3V3 (row 30); one GND (row 33)",
    pullups="the shifter's own 10k on LV1 / HV1 + 1 kohm from HV1 (row 42) to 5 V (row 39). SPEED CHECK: with 10k "
            "and ~30 pF the HV rise is 660 ns 10-90 % -- longer than T0H (333 ns); with 1k 66 ns, and the low side "
            "sinks 5 V / 1k = 5 mA into the pad (<= 8 mA)",
    checks=["the 5 V never reaches a pad: J11 A20 only on row 36 (the LV side)",
            "the DSLogic only on row 36: its input on the 5 V line (row 42) is UNVERIFIED",
            "S1: the Pico's 3V3 (pin 36, RIGHT row 6) in no row; VBUS (5 V) only on row 39"],
    notes="8 pixels, dim distinct colours: pixel 1 red, 2 green, 3 blue, 4 yellow, 5 cyan, 6 magenta, 7 white, "
          "8 orange. The colour check is a PHONE PHOTO of the lit stick, read by agent 2.")

SHEETS["ws2812_sk"] = dict(
    SHEETS["ws2812"],
    test="B14 NeoPixel Stick 8, SK6812 TIMING (12-16): the same frame, slots [18, 18, 36] = T0H 300 / T1H 600 / "
         "T0L 900 / T1L 600 ns, the middle of the SKC6812's own windows",
    setups=[dict(SHEETS["ws2812"]["setups"][0], steps=["DSView: arm the capture", RUN("ws2812_sk")])],
    notes="NO wiring change from `ws2812` (B14's first run, FAIL 12-16 on the both-tables rule: T1L 583 ns in a "
          "580-600 ns overlap, measured 560-567). 8 pixels, dim distinct colours: pixel 1 red, 2 green, 3 blue, "
          "4 yellow, 5 cyan, 6 magenta, 7 white, 8 orange. The colour check is a PHONE PHOTO "
          "of the lit stick, read by agent 2.")

SHEETS["ws2812_dark"] = dict(
    SHEETS["ws2812"],
    test="GO DARK (12-16): the stick's 8 pixels latched OFF (000000), SK6812 timing -- before a stick test; "
         "B26's stage 0 runs it itself",
    setups=[dict(SHEETS["ws2812"]["setups"][0], steps=[RUN("ws2812_dark")],
                 dsview="none needed (the judge is the stick: every LED off)")],
    notes="NO wiring change from B14 / B26. Every LED goes dark and stays dark until the next frame.")

_ESC_SETUP = dict(
    rows=[(25, "J11 A20's jumper + the 100 ohm's pad-side leg"),
          (28, "the 100 ohm's other leg + the ESC's signal wire"),
          (30, "GND node: J11 pin 1 + the ESC's signal GND (the thin lead beside the signal)")],
    wires=[("J1", 30, "the ESC's signal GND"), (1, 25, "100 ohm -> the ESC's signal")],
    extra=[("100 ohm", 25, 28, "series resistor")],
    probes=[(0, 25), ("GND", 30)],
    dsview="100 MHz, 2M samples (20 ms)")
_ESC_S3 = ("S3 FIRST, the ESC powered, its signal on row 28, J11 A20's jumper OFF: row 28 with " + VC_PULLED
           + " -- some ESCs pull the signal to their 5 V BEC: over 3.6 V = STOP. " + VCHECK)

SHEETS.update({
    "dshot600": dict(
        test="B15 ESC: DShot600 zero-throttle packets, LOOPED (new) -- PROPS OFF",
        part="a salvaged ESC (BLHeli_S / BLHeli_32: DShot600 capable) + its motor, NO PROPELLER, on the desk; "
             "its signal lead and signal GND into the rows",
        setups=[dict(_ESC_SETUP, steps=["DSView: arm the capture", RUN("dshot600", opts=" --seconds 30")])],
        power="the ESC's battery / bench supply with a current limit (<= 1 A); its BEC output UNUSED",
        pullups="none",
        checks=["props OFF; current-limited supply", _ESC_S3],
        notes="value 0 (disarmed) every 1 ms: the ESC should play its arming tones; the motor must not turn."),
    "servo": dict(
        test="B15b ESC / servo: standard PWM 1000 us every 20 ms, LOOPED (new) -- PROPS OFF",
        part="the same ESC (or a servo), the B15 rows",
        setups=[dict(_ESC_SETUP, steps=["DSView: arm the capture", RUN("servo", opts=" --seconds 30")])],
        power="as B15",
        pullups="none",
        checks=["props OFF", _ESC_S3],
        notes="1000 us = an ESC's zero throttle: arming tones only; no host data (the feed is the 20 ms mark)."),
    "clockout": dict(
        test="B16 board clock accuracy: 1 kHz from the 60 MHz oscillator (HW-5)",
        part="the DSLogic + the Pico 2 (fpga/bench/pico/clock_check.py on GP16, RIGHT side); one 1 kohm",
        setups=[dict(
            rows=[(25, "J11 A20's jumper + the 1 kohm's pad-side leg"),
                  (28, "the 1 kohm's other leg + a jumper to Pico GP16")],
            wires=[("J1", P(23), "Pico GND (pin 23)"), (1, 25, "1 kohm -> Pico GP16")],
            extra=[("1 kohm", 25, 28, "series resistor"), ("jumper", 28, P(21), "to Pico GP16")],
            probes=[(0, 25), ("GND", P(23))],
            dsview="10 MHz, >= 10 s (100M samples), probe 0 only; record the DSLogic's stated timebase accuracy "
                   "beside the result",
            steps=[CP("clock_check"),
                   "start the Pico FIRST: " + EXEC("import clock_check; clock_check.main(10000, 3)")
                   + " -- it waits up to 60 s for the first edge, then counts 3 x 10 s",
                   "DSView: start the long capture",
                   SECOND + RUN("clockout", opts=" --seconds 120") + " -- within the 60 s (a LOOP config: 120 s "
                   "covers the Pico's 3 runs); the Pico prints each run's ppm and the mean"])],
        power="the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1",
        pullups="none (the chip drives push-pull into the Pico's input)",
        checks=["S1", "the jumper on RIGHT row 21 (GP16), not LEFT row 21 (GP15)"],
        notes="exactly 60,000 board cycles a period: f_board = 60,000 x f_measured."),
    "usb": dict(
        test="B17 USB keyboard on a PC (HW-3)",
        part="a USB breakout cable to the PC (D+ green, D- white, GND black, VBUS red -- check its silkscreen); "
             "its leads into the rows, VBUS NOT",
        setups=[dict(
            rows=[(25, "GND node: J11 pin 1 + the cable's GND"), (27, "D+: J11 B20's jumper + the cable's D+"),
                  (29, "D-: J11 A20's jumper + the cable's D- + the 1.5 kohm's bottom"),
                  (31, "AB18's jumper + the 1.5 kohm's top (the attach pull-up)")],
            wires=[("J1", 25, "cable GND"), (0, 27, "D+ (green)"), (1, 29, "D- (white)"),
                   (4, 31, "1.5 kohm -> D- (the low-speed attach pull-up)")],
            extra=[("1.5 kohm", 31, 29, "AB18 is HI only while the run is live: the device appears then")],
            probes=[(0, 27), (1, 29), (2, 31), ("GND", 25)],
            dsview="100 MHz, 1M samples (the first 10 ms: the attach and the host's bus reset)",
            steps=["the PC's Device Manager (or USBView) open, to watch for the attach",
                   "DSView: arm the capture", RUN("usb", opts=" --seconds 30"),
                   "(12-25) the FULL enumeration, same wiring, the HW-SB6 bitstream (LIVE glue) programmed: the cable plugged "
                   "into the PC, a blank Word page open and focused, a US keyboard layout, DSView re-armed (probe 2 "
                   "RISING, 10 % pre-trigger, 25 MHz or 10 MHz, 30 s: the run is ~24 s), then "
                   "`python fpga/host/bench.py live COM9 --polls 1250 --seconds 45 --record fpga/bench/switchboard/records/usb_live_<date>.json "
                   "--prog-log <program log>` -- the PC (fpga/host/usb_responder.py) plays the RP2040: the chip "
                   "enumerates as a HID boot keyboard (VID 0x1209 PID 0x0001) and types usb_responder.JS_NOTE "
                   "(196 characters, ~13 s, after ~10 s of quiet); `--dry-run` first, without the board, checks the command. "
                   "Keep --polls 1250: typing at once is right on the wire but scrambled on screen (12-26: Windows "
                   "stops reading a new keyboard for a few seconds and its 100-event queue is overwritten). The "
                   "capture is read with `python fpga/host/usb_ls_decode.py <capture.dsl> --dp 0 --dm 1`"])],
        power="VBUS (5 V) NOT in the breadboard: tape its end; GND (row 25) <- J11 pin 1",
        pullups="the 1.5k from AB18 (row 31) to D- (row 29) only",
        checks=["the cable's colours against its silkscreen; VBUS taped, in no row",
                "D+ / D- short (< 10 cm): 1.5 Mb/s, the pads are DRIVE 8 SLOW"],
        notes="a LOOP config (12-15): HI (AB18) is up for the whole --seconds, past a host's >= 100 ms attach "
              "debounce. What this run can show is the attach + the host's SETUP GET_DESCRIPTOR (received and "
              "ACKed; the IN data stage gets NAK, so the host reports a descriptor-request failure) -- not a full "
              "enumeration. The full enumeration is step 4 (`bench.py live`, the LIVE glue of HW-SB6, 12-25): "
              "Device Manager shows a 'HID Keyboard Device' and the note appears in the editor; PASS 12-26 (records/usb_live_2026-12-26_hwsb6_run7.json); the record keeps "
              "every packet, and the sim twin is GATE usbenum (test/run_usbenum.py, bit for bit)."),
})

SHEETS["window"] = dict(
    test="B18 WINDOW peer: lane-B edges just inside / just outside each bound (HW-7)",
    part="the Pico 2 (fpga/bench/pico/window_peer.py): A in on GP14, B out on GP15 (LEFT side); "
         "one 1 kohm (A) and one 330 ohm (B), each straight from the Pico's row",
    setups=[dict(
        rows=[(23, "the 1 kohm's far leg (its other leg in LEFT row 20 = Pico GP14) + J11 B20's jumper (A)"),
              (25, "the 330 ohm's far leg (its other leg in LEFT row 21 = Pico GP15) + the sniffer DAT0's "
                   "jumper (B)"),
              (50, "J11 A20's jumper (SCK, the hit marker): DSLogic probe 1 only"),
              (53, "the sniffer CLK's jumper (MARK, a fired window): DSLogic probe 2 only")],
        wires=[("J1", P(23), "Pico GND (pin 23)"), (0, 23, "A: 1 kohm -> Pico GP14"),
               (1, 50, "SCK: nothing but DSLogic probe 1"), (2, 53, "MARK: nothing but DSLogic probe 2"),
               (4, 25, "B: 330 ohm -> Pico GP15")],
        extra=[("1 kohm", P(19), 23, "A's series resistor (GP14)"),
               ("330 ohm", P(20), 25, "B's series resistor (GP15; B20's link resistor, kept)")],
        probes=[(0, 23), (1, 50), (2, 53), (3, 25), ("GND", P(23))],
        dsview="250 MHz (the nearest >= 200), all four probes, triggered on probe 0 (A) falling, >= 10 ms "
               "(4M samples = 16 ms): the Pico's 140 passes take ~3 ms",
        steps=[CP("window_peer"),
               "start the Pico FIRST: " + EXEC("import window_peer; window_peer.main(118, 320, 3, 20)")
               + " -- LO 118 / HI 320 = the config's window_lo_cycles / window_hi_cycles; it queues 140 passes "
               "and waits for A (the prompt returns once the chip has taken them)",
               "DSView: arm the triggered capture",
               SECOND + RUN("window")])],
    power="the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1",
    pullups="none (the Pico drives B push-pull; A is the chip's push-pull output into the Pico)",
    checks=["S1", "the 1 kohm on A (LEFT row 20 -> row 23) and the 330 ohm on B (LEFT row 21 -> row 25), "
                  "not swapped"],
    notes="the judge is the capture (capture_judge `window`): every pass's verdict on the pins, monotone in the "
          "measured A -> B offset up to the 2-cycle band, early / hit / late all seen; the PC stream is empty.")

_NOTHING = dict(
    rows=[],
    wires=[("J1", None, "the DSLogic's GND, only if probing AA20"),
           (2, None, "NOTHING -- the glue drives AA20 itself (push-pull, table bit 6 GEN): leave it unconnected")],
    extra=[],
    probes=[],
    dsview=None)

SHEETS["pitw_lb_bin_s0"] = dict(
    test="B19 PIT width LOOPBACK: the glue's pulse generator into the PIT capture (v2.1 EN_PITW)",
    part="none: the switchboard's own generator (pe_bench_core.v GEN) drives the AA20 pad; the chip samples "
         "that pad (IN, uio[3]) through its input buffer. Nothing on the breadboard",
    setups=[dict(_NOTHING, steps=["one run per config: pitw_lb_bin_s0 (s 0: 37 / 75-cycle highs -> BIN), "
                                  "pitw_lb_val_s3 (s 3 -> VAL), pitw_lb_sep_in_s2 (40 / 61 ticks -> NO width record "
                                  "on V21-9: 61 is inside a's band [0.5625 a, 1.6875 a); v2.1 gave BIN), "
                                  "pitw_lb_sep_out_s2 (40 / 60 = 1.5 a -> NO width record), "
                                  "pitw_lb_bdry_in_s2 (40 / 68 ticks: just past V21-9's 67.5 -> BIN), "
                                  "pitw_lb_bdry_out_s2 (40 / 67 ticks: just inside -> NO width record): " + RUN("<config>")])],
    power="none",
    pullups="none",
    checks=["AA20 (sniffer CLK) has nothing attached: the glue drives it push-pull while the run is live"],
    notes="needs the HW-SB4 bitstream (GEN + 'B'). Cycle-exact: each run's width record must equal the config's "
          "sim_record byte for byte, and pass the tolerance judge (1 tick).")

_PICO15 = dict(
    rows=[(25, "the 330 ohm's far leg (its other leg in row 21 = Pico GP15) + J11 B20's jumper")],
    wires=[("J1", P(18), "Pico GND (pin 18)"), (0, 25, "330 ohm -> Pico GP15")],
    extra=[("330 ohm", P(20), 25, "GP15's series resistor (limits a wiring mistake to 10 mA)")],
    probes=[(0, 25), ("GND", P(18))],
    dsview=None)

SHEETS["pitw_pico_bin_s0"] = dict(
    test="B20 PIT width PICO SWEEP: PIO pulses across the prescaler range (v2.1 EN_PITW)",
    part="the Pico 2 (fpga/bench/pico/pulse_sweep.py: one PIO state machine at 150 MHz) on GP15; one 330 ohm",
    setups=[dict(_PICO15, steps=[
        CP("pulse_sweep"),
        "per step, start the Pico FIRST: " + EXEC("import pulse_sweep; pulse_sweep.main('<step>', 20)"),
        SECOND + RUN("<config>") + " -- the step's config, within its 20 s; the Pico prints `stall 0` at the end "
        "(stall 1: the run does not count)",
        "steps -> configs: bin_s0 -> pitw_pico_bin_s0; edge_in_s3 -> pitw_pico_edge_in_s3; edge_out_s3 -> "
        "pitw_pico_edge_out_s3; servo3ms -> pitw_pico_ovf_s0 AND pitw_pico_val_s1; below_s6 -> pitw_pico_below_s6; "
        "bdry_in_s3 -> pitw_pico_bdry_in_s3 (69 ticks -> BIN); bdry_out_s3 -> pitw_pico_bdry_out_s3 (66 ticks -> "
        "no width record): V21-9's boundary 67.5 ticks from both sides"])],
    power="the Pico from USB; Pico GND (pin 18, LEFT row 19) <- J11 pin 1",
    pullups="none (the Pico drives the line push-pull; the chip pin is IN)",
    checks=["S1", "the 330 ohm in series on GP15"],
    notes="needs HW-SB4 ('B'). Judged by tolerance only: 1 + (2 + W x 100 ppm) / 2^s ticks (+1/16 on a BIN mean); "
          "a no-claim step passes only with NO width record on uio[3].")

SHEETS["pitw_t1_lb_ws2812_s0"] = dict(
    test="B21 V21-9 tier 1 LOOPBACK: real WS2812 / DShot / SENT frames and the chip's own outputs from GEN",
    part="none: the switchboard's generator (pe_bench_core.v GEN) plays the frames on the AA20 pad; the chip "
         "samples that pad (IN, uio[3]). Nothing on the breadboard",
    setups=[dict(_NOTHING, steps=[
        "one run per config (`bench.py run` reads the results with 'B'; every one is cycle-exact: its record must "
        "equal the config's sim_record): pitw_t1_lb_ws2812_s0, _ws2812_s2, _chipws_s0, _dshot300_s0, "
        "_dshot300_s2, _dshot150_s0, _dshot150_s3, _dshot600_s2, _chipdshot_s0, _sent_s0, _sent_s6: "
        + RUN("<config>")])],
    power="none",
    pullups="none",
    checks=["AA20 (sniffer CLK) has nothing attached: the glue drives it push-pull while the run is live"],
    notes="needs HW-SB4 (GEN + 'B'). A pass: the run prints `PIT width (...)` with the expected claim, the "
          "record == sim_record.")

SHEETS["pitw_t1_pico_dshot300_s0"] = dict(
    test="B22 V21-9 tier 1 PICO FRAMES: real DShot300 / DShot150 / SENT / WS2812 frames from PIO",
    part="the Pico 2 (fpga/bench/pico/pulse_sweep.py, DMA-fed) on GP15; one 330 ohm -- the B20 wiring",
    setups=[dict(_PICO15, steps=[
        CP("pulse_sweep"),
        "per config, start the Pico FIRST: " + EXEC("import pulse_sweep; pulse_sweep.main('<step>', 20)"),
        SECOND + RUN("<config>") + " -- within the 20 s; the Pico prints `stall 0` (stall 1: does not count)",
        "steps -> configs: dshot300 -> pitw_t1_pico_dshot300_s0 AND _dshot300_s2; dshot150 -> "
        "pitw_t1_pico_dshot150_s3; sent3us -> pitw_t1_pico_sent_s0 AND _sent_s6; ws2812 -> pitw_t1_pico_ws2812_s1"])],
    power="the Pico from USB; Pico GND (pin 18, LEFT row 19) <- J11 pin 1",
    pullups="none (the Pico drives the line push-pull; the chip pin is IN)",
    checks=["S1", "the 330 ohm in series on GP15",
            "NO ESC on this line: the dshot300 / dshot150 steps carry THROTTLE values up to 2047 (B23 uses esc_safe)"],
    notes="needs HW-SB4 ('B'). Judged by tolerance (1 + (2 + W x 100 ppm) / 2^s ticks, +1/16 on a BIN mean).")

SHEETS["pitw_t1_part_esc300_s2"] = dict(
    test="B23 V21-9 tier 1 on a REAL ESC's signal line: DShot300 / DShot150, stop + beacon frames only",
    part="one ESC (BLHeli_32 / AM32 / Bluejay, DShot) with its motor, mounted, NO PROPELLER; the Pico 2 as the "
         "flight controller (pulse_sweep.py steps esc_safe300 / esc_safe150) on GP15 through 330 ohm",
    setups=[dict(
        rows=[(25, "node S: the 330 ohm's far leg (other leg in row 21 = Pico GP15) + the ESC's signal wire + "
                   "J11 B20's jumper"),
              (26, "GND node: J11 pin 1 + the ESC's signal GND (the thin lead beside the signal) + jumper from "
                   "Pico GND")],
        wires=[("J1", 26, "GND node (the ONE shared ground)"), (0, 25, "node S: the ESC's signal")],
        extra=[("330 ohm", P(20), 25, "GP15 -> node S"), ("jumper", P(18), 26, "Pico GND to the GND node")],
        probes=[(0, 25), ("GND", 26)],
        dsview=None,
        steps=[CP("pulse_sweep"),
               "board on, Pico on, start the step: " + EXEC("import pulse_sweep; pulse_sweep.main('esc_safe300', 60)"),
               "THEN power the ESC (it must see zero-throttle frames at power-up to arm): power-up tones, the arming "
               "tone, then beeps on the BEACON1 frames",
               SECOND + RUN("pitw_t1_part_esc300_s2") + " -- within the 60 s",
               "after the run: unplug the ESC's supply FIRST, then stop the Pico",
               "the same for esc_safe150 -> pitw_t1_part_esc150_s3 (BIN 150 / 300)"])],
    power="the ESC + motor from THEIR OWN supply (current-limited to ~1 A), its leads to the ESC's power pads "
          "ONLY, never to the breadboard. The Pico from USB",
    pullups="none (the Pico drives push-pull through 330 ohm)",
    checks=["S1", "no propeller", "the ESC's supply current-limited", "the BEC / 5 V lead (red) insulated, in no row",
            "the signal pair's ground is the thin lead beside the signal, not the power ground",
            "S3 FIRST, the ESC powered alone, its signal on row 25, the 330 ohm and J11 B20's jumper OUT: row 25 "
            "with " + VC_PULLED + " -- over 3.6 V = STOP. " + VCHECK],
    notes="needs HW-SB4 ('B'). The frames are DShot commands 0 (MOTOR_STOP) and 1 (BEACON1): NO THROTTLE VALUE IS "
          "EVER SENT. The arming tone + beeps go in the run's note.")

SHEETS["pitw_t1_part_ws2812_dout_s1"] = dict(
    test="B24 V21-9 tier 1 on a REAL WS2812B: LED 1's own re-timed DOUT",
    part="a short WS2812B strip (>= 2 LEDs; leads VDD, DIN, GND, and a lead SOLDERED to the pad between LED 1 and "
         "LED 2 = DOUT 1), the Pico 2 driving its DIN (step ws2812), a 1N4001 (any silicon diode), 1 kohm + 2.2 kohm",
    setups=[dict(
        rows=[(25, "DIN node: the 330 ohm's far leg (other leg in row 21 = Pico GP15) + the strip's DIN"),
              (27, "VBUS node: jumper from Pico VBUS + the diode's PLAIN end (anode)"),
              (30, "strip VDD node (~4.3 V): the diode's BANDED end (cathode) + the strip's VDD"),
              (32, "GND node: J11 pin 1 + the strip's GND + jumper from Pico GND + the 2.2 kohm's bottom"),
              (34, "the DOUT 1 lead + the 1 kohm's top"),
              (37, "the divider's middle: 1 kohm + 2.2 kohm + J11 B20's jumper")],
        wires=[("J1", 32, "GND node"), (0, 37, "the divider's middle (DOUT 1 scaled to 2.96 V)")],
        extra=[("330 ohm", P(20), 25, "GP15 -> DIN"), ("jumper", P(40), 27, "Pico VBUS (USB 5 V)"),
               ("diode", 27, 30, "band toward row 30: VDD ~4.3 V, so the Pico's 3.3 V DIN clears 0.7 VDD = 3.0 V"),
               ("jumper", P(18), 32, "Pico GND"), ("1 kohm", 34, 37, "divider top"),
               ("2.2 kohm", 37, 32, "divider bottom: 2.2 / 3.2 x 4.3 = 2.96 V")],
        probes=[(0, 37), ("GND", 32)],
        dsview=None,
        steps=[CP("pulse_sweep"),
               "start the Pico FIRST: " + EXEC("import pulse_sweep; pulse_sweep.main('ws2812', 20)")
               + " -- LED 1 lights 0x10E040 and forwards LEDs 2-3's 48 bits",
               SECOND + RUN("pitw_t1_part_ws2812_dout_s1") + " -- within the 20 s"])],
    power="strip VDD from the Pico's VBUS (pin 40, RIGHT row 2) THROUGH the diode (row 27 -> row 30); strip GND on row 32",
    pullups="none; DOUT swings to VDD (~4.3 V): ONLY through the divider (rows 34-37-32) to the pad",
    checks=["S1", "the diode's band toward row 30 (the strip)",
            "S3 FIRST, J11 B20's jumper OFF: row 30 (strip VDD) with " + VC_DRIVEN + ": ~4.3 V; over 5.2 V = STOP "
            "(the divider's top would pass 3.6 V); then, the step running, row 37 must read <= 3.6 V. " + VCHECK],
    notes="needs HW-SB4 ('B'). The claim is BIN or MANCHESTER: the run records which, and judges the widths "
          "against the WS2812B tables (T0H 0.22-0.55, T1H 0.58-1.0 us).")

SHEETS["pitw_t1_part_tle4998_s6"] = dict(
    test="B25 V21-9 tier 1 on a REAL SENT sensor: TLE4998S3 (its own SENT output, tick 3 us +- its oscillator)",
    part="an Infineon TLE4998S3 (3-pin SSO; PIN TABLE FROM ITS DATASHEET BEFORE POWER: the desk assumption is "
         "1 VDD, 2 GND, 3 OUT -- UNVERIFIED) in rows 25-27, a 4.7 kohm pull-up, a 100 nF, a magnet",
    setups=[dict(
        rows=[(25, "sensor pin 1 VDD (5 V) + jumper from Pico VBUS + the 100 nF"),
              (26, "sensor pin 2 GND + J11 pin 1 + jumper from Pico GND + the 100 nF"),
              (27, "sensor pin 3 OUT (open drain) + the 4.7 kohm + J11 B20's jumper"),
              (29, "3V3 node: J11 pin 2 + the 4.7 kohm's top")],
        wires=[("J1", 26, "sensor GND"), ("J2", 29, "the pull-up's 3V3 (the BOARD's)"), (0, 27, "sensor OUT")],
        extra=[("jumper", P(40), 25, "Pico VBUS = the sensor's 5 V"), ("100 nF", 25, 26, "at the sensor"),
               ("jumper", P(18), 26, "Pico GND"),
               ("4.7 kohm", 27, 29, "OUT pull-up to J11 3V3 (never to 5 V): 2.24 V worst case against the pad's "
                                    "pull-down")],
        probes=[(0, 27), ("GND", 26)],
        dsview=None,
        steps=["no Pico step plays (pulse_sweep stopped; GP15 not wired); the Pico gives VBUS and the S3 check only",
               RUN("pitw_t1_part_tle4998_s6", "_still") + " with the magnet still, then "
               + RUN("pitw_t1_part_tle4998_s6", "_moving") + " with it moving (the claim must hold on both)"])],
    power="sensor VDD 5 V from the Pico's VBUS (pin 40, RIGHT row 2) on row 25, 100 nF to GND at the sensor",
    pullups="4.7 kohm from OUT (row 27) to J11 pin 2 (row 29): the open drain pulled to the BOARD's 3.3 V",
    checks=["S1", "the pin table from the datasheet", "the pull-up to row 29 (J11 3V3), NOT to row 25 (5 V)",
            "S3 FIRST, J11 B20's jumper OFF, the sensor powered: row 27 with " + VC_PULLED + ": idle ~3.3 V, "
            "never over 3.6 V. " + VCHECK],
    notes="needs HW-SB4 ('B'). Judged: VAL V2 with Wmin / Wmax / Tmin inside the SENT ranges for a 3 us +- 20 % tick.")


SHEETS["pitw_t1_part_sk6812_dout_s1"] = dict(
    test="B24 on the SKC6812 stick (12-16): the chip sniffs the stick's OWN re-timed output -- LED 8's DOUT, out of "
         "the stick's DOUT-end header",
    part="the B26 board as it stands (the Pico on GP15 through 330 ohm, the shifter, the stick on its DIN-end header) "
         "+ a header soldered on the stick's DOUT end (GND, DOUT, 5VDC, GND: only DOUT is used) + two 330 ohm + one "
         "1 kohm for the divider (5 V x 1000 / 1660 = 3.0 V into the pad). NO diode: the shifter drives DIN at 5 V",
    setups=[
        dict(title="SETUP 1, THE STAND-IN (NO wiring change from B26): the Pico plays LED 8's DOUT at SK6812 typical "
                   "timing straight into J11 B20 -- the chip's sniff and the SK6812 judge on a known wire, no stick",
             rows=[(25, "the Pico's wire: the 330 ohm's far leg (its other leg in row 21 = Pico GP15) + J11 B20's jumper "
                        "+ DSLogic probe 0"),
                   (33, "GND node: J11 pin 1 + the jumper from Pico GND (pin 18) (the B26 board's)")],
             wires=[("J1", 33, "GND node"), (0, 25, "330 ohm -> Pico GP15")],
             extra=[("330 ohm", P(20), 25, "GP15's series resistor (B22's)"),
                    ("jumper", P(18), 33, "Pico GND (pin 18) to the GND node")],
             probes=[(0, 25), ("GND", P(18))],
             dsview="none needed (the judge is the chip's store)",
             steps=[CP("pulse_sweep"),
                    "start the Pico FIRST: " + EXEC("import pulse_sweep; pulse_sweep.main('sk6812_fwd', 60)"),
                    SECOND + RUN("pitw_t1_pico_sk6812_s1") + " -- within the 60 s"]),
        dict(title="SETUP 2, THE STICK: the Pico drives the stick through the shifter; the stick's DOUT comes back "
                   "through the divider into J11 B20",
             rows=[(25, "the Pico's wire: the 330 ohm's far leg (row 21 = Pico GP15) + the jumper to row 36 (J11 B20's "
                        "jumper OUT of this row)"),
                   (30, "3V3 node: J11 pin 2 + the shifter's LV"),
                   (33, "GND node: J11 pin 1 + the shifter's GND (top) + the shifter's GND (bottom) + the stick's GND "
                        "(DIN end) + jumper from Pico GND + the jumper to row 54"),
                   (36, "LV data: the jumper from row 25 + the shifter's LV1 + DSLogic probe 0 (J11 A20's jumper OUT "
                        "of this row and OFF the board)"),
                   (39, "5 V node: jumper from Pico VBUS + the shifter's HV + the stick's 5VDC (DIN end) + the 1 kohm's top"),
                   (42, "HV data: the shifter's HV1 + the stick's DIN + the 1 kohm's bottom"),
                   (45, "the stick's DOUT (DOUT-end header, M-F lead) + the first 330 ohm"),
                   (48, "the first 330 ohm's other leg + the second 330 ohm"),
                   (51, "the divider's middle: the second 330 ohm's other leg + the divider's 1 kohm + J11 B20's jumper "
                        "+ DSLogic probe 1"),
                   (54, "GND for the divider: the 1 kohm's other leg + the jumper from Pico GND pin 13 "
                        "(LEFT row 14; row 33 was full on the bench 12-16)")],
             wires=[("J1", 33, "GND node"), ("J2", 30, "shifter LV (the BOARD's 3V3)"),
                    (0, 51, "the divider's middle: the stick's DOUT at 3.0 V")],
             extra=[("330 ohm", P(20), 25, "GP15's series resistor (in place)"),
                    ("jumper", 25, 36, "the Pico's wire to the shifter's LV1"),
                    ("jumper", P(18), 33, "Pico GND (pin 18) to the GND node"),
                    ("jumper", P(40), 39, "the Pico's VBUS = USB 5 V (in place)"),
                    ("1 kohm", 42, 39, "the HV pull-up (in place, B14's speed fix)"),
                    ("330 ohm", 45, 48, "divider top, first half"),
                    ("330 ohm", 48, 51, "divider top, second half (660 ohm in all)"),
                    ("1 kohm", 51, 54, "divider bottom: 5 V x 1000 / 1660 = 3.0 V"),
                    ("jumper", P(13), 54, "Pico GND (pin 13) to the divider's bottom (as built 12-16)")],
             probes=[(0, 36), (1, 51), ("GND", P(18))],
             probes_witness="the witness capture is judged by hand, not capture_judge: probe 0 = the Pico's "
                            "LV wire (row 36), probe 1 = the divider's middle (row 51), as captured 12-16",
             dsview="WITNESS ONLY (no capture judge): THRESHOLD 1.5 V, 100 MHz, 1M samples, trigger probe 1 RISING; "
                    "probe 0 = what the stick is told, probe 1 = what LED 8 sends on",
             steps=[CP("pulse_sweep"),
                    "start the Pico FIRST: " + EXEC("import pulse_sweep; pulse_sweep.main('stick_dout', 60)")
                    + " -- the stick lights 8 x dim white (0x080808): it took its 192 bits",
                    "DSView: the settings above, START",
                    SECOND + RUN("pitw_t1_part_sk6812_dout_s1") + " -- within the 60 s"])],
    power="the stick and the shifter's HV from the Pico's VBUS (pin 40, RIGHT row 2: USB 5 V) on row 39 (B26's); the "
          "shifter's LV from J11 3V3 (row 30); ONE ground (row 33 + row 54 via Pico GND pin 13). The stick's DOUT-end 5VDC and GND: in no row",
    pullups="the shifter's own 10k + 1 kohm on HV1 (B14's). DOUT is push-pull 0..5 V: ONLY through the divider "
            "(rows 45-48-51-54) to the pad",
    checks=["S1: the Pico's 3V3 (pin 36) in no row; VBUS (5 V) only on row 39",
            "SETUP 2: J11 A20's jumper OFF the board (the chip drives nothing); J11 B20's jumper only on row 51",
            "SETUP 2, BEFORE J11 B20 goes on row 51: the Pico running, row 51 to GND on the meter (knob stop 1, V DC): "
            "under 3.3 V average (DOUT idles low: expect well under 1 V); over 3.6 V = STOP",
            "the DSLogic never on rows 39, 42 or 45 (5 V lines)"],
    notes="needs HW-SB5 (V21-9). The claim (tier1.py): BIN in the SK6812 tables (T0H 0.15-0.45, T1H 0.45-0.75 us) or "
          "the WS2812B's, or MANCHESTER; the run records which. The stand-in (setup 1) is the sim's arm "
          "(pitw_t1_pico_sk6812_s1), pinned at NRZ_ASYNC: its exact 300 ns grid keeps v2's own class (the board "
          "gave VAL, 12-16), so a stand-in FAIL here is the known v2 limit; the stick's own timing is bench only. pitw_t1_part_ws2812_dout_s1 (a WS2812B "
          "strip, the pad after LED 1, the diode) is unchanged.")


SHEETS["loop_ws2812"] = dict(
    test="B26 THE FULL LOOP on one wire, WS2812: the Pico sends, the chip sniffs, the host builds, the chip speaks, "
         "the stick shows (filmed)",
    part="the Pico 2 (pulse_sweep.py step b26) on GP15 through 330 ohm -- B22's wiring -- AND, at the same time, the "
         "Adafruit 1426 NeoPixel Stick 8, SKC6812 LEDs (marked P1426F; its DIN-end header, soldered 12-15: GND, DIN, 5VDC, "
         "GND -- one GND lead is enough) behind a BSS138-type level shifter (LV, LV1, GND, HV, HV1) "
         "-- B14's, rows 30-42, 3 apart (re-laid 12-16) -- the stick and the shifter OFF the breadboard on M-F jumpers / leads, "
         "5 V from the Pico's VBUS; plus 1 kohm (B14's HV pull-up). BOTH wires stay in place for the whole run: the "
         "camera never sees a rewire",
    setups=[dict(
        title="ONE SETUP, BOTH WIRES: the SNIFF runs read J11 B20 (the Pico), the SPEAK run drives J11 A20 (the stick)",
        also="pitw_t1_pico_b26_s1",
        rows=[(25, "the Pico's wire: the 330 ohm's far leg (its other leg in row 21 = Pico GP15) + J11 B20's jumper "
                   "+ DSLogic probe 0"),
              (30, "3V3 node: J11 pin 2 + the shifter's LV"),
              (33, "GND node: J11 pin 1 + the shifter's GND (top) + the shifter's GND (bottom) + the stick's GND + "
                   "jumper from Pico GND"),
              (36, "LV data: J11 A20's jumper + the shifter's LV1 + DSLogic probe 1"),
              (39, "5 V node: jumper from Pico VBUS + the shifter's HV + the stick's 5VDC + the 1 kohm's top"),
              (42, "HV data: the shifter's HV1 + the stick's DIN + the 1 kohm's bottom")],
        wires=[("J1", 33, "GND node (the ONE shared ground)"), ("J2", 30, "shifter LV (the BOARD's 3V3)"),
               (0, 25, "330 ohm -> Pico GP15 (the SNIFF runs: the chip listens)"),
               (1, 36, "shifter LV1 (the SPEAK run: the chip drives)")],
        extra=[("330 ohm", P(20), 25, "GP15's series resistor (B22's)"),
               ("jumper", P(18), 33, "Pico GND (pin 18) to the GND node"),
               ("jumper", P(40), 39, "the Pico's VBUS = USB 5 V for the stick and the shifter's HV (B14's)"),
               ("1 kohm", 42, 39, "the HV pull-up (NOT the shifter's 10k alone: B14's speed check, 66 ns rise)")],
        probes=[(0, 25), (1, 36), ("GND", P(18))],
        dsview="NOT the 1.5 V: THRESHOLD 1.0 V for this sheet (DSView's 1.8 V-logic setting, ~0.9 V, will do), 100 MHz, 10M samples "
               "(0.1 s), TRIGGER: probe 1 FALLING edge (the speak program's first LEVEL low after the release), "
               "pre-trigger 10 %; start it BEFORE the loop. WHY 1.0 V: while J11 A20 is OFF (every sniff run, and "
               "after the speak) the HV 1k feeds the BSS138 and LV1 idles at ~1.7 V (3.3 V - its Vth) -- at 1.5 V "
               "that is marginal (spurious edges, a false trigger); at 1.0 V it reads a clean 1, the chip's lows a "
               "clean 0",
        steps=[CP("pulse_sweep"),
               "board ON (HW-SB5 = V21-9), the stick on its leads: dark from power-up (no frame yet)",
               "start the Pico FIRST: " + EXEC("import pulse_sweep; pulse_sweep.main('b26', 600)") +
               " -- 10 minutes of the b26 frame (pixel 1 RED, 2 GREEN, 3 BLUE)",
               "DSView: the settings above, START (it waits for the trigger)",
               SECOND + "`python fpga/host/loop_ws2812.py run COM6 --prog-log <program log> --build-log <build log>` "
               "-- the banners 1 SNIFF (up to 6 tries: each one a bench run of pitw_t1_pico_b26_s1), 2 SPEC (T0H / T1H, "
               "the pixels and their colours), 3 PROGRAM (built: its image and feed sha256), 4 SPEAK; the stick lights at 4",
               "DSView triggered at 4: save it as fpga/bench/switchboard/captures/loop_ws2812_<date>.dsl",
               "`python fpga/host/loop_ws2812.py capture fpga/bench/switchboard/records/loop_ws2812_<date>/loop.json "
               "fpga/bench/switchboard/captures/loop_ws2812_<date>.dsl` -- 5 THE WIRES: PASS (the chip's frame == the "
               "Pico's, bit for bit), LOOP PASS",
               "the Pico prints `stall 0` at the end (stall 1: the run does not count)"],
        capture_line="- **Capture judge**: step 7 (`loop_ws2812.py capture`: the run's own generated config, both wires; it "
                     "writes the speak record's capture section and the loop record's verdict)")],
    power="the stick and the shifter's HV from the Pico's VBUS (pin 40, RIGHT row 2: USB 5 V) on row 39; the shifter's "
          "LV from J11 3V3 (row 30); ONE ground (row 33). The Pico from USB",
    pullups="the shifter's own 10k on LV1 / HV1, + 1 kohm from HV1 (row 42) to 5 V (row 39: B14's speed fix). With J11 "
            "A20 OFF the stick's DIN idles HIGH (~4.2 V: the 1k through the BSS138): harmless -- the speak run's first "
            "act is 300 us low (a reset), and after its latch the idle high starts no bit the stick ever finishes, so "
            "the colours hold. J11 B20 has none (the Pico drives push-pull)",
    checks=["S1: the Pico's 3V3 (pin 36) in no row; VBUS (5 V) only on row 39",
            "the 5 V never reaches a pad: J11 A20 only on row 36 (the LV side), J11 B20 only on row 25",
            "the DSLogic only on rows 25 and 36 (3.3 V lines), never on row 42 (5 V data)",
            "the 330 ohm in series on GP15", "nothing else on J11 B20 / A20"],
    notes="needs HW-SB5 (V21-9, the locked chip). THE CHAIN: the sniff (s 1, budget 2^16) gives the BIN record (T0H / T1H) and the store "
          "holds the capture; fpga/host/loop_ws2812.py builds the program from that record ALONE (the bits from the "
          "chip's own capture; ~58 % of sniffs hold a whole 3-pixel frame, so it sniffs up to 6 times, every try kept); "
          "exported by bench.py's path; the speak run loads it on the same bitstream. One folder per run: "
          "records/loop_ws2812_<date>/ (sniff_try*.json, loop_ws2812/ = the generated program, speak.json, loop.json). "
          "The tables (retimed 12-15, 6990a8e): the Pico sends T0H 333 / T1H 727 / T0L 980 / T1L 587 ns, inside EVERY "
          "table loop_ws2812 knows (WS2812B-V5, the older WS2812B, SK6812 -- the stick's family); the program stays "
          "inside the table(s) the sniff is in. No shifter at hand: B24's diode trick (the stick's 5VDC from "
          "VBUS through a 1N4001: VDD ~4.3 V, 3.3 V DIN clears 0.7 VDD) with J11 A20 -> 330 ohm -> DIN, the S3 check "
          "first. FILMING: frame the STICK (large, centre), the PICO with its USB lead, and the TERMINAL (the stage "
          "banners, a readable font); the stick must show pixel 1 RED, pixel 2 GREEN, pixel 3 BLUE -- the Pico's "
          "pattern, which the terminal's 2 SPEC lists before the stick lights; LEDs 4-8 stay dark. A wrong colour or "
          "order is a FAIL on camera, whatever the record says. Agent 2 reads the colours from the "
          "footage / a phone photo.")

# (12-25) B28 MANCHESTER TX (bench_progs.Manch10 / Manch1): NO part -- the chip's two pins straight to the
# DSLogic; the 10BASE-T pins (J11 A20 = A, sniffer CLK = B), no resistors (nothing is driven but the probes)
_MANCH_GRAB = [
    ("**3** F-M jumpers", "female end on J11 / the sniffer, male end in a breadboard row",
     "J11 pin 1 (GND), J11 pin 4 (A20 = line A) and the sniffer CLK (AA20 = line B) to their rows"),
    ("DSLogic, probe leads **0** and **1** + its GND lead", "the logic analyser on USB, DSView open",
     "THE JUDGE: the frames are decoded off these two probes (there is no part on the line)"),
]


def _manch_setup(prog, rate, depth):
    cap = "fpga/bench/switchboard/captures/%s_<date>_hwsb5.dsl" % prog
    rec = "fpga/bench/switchboard/records/%s_<date>_hwsb5.json" % prog
    return dict(
        fmt="from_to",
        rows=[(26, "line A: J11 A20's jumper + DSLogic probe 0"),
              (32, "line B: the sniffer CLK's jumper + DSLogic probe 1"),
              (38, "GND: J11 pin 1's jumper + the DSLogic's GND lead")],
        wires=[("J1", 38, "GND (the DSLogic's only)"), (1, 26, "line A (nothing but probe 0)"),
               (2, 32, "line B (nothing but probe 1)")],
        extra=[],
        probes=[(0, 26), (1, 32), ("GND", 38)],
        dslogic=["Rate **%s**, depth **%s**" % (rate, depth),
                 "Trigger: **probe 0 RISING**, pre-trigger 10 %; arm it BEFORE the run (the loop runs 10 s: any "
                 "window of it holds dozens of frames)"],
        dsview="see the DSLogic block",
        steps=["DSView: the settings above, then **Start**; wait until it shows **waiting for trigger**",
               RUN(prog, "_hwsb5", opts=" --seconds 10", port="COM9") + " -- a LOOP config, 10 s; it ends "
               "`BENCH-RUN: PENDING-CAPTURE` (the chip side passed; PASS needs the capture)",
               "DSView: **save** the capture as `%s` (the .dsl only)" % cap],
        capture_line="- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py "
                     "%s fpga/bench/switchboard/progs/%s/config.json --record %s` -- it must print "
                     "`CAPTURE-JUDGE %s: ... PASS` (every whole frame D5 DE AD BE, B = NOT A) and the record's verdict "
                     "becomes PASS (or FAIL)." % (cap, prog, rec, prog))


SHEETS["manch10"] = dict(
    test="B28 Manchester (IEEE 802.3) TX at 10 Mb/s: the symbol generator's Manchester path, A / B differential, "
         "LOOPED (new, 12-25)",
    part="NO part: the chip's line A (J11 A20) and line B (the sniffer CLK, AA20) straight to the DSLogic",
    grab=_MANCH_GRAB,
    change="a CLEAR board (§8), then the 3 jumpers below. The same two board pins as B8 10BASE-T (J11 A20, the "
           "sniffer CLK) -- WITHOUT the 220 ohm resistors and the MagJack: nothing on the lines but the probes.",
    setups=[_manch_setup("manch10", "250 MHz", "1M samples (4 ms; about 90 frames)")],
    power="none (the DSLogic on USB only)",
    pullups="none",
    checks=["S4: J11 pin 1 (GND) at the board EDGE, pin 4 (A20) the inner one -- the GND jumper on pin 1"],
    notes="test/run_manch.py's image UNCHANGED at h = 3 cycles a half-bit (50 ns: 10 Mb/s, 10BASE-T's rate; "
          "12.5 samples at 250 MHz, as B8): the frame 55 55 55 55 D5 DE AD BE, LSB first, 802.3 (a 1 = low then "
          "high at mid-bit), B = NOT A every cycle, a 2,000-cycle gap (both low) between frames. Capture judge: "
          "capture_judge `manch10` (bench_progs.Manch10.decode_edges).")

SHEETS["manch1"] = dict(
    SHEETS["manch10"],
    test="B28b Manchester (IEEE 802.3) TX at 1 Mb/s, LOOPED (new, 12-25)",
    change="**NONE** from B28 `manch10` (same 3 jumpers, same probes). Only the program differs: h = 30 cycles "
           "a half-bit (500 ns).",
    setups=[_manch_setup("manch1", "100 MHz", "1M samples (10 ms; about 100 frames)")],
    notes="test/run_manch.py's image UNCHANGED at h = 30 (1 Mb/s): the same frame, pins and judge (capture_judge "
          "`manch1`); its sim arm also passes sigrok's `ook` decoder.")

# (12-25) B29 IRIG-B + 1PPS LOCKED TO THE PICO'S PPS (bench_progs.IrigB): the Pico 2 = the reference PPS on GP15
# (LEFT row 21, as pulse_sweep.py) through 330 ohm into J11 B20; the chip's three outputs to the DSLogic only
_IRIG_CAP = "fpga/bench/switchboard/captures/irig_<date>_hwsb5.dsl"
_IRIG_REC = "fpga/bench/switchboard/records/irig_<date>_hwsb5.json"
SHEETS["irig"] = dict(
    test="B29 IRIG-B (B00x, DC level shift) + 1PPS from the chip, locked ONCE to the Pico's PPS (new, 12-25)",
    part="the Pico 2 (fpga/bench/pico/pps_source.py: a free-running 1 PPS, 100 ms high, on GP15 = Pico pin 20, "
         "LEFT side) as the reference -- a GPS receiver's PPS stood in for; one 330 ohm; the chip's IRIG-B, 1PPS "
         "and unit-marker lines to the DSLogic only",
    grab=[("Pico 2 on the breadboard (rows 2-21, pin 1 in row 2) + its USB lead", "the reference PPS (COM4)",
           "pps_source.py drives GP15 (pin 20, LEFT row 21)"),
          ("**1** x 330 ohm resistor", "read by the meter: **330 ohm**", "the reference's series resistor, LEFT row 21 "
           "(Pico GP15) to row 26"),
          ("**5** F-M jumpers", "female end on J11 / the sniffer, male end in a breadboard row",
           "J11 pin 1 (GND), J11 pin 3 (B20), J11 pin 4 (A20), the sniffer CLK (AA20), the sniffer DAT0 (AB18)"),
          ("DSLogic, probe leads **0-3** + its GND lead", "the logic analyser on USB, DSView open",
           "THE JUDGE: the frames, the 1PPS and the lock are decoded off these four probes")],
    change="a CLEAR board (§8), then the table below. Nothing but the probes on J11 A20, the sniffer CLK and the "
           "sniffer DAT0 (the chip drives them; DAT0 is the glue's pacing pin: no load on it).",
    setups=[dict(
        fmt="from_to",
        rows=[(26, "the reference: the 330 ohm's far leg (its other leg in LEFT row 21 = Pico GP15) + J11 B20's "
                   "jumper + DSLogic probe 0"),
              (31, "IRIG-B out: J11 A20's jumper + DSLogic probe 1"),
              (36, "1PPS out: the sniffer CLK's jumper + DSLogic probe 2"),
              (41, "the unit marker (1 ms, the feed's pacing pin): the sniffer DAT0's jumper + DSLogic probe 3")],
        wires=[("J1", P(18), "Pico GND (pin 18)"), (0, 26, "the reference PPS in (330 ohm -> Pico GP15)"),
               (1, 31, "IRIG-B (nothing but probe 1)"), (2, 36, "1PPS (nothing but probe 2)"),
               (4, 41, "the unit marker (nothing but probe 3)")],
        extra=[("330 ohm", P(20), 26, "the reference's series resistor (GP15)")],
        probes=[(0, 26), (1, 31), (2, 36), (3, 41), ("GND", P(18))],
        dslogic=["Rate **10 MHz**, depth **50M samples** (5 s; the run is <= 1 s waiting for the Pico's edge + "
                 "about 3.03 s of frames), probes 0-3",
                 "Trigger, three probes together: **probe 0 (the Pico's PPS) HIGH, probe 1 (IRIG-B) RISING, probe 3 (the "
                 "marker) HIGH**, probe 2's OFF, pre-trigger 10 %; arm it BEFORE the run (as captured 12-26: the lock's "
                 "own rise meets all three, a lone noise pulse does not)"],
        dsview="see the DSLogic block",
        steps=[CP("pps_source"),
               "start the Pico FIRST: " + EXEC("import pps_source; pps_source.main(60)")
               + " -- a rising edge every 1 s for 60 s",
               "DSView: the settings above, then **Start**; wait until it shows **waiting for trigger**",
               SECOND + RUN("irig", "_hwsb5", port="COM9") + " -- a ONCE-run of about 4 s (the chip waits at its "
               "lock for the Pico's next edge, then sends 3 seconds of frames); it ends `BENCH-RUN: PENDING-CAPTURE` "
               "(the chip side passed; PASS needs the capture). No 'S' trailer = the Pico was not running: start it, "
               "run again",
               "DSView: **save** the capture as `%s` (the .dsl only)" % _IRIG_CAP],
        capture_line="- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py "
                     "%s fpga/bench/switchboard/progs/irig/config.json --record %s` -- it must print "
                     "`CAPTURE-JUDGE irig: ... PASS` (3 frames 340 12:34:56 / :57 / :58, 3 PPS pulses, the lock "
                     "latency) and the record's verdict becomes PASS (or FAIL)." % (_IRIG_CAP, _IRIG_REC))],
    power="the Pico from USB; Pico GND (pin 18, LEFT row 19) <- J11 pin 1",
    pullups="none (the pads' pull-down holds the reference LOW until the Pico drives it, as a PPS idles)",
    checks=["S1: the Pico's 3V3 (pin 36, RIGHT row 6) in no row",
            "the 330 ohm's Pico leg in LEFT row 21 (GP15), not RIGHT row 21 (GP16)"],
    notes="bench_progs.IrigB: run_irig's engine and frame (IRIG Standard 200, B00x: a bit = 10 ms, high 2 / 5 / 8 ms "
          "= 0 / 1 / P; the 1PPS 100 ms high, 20 cycles after each frame's Pr edge), the unit 60,000 cycles exactly, "
          "locked ONCE (later Pico edges are ignored: the capture judge reports the chip's 1PPS drift against them, "
          "board vs Pico crystal, ppm). The feed is EDGE-PACED on the chip's own 1 ms marker (sniffer DAT0): the "
          "glue's 24-bit offsets (279.6 ms) cannot hold 3 s time-paced, and the lock comes whenever the Pico's "
          "edge does. 757 feed entries + the mark.")


# (12-25) B9c UART RECEIVE AT 230,400: B9's two rows, a 330 ohm (on hand) in place of the 1 kohm; the Pico at
# baud=230400, gap=50 (bench_progs.UartRx230: the PC link at 115,200 needs >= 32 idle bits a frame at +3 %)
_U230 = "uart_sender.main(err_pct=%d, seconds=30, mode='%s', gap=50, baud=230400)"
_U230_SETUP = dict(
    port="COM9",
    rows=[(25, "jumper from Pico GP0 (row 2) + the 330 ohm's Pico-side leg"),
          (28, "the 330 ohm's board-side leg + J11 B20's jumper")],
    wires=[("J1", P(3), "Pico GND (pin 3)"), (0, 28, "330 ohm -> Pico GP0 (the Pico's UART TX)")],
    extra=[("jumper", P(1), 25, "Pico GP0 down to the part rows"),
           ("330 ohm", 25, 28, "series resistor (limits a wiring mistake)")],
    probes=[(0, 28), ("GND", P(3))],
    dsview="10 MHz, 5M samples (0.5 s >= the 279.6 ms run; 43 samples a bit at 230,400)",
    steps=[CP("uart_sender") + " -- the 12-25 copy (it takes baud=)",
           "start the Pico FIRST: " + EXEC("import uart_sender; " + _U230 % (0, "ok")) + " -- it prints "
           "`UART-SENDER mode ok: nominal 230400, gap 50: ... achieved ... baud`; it sends for 30 s",
           "DSView: arm the capture (the settings above)",
           SECOND + RUN("uartrx230", "_hwsb5_0pct", " --peer err_pct=0,mode=ok,gap=50,baud=230400", port="COM9")
           + " -- within the 30 s (--peer: the Pico's asked settings, recorded for the capture judge); it ends "
           "`BENCH-RUN: PASS` (part judge uart_rx230: ~1075 frames, 0 framing errors)",
           "steps 2-4 again for +3 % and -3 %, one record each, the Pico's err_pct AND the run's --peer err_pct the "
           "same: err_pct=3 -> record tag _hwsb5_p3, --peer err_pct=3,mode=ok,gap=50,baud=230400; err_pct=-3 -> "
           "record tag _hwsb5_m3, --peer err_pct=-3,mode=ok,gap=50,baud=230400"],
    faults=[dict(name="badstop", tag="_hwsb5_badstop", peer="err_pct=0,mode=badstop,gap=50,baud=230400",
                 pico="import uart_sender; " + _U230 % (0, "badstop"),
                 expect="every 50th frame has stop = 0: framing errors the judge must count (about 21)"),
            dict(name="break", tag="_hwsb5_break", peer="err_pct=0,mode=break,gap=50,baud=230400",
                 pico="import uart_sender; " + _U230 % (0, "break"),
                 expect="a BREAK inserted before every 50th frame (that frame still follows)")])
SHEETS["uartrx230"] = dict(
    test="B9c UART receive at 230,400 baud from the Pico, 0 / +-3 % (12-25)",
    part="the Pico 2 (fpga/bench/pico/uart_sender.py baud=230400, gap=50: PIO UART); one 330 ohm",
    setups=[_U230_SETUP],
    power="the Pico from USB; Pico GND (pin 3, LEFT row 4) <- J11 pin 1",
    pullups="none (the Pico drives the line push-pull; the chip pin is IN)",
    checks=["S1"],
    notes="B9's program (test/uart_rx.py) built at T = 260 cycles a bit (230,400 at 60 MHz). The chip pushes two "
          "PC bytes a frame and the PC link is 115,200: the gap MUST stay 50 (>= 32 is the limit at +3 %; see "
          "bench_progs.UartRx230). B9's wiring with its 1 kohm works the same if it is still in place. Simulated "
          "12-25: fpga/sim/run_bench_core.py --arm uartrx230_0 / _p3 / _m3 / _badstop and the must-fire uartrx230_p7.")


# (12-25) B30 PS/2 DEVICE -> HOST: the Pico 2 as the keyboard (fpga/bench/pico/ps2_device.py), open-drain on two
# lines, a 4.7k pull-up on each to the BOARD's 3V3 (J11 pin 2), a 330 ohm in each Pico line; the chip only reads
_PS2_CAP = "fpga/bench/switchboard/captures/ps2_<date>_hwsb5.dsl"
_PS2_REC = "fpga/bench/switchboard/records/ps2_<date>_hwsb5.json"
SHEETS["ps2"] = dict(
    test="B30 PS/2 device to host (12-25): the chip as the HOST reads a keyboard's frames, the Pico 2 is the keyboard",
    part="the Pico 2 (fpga/bench/pico/ps2_device.py: PIO, open-drain, 12.5 kHz); two 330 ohm, two 4.7 kohm",
    grab=[("the Pico 2", "on the breadboard, pin 1 (GP0) in row 2, USB to the PC (COM4)",
           "the PS/2 DEVICE: it sends the keyboard frames"),
          ("**2** x 330 ohm resistor", "read by the meter: **330 ohm** (0.33 kohm)",
           "one in each Pico line (limits the current if a wire is ever wrong)"),
          ("**2** x 4.7 kohm resistor", "read by the meter: **4.7 kohm**",
           "the open-drain PULL-UPS, CLK and DATA to the BOARD's 3V3"),
          ("**4** F-M jumpers", "female end on J11, male end in a breadboard row",
           "J11 pins 1-4: GND to the Pico's row 4, 3V3 to row 29, B20 to row 28, A20 to row 30"),
          ("**2** M-M jumpers", "male both ends", "Pico GP2 (row 5) to row 25, Pico GP3 (row 6) to row 33"),
          ("DSLogic, probe leads **0-1** + its GND lead", "the logic analyser on USB, DSView open",
           "the wire: the clock rate, every DATA change inside CLK high, the frames")],
    change="**Start from a clear board** (all jumpers off, §8). Nothing else on rows 25-33.",
    setups=[dict(
        fmt="from_to", port="COM9", intro="**Every wire, in J11 order, then every jumper and resistor by row**:",
        rows=[(25, "jumper from Pico GP2 (CLK) + the first 330 ohm's Pico leg"),
              (28, "the CLK NODE: the first 330 ohm's other leg + the first 4.7 kohm's leg + J11 B20's jumper"),
              (29, "the 3V3 NODE: J11 pin 2's jumper + the two 4.7 kohm's other legs"),
              (30, "the DATA NODE: the second 330 ohm's other leg + the second 4.7 kohm's leg + J11 A20's jumper"),
              (33, "jumper from Pico GP3 (DATA) + the second 330 ohm's Pico leg")],
        wires=[("J1", P(3), "Pico GND (pin 3)"), ("J2", 29, "the two pull-ups' 3V3"),
               (0, 28, "CLK (the Pico's GP2 through 330 ohm)"), (1, 30, "DATA (the Pico's GP3 through 330 ohm)")],
        extra=[("jumper", P(4), 25, "Pico GP2 = PS/2 CLK"), ("330 ohm", 25, 28, "CLK series"),
               ("4.7 kohm", 28, 29, "CLK pull-up to the BOARD's 3V3 (never the Pico's: S1)"),
               ("jumper", P(5), 33, "Pico GP3 = PS/2 DATA"), ("330 ohm", 33, 30, "DATA series"),
               ("4.7 kohm", 30, 29, "DATA pull-up to the BOARD's 3V3")],
        probes=[(0, 28), (1, 30), ("GND", P(3))],
        dsview="see the DSLogic block",
        dslogic=["Rate **10 MHz**, depth **5M samples** (0.5 s >= the 279.6 ms run)",
                 "No trigger: **Start** it, then the run (the Pico sends for 30 s)"],
        steps=[CP("ps2_device"),
               "start the Pico FIRST: " + EXEC("import ps2_device; ps2_device.main(seconds=30)") + " -- it prints "
               "`PS2-DEVICE mode ok: CLK GP2, DATA GP3, 12500 Hz clock ...` (if it prints `*** PS2-DEVICE: CLK reads "
               "...`, a pull-up is missing or the board is off: stop and check rows 28-30)",
               "DSView: the settings above, then **Start**",
               SECOND + RUN("ps2", "_hwsb5", " --peer mode=ok", port="COM9") + " -- within the 30 s; it ends "
               "`BENCH-RUN: PASS` (part judge ps2_rx: ~218 frames, the data 1C F0 1C 5A AA in order, 5A's parity "
               "wrong every pass)",
               "DSView: **save** the capture as `%s` (the .dsl only)" % _PS2_CAP],
        faults=[dict(name="badstop", tag="_hwsb5_badstop", peer="mode=badstop",
                     pico="import ps2_device; ps2_device.main(seconds=30, mode='badstop')",
                     expect="F0 is also sent with stop 0: the judge must see exactly the F0 frames' stop 0 (about "
                            "1 frame in 5), every other stop 1")],
        capture_line="- **Capture judge**: `python fpga/host/capture_judge.py %s fpga/bench/switchboard/progs/ps2/"
                     "config.json --record %s` -- it must print `CAPTURE-JUDGE ps2: ... PASS` (12.5 kHz, CLK low / "
                     "high 40 us, DATA changes 20 us from both CLK edges, the frames by ps2_rx)." % (_PS2_CAP, _PS2_REC))],
    power="the Pico from USB; Pico GND (pin 3, LEFT row 4) <- J11 pin 1; the pull-ups from J11 pin 2 (the board's 3V3)",
    pullups="4.7 kohm from each line (rows 28, 30) to J11 3V3 (row 29): the bus pull-ups, and they beat the pads' "
            "pull-down (3.3 V x 10k / 14.7k = 2.24 V even against the strongest)",
    checks=["S1: nothing on the Pico's 3V3 (pin 36, RIGHT row 6)",
            "the Pico plugged in (USB) BEFORE the board is on: the pull-ups must not feed an unpowered Pico's pins",
            "no 5 V anywhere: the pull-ups go to J11 pin 2 (3V3) only"],
    notes="test/run_ps2.py's program, byte for byte (11 x ARM CLK falling + SHIFTIN DATA). The window opens at any "
          "phase of the Pico's stream: part_judges.ps2_rx re-slices the chip's bit stream (DATA at every CLK fall). "
          "Simulated 12-25: fpga/sim/run_bench_core.py --arm ps2 / ps2_mid and the must-fires ps2_late, ps2_nobad. "
          "ps2_device.py is desk-written, not yet run on the Pico.")


# ------------------------------------------------------------------------------------------------
def load(prog):
    with open(os.path.join(PROGS, prog, "config.json"), encoding="utf-8") as fh:
        return json.load(fh)


def _place_ok(x, part_rows, probs, what):
    if x is None or isinstance(x, str):
        return
    if isinstance(x, tuple):
        if not (x[0] == "P" and 1 <= x[1] <= 40):
            probs.append("%s: bad Pico pin %r" % (what, x))
        return
    if not ROW_MIN <= x <= ROW_MAX:
        probs.append("%s: row %d outside %d..%d" % (what, x, ROW_MIN, ROW_MAX))
    elif x not in part_rows:
        probs.append("%s: row %d is not in the row map" % (what, x))


def check_setup(prog, cfg, s):
    """the sheet's rules -> problems"""
    probs = []
    routed = [i for i, (m, _p) in enumerate(cfg["table"]) if m != "OFF"]
    rows = [r for r, _w in s["rows"]]
    for r in rows:
        if not ROW_MIN <= r <= ROW_PART_MAX:
            probs.append("row map: row %d outside the part rows %d..%d" % (r, ROW_MIN, ROW_PART_MAX))
    dup = sorted({r for r in rows if rows.count(r) > 1})
    if dup:
        probs.append("row map: rows %s given twice (one part per row)" % dup)
    rset = set(rows)
    ends = [e for e, _x, _w in s["wires"]]
    for e in set(ends):
        if ends.count(e) > 1:
            probs.append("board end %r wired twice" % (e,))
    pins = [e for e in ends if isinstance(e, int)]
    for i in routed:
        if i not in pins:
            probs.append("board pin %d (%s) is routed but has no wire" % (i, BOARD[i]))
    for i in pins:
        if i not in routed:
            probs.append("board pin %d (%s) is wired but the config does not route it" % (i, BOARD[i]))
    place = {}
    for e, x, _w in s["wires"]:
        _place_ok(x, rset, probs, "wire from %s" % (J11_POWER.get(e) or BOARD[e]))
        place[e] = x
    for _k, a, b, _why in s.get("extra", []):
        _place_ok(a, rset, probs, "extra %s" % _k)
        _place_ok(b, rset, probs, "extra %s" % _k)
    pm = s.get("probe_map")                  # (12-23) the program's own map (capture_judge.PROBE_MAPS)
    for k, x in s.get("probes", []):
        _place_ok(x, rset, probs, "DSLogic probe %s" % k)
        if pm is not None:
            if isinstance(k, int) and place.get(pm.get(k), "?") != x:
                probs.append("DSLogic probe %d not on board pin %s's row (the program's probe map)" % (k, pm.get(k)))
            continue
        if (isinstance(k, int) and k < len(routed) and place.get(routed[k], "?") != x
                and not s.get("probes_witness")):     # (12-17) a hand-judged witness: its own map
            probs.append("DSLogic probe %d not on board pin %d's row (capture_judge's default map: probe k = "
                         "the k-th routed pin)" % (k, routed[k]))
    return probs


def _table(prog, cfg, s):
    out = ["| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |", "|---|---|---|---|---|"]
    tab = cfg["table"]
    for n, (e, x, what) in enumerate(sorted(s["wires"], key=lambda w: ORDER.index(w[0]))):
        if isinstance(e, int):
            m, p = tab[e]
            chip = "%s, %s" % (("uio[%d]" % p) if p < 8 else ("uo_out[%d]" % (p - 8)), MODES[m])
            end = BOARD[e]
        else:
            chip, end = "-", J11_POWER[e]
        out.append("| %d | %s | %s | %s | %s |" % (n + 1, end, where(x), what, chip))
    return out


def _row_label(s, x):
    """a place, with what the row map puts in that row"""
    rm = dict(s["rows"])
    return "%s (%s)" % (where(x), rm[x]) if isinstance(x, int) and x in rm else where(x)


def _table_from_to(prog, cfg, s):
    """(12-22, the 10/10 sheet format) ONE numbered table, # | From | To | Using: every wire in J11 order,
    then every resistor / jumper by row. Numbers and printed labels only (Nathan reads no colours)."""
    out = ["| # | From | To | Using |", "|---|---|---|---|"]
    tab = cfg["table"]
    n = 0
    for e, x, what in sorted(s["wires"], key=lambda w: ORDER.index(w[0])):
        n += 1
        if isinstance(e, int):
            m, p = tab[e]
            frm = "%s = board pin %d: chip %s, %s" % (BOARD[e], e, ("uio[%d]" % p) if p < 8 else ("uo_out[%d]" % (p - 8)),
                                                     MODES[m])
        else:
            frm = J11_POWER[e]
        n_to = _row_label(s, x)
        out.append("| %d | %s | %s, part pin **%s** | %s |" % (n, frm, n_to, what, s.get("using", "F-M jumper")))
    for kind, a, b2, why in s.get("extra", []):
        n += 1
        out.append("| %d | %s | %s | **%s**%s |" % (n, _row_label(s, a), _row_label(s, b2),
                                                    kind + (" resistor" if "ohm" in kind else ""),
                                                    (" (%s)" % why) if why else ""))
    return out


def _dslogic_block(s):
    """(12-22) the DSLogic block: one row a probe (probe, row, line), then threshold / rate / depth / trigger"""
    out = ["**DSLogic** (threshold **1.5 V**):", "", "| Probe | Breadboard | Line |", "|---|---|---|"]
    rm = dict(s["rows"])
    for k, x in s["probes"]:
        out.append("| %s | %s | %s |" % (("probe %d" % k) if isinstance(k, int) else k, where(x),
                                        rm.get(x, "") if isinstance(x, int) else ""))
    out.append("")
    out += ["- %s" % t for t in s["dslogic"]]
    return out


def sheet(prog):
    cfg, sh = load(prog), SHEETS[prog]
    out = ["### %s -- `%s`" % (sh["test"], prog), "", "Part: %s." % sh["part"], ""]
    if sh.get("grab"):
        # (12-22) the 10/10 format: WHAT YOU GRAB first, then the wiring change, then the from/to table
        out += ["**What you grab**:", "", "| # | What you grab | What it is | Why |", "|---|---|---|---|"]
        out += ["| %d | %s | %s | %s |" % ((i + 1,) + tuple(g)) for i, g in enumerate(sh["grab"])]
        out.append("")
    if sh.get("change"):
        out += ["**Wiring change**: %s" % sh["change"], ""]
    probs = []
    for k, s in enumerate(sh["setups"]):
        sprog = s.get("prog", prog)
        scfg = cfg
        if sprog != prog and os.path.isfile(os.path.join(PROGS, sprog, "config.json")):
            scfg = load(sprog)
        if s.get("also"):
            # (B26, 12-15) ONE setup for TWO configs run back to back (the sniff's and the speak's): every
            # board pin either routes; a pin both route is a conflict
            acfg = load(s["also"])
            both = [i for i, (x, y) in enumerate(zip(scfg["table"], acfg["table"])) if x[0] != "OFF" and y[0] != "OFF"]
            if both:
                probs.append("%s: board pin(s) %s routed by both %s and %s" % (prog, both, sprog, s["also"]))
            scfg = dict(scfg, table=[x if x[0] != "OFF" else y for x, y in zip(scfg["table"], acfg["table"])])
        probs += ["%s%s: %s" % (prog, "" if k == 0 else " setup %d" % (k + 1), p) for p in check_setup(prog, scfg, s)]
        if s.get("title"):
            out += ["**Setup %d -- %s.**" % (k + 1, s["title"]), ""]
        if s["rows"]:
            out += ["| Row | What goes in it |", "|---|---|"]
            out += ["| %d | %s |" % (r, w) for r, w in sorted(s["rows"])]
            out.append("")
        if s.get("fmt") == "from_to":
            out += [s.get("intro") or "**Start from a clear board** (or leave the B1 rows as they are: this table IS them):", ""]
            out += _table_from_to(sprog, scfg, s)
            out.append("")
            out += _dslogic_block(s)
            out.append("")
        else:
            out += _table(sprog, scfg, s)
            out.append("")
        if s.get("extra") and s.get("fmt") != "from_to":
            out.append("- **Plus, on the breadboard**:")
            for kind, a, b, why in s["extra"]:
                out.append("  - %s: %s -> %s%s" % (kind, where(a), where(b), ("  (%s)" % why) if why else ""))
        if s.get("probes") and s.get("fmt") != "from_to":
            pr = ", ".join("%s -> %s" % (("probe %d" % k2) if isinstance(k2, int) else k2, where(x))
                           for k2, x in s["probes"])
            out.append("- **DSLogic** (threshold 1.5 V%s): %s." % (("; " + s["dsview"]) if s.get("dsview") else
                                                                  "; optional", pr))
        steps = s.get("steps") or ([] if not s.get("dsview") else ["DSView: arm the capture"]) + [RUN(sprog)]
        out.append("- **Run, in this order**:")
        out += ["  %d. %s" % (i + 1, t) for i, t in enumerate(steps)]
        for f in s.get("faults", []):
            opts = (" --fault %s" % f["name"]) if f["name"] else ""
            opts += (" --peer %s" % f["peer"]) if f.get("peer") else ""     # (12-17) the Pico's asked settings
            out.append("- **Fault run `%s`**: the Pico: %s; then %s%s. Expect: %s."
                       % (f["name"] or f["tag"].lstrip("_"), EXEC(f["pico"]), SECOND,
                          RUN(sprog, f["tag"], opts, port=f.get("port", s.get("port", "COM6"))),   # (12-25) a fault's own port, else the setup's
                          f["expect"]))
        if s.get("dsview"):
            out.append(s.get("capture_line") or "- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> "
                       "fpga/bench/switchboard/progs/%s/config.json --record <that record>`." % sprog)
        out.append("")
    out += ["- **Power**: %s." % sh["power"], "- **Pull-ups**: %s." % sh["pullups"]]
    out += ["- **Before power**: %s." % x for x in sh.get("checks", [])]
    out += ["- **Safety**: %s" % x for x in SAFETY]
    if sh.get("notes"):
        out.append("- **Notes**: %s" % sh["notes"])
    return out, probs


HEADER = [
    "Every sheet is wired from a CLEAR board (§8: all jumpers off first). Per setup: the row map (what goes in "
    "each breadboard row), then ONE table in J11 order -- J11 pin 1 (GND, the board edge), 2 (3V3), 3 (B20), "
    "4 (A20), then the sniffer pins -- board pin -> breadboard row -> part pin, then every jumper and resistor "
    "by row.",
    "",
    "- **Breadboard**: rows 1-63 only. Columns a-e of a row are ONE node, f-j ANOTHER (the centre gap). Parts "
    "go in rows 23-56, one part per row; put every leg and wire of those rows in the LEFT half (a-e). Rows "
    "57-63: the VCHECK block only (rule S3).",
    "- **The Pico 2** straddles the gap in rows 2-21, pin 1 (GP0) at row 2 column c. LEFT pins 1-20 in column c, "
    "row = pin + 1, wire into hole a or b. RIGHT pins 21-40 in column h, row = 42 - pin, wire into hole i or j. "
    "So GP0 = LEFT row 2, GND (pin 3) = LEFT row 4, GND (pin 18) = LEFT row 19, GP14 = LEFT row 20, GP15 = LEFT "
    "row 21; GP16 = RIGHT row 21, GP17 = RIGHT row 20, GND (pin 23) = RIGHT row 19, VBUS = RIGHT row 2, 3V3 "
    "(pin 36) = RIGHT row 6 -- never wired to the board (S1).",
    "- **Jumper ends**: FEMALE on J11 and on the sniffer, MALE in a breadboard row. M-F jumpers to a module off "
    "the breadboard.",
    "- **The pads' pull-down**: every switchboard pad is PULLDOWN (68-330 uA at 3.3 V: as strong as 10 kohm). A "
    "weak, open-collector or internal-pull-up driver into a chip INPUT gets 4.7 kohm to J11 3V3 (2.24 V even "
    "then); B7b's TSOP needed it.",
    "- **Pico commands**: copy the script with `mpremote connect COM4 cp`, then start it with `mpremote "
    "connect COM4 exec`: the Pico goes FIRST (it waits, or sends for a set time), then `bench.py run` in a "
    "second PowerShell window inside that time.",
    "- **DSView**: threshold 1.5 V for the 3.3 V lines; the rate and depth are on each sheet (10 MHz for a "
    "protocol decode, 100 MHz for carrier / edge timing; 5M samples at 10 MHz = 0.5 s covers the 279.6 ms "
    "runs). Save the `.dsl` only (§8).",
    "- **VCHECK (rule S3)**: " + VCHECK + ". " + VC_DRIVEN + "; " + VC_PULLED + ".",
    ""]


def generate():
    lines, probs = [BEGIN, "", "## 9. Wiring sheets (generated from each config.json by "
                    "`fpga/host/wiring.py`; do not edit by hand)", ""] + HEADER, []
    for prog in sorted(SHEETS, key=lambda p: SHEETS[p]["test"]):
        if not os.path.isfile(os.path.join(PROGS, prog, "config.json")):
            probs.append("%s: no exported config" % prog)
            continue
        sl, pr = sheet(prog)
        lines += sl + [""]
        probs += pr
    lines.append(END)
    return "\n".join(lines) + "\n", probs


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true", help="fail if docs/HW_BENCH.md is stale or a sheet breaks a rule")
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
          % (block.count("\n### "), "" if not probs else " (%d problems)" % len(probs)))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
