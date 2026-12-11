# The bench: parts, wiring, docs, sessions

> ## ⛔ THE PICO 2 SITS IN BREADBOARD ROW 2, NOT ROW 1
>
> **Breadboard row = Pico pin number + 1** on the left side (pin 1 is row 2, pin 20 is row 21).
> Always give wiring as **breadboard row numbers**, never as "pin N's row".
>
> | Pico pin | Signal | Breadboard row (left side) |
> |---|---|---|
> | 18 | GND | **19** |
> | 20 | GP15 (the test tone) | **21** |
>
> Right side counts upward from the bottom: pin 21 is row 21, pin 40 is row 2 (so 3V3 = pin 36 = **row 6**).
> (Nathan, 2026-12-09: a whole evening was lost to wiring given as "pin 18's row" one row off.)

Agent 2's hardware lane (Nathan 12-07: Lean list first, then hardware). Written 2026-12-08 from Nathan's
parts list and the v1 bench record. Build commands and the timing log stay in [FPGA_BRINGUP.md](FPGA_BRINGUP.md);
this file is what is on the bench, how it is wired, and the order it is used in.

**Nothing on silicon yet.** Every hardware result so far is the FPGA prototype running the chip's RTL
(`fpga/rtl/pe_fpga_core.v`) at the chip's own 60 MHz clock.

## 1. What v1 hardware did

| Item | State | Evidence |
|---|---|---|
| 1-Wire, DS18B20 on J11 (A20) | **witnessed 2026-10-17** | `fpga/witness/onewire_hw_witness.json`, re-checked in CI by `gate_onewire_hw_witness` |
| I2C, MB85RC256V FRAM on J11 (B20 SCL, A20 SDA) | **witnessed 2026-10-17** | `fpga/witness/i2c_fram_hw_witness.json`, re-checked in CI by `gate_i2c_hw_witness` |
| UART build at 60 MHz (F2, 48f512f) | built, WNS +4.639 / WHS +0.092 | no bench witness recorded |
| USB device build (fd30263) | built, WNS +1.664 / WHS +0.078 | never run against a real USB host |
| Pico 2 SPI master | firmware written (`fpga/host/pico/pico_spi_master.py`, cc665b2) | SCK capture not done; Pico-to-board wiring not built |

Both witnesses ran on a bitstream from before the v2 store (256 bytes, no MAGIC). A v2 chip refuses that load,
so both are carried forward by re-witnessing (HW-2), not by the old captures.

## 2. Parts

| Part | Qty | Role | Chip feature it exercises | Board pins | Plan row |
|---|---|---|---|---|---|
| **Puzhi PA100T-EDU** (XC7A100T-2FGG484) | 1 | the FPGA prototype of the chip | all | - | HW-1 |
| **DSLogic U3Pro16** (DSView) | 1 | logic analyser for every witness | - | - | all |
| **Pico 2** (RP2350) | 1 | SPI master driving the chip's SPI target | SPI target (uio[4..7]) | 4 (SD slot) | HW-6 |
| **DS18B20** waterproof probe | 1 | 1-Wire slave | 1-Wire | 1 (J11) | HW-2 |
| **Adafruit #1895** (MB85RC256V FRAM, 0x50) | 1 | I2C slave | I2C master | 2 (J11) | HW-2 |
| Breadboard, 4.7 kΩ resistors | - | pull-ups, wiring | - | - | - |
| **SparkFun 13021** MagJack breakout (RJ45 + magnetics) | 1 | 10BASE-T transmit to a PC port, captured in Wireshark | symbol generator, 10BASE-T Manchester (`symgen_model.manchester`) | 2 (J11) | new: HW-8 |
| **LAN8720** Ethernet PHY module | 2 | spare (RMII needs a 50 MHz, 2-bit MAC interface; the chip runs at 60 MHz) | - | - | - |
| **USB-to-CAN module** (ACOGEDO) | 1 | the PC's node on the CAN bus: sends frames, checks the ACK | - | 0 (USB to PC) | new: HW-9 |
| **SN65HVD230** CAN transceiver | 2 | the chip's side of the CAN bus | CAN receive with ACK (`CAN_LANE`, lane 1) | 2 | new: HW-9 |
| **W25Q128** SPI NOR flash | 5 | a real SPI slave: JEDEC ID, then a data read | SPI master (uo[1..3], uio[0]) | 4 (SD slot) | new: HW-10 |
| **MAX3485** RS-485 transceiver | 5 | UART over a differential half-duplex line | UART tx/rx + a direction pin | 3 | new: HW-11 |
| **TSOP38238** IR receiver / **TSAL6200** IR LED | 10 | IR remote codes (NEC, pulse distance) | timed receive; transmit needs a 38 kHz carrier | 1-2 | new: HW-12 |
| **PCM5102** I2S DAC | 3 | audio out (the DAC makes its own master clock) | symbol generator / timed serial out | 3 | new: HW-13 |
| **INA233EVM** (TI, DigiKey 296-47050-ND) | 1 | measures the chip's power draw; also an I2C/PMBus slave | I2C master | 2 | new: HW-14 |

## 3. Board pins

The PA100T-EDU has no general GPIO header. What is free:

| Where | Pins | Bank / level | Notes |
|---|---|---|---|
| **J11** (SIP4) | 1 GND, 2 3V3, 3 **B20**, 4 **A20**. ⭐ **Pin 1 (GND) is at the board EDGE, pin 4 (A20) toward the inside** (silkscreen marks the 4 end; Nathan 12-10) | bank 16, 3.3 V, no board resistor | every v1 witness used J11 |
| **SD slot** (micro-SD breakout) | CLK **AA20**, CMD **AB21** (R80 4.7 kΩ pull-up), D0 **AB18**, D1 **AA18**, D2 **AB22**, D3 **AA21** | bank 14, 3.3 V | **MEASURED 2026-12-09, all six match sheet 10** (listen-only probe + Pico tone, recorded over UART: `fpga/bench/sd_pinmap/`). Sniffer "CD" = DAT3 (AA21). USB build already uses AB18 for the pull-up. |
| On-board USB-UART bridge | **P14** rx, **P15** tx | 3.3 V | the UART build's PC link, no external pins |
| **J12** LCD FPC40, 0.5 mm | many IO | - | unread lead: needs an FPC40 breakout and a schematic read before use |

So J11 + SD = 8 external IO. Each protocol gets its own bitstream variant and its own session, as v1 did.

## 4. Wiring per bitstream

Existing variants (`fpga/pa100t/*.xdc`):

| Variant | Pins | Peripheral wiring |
|---|---|---|
| `ow` | A20 = DQ (open drain, PULLUP) | DS18B20 VDD to 3V3, 4.7 kΩ DQ to 3V3 |
| `i2c` | B20 = SCL, A20 = SDA (open drain, PULLUP) | FRAM at 0x50; 4.7 kΩ to 3V3 on each line (in parallel with the breakout's) |
| `usb` | B20 = D+, A20 = D− (IOBUF), AB18 = pull-up (OBUFT) | USB connector to J11, 1.5 kΩ D− pull-up switched from AB18 (low speed); see comms/USB_PIN_DELTA.md |
| UART (default) | P14 / P15 | on-board bridge to the PC |

Planned variants (no xdc yet; pins proposed, set when each is built):

| Variant | Proposed pins | Peripheral wiring |
|---|---|---|
| Ethernet TX | B20 = TX+, A20 = TX− (pin B = complement of pin A) | series resistors from each pin into the MagJack's TX pair; values sized to the 10BASE-T TX level; MagJack RJ45 to a PC port |
| CAN | B20 = TXD, A20 = RXD | SN65HVD230 at 3.3 V; 120 Ω at each bus end (check which modules already fit one); USB-to-CAN on the far end |
| SPI flash | SD slot: CLK = SCLK, CMD = MOSI, D0 = MISO, D3 = CS | W25Q128 at 3.3 V; /WP and /HOLD high |
| SPI target (Pico) | SD slot: same roles, Pico GP18 SCK, GP19 MOSI, GP16 MISO, GP17 CS | common ground with the Pico |
| RS-485 | B20 = DI, A20 = RO, an SD pin = DE/RE | two MAX3485 back to back, or one to a USB-RS485 dongle |
| IR | A20 = TSOP out (receive); B20 = LED drive through a transistor (transmit) | TSOP at 3.3 V with its RC filter |
| I2S | SD slot: BCK, LRCK, DIN | PCM5102 with SCK tied low (internal PLL) |
| Power | B20 = SCL, A20 = SDA | INA233EVM in the supply line of the board being measured |

## 5. Docs and software

| Item | Have it | Where / to get |
|---|---|---|
| Puzhi schematic rev 1.0 + reference XDCs | yes | `D:\Chips_And_Stuff\fpga\vendor` |
| MB85RC256V datasheet | yes | `D:\ProtocolEmulator\refs` |
| IEEE 802.3 (10BASE-T, section 1) | yes | `D:\ProtocolEmulator\refs\8023_2015_section1.pdf`, `8023_2022_downloads.zip` |
| UM10204 (I2C) | yes | `D:\ProtocolEmulator\refs` |
| DS18B20 | to collect | Analog Devices |
| RP2350 + MicroPython .uf2 | to collect | Raspberry Pi / micropython.org |
| SparkFun 13021 schematic + the jack's datasheet | to collect | SparkFun product page |
| SN65HVD230 | to collect | TI |
| USB-to-CAN module: chip, PC driver/software | to collect | seller page (often CH340-based or gs_usb) |
| W25Q128JV | to collect | Winbond |
| MAX3485 | to collect | Analog Devices |
| TSOP38238, TSAL6200 | to collect | Vishay |
| PCM5102A | to collect | TI |
| LAN8720A | to collect | Microchip |
| INA233 + INA233EVM user guide | to collect | TI |
| Module schematics (pull-ups, terminators, pin order) | to collect | each seller page |
| DSView | installed | version to record at the first session |

## 6. Verification and validation design

**Built from the parts on hand** (Nathan 12-08: "design the hardware validation and verification with the
parts we have ... get more IF ABSOLUTELY NEEDED"). Each test has two halves:

- **Verification**: the chip does what its certificate says, measured on the wire. The DSLogic times the
  edges; each is checked against the certified bound (deadline, margin, bit time).
- **Validation**: a real device or host accepts what the chip does.
- **The record** is v1's shape: a witness JSON (capture CSV sha256, decoded events, image / feed / bitstream
  hashes) re-checked in CI by a small gate, as `gate_onewire_hw_witness` and `gate_i2c_hw_witness` do.

**The Pico 2 is the general bench peer** (Nathan 12-08: "we can use it for whatever we need"). Its PIO
blocks time to about 7 ns, so it supplies stimulus, injected faults, offsets the PC cannot make, and a second
observer.

| # | Row | Test | Chip side | Peer / observer | Verification (wire vs cert) | Validation (real device) | Faults injected |
|---|---|---|---|---|---|---|---|
| 1 | HW-5 | **Board clock accuracy** (OD-7) | divided clock on J11 | DSLogic; the Pico's clock on a second channel | ppm against the provisional figure; the board / Pico ratio is independent of the analyser's timebase | - | - |
| 2 | HW-2 | **1-Wire**, re-witness on v2 | A20 | DS18B20 + DSLogic | reset, presence and slot timing vs bounds | a real temperature read | probe unplugged: the no-presence path |
| 3 | HW-2 | **I2C**, re-witness on v2 | B20 / A20 | FRAM, then the Pico as an I2C slave | SCL / SDA timing vs UM10204 | FRAM write and read-back | Pico: NACK, clock stretching |
| 4 | HW-14 | **Power** | - | INA233EVM read over I2C (Pico or chip) | - | board power during each test | - |
| 5 | HW-15 | **UART + clock recovery** | P14 / P15 or J11 | Pico sending at 0, ±3 %, ±5 % baud | bit-exact at each offset (the `run_recv` claim, simulated only so far) | PC terminal | Pico: bad stop bit, break |
| 6 | HW-11 | **RS-485** | UART + a DE pin | two MAX3485, the Pico at the far end | DE turnaround timing | - | - |
| 7 | HW-10 | **SPI master** | SD slot | W25Q128 + DSLogic | SCK / MOSI / CS timing vs the image | JEDEC ID and a data read | - |
| 8 | HW-6 | **SPI target** (OD-11: kept) | SD slot | the Pico as master | PICO_SPI_SCK measured: unblocks the certificate's SPI-target arming check | - | Pico: SCK above the limit, a CS glitch |
| 9 | HW-9 | **CAN receive + ACK** | B20 / A20 into an SN65HVD230 | USB-CAN dongle; the Pico through the second SN65HVD230 | bit timing, ACK slot position, resync | the dongle sees our ACK | Pico: bad CRC15, a stuff error, ±1.5 % bit rate (pins 13 / 14 read back) |
| 10 | HW-3 | **USB keyboard** | B20 / A20 + AB18 | PC host + DSLogic | handshake turnaround vs the 78-cycle deadline | enumerates and types | bus reset mid-transfer |
| 11 | HW-8 | **10BASE-T Ethernet TX** | B20 / A20 into the MagJack | PC NIC + Wireshark; the Pico + a LAN8720 (RMII on PIO) as a second receiver | Manchester mid-bit timing, link-pulse period | the frame in Wireshark with a good FCS | - |
| 12 | HW-12 | **IR** | A20 in, B20 out | TSOP38238 / TSAL6200; the Pico as the remote | pulse widths vs NEC | chip's IR out → TSOP → Pico decodes it | Pico: bad repeat code |
| 13 | HW-13 | **I2S** | SD slot | PCM5102 + DSLogic I2S decode | BCK / LRCK / data alignment | a tone heard | - |
| 14 | HW-7 | **Window peer** | lane B input | the Pico drives B at set offsets | lower and upper window bounds hit exactly | - | edges just inside and just outside each bound |

HW-1 (the v2 FPGA build) comes before all of them; HW-4 (TT board clock) needs silicon.

### Decided 12-08 (Nathan)

- **OD-7**: the oscillator is measured on the DSLogic (a divided clock on J11, a long capture, periods
  counted), with the Pico's clock on a second channel as an analyser-independent cross-check. The DSLogic's
  stated timebase accuracy is recorded beside the result.
- **OD-11**: the Pico stays in the v2 bench, as the SPI-target master and the general peer.

### Parts that may need buying

- **A micro-SD breakout**, unless one is on hand (or an FPC40 breakout for J12). Tests 6, 7, 8 and 13 need
  more than J11's two pins, and the SD slot is the only other way out.
- Small parts, likely on hand: 120 Ω per CAN bus end, the Ethernet series resistors, jumper wires.

## 6b. Execution plan (Nathan 12-09)

**Decided:** (A) ONE "bench switchboard" bitstream: the glue gets a routing table, set over the board UART,
that connects any chip pin to any of the 8 confirmed board pins (J11 B20/A20 + SD AA20 AB21 AB18 AA18 AB22 AA21)
at run time, so rows 1-14 below need one build, not one per protocol. (B) Protocol programs are worked ahead
by a subagent (inventory, then validate in simulation before the bench needs them); agent 2 + Nathan do the
hardware.

| # | Test | Row | Program | Parts | State |
|---|---|---|---|---|---|
| 0 | Switchboard glue + rebuild on current RTL | HW-1 | - | - | **done 12-10**: sim gate PASSED, Vivado build (FPGA_BRINGUP HW-SB), on the board: `bench.py refusals` PASS |
| 1 | 1-Wire + I2C on v2 | HW-2 | exist | DS18B20, FRAM | on hand |
| 2 | Board clock accuracy (divided clock out) | HW-5 | none | DSLogic, Pico | on hand |
| 3 | UART + clock recovery at 0 / ±3 / ±5 % | HW-15 | exist | Pico | on hand |
| 4 | USB keyboard on a real PC | HW-3 | exist (check POS-4) | USB breakout, 1.5 kΩ | on hand |
| 5 | 10BASE-T Ethernet TX | HW-8 | exists (Track 0 `run_10baset`) | MagJack, resistors | **step 1 done 12-10**: the frame on the pins, DSLogic, judged PASS (`fpga/bench/switchboard/records/eth1_2026-12-10.json`). Next: MagJack + PC NIC + Wireshark |
| 6 | SPI master to SPI FRAM (MB85RS64V) | HW-10 | exist (corpus_spim) | SPI FRAM | on hand |
| 7 | SPI target from the Pico | HW-6 | to check | Pico | on hand |
| 8 | WS2812 NeoPixel Stick 8 | new | exist (ws2812_sub3_rearm21) | stick, MOSFET level shift | on hand |
| 9 | Power (INA233) during the others | HW-14 | any | INA233EVM | on hand |
| 10 | CAN receive + ACK | HW-9 | to check | USB-CAN, SN65HVD230 | arriving |
| 11 | SPI flash W25Q128 | HW-10 | exist | W25Q128 | arriving |
| 12 | RS-485 / IR / I2S | HW-11/12/13 | to check | MAX3485, TSOP/TSAL, PCM5102 | arriving |
| 13 | ESC (DShot / servo PWM) | new | to build | salvaged ESCs (props off) | salvaging |
| 14 | Window bench peer | HW-7 | exist | Pico | on hand |
| 15 | Everything again on the locked RTL (12-18): the results of record | all | | | after lock |

## 7. Open items

- Ethernet (Nathan 12-08: "we will handle it"):
  1. link pulses about every 16 ms, which most PC ports want before they bring a 10BASE-T link up;
  2. the frame length (8 bytes of preamble + at least 64) against the store / feed at 10 Mb/s;
  3. CRC32 precomputed by the host for transmit;
  4. the series resistors from two 3.3 V pins to the 10BASE-T TX level.
- ~~SD slot ball readings~~: measured 12-09, all six confirmed (`fpga/bench/sd_pinmap/README.md`).
- LED ball map: H19 (`led[2]` in `pa100t_uart.xdc`) did not light under the probe; at least one LED ball is wrong.
- Whether `fpga/host/load.py` loads programs over UART into one bitstream: if so, most tests share one
  build per pin layout instead of one build per test.

## 8. Bench notes (learned at the bench)

- **DSView: save the `.dsl` only.** File → Save As writes DSView's own compressed capture (1 s of 2 probes at
  250 MHz = 279 KB). File → Export → CSV writes a line per sample (the same capture was 4.2 GB). Every judge
  here reads the `.dsl` (`fpga/host/eth_capture_judge.py`).
- **DSLogic on USB 2.0 is fine in Buffer mode**: it records into its own memory and uploads afterwards.
  Threshold 1.5 V for the 3.3 V pins. 250 MHz is the nearest rate to 200 (125 / 250 offered).
- **J11 orientation**: pin 1 (GND) at the board edge, pin 4 (A20) toward the inside. A ground lead on pin 4
  while the chip drives it would short the pin: check the end before plugging.
