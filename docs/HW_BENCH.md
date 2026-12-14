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

> **STATUS lives in ONE place: docs/HW_VALIDATION_PLAN.md section 6** (12-11, audit #12). The test
> rows below say what each test is; whether it is done is the plan's table. The wiring for every
> exported program is §9, generated from its config by `fpga/host/wiring.py`.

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

So J11 + SD = 8 external IO. ~~Each protocol gets its own bitstream variant~~ -- superseded 12-09: ONE
switchboard bitstream routes any chip pin to any of the 8 (docs/BENCH_SWITCHBOARD.md).

## 4. Wiring per bitstream

Existing variants (`fpga/pa100t/*.xdc`):

| Variant | Pins | Peripheral wiring |
|---|---|---|
| `ow` | A20 = DQ (open drain, PULLUP) | DS18B20 VDD to 3V3, 4.7 kΩ DQ to 3V3 |
| `i2c` | B20 = SCL, A20 = SDA (open drain, PULLUP) | FRAM at 0x50; 4.7 kΩ to 3V3 on each line (in parallel with the breakout's) |
| `usb` | B20 = D+, A20 = D− (IOBUF), AB18 = pull-up (OBUFT) | USB connector to J11, 1.5 kΩ D− pull-up switched from AB18 (low speed); see comms/USB_PIN_DELTA.md |
| UART (default) | P14 / P15 | on-board bridge to the PC |

Planned variants -- ⛔ SUPERSEDED 12-11 (audit #5): the pins below were proposals; the switchboard
configs route differently. Wire ONLY from §9 (generated from each config):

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
| Puzhi schematic rev 1.0 + reference XDCs | yes | the board vendor's download (local copy) |
| MB85RC256V datasheet | yes | local reference copy |
| IEEE 802.3 (10BASE-T, section 1) | yes | local reference copy (`8023_2015_section1.pdf`) |
| UM10204 (I2C) | yes | local reference copy |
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
| 15 | v2.1 PIT | **Pulse-width capture** (EN_PITW: the capture prescaler, SNIFF byte 2, and the width class; 12-14) | SNIFF on uio[3]; results read back with the glue's `B` | (a) LOOPBACK: the glue's own generator (GEN) on AA20, nothing wired; (b) the Pico's PIO pulses (pulse_sweep.py) on J11 B20 | the reported widths (BIN means, VAL Wmin / Wmax / Tmin, in ticks of 2^s cycles) within 1 tick (loopback; and byte-exact to the simulation's record) or 1 + (2 + W x 100 ppm) / 2^s ticks (Pico) | - | the separation boundary (b = 1.5 a + 1 tick vs exactly 1.5 a), the boundary at the Pico's resolution (63 vs 57 ticks at s = 3), overflow (3 ms servo at s = 0: no claim; at s = 1: VAL), below one tick (s = 6: no claim). Status: built, sim-passed, not yet on hardware (needs HW-SB4) |

HW-1 (the v2 FPGA build) comes before all of them; HW-4 (TT board clock) needs silicon.

### Decided 12-08 (Nathan)

- **OD-7**: the oscillator is measured on the DSLogic (a divided clock on J11, a long capture, periods
  counted), with the Pico's clock on a second channel as an analyser-independent cross-check. The DSLogic's
  stated timebase accuracy is recorded beside the result.
- **OD-11**: the Pico stays in the v2 bench, as the SPI-target master and the general peer.

### Parts that may need buying

- ~~A micro-SD breakout~~: on hand (the soldered sniffer, measured 12-09).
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
- ~~Whether load.py loads programs into one bitstream~~: settled -- the switchboard (12-09/10).

## 8. Bench notes (learned at the bench)

- **DSView: save the `.dsl` only.** File → Save As writes DSView's own compressed capture (1 s of 2 probes at
  250 MHz = 279 KB). File → Export → CSV writes a line per sample (the same capture was 4.2 GB). Every judge
  here reads the `.dsl` (`fpga/host/eth_capture_judge.py`).
- **DSLogic on USB 2.0 is fine in Buffer mode**: it records into its own memory and uploads afterwards.
  Threshold 1.5 V for the 3.3 V pins. 250 MHz is the nearest rate to 200 (125 / 250 offered).
- **J11 orientation**: pin 1 (GND) at the board edge, pin 4 (A20) toward the inside. A ground lead on pin 4
  while the chip drives it would short the pin: check the end before plugging.

### Safety rules (12-11, audit #4) -- every wiring sheet repeats them

- **S1** The Pico's 3V3 (pin 36, row 6) is NEVER joined to J11 pin 2 / the sniffer's VCC: two
  regulators fighting. The Pico and the board share GND only.
- **S2** Never drive an unpowered module, and never power a module whose pull-ups feed an unpowered
  FPGA pad: board on and module powered first, then `bench.py run` (the pads stay OFF until 'G').
- **S3** A module of unknown logic voltage (the INA233EVM's pull-ups, an RS-485 module that may be a
  5 V MAX485, an ESC's signal) is measured first with `fpga/bench/pico/vcheck.py` (the Pico ADC through
  two equal resistors, 10k + 10k: reads up to ~6.6 V). Over 3.6 V: STOP.
- **S4** Count J11 from the board edge (pin 1 = GND): a ground lead on pin 4 shorts a driven pad.
- **Pad current**: every switchboard pad is DRIVE 8 (8 mA). A load that would pull more gets a series
  resistor sized in its sheet (the MagJack: 2 x 220 ohm; the IR LED: 270 ohm).

### How every new wiring is done (Nathan's rule, 12-14) -- THIS IS HOW IT IS DONE

1. **All jumpers come fully off the breadboard** before a new test. Nothing is carried over from the last wiring.
2. **Agent 2 names the next part** (what it is, what the test proves).
3. **We discuss the layout** -- which row each of the part's pins lands in, checked against Nathan's photo and
   orientation ("A0 on row 50 going up") -- **until agent 2 is 100% sure**.
4. **Only then: one table, FPGA pin -> breadboard row -> part pin**, in board order (J11 pin 1, 2, 3, 4, then
   the sniffer pins), plus a row map of the part, plus any on-board jumpers / resistors by row. No vague
   "wire X to Y" lists; no table until the rows are known.

The model (B2 SPI FRAM, 12-14):

| Row | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |
|---|---|---|---|---|---|---|---|---|
| Pin | VCC | GND | HOLD | SCK | MISO | MOSI | CS | WP |

| # | Board end (F) | Row (M) | Pin |
|---|---|---|---|
| 1 | J11 pin 1 (board edge) | 26 | GND |
| 2 | J11 pin 2 | 25 | VCC |
| 3 | J11 pin 3 | 28 | SCK |
| 4 | J11 pin 4 (inner pin) | 30 | MOSI |
| 5 | sniffer CLK (AA20) | 31 | CS |
| 6 | sniffer DAT0 (AB18) | 29 | MISO |

Plus: 27 -> 25 (HOLD), 32 -> 25 (WP), 10k 31 -> 25 (CS).

<!-- WIRING-SHEETS BEGIN (fpga/host/wiring.py) -->

## 9. Wiring sheets (generated from each config.json by `fpga/host/wiring.py`; do not edit by hand)

Jumper ends: F = female, M = male. DSLogic probe k = the k-th routed board pin (fpga/host/capture_judge.py's default map); threshold 1.5 V for 3.3 V lines.

### B1 SPI flash JEDEC ID (HW-10) -- `spiflash`

Part: Winbond W25Q128JV (SOIC-8 on a breakout). Placement: breakout in rows 30-33 (pins 1-4 one side, 5-8 the other side of the gap).

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | push-pull out, uo_out[1] | CLK (pin 6) (M) | 0 |
| 2 | J11 pin 4 (A20) (F) | push-pull out, uo_out[2] | DI / IO0 (pin 5) (M) | 1 |
| 3 | sniffer CLK (AA20) (F) | push-pull out, uo_out[3] | /CS (pin 1) (M) | 2 |
| 4 | sniffer DAT0 (AB18) (F) | input, uio[0] | DO / IO1 (pin 2) (M) | 3 |
| 5 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: VCC (pin 8) <- J11 pin 2 (3V3); GND (pin 4) <- J11 pin 1.
- **Pull-ups**: none needed: /WP (pin 3) and /HOLD (pin 7) tied to VCC (3V3) on the breadboard.
- **Also**: /WP (pin 3) -> 3V3 row, /HOLD (pin 7) -> 3V3 row
- **Before power**: the part runs at 2.7-3.6 V: J11 3V3 only.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/spiflash/config.json --record fpga/bench/switchboard/records/spiflash_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/spiflash/config.json --record <that record>`.
- **Notes**: PASSED 12-11 (records/spiflash1_2026-12-11.json).

### B10 CAN receive + OUR ACK, USB-CAN dongle at 500 kbit/s (HW-9) -- `can_ack`

Part: SN65HVD230 module (3.3 V: VCC, GND, D = TXD, R = RXD, CANH, CANL; check for an on-board 120 ohm) + the USB-CAN dongle. Placement: module in rows 70-74.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | push-pull out, uio[2] | D (TXD) -- and 10k from D to 3V3 (M) | 0 |
| 2 | J11 pin 4 (A20) (F) | input, uio[3] | R (RXD) (M) | 1 |
| 3 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: VCC <- J11 pin 2 (3V3); GND <- J11 pin 1; the dongle from the PC's USB.
- **Pull-ups**: 10k from D (TXD) to 3V3: recessive while the chip is held (the pad is released until the program's first LEVEL).
- **Also**: CANH / CANL to the dongle's CANH / CANL; 120 ohm across CANH-CANL at EACH end (the module's own counts as one; the dongle may have a switchable one)
- **Also**: Rs pin (slope control) of the SN65HVD230 to GND (high speed) if the module brings it out
- **Also**: the dongle: 500 kbit/s, NORMAL mode (not listen-only), sending ID 123h DLC 2 data A5 5A every 10 ms; its software's TX-OK / ACK-error counters are the validation
- **Before power**: the module is a 3.3 V part (SN65HVD230 VCC 3.0-3.6 V): J11 3V3.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/can_ack/config.json --record fpga/bench/switchboard/records/can_ack_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/can_ack/config.json --record <that record>`.
- **Notes**: the ACK program certifies under model/lane_cert.py form A at 500 k / 1 m (max 48 m); a bad-CRC frame must get NO ACK (the dongle then retransmits / counts an error).

### B11 RS-485: TX with DE, back through a second transceiver (HW-11) -- `rs485`

Part: two MAX3485-type modules (A: DI, DE, /RE, RO; B: the same) -- check each module's chip marking: a MAX485 is a 5 V part (STOP: rule S3). Placement: A in rows 80-83, B in rows 85-88.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | push-pull out, uo_out[0] | A: DI (M) | 0 |
| 2 | J11 pin 4 (A20) (F) | input, uio[3] | B: RO (M) | 1 |
| 3 | sniffer CLK (AA20) (F) | push-pull out, uo_out[1] | A: DE and A: /RE (tied) (M) | 2 |
| 4 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: both VCC <- J11 pin 2 (3V3); both GND <- J11 pin 1.
- **Pull-ups**: B: DE and /RE to GND (receive only). The bus A-A, B-B between the modules, 120 ohm at each end if the modules do not fit one; the modules' bias resistors keep an idle bus at 1 (check: without bias, B's RO is undefined while A is off).
- **Also**: DSLogic: probe 0 = DI, 1 = RO, 2 = DE: the DE lead / lag are judged off it
- **Before power**: each module's logic level with vcheck.py on RO (module powered, B receiving, A off): <= 3.6 V.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/rs485/config.json --record fpga/bench/switchboard/records/rs485_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/rs485/config.json --record <that record>`.
- **Notes**: message 52 53 34 38 every 100 bits; DE leads the start bit by one bit and falls at the last stop bit's end.

### B12 SPI target, the Pico as master, mode 0 at 500 kHz (HW-6) -- `spitgt`

Part: the Pico 2 (fpga/bench/pico/spi_master.py). Placement: the Pico in rows 2-21; 330 ohm in each of the five lines, on the breadboard.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | sniffer CLK (AA20) (F) | input, uio[4] | 330 ohm -> Pico GP18 SCK (pin 24, right row 18) (M) | 0 |
| 2 | sniffer CMD (AB21, 4.7k pull-up) (F) | input, uio[5] | 330 ohm -> Pico GP19 MOSI (pin 25, right row 17) (M) | 1 |
| 3 | sniffer DAT0 (AB18) (F) | input, uio[6] | 330 ohm -> Pico GP17 CS (pin 22, right row 20) (M) | 2 |
| 4 | sniffer DAT1 (AA18) (F) | push-pull out, uio[7] | 330 ohm -> Pico GP16 MISO (pin 21, right row 21) (M) | 3 |
| 5 | sniffer DAT2 (AB22) (F) | push-pull out, uo_out[1] | 330 ohm -> Pico GP20 READY in (pin 26, right row 16) (M) | 4 |
| 6 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: the Pico from USB; Pico GND (pin 23, right row 19) to J11 pin 1.
- **Pull-ups**: none (AB21's on-board 4.7k sits on MOSI: harmless, the Pico drives it).
- **Also**: start spi_master.py FIRST (it waits for READY), then `bench.py run`
- **Also**: faults: mode 'fast' (2 MHz: wrong bytes expected), 'glitch' (desync expected)
- **Also**: PICO_SPI_SCK: the DSLogic on SCK (probe 0) measures it; the script prints the SPI's rate
- **Before power**: S1.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/spitgt/config.json --record fpga/bench/switchboard/records/spitgt_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/spitgt/config.json --record <that record>`.
- **Notes**: Pico pin numbers: GP16 = pin 21, GP17 = 22, GP18 = 24, GP19 = 25, GP20 = 26 (right side: row = 42 - pin). CHECK each row against the Pico's silkscreen before wiring.

### B13 INA233EVM: PMBus with PEC (HW-14) -- `ina233`

Part: TI INA233EVM (its I2C header: SCL, SDA, GND; address jumpers A0 / A1 -- both to GND = 40h). Placement: the EVM on the desk; FEMALE jumpers to its header pins (check the EVM user guide).

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | open drain, uio[1] | EVM SCL (F) | 0 |
| 2 | J11 pin 4 (A20) (F) | open drain, uio[2] | EVM SDA (F) | 1 |
| 3 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: the EVM's own supply per its user guide; its GND to J11 pin 1.
- **Pull-ups**: the EVM's I2C pull-ups go to ITS supply: vcheck.py on SCL and SDA FIRST (EVM powered, nothing to the board): over 3.6 V = STOP (then: cut its pull-ups to 3V3 per the guide).
- **Also**: the shunt NOT in the board's supply for this test (the protocol test reads the calibration register and TI_MFR_ID; a power measurement is a later step)
- **Before power**: rule S3 on SCL and SDA (the EVM's pull-up voltage is UNVERIFIED).
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/ina233/config.json --record fpga/bench/switchboard/records/ina233_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/ina233/config.json --record <that record>`.
- **Notes**: writes MFR_CALIBRATION (fresh X, bit 15 = 0), reads it back, restores 0001h, reads TI_MFR_ID 5449h; every write PEC must be ACKed by the device, every read PEC checked on chip. EDGE-PACED config (12-13, as B3): needs the HW-SB3 bitstream; the EVM's unknown pull-ups no longer matter to the feed (simulated at the plain-10k rise).

### B14 WS2812B NeoPixel Stick 8 (new) -- `ws2812`

Part: Adafruit NeoPixel Stick 8 (5V, GND, DIN) + a level shifter. Placement: the stick off the breadboard; the shifter in rows 90-93.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 4 (A20) (F) | push-pull out, uo_out[1] | the shifter's LV side -> its HV side -> the stick's DIN (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: the stick's 5V from a 5 V supply (USB 5 V), its GND joined to J11 pin 1.
- **Pull-ups**: BSS138-type shifter: 10k LV pull-up to 3V3, 1k (NOT 10k) HV pull-up to 5 V.
- **Also**: SPEED CHECK, the calculation: the HV side rises through its pull-up: with 10k and ~30 pF (DIN + wiring + the MOSFET) tau = 300 ns, 10-90 % = 660 ns -- longer than T0H (333 ns): unusable. With 1k: tau = 30 ns, 66 ns 10-90 %; the low side then sinks 5 V / 1k = 5 mA through the MOSFET into the pad (<= 8 mA). Or a 74AHCT125 (no pull-up), or the stick at ~4.3 V (5 V through a diode: VIH 0.7 x 4.3 = 3.0 V, a direct 3.3 V drive)
- **Also**: verify at the stick's DIN with the DSLogic (capture_judge `ws2812` reads T0H / T1H / T0L / T1L against both tables) -- ⛔ the DSLogic's input on a 5 V line: UNVERIFIED, check its spec first, else probe the LV side and the shifter's HV side through a 2:1 divider
- **Before power**: the 5 V never reaches a pad: the shifter's LV side on J11 A20 only.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/ws2812/config.json --record fpga/bench/switchboard/records/ws2812_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/ws2812/config.json --record <that record>`.
- **Notes**: 8 pixels, dim distinct colours (part of the judge is your eye: pixel 1 red, 2 green, 3 blue, 4 yellow, 5 cyan, 6 magenta, 7 white, 8 orange).

### B15 ESC: DShot600 zero-throttle packets, LOOPED (new) -- PROPS OFF -- `dshot600`

Part: a salvaged ESC (BLHeli_S / BLHeli_32: DShot600 capable) + its motor, NO PROPELLER. Placement: ESC on the desk; its signal lead (and its signal GND) to the breadboard.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 4 (A20) (F) | push-pull out, uo_out[1] | 100 ohm -> the ESC's signal wire (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: the ESC's battery / bench supply with a current limit (<= 1 A); its BEC output UNUSED.
- **Pull-ups**: none.
- **Also**: ⛔ FIRST, with the ESC powered and its signal NOT connected: vcheck.py on the signal wire -- some ESCs pull it to their 5 V BEC: over 3.6 V = STOP (a 3.3 V-tolerant buffer then)
- **Also**: value 0 (disarmed) every 1 ms: the ESC should play its arming tones; the motor must not turn
- **Before power**: props OFF; current-limited supply; rule S3 on the signal.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/dshot600/config.json --record fpga/bench/switchboard/records/dshot600_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/dshot600/config.json --record <that record>`.
- **Notes**: DShot300 does not fit the generator's 63-cycle slots; DShot600 does.

### B15b ESC / servo: standard PWM 1000 us every 20 ms, LOOPED (new) -- PROPS OFF -- `servo`

Part: the same ESC (or a servo). Placement: as B15.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 4 (A20) (F) | push-pull out, uo_out[1] | 100 ohm -> the ESC / servo signal (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: as B15.
- **Pull-ups**: none.
- **Also**: vcheck.py on the signal first (as B15)
- **Also**: 1000 us = an ESC's zero throttle: arming tones only
- **Before power**: props OFF; rule S3.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/servo/config.json --record fpga/bench/switchboard/records/servo_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/servo/config.json --record <that record>`.
- **Notes**: no host data: the feed is the 20 ms mark.

### B16 board clock accuracy: 1 kHz from the 60 MHz oscillator (HW-5) -- `clockout`

Part: the DSLogic + the Pico 2 (fpga/bench/pico/clock_check.py). Placement: the Pico in rows 2-21.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 4 (A20) (F) | push-pull out, uo_out[1] | 1 kohm -> Pico GP16 (pin 21, right row 21); DSLogic probe 0 on J11 A20 (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: the Pico from USB; Pico GND to J11 pin 1.
- **Pull-ups**: none.
- **Also**: a LOOP config: `bench.py run ... --seconds 120`; clock_check.main(10000, 3) meanwhile
- **Also**: the DSLogic: a long capture (>= 10 s at a low rate: 10 MHz is enough to count edges), its timebase accuracy recorded beside the result
- **Before power**: S1.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/clockout/config.json --record fpga/bench/switchboard/records/clockout_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/clockout/config.json --record <that record>`.
- **Notes**: exactly 60,000 board cycles a period: f_board = 60,000 x f_measured.

### B17 USB keyboard on a PC (HW-3) -- `usb`

Part: a USB-A (or micro-B) breakout cable to the PC: D+, D-, GND, VBUS. Placement: breakout in rows 95-98.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | push-pull out, uio[3] | D+ (green) (M) | 0 |
| 2 | J11 pin 4 (A20) (F) | push-pull out, uio[2] | D- (white) (M) | 1 |
| 3 | sniffer DAT0 (AB18) (F) | push-pull out, uo_out[4] | 1.5 kohm -> D- (the low-speed attach pull-up) (M) | 2 |
| 4 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: VBUS (5 V) NOT connected to anything on the board side; GND -> J11 pin 1.
- **Pull-ups**: 1.5k from AB18 (HI while the run is live) to D-: a LOW-speed device appears only while the chip runs.
- **Also**: ⛔ VBUS: 5 V never on a pad; leave it unconnected (or to a 5 V-tolerant monitor only)
- **Also**: keep D+ / D- short (< 10 cm on the breadboard): 1.5 Mb/s low speed, the pads are DRIVE 8 SLOW
- **Before power**: the breakout's colours against its silkscreen; VBUS isolated.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/usb/config.json --record fpga/bench/switchboard/records/usb_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/usb/config.json --record <that record>`.
- **Notes**: needs the rebuilt switchboard (PP feedback + the HI pin); the host's enumeration is the judge.

### B18 WINDOW peer: lane-B edges just inside / just outside each bound (HW-7) -- `window`

Part: the Pico 2 (fpga/bench/pico/window_peer.py). Placement: the Pico in rows 2-21 (the B9 wiring).

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | push-pull out, uo_out[0] | A: 1 kohm -> Pico GP14 (pin 19, left row 20) (M) | 0 |
| 2 | J11 pin 4 (A20) (F) | push-pull out, uo_out[1] | SCK (the hit marker): no module, DSLogic probe only (-) | 1 |
| 3 | sniffer CLK (AA20) (F) | push-pull out, uo_out[2] | MARK (a fired window): no module, DSLogic probe only (-) | 2 |
| 4 | sniffer DAT0 (AB18) (F) | input, uio[3] | B: 330 ohm -> Pico GP15 (pin 20, left row 21) (M) | 3 |
| 5 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: the Pico from USB; Pico GND (pin 18, left row 19) joined to J11 pin 1.
- **Pull-ups**: none (the Pico drives B; A is the chip's push-pull output).
- **Also**: `bench.py export window` first: its config carries window_lo_cycles / window_hi_cycles (the sim's bounds, board cycles A fall -> B fall) and window_band
- **Also**: `mpremote connect COM4 exec "import window_peer; window_peer.main(LO, HI, 3, 20)"` with LO / HI from the config (margin 3 > the band 2), THEN `bench.py run`: the Pico waits for A
- **Also**: the DSLogic: all four probes at >= 200 MHz, triggered on probe 0 (A) falling, >= 10 ms (the Pico's 140 passes take ~3 ms; the passes after them have no B: all LATE)
- **Before power**: S1.
- **Before power**: the 330 ohm on B (AB18) and the 1 kohm on A, not swapped.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/window/config.json --record fpga/bench/switchboard/records/window_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/window/config.json --record <that record>`.
- **Notes**: the judge is the capture (capture_judge `window`): every pass's verdict on the pins, monotone in the measured A -> B offset up to the 2-cycle band, early / hit / late all seen; the PC stream is empty.

### B19 PIT width LOOPBACK: the glue's pulse generator into the PIT capture (v2.1 EN_PITW) -- `pitw_lb_bin_s0`

Part: none: the switchboard's own generator (pe_bench_core.v GEN) drives the AA20 pad; the chip samples that pad (IN, uio[3]) through its input buffer. Placement: nothing on the breadboard.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | sniffer CLK (AA20) (F) | input, uio[3] | NOTHING -- the glue drives this pad itself (push-pull, table bit 6 GEN): leave AA20 unconnected; a DSLogic probe on it is optional (it shows the generated pulses) (-) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: none.
- **Pull-ups**: none.
- **Also**: the four configs, one run each (`bench.py run` reads the results with 'B' and judges them): pitw_lb_bin_s0 (s 0: 37 / 75-cycle highs -> BIN), pitw_lb_val_s3 (s 3: 2,400..4,800-cycle highs at a 48,000-cycle period -> VAL), pitw_lb_sep_in_s2 (s 2: 40 / 61 ticks -> BIN, just inside b > 1.5 a), pitw_lb_sep_out_s2 (s 2: 40 / 60 ticks = 1.5 a -> NO width record)
- **Also**: a Pico left wired to J11 B20 from the sweep does no harm here: the loopback uses AA20
- **Before power**: AA20 (sniffer CLK) has nothing attached: the glue drives it push-pull while the run is live.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_lb_bin_s0/config.json --record fpga/bench/switchboard/records/pitw_lb_bin_s0_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/pitw_lb_bin_s0/config.json --record <that record>`.
- **Notes**: needs the HW-SB4 bitstream (the GEN generator and the 'B' readback are glue changes of 12-14). Cycle-exact: each run's width record must equal the config's sim_record byte for byte, and pass the tolerance judge (1 tick).

### B1b SPI flash W25Q128 data: erase, program, SFDP + read-back (HW-10) -- `w25q`

Part: Winbond W25Q128JV (the B1 part, same breakout). Placement: as B1 (rows 30-33).

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | push-pull out, uo_out[1] | CLK (pin 6) (M) | 0 |
| 2 | J11 pin 4 (A20) (F) | push-pull out, uo_out[2] | DI / IO0 (pin 5) (M) | 1 |
| 3 | sniffer CLK (AA20) (F) | push-pull out, uo_out[3] | /CS (pin 1) (M) | 2 |
| 4 | sniffer DAT0 (AB18) (F) | input, uio[0] | DO / IO1 (pin 2) (M) | 3 |
| 5 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: VCC (pin 8) <- J11 pin 2 (3V3); GND (pin 4) <- J11 pin 1.
- **Pull-ups**: /CS: 10k to 3V3 (the run reloads the chip between its three phases; the pad is OFF with its pull-down meanwhile); /WP and /HOLD to 3V3.
- **Also**: /WP (pin 3), /HOLD (pin 7) -> 3V3 row
- **Also**: 10k from /CS (pin 1) to the 3V3 row
- **Before power**: J11 3V3 only.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/w25q/config.json --record fpga/bench/switchboard/records/w25q_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/w25q/config.json --record <that record>`.
- **Notes**: PASSED 12-13 (records/w25q_2026-12-13.json + records/w25q_repeats_2026-12-13/, 21/21 runs, fresh bytes each). The bench part is a 6-pin breakout (VCC CS D0 GND SLK D1) with /WP, /HOLD tied on the board. Three images, one run: erase 7FF000h (1.0 s wait), program 4 fresh bytes (0.05 s), status + SFDP + read. Erases only the part's last 4 KB sector.

### B2 SPI FRAM MB85RS64V: RDID + write / read-back (HW-10) -- `spifram`

Part: MB85RS64V (SOP-8 on a breakout: 1 /CS, 2 SO, 3 /WP, 4 VSS, 5 SI, 6 SCK, 7 /HOLD, 8 VDD). Placement: breakout in rows 34-37 (the W25Q128's wiring, moved to the FRAM: same four signals).

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | push-pull out, uo_out[1] | SCK (pin 6) (M) | 0 |
| 2 | J11 pin 4 (A20) (F) | push-pull out, uo_out[2] | SI (pin 5) (M) | 1 |
| 3 | sniffer CLK (AA20) (F) | push-pull out, uo_out[3] | /CS (pin 1) (M) | 2 |
| 4 | sniffer DAT0 (AB18) (F) | input, uio[0] | SO (pin 2) (M) | 3 |
| 5 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: VDD (pin 8) <- J11 pin 2 (3V3); VSS (pin 4) <- J11 pin 1.
- **Pull-ups**: /CS: 10k to 3V3 (keeps the part deselected while the chip is held and the pad is OFF with its pull-down); /WP (pin 3) and /HOLD (pin 7) to 3V3.
- **Also**: /WP and /HOLD -> the 3V3 row
- **Also**: 10k from /CS to the 3V3 row
- **Before power**: the part is 3.0-3.6 V: J11 3V3 only.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/spifram/config.json --record fpga/bench/switchboard/records/spifram_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/spifram/config.json --record <that record>`.
- **Notes**: PASSED 12-13 (records/spifram_2026-12-13.json + records/spifram_repeats_2026-12-13/, 21/21 runs, RDID 04 7F 03 02). The bench part is the Adafruit breakout (VCC GND HOLD SCK MISO MOSI CS WP): HOLD and WP jumpered to its VCC row, 10k CS to VCC. The B1 wiring with the FRAM in the flash's place; fresh random data every run.

### B20 PIT width PICO SWEEP: PIO pulses across the prescaler range (v2.1 EN_PITW) -- `pitw_pico_bin_s0`

Part: the Pico 2 (fpga/bench/pico/pulse_sweep.py: one PIO state machine at 150 MHz). Placement: the Pico in rows 2-21; the 330 ohm in the breadboard between GP15's row and the jumper.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | input, uio[3] | 330 ohm -> Pico GP15 (pin 20, left row 21) (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: the Pico from USB; Pico GND (pin 18, left row 19) joined to J11 pin 1.
- **Pull-ups**: none (the Pico drives the line push-pull; the chip pin is IN).
- **Also**: per step: start the Pico FIRST -- `mpremote connect COM4 exec "import pulse_sweep; pulse_sweep.main('<step>', 20)"` -- then `bench.py run` the step's config within its 20 s; the Pico prints `stall 0` at the end (stall 1: the run does not count)
- **Also**: steps -> configs: bin_s0 -> pitw_pico_bin_s0; edge_in_s3 -> pitw_pico_edge_in_s3; edge_out_s3 -> pitw_pico_edge_out_s3; servo3ms -> pitw_pico_ovf_s0 AND pitw_pico_val_s1 (the same pulses at s 0 and s 1); below_s6 -> pitw_pico_below_s6
- **Also**: copy the script once: `mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py`
- **Before power**: S1.
- **Before power**: the 330 ohm in series on GP15 (a Pico pin against a pad that is OFF has no path; the resistor limits a wiring mistake to 10 mA).
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_pico_bin_s0/config.json --record fpga/bench/switchboard/records/pitw_pico_bin_s0_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/pitw_pico_bin_s0/config.json --record <that record>`.
- **Notes**: needs the HW-SB4 bitstream ('B'). Judged by tolerance only: 1 + (2 + W x 100 ppm) / 2^s ticks (+1/16 on a BIN mean); a no-claim step passes only with NO width record on uio[3].

### B21 V21-9 tier 1 LOOPBACK: real WS2812 / DShot / SENT frames and the chip's own outputs from GEN -- `pitw_t1_lb_ws2812_s0`

Part: none: the switchboard's generator (pe_bench_core.v GEN) plays the frames on the AA20 pad; the chip samples that pad (IN, uio[3]) through its input buffer. Placement: nothing on the breadboard.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | sniffer CLK (AA20) (F) | input, uio[3] | NOTHING -- the glue drives this pad itself (push-pull, table bit 6 GEN): leave AA20 unconnected; a DSLogic probe on it is optional (it shows the frames) (-) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: none.
- **Pull-ups**: none.
- **Also**: the eleven configs, one run each (`bench.py run` reads the results with 'B' and judges them; every one is cycle-exact: its record must equal the config's sim_record): pitw_t1_lb_ws2812_s0 (MANCHESTER: v2 first), pitw_t1_lb_ws2812_s2 (BIN 24 / 48 cycles), pitw_t1_lb_chipws_s0 (the chip's own ws2812 output: BIN 20 / 44), pitw_t1_lb_dshot300_s0 (NRZ_ASYNC), pitw_t1_lb_dshot300_s2 (BIN 75 / 150), pitw_t1_lb_dshot150_s0 (NRZ_ASYNC), pitw_t1_lb_dshot150_s3 (BIN 150 / 300), pitw_t1_lb_dshot600_s2 (BIN 37.5 / 75), pitw_t1_lb_chipdshot_s0 (the chip's own dshot600 output, value 0: NRZ_ASYNC), pitw_t1_lb_sent_s0 (NRZ_ASYNC), pitw_t1_lb_sent_s6 (VAL V2: 7 / 51 / 12 ticks of 3 us)
- **Before power**: AA20 (sniffer CLK) has nothing attached: the glue drives it push-pull while the run is live.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_t1_lb_ws2812_s0/config.json --record fpga/bench/switchboard/records/pitw_t1_lb_ws2812_s0_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/pitw_t1_lb_ws2812_s0/config.json --record <that record>`.
- **Notes**: needs HW-SB4 (GEN + 'B'). A pass: the run prints `PIT width (...)` with the expected claim, the record == sim_record.

### B22 V21-9 tier 1 PICO FRAMES: real DShot300 / DShot150 / SENT / WS2812 frames from PIO -- `pitw_t1_pico_dshot300_s0`

Part: the Pico 2 (fpga/bench/pico/pulse_sweep.py: one PIO state machine at 150 MHz, DMA-fed). Placement: the Pico in rows 2-21; the 330 ohm in the breadboard between GP15's row and the jumper.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | input, uio[3] | 330 ohm -> Pico GP15 (pin 20, left row 21) (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: the Pico from USB; Pico GND (pin 18, left row 19) joined to J11 pin 1.
- **Pull-ups**: none (the Pico drives the line push-pull; the chip pin is IN).
- **Also**: copy the script once: `mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py`
- **Also**: per config: start the Pico FIRST -- `mpremote connect COM4 exec "import pulse_sweep; pulse_sweep.main('<step>', 20)"` -- then `bench.py run` the config within its 20 s; the Pico prints `stall 0` at the end (stall 1: the run does not count)
- **Also**: steps -> configs: dshot300 -> pitw_t1_pico_dshot300_s0 (NRZ_ASYNC) AND pitw_t1_pico_dshot300_s2 (BIN 75 / 150 cycles); dshot150 -> pitw_t1_pico_dshot150_s3 (BIN 150 / 300); sent3us -> pitw_t1_pico_sent_s0 (NRZ_ASYNC) AND pitw_t1_pico_sent_s6 (VAL V2); ws2812 -> pitw_t1_pico_ws2812_s1 (BIN 24 / 48 OR MANCHESTER: recorded which)
- **Also**: ⛔ NO ESC on this line: the dshot300 / dshot150 steps carry THROTTLE values up to 2047 (the ESC test, B23, uses the esc_safe steps)
- **Before power**: S1.
- **Before power**: the 330 ohm in series on GP15.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_t1_pico_dshot300_s0/config.json --record fpga/bench/switchboard/records/pitw_t1_pico_dshot300_s0_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/pitw_t1_pico_dshot300_s0/config.json --record <that record>`.
- **Notes**: needs HW-SB4 ('B'). Judged by tolerance (1 + (2 + W x 100 ppm) / 2^s ticks, +1/16 on a BIN mean) (the record's `selfcheck` line is information only: stage 3 owns store 128..135).

### B23 V21-9 tier 1 on a REAL ESC's signal line: DShot300 / DShot150, stop + beacon frames only -- `pitw_t1_part_esc300_s2`

Part: one ESC (BLHeli_32 / AM32 / Bluejay, DShot) with its motor, mounted, NO PROPELLER; the Pico 2 as the flight controller (pulse_sweep.py steps esc_safe300 / esc_safe150). Placement: the Pico in rows 2-21; the ESC's signal lead to a breadboard row of its own (row 30, node S); the 330 ohm from GP15's row (21) to row 30.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | input, uio[3] | row 30 (node S: the ESC's signal wire, the 330 ohm from Pico GP15) (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: the ESC + motor from THEIR OWN supply (battery or bench supply at the ESC's rating, current-limited to ~1 A: the motor never turns); that supply's leads go to the ESC's power pads ONLY, never to the breadboard. The Pico from USB.
- **Pull-ups**: none (the Pico drives push-pull through 330 ohm; the ESC's input has its own resistor).
- **Also**: the ESC's signal GROUND (the thin black lead beside the signal) -> the breadboard GND rail, joined to Pico GND (row 19) and J11 pin 1: the ONE shared ground; the ESC's power ground is not wired anywhere else
- **Also**: the ESC's BEC / 5 V lead (red, on 3-wire signal leads) -> NOT CONNECTED: insulate it
- **Also**: order: board on, Pico on, start the step (`pulse_sweep.main('esc_safe300', 60)`), THEN power the ESC (it must see zero-throttle frames at power-up to arm): it plays its power-up tones, the arming tone, then beeps on the BEACON1 frames -- the audible witness that it decodes our frames; then `bench.py run` the config
- **Also**: configs: esc_safe300 -> pitw_t1_part_esc300_s2 (BIN 75 / 150 cycles); esc_safe150 -> pitw_t1_part_esc150_s3 (BIN 150 / 300). The frames are DShot commands 0 (MOTOR_STOP) and 1 (BEACON1), telemetry bit set: NO THROTTLE VALUE IS EVER SENT
- **Also**: after the run: unplug the ESC's supply FIRST, then stop the Pico
- **Before power**: S1.
- **Before power**: no propeller on the motor.
- **Before power**: the ESC's supply current-limited; its leads only on the ESC power pads.
- **Before power**: the BEC lead insulated.
- **Before power**: the signal pair's ground is the thin lead beside the signal, not the power ground.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_t1_part_esc300_s2/config.json --record fpga/bench/switchboard/records/pitw_t1_part_esc300_s2_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/pitw_t1_part_esc300_s2/config.json --record <that record>`.
- **Notes**: needs HW-SB4 ('B'). Judged by tolerance; the ESC's arming tone + beeps are recorded in the run's note (they show the frames are valid DShot to a real decoder).

### B24 V21-9 tier 1 on a REAL WS2812B: LED 1's own re-timed DOUT -- `pitw_t1_part_ws2812_dout_s1`

Part: a short WS2812B strip (>= 2 LEDs; cut from the reel), the Pico 2 driving its DIN (step ws2812: 3 LEDs of GRB data), a 1N4001 (or any silicon diode) and a 1 kohm + 2.2 kohm divider. Placement: the Pico in rows 2-21; the strip's leads to rows 30-32; the diode across rows 34-35; the divider in rows 36-38.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | input, uio[3] | row 37 (the divider's middle: DOUT of LED 1 -> 1 kohm -> row 37 -> 2.2 kohm -> GND) (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: strip VDD from the Pico's VBUS (pin 40, right row 2: USB 5 V) THROUGH the diode (anode to VBUS): VDD ~4.3 V, so the Pico's 3.3 V DIN clears the WS2812B's 0.7 VDD = 3.0 V; strip GND to the GND rail.
- **Pull-ups**: none; DOUT swings to VDD (~4.3 V): ONLY through the divider (2.2 / 3.2 x 4.3 = 2.96 V) to the pad.
- **Also**: DIN of LED 1 <- 330 ohm <- Pico GP15 (row 21)
- **Also**: the sniffed line is the pad BETWEEN LED 1 and LED 2 (DOUT 1 = DIN 2): solder a lead to it -> 1 kohm -> row 37
- **Also**: S3 FIRST: with the board's jumper NOT yet on row 37, run the step and measure row 37 with fpga/bench/pico/vcheck.py (the 2:1 divider on GP26): over 3.6 V -> STOP
- **Also**: then `pulse_sweep.main('ws2812', 20)` and `bench.py run` pitw_t1_part_ws2812_dout_s1: LED 1 lights 0x10E040 (G 0x10, R 0xE0, B 0x40) and forwards LEDs 2-3's 48 bits, re-timed by ITS oscillator
- **Before power**: S1.
- **Before power**: S3 (the divider's output measured <= 3.6 V before the jumper goes on).
- **Before power**: the diode's band toward the strip.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_t1_part_ws2812_dout_s1/config.json --record fpga/bench/switchboard/records/pitw_t1_part_ws2812_dout_s1_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/pitw_t1_part_ws2812_dout_s1/config.json --record <that record>`.
- **Notes**: needs HW-SB4 ('B'). The claim is BIN or MANCHESTER (the desk study: the claim moves with the timing; WS2812 needs the width class FIRST, v2.2's tier 1): the run records which, judges the widths against the WS2812B tables (T0H 0.22-0.55, T1H 0.58-1.0 us).

### B25 V21-9 tier 1 on a REAL SENT sensor: TLE4998S3 (its own SENT output, tick 3 us +- its oscillator) -- `pitw_t1_part_tle4998_s6`

Part: an Infineon TLE4998S3 (3-pin SSO; PIN TABLE FROM ITS DATASHEET BEFORE POWER: the desk assumption is 1 VDD, 2 GND, 3 OUT -- UNVERIFIED), a 4.7 kohm pull-up, a 100 nF across VDD-GND, a magnet. Placement: the sensor in rows 40-42 (its own rows; the Pico stays in rows 2-21 only for VBUS / vcheck).

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | input, uio[3] | row 42 (the sensor's OUT, open drain; 4.7 kohm from row 42 to J11 pin 2 = the board's 3V3) (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: sensor VDD 5 V from the Pico's VBUS (pin 40, right row 2: USB 5 V) with 100 nF to GND at the sensor; sensor GND to the GND rail (Pico GND, J11 pin 1).
- **Pull-ups**: 4.7 kohm from OUT to J11 pin 2 (3V3): the open drain is pulled to the BOARD's 3.3 V, never to 5 V.
- **Also**: S3 FIRST: before the J11 B20 jumper goes on, power the sensor and measure OUT with fpga/bench/pico/vcheck.py: idle ~3.3 V, never over 3.6 V
- **Also**: no Pico step plays on this line (pulse_sweep stays stopped; GP15 not connected to row 42)
- **Also**: `bench.py run` pitw_t1_part_tle4998_s6 with the magnet still, then again with it moving (the Hall nibbles change; the claim must hold on both)
- **Before power**: S1.
- **Before power**: S3.
- **Before power**: the pin table from the datasheet.
- **Before power**: the pull-up to J11 pin 2 (3V3), NOT to VBUS.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_t1_part_tle4998_s6/config.json --record fpga/bench/switchboard/records/pitw_t1_part_tle4998_s6_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/pitw_t1_part_tle4998_s6/config.json --record <that record>`.
- **Notes**: needs HW-SB4 ('B'). Judged: VAL V2 with Wmin / Wmax / Tmin inside the SENT ranges for a 3 us +- 20 % tick (a pause pulse allowed). The sensor's tick is its own: the desk map has s 6 VAL at every tick 2.4-3.6 us and both 4- and 5-tick lows.

### B3 I2C FRAM write + read-back (HW-2) -- `i2cfram`

Part: Adafruit #1895 MB85RC256V breakout (0x50). Placement: breakout's 8-pin header in a row strip (order VCC, GND, WP, SCL, SDA, A2, A1, A0 per its silkscreen).

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | open drain, uio[1] | SCL (M) | 0 |
| 2 | J11 pin 4 (A20) (F) | open drain, uio[2] | SDA (M) | 1 |
| 3 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: VCC <- J11 pin 2 (3V3); GND <- J11 pin 1.
- **Pull-ups**: the breakout's own 10k on SCL and SDA ONLY (to its VCC = 3V3; J11 B20/A20 have no board resistor). NO extra resistor: the config is EDGE-PACED (HW-SB3, 12-13: the glue paces the feed on SCL's falls, so the 10k's slower rise no longer runs the feed out; simulated at the plain-10k and 3x rise). Needs the HW-SB3 bitstream. (12-13 on HW-SB2's time-paced feed: 10k + a 47k by mistake failed TX-full, 31 cycles a bit; 10k || 4.7k passed 21/21, 13 cycles a bit.).
- **Also**: A0, A1, A2, WP left open (the breakout pulls them low: address 0x50, writes enabled)
- **Before power**: VCC is the board's 3V3, so the pull-ups are 3V3: no voltage check needed.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/i2cfram/config.json --record fpga/bench/switchboard/records/i2cfram_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/i2cfram/config.json --record <that record>`.
- **Notes**: TO RERUN on HW-SB3 with the plain 10k (the edge-paced config, re-exported 12-13). PASSED 12-13 with the 4.7k pull-ups on HW-SB2's time-paced feed (records/i2cfram_2026-12-13_4k7_capture.json + records/i2cfram_repeats_2026-12-13/, 21/21; capture judge 97.4 kHz, UM10204 ok). The failed runs and their captures are kept (records/i2cfram_2026-12-13_fail*, captures/i2cfram_fail*). Fresh random bytes every run (bench.py data slots); the PC judge needs no capture, the capture judge adds UM10204 timing.

### B4 1-Wire DS18B20, ROM + Convert T + scratchpad (HW-2) -- `ds18b20`

Part: DS18B20 waterproof probe (red VDD, black GND, yellow DQ: check the probe's own label). Placement: probe leads into rows 30 (VDD), 31 (DQ), 32 (GND).

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | sniffer CMD (AB21, 4.7k pull-up) (F) | open drain, uio[2] | DQ (yellow), row 31 (M) | 0 |
| 2 | sniffer DAT0 (AB18) (F) | input, uio[3] | row 31 (the JUMPER: AB18 to the DQ row) (M) | 1 |
| 3 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: VDD (red) <- J11 pin 2 (3V3); GND (black) <- J11 pin 1 (VDD-powered, not parasitic).
- **Pull-ups**: AB21's on-board 4.7k (R80) to 3V3 is the 1-Wire pull-up: add NONE.
- **Also**: ⛔ the AB18 <-> AB21 JUMPER: sniffer DAT0 and sniffer CMD both to row 31 (the program drives DQ on AB21 and samples it on AB18; without the jumper every bit reads the pad's pull-down)
- **Before power**: probe VDD on 3V3 only.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/ds18b20/config.json --record fpga/bench/switchboard/records/ds18b20_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/ds18b20/config.json --record <that record>`.
- **Notes**: PASSED 12-13 (records/ds18b20_2026-12-13.json + records/ds18b20_repeats_2026-12-13/, 21/21, ROM 28 8A 7A A9 11 00 00 30, 22.19-22.25 C) + a palm series (records/ds18b20_palm_2026-12-13/, fpga/host/ds18b20_series.py): HOLD 40/40 24.6 -> 33.9 C in 87 s, RELEASE 150/150 31.9 -> 23.4 C in 329 s. The bench probe's leads: red VDD, yellow DQ, BLUE GND. Two phases with a 1.0 s host wait between them (Convert T, tCONV <= 750 ms).

### B5 MDIO to the LAN8720A: ID registers + a write / read-back (HW-x MDIO) -- `lan8720`

Part: LAN8720A module (its 50 MHz oscillator on board; pins per its silkscreen: VCC, GND, MDC, MDIO, ... -- the RMII pins stay unconnected). Placement: module off the breadboard on the desk; FEMALE-FEMALE jumpers to its header.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | push-pull out, uo_out[1] | MDC (F) | 0 |
| 2 | sniffer CMD (AB21, 4.7k pull-up) (F) | open drain, uio[2] | MDIO (F) | 1 |
| 3 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: VCC <- J11 pin 2 (3V3; the module is a 3.3 V part, check its silkscreen says 3V3); GND <- J11 pin 1.
- **Pull-ups**: AB21's on-board 4.7k is the MDIO pull-up (802.3 22.2.4.5 wants one); the module may have its own (1.5k typical): both to 3V3, fine.
- **Also**: nothing on the RMII pins (TXD0/1, TX_EN, RXD0/1, CRS_DV, REF_CLK)
- **Also**: no Ethernet cable in the module's jack
- **Before power**: the module's VCC pin is 3V3 (some boards are 5 V-in with a regulator: then 5 V is NOT on any signal pin -- check with vcheck.py on MDIO with the module powered and unconnected: <= 3.6 V).
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/lan8720/config.json --record fpga/bench/switchboard/records/lan8720_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/lan8720/config.json --record <that record>`.
- **Notes**: PASSED 12-13 (records/lan8720_2026-12-13.json + records/lan8720_repeats_2026-12-13/, 21/21): PHY at address 1, ID 0007 / C0F1 (LAN8720A rev 1), 00AA written and read back, 0000 restored; the turnaround samples read 00 except register 3 (10) on every run. Bench board: the black 'LAN8720 ETH Board', 2x7 right-angle header off the breadboard (F-F jumpers), rows from the VCC end: VCC, GND, MDC (edge-side pin) / MDIO (inner pin). addresses PHY 0 AND 1 (the PHYAD0 strap's two values); the judge wants one to answer 0007 / C0Fx and the mask register to read back 00AA then 0000.

### B6 I2S tone to the PCM5102A, LOOPED (HW-13) -- `i2s_tone`

Part: PCM5102A module (pins VIN, GND, LCK, DIN, BCK, SCK; back jumpers H1L FLT, H2L DEMP, H3L XSMT, H4L FMT -- check the labels on your board). Placement: module in rows 40-45.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | push-pull out, uo_out[1] | BCK (M) | 0 |
| 2 | J11 pin 4 (A20) (F) | push-pull out, uo_out[2] | DIN (M) | 1 |
| 3 | sniffer CLK (AA20) (F) | push-pull out, uo_out[3] | LCK (= WS) (M) | 2 |
| 4 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: VIN <- J11 pin 2 (3V3); GND <- J11 pin 1.
- **Pull-ups**: none.
- **Also**: SCK -> GND (the module's SCK pad bridged to GND, or a jumper SCK to the GND row): the DAC's 3-wire PLL mode
- **Also**: jumpers: FMT (H4L) = L (I2S), XSMT (H3L) = H (unmuted), FLT (H1L) = L, DEMP (H2L) = L
- **Also**: earbuds / an amplifier on the 3.5 mm jack, LOW volume first
- **Before power**: first power-up: the module alone on J11 3V3, nothing else connected: the board's 3V3 must stay up (the board's power LED) -- no hidden short.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/i2s_tone/config.json --record fpga/bench/switchboard/records/i2s_tone_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/i2s_tone/config.json --record <that record>`.
- **Notes**: PASSED 12-13: capture judge 864 words (records/i2s_tone_2026-12-13.json, captures/i2s_tone_2026-12-13.dsl); HEARD over a 30.0 s loop (records/i2s_tone_2026-12-13_heard.json). First power-up from the Pico 3V3 alone: LED on, Pico alive. The bench module: 6-pin header in the breadboard (VIN GND LCK DIN BCK SCK), SCK jumpered to GND; the 9 side holes need no pins (H1L-H4L set FLT/DEMP/XSMT/FMT). 48.08 kHz (BCK 1.538 MHz = 32 fS): the PLL mode has no 8 kHz entry (TI SLAS859C Table 11), so the 8 kHz `i2s` config can only be judged on the DSLogic. A 1 kHz square wave at -18 dBFS; the run loops (--seconds, default 30).

### B7 NEC IR TX, the whole frame on the 38 kHz carrier (HW-12) -- `nec_carrier_full`

Part: TSAL6200 IR LED (long lead = anode) + TSOP38238 receiver (pins, facing the dome: 1 OUT, 2 GND, 3 VS). Placement: LED in rows 60-61, TSOP in rows 63-65 facing the LED from 5-20 cm (or on another breadboard).

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 4 (A20) (F) | push-pull out, uo_out[1] | 270 ohm -> LED anode (row 60); LED cathode (row 61) -> GND (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: TSOP VS <- J11 pin 2 (3V3) through 100 ohm, with 0.1 uF from VS to GND at the TSOP (its datasheet's supply filter); TSOP GND <- J11 pin 1.
- **Pull-ups**: none (the TSOP's output has its own pull-up to VS).
- **Also**: LED RESISTOR, the calculation: (3.3 V - ~1.2 V LED forward drop at under 10 mA) / 270 ohm = 7.8 mA <= the pad's 8 mA (DRIVE 8). Range at 8 mA: tens of cm, enough for the desk
- **Also**: DSLogic: probe 0 on J11 A20 (the carrier), probe 1 on the TSOP OUT (row 63): the capture judge reads probe 0; probe 1 is the receiver's view (active LOW)
- **Before power**: TSOP VS from J11 3V3 only.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/nec_carrier_full/config.json --record fpga/bench/switchboard/records/nec_carrier_full_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/nec_carrier_full/config.json --record <that record>`.
- **Notes**: 654 pushes: one whole frame (address 00, command 45) per run; repeat runs give repeat frames. A phone camera sees the LED flicker (most phone cameras see 940 nm).

### B7b NEC IR RECEIVE: the TSOP's output sampled by the chip (HW-12) -- `nec_rx`

Part: TSOP38238 (1 OUT, 2 GND, 3 VS) + the Pico 2 as the remote (fpga/bench/pico/ir_remote.py, its own IR LED on GP15 via 220 ohm). Placement: TSOP in rows 63-65; the Pico in rows 2-21, its LED in rows 25-26.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | input, uio[3] | TSOP OUT (row 63) (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: TSOP VS <- J11 pin 2 (3V3) via 100 ohm + 0.1 uF; TSOP GND <- J11 pin 1. The Pico from USB; Pico GND (row 19) joined to J11 pin 1 -- the ONLY Pico-board connection.
- **Pull-ups**: the TSOP's internal pull-up (to its VS = the board's 3V3): no resistor.
- **Also**: Pico: `mpremote connect COM4 exec "import ir_remote; ir_remote.main('frames', 40)"` (a frame every 108 ms), THEN `bench.py run` (a 279 ms window: two or three frames)
- **Also**: fault run: mode 'badrepeat' -- the part judge must report the bad repeat codes
- **Before power**: S1: the Pico's 3V3 is not connected to anything on the board side.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/nec_rx/config.json --record fpga/bench/switchboard/records/nec_rx_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/nec_rx/config.json --record <that record>`.
- **Notes**: the chip samples every 140.6 us (a quarter NEC unit); the PC decodes.

### B8 10BASE-T into a PC, LOOPED (HW-8) -- `10baset_loop`

Part: SparkFun 13021 MagJack breakout (RJ45 + magnetics); its TD+ / TD- pins per its silkscreen. Placement: breakout in rows 50-55.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 4 (A20) (F) | push-pull out, uo_out[1] | 220 ohm -> TD+ (series resistor in the breadboard row between) (M) | 0 |
| 2 | sniffer CLK (AA20) (F) | push-pull out, uo_out[2] | 220 ohm -> TD- (series resistor in the breadboard row between) (M) | 1 |
| 3 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: none: the magnetics are passive; the breakout's LEDs unconnected.
- **Pull-ups**: none. The TX centre tap (TCT, if the breakout brings it out) UNCONNECTED: the drive is DC-coupled through the pads, so a grounded / powered centre tap would short them.
- **Also**: GND of the breakout NOT needed (the transformer isolates); J11 GND only for the DSLogic
- **Also**: SERIES RESISTORS, the calculation (audit #4): TD+ and TD- are driven in opposite levels, so the current runs pad -> R -> winding -> R -> pad. Pad limit 8 mA (DRIVE 8): 2R >= 3.3 V / 8 mA = 412 ohm -> R = 220 ohm each (E12 above 206): I = 3.3 / 440 = 7.5 mA. Level at the PC: the cable + the PC's 100 ohm termination reflect ~100 ohm through the 1:1 transformer: 3.3 x 100 / (440 + 100) = 0.61 V peak differential. 802.3-2015 14.3.1.3.2: a receiver must REJECT below 300 mV peak; a compliant TX is 2.2-2.8 V into 100 ohm and the worst cable (11.5 dB) leaves ~0.58 V, so 0.61 V on a short cable is at the floor a compliant receiver must accept -- marginal by design; keep the cable short
- **Also**: the RJ45 to the PC's port; the PC's port set to 10 Mb/s half duplex if it lets you; Wireshark on that interface, capture filter `ether proto 0x88b5`
- **Before power**: no voltage source on the MagJack side; nothing to check.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/10baset_loop/config.json --record fpga/bench/switchboard/records/10baset_loop_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/10baset_loop/config.json --record <that record>`.
- **Notes**: the frame every 16 ms with an NLP each period (link pulses 8-24 ms apart, so the NIC brings the link up). Judge on the PC: Wireshark shows the frame dest ff:ff:ff:ff:ff:ff src 02:00:00:00:00:01 type 88b5 with a good FCS; on the DSLogic: capture_judge.

### B9 UART receive at 0 / +-3 % baud from the Pico (HW-15) -- `uartrx`

Part: the Pico 2 (fpga/bench/pico/uart_sender.py: PIO UART, 115200 x (1 + err)). Placement: the Pico in rows 2-21.

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | input, uio[3] | 1 kohm -> Pico GP0 (pin 1, row 2) (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: the Pico from USB; Pico GND (pin 3, left row 4) joined to J11 pin 1.
- **Pull-ups**: none (the Pico drives the line; the chip pin is IN).
- **Also**: `mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=3, seconds=30)"`, then `bench.py run` while it sends (once per offset: 0, +3, -3)
- **Also**: faults: mode 'badstop' (one framing error per 50 frames: the stop byte shows it), mode 'break'
- **Before power**: S1.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/uartrx/config.json --record fpga/bench/switchboard/records/uartrx_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/uartrx/config.json --record <that record>`.
- **Notes**: +-5 % is the recovered receive's (test/run_recv.py) claim, not this 8N1 program's (certified -3..+3 %): a +-5 % run here is expected to fail and is recorded as such.

### B9b UART receive with CLOCK RECOVERY at 0 / +-3 / +-5 % (HW-15) -- `uartrec`

Part: the Pico 2 (fpga/bench/pico/uart_sender.py, gap=30). Placement: the Pico in rows 2-21 (the B9 wiring).

| Wire | Board end (jumper end) | Mode, chip pin | Module end | DSLogic probe |
|---|---|---|---|---|
| 1 | J11 pin 3 (B20) (F) | input, uio[3] | 1 kohm -> Pico GP0 (pin 1, row 2) (M) | 0 |
| 2 | J11 pin 1 GND (F) | - | module GND (M) | DSLogic GND |

- **Power**: the Pico from USB; Pico GND (pin 3, left row 4) joined to J11 pin 1.
- **Pull-ups**: none (the Pico drives the line; the chip pin is IN).
- **Also**: `mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=5, seconds=30, gap=30)"` then `bench.py run`; once per offset 0, +3, -3, +5, -5
- **Also**: faults: mode 'badstop' (one framing error per 50 frames), mode 'break' (a 00 frame with stop 0, then the pattern resumes)
- **Before power**: S1.
- **Safety**: S1: the Pico's 3V3 (row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Run**: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/uartrec/config.json --record fpga/bench/switchboard/records/uartrec_<date>.json --prog-log <program log>`; capture: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/uartrec/config.json --record <that record>`.
- **Notes**: run_recv's recovered receive (lane 1); the chip pushes 3 bytes a frame, so the sender's gap is 30 bits.

<!-- WIRING-SHEETS END -->
