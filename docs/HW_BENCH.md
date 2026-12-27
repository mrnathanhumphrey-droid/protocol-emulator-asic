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
parts list and the v1 bench record. Build commands and the timing log stay in [FPGA_BRINGUP.md](dev/FPGA_BRINGUP.md);
this file is what is on the bench, how it is wired, and the order it is used in.

**Nothing on silicon yet.** Every hardware result so far is the chip's RTL on an FPGA at the chip's own
60 MHz clock: the v1 witnesses on the bring-up glue (`fpga/rtl/pe_fpga_core.v`), and every switchboard
result since 12-10 on the switchboard glue (`fpga/rtl/pe_bench_core.v`).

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
switchboard bitstream routes any chip pin to any of the 8 (docs/dev/BENCH_SWITCHBOARD.md).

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
| 15 | v2.1 PIT | **Pulse-width capture** (EN_PITW: the capture prescaler, SNIFF byte 2, and the width class; 12-14) | SNIFF on uio[3]; results read back with the glue's `B` | (a) LOOPBACK: the glue's own generator (GEN) on AA20, nothing wired; (b) the Pico's PIO pulses (pulse_sweep.py) on J11 B20 | the reported widths (BIN means, VAL Wmin / Wmax / Tmin, in ticks of 2^s cycles) within 1 tick (loopback; and byte-exact to the simulation's record) or 1 + (2 + W x 100 ppm) / 2^s ticks (Pico) | - | the separation boundary (b = 1.5 a + 1 tick vs exactly 1.5 a), the boundary at the Pico's resolution (63 vs 57 ticks at s = 3), overflow (3 ms servo at s = 0: no claim; at s = 1: VAL), below one tick (s = 6: no claim). Status: docs/HW_VALIDATION_PLAN.md section 6 (B19-B22 PASS on HW-SB4 12-14) |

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
| 16 | Manchester (IEEE 802.3) TX, A / B differential, 10 Mb/s and 1 Mb/s, looped (B28 `manch10` / B28b `manch1`, 12-25) | new | `test/run_manch.py`'s image unchanged (`fpga/sim/bench_progs.Manch10` / `Manch1`) | none: the DSLogic on J11 A20 + sniffer CLK | **PASS 12-26, HW-SB6, both rates** (manch10 / manch1_2026-12-26_hwsb6). As built: arms `manch10`, `manch1` + must-fires `manch_thomas`, `manch_skew` (`fpga/sim/run_bench_core.py`); export, then the §9 sheet (`fpga/host/wiring.py`); judge = `capture_judge.py` `manch10` / `manch1` |
| 17 | IRIG-B (B00x) + 1PPS from the chip, locked once to a reference PPS (B29 `irig`, 12-25) | new | `test/run_irig.py`'s engine + frame, with a 1 ms unit marker for the EDGE-PACED feed (`fpga/sim/bench_progs.IrigB`) | the Pico 2 as the reference PPS (`fpga/bench/pico/pps_source.py`, GP15 -> 330 ohm -> J11 B20) | **PASS 12-26, HW-SB6** (irig_2026-12-26_hwsb6). As built: arms `irig_sim`, `irig_real` + must-fires `irig_short`, `irig_bad`; PEER 25 in `tb_bench_core.v`; export, then the §9 sheet; judge = `capture_judge.py` `irig`. The bench run: 3 consecutive frames (340 12:34:56 / :57 / :58), 3 PPS pulses, the lock latency, the chip-vs-Pico drift (ppm) |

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

Every sheet is wired from a CLEAR board (§8: all jumpers off first). Per setup: the row map (what goes in each breadboard row), then ONE table in J11 order -- J11 pin 1 (GND, the board edge), 2 (3V3), 3 (B20), 4 (A20), then the sniffer pins -- board pin -> breadboard row -> part pin, then every jumper and resistor by row.

- **Breadboard**: rows 1-63 only. Columns a-e of a row are ONE node, f-j ANOTHER (the centre gap). Parts go in rows 23-56, one part per row; put every leg and wire of those rows in the LEFT half (a-e). Rows 57-63: the VCHECK block only (rule S3).
- **The Pico 2** straddles the gap in rows 2-21, pin 1 (GP0) at row 2 column c. LEFT pins 1-20 in column c, row = pin + 1, wire into hole a or b. RIGHT pins 21-40 in column h, row = 42 - pin, wire into hole i or j. So GP0 = LEFT row 2, GND (pin 3) = LEFT row 4, GND (pin 18) = LEFT row 19, GP14 = LEFT row 20, GP15 = LEFT row 21; GP16 = RIGHT row 21, GP17 = RIGHT row 20, GND (pin 23) = RIGHT row 19, VBUS = RIGHT row 2, 3V3 (pin 36) = RIGHT row 6 -- never wired to the board (S1).
- **Jumper ends**: FEMALE on J11 and on the sniffer, MALE in a breadboard row. M-F jumpers to a module off the breadboard.
- **The pads' pull-down**: every switchboard pad is PULLDOWN (68-330 uA at 3.3 V: as strong as 10 kohm). A weak, open-collector or internal-pull-up driver into a chip INPUT gets 4.7 kohm to J11 3V3 (2.24 V even then); B7b's TSOP needed it.
- **Pico commands**: copy the script with `mpremote connect COM4 cp`, then start it with `mpremote connect COM4 exec`: the Pico goes FIRST (it waits, or sends for a set time), then `bench.py run` in a second PowerShell window inside that time.
- **DSView**: threshold 1.5 V for the 3.3 V lines; the rate and depth are on each sheet (10 MHz for a protocol decode, 100 MHz for carrier / edge timing; 5M samples at 10 MHz = 0.5 s covers the 279.6 ms runs). Save the `.dsl` only (§8).
- **VCHECK (rule S3)**: the VCHECK block (rows 57-63, nothing else in them): a jumper from the line's row to row 57; R from row 57 to row 60 and an equal R from row 60 to row 63; jumper row 60 -> Pico GP26 (pin 31, RIGHT row 11, hole i/j); jumper row 63 -> Pico GND (pin 38, RIGHT row 4, hole i/j); a jumper from the module's GND row to row 63; then `mpremote connect COM4 run fpga/bench/pico/vcheck.py`; take the block out again before the pad's jumper goes on. R = 10 kohm (a driven line); R = 100 kohm (a line with a PULL-UP: a 10k pair loads it with 20 kohm, and a 10k pull-up to 5 V would then read 3.3 V -- the wrong verdict).

### 10BASE-T HELLO (12-20, the video): the chip sends a readable message in every frame to the PC's NIC; Wireshark shows it -- `eth_hello`

Part: SparkFun 13021 MagJack breakout (RJ45 + magnetics) OFF the breadboard on the desk; M-F jumpers from rows 29 / 35 to its header pins P2 (TD+) / P1 (TD-) -- the header is silkscreened SH G- G+ Y- Y+ P8..P1, no TD labels; P n = jack pin n; P2 = TD+ / P1 = TD- found on the bench 12-20 (the reverse gave link but 0 frames).

| Row | What goes in it |
|---|---|
| 26 | J11 A20's jumper + 220 ohm (TD+ leg, pad side) |
| 29 | 220 ohm (TD+ leg) + M-F jumper to the breakout's P2 (TD+) |
| 32 | sniffer CLK's jumper + 220 ohm (TD- leg, pad side) |
| 35 | 220 ohm (TD- leg) + M-F jumper to the breakout's P1 (TD-) |
| 38 | GND for the DSLogic only |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 38 | the DSLogic's GND only (the breakout's GND is NOT wired: the transformer isolates) | - |
| 2 | J11 pin 4 (A20, the inner pin) | row 26 | 220 ohm -> TD+ | uo_out[1], push-pull out |
| 3 | sniffer CLK (AA20) | row 32 | 220 ohm -> TD- | uo_out[2], push-pull out |

- **Plus, on the breadboard**:
  - 220 ohm: row 26 -> row 29  (TD+ series resistor)
  - 220 ohm: row 32 -> row 35  (TD- series resistor)
  - M-F jumper: row 29 -> the breakout's P2 (TD+)
  - M-F jumper: row 35 -> the breakout's P1 (TD-)
- **DSLogic** (threshold 1.5 V; none needed (B8 passed on the capture; the judge here is Wireshark)): probe 0 -> row 26, probe 1 -> row 32, GND -> row 38.
- **Run, in this order**:
  1. the RJ45 to the PC's port (as B8 run 3); Wireshark on that interface, display filter `eth.type == 0x88b5`; the screen recorder on
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/eth_hello/config.json --seconds 60 --record fpga/bench/switchboard/records/eth_hello_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/eth_hello/config.json --record <that record>`.

- **Power**: none: the magnetics are passive; the breakout's LEDs unconnected.
- **Pull-ups**: none. The TX centre tap (TCT, if the breakout brings it out) UNCONNECTED: the drive is DC-coupled through the pads, so a grounded / powered centre tap would short them.
- **Before power**: no voltage source on the MagJack side.
- **Before power**: SERIES RESISTORS, the calculation (audit #4): TD+ and TD- are driven in opposite levels, so the current runs pad -> R -> winding -> R -> pad. Pad limit 8 mA: 2R >= 3.3 V / 8 mA = 412 ohm -> 220 ohm each (7.5 mA). At the PC: 3.3 x 100 / (440 + 100) = 0.61 V peak differential -- at the floor a compliant receiver must accept (802.3-2015 14.3.1.3.2): keep the cable short.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: NO wiring change from `10baset_loop` (B8, PASSED HW-SB5 12-20 run 3). The payload = bench_progs.EthHello.MESSAGE, space-padded to 46 bytes; the FCS computed on chip.

### AV DEMO (12-21, the video): the chip plays a 500 Hz tone through the PCM5102A AND drives the DMX light, at the same time, one looped run -- `av_jump`

Part: TWO PARTS. (1) the PCM5102A module exactly as `i2s_tone` (B6): its 6-pin header VIN GND LCK DIN BCK SCK in rows 40-45 (the 9 side holes need no pins: H1L-H4L set FLT / DEMP / XSMT / FMT). (2) ONE MAX3485 board 'RS485 V2.05' as `dmx` (B27) (5-pin header EN, VCC, RXD, TXD, GND -- labels from the CONTROLLER's side: RXD = data IN; 3-pin header GND, A, B), OFF the breadboard, its RXD (DI) now from AB18 (the sniffer DAT0), not J11 A20; a FEMALE 3-pin XLR into the light's DMX IN: 1 = GND, 2 = Data- (module B), 3 = Data+ (module A). The light on its own wall power, DMX address 001.

| Row | What goes in it |
|---|---|
| 25 | 3V3 node: the jumper from row 40 + module VCC + module EN (EN high = always talk) |
| 28 | GND node: the jumper from row 41 + module GND (5-pin side) + the XLR's pin 1 wire |
| 31 | the chip's DMX data: AB18's jumper (sniffer DAT0) + module RXD (its DI) + DSLogic probe 3 |
| 40 | VIN |
| 41 | GND |
| 42 | LCK (= WS) |
| 43 | DIN |
| 44 | BCK |
| 45 | SCK |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 41 | GND | - |
| 2 | J11 pin 2 3V3 | row 40 | VIN | - |
| 3 | J11 pin 3 (B20) | row 44 | BCK | uo_out[1], push-pull out |
| 4 | J11 pin 4 (A20, the inner pin) | row 43 | DIN | uo_out[2], push-pull out |
| 5 | sniffer CLK (AA20) | row 42 | LCK | uo_out[3], push-pull out |
| 6 | sniffer DAT0 (AB18) | row 31 | module RXD (DI) | uio[5], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 45 -> row 41  (SCK to GND: the DAC's 3-wire PLL mode)
  - jumper: row 40 -> row 25  (3V3 to the MAX3485 node (module VCC + EN))
  - jumper: row 41 -> row 28  (GND to the MAX3485 node (module GND + XLR pin 1))
  - wire: module A -> XLR pin 3  (Data+ (not on the breadboard))
  - wire: module B -> XLR pin 2  (Data- (not on the breadboard))
- **DSLogic** (threshold 1.5 V; optional (both halves sim-passed in one run): THRESHOLD 1.5 V, 100 MHz, 1M samples, probes 0-3): probe 0 -> row 44, probe 1 -> row 43, probe 2 -> row 42, probe 3 -> row 31, GND -> row 41.
- **Run, in this order**:
  1. the light ON (wall power), its menu at DMX address 001 (A001); earbuds / the amplifier on the 3.5 mm jack, LOW volume first
  2. run 1, jump (the base): `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/av_jump/config.json --seconds 120 --record fpga/bench/switchboard/records/av_jump_<date>.json --prog-log <program log>`
  3. run 2, gradient: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/av_gradient/config.json --seconds 120 --record fpga/bench/switchboard/records/av_gradient_<date>.json --prog-log <program log>`
  4. run 3, red: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/av_red/config.json --seconds 120 --record fpga/bench/switchboard/records/av_red_<date>.json --prog-log <program log>`
  5. run 4, blue: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/av_blue/config.json --seconds 120 --record fpga/bench/switchboard/records/av_blue_<date>.json --prog-log <program log>`
  6. run 5, white: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/av_white/config.json --seconds 120 --record fpga/bench/switchboard/records/av_white_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/av_jump/config.json --record <that record>`.

- **Power**: VIN (row 40) <- J11 pin 2 (3V3); GND (row 41) <- J11 pin 1 (as `i2s_tone`); the MAX3485 from rows 40 / 41 by two jumpers (rows 25 / 28); the light from the wall, its DMX ground only shared (XLR pin 1).
- **Pull-ups**: none: every chip pin push-pull; the MAX3485 has its own 120 ohm and bias resistors. Module TXD and its 3-pin GND: nothing. Rows 26-27, 29-30, 32-39 empty.
- **Before power**: first power-up: both modules on J11 3V3, nothing else connected: the board's 3V3 must stay up (its power LED) -- no hidden short.
- **Before power**: PCM5102A jumpers: FMT (H4L) = L (I2S), XSMT (H3L) = H (unmuted), FLT (H1L) = L, DEMP (H2L) = L.
- **Before power**: the MAX3485's EN on row 25 (3V3): EN low would make it listen, and nothing reaches the light.
- **Before power**: XLR pin 3 from the module's A, pin 2 from its B (swapped = inverted data, the light ignores it).
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: ONE image (bench_progs.AvDemo): lane 0 = I2STone's I2S lane (48.08 kHz, BCK 1.538 MHz), the tone 500.8 Hz square at -24.1 dBFS (96 frames a period); lane 1 = DMX on uio[5] -> AB18: BREAK 100 us, MAB 13 us, the start code + 40 channels, one frame a loop (break-to-break 1.997 ms, ~500 frames a second). The loop = 119,808 cycles, 384 I2S + 41 DMX feed entries. Channels from address 1 (dimmer, R, G, B, strobe, mode, speed): jump 255 0 0 0 0 185 128 (mode 161-210, the light's own colour jumps), gradient 255 0 0 0 0 85 128, red 255 255 0 0 0 0 0, blue 255 0 0 255 0 0 0, white 255 255 255 255 0 0 0. The same image for all five; only the DMX bytes differ. The colour check is a PHONE PHOTO per run.

### B1 SPI flash JEDEC ID (HW-10) -- `spiflash`

Part: Winbond W25Q128JV on the bench's 6-pin breakout: silkscreen VCC, CS, D0, GND, SLK, D1 (D0 = DO, D1 = DI); /WP and /HOLD tied on the breakout. Its six pins in rows 25-30 in that order -- check the order against the silkscreen before plugging it in.

| Row | What goes in it |
|---|---|
| 25 | breakout VCC |
| 26 | breakout CS (/CS) |
| 27 | breakout D0 (= DO, the flash's data OUT) |
| 28 | breakout GND |
| 29 | breakout SLK (= CLK) |
| 30 | breakout D1 (= DI, the flash's data IN) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 28 | GND | - |
| 2 | J11 pin 2 3V3 | row 25 | VCC | - |
| 3 | J11 pin 3 (B20) | row 29 | SLK (CLK) | uo_out[1], push-pull out |
| 4 | J11 pin 4 (A20, the inner pin) | row 30 | D1 (DI) | uo_out[2], push-pull out |
| 5 | sniffer CLK (AA20) | row 26 | CS | uo_out[3], push-pull out |
| 6 | sniffer DAT0 (AB18) | row 27 | D0 (DO) | uio[0], input |

- **Plus, on the breadboard**:
  - 10 kohm: row 26 -> row 25  (/CS pull-up: the part stays deselected while the pad is OFF; B1b needs it, harmless for B1)
- **DSLogic** (threshold 1.5 V; 100 MHz, 1M samples (10 ms; start it, then the run)): probe 0 -> row 29, probe 1 -> row 30, probe 2 -> row 26, probe 3 -> row 27, GND -> row 28.
- **Run, in this order**:
  1. DSView: arm the capture
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/spiflash/config.json --record fpga/bench/switchboard/records/spiflash_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/spiflash/config.json --record <that record>`.

- **Power**: VCC (row 25) <- J11 pin 2 (3V3); GND (row 28) <- J11 pin 1.
- **Pull-ups**: the 10k on /CS only.
- **Before power**: the part runs at 2.7-3.6 V: J11 3V3 only.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: PASSED 12-11 and on HW-SB4 12-14 (records/spiflash1_2026-12-11.json, records/spiflash_2026-12-14_hwsb4.json).

### B10 CAN receive + OUR ACK at 500 kbit/s (HW-9): the ACK run (dongle NORMAL), then the fault runs (dongle LISTEN-ONLY, the Pico as a second node) -- `can_ack`

Part: SN65HVD230 module(s) (3.3 V: VCC, GND, D = TXD, R = RXD, CANH, CANL; maybe Rs; check for an on-board 120 ohm) OFF the breadboard, M-F jumpers from their pins to the rows; the USB-CAN dongle (its CANH / CANL / GND screw terminals: a jumper's bare male end in each).

**Setup 1 -- THE ACK RUN: the chip's transceiver (module 1) + the dongle in NORMAL mode.**

| Row | What goes in it |
|---|---|
| 25 | 3V3 node: J11 pin 2; module 1 VCC (M-F) |
| 26 | GND node: J11 pin 1; module 1 GND (M-F); the dongle's GND terminal if it has one |
| 27 | TXD node: J11 B20's jumper; module 1 D (= TXD / CTX, M-F) |
| 28 | RXD node: J11 A20's jumper; module 1 R (= RXD / CRX, M-F) |
| 29 | CANH node: module 1 CANH; the dongle's CANH |
| 30 | CANL node: module 1 CANL; the dongle's CANL |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 26 | GND node | - |
| 2 | J11 pin 2 3V3 | row 25 | 3V3 node (module VCC) | - |
| 3 | J11 pin 3 (B20) | row 27 | module 1 D (TXD) | uio[2], push-pull out |
| 4 | J11 pin 4 (A20, the inner pin) | row 28 | module 1 R (RXD) | uio[3], input |

- **Plus, on the breadboard**:
  - 4.7 kohm: row 27 -> row 25  (TXD pull-up: keeps module 1's D recessive while the pad is OFF (see Pull-ups))
  - jumper: module 1 Rs (if it has one) -> row 26  (Rs to GND: high-speed slope)
  - 120 ohm: row 29 -> row 30  (ONLY if module 1 has no on-board 120 ohm (two terminators in all: module 1's and the dongle's, switched ON))
- **DSLogic** (threshold 1.5 V; 10 MHz, 5M samples (0.5 s >= the 279.6 ms run)): probe 0 -> row 27, probe 1 -> row 28, GND -> row 26.
- **Run, in this order**:
  1. the dongle's software: 500 kbit/s, NORMAL mode (not listen-only), sending ID 123h DLC 2 data A5 5A every 10 ms (it retries without an ACK: that is expected until the run)
  2. DSView: arm the capture
  3. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/can_ack/config.json --record fpga/bench/switchboard/records/can_ack_<date>.json --prog-log <program log>`
  4. the validation: the dongle's TX-OK count rises during the run's 279.6 ms (the chip's ACK); outside the run it counts ACK errors
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/can_ack/config.json --record <that record>`.

**Setup 2 -- THE PICO RUNS (config `can_frames`: 'ok', then the faults): the dongle LISTEN-ONLY, the Pico 2 (fpga/bench/pico/can_frames.py) through a SECOND SN65HVD230 (module 2) on the same bus.**

| Row | What goes in it |
|---|---|
| 25 | 3V3 node: J11 pin 2; module 1 VCC; module 2 VCC (both M-F; J11 3V3, NEVER the Pico's: S1) |
| 26 | GND node: J11 pin 1; module 1 GND; module 2 GND; the dongle's GND if any; jumper from Pico GND |
| 27 | TXD node: J11 B20's jumper; module 1 D (M-F) |
| 28 | RXD node: J11 A20's jumper; module 1 R (M-F) |
| 29 | CANH node: module 1 CANH; module 2 CANH; the dongle's CANH |
| 30 | CANL node: module 1 CANL; module 2 CANL; the dongle's CANL |
| 31 | module 2 D (M-F) + jumper from Pico GP2 |
| 32 | module 2 R (M-F) + jumper to Pico GP3 |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 26 | GND node | - |
| 2 | J11 pin 2 3V3 | row 25 | 3V3 node (module VCC) | - |
| 3 | J11 pin 3 (B20) | row 27 | module 1 D (TXD) | uio[2], push-pull out |
| 4 | J11 pin 4 (A20, the inner pin) | row 28 | module 1 R (RXD) | uio[3], input |

- **Plus, on the breadboard**:
  - 4.7 kohm: row 27 -> row 25  (TXD pull-up: keeps module 1's D recessive while the pad is OFF (see Pull-ups))
  - 4.7 kohm: row 31 -> row 25  (module 2's D recessive until can_frames drives GP2 (the Pico pin idles with its own pull-down))
  - jumper: row 5 LEFT (Pico pin 4 GP2; hole a/b) -> row 31  (Pico GP2 (CAN TX) -> module 2 D)
  - jumper: row 6 LEFT (Pico pin 5 GP3; hole a/b) -> row 32  (Pico GP3 (CAN RX) <- module 2 R. LEFT row 6: the RIGHT row 6 is the Pico's 3V3 (S1))
  - jumper: row 4 LEFT (Pico pin 3 GND; hole a/b) -> row 26  (Pico GND to the GND node)
  - jumper: each module's Rs (if any) -> row 26
  - 120 ohm terminators: row 29 -> row 30  (two in all: if both modules carry a 120 ohm, switch the dongle's OFF; else one 120 ohm from row 29 to row 30 and the dongle's ON)
- **DSLogic** (threshold 1.5 V; 10 MHz, 5M samples (0.5 s)): probe 0 -> row 27, probe 1 -> row 28, GND -> row 26.
- **Run, in this order**:
  1. the dongle's software: 500 kbit/s, LISTEN-ONLY (it must not ACK the Pico's frames)
  2. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/can_frames.py :can_frames.py`
  3. start the Pico FIRST: `mpremote connect COM4 exec "import can_frames; can_frames.main('ok', 1000)"` -- ID 123h A5 5A every ~10 ms for ~10 s
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/can_frames/config.json --record fpga/bench/switchboard/records/can_frames_<date>_ok.json --prog-log <program log>` -- within the ~10 s
  5. the Pico prints `ACK yes` for the ~25 frames inside the run's 279.6 ms (the chip's ACK) and `ACK no ... *** UNEXPECTED` for the rest (nothing ACKs outside the run): the result is the block of `ACK yes` lines + the record
- **Fault run `badcrc`**: the Pico: `mpremote connect COM4 exec "import can_frames; can_frames.main('badcrc', 1000)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/can_frames/config.json --fault badcrc --record fpga/bench/switchboard/records/can_frames_<date>_badcrc.json --prog-log <program log>`. Expect: a data bit flipped after the CRC: NO `ACK yes` at all.
- **Fault run `stuff`**: the Pico: `mpremote connect COM4 exec "import can_frames; can_frames.main('stuff', 1000)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/can_frames/config.json --fault stuff --record fpga/bench/switchboard/records/can_frames_<date>_stuff.json --prog-log <program log>`. Expect: 6 equal bits: NO `ACK yes`.
- **Fault run `fast`**: the Pico: `mpremote connect COM4 exec "import can_frames; can_frames.main('fast', 1000)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/can_frames/config.json --fault fast --record fpga/bench/switchboard/records/can_frames_<date>_fast.json --prog-log <program log>`. Expect: +1.5 % bit rate: still ACKed (resync).
- **Fault run `slow`**: the Pico: `mpremote connect COM4 exec "import can_frames; can_frames.main('slow', 1000)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/can_frames/config.json --fault slow --record fpga/bench/switchboard/records/can_frames_<date>_slow.json --prog-log <program log>`. Expect: -1.5 % bit rate: still ACKed.
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/can_frames/config.json --record <that record>`.

- **Power**: each module's VCC (row 25) <- J11 pin 2 (3V3); GND (row 26) <- J11 pin 1; the dongle from the PC's USB.
- **Pull-ups**: 4.7 kohm from TXD (row 27) to 3V3: while the chip is held the pad is OFF with its pull-down (68..330 uA at 3.3 V, as strong as 10 kohm); the SN65HVD230's D needs VIH 2.0 V for recessive: 3.3 x 10 / (10 + 4.7) = 2.24 V >= 2.0 even then, where the old 10k gave only 1.65 V (a dominant bus while held). Driven low by the pad it costs 0.7 mA of the 8. RXD (row 28) needs none: R is push-pull.
- **Before power**: the modules are 3.3 V parts (SN65HVD230 VCC 3.0-3.6 V): J11 3V3 only.
- **Before power**: setup 2: the Pico on USB (powered) whenever the board is on: module 2's R drives GP3.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: the ACK program certifies under model/lane_cert.py form A at 500 k / 1 m (max 48 m). The fault runs use the `can_frames` config (bench.py --fault NAME: badcrc / stuff / fast / slow).

### B11 RS-485: TX with DE, back through a second transceiver (HW-11) -- `rs485`

Part: two MAX3485 boards marked 'RS485 V2.05' (MusRock 5-pack; chip MAX3485 ESA = 3.3 V), OFF the breadboard. 5-pin header EN, VCC, RXD, TXD, GND (RXD = the MIDDLE pin); 3-pin header GND, A, B. THE LABELS ARE FROM THE CONTROLLER'S SIDE: RXD = data INTO the board (the MAX3485's DI), TXD = data OUT (its RO); EN = DE and /RE together (high = talk). Each board carries its own 120 ohm and bias: no resistors. Tape on module 1 (the sender). F-F + M-M pairs from the module pins to the rows; A to A and B to B module to module (F-F).

| Row | What goes in it |
|---|---|
| 25 | 3V3 node: J11 pin 2; module 1 VCC; module 2 VCC |
| 27 | GND node: J11 pin 1; module 1 GND; module 2 GND; module 2 EN (module 2 only ever listens) |
| 29 | the chip's data: J11 B20's jumper + module 1 RXD (its input) |
| 31 | the data back: module 2 TXD (its output) + J11 A20's jumper |
| 33 | the chip's on/off: the sniffer CLK's jumper + module 1 EN |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 27 | GND node | - |
| 2 | J11 pin 2 3V3 | row 25 | 3V3 node | - |
| 3 | J11 pin 3 (B20) | row 29 | module 1 RXD (DI) | uo_out[0], push-pull out |
| 4 | J11 pin 4 (A20, the inner pin) | row 31 | module 2 TXD (RO) | uio[3], input |
| 5 | sniffer CLK (AA20) | row 33 | module 1 EN (DE + /RE) | uo_out[1], push-pull out |

- **DSLogic** (threshold 1.5 V; THRESHOLD 1.5 V, 100 MHz, 1M samples (10 ms; the run is 2.3 ms), probes 0, 1, 2 only, trigger probe 2 (EN) RISING, pre-trigger 10 %): probe 0 -> row 29, probe 1 -> row 31, probe 2 -> row 33, GND -> row 27.
- **Run, in this order**:
  1. DSView: arm the triggered capture (settings above)
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/rs485/config.json --record fpga/bench/switchboard/records/rs485_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/rs485/config.json --record <that record>`.

- **Power**: both VCC (row 25) <- J11 pin 2 (3V3); both GND (row 27) <- J11 pin 1; both LEDs on.
- **Pull-ups**: none to add: module 2's TXD (RO) is push-pull; the boards' own 120 ohm + bias resistors. Module 1 TXD, module 2 RXD and both 3-pin GND pins: nothing. Rows 26, 28, 30, 32 empty (room to work).
- **Before power**: both module LEDs on; module 2 EN on GND (row 27), NEVER on row 33: on 33 both boards talk at once and module 2 stops listening (12-17 runs 3-4: the data back high between messages, low during them).
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: message 52 53 34 38, 3 times; DE leads the start bit by one bit (the FIRST message by 668 cycles: the locked RTL's, sim and board agree) and falls at the last stop bit's end. PASSED on HW-SB5 12-17 (run 5): 12 / 12 frames. Runs 1-2: the labels read backwards; runs 3-4: module 2 EN on the on/off row.

### B12 SPI target, the PICO_SPI_SCK / _TCSS WITNESS at 1 MHz, mode 0, MISO only (12-20) -- `spitgt_1m`

Part: the Pico 2 (fpga/bench/pico/spi_master.py), its RIGHT-side pins GP16-GP20; one 330 ohm in each of the five lines.

| Row | What goes in it |
|---|---|
| 24 | jumper from Pico GP18 (SCK) + 330 ohm |
| 27 | 330 ohm + the sniffer CLK's jumper (SCK) |
| 29 | jumper from Pico GP19 (MOSI) + 330 ohm |
| 32 | 330 ohm + the sniffer CMD's jumper (MOSI) |
| 34 | jumper from Pico GP17 (CS) + 330 ohm |
| 37 | 330 ohm + the sniffer DAT0's jumper (CS) |
| 39 | jumper from Pico GP16 (MISO) + 330 ohm |
| 42 | 330 ohm + the sniffer DAT1's jumper (MISO) |
| 44 | jumper from Pico GP20 (READY) + 330 ohm |
| 47 | 330 ohm + the sniffer DAT2's jumper (READY) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 RIGHT (Pico pin 23 GND; hole i/j) | Pico GND (pin 23) | - |
| 2 | sniffer CLK (AA20) | row 27 | SCK <- 330 <- Pico GP18 | uio[4], input |
| 3 | sniffer CMD (AB21, board 4.7k pull-up) | row 32 | MOSI <- 330 <- Pico GP19 | uio[5], input |
| 4 | sniffer DAT0 (AB18) | row 37 | CS <- 330 <- Pico GP17 | uio[6], input |
| 5 | sniffer DAT1 (AA18) | row 42 | MISO -> 330 -> Pico GP16 | uio[7], push-pull out |
| 6 | sniffer DAT2 (AB22) | row 47 | READY -> 330 -> Pico GP20 | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 18 RIGHT (Pico pin 24 GP18; hole i/j) -> row 24  (GP18 SCK)
  - 330 ohm: row 24 -> row 27
  - jumper: row 17 RIGHT (Pico pin 25 GP19; hole i/j) -> row 29  (GP19 MOSI)
  - 330 ohm: row 29 -> row 32
  - jumper: row 20 RIGHT (Pico pin 22 GP17; hole i/j) -> row 34  (GP17 CS)
  - 330 ohm: row 34 -> row 37
  - jumper: row 21 RIGHT (Pico pin 21 GP16; hole i/j) -> row 39  (GP16 MISO)
  - 330 ohm: row 39 -> row 42
  - jumper: row 16 RIGHT (Pico pin 26 GP20; hole i/j) -> row 44  (GP20 READY)
  - 330 ohm: row 44 -> row 47
- **DSLogic** (threshold 1.5 V; 100 MHz, 2M samples (20 ms >= the 13 ms run); probe 0 measures PICO_SPI_SCK): probe 0 -> row 27, probe 1 -> row 32, probe 2 -> row 37, probe 3 -> row 42, probe 4 -> row 47, GND -> row 19 RIGHT (Pico pin 23 GND; hole i/j).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/spi_master.py :spi_master.py` -- the 12-20 copy (sck_hz / spi_mode)
  2. start the Pico FIRST: `mpremote connect COM4 exec "import spi_master; spi_master.main('ok', sck_hz=1_000_000)"` -- it prints `SCK 1000000 Hz`; it waits up to 30 s for READY
  3. DSView: arm the capture (100 MHz, 2M samples)
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/spitgt_1m/config.json --record fpga/bench/switchboard/records/spitgt_1m_<date>_ok.json --prog-log <program log>` -- within the 30 s; the Pico prints 6 lines and `6/6 transactions read the chip's feed`; save the Pico's output beside the record as <record>_pico.log
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/spitgt_1m/config.json --record <that record>`.

- **Power**: the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1.
- **Pull-ups**: none to add: the Pico drives SCK / MOSI / CS push-pull, the chip drives MISO / READY (AB21's on-board 4.7k sits on MOSI: harmless).
- **Before power**: S1.
- **Before power**: every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: NO wiring change from `spitgt` (same five lines, 330 ohm each, same probes 0-4). The chip does not capture MOSI at 1 MHz (certified to 500 kHz): the PC stream is empty; MOSI is judged off the wire.

### B12 SPI target, the PICO_SPI_SCK / _TCSS WITNESS in mode 1 at 500 kHz (12-20) -- `spitgt_m1`

Part: the Pico 2 (fpga/bench/pico/spi_master.py), its RIGHT-side pins GP16-GP20; one 330 ohm in each of the five lines.

| Row | What goes in it |
|---|---|
| 24 | jumper from Pico GP18 (SCK) + 330 ohm |
| 27 | 330 ohm + the sniffer CLK's jumper (SCK) |
| 29 | jumper from Pico GP19 (MOSI) + 330 ohm |
| 32 | 330 ohm + the sniffer CMD's jumper (MOSI) |
| 34 | jumper from Pico GP17 (CS) + 330 ohm |
| 37 | 330 ohm + the sniffer DAT0's jumper (CS) |
| 39 | jumper from Pico GP16 (MISO) + 330 ohm |
| 42 | 330 ohm + the sniffer DAT1's jumper (MISO) |
| 44 | jumper from Pico GP20 (READY) + 330 ohm |
| 47 | 330 ohm + the sniffer DAT2's jumper (READY) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 RIGHT (Pico pin 23 GND; hole i/j) | Pico GND (pin 23) | - |
| 2 | sniffer CLK (AA20) | row 27 | SCK <- 330 <- Pico GP18 | uio[4], input |
| 3 | sniffer CMD (AB21, board 4.7k pull-up) | row 32 | MOSI <- 330 <- Pico GP19 | uio[5], input |
| 4 | sniffer DAT0 (AB18) | row 37 | CS <- 330 <- Pico GP17 | uio[6], input |
| 5 | sniffer DAT1 (AA18) | row 42 | MISO -> 330 -> Pico GP16 | uio[7], push-pull out |
| 6 | sniffer DAT2 (AB22) | row 47 | READY -> 330 -> Pico GP20 | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 18 RIGHT (Pico pin 24 GP18; hole i/j) -> row 24  (GP18 SCK)
  - 330 ohm: row 24 -> row 27
  - jumper: row 17 RIGHT (Pico pin 25 GP19; hole i/j) -> row 29  (GP19 MOSI)
  - 330 ohm: row 29 -> row 32
  - jumper: row 20 RIGHT (Pico pin 22 GP17; hole i/j) -> row 34  (GP17 CS)
  - 330 ohm: row 34 -> row 37
  - jumper: row 21 RIGHT (Pico pin 21 GP16; hole i/j) -> row 39  (GP16 MISO)
  - 330 ohm: row 39 -> row 42
  - jumper: row 16 RIGHT (Pico pin 26 GP20; hole i/j) -> row 44  (GP20 READY)
  - 330 ohm: row 44 -> row 47
- **DSLogic** (threshold 1.5 V; 100 MHz, 2M samples (20 ms >= the 13 ms run); probe 0 measures PICO_SPI_SCK): probe 0 -> row 27, probe 1 -> row 32, probe 2 -> row 37, probe 3 -> row 42, probe 4 -> row 47, GND -> row 19 RIGHT (Pico pin 23 GND; hole i/j).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/spi_master.py :spi_master.py` -- the 12-20 copy (sck_hz / spi_mode)
  2. start the Pico FIRST: `mpremote connect COM4 exec "import spi_master; spi_master.main('ok', spi_mode=1)"` -- it prints `SCK 500000 Hz ..., SPI mode 1`; it waits up to 30 s for READY
  3. DSView: arm the capture (100 MHz, 2M samples)
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/spitgt_m1/config.json --record fpga/bench/switchboard/records/spitgt_m1_<date>_ok.json --prog-log <program log>` -- within the 30 s; 6/6 as spitgt; save the Pico's output beside the record as <record>_pico.log
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/spitgt_m1/config.json --record <that record>`.

- **Power**: the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1.
- **Pull-ups**: none to add: the Pico drives SCK / MOSI / CS push-pull, the chip drives MISO / READY (AB21's on-board 4.7k sits on MOSI: harmless).
- **Before power**: S1.
- **Before power**: every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: NO wiring change from `spitgt`.

### B12 SPI target, the PICO_SPI_SCK_M1 / _TCSS_M1 WITNESS in mode 1 at 1 MHz, MISO only (12-24) -- `spitgt_m1_1m`

Part: the Pico 2 (fpga/bench/pico/spi_master.py), its RIGHT-side pins GP16-GP20; one 330 ohm in each of the five lines.

| Row | What goes in it |
|---|---|
| 24 | jumper from Pico GP18 (SCK) + 330 ohm |
| 27 | 330 ohm + the sniffer CLK's jumper (SCK) |
| 29 | jumper from Pico GP19 (MOSI) + 330 ohm |
| 32 | 330 ohm + the sniffer CMD's jumper (MOSI) |
| 34 | jumper from Pico GP17 (CS) + 330 ohm |
| 37 | 330 ohm + the sniffer DAT0's jumper (CS) |
| 39 | jumper from Pico GP16 (MISO) + 330 ohm |
| 42 | 330 ohm + the sniffer DAT1's jumper (MISO) |
| 44 | jumper from Pico GP20 (READY) + 330 ohm |
| 47 | 330 ohm + the sniffer DAT2's jumper (READY) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 RIGHT (Pico pin 23 GND; hole i/j) | Pico GND (pin 23) | - |
| 2 | sniffer CLK (AA20) | row 27 | SCK <- 330 <- Pico GP18 | uio[4], input |
| 3 | sniffer CMD (AB21, board 4.7k pull-up) | row 32 | MOSI <- 330 <- Pico GP19 | uio[5], input |
| 4 | sniffer DAT0 (AB18) | row 37 | CS <- 330 <- Pico GP17 | uio[6], input |
| 5 | sniffer DAT1 (AA18) | row 42 | MISO -> 330 -> Pico GP16 | uio[7], push-pull out |
| 6 | sniffer DAT2 (AB22) | row 47 | READY -> 330 -> Pico GP20 | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 18 RIGHT (Pico pin 24 GP18; hole i/j) -> row 24  (GP18 SCK)
  - 330 ohm: row 24 -> row 27
  - jumper: row 17 RIGHT (Pico pin 25 GP19; hole i/j) -> row 29  (GP19 MOSI)
  - 330 ohm: row 29 -> row 32
  - jumper: row 20 RIGHT (Pico pin 22 GP17; hole i/j) -> row 34  (GP17 CS)
  - 330 ohm: row 34 -> row 37
  - jumper: row 21 RIGHT (Pico pin 21 GP16; hole i/j) -> row 39  (GP16 MISO)
  - 330 ohm: row 39 -> row 42
  - jumper: row 16 RIGHT (Pico pin 26 GP20; hole i/j) -> row 44  (GP20 READY)
  - 330 ohm: row 44 -> row 47
- **DSLogic** (threshold 1.5 V; 100 MHz, 2M samples (20 ms >= the 13 ms run); probe 0 measures PICO_SPI_SCK): probe 0 -> row 27, probe 1 -> row 32, probe 2 -> row 37, probe 3 -> row 42, probe 4 -> row 47, GND -> row 19 RIGHT (Pico pin 23 GND; hole i/j).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/spi_master.py :spi_master.py` -- the 12-23 copy (sck_hz / spi_mode 0-3)
  2. start the Pico FIRST: `mpremote connect COM4 exec "import machine; machine.freq(160_000_000); import spi_master; spi_master.main('ok', sck_hz=1_000_000, spi_mode=1)"` -- it prints `SCK 1000000 Hz (SM at 4000000 Hz, 4 cycles a bit), SPI mode 1`; it waits up to 30 s for READY
  3. DSView: arm the capture (100 MHz, 2M samples)
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/spitgt_m1_1m/config.json --record fpga/bench/switchboard/records/spitgt_m1_1m_<date>_hwsb5_ok.json --prog-log <program log>` -- within the 30 s; the Pico prints 6 lines and `6/6 transactions read the chip's feed`; it ends `BENCH-RUN: PENDING-CAPTURE` (the chip side passed; PASS needs the capture); save the Pico's output beside the record as <record>_pico.log
  5. DSView: **save** the capture as `fpga/bench/switchboard/captures/spitgt_m1_1m_<date>_hwsb5_ok.dsl`
- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/spitgt_m1_1m_<date>_hwsb5_ok.dsl fpga/bench/switchboard/progs/spitgt_m1_1m/config.json --record fpga/bench/switchboard/records/spitgt_m1_1m_<date>_hwsb5_ok.json` -- it must print `CAPTURE-JUDGE spitgt_m1_1m: ... PASS`.

- **Power**: the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1.
- **Pull-ups**: none to add: the Pico drives SCK / MOSI / CS push-pull, the chip drives MISO / READY (AB21's on-board 4.7k sits on MOSI: harmless).
- **Before power**: S1.
- **Before power**: every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: NO wiring change from `spitgt` (same five lines, 330 ohm each, same probes 0-4). `machine.freq(160_000_000)` first: the SM's 4 MHz is then an exact divider (40); at the default 150 MHz it is 37.5 and the 12-23 spitgt_1m captures saw SCK low 490 ns / a 996 ns period. The chip does not capture MOSI at 1 MHz (certified to 500 kHz): the PC stream is empty; MOSI is judged off the wire.

### B12 SPI target, the Pico as master, MODE 2 (CPOL 1, CPHA 0) at 500 kHz (12-23) -- `spitgt_m2`

Part: the Pico 2 (fpga/bench/pico/spi_master.py), its RIGHT-side pins GP16-GP20; one 330 ohm in each of the five lines.

| Row | What goes in it |
|---|---|
| 24 | jumper from Pico GP18 (SCK) + 330 ohm |
| 27 | 330 ohm + the sniffer CLK's jumper (SCK) |
| 29 | jumper from Pico GP19 (MOSI) + 330 ohm |
| 32 | 330 ohm + the sniffer CMD's jumper (MOSI) |
| 34 | jumper from Pico GP17 (CS) + 330 ohm |
| 37 | 330 ohm + the sniffer DAT0's jumper (CS) |
| 39 | jumper from Pico GP16 (MISO) + 330 ohm |
| 42 | 330 ohm + the sniffer DAT1's jumper (MISO) |
| 44 | jumper from Pico GP20 (READY) + 330 ohm |
| 47 | 330 ohm + the sniffer DAT2's jumper (READY) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 RIGHT (Pico pin 23 GND; hole i/j) | Pico GND (pin 23) | - |
| 2 | sniffer CLK (AA20) | row 27 | SCK <- 330 <- Pico GP18 | uio[4], input |
| 3 | sniffer CMD (AB21, board 4.7k pull-up) | row 32 | MOSI <- 330 <- Pico GP19 | uio[5], input |
| 4 | sniffer DAT0 (AB18) | row 37 | CS <- 330 <- Pico GP17 | uio[6], input |
| 5 | sniffer DAT1 (AA18) | row 42 | MISO -> 330 -> Pico GP16 | uio[7], push-pull out |
| 6 | sniffer DAT2 (AB22) | row 47 | READY -> 330 -> Pico GP20 | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 18 RIGHT (Pico pin 24 GP18; hole i/j) -> row 24  (GP18 SCK)
  - 330 ohm: row 24 -> row 27
  - jumper: row 17 RIGHT (Pico pin 25 GP19; hole i/j) -> row 29  (GP19 MOSI)
  - 330 ohm: row 29 -> row 32
  - jumper: row 20 RIGHT (Pico pin 22 GP17; hole i/j) -> row 34  (GP17 CS)
  - 330 ohm: row 34 -> row 37
  - jumper: row 21 RIGHT (Pico pin 21 GP16; hole i/j) -> row 39  (GP16 MISO)
  - 330 ohm: row 39 -> row 42
  - jumper: row 16 RIGHT (Pico pin 26 GP20; hole i/j) -> row 44  (GP20 READY)
  - 330 ohm: row 44 -> row 47
- **DSLogic** (threshold 1.5 V; 100 MHz, 2M samples (20 ms >= the 13 ms run), trigger probe 2 (CS) FALLING, pre-trigger 10 %; THE PROOF: SCK (probe 0) HIGH at every CS fall, data steady at every SCK fall): probe 0 -> row 27, probe 1 -> row 32, probe 2 -> row 37, probe 3 -> row 42, probe 4 -> row 47, GND -> row 19 RIGHT (Pico pin 23 GND; hole i/j).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/spi_master.py :spi_master.py` -- the 12-23 copy (spi_mode 0-3)
  2. start the Pico FIRST: `mpremote connect COM4 exec "import spi_master; spi_master.main('ok', spi_mode=2)"` -- it prints `SCK 500000 Hz ..., SPI mode 2`; it waits up to 30 s for READY
  3. DSView: arm the capture (the settings above); wait for **waiting for trigger**
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/spitgt_m2/config.json --record fpga/bench/switchboard/records/spitgt_m2_<date>_hwsb5_ok.json --prog-log <program log>` -- within the 30 s; 6/6 as spitgt; it ends `BENCH-RUN: PENDING-CAPTURE` (the chip side passed; PASS needs the capture); save the Pico's output beside the record as <record>_pico.log
  5. DSView: **save** the capture as `fpga/bench/switchboard/captures/spitgt_m2_<date>_hwsb5_ok.dsl`
- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/spitgt_m2_<date>_hwsb5_ok.dsl fpga/bench/switchboard/progs/spitgt_m2/config.json --record fpga/bench/switchboard/records/spitgt_m2_<date>_hwsb5_ok.json` -- it must print `CAPTURE-JUDGE spitgt_m2: ... PASS`.

- **Power**: the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1.
- **Pull-ups**: none to add: the Pico drives SCK / MOSI / CS push-pull, the chip drives MISO / READY (AB21's on-board 4.7k sits on MOSI: harmless).
- **Before power**: S1.
- **Before power**: every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: NO wiring change from `spitgt` (the same five lines, 330 ohm each, the same probes 0-4). Only the Pico's mode differs: SCK parked HIGH (CPOL 1), data taken on the SCK fall (CPHA 0). Simulated 12-23: fpga/sim/run_bench_core.py --arm spitgt_m2 and its must-fire m2_img0.

### B12 SPI target, the Pico as master, MODE 3 (CPOL 1, CPHA 1) at 500 kHz (12-23) -- `spitgt_m3`

Part: the Pico 2 (fpga/bench/pico/spi_master.py), its RIGHT-side pins GP16-GP20; one 330 ohm in each of the five lines.

| Row | What goes in it |
|---|---|
| 24 | jumper from Pico GP18 (SCK) + 330 ohm |
| 27 | 330 ohm + the sniffer CLK's jumper (SCK) |
| 29 | jumper from Pico GP19 (MOSI) + 330 ohm |
| 32 | 330 ohm + the sniffer CMD's jumper (MOSI) |
| 34 | jumper from Pico GP17 (CS) + 330 ohm |
| 37 | 330 ohm + the sniffer DAT0's jumper (CS) |
| 39 | jumper from Pico GP16 (MISO) + 330 ohm |
| 42 | 330 ohm + the sniffer DAT1's jumper (MISO) |
| 44 | jumper from Pico GP20 (READY) + 330 ohm |
| 47 | 330 ohm + the sniffer DAT2's jumper (READY) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 RIGHT (Pico pin 23 GND; hole i/j) | Pico GND (pin 23) | - |
| 2 | sniffer CLK (AA20) | row 27 | SCK <- 330 <- Pico GP18 | uio[4], input |
| 3 | sniffer CMD (AB21, board 4.7k pull-up) | row 32 | MOSI <- 330 <- Pico GP19 | uio[5], input |
| 4 | sniffer DAT0 (AB18) | row 37 | CS <- 330 <- Pico GP17 | uio[6], input |
| 5 | sniffer DAT1 (AA18) | row 42 | MISO -> 330 -> Pico GP16 | uio[7], push-pull out |
| 6 | sniffer DAT2 (AB22) | row 47 | READY -> 330 -> Pico GP20 | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 18 RIGHT (Pico pin 24 GP18; hole i/j) -> row 24  (GP18 SCK)
  - 330 ohm: row 24 -> row 27
  - jumper: row 17 RIGHT (Pico pin 25 GP19; hole i/j) -> row 29  (GP19 MOSI)
  - 330 ohm: row 29 -> row 32
  - jumper: row 20 RIGHT (Pico pin 22 GP17; hole i/j) -> row 34  (GP17 CS)
  - 330 ohm: row 34 -> row 37
  - jumper: row 21 RIGHT (Pico pin 21 GP16; hole i/j) -> row 39  (GP16 MISO)
  - 330 ohm: row 39 -> row 42
  - jumper: row 16 RIGHT (Pico pin 26 GP20; hole i/j) -> row 44  (GP20 READY)
  - 330 ohm: row 44 -> row 47
- **DSLogic** (threshold 1.5 V; 100 MHz, 2M samples (20 ms >= the 13 ms run), trigger probe 2 (CS) FALLING, pre-trigger 10 %; THE PROOF: SCK (probe 0) HIGH at every CS fall, data steady at every SCK rise): probe 0 -> row 27, probe 1 -> row 32, probe 2 -> row 37, probe 3 -> row 42, probe 4 -> row 47, GND -> row 19 RIGHT (Pico pin 23 GND; hole i/j).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/spi_master.py :spi_master.py` -- the 12-23 copy (spi_mode 0-3)
  2. start the Pico FIRST: `mpremote connect COM4 exec "import spi_master; spi_master.main('ok', spi_mode=3)"` -- it prints `SCK 500000 Hz ..., SPI mode 3`; it waits up to 30 s for READY
  3. DSView: arm the capture (the settings above); wait for **waiting for trigger**
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/spitgt_m3/config.json --record fpga/bench/switchboard/records/spitgt_m3_<date>_hwsb5_ok.json --prog-log <program log>` -- within the 30 s; 6/6 as spitgt; it ends `BENCH-RUN: PENDING-CAPTURE` (the chip side passed; PASS needs the capture); save the Pico's output beside the record as <record>_pico.log
  5. DSView: **save** the capture as `fpga/bench/switchboard/captures/spitgt_m3_<date>_hwsb5_ok.dsl`
- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/spitgt_m3_<date>_hwsb5_ok.dsl fpga/bench/switchboard/progs/spitgt_m3/config.json --record fpga/bench/switchboard/records/spitgt_m3_<date>_hwsb5_ok.json` -- it must print `CAPTURE-JUDGE spitgt_m3: ... PASS`.

- **Power**: the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1.
- **Pull-ups**: none to add: the Pico drives SCK / MOSI / CS push-pull, the chip drives MISO / READY (AB21's on-board 4.7k sits on MOSI: harmless).
- **Before power**: S1.
- **Before power**: every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: NO wiring change from `spitgt` (the same five lines, 330 ohm each, the same probes 0-4). Only the Pico's mode differs: SCK parked HIGH (CPOL 1), data taken on the SCK rise (CPHA 1). Simulated 12-23: fpga/sim/run_bench_core.py --arm spitgt_m3 and its must-fire m3_img1.

### B12 SPI target, the Pico as master, mode 0 at 500 kHz (HW-6) -- `spitgt`

Part: the Pico 2 (fpga/bench/pico/spi_master.py), its RIGHT-side pins GP16-GP20; one 330 ohm in each of the five lines.

| Row | What goes in it |
|---|---|
| 24 | jumper from Pico GP18 (SCK) + 330 ohm |
| 27 | 330 ohm + the sniffer CLK's jumper (SCK) |
| 29 | jumper from Pico GP19 (MOSI) + 330 ohm |
| 32 | 330 ohm + the sniffer CMD's jumper (MOSI) |
| 34 | jumper from Pico GP17 (CS) + 330 ohm |
| 37 | 330 ohm + the sniffer DAT0's jumper (CS) |
| 39 | jumper from Pico GP16 (MISO) + 330 ohm |
| 42 | 330 ohm + the sniffer DAT1's jumper (MISO) |
| 44 | jumper from Pico GP20 (READY) + 330 ohm |
| 47 | 330 ohm + the sniffer DAT2's jumper (READY) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 RIGHT (Pico pin 23 GND; hole i/j) | Pico GND (pin 23) | - |
| 2 | sniffer CLK (AA20) | row 27 | SCK <- 330 <- Pico GP18 | uio[4], input |
| 3 | sniffer CMD (AB21, board 4.7k pull-up) | row 32 | MOSI <- 330 <- Pico GP19 | uio[5], input |
| 4 | sniffer DAT0 (AB18) | row 37 | CS <- 330 <- Pico GP17 | uio[6], input |
| 5 | sniffer DAT1 (AA18) | row 42 | MISO -> 330 -> Pico GP16 | uio[7], push-pull out |
| 6 | sniffer DAT2 (AB22) | row 47 | READY -> 330 -> Pico GP20 | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 18 RIGHT (Pico pin 24 GP18; hole i/j) -> row 24  (GP18 SCK)
  - 330 ohm: row 24 -> row 27
  - jumper: row 17 RIGHT (Pico pin 25 GP19; hole i/j) -> row 29  (GP19 MOSI)
  - 330 ohm: row 29 -> row 32
  - jumper: row 20 RIGHT (Pico pin 22 GP17; hole i/j) -> row 34  (GP17 CS)
  - 330 ohm: row 34 -> row 37
  - jumper: row 21 RIGHT (Pico pin 21 GP16; hole i/j) -> row 39  (GP16 MISO)
  - 330 ohm: row 39 -> row 42
  - jumper: row 16 RIGHT (Pico pin 26 GP20; hole i/j) -> row 44  (GP20 READY)
  - 330 ohm: row 44 -> row 47
- **DSLogic** (threshold 1.5 V; 100 MHz, 2M samples (20 ms >= the 13 ms run); probe 0 measures PICO_SPI_SCK): probe 0 -> row 27, probe 1 -> row 32, probe 2 -> row 37, probe 3 -> row 42, probe 4 -> row 47, GND -> row 19 RIGHT (Pico pin 23 GND; hole i/j).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/spi_master.py :spi_master.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import spi_master; spi_master.main('ok')"` -- it waits up to 30 s for READY; until it starts, the chip would see CS LOW (the pad's pull-down)
  3. DSView: arm the capture
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/spitgt/config.json --record fpga/bench/switchboard/records/spitgt_<date>_ok.json --prog-log <program log>` -- within the 30 s; the Pico prints 6 lines MOSI / MISO and `6/6 transactions read the chip's feed`
- **Fault run `fast`**: the Pico: `mpremote connect COM4 exec "import spi_master; spi_master.main('fast')"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/spitgt/config.json --record fpga/bench/switchboard/records/spitgt_<date>_fast.json --prog-log <program log>`. Expect: SCK 2 MHz, above the 500 kHz limit: WRONG bytes -- the part judge RED is the result (bench.py has no --fault for spitgt).
- **Fault run `glitch`**: the Pico: `mpremote connect COM4 exec "import spi_master; spi_master.main('glitch')"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/spitgt/config.json --record fpga/bench/switchboard/records/spitgt_<date>_glitch.json --prog-log <program log>`. Expect: CS pulses high 2 us inside transaction 3: desync from there (RED expected).
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/spitgt/config.json --record <that record>`.

- **Power**: the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1.
- **Pull-ups**: none to add: the Pico drives SCK / MOSI / CS push-pull, the chip drives MISO / READY (AB21's on-board 4.7k sits on MOSI: harmless).
- **Before power**: S1.
- **Before power**: every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: Pico pins: GP16 = pin 21 (row 21), GP17 = 22 (row 20), GND = 23 (row 19), GP18 = 24 (row 18), GP19 = 25 (row 17), GP20 = 26 (row 16), all RIGHT side. CHECK each against the Pico's silkscreen.

### B13 INA233EVM: PMBus with PEC (HW-14) -- `ina233`

Part: TI INA233EVM REV B (SBOU299) OFF the breadboard, NO SCB controller on it. Its J3 (2 x 6, right angle): columns left to right, label side up = 1 SDA, 2 SCL, 3 ALERT, 4 3V3, 5 GND, 6 5V; the signals are the EVEN pins (pin 1 = the square pad at the board edge, that row is NC) -- beep each column to its loop (SDA, SCL, VS, GND) before wiring. SW0 / SW1 (the address) both at the GND end = 40h. M-F jumpers from J3 to the rows. NO resistors: the EVM's own 1k pull-ups (R5, R6) to its 3V3.

| Row | What goes in it |
|---|---|
| 25 | 3V3 node: J11 pin 2 + EVM J3 column 4 (3V3: the INA233's VS and the 1k pull-ups) |
| 26 | GND node: J11 pin 1 + EVM J3 column 5 (GND) |
| 27 | SCL node: J11 B20's jumper + EVM J3 column 2 (SCL) |
| 28 | SDA node: J11 A20's jumper + EVM J3 column 1 (SDA) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 26 | EVM GND | - |
| 2 | J11 pin 2 3V3 | row 25 | EVM 3V3 | - |
| 3 | J11 pin 3 (B20) | row 27 | EVM SCL | uio[1], open drain |
| 4 | J11 pin 4 (A20, the inner pin) | row 28 | EVM SDA | uio[2], open drain |

- **DSLogic** (threshold 1.5 V; THRESHOLD 1.5 V, 100 MHz, 1M samples (10 ms; the run is 2.45 ms), probes 0 and 1 only, trigger probe 1 (SDA) FALLING (the first START), pre-trigger 10 %; arm it BEFORE the run): probe 0 -> row 27, probe 1 -> row 28, GND -> row 26.
- **Run, in this order**:
  1. DSView: arm the triggered capture (settings above)
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/ina233/config.json --record fpga/bench/switchboard/records/ina233_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/ina233/config.json --record <that record>`.

- **Power**: the EVM from J11 pin 2 (3V3, row 25) on its J3 column 4; its GND on row 26 (J11 pin 1). J3 column 6 (5V) and column 3 (ALERT): nothing.
- **Pull-ups**: the EVM's own 1k (R5 SDA, R6 SCL) to its 3V3 = J11 3V3: no 4.7k (they were for an unknown EVM; 1k already beats the pads' pull-down).
- **Before power**: S3, the board on, before the run: the EVM's POWER LED (D1) lit; meter rows 27 and 28 to row 26: about 3.3 V each -- over 3.6 V: STOP.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: writes MFR_CALIBRATION (fresh X, bit 15 = 0), reads it back, restores 0001h, reads TI_MFR_ID 5449h; every write PEC must be ACKed by the device, every read PEC checked on chip. EDGE-PACED config (as B3). PASSED on HW-SB5 12-17 (run 2, records/ina233_2026-12-17_hwsb5_run2.json; capture: 4 transactions, each closed by a STOP). Run 1 PASS too, but its capture had no last STOP (the run's window; fixed 0f410e9).

### B14 NeoPixel Stick 8, SK6812 TIMING (12-16): the same frame, slots [18, 18, 36] = T0H 300 / T1H 600 / T0L 900 / T1L 600 ns, the middle of the SKC6812's own windows -- `ws2812_sk`

Part: Adafruit 1426 NeoPixel Stick 8, SKC6812 LEDs (its DIN-end header: GND, DIN, 5VDC, GND -- one GND lead is enough) + a BSS138-type 4-channel level shifter (top row HV1 HV2 HV GND HV3 HV4, bottom row LV1 LV2 LV GND LV3 LV4), both OFF the breadboard, M-F jumpers to the rows; 5 V from the Pico's VBUS. THE B26 LAYOUT (re-laid 12-16, rows 3 apart): B14 is B26 without the Pico's wire.

| Row | What goes in it |
|---|---|
| 30 | 3V3 node: J11 pin 2 + the shifter's LV |
| 33 | GND node: J11 pin 1 + the shifter's GND (top) + the shifter's GND (bottom) + the stick's GND + jumper from Pico GND |
| 36 | LV data: J11 A20's jumper + the shifter's LV1 + DSLogic probe 0 |
| 39 | 5 V node: jumper from Pico VBUS + the shifter's HV + the stick's 5VDC + the 1 kohm's top |
| 42 | HV data: the shifter's HV1 + the stick's DIN + the 1 kohm's bottom |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 33 | GND node | - |
| 2 | J11 pin 2 3V3 | row 30 | shifter LV | - |
| 3 | J11 pin 4 (A20, the inner pin) | row 36 | shifter LV1 | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 2 RIGHT (Pico pin 40 VBUS (USB 5 V); hole i/j) -> row 39  (the Pico's VBUS = USB 5 V for the stick and the shifter's HV)
  - jumper: row 19 LEFT (Pico pin 18 GND; hole a/b) -> row 33  (Pico GND to the GND node)
  - 1 kohm: row 42 -> row 39  (the HV pull-up (NOT 10k): see the speed check)
- **DSLogic** (threshold 1.5 V; THRESHOLD 1.0 V (the 1.8 V-logic setting), 100 MHz, 1M samples, trigger probe 0 FALLING; probe 0 on the LV side (row 36) ONLY. 1.0 V: with J11 A20 OFF (before the run) LV1 idles ~1.7 V through the BSS138 -- marginal at 1.5 V): probe 0 -> row 36, GND -> row 19 LEFT (Pico pin 18 GND; hole a/b).
- **Run, in this order**:
  1. DSView: arm the capture
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/ws2812_sk/config.json --record fpga/bench/switchboard/records/ws2812_sk_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/ws2812_sk/config.json --record <that record>`.

- **Power**: the stick and the shifter's HV from the Pico's VBUS (pin 40, RIGHT row 2: USB 5 V) on row 39; the shifter's LV from J11 3V3 (row 30); one GND (row 33).
- **Pull-ups**: the shifter's own 10k on LV1 / HV1 + 1 kohm from HV1 (row 42) to 5 V (row 39). SPEED CHECK: with 10k and ~30 pF the HV rise is 660 ns 10-90 % -- longer than T0H (333 ns); with 1k 66 ns, and the low side sinks 5 V / 1k = 5 mA into the pad (<= 8 mA).
- **Before power**: the 5 V never reaches a pad: J11 A20 only on row 36 (the LV side).
- **Before power**: the DSLogic only on row 36: its input on the 5 V line (row 42) is UNVERIFIED.
- **Before power**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) in no row; VBUS (5 V) only on row 39.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: NO wiring change from `ws2812` (B14's first run, FAIL 12-16 on the both-tables rule: T1L 583 ns in a 580-600 ns overlap, measured 560-567). 8 pixels, dim distinct colours: pixel 1 red, 2 green, 3 blue, 4 yellow, 5 cyan, 6 magenta, 7 white, 8 orange. The colour check is a PHONE PHOTO of the lit stick, read by agent 2.

### B14 WS2812B NeoPixel Stick 8 (new) -- `ws2812`

Part: Adafruit 1426 NeoPixel Stick 8, SKC6812 LEDs (its DIN-end header: GND, DIN, 5VDC, GND -- one GND lead is enough) + a BSS138-type 4-channel level shifter (top row HV1 HV2 HV GND HV3 HV4, bottom row LV1 LV2 LV GND LV3 LV4), both OFF the breadboard, M-F jumpers to the rows; 5 V from the Pico's VBUS. THE B26 LAYOUT (re-laid 12-16, rows 3 apart): B14 is B26 without the Pico's wire.

| Row | What goes in it |
|---|---|
| 30 | 3V3 node: J11 pin 2 + the shifter's LV |
| 33 | GND node: J11 pin 1 + the shifter's GND (top) + the shifter's GND (bottom) + the stick's GND + jumper from Pico GND |
| 36 | LV data: J11 A20's jumper + the shifter's LV1 + DSLogic probe 0 |
| 39 | 5 V node: jumper from Pico VBUS + the shifter's HV + the stick's 5VDC + the 1 kohm's top |
| 42 | HV data: the shifter's HV1 + the stick's DIN + the 1 kohm's bottom |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 33 | GND node | - |
| 2 | J11 pin 2 3V3 | row 30 | shifter LV | - |
| 3 | J11 pin 4 (A20, the inner pin) | row 36 | shifter LV1 | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 2 RIGHT (Pico pin 40 VBUS (USB 5 V); hole i/j) -> row 39  (the Pico's VBUS = USB 5 V for the stick and the shifter's HV)
  - jumper: row 19 LEFT (Pico pin 18 GND; hole a/b) -> row 33  (Pico GND to the GND node)
  - 1 kohm: row 42 -> row 39  (the HV pull-up (NOT 10k): see the speed check)
- **DSLogic** (threshold 1.5 V; THRESHOLD 1.0 V (the 1.8 V-logic setting), 100 MHz, 1M samples, trigger probe 0 FALLING; probe 0 on the LV side (row 36) ONLY. 1.0 V: with J11 A20 OFF (before the run) LV1 idles ~1.7 V through the BSS138 -- marginal at 1.5 V): probe 0 -> row 36, GND -> row 19 LEFT (Pico pin 18 GND; hole a/b).
- **Run, in this order**:
  1. DSView: arm the capture
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/ws2812/config.json --record fpga/bench/switchboard/records/ws2812_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/ws2812/config.json --record <that record>`.

- **Power**: the stick and the shifter's HV from the Pico's VBUS (pin 40, RIGHT row 2: USB 5 V) on row 39; the shifter's LV from J11 3V3 (row 30); one GND (row 33).
- **Pull-ups**: the shifter's own 10k on LV1 / HV1 + 1 kohm from HV1 (row 42) to 5 V (row 39). SPEED CHECK: with 10k and ~30 pF the HV rise is 660 ns 10-90 % -- longer than T0H (333 ns); with 1k 66 ns, and the low side sinks 5 V / 1k = 5 mA into the pad (<= 8 mA).
- **Before power**: the 5 V never reaches a pad: J11 A20 only on row 36 (the LV side).
- **Before power**: the DSLogic only on row 36: its input on the 5 V line (row 42) is UNVERIFIED.
- **Before power**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) in no row; VBUS (5 V) only on row 39.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: 8 pixels, dim distinct colours: pixel 1 red, 2 green, 3 blue, 4 yellow, 5 cyan, 6 magenta, 7 white, 8 orange. The colour check is a PHONE PHOTO of the lit stick, read by agent 2.

### B15 ESC: DShot600 zero-throttle packets, LOOPED (new) -- PROPS OFF -- `dshot600`

Part: a salvaged ESC (BLHeli_S / BLHeli_32: DShot600 capable) + its motor, NO PROPELLER, on the desk; its signal lead and signal GND into the rows.

| Row | What goes in it |
|---|---|
| 25 | J11 A20's jumper + the 100 ohm's pad-side leg |
| 28 | the 100 ohm's other leg + the ESC's signal wire |
| 30 | GND node: J11 pin 1 + the ESC's signal GND (the thin lead beside the signal) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 30 | the ESC's signal GND | - |
| 2 | J11 pin 4 (A20, the inner pin) | row 25 | 100 ohm -> the ESC's signal | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - 100 ohm: row 25 -> row 28  (series resistor)
- **DSLogic** (threshold 1.5 V; 100 MHz, 2M samples (20 ms)): probe 0 -> row 25, GND -> row 30.
- **Run, in this order**:
  1. DSView: arm the capture
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/dshot600/config.json --seconds 30 --record fpga/bench/switchboard/records/dshot600_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/dshot600/config.json --record <that record>`.

- **Power**: the ESC's battery / bench supply with a current limit (<= 1 A); its BEC output UNUSED.
- **Pull-ups**: none.
- **Before power**: props OFF; current-limited supply.
- **Before power**: S3 FIRST, the ESC powered, its signal on row 28, J11 A20's jumper OFF: row 28 with R = 100 kohm (a line with a PULL-UP: a 10k pair loads it with 20 kohm, and a 10k pull-up to 5 V would then read 3.3 V -- the wrong verdict) -- some ESCs pull the signal to their 5 V BEC: over 3.6 V = STOP. the VCHECK block (rows 57-63, nothing else in them): a jumper from the line's row to row 57; R from row 57 to row 60 and an equal R from row 60 to row 63; jumper row 60 -> Pico GP26 (pin 31, RIGHT row 11, hole i/j); jumper row 63 -> Pico GND (pin 38, RIGHT row 4, hole i/j); a jumper from the module's GND row to row 63; then `mpremote connect COM4 run fpga/bench/pico/vcheck.py`; take the block out again before the pad's jumper goes on.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: value 0 (disarmed) every 1 ms: the ESC should play its arming tones; the motor must not turn.

### B15b ESC / servo: standard PWM 1000 us every 20 ms, LOOPED (new) -- PROPS OFF -- `servo`

Part: the same ESC (or a servo), the B15 rows.

| Row | What goes in it |
|---|---|
| 25 | J11 A20's jumper + the 100 ohm's pad-side leg |
| 28 | the 100 ohm's other leg + the ESC's signal wire |
| 30 | GND node: J11 pin 1 + the ESC's signal GND (the thin lead beside the signal) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 30 | the ESC's signal GND | - |
| 2 | J11 pin 4 (A20, the inner pin) | row 25 | 100 ohm -> the ESC's signal | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - 100 ohm: row 25 -> row 28  (series resistor)
- **DSLogic** (threshold 1.5 V; 100 MHz, 2M samples (20 ms)): probe 0 -> row 25, GND -> row 30.
- **Run, in this order**:
  1. DSView: arm the capture
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/servo/config.json --seconds 30 --record fpga/bench/switchboard/records/servo_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/servo/config.json --record <that record>`.

- **Power**: as B15.
- **Pull-ups**: none.
- **Before power**: props OFF.
- **Before power**: S3 FIRST, the ESC powered, its signal on row 28, J11 A20's jumper OFF: row 28 with R = 100 kohm (a line with a PULL-UP: a 10k pair loads it with 20 kohm, and a 10k pull-up to 5 V would then read 3.3 V -- the wrong verdict) -- some ESCs pull the signal to their 5 V BEC: over 3.6 V = STOP. the VCHECK block (rows 57-63, nothing else in them): a jumper from the line's row to row 57; R from row 57 to row 60 and an equal R from row 60 to row 63; jumper row 60 -> Pico GP26 (pin 31, RIGHT row 11, hole i/j); jumper row 63 -> Pico GND (pin 38, RIGHT row 4, hole i/j); a jumper from the module's GND row to row 63; then `mpremote connect COM4 run fpga/bench/pico/vcheck.py`; take the block out again before the pad's jumper goes on.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: 1000 us = an ESC's zero throttle: arming tones only; no host data (the feed is the 20 ms mark).

### B16 board clock accuracy: 1 kHz from the 60 MHz oscillator (HW-5) -- `clockout`

Part: the DSLogic + the Pico 2 (fpga/bench/pico/clock_check.py on GP16, RIGHT side); one 1 kohm.

| Row | What goes in it |
|---|---|
| 25 | J11 A20's jumper + the 1 kohm's pad-side leg |
| 28 | the 1 kohm's other leg + a jumper to Pico GP16 |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 RIGHT (Pico pin 23 GND; hole i/j) | Pico GND (pin 23) | - |
| 2 | J11 pin 4 (A20, the inner pin) | row 25 | 1 kohm -> Pico GP16 | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - 1 kohm: row 25 -> row 28  (series resistor)
  - jumper: row 28 -> row 21 RIGHT (Pico pin 21 GP16; hole i/j)  (to Pico GP16)
- **DSLogic** (threshold 1.5 V; 10 MHz, >= 10 s (100M samples), probe 0 only; record the DSLogic's stated timebase accuracy beside the result): probe 0 -> row 25, GND -> row 19 RIGHT (Pico pin 23 GND; hole i/j).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/clock_check.py :clock_check.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import clock_check; clock_check.main(10000, 3)"` -- it waits up to 60 s for the first edge, then counts 3 x 10 s
  3. DSView: start the long capture
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/clockout/config.json --seconds 120 --record fpga/bench/switchboard/records/clockout_<date>.json --prog-log <program log>` -- within the 60 s (a LOOP config: 120 s covers the Pico's 3 runs); the Pico prints each run's ppm and the mean
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/clockout/config.json --record <that record>`.

- **Power**: the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1.
- **Pull-ups**: none (the chip drives push-pull into the Pico's input).
- **Before power**: S1.
- **Before power**: the jumper on RIGHT row 21 (GP16), not LEFT row 21 (GP15).
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: exactly 60,000 board cycles a period: f_board = 60,000 x f_measured.

### B17 USB keyboard on a PC (HW-3) -- `usb`

Part: a USB breakout cable to the PC (D+ green, D- white, GND black, VBUS red -- check its silkscreen); its leads into the rows, VBUS NOT.

| Row | What goes in it |
|---|---|
| 25 | GND node: J11 pin 1 + the cable's GND |
| 27 | D+: J11 B20's jumper + the cable's D+ |
| 29 | D-: J11 A20's jumper + the cable's D- + the 1.5 kohm's bottom |
| 31 | AB18's jumper + the 1.5 kohm's top (the attach pull-up) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 25 | cable GND | - |
| 2 | J11 pin 3 (B20) | row 27 | D+ (green) | uio[3], push-pull out |
| 3 | J11 pin 4 (A20, the inner pin) | row 29 | D- (white) | uio[2], push-pull out |
| 4 | sniffer DAT0 (AB18) | row 31 | 1.5 kohm -> D- (the low-speed attach pull-up) | uo_out[4], push-pull out |

- **Plus, on the breadboard**:
  - 1.5 kohm: row 31 -> row 29  (AB18 is HI only while the run is live: the device appears then)
- **DSLogic** (threshold 1.5 V; 100 MHz, 1M samples (the first 10 ms: the attach and the host's bus reset)): probe 0 -> row 27, probe 1 -> row 29, probe 2 -> row 31, GND -> row 25.
- **Run, in this order**:
  1. the PC's Device Manager (or USBView) open, to watch for the attach
  2. DSView: arm the capture
  3. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/usb/config.json --seconds 30 --record fpga/bench/switchboard/records/usb_<date>.json --prog-log <program log>`
  4. (12-25) the FULL enumeration, same wiring, the HW-SB6 bitstream (LIVE glue) programmed: the cable plugged into the PC, a blank Word page open and focused, a US keyboard layout, DSView re-armed (probe 2 RISING, 10 % pre-trigger, 25 MHz or 10 MHz, 30 s: the run is ~24 s), then `python fpga/host/bench.py live COM9 --polls 1250 --seconds 45 --record fpga/bench/switchboard/records/usb_live_<date>.json --prog-log <program log>` -- the PC (fpga/host/usb_responder.py) plays the RP2040: the chip enumerates as a HID boot keyboard (VID 0x1209 PID 0x0001) and types usb_responder.JS_NOTE (196 characters, ~13 s, after ~10 s of quiet); `--dry-run` first, without the board, checks the command. Keep --polls 1250: typing at once is right on the wire but scrambled on screen (12-26: Windows stops reading a new keyboard for a few seconds and its 100-event queue is overwritten). The capture is read with `python fpga/host/usb_ls_decode.py <capture.dsl> --dp 0 --dm 1`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/usb/config.json --record <that record>`.

- **Power**: VBUS (5 V) NOT in the breadboard: tape its end; GND (row 25) <- J11 pin 1.
- **Pull-ups**: the 1.5k from AB18 (row 31) to D- (row 29) only.
- **Before power**: the cable's colours against its silkscreen; VBUS taped, in no row.
- **Before power**: D+ / D- short (< 10 cm): 1.5 Mb/s, the pads are DRIVE 8 SLOW.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: a LOOP config (12-15): HI (AB18) is up for the whole --seconds, past a host's >= 100 ms attach debounce. What this run can show is the attach + the host's SETUP GET_DESCRIPTOR (received and ACKed; the IN data stage gets NAK, so the host reports a descriptor-request failure) -- not a full enumeration. The full enumeration is step 4 (`bench.py live`, the LIVE glue of HW-SB6, 12-25): Device Manager shows a 'HID Keyboard Device' and the note appears in the editor; PASS 12-26 (records/usb_live_2026-12-26_hwsb6_run7.json); the record keeps every packet, and the sim twin is GATE usbenum (test/run_usbenum.py, bit for bit).

### B18 WINDOW peer: lane-B edges just inside / just outside each bound (HW-7) -- `window`

Part: the Pico 2 (fpga/bench/pico/window_peer.py): A in on GP14, B out on GP15 (LEFT side); one 1 kohm (A) and one 330 ohm (B), each straight from the Pico's row.

| Row | What goes in it |
|---|---|
| 23 | the 1 kohm's far leg (its other leg in LEFT row 20 = Pico GP14) + J11 B20's jumper (A) |
| 25 | the 330 ohm's far leg (its other leg in LEFT row 21 = Pico GP15) + the sniffer DAT0's jumper (B) |
| 50 | J11 A20's jumper (SCK, the hit marker): DSLogic probe 1 only |
| 53 | the sniffer CLK's jumper (MARK, a fired window): DSLogic probe 2 only |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 RIGHT (Pico pin 23 GND; hole i/j) | Pico GND (pin 23) | - |
| 2 | J11 pin 3 (B20) | row 23 | A: 1 kohm -> Pico GP14 | uo_out[0], push-pull out |
| 3 | J11 pin 4 (A20, the inner pin) | row 50 | SCK: nothing but DSLogic probe 1 | uo_out[1], push-pull out |
| 4 | sniffer CLK (AA20) | row 53 | MARK: nothing but DSLogic probe 2 | uo_out[2], push-pull out |
| 5 | sniffer DAT0 (AB18) | row 25 | B: 330 ohm -> Pico GP15 | uio[3], input |

- **Plus, on the breadboard**:
  - 1 kohm: row 20 LEFT (Pico pin 19 GP14; hole a/b) -> row 23  (A's series resistor (GP14))
  - 330 ohm: row 21 LEFT (Pico pin 20 GP15; hole a/b) -> row 25  (B's series resistor (GP15; B20's link resistor, kept))
- **DSLogic** (threshold 1.5 V; 250 MHz (the nearest >= 200), all four probes, triggered on probe 0 (A) falling, >= 10 ms (4M samples = 16 ms): the Pico's 140 passes take ~3 ms): probe 0 -> row 23, probe 1 -> row 50, probe 2 -> row 53, probe 3 -> row 25, GND -> row 19 RIGHT (Pico pin 23 GND; hole i/j).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/window_peer.py :window_peer.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import window_peer; window_peer.main(118, 320, 3, 20)"` -- LO 118 / HI 320 = the config's window_lo_cycles / window_hi_cycles; it queues 140 passes and waits for A (the prompt returns once the chip has taken them)
  3. DSView: arm the triggered capture
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/window/config.json --record fpga/bench/switchboard/records/window_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/window/config.json --record <that record>`.

- **Power**: the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1.
- **Pull-ups**: none (the Pico drives B push-pull; A is the chip's push-pull output into the Pico).
- **Before power**: S1.
- **Before power**: the 1 kohm on A (LEFT row 20 -> row 23) and the 330 ohm on B (LEFT row 21 -> row 25), not swapped.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: the judge is the capture (capture_judge `window`): every pass's verdict on the pins, monotone in the measured A -> B offset up to the 2-cycle band, early / hit / late all seen; the PC stream is empty.

### B19 PIT width LOOPBACK: the glue's pulse generator into the PIT capture (v2.1 EN_PITW) -- `pitw_lb_bin_s0`

Part: none: the switchboard's own generator (pe_bench_core.v GEN) drives the AA20 pad; the chip samples that pad (IN, uio[3]) through its input buffer. Nothing on the breadboard.

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | none | the DSLogic's GND, only if probing AA20 | - |
| 2 | sniffer CLK (AA20) | none | NOTHING -- the glue drives AA20 itself (push-pull, table bit 6 GEN): leave it unconnected | uio[3], input |

- **Run, in this order**:
  1. one run per config: pitw_lb_bin_s0 (s 0: 37 / 75-cycle highs -> BIN), pitw_lb_val_s3 (s 3 -> VAL), pitw_lb_sep_in_s2 (40 / 61 ticks -> NO width record on V21-9: 61 is inside a's band [0.5625 a, 1.6875 a); v2.1 gave BIN), pitw_lb_sep_out_s2 (40 / 60 = 1.5 a -> NO width record), pitw_lb_bdry_in_s2 (40 / 68 ticks: just past V21-9's 67.5 -> BIN), pitw_lb_bdry_out_s2 (40 / 67 ticks: just inside -> NO width record): `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/<config>/config.json --record fpga/bench/switchboard/records/<config>_<date>.json --prog-log <program log>`

- **Power**: none.
- **Pull-ups**: none.
- **Before power**: AA20 (sniffer CLK) has nothing attached: the glue drives it push-pull while the run is live.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: needs the HW-SB4 bitstream (GEN + 'B'). Cycle-exact: each run's width record must equal the config's sim_record byte for byte, and pass the tolerance judge (1 tick).

### B1b SPI flash W25Q128 data: erase, program, SFDP + read-back (HW-10) -- `w25q`

Part: Winbond W25Q128JV, the B1 breakout in the B1 rows (25-30), the B1 wiring unchanged.

| Row | What goes in it |
|---|---|
| 25 | breakout VCC |
| 26 | breakout CS (/CS) |
| 27 | breakout D0 (= DO, the flash's data OUT) |
| 28 | breakout GND |
| 29 | breakout SLK (= CLK) |
| 30 | breakout D1 (= DI, the flash's data IN) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 28 | GND | - |
| 2 | J11 pin 2 3V3 | row 25 | VCC | - |
| 3 | J11 pin 3 (B20) | row 29 | SLK (CLK) | uo_out[1], push-pull out |
| 4 | J11 pin 4 (A20, the inner pin) | row 30 | D1 (DI) | uo_out[2], push-pull out |
| 5 | sniffer CLK (AA20) | row 26 | CS | uo_out[3], push-pull out |
| 6 | sniffer DAT0 (AB18) | row 27 | D0 (DO) | uio[0], input |

- **Plus, on the breadboard**:
  - 10 kohm: row 26 -> row 25  (/CS pull-up: the part stays deselected while the pad is OFF; B1b needs it, harmless for B1)
- **DSLogic** (threshold 1.5 V; 100 MHz, 1M samples (10 ms; start it, then the run)): probe 0 -> row 29, probe 1 -> row 30, probe 2 -> row 26, probe 3 -> row 27, GND -> row 28.
- **Run, in this order**:
  1. DSView: arm the capture
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/w25q/config.json --record fpga/bench/switchboard/records/w25q_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/w25q/config.json --record <that record>`.

- **Power**: VCC (row 25) <- J11 pin 2 (3V3); GND (row 28) <- J11 pin 1.
- **Pull-ups**: /CS: 10k to 3V3 (the run reloads the chip between its three phases; the pad is OFF with its pull-down meanwhile); /WP and /HOLD are tied on the breakout.
- **Before power**: J11 3V3 only.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: PASSED 12-13 and on HW-SB4 12-14 (records/w25q_2026-12-14_hwsb4.json + records/w25q_repeats_2026-12-14_hwsb4/, 1 + 21 runs, fresh bytes each). Three images, one run: erase 7FF000h (1.0 s wait), program 4 fresh bytes (0.05 s), status + SFDP + read. Erases only the part's last 4 KB sector.

### B1c SPI flash JEDEC ID in SPI MODE 3 (HW-10) -- `spiflash_m3`

Part: Winbond W25Q128JV, the B1 breakout in the B1 rows (25-30), the B1 wiring unchanged.

**What you grab**:

| # | What you grab | What it is | Why |
|---|---|---|---|
| 1 | W25Q128JV breakout (the B1 part) | 6-pin breakout board, silkscreen **VCC, CS, D0, GND, SLK, D1** | the flash under test; if B1 / B1b are still wired it is already in rows 25-30 |
| 2 | **6** F-M jumpers | female end on J11 / the sniffer, male end in a breadboard row | J11 pins 1-4 and sniffer CLK + DAT0 to the breakout's rows |
| 3 | **1** x 10 kohm resistor | 5-band, 1 % (read by the meter: **10.0 kohm**) | /CS pull-up, row 26 to row 25 |
| 4 | DSLogic, probe leads **0-3** + its GND lead | the logic analyser on USB, DSView open | THE PROOF: the flash also answers in mode 0, so only SCK = 1 at every CS fall, off the capture, shows mode 3 |

**Wiring change**: **NONE** -- the B1 / B1b breakout, rows 25-30 and the 10k, as they are. Only the program differs: SCK is parked HIGH before every CS fall (CPOL 1), data still taken on the SCK rise (CPHA 1).

| Row | What goes in it |
|---|---|
| 25 | breakout VCC |
| 26 | breakout CS (/CS) |
| 27 | breakout D0 (= DO, the flash's data OUT) |
| 28 | breakout GND |
| 29 | breakout SLK (= CLK) |
| 30 | breakout D1 (= DI, the flash's data IN) |

**Start from a clear board** (or leave the B1 rows as they are: this table IS them):

| # | From | To | Using |
|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 28 (breakout GND), part pin **GND** | F-M jumper |
| 2 | J11 pin 2 3V3 | row 25 (breakout VCC), part pin **VCC** | F-M jumper |
| 3 | J11 pin 3 (B20) = board pin 0: chip uo_out[1], push-pull out | row 29 (breakout SLK (= CLK)), part pin **SLK (CLK)** | F-M jumper |
| 4 | J11 pin 4 (A20, the inner pin) = board pin 1: chip uo_out[2], push-pull out | row 30 (breakout D1 (= DI, the flash's data IN)), part pin **D1 (DI)** | F-M jumper |
| 5 | sniffer CLK (AA20) = board pin 2: chip uo_out[3], push-pull out | row 26 (breakout CS (/CS)), part pin **CS** | F-M jumper |
| 6 | sniffer DAT0 (AB18) = board pin 4: chip uio[0], input | row 27 (breakout D0 (= DO, the flash's data OUT)), part pin **D0 (DO)** | F-M jumper |
| 7 | row 26 (breakout CS (/CS)) | row 25 (breakout VCC) | **10 kohm resistor** (/CS pull-up: the part stays deselected while the pad is OFF; B1b needs it, harmless for B1) |

**DSLogic** (threshold **1.5 V**):

| Probe | Breadboard | Line |
|---|---|---|
| probe 0 | row 29 | breakout SLK (= CLK) |
| probe 1 | row 30 | breakout D1 (= DI, the flash's data IN) |
| probe 2 | row 26 | breakout CS (/CS) |
| probe 3 | row 27 | breakout D0 (= DO, the flash's data OUT) |
| GND | row 28 | breakout GND |

- Rate **100 MHz**, depth **1M samples** (10 ms; the run is 0.15 ms)
- Trigger: **probe 2 (CS) FALLING**, pre-trigger 10 %; arm it BEFORE the run

- **Run, in this order**:
  1. DSView: the settings above, then **Start**; wait until it shows **waiting for trigger**
  2. `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/spiflash_m3/config.json --record fpga/bench/switchboard/records/spiflash_m3_<date>_hwsb5.json --prog-log <program log>` -- the PC prints EF 40 18 at least 3 times; it ends `BENCH-RUN: PENDING-CAPTURE` (the chip side passed; PASS needs the capture)
  3. DSView: **save** the capture as `fpga/bench/switchboard/captures/spiflash_m3_<date>_hwsb5.dsl` (the .dsl only)
- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/spiflash_m3_<date>_hwsb5.dsl fpga/bench/switchboard/progs/spiflash_m3/config.json --record fpga/bench/switchboard/records/spiflash_m3_<date>_hwsb5.json` -- it must print `CAPTURE-JUDGE spiflash_m3: ... PASS` and the record's verdict becomes PASS (or FAIL).

- **Power**: VCC (row 25) <- J11 pin 2 (3V3); GND (row 28) <- J11 pin 1.
- **Pull-ups**: the 10k on /CS only.
- **Before power**: J11 3V3 only (the part runs at 2.7-3.6 V).
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: run_spimodes' mode-3 image (SCK parked HIGH by one LEVEL word before each CS fall). Simulated 12-22: fpga/sim/run_bench_core.py --arm spiflash_m3 (SCK 1 at all 5 CS falls, EF 40 18 x 4) and its must-fire m3_nopark (the mode-0 image: SCK 0 at every CS fall, RED; the ID still reads). Capture judge: SCK = 1 at every CS fall, every data change >= 100 ns from an SCK rise, sigrok spi cpol 1 cpha 1 + spiflash: EF 40 18 x >= 3.

### B1d SPI flash W25Q128 data in SPI MODE 3: erase, program, SFDP + read-back (HW-10) -- `w25q_m3`

Part: Winbond W25Q128JV, the B1 breakout in the B1 rows (25-30), the B1 wiring unchanged.

**What you grab**:

| # | What you grab | What it is | Why |
|---|---|---|---|
| 1 | W25Q128JV breakout (the B1 part) | 6-pin breakout board, silkscreen **VCC, CS, D0, GND, SLK, D1** | the flash under test; if B1 / B1b are still wired it is already in rows 25-30 |
| 2 | **6** F-M jumpers | female end on J11 / the sniffer, male end in a breadboard row | J11 pins 1-4 and sniffer CLK + DAT0 to the breakout's rows |
| 3 | **1** x 10 kohm resistor | 5-band, 1 % (read by the meter: **10.0 kohm**) | /CS pull-up, row 26 to row 25 |
| 4 | DSLogic, probe leads **0-3** + its GND lead | the logic analyser on USB, DSView open | THE PROOF: the flash also answers in mode 0, so only SCK = 1 at every CS fall, off the capture, shows mode 3 |

**Wiring change**: **NONE** -- the B1 / B1b breakout, rows 25-30 and the 10k, as they are. Only the program differs: SCK is parked HIGH before every CS fall (CPOL 1), data still taken on the SCK rise (CPHA 1).

| Row | What goes in it |
|---|---|
| 25 | breakout VCC |
| 26 | breakout CS (/CS) |
| 27 | breakout D0 (= DO, the flash's data OUT) |
| 28 | breakout GND |
| 29 | breakout SLK (= CLK) |
| 30 | breakout D1 (= DI, the flash's data IN) |

**Start from a clear board** (or leave the B1 rows as they are: this table IS them):

| # | From | To | Using |
|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 28 (breakout GND), part pin **GND** | F-M jumper |
| 2 | J11 pin 2 3V3 | row 25 (breakout VCC), part pin **VCC** | F-M jumper |
| 3 | J11 pin 3 (B20) = board pin 0: chip uo_out[1], push-pull out | row 29 (breakout SLK (= CLK)), part pin **SLK (CLK)** | F-M jumper |
| 4 | J11 pin 4 (A20, the inner pin) = board pin 1: chip uo_out[2], push-pull out | row 30 (breakout D1 (= DI, the flash's data IN)), part pin **D1 (DI)** | F-M jumper |
| 5 | sniffer CLK (AA20) = board pin 2: chip uo_out[3], push-pull out | row 26 (breakout CS (/CS)), part pin **CS** | F-M jumper |
| 6 | sniffer DAT0 (AB18) = board pin 4: chip uio[0], input | row 27 (breakout D0 (= DO, the flash's data OUT)), part pin **D0 (DO)** | F-M jumper |
| 7 | row 26 (breakout CS (/CS)) | row 25 (breakout VCC) | **10 kohm resistor** (/CS pull-up: the part stays deselected while the pad is OFF; B1b needs it, harmless for B1) |

**DSLogic** (threshold **1.5 V**):

| Probe | Breadboard | Line |
|---|---|---|
| probe 0 | row 29 | breakout SLK (= CLK) |
| probe 1 | row 30 | breakout D1 (= DI, the flash's data IN) |
| probe 2 | row 26 | breakout CS (/CS) |
| probe 3 | row 27 | breakout D0 (= DO, the flash's data OUT) |
| GND | row 28 | breakout GND |

- Rate **10 MHz**, depth **20M samples** (2 s; the run is about 1.2 s: erase, the 1.0 s wait, program, the 0.05 s wait, read -- the capture must hold ALL THREE phases)
- Trigger: **probe 2 (CS) FALLING**, pre-trigger 1 %; arm it BEFORE the run

- **Run, in this order**:
  1. DSView: the settings above, then **Start**; wait until it shows **waiting for trigger**
  2. `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/w25q_m3/config.json --record fpga/bench/switchboard/records/w25q_m3_<date>_hwsb5.json --prog-log <program log>` -- three phases, about 1.2 s; the PC prints the status, 53 46 44 50 and the four bytes it wrote; it ends `BENCH-RUN: PENDING-CAPTURE` (the chip side passed; PASS needs the capture)
  3. DSView: **save** the capture as `fpga/bench/switchboard/captures/w25q_m3_<date>_hwsb5.dsl` (the .dsl only)
- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/w25q_m3_<date>_hwsb5.dsl fpga/bench/switchboard/progs/w25q_m3/config.json --record fpga/bench/switchboard/records/w25q_m3_<date>_hwsb5.json` -- it must print `CAPTURE-JUDGE w25q_m3: ... PASS` and the record's verdict becomes PASS (or FAIL).

- **Power**: VCC (row 25) <- J11 pin 2 (3V3); GND (row 28) <- J11 pin 1.
- **Pull-ups**: /CS: 10k to 3V3 (the run reloads the chip between its three phases; the pad is OFF with its pull-down meanwhile); /WP and /HOLD are tied on the breakout.
- **Before power**: J11 3V3 only.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: B1b's three images with SCK parked HIGH before each of the 8 CS frames. Erases only the part's last 4 KB sector (7FF000h), as B1b. Simulated 12-22: fpga/sim/run_bench_core.py --arm w25q_m3. Capture judge: per phase burst SCK = 1 at every CS fall, the data margin, sigrok spi cpol 1 cpha 1: every frame's MOSI the program's, status not BUSY, SFDP 53 46 44 50, the read == the run's bytes; the WHOLE capture must hold the three phases in order (8 CS falls). SCK is LOW at the CS rise of the status / SFDP / read frames (a SHIFTIN's collect phase): not the textbook mode-3 idle, harmless (the part acts on CS rise only for the erase / program frames, which end high).

### B2 SPI FRAM MB85RS64V: RDID + write / read-back (HW-10) -- `spifram`

Part: MB85RS64V on the Adafruit breakout, header VCC GND HOLD SCK MISO MOSI CS WP in rows 25-32 (the HW_BENCH §8 model).

| Row | What goes in it |
|---|---|
| 25 | VCC |
| 26 | GND |
| 27 | HOLD |
| 28 | SCK |
| 29 | MISO |
| 30 | MOSI |
| 31 | CS |
| 32 | WP |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 26 | GND | - |
| 2 | J11 pin 2 3V3 | row 25 | VCC | - |
| 3 | J11 pin 3 (B20) | row 28 | SCK | uo_out[1], push-pull out |
| 4 | J11 pin 4 (A20, the inner pin) | row 30 | MOSI | uo_out[2], push-pull out |
| 5 | sniffer CLK (AA20) | row 31 | CS | uo_out[3], push-pull out |
| 6 | sniffer DAT0 (AB18) | row 29 | MISO | uio[0], input |

- **Plus, on the breadboard**:
  - jumper: row 27 -> row 25  (HOLD to VCC)
  - jumper: row 32 -> row 25  (WP to VCC)
  - 10 kohm: row 31 -> row 25  (CS pull-up: deselected while the chip is held and the pad is OFF)
- **DSLogic** (threshold 1.5 V; optional): probe 0 -> row 28, probe 1 -> row 30, probe 2 -> row 31, probe 3 -> row 29, GND -> row 26.
- **Run, in this order**:
  1. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/spifram/config.json --record fpga/bench/switchboard/records/spifram_<date>.json --prog-log <program log>`

- **Power**: VCC (row 25) <- J11 pin 2 (3V3); GND (row 26) <- J11 pin 1.
- **Pull-ups**: the 10k on CS; HOLD and WP jumpered to VCC.
- **Before power**: the part is 3.0-3.6 V: J11 3V3 only.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: PASSED 12-13 and on HW-SB4 12-14 (records/spifram_2026-12-14_hwsb4.json + records/spifram_repeats_2026-12-14_hwsb4/, 1 + 21 runs, RDID 04 7F 03 02); fresh random data every run.

### B20 PIT width PICO SWEEP: PIO pulses across the prescaler range (v2.1 EN_PITW) -- `pitw_pico_bin_s0`

Part: the Pico 2 (fpga/bench/pico/pulse_sweep.py: one PIO state machine at 150 MHz) on GP15; one 330 ohm.

| Row | What goes in it |
|---|---|
| 25 | the 330 ohm's far leg (its other leg in row 21 = Pico GP15) + J11 B20's jumper |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 LEFT (Pico pin 18 GND; hole a/b) | Pico GND (pin 18) | - |
| 2 | J11 pin 3 (B20) | row 25 | 330 ohm -> Pico GP15 | uio[3], input |

- **Plus, on the breadboard**:
  - 330 ohm: row 21 LEFT (Pico pin 20 GP15; hole a/b) -> row 25  (GP15's series resistor (limits a wiring mistake to 10 mA))
- **DSLogic** (threshold 1.5 V; optional): probe 0 -> row 25, GND -> row 19 LEFT (Pico pin 18 GND; hole a/b).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py`
  2. per step, start the Pico FIRST: `mpremote connect COM4 exec "import pulse_sweep; pulse_sweep.main('<step>', 20)"`
  3. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/<config>/config.json --record fpga/bench/switchboard/records/<config>_<date>.json --prog-log <program log>` -- the step's config, within its 20 s; the Pico prints `stall 0` at the end (stall 1: the run does not count)
  4. steps -> configs: bin_s0 -> pitw_pico_bin_s0; edge_in_s3 -> pitw_pico_edge_in_s3; edge_out_s3 -> pitw_pico_edge_out_s3; servo3ms -> pitw_pico_ovf_s0 AND pitw_pico_val_s1; below_s6 -> pitw_pico_below_s6; bdry_in_s3 -> pitw_pico_bdry_in_s3 (69 ticks -> BIN); bdry_out_s3 -> pitw_pico_bdry_out_s3 (66 ticks -> no width record): V21-9's boundary 67.5 ticks from both sides

- **Power**: the Pico from USB; Pico GND (pin 18, LEFT row 19) <- J11 pin 1.
- **Pull-ups**: none (the Pico drives the line push-pull; the chip pin is IN).
- **Before power**: S1.
- **Before power**: the 330 ohm in series on GP15.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: needs HW-SB4 ('B'). Judged by tolerance only: 1 + (2 + W x 100 ppm) / 2^s ticks (+1/16 on a BIN mean); a no-claim step passes only with NO width record on uio[3].

### B21 V21-9 tier 1 LOOPBACK: real WS2812 / DShot / SENT frames and the chip's own outputs from GEN -- `pitw_t1_lb_ws2812_s0`

Part: none: the switchboard's generator (pe_bench_core.v GEN) plays the frames on the AA20 pad; the chip samples that pad (IN, uio[3]). Nothing on the breadboard.

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | none | the DSLogic's GND, only if probing AA20 | - |
| 2 | sniffer CLK (AA20) | none | NOTHING -- the glue drives AA20 itself (push-pull, table bit 6 GEN): leave it unconnected | uio[3], input |

- **Run, in this order**:
  1. one run per config (`bench.py run` reads the results with 'B'; every one is cycle-exact: its record must equal the config's sim_record): pitw_t1_lb_ws2812_s0, _ws2812_s2, _chipws_s0, _dshot300_s0, _dshot300_s2, _dshot150_s0, _dshot150_s3, _dshot600_s2, _chipdshot_s0, _sent_s0, _sent_s6: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/<config>/config.json --record fpga/bench/switchboard/records/<config>_<date>.json --prog-log <program log>`

- **Power**: none.
- **Pull-ups**: none.
- **Before power**: AA20 (sniffer CLK) has nothing attached: the glue drives it push-pull while the run is live.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: needs HW-SB4 (GEN + 'B'). A pass: the run prints `PIT width (...)` with the expected claim, the record == sim_record.

### B22 V21-9 tier 1 PICO FRAMES: real DShot300 / DShot150 / SENT / WS2812 frames from PIO -- `pitw_t1_pico_dshot300_s0`

Part: the Pico 2 (fpga/bench/pico/pulse_sweep.py, DMA-fed) on GP15; one 330 ohm -- the B20 wiring.

| Row | What goes in it |
|---|---|
| 25 | the 330 ohm's far leg (its other leg in row 21 = Pico GP15) + J11 B20's jumper |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 LEFT (Pico pin 18 GND; hole a/b) | Pico GND (pin 18) | - |
| 2 | J11 pin 3 (B20) | row 25 | 330 ohm -> Pico GP15 | uio[3], input |

- **Plus, on the breadboard**:
  - 330 ohm: row 21 LEFT (Pico pin 20 GP15; hole a/b) -> row 25  (GP15's series resistor (limits a wiring mistake to 10 mA))
- **DSLogic** (threshold 1.5 V; optional): probe 0 -> row 25, GND -> row 19 LEFT (Pico pin 18 GND; hole a/b).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py`
  2. per config, start the Pico FIRST: `mpremote connect COM4 exec "import pulse_sweep; pulse_sweep.main('<step>', 20)"`
  3. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/<config>/config.json --record fpga/bench/switchboard/records/<config>_<date>.json --prog-log <program log>` -- within the 20 s; the Pico prints `stall 0` (stall 1: does not count)
  4. steps -> configs: dshot300 -> pitw_t1_pico_dshot300_s0 AND _dshot300_s2; dshot150 -> pitw_t1_pico_dshot150_s3; sent3us -> pitw_t1_pico_sent_s0 AND _sent_s6; ws2812 -> pitw_t1_pico_ws2812_s1

- **Power**: the Pico from USB; Pico GND (pin 18, LEFT row 19) <- J11 pin 1.
- **Pull-ups**: none (the Pico drives the line push-pull; the chip pin is IN).
- **Before power**: S1.
- **Before power**: the 330 ohm in series on GP15.
- **Before power**: NO ESC on this line: the dshot300 / dshot150 steps carry THROTTLE values up to 2047 (B23 uses esc_safe).
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: needs HW-SB4 ('B'). Judged by tolerance (1 + (2 + W x 100 ppm) / 2^s ticks, +1/16 on a BIN mean).

### B23 V21-9 tier 1 on a REAL ESC's signal line: DShot300 / DShot150, stop + beacon frames only -- `pitw_t1_part_esc300_s2`

Part: one ESC (BLHeli_32 / AM32 / Bluejay, DShot) with its motor, mounted, NO PROPELLER; the Pico 2 as the flight controller (pulse_sweep.py steps esc_safe300 / esc_safe150) on GP15 through 330 ohm.

| Row | What goes in it |
|---|---|
| 25 | node S: the 330 ohm's far leg (other leg in row 21 = Pico GP15) + the ESC's signal wire + J11 B20's jumper |
| 26 | GND node: J11 pin 1 + the ESC's signal GND (the thin lead beside the signal) + jumper from Pico GND |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 26 | GND node (the ONE shared ground) | - |
| 2 | J11 pin 3 (B20) | row 25 | node S: the ESC's signal | uio[3], input |

- **Plus, on the breadboard**:
  - 330 ohm: row 21 LEFT (Pico pin 20 GP15; hole a/b) -> row 25  (GP15 -> node S)
  - jumper: row 19 LEFT (Pico pin 18 GND; hole a/b) -> row 26  (Pico GND to the GND node)
- **DSLogic** (threshold 1.5 V; optional): probe 0 -> row 25, GND -> row 26.
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py`
  2. board on, Pico on, start the step: `mpremote connect COM4 exec "import pulse_sweep; pulse_sweep.main('esc_safe300', 60)"`
  3. THEN power the ESC (it must see zero-throttle frames at power-up to arm): power-up tones, the arming tone, then beeps on the BEACON1 frames
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_t1_part_esc300_s2/config.json --record fpga/bench/switchboard/records/pitw_t1_part_esc300_s2_<date>.json --prog-log <program log>` -- within the 60 s
  5. after the run: unplug the ESC's supply FIRST, then stop the Pico
  6. the same for esc_safe150 -> pitw_t1_part_esc150_s3 (BIN 150 / 300)

- **Power**: the ESC + motor from THEIR OWN supply (current-limited to ~1 A), its leads to the ESC's power pads ONLY, never to the breadboard. The Pico from USB.
- **Pull-ups**: none (the Pico drives push-pull through 330 ohm).
- **Before power**: S1.
- **Before power**: no propeller.
- **Before power**: the ESC's supply current-limited.
- **Before power**: the BEC / 5 V lead (red) insulated, in no row.
- **Before power**: the signal pair's ground is the thin lead beside the signal, not the power ground.
- **Before power**: S3 FIRST, the ESC powered alone, its signal on row 25, the 330 ohm and J11 B20's jumper OUT: row 25 with R = 100 kohm (a line with a PULL-UP: a 10k pair loads it with 20 kohm, and a 10k pull-up to 5 V would then read 3.3 V -- the wrong verdict) -- over 3.6 V = STOP. the VCHECK block (rows 57-63, nothing else in them): a jumper from the line's row to row 57; R from row 57 to row 60 and an equal R from row 60 to row 63; jumper row 60 -> Pico GP26 (pin 31, RIGHT row 11, hole i/j); jumper row 63 -> Pico GND (pin 38, RIGHT row 4, hole i/j); a jumper from the module's GND row to row 63; then `mpremote connect COM4 run fpga/bench/pico/vcheck.py`; take the block out again before the pad's jumper goes on.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: needs HW-SB4 ('B'). The frames are DShot commands 0 (MOTOR_STOP) and 1 (BEACON1): NO THROTTLE VALUE IS EVER SENT. The arming tone + beeps go in the run's note.

### B24 V21-9 tier 1 on a REAL WS2812B: LED 1's own re-timed DOUT -- `pitw_t1_part_ws2812_dout_s1`

Part: a short WS2812B strip (>= 2 LEDs; leads VDD, DIN, GND, and a lead SOLDERED to the pad between LED 1 and LED 2 = DOUT 1), the Pico 2 driving its DIN (step ws2812), a 1N4001 (any silicon diode), 1 kohm + 2.2 kohm.

| Row | What goes in it |
|---|---|
| 25 | DIN node: the 330 ohm's far leg (other leg in row 21 = Pico GP15) + the strip's DIN |
| 27 | VBUS node: jumper from Pico VBUS + the diode's PLAIN end (anode) |
| 30 | strip VDD node (~4.3 V): the diode's BANDED end (cathode) + the strip's VDD |
| 32 | GND node: J11 pin 1 + the strip's GND + jumper from Pico GND + the 2.2 kohm's bottom |
| 34 | the DOUT 1 lead + the 1 kohm's top |
| 37 | the divider's middle: 1 kohm + 2.2 kohm + J11 B20's jumper |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 32 | GND node | - |
| 2 | J11 pin 3 (B20) | row 37 | the divider's middle (DOUT 1 scaled to 2.96 V) | uio[3], input |

- **Plus, on the breadboard**:
  - 330 ohm: row 21 LEFT (Pico pin 20 GP15; hole a/b) -> row 25  (GP15 -> DIN)
  - jumper: row 2 RIGHT (Pico pin 40 VBUS (USB 5 V); hole i/j) -> row 27  (Pico VBUS (USB 5 V))
  - diode: row 27 -> row 30  (band toward row 30: VDD ~4.3 V, so the Pico's 3.3 V DIN clears 0.7 VDD = 3.0 V)
  - jumper: row 19 LEFT (Pico pin 18 GND; hole a/b) -> row 32  (Pico GND)
  - 1 kohm: row 34 -> row 37  (divider top)
  - 2.2 kohm: row 37 -> row 32  (divider bottom: 2.2 / 3.2 x 4.3 = 2.96 V)
- **DSLogic** (threshold 1.5 V; optional): probe 0 -> row 37, GND -> row 32.
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import pulse_sweep; pulse_sweep.main('ws2812', 20)"` -- LED 1 lights 0x10E040 and forwards LEDs 2-3's 48 bits
  3. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_t1_part_ws2812_dout_s1/config.json --record fpga/bench/switchboard/records/pitw_t1_part_ws2812_dout_s1_<date>.json --prog-log <program log>` -- within the 20 s

- **Power**: strip VDD from the Pico's VBUS (pin 40, RIGHT row 2) THROUGH the diode (row 27 -> row 30); strip GND on row 32.
- **Pull-ups**: none; DOUT swings to VDD (~4.3 V): ONLY through the divider (rows 34-37-32) to the pad.
- **Before power**: S1.
- **Before power**: the diode's band toward row 30 (the strip).
- **Before power**: S3 FIRST, J11 B20's jumper OFF: row 30 (strip VDD) with R = 10 kohm (a driven line): ~4.3 V; over 5.2 V = STOP (the divider's top would pass 3.6 V); then, the step running, row 37 must read <= 3.6 V. the VCHECK block (rows 57-63, nothing else in them): a jumper from the line's row to row 57; R from row 57 to row 60 and an equal R from row 60 to row 63; jumper row 60 -> Pico GP26 (pin 31, RIGHT row 11, hole i/j); jumper row 63 -> Pico GND (pin 38, RIGHT row 4, hole i/j); a jumper from the module's GND row to row 63; then `mpremote connect COM4 run fpga/bench/pico/vcheck.py`; take the block out again before the pad's jumper goes on.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: needs HW-SB4 ('B'). The claim is BIN or MANCHESTER: the run records which, and judges the widths against the WS2812B tables (T0H 0.22-0.55, T1H 0.58-1.0 us).

### B24 on the SKC6812 stick (12-16): the chip sniffs the stick's OWN re-timed output -- LED 8's DOUT, out of the stick's DOUT-end header -- `pitw_t1_part_sk6812_dout_s1`

Part: the B26 board as it stands (the Pico on GP15 through 330 ohm, the shifter, the stick on its DIN-end header) + a header soldered on the stick's DOUT end (GND, DOUT, 5VDC, GND: only DOUT is used) + two 330 ohm + one 1 kohm for the divider (5 V x 1000 / 1660 = 3.0 V into the pad). NO diode: the shifter drives DIN at 5 V.

**Setup 1 -- SETUP 1, THE STAND-IN (NO wiring change from B26): the Pico plays LED 8's DOUT at SK6812 typical timing straight into J11 B20 -- the chip's sniff and the SK6812 judge on a known wire, no stick.**

| Row | What goes in it |
|---|---|
| 25 | the Pico's wire: the 330 ohm's far leg (its other leg in row 21 = Pico GP15) + J11 B20's jumper + DSLogic probe 0 |
| 33 | GND node: J11 pin 1 + the jumper from Pico GND (pin 18) (the B26 board's) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 33 | GND node | - |
| 2 | J11 pin 3 (B20) | row 25 | 330 ohm -> Pico GP15 | uio[3], input |

- **Plus, on the breadboard**:
  - 330 ohm: row 21 LEFT (Pico pin 20 GP15; hole a/b) -> row 25  (GP15's series resistor (B22's))
  - jumper: row 19 LEFT (Pico pin 18 GND; hole a/b) -> row 33  (Pico GND (pin 18) to the GND node)
- **DSLogic** (threshold 1.5 V; none needed (the judge is the chip's store)): probe 0 -> row 25, GND -> row 19 LEFT (Pico pin 18 GND; hole a/b).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import pulse_sweep; pulse_sweep.main('sk6812_fwd', 60)"`
  3. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_t1_pico_sk6812_s1/config.json --record fpga/bench/switchboard/records/pitw_t1_pico_sk6812_s1_<date>.json --prog-log <program log>` -- within the 60 s
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/pitw_t1_part_sk6812_dout_s1/config.json --record <that record>`.

**Setup 2 -- SETUP 2, THE STICK: the Pico drives the stick through the shifter; the stick's DOUT comes back through the divider into J11 B20.**

| Row | What goes in it |
|---|---|
| 25 | the Pico's wire: the 330 ohm's far leg (row 21 = Pico GP15) + the jumper to row 36 (J11 B20's jumper OUT of this row) |
| 30 | 3V3 node: J11 pin 2 + the shifter's LV |
| 33 | GND node: J11 pin 1 + the shifter's GND (top) + the shifter's GND (bottom) + the stick's GND (DIN end) + jumper from Pico GND + the jumper to row 54 |
| 36 | LV data: the jumper from row 25 + the shifter's LV1 + DSLogic probe 0 (J11 A20's jumper OUT of this row and OFF the board) |
| 39 | 5 V node: jumper from Pico VBUS + the shifter's HV + the stick's 5VDC (DIN end) + the 1 kohm's top |
| 42 | HV data: the shifter's HV1 + the stick's DIN + the 1 kohm's bottom |
| 45 | the stick's DOUT (DOUT-end header, M-F lead) + the first 330 ohm |
| 48 | the first 330 ohm's other leg + the second 330 ohm |
| 51 | the divider's middle: the second 330 ohm's other leg + the divider's 1 kohm + J11 B20's jumper + DSLogic probe 1 |
| 54 | GND for the divider: the 1 kohm's other leg + the jumper from Pico GND pin 13 (LEFT row 14; row 33 was full on the bench 12-16) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 33 | GND node | - |
| 2 | J11 pin 2 3V3 | row 30 | shifter LV (the BOARD's 3V3) | - |
| 3 | J11 pin 3 (B20) | row 51 | the divider's middle: the stick's DOUT at 3.0 V | uio[3], input |

- **Plus, on the breadboard**:
  - 330 ohm: row 21 LEFT (Pico pin 20 GP15; hole a/b) -> row 25  (GP15's series resistor (in place))
  - jumper: row 25 -> row 36  (the Pico's wire to the shifter's LV1)
  - jumper: row 19 LEFT (Pico pin 18 GND; hole a/b) -> row 33  (Pico GND (pin 18) to the GND node)
  - jumper: row 2 RIGHT (Pico pin 40 VBUS (USB 5 V); hole i/j) -> row 39  (the Pico's VBUS = USB 5 V (in place))
  - 1 kohm: row 42 -> row 39  (the HV pull-up (in place, B14's speed fix))
  - 330 ohm: row 45 -> row 48  (divider top, first half)
  - 330 ohm: row 48 -> row 51  (divider top, second half (660 ohm in all))
  - 1 kohm: row 51 -> row 54  (divider bottom: 5 V x 1000 / 1660 = 3.0 V)
  - jumper: row 14 LEFT (Pico pin 13 GND; hole a/b) -> row 54  (Pico GND (pin 13) to the divider's bottom (as built 12-16))
- **DSLogic** (threshold 1.5 V; WITNESS ONLY (no capture judge): THRESHOLD 1.5 V, 100 MHz, 1M samples, trigger probe 1 RISING; probe 0 = what the stick is told, probe 1 = what LED 8 sends on): probe 0 -> row 36, probe 1 -> row 51, GND -> row 19 LEFT (Pico pin 18 GND; hole a/b).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import pulse_sweep; pulse_sweep.main('stick_dout', 60)"` -- the stick lights 8 x dim white (0x080808): it took its 192 bits
  3. DSView: the settings above, START
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_t1_part_sk6812_dout_s1/config.json --record fpga/bench/switchboard/records/pitw_t1_part_sk6812_dout_s1_<date>.json --prog-log <program log>` -- within the 60 s
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/pitw_t1_part_sk6812_dout_s1/config.json --record <that record>`.

- **Power**: the stick and the shifter's HV from the Pico's VBUS (pin 40, RIGHT row 2: USB 5 V) on row 39 (B26's); the shifter's LV from J11 3V3 (row 30); ONE ground (row 33 + row 54 via Pico GND pin 13). The stick's DOUT-end 5VDC and GND: in no row.
- **Pull-ups**: the shifter's own 10k + 1 kohm on HV1 (B14's). DOUT is push-pull 0..5 V: ONLY through the divider (rows 45-48-51-54) to the pad.
- **Before power**: S1: the Pico's 3V3 (pin 36) in no row; VBUS (5 V) only on row 39.
- **Before power**: SETUP 2: J11 A20's jumper OFF the board (the chip drives nothing); J11 B20's jumper only on row 51.
- **Before power**: SETUP 2, BEFORE J11 B20 goes on row 51: the Pico running, row 51 to GND on the meter (knob stop 1, V DC): under 3.3 V average (DOUT idles low: expect well under 1 V); over 3.6 V = STOP.
- **Before power**: the DSLogic never on rows 39, 42 or 45 (5 V lines).
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: needs HW-SB5 (V21-9). The claim (tier1.py): BIN in the SK6812 tables (T0H 0.15-0.45, T1H 0.45-0.75 us) or the WS2812B's, or MANCHESTER; the run records which. The stand-in (setup 1) is the sim's arm (pitw_t1_pico_sk6812_s1), pinned at NRZ_ASYNC: its exact 300 ns grid keeps v2's own class (the board gave VAL, 12-16), so a stand-in FAIL here is the known v2 limit; the stick's own timing is bench only. pitw_t1_part_ws2812_dout_s1 (a WS2812B strip, the pad after LED 1, the diode) is unchanged.

### B25 V21-9 tier 1 on a REAL SENT sensor: TLE4998S3 (its own SENT output, tick 3 us +- its oscillator) -- `pitw_t1_part_tle4998_s6`

Part: an Infineon TLE4998S3 (3-pin SSO; PIN TABLE FROM ITS DATASHEET BEFORE POWER: the desk assumption is 1 VDD, 2 GND, 3 OUT -- UNVERIFIED) in rows 25-27, a 4.7 kohm pull-up, a 100 nF, a magnet.

| Row | What goes in it |
|---|---|
| 25 | sensor pin 1 VDD (5 V) + jumper from Pico VBUS + the 100 nF |
| 26 | sensor pin 2 GND + J11 pin 1 + jumper from Pico GND + the 100 nF |
| 27 | sensor pin 3 OUT (open drain) + the 4.7 kohm + J11 B20's jumper |
| 29 | 3V3 node: J11 pin 2 + the 4.7 kohm's top |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 26 | sensor GND | - |
| 2 | J11 pin 2 3V3 | row 29 | the pull-up's 3V3 (the BOARD's) | - |
| 3 | J11 pin 3 (B20) | row 27 | sensor OUT | uio[3], input |

- **Plus, on the breadboard**:
  - jumper: row 2 RIGHT (Pico pin 40 VBUS (USB 5 V); hole i/j) -> row 25  (Pico VBUS = the sensor's 5 V)
  - 100 nF: row 25 -> row 26  (at the sensor)
  - jumper: row 19 LEFT (Pico pin 18 GND; hole a/b) -> row 26  (Pico GND)
  - 4.7 kohm: row 27 -> row 29  (OUT pull-up to J11 3V3 (never to 5 V): 2.24 V worst case against the pad's pull-down)
- **DSLogic** (threshold 1.5 V; optional): probe 0 -> row 27, GND -> row 26.
- **Run, in this order**:
  1. no Pico step plays (pulse_sweep stopped; GP15 not wired); the Pico gives VBUS and the S3 check only
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_t1_part_tle4998_s6/config.json --record fpga/bench/switchboard/records/pitw_t1_part_tle4998_s6_<date>_still.json --prog-log <program log>` with the magnet still, then `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/pitw_t1_part_tle4998_s6/config.json --record fpga/bench/switchboard/records/pitw_t1_part_tle4998_s6_<date>_moving.json --prog-log <program log>` with it moving (the claim must hold on both)

- **Power**: sensor VDD 5 V from the Pico's VBUS (pin 40, RIGHT row 2) on row 25, 100 nF to GND at the sensor.
- **Pull-ups**: 4.7 kohm from OUT (row 27) to J11 pin 2 (row 29): the open drain pulled to the BOARD's 3.3 V.
- **Before power**: S1.
- **Before power**: the pin table from the datasheet.
- **Before power**: the pull-up to row 29 (J11 3V3), NOT to row 25 (5 V).
- **Before power**: S3 FIRST, J11 B20's jumper OFF, the sensor powered: row 27 with R = 100 kohm (a line with a PULL-UP: a 10k pair loads it with 20 kohm, and a 10k pull-up to 5 V would then read 3.3 V -- the wrong verdict): idle ~3.3 V, never over 3.6 V. the VCHECK block (rows 57-63, nothing else in them): a jumper from the line's row to row 57; R from row 57 to row 60 and an equal R from row 60 to row 63; jumper row 60 -> Pico GP26 (pin 31, RIGHT row 11, hole i/j); jumper row 63 -> Pico GND (pin 38, RIGHT row 4, hole i/j); a jumper from the module's GND row to row 63; then `mpremote connect COM4 run fpga/bench/pico/vcheck.py`; take the block out again before the pad's jumper goes on.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: needs HW-SB4 ('B'). Judged: VAL V2 with Wmin / Wmax / Tmin inside the SENT ranges for a 3 us +- 20 % tick.

### B26 THE FULL LOOP on one wire, WS2812: the Pico sends, the chip sniffs, the host builds, the chip speaks, the stick shows (filmed) -- `loop_ws2812`

Part: the Pico 2 (pulse_sweep.py step b26) on GP15 through 330 ohm -- B22's wiring -- AND, at the same time, the Adafruit 1426 NeoPixel Stick 8, SKC6812 LEDs (marked P1426F; its DIN-end header, soldered 12-15: GND, DIN, 5VDC, GND -- one GND lead is enough) behind a BSS138-type level shifter (LV, LV1, GND, HV, HV1) -- B14's, rows 30-42, 3 apart (re-laid 12-16) -- the stick and the shifter OFF the breadboard on M-F jumpers / leads, 5 V from the Pico's VBUS; plus 1 kohm (B14's HV pull-up). BOTH wires stay in place for the whole run: the camera never sees a rewire.

**Setup 1 -- ONE SETUP, BOTH WIRES: the SNIFF runs read J11 B20 (the Pico), the SPEAK run drives J11 A20 (the stick).**

| Row | What goes in it |
|---|---|
| 25 | the Pico's wire: the 330 ohm's far leg (its other leg in row 21 = Pico GP15) + J11 B20's jumper + DSLogic probe 0 |
| 30 | 3V3 node: J11 pin 2 + the shifter's LV |
| 33 | GND node: J11 pin 1 + the shifter's GND (top) + the shifter's GND (bottom) + the stick's GND + jumper from Pico GND |
| 36 | LV data: J11 A20's jumper + the shifter's LV1 + DSLogic probe 1 |
| 39 | 5 V node: jumper from Pico VBUS + the shifter's HV + the stick's 5VDC + the 1 kohm's top |
| 42 | HV data: the shifter's HV1 + the stick's DIN + the 1 kohm's bottom |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 33 | GND node (the ONE shared ground) | - |
| 2 | J11 pin 2 3V3 | row 30 | shifter LV (the BOARD's 3V3) | - |
| 3 | J11 pin 3 (B20) | row 25 | 330 ohm -> Pico GP15 (the SNIFF runs: the chip listens) | uio[3], input |
| 4 | J11 pin 4 (A20, the inner pin) | row 36 | shifter LV1 (the SPEAK run: the chip drives) | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - 330 ohm: row 21 LEFT (Pico pin 20 GP15; hole a/b) -> row 25  (GP15's series resistor (B22's))
  - jumper: row 19 LEFT (Pico pin 18 GND; hole a/b) -> row 33  (Pico GND (pin 18) to the GND node)
  - jumper: row 2 RIGHT (Pico pin 40 VBUS (USB 5 V); hole i/j) -> row 39  (the Pico's VBUS = USB 5 V for the stick and the shifter's HV (B14's))
  - 1 kohm: row 42 -> row 39  (the HV pull-up (NOT the shifter's 10k alone: B14's speed check, 66 ns rise))
- **DSLogic** (threshold 1.5 V; NOT the 1.5 V: THRESHOLD 1.0 V for this sheet (DSView's 1.8 V-logic setting, ~0.9 V, will do), 100 MHz, 10M samples (0.1 s), TRIGGER: probe 1 FALLING edge (the speak program's first LEVEL low after the release), pre-trigger 10 %; start it BEFORE the loop. WHY 1.0 V: while J11 A20 is OFF (every sniff run, and after the speak) the HV 1k feeds the BSS138 and LV1 idles at ~1.7 V (3.3 V - its Vth) -- at 1.5 V that is marginal (spurious edges, a false trigger); at 1.0 V it reads a clean 1, the chip's lows a clean 0): probe 0 -> row 25, probe 1 -> row 36, GND -> row 19 LEFT (Pico pin 18 GND; hole a/b).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py`
  2. board ON (HW-SB5 = V21-9), the stick on its leads: dark from power-up (no frame yet)
  3. start the Pico FIRST: `mpremote connect COM4 exec "import pulse_sweep; pulse_sweep.main('b26', 600)"` -- 10 minutes of the b26 frame (pixel 1 RED, 2 GREEN, 3 BLUE)
  4. DSView: the settings above, START (it waits for the trigger)
  5. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/loop_ws2812.py run COM6 --prog-log <program log> --build-log <build log>` -- the banners 1 SNIFF (up to 6 tries: each one a bench run of pitw_t1_pico_b26_s1), 2 SPEC (T0H / T1H, the pixels and their colours), 3 PROGRAM (built: its image and feed sha256), 4 SPEAK; the stick lights at 4
  6. DSView triggered at 4: save it as fpga/bench/switchboard/captures/loop_ws2812_<date>.dsl
  7. `python fpga/host/loop_ws2812.py capture fpga/bench/switchboard/records/loop_ws2812_<date>/loop.json fpga/bench/switchboard/captures/loop_ws2812_<date>.dsl` -- 5 THE WIRES: PASS (the chip's frame == the Pico's, bit for bit), LOOP PASS
  8. the Pico prints `stall 0` at the end (stall 1: the run does not count)
- **Capture judge**: step 7 (`loop_ws2812.py capture`: the run's own generated config, both wires; it writes the speak record's capture section and the loop record's verdict)

- **Power**: the stick and the shifter's HV from the Pico's VBUS (pin 40, RIGHT row 2: USB 5 V) on row 39; the shifter's LV from J11 3V3 (row 30); ONE ground (row 33). The Pico from USB.
- **Pull-ups**: the shifter's own 10k on LV1 / HV1, + 1 kohm from HV1 (row 42) to 5 V (row 39: B14's speed fix). With J11 A20 OFF the stick's DIN idles HIGH (~4.2 V: the 1k through the BSS138): harmless -- the speak run's first act is 300 us low (a reset), and after its latch the idle high starts no bit the stick ever finishes, so the colours hold. J11 B20 has none (the Pico drives push-pull).
- **Before power**: S1: the Pico's 3V3 (pin 36) in no row; VBUS (5 V) only on row 39.
- **Before power**: the 5 V never reaches a pad: J11 A20 only on row 36 (the LV side), J11 B20 only on row 25.
- **Before power**: the DSLogic only on rows 25 and 36 (3.3 V lines), never on row 42 (5 V data).
- **Before power**: the 330 ohm in series on GP15.
- **Before power**: nothing else on J11 B20 / A20.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: needs HW-SB5 (V21-9, the locked chip). THE CHAIN: the sniff (s 1, budget 2^16) gives the BIN record (T0H / T1H) and the store holds the capture; fpga/host/loop_ws2812.py builds the program from that record ALONE (the bits from the chip's own capture; ~58 % of sniffs hold a whole 3-pixel frame, so it sniffs up to 6 times, every try kept); exported by bench.py's path; the speak run loads it on the same bitstream. One folder per run: records/loop_ws2812_<date>/ (sniff_try*.json, loop_ws2812/ = the generated program, speak.json, loop.json). The tables (retimed 12-15, 6990a8e): the Pico sends T0H 333 / T1H 727 / T0L 980 / T1L 587 ns, inside EVERY table loop_ws2812 knows (WS2812B-V5, the older WS2812B, SK6812 -- the stick's family); the program stays inside the table(s) the sniff is in. No shifter at hand: B24's diode trick (the stick's 5VDC from VBUS through a 1N4001: VDD ~4.3 V, 3.3 V DIN clears 0.7 VDD) with J11 A20 -> 330 ohm -> DIN, the S3 check first. FILMING: frame the STICK (large, centre), the PICO with its USB lead, and the TERMINAL (the stage banners, a readable font); the stick must show pixel 1 RED, pixel 2 GREEN, pixel 3 BLUE -- the Pico's pattern, which the terminal's 2 SPEC lists before the stick lights; LEDs 4-8 stay dark. A wrong colour or order is a FAIL on camera, whatever the record says. Agent 2 reads the colours from the footage / a phone photo.

### B27 DMX512 to a real stage light (12-19): the chip sends DMX frames (~44 a second) through a MAX3485 into a 36-LED PAR light's DMX IN and sets its colour -- `dmx`

Part: ONE MAX3485 board 'RS485 V2.05' (5-pin header EN, VCC, RXD, TXD, GND -- labels from the CONTROLLER's side: RXD = data IN; 3-pin header GND, A, B), OFF the breadboard; a FEMALE 3-pin XLR (a screw-terminal adapter, or a cut XLR cable) into the light's DMX IN. DMX pins: 1 = GND, 2 = Data- (to the module's B), 3 = Data+ (to the module's A). The light on its own wall power, its DMX address 001.

| Row | What goes in it |
|---|---|
| 25 | 3V3 node: J11 pin 2 + module VCC + module EN (EN high = always talk) |
| 28 | GND node: J11 pin 1 + module GND (5-pin side) + the XLR's pin 1 wire + DSLogic GND |
| 31 | the chip's DMX data: J11 A20's jumper + module RXD (its DI) + DSLogic probe 0 |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 28 | GND node | - |
| 2 | J11 pin 2 3V3 | row 25 | 3V3 node: module VCC + EN | - |
| 3 | J11 pin 4 (A20, the inner pin) | row 31 | module RXD (DI) | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - wire: module A -> XLR pin 3  (Data+ (not on the breadboard))
  - wire: module B -> XLR pin 2  (Data- (not on the breadboard))
- **DSLogic** (threshold 1.5 V; THRESHOLD 1.5 V, 10 MHz, 5M samples (0.5 s: about 20 frames), probe 0 only, trigger probe 0 FALLING, pre-trigger 10 %): probe 0 -> row 31, GND -> row 28.
- **Run, in this order**:
  1. the light ON (wall power), its menu at DMX address 001 (A001)
  2. DSView: arm the triggered capture
  3. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/dmx/config.json --seconds 30 --record fpga/bench/switchboard/records/dmx_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/dmx/config.json --record <that record>`.

- **Power**: the module from J11 3V3 (row 25); the light from the wall, its DMX ground only shared (XLR pin 1).
- **Pull-ups**: none: the module drives the line; its own 120 ohm and bias resistors. Module TXD and its 3-pin GND: nothing. Rows 26-27, 29-30 empty.
- **Before power**: the module's EN on row 25 (3V3): EN low would make it listen, and nothing reaches the light.
- **Before power**: XLR pin 3 from the module's A, pin 2 from its B (swapped = inverted data, the light ignores it).
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: channels from address 1 = bench_progs.DmxLight.CHANNELS (default 255 255 0 0 0 0 0: dimmer full, red full, on a 7-channel PAR), set from the light's channel map before the run; frame = a 171-byte pattern x 3 (start code 00 first). Built 12-19; sim passed 12-20 (worst error 2 cycles); PASSED on HW-SB5 12-20 (run 2: solid red at address d001; run 1 flashed, the light not in DMX mode).

### B27 THE COLOUR SET (12-20): the same DMX program, one run per colour, for the video -- the chip sets every channel of the light's 7CH map -- `dmx_green`

Part: ONE MAX3485 board 'RS485 V2.05' (5-pin header EN, VCC, RXD, TXD, GND -- labels from the CONTROLLER's side: RXD = data IN; 3-pin header GND, A, B), OFF the breadboard; a FEMALE 3-pin XLR (a screw-terminal adapter, or a cut XLR cable) into the light's DMX IN. DMX pins: 1 = GND, 2 = Data- (to the module's B), 3 = Data+ (to the module's A). The light on its own wall power, its DMX address 001.

| Row | What goes in it |
|---|---|
| 25 | 3V3 node: J11 pin 2 + module VCC + module EN (EN high = always talk) |
| 28 | GND node: J11 pin 1 + module GND (5-pin side) + the XLR's pin 1 wire + DSLogic GND |
| 31 | the chip's DMX data: J11 A20's jumper + module RXD (its DI) + DSLogic probe 0 |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 28 | GND node | - |
| 2 | J11 pin 2 3V3 | row 25 | 3V3 node: module VCC + EN | - |
| 3 | J11 pin 4 (A20, the inner pin) | row 31 | module RXD (DI) | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - wire: module A -> XLR pin 3  (Data+ (not on the breadboard))
  - wire: module B -> XLR pin 2  (Data- (not on the breadboard))
- **DSLogic** (threshold 1.5 V; none needed (B27 passed on the capture; the judge here is the light)): probe 0 -> row 31, GND -> row 28.
- **Run, in this order**:
  1. the light ON, its menu at d001 (as B27 run 2)
  2. run 1, green: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/dmx_green/config.json --seconds 30 --record fpga/bench/switchboard/records/dmx_green_<date>.json --prog-log <program log>`
  3. run 2, blue: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/dmx_blue/config.json --seconds 30 --record fpga/bench/switchboard/records/dmx_blue_<date>.json --prog-log <program log>`
  4. run 3, white: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/dmx_white/config.json --seconds 30 --record fpga/bench/switchboard/records/dmx_white_<date>.json --prog-log <program log>`
  5. run 4, purple: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/dmx_purple/config.json --seconds 30 --record fpga/bench/switchboard/records/dmx_purple_<date>.json --prog-log <program log>`
  6. run 5, amber: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/dmx_amber/config.json --seconds 30 --record fpga/bench/switchboard/records/dmx_amber_<date>.json --prog-log <program log>`
  7. run 6, strobe: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/dmx_strobe/config.json --seconds 30 --record fpga/bench/switchboard/records/dmx_strobe_<date>.json --prog-log <program log>`
  8. run 7, audio: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/dmx_audio/config.json --seconds 30 --record fpga/bench/switchboard/records/dmx_audio_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/dmx_green/config.json --record <that record>`.

- **Power**: the module from J11 3V3 (row 25); the light from the wall, its DMX ground only shared (XLR pin 1).
- **Pull-ups**: none: the module drives the line; its own 120 ohm and bias resistors. Module TXD and its 3-pin GND: nothing. Rows 26-27, 29-30 empty.
- **Before power**: the module's EN on row 25 (3V3): EN low would make it listen, and nothing reaches the light.
- **Before power**: XLR pin 3 from the module's A, pin 2 from its B (swapped = inverted data, the light ignores it).
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: NO wiring change from `dmx` (B27). Channels from address 1 (dimmer, R, G, B, strobe, mode, speed): green 255 0 255 0 0 0 0, blue 255 0 0 255 0 0 0, white 255 255 255 255 0 0 0, purple 255 255 0 255 0 0 0, amber 255 255 100 0 0 0 0, strobe 255 255 255 255 128 0 0 (white, mid-speed strobe), audio 255 0 0 0 0 230 0 (mode 211-255: the light's sound-active show). The colour check is a PHONE PHOTO per run, read by agent 2.

### B28 Manchester (IEEE 802.3) TX at 10 Mb/s: the symbol generator's Manchester path, A / B differential, LOOPED (new, 12-25) -- `manch10`

Part: NO part: the chip's line A (J11 A20) and line B (the sniffer CLK, AA20) straight to the DSLogic.

**What you grab**:

| # | What you grab | What it is | Why |
|---|---|---|---|
| 1 | **3** F-M jumpers | female end on J11 / the sniffer, male end in a breadboard row | J11 pin 1 (GND), J11 pin 4 (A20 = line A) and the sniffer CLK (AA20 = line B) to their rows |
| 2 | DSLogic, probe leads **0** and **1** + its GND lead | the logic analyser on USB, DSView open | THE JUDGE: the frames are decoded off these two probes (there is no part on the line) |

**Wiring change**: a CLEAR board (§8), then the 3 jumpers below. The same two board pins as B8 10BASE-T (J11 A20, the sniffer CLK) -- WITHOUT the 220 ohm resistors and the MagJack: nothing on the lines but the probes.

| Row | What goes in it |
|---|---|
| 26 | line A: J11 A20's jumper + DSLogic probe 0 |
| 32 | line B: the sniffer CLK's jumper + DSLogic probe 1 |
| 38 | GND: J11 pin 1's jumper + the DSLogic's GND lead |

**Start from a clear board** (or leave the B1 rows as they are: this table IS them):

| # | From | To | Using |
|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 38 (GND: J11 pin 1's jumper + the DSLogic's GND lead), part pin **GND (the DSLogic's only)** | F-M jumper |
| 2 | J11 pin 4 (A20, the inner pin) = board pin 1: chip uo_out[1], push-pull out | row 26 (line A: J11 A20's jumper + DSLogic probe 0), part pin **line A (nothing but probe 0)** | F-M jumper |
| 3 | sniffer CLK (AA20) = board pin 2: chip uo_out[2], push-pull out | row 32 (line B: the sniffer CLK's jumper + DSLogic probe 1), part pin **line B (nothing but probe 1)** | F-M jumper |

**DSLogic** (threshold **1.5 V**):

| Probe | Breadboard | Line |
|---|---|---|
| probe 0 | row 26 | line A: J11 A20's jumper + DSLogic probe 0 |
| probe 1 | row 32 | line B: the sniffer CLK's jumper + DSLogic probe 1 |
| GND | row 38 | GND: J11 pin 1's jumper + the DSLogic's GND lead |

- Rate **250 MHz**, depth **1M samples (4 ms; about 90 frames)**
- Trigger: **probe 0 RISING**, pre-trigger 10 %; arm it BEFORE the run (the loop runs 10 s: any window of it holds dozens of frames)

- **Run, in this order**:
  1. DSView: the settings above, then **Start**; wait until it shows **waiting for trigger**
  2. `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/manch10/config.json --seconds 10 --record fpga/bench/switchboard/records/manch10_<date>_hwsb5.json --prog-log <program log>` -- a LOOP config, 10 s; it ends `BENCH-RUN: PENDING-CAPTURE` (the chip side passed; PASS needs the capture)
  3. DSView: **save** the capture as `fpga/bench/switchboard/captures/manch10_<date>_hwsb5.dsl` (the .dsl only)
- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/manch10_<date>_hwsb5.dsl fpga/bench/switchboard/progs/manch10/config.json --record fpga/bench/switchboard/records/manch10_<date>_hwsb5.json` -- it must print `CAPTURE-JUDGE manch10: ... PASS` (every whole frame D5 DE AD BE, B = NOT A) and the record's verdict becomes PASS (or FAIL).

- **Power**: none (the DSLogic on USB only).
- **Pull-ups**: none.
- **Before power**: S4: J11 pin 1 (GND) at the board EDGE, pin 4 (A20) the inner one -- the GND jumper on pin 1.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: test/run_manch.py's image UNCHANGED at h = 3 cycles a half-bit (50 ns: 10 Mb/s, 10BASE-T's rate; 12.5 samples at 250 MHz, as B8): the frame 55 55 55 55 D5 DE AD BE, LSB first, 802.3 (a 1 = low then high at mid-bit), B = NOT A every cycle, a 2,000-cycle gap (both low) between frames. Capture judge: capture_judge `manch10` (bench_progs.Manch10.decode_edges).

### B28b Manchester (IEEE 802.3) TX at 1 Mb/s, LOOPED (new, 12-25) -- `manch1`

Part: NO part: the chip's line A (J11 A20) and line B (the sniffer CLK, AA20) straight to the DSLogic.

**What you grab**:

| # | What you grab | What it is | Why |
|---|---|---|---|
| 1 | **3** F-M jumpers | female end on J11 / the sniffer, male end in a breadboard row | J11 pin 1 (GND), J11 pin 4 (A20 = line A) and the sniffer CLK (AA20 = line B) to their rows |
| 2 | DSLogic, probe leads **0** and **1** + its GND lead | the logic analyser on USB, DSView open | THE JUDGE: the frames are decoded off these two probes (there is no part on the line) |

**Wiring change**: **NONE** from B28 `manch10` (same 3 jumpers, same probes). Only the program differs: h = 30 cycles a half-bit (500 ns).

| Row | What goes in it |
|---|---|
| 26 | line A: J11 A20's jumper + DSLogic probe 0 |
| 32 | line B: the sniffer CLK's jumper + DSLogic probe 1 |
| 38 | GND: J11 pin 1's jumper + the DSLogic's GND lead |

**Start from a clear board** (or leave the B1 rows as they are: this table IS them):

| # | From | To | Using |
|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 38 (GND: J11 pin 1's jumper + the DSLogic's GND lead), part pin **GND (the DSLogic's only)** | F-M jumper |
| 2 | J11 pin 4 (A20, the inner pin) = board pin 1: chip uo_out[1], push-pull out | row 26 (line A: J11 A20's jumper + DSLogic probe 0), part pin **line A (nothing but probe 0)** | F-M jumper |
| 3 | sniffer CLK (AA20) = board pin 2: chip uo_out[2], push-pull out | row 32 (line B: the sniffer CLK's jumper + DSLogic probe 1), part pin **line B (nothing but probe 1)** | F-M jumper |

**DSLogic** (threshold **1.5 V**):

| Probe | Breadboard | Line |
|---|---|---|
| probe 0 | row 26 | line A: J11 A20's jumper + DSLogic probe 0 |
| probe 1 | row 32 | line B: the sniffer CLK's jumper + DSLogic probe 1 |
| GND | row 38 | GND: J11 pin 1's jumper + the DSLogic's GND lead |

- Rate **100 MHz**, depth **1M samples (10 ms; about 100 frames)**
- Trigger: **probe 0 RISING**, pre-trigger 10 %; arm it BEFORE the run (the loop runs 10 s: any window of it holds dozens of frames)

- **Run, in this order**:
  1. DSView: the settings above, then **Start**; wait until it shows **waiting for trigger**
  2. `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/manch1/config.json --seconds 10 --record fpga/bench/switchboard/records/manch1_<date>_hwsb5.json --prog-log <program log>` -- a LOOP config, 10 s; it ends `BENCH-RUN: PENDING-CAPTURE` (the chip side passed; PASS needs the capture)
  3. DSView: **save** the capture as `fpga/bench/switchboard/captures/manch1_<date>_hwsb5.dsl` (the .dsl only)
- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/manch1_<date>_hwsb5.dsl fpga/bench/switchboard/progs/manch1/config.json --record fpga/bench/switchboard/records/manch1_<date>_hwsb5.json` -- it must print `CAPTURE-JUDGE manch1: ... PASS` (every whole frame D5 DE AD BE, B = NOT A) and the record's verdict becomes PASS (or FAIL).

- **Power**: none (the DSLogic on USB only).
- **Pull-ups**: none.
- **Before power**: S4: J11 pin 1 (GND) at the board EDGE, pin 4 (A20) the inner one -- the GND jumper on pin 1.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: test/run_manch.py's image UNCHANGED at h = 30 (1 Mb/s): the same frame, pins and judge (capture_judge `manch1`); its sim arm also passes sigrok's `ook` decoder.

### B29 IRIG-B (B00x, DC level shift) + 1PPS from the chip, locked ONCE to the Pico's PPS (new, 12-25) -- `irig`

Part: the Pico 2 (fpga/bench/pico/pps_source.py: a free-running 1 PPS, 100 ms high, on GP15 = Pico pin 20, LEFT side) as the reference -- a GPS receiver's PPS stood in for; one 330 ohm; the chip's IRIG-B, 1PPS and unit-marker lines to the DSLogic only.

**What you grab**:

| # | What you grab | What it is | Why |
|---|---|---|---|
| 1 | Pico 2 on the breadboard (rows 2-21, pin 1 in row 2) + its USB lead | the reference PPS (COM4) | pps_source.py drives GP15 (pin 20, LEFT row 21) |
| 2 | **1** x 330 ohm resistor | read by the meter: **330 ohm** | the reference's series resistor, LEFT row 21 (Pico GP15) to row 26 |
| 3 | **5** F-M jumpers | female end on J11 / the sniffer, male end in a breadboard row | J11 pin 1 (GND), J11 pin 3 (B20), J11 pin 4 (A20), the sniffer CLK (AA20), the sniffer DAT0 (AB18) |
| 4 | DSLogic, probe leads **0-3** + its GND lead | the logic analyser on USB, DSView open | THE JUDGE: the frames, the 1PPS and the lock are decoded off these four probes |

**Wiring change**: a CLEAR board (§8), then the table below. Nothing but the probes on J11 A20, the sniffer CLK and the sniffer DAT0 (the chip drives them; DAT0 is the glue's pacing pin: no load on it).

| Row | What goes in it |
|---|---|
| 26 | the reference: the 330 ohm's far leg (its other leg in LEFT row 21 = Pico GP15) + J11 B20's jumper + DSLogic probe 0 |
| 31 | IRIG-B out: J11 A20's jumper + DSLogic probe 1 |
| 36 | 1PPS out: the sniffer CLK's jumper + DSLogic probe 2 |
| 41 | the unit marker (1 ms, the feed's pacing pin): the sniffer DAT0's jumper + DSLogic probe 3 |

**Start from a clear board** (or leave the B1 rows as they are: this table IS them):

| # | From | To | Using |
|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 LEFT (Pico pin 18 GND; hole a/b), part pin **Pico GND (pin 18)** | F-M jumper |
| 2 | J11 pin 3 (B20) = board pin 0: chip uio[3], input | row 26 (the reference: the 330 ohm's far leg (its other leg in LEFT row 21 = Pico GP15) + J11 B20's jumper + DSLogic probe 0), part pin **the reference PPS in (330 ohm -> Pico GP15)** | F-M jumper |
| 3 | J11 pin 4 (A20, the inner pin) = board pin 1: chip uo_out[1], push-pull out | row 31 (IRIG-B out: J11 A20's jumper + DSLogic probe 1), part pin **IRIG-B (nothing but probe 1)** | F-M jumper |
| 4 | sniffer CLK (AA20) = board pin 2: chip uo_out[2], push-pull out | row 36 (1PPS out: the sniffer CLK's jumper + DSLogic probe 2), part pin **1PPS (nothing but probe 2)** | F-M jumper |
| 5 | sniffer DAT0 (AB18) = board pin 4: chip uo_out[0], push-pull out | row 41 (the unit marker (1 ms, the feed's pacing pin): the sniffer DAT0's jumper + DSLogic probe 3), part pin **the unit marker (nothing but probe 3)** | F-M jumper |
| 6 | row 21 LEFT (Pico pin 20 GP15; hole a/b) | row 26 (the reference: the 330 ohm's far leg (its other leg in LEFT row 21 = Pico GP15) + J11 B20's jumper + DSLogic probe 0) | **330 ohm resistor** (the reference's series resistor (GP15)) |

**DSLogic** (threshold **1.5 V**):

| Probe | Breadboard | Line |
|---|---|---|
| probe 0 | row 26 | the reference: the 330 ohm's far leg (its other leg in LEFT row 21 = Pico GP15) + J11 B20's jumper + DSLogic probe 0 |
| probe 1 | row 31 | IRIG-B out: J11 A20's jumper + DSLogic probe 1 |
| probe 2 | row 36 | 1PPS out: the sniffer CLK's jumper + DSLogic probe 2 |
| probe 3 | row 41 | the unit marker (1 ms, the feed's pacing pin): the sniffer DAT0's jumper + DSLogic probe 3 |
| GND | row 19 LEFT (Pico pin 18 GND; hole a/b) |  |

- Rate **10 MHz**, depth **50M samples** (5 s; the run is <= 1 s waiting for the Pico's edge + about 3.03 s of frames), probes 0-3
- Trigger, three probes together: **probe 0 (the Pico's PPS) HIGH, probe 1 (IRIG-B) RISING, probe 3 (the marker) HIGH**, probe 2's OFF, pre-trigger 10 %; arm it BEFORE the run (as captured 12-26: the lock's own rise meets all three, a lone noise pulse does not)

- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/pps_source.py :pps_source.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import pps_source; pps_source.main(60)"` -- a rising edge every 1 s for 60 s
  3. DSView: the settings above, then **Start**; wait until it shows **waiting for trigger**
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/irig/config.json --record fpga/bench/switchboard/records/irig_<date>_hwsb5.json --prog-log <program log>` -- a ONCE-run of about 4 s (the chip waits at its lock for the Pico's next edge, then sends 3 seconds of frames); it ends `BENCH-RUN: PENDING-CAPTURE` (the chip side passed; PASS needs the capture). No 'S' trailer = the Pico was not running: start it, run again
  5. DSView: **save** the capture as `fpga/bench/switchboard/captures/irig_<date>_hwsb5.dsl` (the .dsl only)
- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/irig_<date>_hwsb5.dsl fpga/bench/switchboard/progs/irig/config.json --record fpga/bench/switchboard/records/irig_<date>_hwsb5.json` -- it must print `CAPTURE-JUDGE irig: ... PASS` (3 frames 340 12:34:56 / :57 / :58, 3 PPS pulses, the lock latency) and the record's verdict becomes PASS (or FAIL).

- **Power**: the Pico from USB; Pico GND (pin 18, LEFT row 19) <- J11 pin 1.
- **Pull-ups**: none (the pads' pull-down holds the reference LOW until the Pico drives it, as a PPS idles).
- **Before power**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) in no row.
- **Before power**: the 330 ohm's Pico leg in LEFT row 21 (GP15), not RIGHT row 21 (GP16).
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: bench_progs.IrigB: run_irig's engine and frame (IRIG Standard 200, B00x: a bit = 10 ms, high 2 / 5 / 8 ms = 0 / 1 / P; the 1PPS 100 ms high, 20 cycles after each frame's Pr edge), the unit 60,000 cycles exactly, locked ONCE (later Pico edges are ignored: the capture judge reports the chip's 1PPS drift against them, board vs Pico crystal, ppm). The feed is EDGE-PACED on the chip's own 1 ms marker (sniffer DAT0): the glue's 24-bit offsets (279.6 ms) cannot hold 3 s time-paced, and the lock comes whenever the Pico's edge does. 757 feed entries + the mark.

### B3 I2C FRAM write + read-back (HW-2) -- `i2cfram`

Part: Adafruit #1895 MB85RC256V breakout (0x50), header VCC, GND, WP, SCL, SDA, A2, A1, A0 in rows 25-32 (its silkscreen order).

**Setup 1 -- THE FRAM RUN.**

| Row | What goes in it |
|---|---|
| 25 | VCC |
| 26 | GND |
| 27 | WP (open) |
| 28 | SCL |
| 29 | SDA |
| 30 | A2 (open) |
| 31 | A1 (open) |
| 32 | A0 (open) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 26 | GND | - |
| 2 | J11 pin 2 3V3 | row 25 | VCC | - |
| 3 | J11 pin 3 (B20) | row 28 | SCL | uio[1], open drain |
| 4 | J11 pin 4 (A20, the inner pin) | row 29 | SDA | uio[2], open drain |

- **DSLogic** (threshold 1.5 V; 100 MHz, 1M samples (10 ms; the run is 2.7 ms) -- the 12-14 capture): probe 0 -> row 28, probe 1 -> row 29, GND -> row 26.
- **Run, in this order**:
  1. DSView: arm the capture
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/i2cfram/config.json --record fpga/bench/switchboard/records/i2cfram_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/i2cfram/config.json --record <that record>`.

**Setup 2 -- FAULT RUNS: the Pico 2 as the I2C target (fpga/bench/pico/i2c_target.py), the FRAM breakout OUT of the board.**

| Row | What goes in it |
|---|---|
| 25 | 3V3 node: J11 pin 2 and the two 4.7 kohm tops |
| 26 | SCL node |
| 27 | SDA node |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 4 LEFT (Pico pin 3 GND; hole a/b) | Pico GND (pin 3) | - |
| 2 | J11 pin 2 3V3 | row 25 | the pull-ups' 3V3 | - |
| 3 | J11 pin 3 (B20) | row 26 | SCL -> Pico GP5 | uio[1], open drain |
| 4 | J11 pin 4 (A20, the inner pin) | row 27 | SDA -> Pico GP4 | uio[2], open drain |

- **Plus, on the breadboard**:
  - 4.7 kohm: row 26 -> row 25  (SCL pull-up to the BOARD's 3V3 (never the Pico's: S1))
  - 4.7 kohm: row 27 -> row 25  (SDA pull-up)
  - jumper: row 26 -> row 8 LEFT (Pico pin 7 GP5; hole a/b)  (SCL to Pico GP5 (I2C0 SCL))
  - jumper: row 27 -> row 7 LEFT (Pico pin 6 GP4; hole a/b)  (SDA to Pico GP4 (I2C0 SDA))
- **DSLogic** (threshold 1.5 V; 100 MHz, 1M samples (the stretches show on SCL)): probe 0 -> row 26, probe 1 -> row 27, GND -> row 4 LEFT (Pico pin 3 GND; hole a/b).
- **Run, in this order**:
  1. first, once: `mpremote connect COM4 exec "import machine; print(machine.I2CTarget)"` must print a class (MicroPython >= 1.25); if it raises, stop here
  2. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/i2c_target.py :i2c_target.py`
  3. start the Pico FIRST: `mpremote connect COM4 exec "import i2c_target; i2c_target.main('ok', 60)"` (a FRAM look-alike at 50h for 60 s)
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/i2cfram/config.json --record fpga/bench/switchboard/records/i2cfram_<date>_pico_ok.json --prog-log <program log>` -- expect PASS
- **Fault run `pico_nack`**: the Pico: `mpremote connect COM4 exec "import i2c_target; i2c_target.main('nack', 60)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/i2cfram/config.json --record fpga/bench/switchboard/records/i2cfram_<date>_pico_nack.json --prog-log <program log>`. Expect: the target answers 51h only: every ACK slot reads NACK -> the part judge is RED (that red is the result; bench.py has no --fault for i2cfram).
- **Fault run `pico_stretch`**: the Pico: `mpremote connect COM4 exec "import i2c_target; i2c_target.main('stretch', 60)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/i2cfram/config.json --record fpga/bench/switchboard/records/i2cfram_<date>_pico_stretch.json --prog-log <program log>`. Expect: ~50 us of SCL held low at each address match (the DSLogic shows them) -> the part judge must still PASS. Unverified on the Pico: whether its I2CTarget fires IRQ_READ_REQ / IRQ_WRITE_REQ with mem= given (if t.irq raises, only the address matches can stretch).
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/i2cfram/config.json --record <that record>`.

- **Power**: VCC (row 25) <- J11 pin 2 (3V3); GND (row 26) <- J11 pin 1.
- **Pull-ups**: the breakout's own 10k on SCL and SDA ONLY (to its VCC = J11 3V3; J11 B20/A20 have no board resistor). Against the pads' pull-down this is the proven setting: PASS 23/23 on HW-SB4 (edge-paced feed). If a run ever reads FF / NACKs, fit 4.7 kohm from rows 28 and 29 to row 25 (the 12-13 4.7k runs passed too).
- **Before power**: VCC is the board's 3V3, so the pull-ups are 3V3: no voltage check needed.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: PASSED on HW-SB4 12-14 with the plain 10k (records/i2cfram_2026-12-14_hwsb4_10k.json, _10k_capture.json, records/i2cfram_repeats_2026-12-14_hwsb4/: 23/23; capture judge 93.5 kHz, UM10204 ok). Fresh random bytes every run (bench.py data slots).

### B30 PS/2 device to host (12-25): the chip as the HOST reads a keyboard's frames, the Pico 2 is the keyboard -- `ps2`

Part: the Pico 2 (fpga/bench/pico/ps2_device.py: PIO, open-drain, 12.5 kHz); two 330 ohm, two 4.7 kohm.

**What you grab**:

| # | What you grab | What it is | Why |
|---|---|---|---|
| 1 | the Pico 2 | on the breadboard, pin 1 (GP0) in row 2, USB to the PC (COM4) | the PS/2 DEVICE: it sends the keyboard frames |
| 2 | **2** x 330 ohm resistor | read by the meter: **330 ohm** (0.33 kohm) | one in each Pico line (limits the current if a wire is ever wrong) |
| 3 | **2** x 4.7 kohm resistor | read by the meter: **4.7 kohm** | the open-drain PULL-UPS, CLK and DATA to the BOARD's 3V3 |
| 4 | **4** F-M jumpers | female end on J11, male end in a breadboard row | J11 pins 1-4: GND to the Pico's row 4, 3V3 to row 29, B20 to row 28, A20 to row 30 |
| 5 | **2** M-M jumpers | male both ends | Pico GP2 (row 5) to row 25, Pico GP3 (row 6) to row 33 |
| 6 | DSLogic, probe leads **0-1** + its GND lead | the logic analyser on USB, DSView open | the wire: the clock rate, every DATA change inside CLK high, the frames |

**Wiring change**: **Start from a clear board** (all jumpers off, §8). Nothing else on rows 25-33.

| Row | What goes in it |
|---|---|
| 25 | jumper from Pico GP2 (CLK) + the first 330 ohm's Pico leg |
| 28 | the CLK NODE: the first 330 ohm's other leg + the first 4.7 kohm's leg + J11 B20's jumper |
| 29 | the 3V3 NODE: J11 pin 2's jumper + the two 4.7 kohm's other legs |
| 30 | the DATA NODE: the second 330 ohm's other leg + the second 4.7 kohm's leg + J11 A20's jumper |
| 33 | jumper from Pico GP3 (DATA) + the second 330 ohm's Pico leg |

**Every wire, in J11 order, then every jumper and resistor by row**:

| # | From | To | Using |
|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 4 LEFT (Pico pin 3 GND; hole a/b), part pin **Pico GND (pin 3)** | F-M jumper |
| 2 | J11 pin 2 3V3 | row 29 (the 3V3 NODE: J11 pin 2's jumper + the two 4.7 kohm's other legs), part pin **the two pull-ups' 3V3** | F-M jumper |
| 3 | J11 pin 3 (B20) = board pin 0: chip uio[4], input | row 28 (the CLK NODE: the first 330 ohm's other leg + the first 4.7 kohm's leg + J11 B20's jumper), part pin **CLK (the Pico's GP2 through 330 ohm)** | F-M jumper |
| 4 | J11 pin 4 (A20, the inner pin) = board pin 1: chip uio[5], input | row 30 (the DATA NODE: the second 330 ohm's other leg + the second 4.7 kohm's leg + J11 A20's jumper), part pin **DATA (the Pico's GP3 through 330 ohm)** | F-M jumper |
| 5 | row 5 LEFT (Pico pin 4 GP2; hole a/b) | row 25 (jumper from Pico GP2 (CLK) + the first 330 ohm's Pico leg) | **jumper** (Pico GP2 = PS/2 CLK) |
| 6 | row 25 (jumper from Pico GP2 (CLK) + the first 330 ohm's Pico leg) | row 28 (the CLK NODE: the first 330 ohm's other leg + the first 4.7 kohm's leg + J11 B20's jumper) | **330 ohm resistor** (CLK series) |
| 7 | row 28 (the CLK NODE: the first 330 ohm's other leg + the first 4.7 kohm's leg + J11 B20's jumper) | row 29 (the 3V3 NODE: J11 pin 2's jumper + the two 4.7 kohm's other legs) | **4.7 kohm resistor** (CLK pull-up to the BOARD's 3V3 (never the Pico's: S1)) |
| 8 | row 6 LEFT (Pico pin 5 GP3; hole a/b) | row 33 (jumper from Pico GP3 (DATA) + the second 330 ohm's Pico leg) | **jumper** (Pico GP3 = PS/2 DATA) |
| 9 | row 33 (jumper from Pico GP3 (DATA) + the second 330 ohm's Pico leg) | row 30 (the DATA NODE: the second 330 ohm's other leg + the second 4.7 kohm's leg + J11 A20's jumper) | **330 ohm resistor** (DATA series) |
| 10 | row 30 (the DATA NODE: the second 330 ohm's other leg + the second 4.7 kohm's leg + J11 A20's jumper) | row 29 (the 3V3 NODE: J11 pin 2's jumper + the two 4.7 kohm's other legs) | **4.7 kohm resistor** (DATA pull-up to the BOARD's 3V3) |

**DSLogic** (threshold **1.5 V**):

| Probe | Breadboard | Line |
|---|---|---|
| probe 0 | row 28 | the CLK NODE: the first 330 ohm's other leg + the first 4.7 kohm's leg + J11 B20's jumper |
| probe 1 | row 30 | the DATA NODE: the second 330 ohm's other leg + the second 4.7 kohm's leg + J11 A20's jumper |
| GND | row 4 LEFT (Pico pin 3 GND; hole a/b) |  |

- Rate **10 MHz**, depth **5M samples** (0.5 s >= the 279.6 ms run)
- No trigger: **Start** it, then the run (the Pico sends for 30 s)

- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/ps2_device.py :ps2_device.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import ps2_device; ps2_device.main(seconds=30)"` -- it prints `PS2-DEVICE mode ok: CLK GP2, DATA GP3, 12500 Hz clock ...` (if it prints `*** PS2-DEVICE: CLK reads ...`, a pull-up is missing or the board is off: stop and check rows 28-30)
  3. DSView: the settings above, then **Start**
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/ps2/config.json --peer mode=ok --record fpga/bench/switchboard/records/ps2_<date>_hwsb5.json --prog-log <program log>` -- within the 30 s; it ends `BENCH-RUN: PASS` (part judge ps2_rx: ~218 frames, the data 1C F0 1C 5A AA in order, 5A's parity wrong every pass)
  5. DSView: **save** the capture as `fpga/bench/switchboard/captures/ps2_<date>_hwsb5.dsl` (the .dsl only)
- **Fault run `badstop`**: the Pico: `mpremote connect COM4 exec "import ps2_device; ps2_device.main(seconds=30, mode='badstop')"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/ps2/config.json --fault badstop --peer mode=badstop --record fpga/bench/switchboard/records/ps2_<date>_hwsb5_badstop.json --prog-log <program log>`. Expect: F0 is also sent with stop 0: the judge must see exactly the F0 frames' stop 0 (about 1 frame in 5), every other stop 1.
- **Capture judge**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/ps2_<date>_hwsb5.dsl fpga/bench/switchboard/progs/ps2/config.json --record fpga/bench/switchboard/records/ps2_<date>_hwsb5.json` -- it must print `CAPTURE-JUDGE ps2: ... PASS` (12.5 kHz, CLK low / high 40 us, DATA changes 20 us from both CLK edges, the frames by ps2_rx).

- **Power**: the Pico from USB; Pico GND (pin 3, LEFT row 4) <- J11 pin 1; the pull-ups from J11 pin 2 (the board's 3V3).
- **Pull-ups**: 4.7 kohm from each line (rows 28, 30) to J11 3V3 (row 29): the bus pull-ups, and they beat the pads' pull-down (3.3 V x 10k / 14.7k = 2.24 V even against the strongest).
- **Before power**: S1: nothing on the Pico's 3V3 (pin 36, RIGHT row 6).
- **Before power**: the Pico plugged in (USB) BEFORE the board is on: the pull-ups must not feed an unpowered Pico's pins.
- **Before power**: no 5 V anywhere: the pull-ups go to J11 pin 2 (3V3) only.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: test/run_ps2.py's program, byte for byte (11 x ARM CLK falling + SHIFTIN DATA). The window opens at any phase of the Pico's stream: part_judges.ps2_rx re-slices the chip's bit stream (DATA at every CLK fall). Simulated 12-25: fpga/sim/run_bench_core.py --arm ps2 / ps2_mid and the must-fires ps2_late, ps2_nobad. On the bench 12-26 (HW-SB6): ok and badstop PASS.

### B31 SWD: the chip as the debug host reads DPIDR; the Pico 2 is a single-drop SW-DP (12-25) -- `swd`

Part: the Pico 2 (fpga/bench/pico/swd_target.py: PIO, an emulated ARM SW-DP answering DPIDR 2BA01477), its RIGHT-side pins GP19 (SWDIO) and GP20 (SWCLK), one 330 ohm in each of the two lines. A real Pico's own debug port will NOT answer: RP2040 / RP2350 are multi-drop SW-DPs (dormant wake-up + TARGETSEL first).

**What you grab**:

| # | What you grab | What it is | Why |
|---|---|---|---|
| 1 | the Pico 2 on the breadboard | pin 1 (GP0) at row 2 column c, as every sheet | the SW-DP: swd_target.py |
| 2 | **3** F-M jumpers | female end on J11 / the sniffer, male end in a breadboard row | J11 pin 1 (GND) to the Pico GND row; sniffer CMD and DAT2 to their rows |
| 3 | **2** M-M jumpers | male both ends | Pico GP19 / GP20 rows to rows 29 / 44 |
| 4 | **2** x 330 ohm resistor | read by the meter: **330 ohm** | one in each line (rows 29-34, 44-49) |
| 5 | DSLogic, probe leads **0-1** + its GND lead | the logic analyser on USB, DSView open | the capture judge decodes SWD off the pins |

**Wiring change**: from a clear board: the rows are 5 apart (12-26), not B12's

| Row | What goes in it |
|---|---|
| 29 | jumper from Pico GP19 (SWDIO) + 330 ohm |
| 34 | 330 ohm + the sniffer CMD's jumper (SWDIO) |
| 44 | jumper from Pico GP20 (SWCLK) + 330 ohm |
| 49 | 330 ohm + the sniffer DAT2's jumper (SWCLK) |

**Start from a clear board** (or leave the B1 rows as they are: this table IS them):

| # | From | To | Using |
|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 RIGHT (Pico pin 23 GND; hole i/j), part pin **Pico GND (pin 23)** | F-M jumper |
| 2 | sniffer CMD (AB21, board 4.7k pull-up) = board pin 3: chip uio[2], open drain | row 34 (330 ohm + the sniffer CMD's jumper (SWDIO)), part pin **SWDIO <-> 330 <-> Pico GP19** | F-M jumper |
| 3 | sniffer DAT2 (AB22) = board pin 6: chip uo_out[1], push-pull out | row 49 (330 ohm + the sniffer DAT2's jumper (SWCLK)), part pin **SWCLK -> 330 -> Pico GP20** | F-M jumper |
| 4 | row 17 RIGHT (Pico pin 25 GP19; hole i/j) | row 29 (jumper from Pico GP19 (SWDIO) + 330 ohm) | **jumper** (GP19 SWDIO) |
| 5 | row 29 (jumper from Pico GP19 (SWDIO) + 330 ohm) | row 34 (330 ohm + the sniffer CMD's jumper (SWDIO)) | **330 ohm resistor** |
| 6 | row 16 RIGHT (Pico pin 26 GP20; hole i/j) | row 44 (jumper from Pico GP20 (SWCLK) + 330 ohm) | **jumper** (GP20 SWCLK) |
| 7 | row 44 (jumper from Pico GP20 (SWCLK) + 330 ohm) | row 49 (330 ohm + the sniffer DAT2's jumper (SWCLK)) | **330 ohm resistor** |

**DSLogic** (threshold **1.5 V**):

| Probe | Breadboard | Line |
|---|---|---|
| probe 0 | row 34 | 330 ohm + the sniffer CMD's jumper (SWDIO) |
| probe 1 | row 49 | 330 ohm + the sniffer DAT2's jumper (SWCLK) |
| GND | row 19 RIGHT (Pico pin 23 GND; hole i/j) |  |

- Rate **100 MHz**, depth **2M samples** (20 ms; the run is about 3.2 ms: 8 loops)
- Trigger: **probe 0 (SWDIO) FALLING**, probe 1's trigger OFF, pre-trigger 10 % (it catches the clocks before the first fall); arm it BEFORE the run. Not SWCLK: idle, it picks up 10 ns noise pulses that fire the trigger (12-26)

- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/swd_target.py :swd_target.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import swd_target; swd_target.main('ok', 30)"` -- it prints `SWD-TARGET mode ok: DPIDR 0x2BA01477 parity 0, SWDIO GP19 / SWCLK GP20 ...`; it listens for 30 s
  3. DSView: the settings above, then **Start**; wait until it shows **waiting for trigger**
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/swd/config.json --record fpga/bench/switchboard/records/swd_<date>_hwsb5_ok.json --prog-log <program log>` -- within the 30 s; the PC gets 40 bytes (8 reads of 5) and it ends `BENCH-RUN: PASS` (part judge swd_dpidr: every read ACK OK, DPIDR 2BA01477, parity right)
  5. after the 30 s the Pico prints `switch seen 1 time(s), 8 request(s) answered with DPIDR 0x2BA01477 parity 0` (one switch: the target stays in SWD mode; one more per extra run); save its output beside the record as <record>_pico.log
  6. DSView: **save** the capture as `fpga/bench/switchboard/captures/swd_<date>_hwsb5_ok.dsl` (the .dsl only)
- **Fault run `badpar`**: the Pico: `mpremote connect COM4 exec "import swd_target; swd_target.main('badpar', 30)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/swd/config.json --fault badpar --record fpga/bench/switchboard/records/swd_<date>_hwsb5_badpar.json --prog-log <program log>`. Expect: every read ACK OK and DPIDR 2BA01477 with the parity bit WRONG: PASS under --fault badpar (the part judge wants exactly that; the same run with no --fault is RED on parity).
- **Fault run `wrongid`**: the Pico: `mpremote connect COM4 exec "import swd_target; swd_target.main('wrongid', 30)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/swd/config.json --fault wrongid --record fpga/bench/switchboard/records/swd_<date>_hwsb5_wrongid.json --prog-log <program log>`. Expect: every read DPIDR 0BC12477: PASS under --fault wrongid.
- **Fault run `jtagmode`**: the Pico: `mpremote connect COM4 exec "import swd_target; swd_target.main('jtagmode', 30)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/swd/config.json --fault jtagmode --record fpga/bench/switchboard/records/swd_<date>_hwsb5_jtagmode.json --prog-log <program log>`. Expect: the Pico never takes the JTAG-to-SWD switch: no answer, every read's 40 samples 1 (ACK 111): PASS under --fault jtagmode; the Pico prints `switch seen 0 time(s), 0 request(s) answered`.
- **Capture judge**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/swd_<date>_hwsb5_ok.dsl fpga/bench/switchboard/progs/swd/config.json --record fpga/bench/switchboard/records/swd_<date>_hwsb5_ok.json` -- it must print `CAPTURE-JUDGE swd: ... PASS`.

- **Power**: the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1.
- **Pull-ups**: AB21's on-board 4.7k (R80) is SWDIO's pull-up (the turnaround reads 1): add NONE; the Pico's two pads have no pull (swd_target.py).
- **Before power**: S1.
- **Before power**: every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there.
- **Before power**: GP19 and GP20 next to each other (pins 25 and 26): the PIO needs SWCLK = SWDIO + 1.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: the program is test/run_swd.py's, byte for byte, 8 loops (SWCLK 488-645 kHz at 60 MHz: the Pico's PIO follows it with > 10x margin). The table: SWCLK uo_out[1] -> AB22 PP, SWDIO uio[2] <-> AB21 OD. Simulated (pending): fpga/sim/run_bench_core.py --arm swd + must-fires swd_badpar, swd_noswitch.

### B32 JTAG: the chip as the TAP master reads IDCODE; the Pico 2 is the TAP (12-25) -- `jtag`

Part: the Pico 2 (fpga/bench/pico/jtag_tap.py: PIO, an emulated IEEE 1149.1 TAP, IDCODE 4BA00477 after Test-Logic-Reset), its RIGHT-side pins GP18 (TCK), GP17 (TMS), GP16 (TDO), one 330 ohm in each; TDI to the DSLogic only.

**What you grab**:

| # | What you grab | What it is | Why |
|---|---|---|---|
| 1 | the Pico 2 on the breadboard | pin 1 (GP0) at row 2 column c, as every sheet | the TAP: jtag_tap.py |
| 2 | **5** F-M jumpers | female end on J11 / the sniffer, male end in a breadboard row | J11 pin 1 (GND) to the Pico GND row; sniffer CLK, DAT0, DAT1, DAT2 to their rows |
| 3 | **3** M-M jumpers | male both ends | Pico GP18 / GP17 / GP16 rows to rows 24 / 34 / 44 |
| 4 | **3** x 330 ohm resistor | read by the meter: **330 ohm** | one in each Pico line |
| 5 | DSLogic, probe leads **0-3** + its GND lead | the logic analyser on USB, DSView open | the capture judge walks the TAP off the pins |

**Wiring change**: from a clear board: the rows are 5 apart (12-26), not B12's

| Row | What goes in it |
|---|---|
| 24 | jumper from Pico GP18 (TCK) + 330 ohm |
| 29 | 330 ohm + the sniffer CLK's jumper (TCK) |
| 34 | jumper from Pico GP17 (TMS) + 330 ohm |
| 39 | 330 ohm + the sniffer DAT0's jumper (TMS) |
| 44 | jumper from Pico GP16 (TDO) + 330 ohm |
| 49 | 330 ohm + the sniffer DAT1's jumper (TDO) |
| 54 | the sniffer DAT2's jumper (TDI; the DSLogic only) |

**Start from a clear board** (or leave the B1 rows as they are: this table IS them):

| # | From | To | Using |
|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 RIGHT (Pico pin 23 GND; hole i/j), part pin **Pico GND (pin 23)** | F-M jumper |
| 2 | sniffer CLK (AA20) = board pin 2: chip uo_out[1], push-pull out | row 29 (330 ohm + the sniffer CLK's jumper (TCK)), part pin **TCK -> 330 -> Pico GP18** | F-M jumper |
| 3 | sniffer DAT0 (AB18) = board pin 4: chip uo_out[2], push-pull out | row 39 (330 ohm + the sniffer DAT0's jumper (TMS)), part pin **TMS -> 330 -> Pico GP17** | F-M jumper |
| 4 | sniffer DAT1 (AA18) = board pin 5: chip uio[0], input | row 49 (330 ohm + the sniffer DAT1's jumper (TDO)), part pin **TDO <- 330 <- Pico GP16** | F-M jumper |
| 5 | sniffer DAT2 (AB22) = board pin 6: chip uo_out[3], push-pull out | row 54 (the sniffer DAT2's jumper (TDI; the DSLogic only)), part pin **TDI -> the DSLogic only** | F-M jumper |
| 6 | row 18 RIGHT (Pico pin 24 GP18; hole i/j) | row 24 (jumper from Pico GP18 (TCK) + 330 ohm) | **jumper** (GP18 TCK) |
| 7 | row 24 (jumper from Pico GP18 (TCK) + 330 ohm) | row 29 (330 ohm + the sniffer CLK's jumper (TCK)) | **330 ohm resistor** |
| 8 | row 20 RIGHT (Pico pin 22 GP17; hole i/j) | row 34 (jumper from Pico GP17 (TMS) + 330 ohm) | **jumper** (GP17 TMS) |
| 9 | row 34 (jumper from Pico GP17 (TMS) + 330 ohm) | row 39 (330 ohm + the sniffer DAT0's jumper (TMS)) | **330 ohm resistor** |
| 10 | row 21 RIGHT (Pico pin 21 GP16; hole i/j) | row 44 (jumper from Pico GP16 (TDO) + 330 ohm) | **jumper** (GP16 TDO) |
| 11 | row 44 (jumper from Pico GP16 (TDO) + 330 ohm) | row 49 (330 ohm + the sniffer DAT1's jumper (TDO)) | **330 ohm resistor** |

**DSLogic** (threshold **1.5 V**):

| Probe | Breadboard | Line |
|---|---|---|
| probe 0 | row 29 | 330 ohm + the sniffer CLK's jumper (TCK) |
| probe 1 | row 39 | 330 ohm + the sniffer DAT0's jumper (TMS) |
| probe 2 | row 49 | 330 ohm + the sniffer DAT1's jumper (TDO) |
| probe 3 | row 54 | the sniffer DAT2's jumper (TDI; the DSLogic only) |
| GND | row 19 RIGHT (Pico pin 23 GND; hole i/j) |  |

- Rate **100 MHz**, depth **1M samples** (10 ms; the run is about 1-2 ms: 8 loops)
- Trigger, three probes together: **probe 0 (TCK) RISING, probe 1 (TMS) HIGH, probe 3 (TDI) HIGH**, probe 2's OFF, pre-trigger 10 %; arm it BEFORE the run. Not TCK alone: idle, it picks up noise (12-26)

- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/jtag_tap.py :jtag_tap.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import jtag_tap; jtag_tap.main('ok', 30)"` -- it prints `JTAG-TAP mode ok: DR 0x4BA00477 after Capture-DR, TCK GP18 / TMS GP17 / TDO GP16 ...`; it listens for 30 s
  3. DSView: the settings above, then **Start**; wait until it shows **waiting for trigger**
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/jtag/config.json --record fpga/bench/switchboard/records/jtag_<date>_hwsb5_ok.json --prog-log <program log>` -- within the 30 s; the PC gets 40 bytes (8 reads of 5) and it ends `BENCH-RUN: PASS` (part judge jtag_idcode: every read 4BA00477)
  5. after the 30 s the Pico prints `8 Shift-DR scan(s) answered with 0x4BA00477`; save its output beside the record as <record>_pico.log
  6. DSView: **save** the capture as `fpga/bench/switchboard/captures/jtag_<date>_hwsb5_ok.dsl` (the .dsl only)
- **Fault run `bypass`**: the Pico: `mpremote connect COM4 exec "import jtag_tap; jtag_tap.main('bypass', 30)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/jtag/config.json --fault bypass --record fpga/bench/switchboard/records/jtag_<date>_hwsb5_bypass.json --prog-log <program log>`. Expect: every read FFFFFFFE (BYPASS: 0, then TDI's 1s): PASS under --fault bypass; RED without it.
- **Fault run `wrongid`**: the Pico: `mpremote connect COM4 exec "import jtag_tap; jtag_tap.main('wrongid', 30)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/jtag/config.json --fault wrongid --record fpga/bench/switchboard/records/jtag_<date>_hwsb5_wrongid.json --prog-log <program log>`. Expect: every read 6BA00477: PASS under --fault wrongid.
- **Capture judge**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/jtag_<date>_hwsb5_ok.dsl fpga/bench/switchboard/progs/jtag/config.json --record fpga/bench/switchboard/records/jtag_<date>_hwsb5_ok.json` -- it must print `CAPTURE-JUDGE jtag: ... PASS`.

- **Power**: the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1.
- **Pull-ups**: none to add: the chip drives TCK / TMS / TDI push-pull; TDO released reads AA18's pad pull-down (the chip samples it only in Shift-DR, where the Pico drives it).
- **Before power**: S1.
- **Before power**: every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there.
- **Before power**: row 54 holds ONE jumper (TDI) and the probe: nothing else.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: the program is test/run_jtag.py's, byte for byte, 8 loops (TCK 1 MHz inside each word at 60 MHz: the Pico's PIO follows it with > 10x margin). The table: TCK uo_out[1] -> AA20, TMS uo_out[2] -> AB18, TDI uo_out[3] -> AB22 (PP), TDO uio[0] <- AA18 (IN); AB21 OFF. Simulated (pending): fpga/sim/run_bench_core.py --arm jtag + must-fires jtag_bypass, jtag_short.

### B3b on the bench: the FIVE-LANE CONTENTION image (SPI target + SPI master + I2C + UART tx / rx), 7 lines routed (12-23) -- `b3b`

Part: the Pico 2 (fpga/bench/pico/b3b_peer.py + spi_master.py), its RIGHT-side pins GP16-GP20, one 330 ohm in each of its five lines; two chip outputs (J11 pin 3, the sniffer CD/DAT3) to the DSLogic only.

| Row | What goes in it |
|---|---|
| 24 | jumper from Pico GP18 (SCK) + 330 ohm |
| 27 | 330 ohm + the sniffer CLK's jumper (SCK) |
| 29 | jumper from Pico GP19 (UART to the chip) + 330 ohm |
| 32 | 330 ohm + the sniffer CMD's jumper (lane 4's UART in) |
| 34 | jumper from Pico GP17 (CS) + 330 ohm |
| 37 | 330 ohm + the sniffer DAT0's jumper (CS) |
| 39 | jumper from Pico GP16 (MISO) + 330 ohm |
| 42 | 330 ohm + the sniffer DAT1's jumper (MISO) |
| 44 | jumper from Pico GP20 (TRIGGER) + 330 ohm |
| 47 | 330 ohm + the sniffer DAT2's jumper (lane 1's CS = the trigger) |
| 50 | the sniffer CD/DAT3's jumper (lane 3's UART tx; the DSLogic only) |
| 53 | the J11 pin 3 jumper (lane 1's SCLK; the DSLogic only) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 19 RIGHT (Pico pin 23 GND; hole i/j) | Pico GND (pin 23) | - |
| 2 | J11 pin 3 (B20) | row 53 | lane 1 SCLK -> the DSLogic | uo_out[1], push-pull out |
| 3 | sniffer CLK (AA20) | row 27 | SCK <- 330 <- Pico GP18 | uio[4], input |
| 4 | sniffer CMD (AB21, board 4.7k pull-up) | row 32 | lane 4 UART in <- 330 <- Pico GP19 | uio[3], input |
| 5 | sniffer DAT0 (AB18) | row 37 | CS <- 330 <- Pico GP17 | uio[6], input |
| 6 | sniffer DAT1 (AA18) | row 42 | MISO -> 330 -> Pico GP16 | uio[7], push-pull out |
| 7 | sniffer DAT2 (AB22) | row 47 | lane 1 CS -> 330 -> Pico GP20 (the trigger) | uo_out[3], push-pull out |
| 8 | sniffer CD/DAT3 (AA21) | row 50 | lane 3 UART tx -> the DSLogic | uo_out[0], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 18 RIGHT (Pico pin 24 GP18; hole i/j) -> row 24  (GP18 SCK)
  - 330 ohm: row 24 -> row 27
  - jumper: row 17 RIGHT (Pico pin 25 GP19; hole i/j) -> row 29  (GP19 UART)
  - 330 ohm: row 29 -> row 32
  - jumper: row 20 RIGHT (Pico pin 22 GP17; hole i/j) -> row 34  (GP17 CS)
  - 330 ohm: row 34 -> row 37
  - jumper: row 21 RIGHT (Pico pin 21 GP16; hole i/j) -> row 39  (GP16 MISO)
  - 330 ohm: row 39 -> row 42
  - jumper: row 16 RIGHT (Pico pin 26 GP20; hole i/j) -> row 44  (GP20 TRIGGER)
  - 330 ohm: row 44 -> row 47
- **DSLogic** (threshold 1.5 V; 100 MHz, 2M samples (20 ms >= the 6.5 ms run), trigger probe 4 (lane 1's CS) RISING, pre-trigger 10 %; arm it BEFORE the run): probe 0 -> row 27, probe 1 -> row 32, probe 2 -> row 37, probe 3 -> row 42, probe 4 -> row 47, probe 5 -> row 50, probe 6 -> row 53, GND -> row 19 RIGHT (Pico pin 23 GND; hole i/j).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/spi_master.py :spi_master.py` -- the 12-23 copy
  2. copy b3b_peer.py too (once a session): `mpremote connect COM4 cp fpga/bench/pico/b3b_peer.py :b3b_peer.py`
  3. start the Pico FIRST: `mpremote connect COM4 exec "import b3b_peer; b3b_peer.main()"` -- it prints `B3B-PEER: SCK 1000000 Hz ...`; it waits up to 30 s for lane 1's CS to rise
  4. DSView: arm the capture (the settings above); wait for **waiting for trigger**
  5. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/b3b/config.json --record fpga/bench/switchboard/records/b3b_<date>_hwsb5.json --prog-log <program log>` -- within the 30 s; it ends `BENCH-RUN: PENDING-CAPTURE` (PASS needs the capture); the Pico prints 6 lines and `6/6 transactions read the chip's feed; 64 UART frames sent`; save its output beside the record as <record>_pico.log
  6. DSView: **save** the capture as `fpga/bench/switchboard/captures/b3b_<date>_hwsb5.dsl`
- **Capture judge -- MANDATORY (the record's PASS)**: `python fpga/host/capture_judge.py fpga/bench/switchboard/captures/b3b_<date>_hwsb5.dsl fpga/bench/switchboard/progs/b3b/config.json --record fpga/bench/switchboard/records/b3b_<date>_hwsb5.json` -- it must print `CAPTURE-JUDGE b3b: ... PASS`.

- **Power**: the Pico from USB; Pico GND (pin 23, RIGHT row 19) <- J11 pin 1.
- **Pull-ups**: none to add: AB21's on-board 4.7k idles lane 4's UART line high; the I2C lane is NOT routed (the glue reads its pins as 1: every ACK a NACK, as in the simulation).
- **Before power**: S1.
- **Before power**: every Pico jumper on the RIGHT side (holes i/j); RIGHT row 6 is the Pico's 3V3: nothing there.
- **Before power**: rows 50 and 53 hold ONE jumper each and the probe: nothing else.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: spitgt's five Pico lines, two re-purposed: GP19 -> AB21 carries the Pico's UART INTO the chip (lane 4), GP20 <- AB22 is lane 1's SPI-master CS (the Pico's trigger, its first rise). Simulated 12-23: fpga/sim/run_bench_core.py --arm b3b (+ must-fires b3b_early, b3b_mode1).

### B4 1-Wire DS18B20, ROM + Convert T + scratchpad (HW-2) -- `ds18b20`

Part: DS18B20 waterproof probe: the bench probe's leads are red VDD, yellow DQ, BLUE GND.

| Row | What goes in it |
|---|---|
| 30 | red lead (VDD) |
| 31 | yellow lead (DQ) |
| 32 | blue lead (GND) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 32 | GND (blue) | - |
| 2 | J11 pin 2 3V3 | row 30 | VDD (red) | - |
| 3 | sniffer CMD (AB21, board 4.7k pull-up) | row 31 | DQ (yellow) | uio[2], open drain |
| 4 | sniffer DAT0 (AB18) | row 31 | DQ again: the AB18 <-> AB21 JUMPER (the program drives DQ on AB21 and samples it on AB18; without it every bit reads the pad's pull-down) | uio[3], input |

- **DSLogic** (threshold 1.5 V; optional): probe 0 -> row 31, probe 1 -> row 31, GND -> row 32.
- **Run, in this order**:
  1. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/ds18b20/config.json --record fpga/bench/switchboard/records/ds18b20_<date>.json --prog-log <program log>`

- **Power**: VDD (row 30) <- J11 pin 2 (3V3); GND (row 32) <- J11 pin 1 (VDD-powered, not parasitic).
- **Pull-ups**: AB21's on-board 4.7k (R80) to 3V3 is the 1-Wire pull-up: add NONE.
- **Before power**: probe VDD on 3V3 only.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: PASSED 12-13 (records/ds18b20_2026-12-13.json, 21/21; palm series records/ds18b20_palm_2026-12-13/) on the pre-HW-SB4 bitstream a9ecd16f (see the plan §6). Two phases with a 1.0 s host wait between them (Convert T, tCONV <= 750 ms).

### B5 MDIO to the LAN8720A: ID registers + a write / read-back (HW-x MDIO) -- `lan8720`

Part: the black 'LAN8720 ETH Board' OFF the breadboard on the desk (2x7 right-angle header: from the VCC end VCC, GND, MDC (edge-side pin) / MDIO (inner pin)); FEMALE-FEMALE jumpers straight from the board to its header -- no breadboard row.

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | none | module GND (F-F) | - |
| 2 | J11 pin 2 3V3 | none | module VCC (F-F) | - |
| 3 | J11 pin 3 (B20) | none | MDC (F-F) | uo_out[1], push-pull out |
| 4 | sniffer CMD (AB21, board 4.7k pull-up) | none | MDIO (F-F) | uio[2], open drain |

- **Run, in this order**:
  1. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/lan8720/config.json --record fpga/bench/switchboard/records/lan8720_<date>.json --prog-log <program log>`

- **Power**: VCC <- J11 pin 2 (3V3; the module is a 3.3 V part); GND <- J11 pin 1.
- **Pull-ups**: AB21's on-board 4.7k is the MDIO pull-up (802.3 22.2.4.5 wants one); the module may have its own (1.5k typical): both to 3V3, fine.
- **Before power**: nothing on the RMII pins (TXD0/1, TX_EN, RXD0/1, CRS_DV, REF_CLK); no Ethernet cable in the jack.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: PASSED 12-13 (records/lan8720_2026-12-13.json, 21/21: PHY at address 1, ID 0007 / C0F1, 00AA written and read back, 0000 restored) on the pre-HW-SB4 bitstream a9ecd16f.

### B6 I2S tone to the PCM5102A, LOOPED (HW-13) -- `i2s_tone`

Part: PCM5102A module, its 6-pin header VIN GND LCK DIN BCK SCK in rows 40-45 (the 9 side holes need no pins: H1L-H4L set FLT / DEMP / XSMT / FMT).

| Row | What goes in it |
|---|---|
| 40 | VIN |
| 41 | GND |
| 42 | LCK (= WS) |
| 43 | DIN |
| 44 | BCK |
| 45 | SCK |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 41 | GND | - |
| 2 | J11 pin 2 3V3 | row 40 | VIN | - |
| 3 | J11 pin 3 (B20) | row 44 | BCK | uo_out[1], push-pull out |
| 4 | J11 pin 4 (A20, the inner pin) | row 43 | DIN | uo_out[2], push-pull out |
| 5 | sniffer CLK (AA20) | row 42 | LCK | uo_out[3], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 45 -> row 41  (SCK to GND: the DAC's 3-wire PLL mode)
- **DSLogic** (threshold 1.5 V; 100 MHz, 1M samples -- the 12-13 capture): probe 0 -> row 44, probe 1 -> row 43, probe 2 -> row 42, GND -> row 41.
- **Run, in this order**:
  1. DSView: arm the capture
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/i2s_tone/config.json --record fpga/bench/switchboard/records/i2s_tone_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/i2s_tone/config.json --record <that record>`.

- **Power**: VIN (row 40) <- J11 pin 2 (3V3); GND (row 41) <- J11 pin 1.
- **Pull-ups**: none.
- **Before power**: first power-up: the module alone on J11 3V3, nothing else connected: the board's 3V3 must stay up (its power LED) -- no hidden short.
- **Before power**: jumpers: FMT (H4L) = L (I2S), XSMT (H3L) = H (unmuted), FLT (H1L) = L, DEMP (H2L) = L; earbuds / an amplifier on the 3.5 mm jack, LOW volume first.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: PASSED 12-13 (records/i2s_tone_2026-12-13.json capture judge 864 words; _heard.json, 30.0 s loop) on the pre-HW-SB4 bitstream a9ecd16f. 48.08 kHz (BCK 1.538 MHz = 32 fS); a 1 kHz square wave at -18 dBFS; the run loops (--seconds, default 30).

### B7 NEC IR TX, the whole frame on the 38 kHz carrier (HW-12): the CHIP drives the LED -- `nec_carrier_full`

Part: TSOP38238 receiver: facing its dome with the legs down, the pins are 1 OUT, 2 GND, 3 VS (left to right): legs in rows 40 (OUT), 39 (GND), 38 (VS), the DOME TOWARD THE LED; TSAL6200 IR LED: long leg (anode) row 34, short leg (cathode) row 35; the B7b receiver block, with the chip driving the LED through 270 ohm.

| Row | What goes in it |
|---|---|
| 30 | J11 A20's jumper + the 270 ohm's pad-side leg |
| 34 | IR LED (TSAL6200) LONG leg = anode |
| 35 | IR LED SHORT leg = cathode |
| 38 | TSOP38238 pin 3 VS |
| 39 | TSOP38238 pin 2 GND |
| 40 | TSOP38238 pin 1 OUT |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 39 | TSOP pin 2 GND (and the LED's return) | - |
| 2 | J11 pin 2 3V3 | row 38 | TSOP pin 3 VS | - |
| 3 | J11 pin 4 (A20, the inner pin) | row 30 | 270 ohm -> the LED's anode (row 34) | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - 270 ohm: row 30 -> row 34  (the LED's series resistor: (3.3 - 1.2 V) / 270 = 7.8 mA <= the pad's 8 mA)
  - jumper: row 35 -> row 39  (LED cathode to J11 GND)
  - 4.7 kohm: row 40 -> row 38  (TSOP OUT pull-up to VS: the B7b block (here OUT goes only to the DSLogic; harmless, and the board stays the same for B7b))
- **DSLogic** (threshold 1.5 V; 100 MHz (the carrier judge: 1580 +- 6 cycles a period), 20M samples (0.2 s; the run is 68.6 ms), as the 12-14 PASS capture; probe 0 = the chip's carrier at the pad, probe 1 = the TSOP's view (active LOW, decoded too)): probe 0 -> row 30, probe 1 -> row 40, GND -> row 39.
- **Run, in this order**:
  1. DSView: arm the capture (settings above)
  2. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/nec_carrier_full/config.json --record fpga/bench/switchboard/records/nec_carrier_full_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/nec_carrier_full/config.json --record <that record>`.

- **Power**: TSOP VS (row 38) <- J11 pin 2 (3V3); TSOP GND (row 39) <- J11 pin 1.
- **Pull-ups**: 4.7k from TSOP OUT (row 40) to VS (row 38), as B7b.
- **Before power**: TSOP VS from J11 3V3 only.
- **Before power**: the LED's long leg in row 34 (anode toward the 270 ohm).
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: PASSED on HW-SB4 12-14 (ab36531; records/nec_carrier_full_2026-12-14_hwsb4_100m.json): the TSOP decoded address 00 / FF, command 45 / BA; carrier mean 1579.99 cycles. One whole frame per run. A phone camera sees the LED flicker.

### B7b NEC IR RECEIVE: the TSOP's output sampled by the chip (HW-12); the Pico 2 is the remote -- `nec_rx`

Part: TSOP38238 receiver: facing its dome with the legs down, the pins are 1 OUT, 2 GND, 3 VS (left to right): legs in rows 40 (OUT), 39 (GND), 38 (VS), the DOME TOWARD THE LED; TSAL6200 IR LED: long leg (anode) row 34, short leg (cathode) row 35; the Pico 2 (fpga/bench/pico/ir_remote.py) drives the LED from GP14 through 220 ohm. THE 12-14 PASS LAYOUT, unchanged.

| Row | What goes in it |
|---|---|
| 25 | the 220 ohm's far leg (its other leg in row 20 = Pico GP14) + a jumper to row 34 |
| 34 | IR LED (TSAL6200) LONG leg = anode |
| 35 | IR LED SHORT leg = cathode |
| 38 | TSOP38238 pin 3 VS |
| 39 | TSOP38238 pin 2 GND |
| 40 | TSOP38238 pin 1 OUT |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 39 | TSOP pin 2 GND | - |
| 2 | J11 pin 2 3V3 | row 38 | TSOP pin 3 VS | - |
| 3 | J11 pin 3 (B20) | row 40 | TSOP pin 1 OUT | uio[3], input |

- **Plus, on the breadboard**:
  - 4.7 kohm: row 40 -> row 38  (TSOP OUT pull-up to VS (= J11 3V3): beats B20's pull-down; the TSOP's own pull-up does NOT (12-14 runs 2-8 failed without it))
  - 220 ohm: row 20 LEFT (Pico pin 19 GP14; hole a/b) -> row 25  (the LED's series resistor from Pico GP14: (3.3 - 1.2 V) / 220 = 9.5 mA)
  - jumper: row 25 -> row 34  (to the LED's long leg (anode))
  - jumper: row 35 -> row 19 LEFT (Pico pin 18 GND; hole a/b)  (the LED's short leg (cathode) to Pico GND)
- **DSLogic** (threshold 1.5 V; 10 MHz, 5M samples (0.5 s >= the 279.6 ms run); the witness capture): probe 0 -> row 40, GND -> row 39.
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/ir_remote.py :ir_remote.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import ir_remote; ir_remote.LED_PIN=14; ir_remote.main('frames', 100)"` -- a whole frame (00 / 45) every 108 ms for 10.8 s. 'frames', not 'ok': 'ok' sends one frame, then only repeat codes
  3. DSView: start the capture
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/nec_rx/config.json --record fpga/bench/switchboard/records/nec_rx_<date>.json --prog-log <program log>` -- within the 10.8 s (the run's 279.6 ms window holds 2-3 frames)
- **Fault run `badrepeat`**: the Pico: `mpremote connect COM4 exec "import ir_remote; ir_remote.LED_PIN=14; ir_remote.main('badrepeat', 100)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/nec_rx/config.json --fault badrepeat --record fpga/bench/switchboard/records/nec_rx_<date>_badrepeat.json --prog-log <program log>`. Expect: one frame, then repeat codes with a 3.4 ms space (not 2.25): the part judge must report the bad repeats.
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/nec_rx/config.json --record <that record>`.

- **Power**: TSOP VS (row 38) <- J11 pin 2 (3V3); TSOP GND (row 39) <- J11 pin 1. The Pico from USB. NO wire between the Pico and the board: the IR light is the link (the grounds meet at the PC's USB).
- **Pull-ups**: 4.7k from TSOP OUT (row 40) to VS (row 38): REQUIRED (the pads' pull-down).
- **Before power**: S1: the Pico's 3V3 is not connected to anything.
- **Before power**: the TSOP's dome faces the LED.
- **Before power**: the 220 ohm's Pico leg in row 20 LEFT (GP14), not row 21 (GP15).
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: PASSED on HW-SB4 12-14 (c308710; records/nec_rx_2026-12-14_hwsb4.json, _run2_witness.json: 2 whole frames 00 / 45, none wrong). The chip samples every 140.6 us (a quarter NEC unit); the PC decodes.

### B8 10BASE-T into a PC, LOOPED (HW-8) -- `10baset_loop`

Part: SparkFun 13021 MagJack breakout (RJ45 + magnetics) OFF the breadboard on the desk; M-F jumpers from rows 29 / 35 to its header pins P2 (TD+) / P1 (TD-) -- the header is silkscreened SH G- G+ Y- Y+ P8..P1, no TD labels; P n = jack pin n; P2 = TD+ / P1 = TD- found on the bench 12-20 (the reverse gave link but 0 frames).

| Row | What goes in it |
|---|---|
| 26 | J11 A20's jumper + 220 ohm (TD+ leg, pad side) |
| 29 | 220 ohm (TD+ leg) + M-F jumper to the breakout's P2 (TD+) |
| 32 | sniffer CLK's jumper + 220 ohm (TD- leg, pad side) |
| 35 | 220 ohm (TD- leg) + M-F jumper to the breakout's P1 (TD-) |
| 38 | GND for the DSLogic only |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 38 | the DSLogic's GND only (the breakout's GND is NOT wired: the transformer isolates) | - |
| 2 | J11 pin 4 (A20, the inner pin) | row 26 | 220 ohm -> TD+ | uo_out[1], push-pull out |
| 3 | sniffer CLK (AA20) | row 32 | 220 ohm -> TD- | uo_out[2], push-pull out |

- **Plus, on the breadboard**:
  - 220 ohm: row 26 -> row 29  (TD+ series resistor)
  - 220 ohm: row 32 -> row 35  (TD- series resistor)
  - M-F jumper: row 29 -> the breakout's P2 (TD+)
  - M-F jumper: row 35 -> the breakout's P1 (TD-)
- **DSLogic** (threshold 1.5 V; 250 MHz, >= 40 ms (two 16 ms loop periods)): probe 0 -> row 26, probe 1 -> row 32, GND -> row 38.
- **Run, in this order**:
  1. the RJ45 to the PC's port (10 Mb/s half duplex if it lets you); Wireshark on that interface, capture filter `ether proto 0x88b5`
  2. DSView: arm the capture
  3. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/10baset_loop/config.json --seconds 30 --record fpga/bench/switchboard/records/10baset_loop_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/10baset_loop/config.json --record <that record>`.

- **Power**: none: the magnetics are passive; the breakout's LEDs unconnected.
- **Pull-ups**: none. The TX centre tap (TCT, if the breakout brings it out) UNCONNECTED: the drive is DC-coupled through the pads, so a grounded / powered centre tap would short them.
- **Before power**: no voltage source on the MagJack side.
- **Before power**: SERIES RESISTORS, the calculation (audit #4): TD+ and TD- are driven in opposite levels, so the current runs pad -> R -> winding -> R -> pad. Pad limit 8 mA: 2R >= 3.3 V / 8 mA = 412 ohm -> 220 ohm each (7.5 mA). At the PC: 3.3 x 100 / (440 + 100) = 0.61 V peak differential -- at the floor a compliant receiver must accept (802.3-2015 14.3.1.3.2): keep the cable short.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: the frame every 16 ms with an NLP each period. Judge on the PC: Wireshark shows the frame dest ff:ff:ff:ff:ff:ff src 02:00:00:00:00:01 type 88b5 with a good FCS; on the DSLogic: capture_judge.

### B9 UART receive at 0 / +-3 % baud from the Pico (HW-15) -- `uartrx`

Part: the Pico 2 (fpga/bench/pico/uart_sender.py: PIO UART, 115200 x (1 + err)); one 1 kohm.

| Row | What goes in it |
|---|---|
| 25 | jumper from Pico GP0 (row 2) + the 1 kohm's Pico-side leg |
| 28 | the 1 kohm's board-side leg + J11 B20's jumper |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 4 LEFT (Pico pin 3 GND; hole a/b) | Pico GND (pin 3) | - |
| 2 | J11 pin 3 (B20) | row 28 | 1 kohm -> Pico GP0 | uio[3], input |

- **Plus, on the breadboard**:
  - jumper: row 2 LEFT (Pico pin 1 GP0; hole a/b) -> row 25  (Pico GP0 down to the part rows)
  - 1 kohm: row 25 -> row 28  (series resistor (limits a wiring mistake))
- **DSLogic** (threshold 1.5 V; 10 MHz, 5M samples (0.5 s >= the 279.6 ms run)): probe 0 -> row 28, GND -> row 4 LEFT (Pico pin 3 GND; hole a/b).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/uart_sender.py :uart_sender.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=0, seconds=30)"` -- sends for 30 s
  3. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/uartrx/config.json --peer err_pct=0,mode=ok,gap=20 --record fpga/bench/switchboard/records/uartrx_<date>_0pct.json --prog-log <program log>` -- within the 30 s (--peer: the Pico's asked settings, recorded for the capture judge)
  4. steps 2-3 again for each other offset, one record each, the Pico's err_pct AND the run's --peer err_pct the same: err_pct=3 -> record tag _p3, --peer err_pct=3,mode=ok,gap=20; err_pct=-3 -> record tag _m3, --peer err_pct=-3,mode=ok,gap=20
- **Fault run `badstop`**: the Pico: `mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=0, seconds=30, mode='badstop')"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/uartrx/config.json --fault badstop --peer err_pct=0,mode=badstop,gap=20 --record fpga/bench/switchboard/records/uartrx_<date>_badstop.json --prog-log <program log>`. Expect: every 50th frame has stop = 0: framing errors the judge must count.
- **Fault run `break`**: the Pico: `mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=0, seconds=30, mode='break')"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/uartrx/config.json --fault break --peer err_pct=0,mode=break,gap=20 --record fpga/bench/switchboard/records/uartrx_<date>_break.json --prog-log <program log>`. Expect: a BREAK inserted before every 50th frame (that frame still follows).
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/uartrx/config.json --record <that record>`.

- **Power**: the Pico from USB; Pico GND (pin 3, LEFT row 4) <- J11 pin 1.
- **Pull-ups**: none (the Pico drives the line push-pull; the chip pin is IN).
- **Before power**: S1.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: +-5 % is the recovered receive's (B9b) claim, not this 8N1 program's (certified -3..+3 %). uart_sender.py was dry-run on the Pico 12-15.

### B9b UART receive with CLOCK RECOVERY at 0 / +-3 / +-5 % (HW-15) -- `uartrec`

Part: the Pico 2 (fpga/bench/pico/uart_sender.py, gap=30); the B9 wiring unchanged.

| Row | What goes in it |
|---|---|
| 25 | jumper from Pico GP0 (row 2) + the 1 kohm's Pico-side leg |
| 28 | the 1 kohm's board-side leg + J11 B20's jumper |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 4 LEFT (Pico pin 3 GND; hole a/b) | Pico GND (pin 3) | - |
| 2 | J11 pin 3 (B20) | row 28 | 1 kohm -> Pico GP0 | uio[3], input |

- **Plus, on the breadboard**:
  - jumper: row 2 LEFT (Pico pin 1 GP0; hole a/b) -> row 25  (Pico GP0 down to the part rows)
  - 1 kohm: row 25 -> row 28  (series resistor (limits a wiring mistake))
- **DSLogic** (threshold 1.5 V; 10 MHz, 5M samples (0.5 s >= the 279.6 ms run)): probe 0 -> row 28, GND -> row 4 LEFT (Pico pin 3 GND; hole a/b).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/uart_sender.py :uart_sender.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=0, seconds=30, gap=30)"` -- sends for 30 s
  3. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/uartrec/config.json --peer err_pct=0,mode=ok,gap=30 --record fpga/bench/switchboard/records/uartrec_<date>_0pct.json --prog-log <program log>` -- within the 30 s (--peer: the Pico's asked settings, recorded for the capture judge)
  4. steps 2-3 again for each other offset, one record each, the Pico's err_pct AND the run's --peer err_pct the same: err_pct=3 -> record tag _p3, --peer err_pct=3,mode=ok,gap=30; err_pct=-3 -> record tag _m3, --peer err_pct=-3,mode=ok,gap=30; err_pct=5 -> record tag _p5, --peer err_pct=5,mode=ok,gap=30; err_pct=-5 -> record tag _m5, --peer err_pct=-5,mode=ok,gap=30
- **Fault run `badstop`**: the Pico: `mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=0, seconds=30, mode='badstop', gap=30)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/uartrec/config.json --fault badstop --peer err_pct=0,mode=badstop,gap=30 --record fpga/bench/switchboard/records/uartrec_<date>_badstop.json --prog-log <program log>`. Expect: every 50th frame has stop = 0: framing errors the judge must count.
- **Fault run `break`**: the Pico: `mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=0, seconds=30, mode='break', gap=30)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/uartrec/config.json --fault break --peer err_pct=0,mode=break,gap=30 --record fpga/bench/switchboard/records/uartrec_<date>_break.json --prog-log <program log>`. Expect: a BREAK inserted before every 50th frame (that frame still follows).
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/uartrec/config.json --record <that record>`.

- **Power**: the Pico from USB; Pico GND (pin 3, LEFT row 4) <- J11 pin 1.
- **Pull-ups**: none (the Pico drives the line; the chip pin is IN).
- **Before power**: S1.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: run_recv's recovered receive (lane 1); the chip pushes 3 bytes a frame, so the sender's gap is 30 bits.

### B9c UART receive at 230,400 baud from the Pico, 0 / +-3 % (12-25) -- `uartrx230`

Part: the Pico 2 (fpga/bench/pico/uart_sender.py baud=230400, gap=50: PIO UART); one 330 ohm.

| Row | What goes in it |
|---|---|
| 25 | jumper from Pico GP0 (row 2) + the 330 ohm's Pico-side leg |
| 28 | the 330 ohm's board-side leg + J11 B20's jumper |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 4 LEFT (Pico pin 3 GND; hole a/b) | Pico GND (pin 3) | - |
| 2 | J11 pin 3 (B20) | row 28 | 330 ohm -> Pico GP0 (the Pico's UART TX) | uio[3], input |

- **Plus, on the breadboard**:
  - jumper: row 2 LEFT (Pico pin 1 GP0; hole a/b) -> row 25  (Pico GP0 down to the part rows)
  - 330 ohm: row 25 -> row 28  (series resistor (limits a wiring mistake))
- **DSLogic** (threshold 1.5 V; 10 MHz, 5M samples (0.5 s >= the 279.6 ms run; 43 samples a bit at 230,400)): probe 0 -> row 28, GND -> row 4 LEFT (Pico pin 3 GND; hole a/b).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/uart_sender.py :uart_sender.py` -- the 12-25 copy (it takes baud=)
  2. start the Pico FIRST: `mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=0, seconds=30, mode='ok', gap=50, baud=230400)"` -- it prints `UART-SENDER mode ok: nominal 230400, gap 50: ... achieved ... baud`; it sends for 30 s
  3. DSView: arm the capture (the settings above)
  4. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/uartrx230/config.json --peer err_pct=0,mode=ok,gap=50,baud=230400 --record fpga/bench/switchboard/records/uartrx230_<date>_hwsb5_0pct.json --prog-log <program log>` -- within the 30 s (--peer: the Pico's asked settings, recorded for the capture judge); it ends `BENCH-RUN: PASS` (part judge uart_rx230: ~1075 frames, 0 framing errors)
  5. steps 2-4 again for +3 % and -3 %, one record each, the Pico's err_pct AND the run's --peer err_pct the same: err_pct=3 -> record tag _hwsb5_p3, --peer err_pct=3,mode=ok,gap=50,baud=230400; err_pct=-3 -> record tag _hwsb5_m3, --peer err_pct=-3,mode=ok,gap=50,baud=230400
- **Fault run `badstop`**: the Pico: `mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=0, seconds=30, mode='badstop', gap=50, baud=230400)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/uartrx230/config.json --fault badstop --peer err_pct=0,mode=badstop,gap=50,baud=230400 --record fpga/bench/switchboard/records/uartrx230_<date>_hwsb5_badstop.json --prog-log <program log>`. Expect: every 50th frame has stop = 0: framing errors the judge must count (about 21).
- **Fault run `break`**: the Pico: `mpremote connect COM4 exec "import uart_sender; uart_sender.main(err_pct=0, seconds=30, mode='break', gap=50, baud=230400)"`; then in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM9 fpga/bench/switchboard/progs/uartrx230/config.json --fault break --peer err_pct=0,mode=break,gap=50,baud=230400 --record fpga/bench/switchboard/records/uartrx230_<date>_hwsb5_break.json --prog-log <program log>`. Expect: a BREAK inserted before every 50th frame (that frame still follows).
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/uartrx230/config.json --record <that record>`.

- **Power**: the Pico from USB; Pico GND (pin 3, LEFT row 4) <- J11 pin 1.
- **Pull-ups**: none (the Pico drives the line push-pull; the chip pin is IN).
- **Before power**: S1.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: B9's program (test/uart_rx.py) built at T = 260 cycles a bit (230,400 at 60 MHz). The chip pushes two PC bytes a frame and the PC link is 115,200: the gap MUST stay 50 (>= 32 is the limit at +3 %; see bench_progs.UartRx230). B9's wiring with its 1 kohm works the same if it is still in place. Simulated 12-25: fpga/sim/run_bench_core.py --arm uartrx230_0 / _p3 / _m3 / _badstop and the must-fire uartrx230_p7.

### GO DARK (12-16): the stick's 8 pixels latched OFF (000000), SK6812 timing -- before a stick test; B26's stage 0 runs it itself -- `ws2812_dark`

Part: Adafruit 1426 NeoPixel Stick 8, SKC6812 LEDs (its DIN-end header: GND, DIN, 5VDC, GND -- one GND lead is enough) + a BSS138-type 4-channel level shifter (top row HV1 HV2 HV GND HV3 HV4, bottom row LV1 LV2 LV GND LV3 LV4), both OFF the breadboard, M-F jumpers to the rows; 5 V from the Pico's VBUS. THE B26 LAYOUT (re-laid 12-16, rows 3 apart): B14 is B26 without the Pico's wire.

| Row | What goes in it |
|---|---|
| 30 | 3V3 node: J11 pin 2 + the shifter's LV |
| 33 | GND node: J11 pin 1 + the shifter's GND (top) + the shifter's GND (bottom) + the stick's GND + jumper from Pico GND |
| 36 | LV data: J11 A20's jumper + the shifter's LV1 + DSLogic probe 0 |
| 39 | 5 V node: jumper from Pico VBUS + the shifter's HV + the stick's 5VDC + the 1 kohm's top |
| 42 | HV data: the shifter's HV1 + the stick's DIN + the 1 kohm's bottom |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 33 | GND node | - |
| 2 | J11 pin 2 3V3 | row 30 | shifter LV | - |
| 3 | J11 pin 4 (A20, the inner pin) | row 36 | shifter LV1 | uo_out[1], push-pull out |

- **Plus, on the breadboard**:
  - jumper: row 2 RIGHT (Pico pin 40 VBUS (USB 5 V); hole i/j) -> row 39  (the Pico's VBUS = USB 5 V for the stick and the shifter's HV)
  - jumper: row 19 LEFT (Pico pin 18 GND; hole a/b) -> row 33  (Pico GND to the GND node)
  - 1 kohm: row 42 -> row 39  (the HV pull-up (NOT 10k): see the speed check)
- **DSLogic** (threshold 1.5 V; none needed (the judge is the stick: every LED off)): probe 0 -> row 36, GND -> row 19 LEFT (Pico pin 18 GND; hole a/b).
- **Run, in this order**:
  1. `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/ws2812_dark/config.json --record fpga/bench/switchboard/records/ws2812_dark_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/ws2812_dark/config.json --record <that record>`.

- **Power**: the stick and the shifter's HV from the Pico's VBUS (pin 40, RIGHT row 2: USB 5 V) on row 39; the shifter's LV from J11 3V3 (row 30); one GND (row 33).
- **Pull-ups**: the shifter's own 10k on LV1 / HV1 + 1 kohm from HV1 (row 42) to 5 V (row 39). SPEED CHECK: with 10k and ~30 pF the HV rise is 660 ns 10-90 % -- longer than T0H (333 ns); with 1k 66 ns, and the low side sinks 5 V / 1k = 5 mA into the pad (<= 8 mA).
- **Before power**: the 5 V never reaches a pad: J11 A20 only on row 36 (the LV side).
- **Before power**: the DSLogic only on row 36: its input on the 5 V line (row 42) is UNVERIFIED.
- **Before power**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) in no row; VBUS (5 V) only on row 39.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: NO wiring change from B14 / B26. Every LED goes dark and stays dark until the next frame.

### UART HELLO (12-20, the video): the chip sends a message line at 115200, looped; the Pico listens on one pin and prints the line count, the exact count and the text -- `uart_hello`

Part: the Pico 2 (fpga/bench/pico/uart_listen.py: a PIO receiver on GP1, it drives nothing); one 330 ohm.

| Row | What goes in it |
|---|---|
| 25 | J11 A20's jumper + the 330 ohm's chip-side leg + DSLogic probe 0 |
| 28 | the 330 ohm's other leg + a jumper to Pico GP1 (pin 2) |

| # | Board end (F) | Breadboard (M) | Part pin | Chip pin (mode) |
|---|---|---|---|---|
| 1 | J11 pin 1 GND (the board EDGE pin) | row 4 LEFT (Pico pin 3 GND; hole a/b) | Pico GND (pin 3) | - |
| 2 | J11 pin 4 (A20, the inner pin) | row 25 | the chip's TX | uo_out[0], push-pull out |

- **Plus, on the breadboard**:
  - 330 ohm: row 25 -> row 28  (series, chip TX -> Pico GP1)
  - jumper: row 28 -> row 3 LEFT (Pico pin 2 GP1; hole a/b)  (row 28 to Pico GP1 (pin 2), the Pico's receive pin)
- **DSLogic** (threshold 1.5 V; optional: 10 MHz, 1M samples, probe 0 (the sim judge has the chip's side)): probe 0 -> row 25, GND -> row 4 LEFT (Pico pin 3 GND; hole a/b).
- **Run, in this order**:
  1. copy the script (once a session): `mpremote connect COM4 cp fpga/bench/pico/uart_listen.py :uart_listen.py`
  2. start the Pico FIRST: `mpremote connect COM4 exec "import uart_listen; uart_listen.main(seconds=90)"` -- it prints `listening on GP1`; the screen recorder on that window
  3. in a SECOND PowerShell window, while the Pico is still going: `python fpga/host/bench.py run COM6 fpga/bench/switchboard/progs/uart_hello/config.json --seconds 60 --record fpga/bench/switchboard/records/uart_hello_<date>.json --prog-log <program log>`
- **Capture judge**: `python fpga/host/capture_judge.py <capture.dsl> fpga/bench/switchboard/progs/uart_hello/config.json --record <that record>`.

- **Power**: the Pico from USB.
- **Pull-ups**: none (the chip drives the line push-pull; the Pico pin is an input with its weak pull-up).
- **Before power**: nothing else on Pico GP1.
- **Safety**: S1: the Pico's 3V3 (pin 36, RIGHT row 6) is NEVER joined to J11 pin 2 / sniffer VCC; GND only is shared.
- **Safety**: S2: board on and module powered BEFORE `bench.py run`; pads are OFF until 'G'.
- **Safety**: S4: J11 pin 1 (GND) is the pin at the board EDGE; pin 4 (A20) is the inner one.
- **Notes**: the message = bench_progs.UartHello.MESSAGE + CR LF; ~230 lines a second, so the Pico prints a status line every 0.5 s. A non-exact line = a framing error, a Pico-side drop or a wrong chip byte.

<!-- WIRING-SHEETS END -->
