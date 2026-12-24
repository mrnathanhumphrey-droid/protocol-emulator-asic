![](../../workflows/gds/badge.svg) ![](../../workflows/docs/badge.svg) ![](../../workflows/test/badge.svg) ![](../../workflows/fpga/badge.svg)

# Protocol Emulator

A chip whose protocol is a program. One scheduled engine drives and samples
twelve pins with cycle-level timing; the program loaded over the host pins
decides whether the silicon speaks UART, SPI, I²C, CAN, USB low speed, 10BASE-T,
DMX512 or a protocol nobody wrote down at tape-out. It can also listen to an
unknown wire, infer its timing, and speak it back.

An entry to Jane Street's Protocol Emulator ASIC Competition, built for Tiny
Tapeout on IHP 130 nm `sg13cmos5l`. Design of record: tag **`v2.2-lock`**.
Nothing has been taped out.

| | |
|---|---|
| Process, size | IHP SG13CMOS5L (130 nm), Tiny Tapeout, 8×4 tiles |
| Clock | 60 MHz |
| Engine | 5 lanes on one engine, non-preemptive EDF, one shared instruction-fetch port |
| Instruction set | 20 opcodes; one 32-bit action word per instruction; a 48-bit header per lane |
| Program store | a 512-byte image in an IHP SRAM macro (`RM_IHPSG13_1P_256x32`); its spare half is the USB response buffer |
| On-chip helpers | programmable CRC (any polynomial to 32 bits), symbol generator (NRZI, Manchester, biphase), clock recovery, CAN receive with ACK, USB NRZI / unstuff / CRC16, eight inter-lane event flags, an early / late window counter, the Protocol Inference Tile |
| Pins | `uio[7:0]`: inputs, open-drain and tri-state; `uo_out[3:0]`: push-pull; `uo_out[6:4]`: a serial view back to the host |
| Harden | Tiny Tapeout flow: precheck and gate-level test pass; 61.36 % utilisation; worst setup +3.85 ns, worst hold +0.072 ns, 0 violations at 60 MHz |

## What is distinctive

- **Real parts, at the chip's clock, judged from outside.** The locked RTL,
  unchanged, runs on an Artix-7 FPGA at 60 MHz against real devices: a stock PC
  network card, a Windows USB host, a CAN bus, a drone ESC, a DMX stage light,
  memories, sensors and DACs. Every run writes a record bound to the commit, the
  RTL tree and the bitstream's SHA-256, failures kept; most also have a
  logic-analyser capture judged by a separate tool that does not trust the
  chip's own verdict.
- **Bounded worst-case response times.** Five lanes share one engine, and each
  lane's response time has a published bound from an independent real-time
  analysis library (pyRTA). Our own analysis is a cross-check that is only
  allowed to be more pessimistic; a gate fails if it is ever smaller.
- **Machine-checked timing proofs on the RTL's own structure.** A Lean 4 model
  of the engine, placed the way the RTL places its fetch slots, proves that for
  every program the assembler's certificate accepts, each lane's writeback lands
  within its certified bound. Standard axioms only; every hardware premise is a
  named RTL contract.
- **A chip that learns a protocol from the wire.** The Protocol Inference Tile
  records an unknown bus, classifies each wire, measures its timing and recovers
  CRC parameters on chip. On the bench it sniffed a WS2812 LED stream, the host
  built a program from the chip's bytes alone, and the chip's frame matched the
  source's bit for bit.
- **Every check is shown to fail.** Each gate has a planted defect that must
  turn it red, confirmed by the failure message; each gate's check is also
  stubbed to always pass, and the gate must still go red.

## Protocols and evidence

**Simulation**: a gate in the test suite, run at 60 MHz against a peer model,
judged by a decoder outside the toolchain (sigrok where it has one), with planted
faults. **Timing analysis**: the protocol is one of the five rated lanes with a
pyRTA response-time bound, or is covered by its own Lean result. **FPGA bench**:
the locked chip against the real part; the record is in
[`fpga/bench/switchboard/records/`](fpga/bench/switchboard/records/).

| protocol | simulation | timing analysis | FPGA bench, real part | result on the bench |
|---|---|---|---|---|
| UART TX 115200 | [`run_uarttx`](test/run_uarttx.py) | rated lane | `uart_hello_2026-12-21_hwsb5_take1.json` | 7,696 / 7,696 lines exact from the capture, 0 framing errors |
| UART RX, ±3 % (±5 % with clock recovery) | [`run_uartrx`](test/run_uartrx.py), [`run_recv`](test/run_recv.py) | rated lane; timed-automata baud band | `uartrx_2026-12-15_hwsb5_*`, `uartrec_2026-12-15_hwsb5_*` | every frame, 0 errors; bad stop bits and BREAKs flagged |
| SPI master, modes 0–3 | [`run_spiflash`](test/run_spiflash.py), [`run_spimodes`](test/run_spimodes.py) | rated lane (1 MHz) | `spiflash_2026-12-19_hwsb5.json`, `w25q_2026-12-19_hwsb5.json`, `spifram_2026-12-19_hwsb5_run2.json`, `spiflash_m3_2026-12-23_hwsb5.json`, `w25q_m3_2026-12-23_hwsb5.json` | W25Q128JV JEDEC ID, erase / program / SFDP / read back in mode 0 and mode 3, mode 3 judged from its capture; MB85RS64V read back |
| SPI target | [`run_spitgt`](test/run_spitgt.py) | rated lane | `spitgt_2026-12-15_hwsb5_ok_run5.json`, `spitgt_1m_*`, `spitgt_m1_*`, `spitgt_m2_2026-12-23_hwsb5_ok.json`, `spitgt_m3_2026-12-23_hwsb5_ok.json` | Pico 2 as master: all four modes at 500 kHz, mode 0 also at 1 MHz (MISO); each run judged from its capture |
| I²C, standard and fast mode | [`run_i2c`](test/run_i2c.py), [`run_i2cread`](test/run_i2cread.py) | rated lane | `i2cfram_2026-12-19_hwsb5.json` | MB85RC256V FRAM written and read back, every byte ACKed |
| SMBus / PMBus with PEC | [`run_smbus`](test/run_smbus.py) | — | `ina233_*` | TI INA233: calibration written and read back, every PEC checked on chip |
| 1-Wire | [`run_onewire`](test/run_onewire.py) | — | `ds18b20_2026-12-19_hwsb5.json`, `ds18b20_palm_2026-12-19/` | DS18B20: ROM and scratchpad CRCs valid; 190 / 190 runs of a warm-up / cool-down series |
| CAN receive with ACK, 500 kbit/s | [`run_can`](test/run_can.py) | — | `can_ack_2026-12-19_hwsb5.json`, `can_frames_2026-12-19_hwsb5_*` | ACK in the ACK slot; bad-CRC and stuff-error frames refused; ±1.5 % bit rate received |
| RS-485 with driver enable | [`run_bench_core`](fpga/sim/run_bench_core.py) | — | `rs485_2026-12-17_hwsb5_run5.json` | 12 / 12 frames; enable edges match the RTL to the cycle |
| USB low speed, device | [`run_usbrx`](test/run_usbrx.py), [`run_usbaddr`](test/run_usbaddr.py) and three more | Lean (USB-lane closures) | `usb_2026-12-20_hwsb5_run3.json`, `usb_desc8_2026-12-23_hwsb5.json` | a Windows host's SETUP ACKed 3.6 bit times after its end of packet (limit 7.5); its GET_DESCRIPTOR answered with the first 8 bytes of a device descriptor, CRC16 good, ACKed by the host (decoded from the capture by [`usb_ls_decode.py`](fpga/host/usb_ls_decode.py)). Enumeration not done |
| 10BASE-T transmit | [`run_10baset`](test/run_10baset.py) | — | `10baset_loop_2026-12-20_hwsb5_run3_p1p2swap.json` | 7,388 frames received by a PC network card, 0 receive errors; frame check sequence computed on chip |
| DMX512 | [`run_dmx`](test/run_dmx.py) | — | `dmx_2026-12-20_hwsb5*.json`, `dmx_*_2026-12-21_*` | a stage light set to seven colours / modes from one image; BREAK 100 µs |
| I²S | [`run_i2s`](test/run_i2s.py) | — | `am*_2026-12-22_*` | PCM5102A DAC; with DMX512 on a second lane, a 10-step A-minor sequence, every note within 0.006 cents of design |
| NEC IR, send and receive | [`run_nec`](test/run_nec.py) | — | `nec_carrier_full_2026-12-19_hwsb5_run4.json`, `nec_rx_*` | 38 kHz carrier decoded by a TSOP38238; frames from a remote decoded, malformed repeats flagged |
| WS2812 | [`run_bench_core`](fpga/sim/run_bench_core.py) | — | `ws2812_sk_*`, `loop_ws2812_2026-12-16/` | SK6812 stick lit; sniff, derive, speak back bit for bit |
| DShot600 | [`run_bench_core`](fpga/sim/run_bench_core.py) | — | `dshot600_2026-12-20_hwsb5*.json` | a 4-in-1 drone ESC armed on the chip's frames; 180 / 180 bursts on the analyser |
| Servo PWM | [`run_bench_core`](fpga/sim/run_bench_core.py) | — | `servo_2026-12-19_hwsb5.json` | SG90 swung and held; 1,000 µs pulses, 20,000 µs period |
| MDIO clause 22 | [`run_mdio`](test/run_mdio.py) | — | `lan8720_2026-12-22_hwsb5.json` | LAN8720A PHY ID 0007 / C0F1 read; before the lock, register written and read back, 21 / 21 runs |
| JTAG IDCODE | [`run_jtag`](test/run_jtag.py) | — | — | simulation only |
| SWD DPIDR | [`run_swd`](test/run_swd.py) | — | — | simulation only |
| PS/2, device to host | [`run_ps2`](test/run_ps2.py) | — | — | simulation only |
| IRIG-B + 1PPS | [`run_irig`](test/run_irig.py) | — | — | simulation only |
| Manchester TX | [`run_manch`](test/run_manch.py) | — | — | simulation only |
| Five rated lanes at once | [`run_bench_core`](fpga/sim/run_bench_core.py) (arm `b3b`) | rated lanes | — | simulation; bench pending |
| Protocol inference (unknown bus) | [`run_pit_rt`](test/run_pit_rt.py), [`run_pit_s12`](test/run_pit_s12.py) and four more | formal: with the pulse-width class off, the chip equals v2 | `pitw_*`, `loop_ws2812_2026-12-16/` | WS2812, DShot150 / 300 / 600 and SENT frames classified; real ESC, flight-controller and LED wires |

Every row is a program on the same RTL. JTAG, SWD, PS/2, MDIO, SPI flash, the
four SPI modes, I²C with a read, IRIG-B, DMX512, I²S, NEC IR and Manchester use
only the general instruction set; 10BASE-T and SMBus add the general CRC unit.
USB, CAN and clock recovery use dedicated receive hardware.
Limits per protocol (clock rates, feed rates, what is transmit-only) are in
[`docs/VERIFICATION.md`](docs/VERIFICATION.md) and
[`docs/dev/TRACK0_PLAN.md`](docs/dev/TRACK0_PLAN.md).

## Timing

The five rated lanes, in cycles at 60 MHz: period `T`, service time `C`
(measured), burst length `n` and spacing `t`, release jitter `J`, tolerated
response `D_tol`.

| lane | `T` | `C` | `n` | `t` | `J` | `D_tol` |
|---|---|---|---|---|---|---|
| UART-tx 115200 | 521 | 3 | 1 | 521 | 1 | 260 |
| SPI-master 1 MHz | 30 | 3 | 1 | 30 | 1 | 28 |
| I²C Fast-mode 397 kHz formula, 393.7 kHz sim, 370.4 kHz board | 54 | 3 | 1 | 54 | 2 | 18 |
| UART-rx 115200 | 5060 | 3 | 10 | 506 | 1 | 257 |
| SPI-target: MISO 1 MHz; MOSI capture 500 kHz | 480 | 3 | 8 | 60 | 1 | 21 |

Worst-case response times, per lane, under non-preemptive EDF:

```
r = {16, 12, 7, 15, 9}      min margin 14      bar ≥ 4
```

| | ours | pyRTA | bar |
|---|---|---|---|
| shipped `J = 1` | 13 | **14** — the published bound | PASS both |

The jitter term holds under a stated program condition: `d_min ≥ D* = 20 → J = 1`
(a lane whose actions are at least 20 cycles apart never waits on the shared
fetch port). It is measured, and the assembler enforces it; it is not a theorem
about the shipped engine. Removing a lane can only help non-preemptive EDF, so
the five-lane numbers bound every subset; that is checked against pyRTA on 24 of
31 pin-feasible subsets (54 lane–subset pairs), with 0 disagreements. The whole analysis suite is green at
60 MHz, 48 of 48 gates, bound to commit 0e94f47a.

The assembler certifies the UART receive program down to 232
cycles per bit, which is up to about 258.6 kbaud at the 60 MHz design clock.
At 115,200 baud: 521 cycles per bit, with a 0.032% rate error.
230,400 baud would need 260 cycles per bit,
which is inside the certified range; no bench run has exercised it.

## Documentation, mapped to the competition's asks

| ask | where |
|---|---|
| RTL | [`src/`](src/) (`project.v` top and host interface, `pe_engine.v`, `pe_store.v`) |
| Architecture | [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) |
| Instruction set | [`docs/ISA.md`](docs/ISA.md) |
| Assembler, toolchain, example programs | [`docs/PROGRAMMING.md`](docs/PROGRAMMING.md); [`model/pe_asm.py`](model/pe_asm.py), [`model/pe_proto.py`](model/pe_proto.py), [`test/pe_isa.py`](test/pe_isa.py) |
| Tests | [`test/`](test/), [`ci/run_gates.sh`](ci/run_gates.sh) |
| Verification approach | [`docs/VERIFICATION.md`](docs/VERIFICATION.md) |
| Passing GDS and precheck | the `gds` and `harden` workflows; harden of record in [`docs/VERIFICATION.md`](docs/VERIFICATION.md#harden) |
| Host interface (pins, load, framing) | [`docs/HOST_INTERFACE.md`](docs/HOST_INTERFACE.md) |
| Hardware bench | [`docs/HW_BENCH.md`](docs/HW_BENCH.md), [`docs/HW_VALIDATION_PLAN.md`](docs/HW_VALIDATION_PLAN.md) |
| How AI was used | [`docs/AI_USE.md`](docs/AI_USE.md) |
| Paper | [`docs/paper/`](docs/paper/) (coming) |
| Video | coming |
| Everything else | [`docs/README.md`](docs/README.md) |

## Reproduce

Every gate, as CI runs it:

```bash
bash ci/run_gates.sh                 # 164 gates in 11 shards; one shard: --shard fast
```

By area:

```bash
python test/run_spiflash.py                                  # one protocol gate
python test/corpus.py && python test/gate_corpus_trace.py   # two simulators, cycle-exact
python test/run_local.py                                     # cocotb at the pins
python model/gate_formal_miters.py                           # SymbiYosys equivalence
PYRTA_SRC=/path/to/pyrta/src python model/a2/run_a2.py      # the timing analysis
(cd lean/JLane && lake build)                                # the Lean proofs
```

Tools: Icarus Verilog, Verilator 5.053, Yosys, SymbiYosys, Python 3.11, Lean
v4.30.0; CI pins the OSS CAD Suite by date. The GDS is built by Tiny Tapeout's
flow (LibreLane 3.1.0rc1, release ttihp27a) in the `gds` and `harden` workflows.
On that release the synthesis needs one workaround for a yosys ABC abort,
explained beside the keys in [`src/config.json`](src/config.json) and reported
upstream (TinyTapeout/tt-gds-action#54, librelane/librelane#1099).

## Repository

```
src/      the chip
test/     simulation gates, benches, peers written from datasheets, the ISA model
model/    assembler, protocol front-end, timing analysis, CI gates
formal/   SymbiYosys equivalence proofs
lean/     the Lean model of the engine and its proofs
fpga/     the Artix-7 prototype: bench glue, host scripts, programs, records, captures
host/     the order-and-timing spec compiler
ci/       the gate runner and its shard map
docs/     the documents above; docs/dev/ holds the design record and working logs
```

## AI use

Designed by Nathan Humphrey. AI agents (Claude, by Anthropic) did much of the
engineering, verification and drafting under his direction: most of the RTL,
proofs, tests, bench tooling and these documents. Nathan set the direction, made
the design decisions, wired and ran the bench, and reviewed the results. Details:
[`docs/AI_USE.md`](docs/AI_USE.md).

## License

Apache-2.0 ([`LICENSE`](LICENSE)). Nathan Humphrey.
