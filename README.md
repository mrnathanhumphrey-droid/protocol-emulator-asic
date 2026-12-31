# Resolve Research Protocol Emulator

A chip that speaks whatever protocol you load into it. Built for Jane Street's
Protocol Emulator ASIC Competition on Tiny Tapeout: IHP 130 nm, 8×4 tiles, 60 MHz.

[Film](https://resolveresearcher.com/protocol-emulator/#film)  ·  [Paper (draft)](https://media.resolveresearcher.com/protocol-emulator/paper.pdf)  ·  [Product page](https://resolveresearcher.com/protocol-emulator/)  ·  [AI first-try results](docs/flex/README.md)  ·  [Judges: start here](#judges-start-here)

[![The bench: the chip plays music through a DAC and drives a stage light at the same time](docs/images/film.jpg)](https://resolveresearcher.com/protocol-emulator/#film)

*The film (1:19). Here the locked design, on an FPGA, plays music and drives a
stage light in one program.*

## What sets it apart

- **A new protocol is a new program.** The same design has talked to flash and
  FRAM memories, a temperature probe, a Windows PC, a drone motor controller and
  a stage light. Nothing in the chip changes between them.
- **It learns from the wire.** It records an unknown bus and measures its timing,
  and the host turns that into a program that speaks it back.
- **It runs several protocols at once, with bounded timing.** Up to five share one
  engine. An independent real-time analysis library gives the worst-case response
  time of each of the five rated lanes, and Lean 4 proves per-program timing
  bounds ([what is proved, and on which model](docs/VERIFICATION.md)).
- **It is tested against real hardware.** The locked design runs on an FPGA at its
  own 60 MHz clock. Most runs are judged a second time from a logic-analyser
  capture, by a tool that ignores the chip's own verdict. Failed runs stay in the
  records beside the passes.

## Highlights from the bench

| Test | Result |
|---|---|
| **AI models programming the chip, first try** | **6 of 6 so far.** Claude and GPT each wrote programs for randomly drawn protocols from the manual, a simulator and the public spec, without seeing this repository. Each sealed program passed on its first valid run on a real part, unchanged, then 9 times out of 9. One had two earlier runs spoiled by our own wiring and setup. First try on hardware, not zero-shot: they could practise in the simulator. Four programs are still to run. [Results, rules and evidence](docs/flex/README.md) |
| **Naming unknown signals, blind** | **Round 1: 37 of 40. Round 2: 40 of 40.** No wrong claim in either. A Pico 2 draws a random signal and seals the answer. The chip listens, the PC names the signal from the chip's captures, and the chip plays it back. The listener was improved between the rounds, and round 2 used new signals. [Rules and limits](docs/dev/BLIND_FREEZE_2.md) |
| **Two-way Ethernet** | The chip answers a Windows PC's pings through an ordinary switch: 47 of 48 requests (44 of 45 pings, all 3 ARP). The PC works out each reply's bytes. [Notes](fpga/bench/switchboard/records/eth_ping_2026-12-27_NOTES.md) |
| **Four protocols in one program** | SPI flash, I²C memory, UART and a servo together, the servo steered by a byte the chip has just read. [Notes](fpga/bench/switchboard/records/four_2026-12-27_NOTES.md) |
| **USB keyboard** | Windows enumerates the chip as a keyboard, and it types |
| **Drone motor controller** | A real ESC arms on the chip's DShot600 frames |

### Listen, then speak

![Two logic-analyser traces of one 72-bit LED frame, the source above and the chip's replay below, with identical bits](docs/images/learn_and_replay.png)

A Pico 2 sends one LED frame. The chip records it, the host builds a program from
that recording, and the chip sends the frame back: all 72 bits match.

## What it runs

Every protocol below has run on the FPGA bench against a real part or a Pico 2
peer.

| | On real hardware |
|---|---|
| Serial | UART (to 230,400 baud), SPI master and target (target in all four modes), I²C, SMBus, 1-Wire, RS-485 |
| Bus and network | CAN receive with ACK, USB low-speed device, 10BASE-T Ethernet, MDIO |
| Audio, light, motor | I²S, DMX512, WS2812, DShot600, servo PWM, NEC infrared |
| Debug and other | JTAG, SWD, PS/2, IRIG-B, Manchester |

Each is a program on the same design. Per-protocol results and records:
[`docs/VERIFICATION.md`](docs/VERIFICATION.md).

## The chip

![The whole chip layout, with the program memory in the lower left corner](docs/images/chip.jpg)

*The finished layout, 1.72 × 0.71 mm. The block at the lower left is the program memory.*

![A close-up of the chip's four metal layers](docs/images/chip_wiring.png)

*Its wiring up close: a patch 60 µm wide.*

| | |
|---|---|
| Process | IHP SG13CMOS5L (130 nm), Tiny Tapeout, 8×4 tiles |
| Clock | 60 MHz; signoff setup <!--claim:timing.setup_ns.headline-->+3.31<!--/claim--> ns, hold <!--claim:timing.hold_ns.headline-->+0.06<!--/claim--> ns |
| Engine | 5 lanes on one scheduled engine, 20 opcodes |
| Program memory | 512 bytes in an on-die SRAM |
| Hardware helpers | CRC to 32 bits, NRZI / Manchester coding, clock recovery, CAN and USB receive |
| Status | Precheck and gate-level test pass. Not yet taped out. |

## Judges: start here

| What the brief asks for | Where it is |
|---|---|
| RTL and tests | [`src/`](src/), [`test/`](test/) |
| Tiny Tapeout build and precheck | [The build of record](https://github.com/mrnathanhumphrey-droid/protocol-emulator-asic/actions/runs/52680396610): every stage passed |
| Architecture and instruction set | [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md), [`docs/ISA.md`](docs/ISA.md) |
| Assembler, with example programs | [`docs/PROGRAMMING.md`](docs/PROGRAMMING.md) |
| Verification approach | [`docs/VERIFICATION.md`](docs/VERIFICATION.md), and [what is not yet proven or shown](docs/VERIFICATION.md#what-is-not-yet-proven-or-shown) |
| Use of AI | [`docs/AI_USE.md`](docs/AI_USE.md) |

## More documents

| | |
|---|---|
| Image bit layout | [`docs/ENCODING.md`](docs/ENCODING.md) |
| Every published number, with its source and when it is true | [`docs/claims.json`](docs/claims.json) (`python model/claims.py show`) |
| Host interface | [`docs/HOST_INTERFACE.md`](docs/HOST_INTERFACE.md) |
| FPGA bench | [`docs/HW_BENCH.md`](docs/HW_BENCH.md) |
| Everything else | [`docs/README.md`](docs/README.md) |

## Reproduce

```bash
bash ci/run_gates.sh            # every check, as CI runs it
python test/run_spiflash.py     # one protocol, end to end
(cd lean/JLane && lake build)   # the Lean proofs
```

The GDS is built by Tiny Tapeout's flow in the `gds` workflow.

## AI use

Designed by Nathan Humphrey, with AI agents (Claude, by Anthropic) doing much of
the engineering, verification and writing under his direction. Details in
[`docs/AI_USE.md`](docs/AI_USE.md).

## License

Apache-2.0.
