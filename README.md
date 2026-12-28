# Resolve Research Protocol Emulator

A chip that speaks whatever protocol you load into it. Built for Jane Street's
Protocol Emulator ASIC Competition on Tiny Tapeout: IHP 130 nm, 8×4 tiles, 60 MHz.

**Film (1:19):** [resolveresearcher.com/protocol-emulator/#film](https://resolveresearcher.com/protocol-emulator/#film)  ·  **Paper (draft):** [PDF](https://media.resolveresearcher.com/protocol-emulator/paper.pdf)  ·  **Product page:** [resolveresearcher.com/protocol-emulator](https://resolveresearcher.com/protocol-emulator/)

## What sets it apart

- **Tested against real hardware.** The locked design runs on an FPGA at its own
  60 MHz clock and talks to real devices: a PC network card, a Windows USB host,
  a CAN bus, a drone ESC, a stage light, flash and FRAM chips. Most runs are judged
  a second time from a logic-analyser capture, by a tool that ignores the chip's
  own verdict.
- **Bounded timing.** Up to five protocols share one engine. Each has a worst-case
  response time from an independent real-time analysis library, and Lean 4 proves
  per-program timing bounds for programs the assembler certifies: on a model of
  the engine, and for programs with no clock-stretch park, on a model of the RTL's
  own step whose hardware premises are each checked by a planted fault.
- **It can learn a protocol.** It records an unknown bus, measures its timing and
  speaks it back. On the bench it learned an LED strip's protocol from the wire
  and reproduced it bit for bit. In a blind test with the rules fixed in advance,
  a Pico 2 drew random signals and kept the answers sealed: 37 of 40 right in
  round 1 and, after the listener was improved, 40 of 40 on new signals in round 2,
  with no wrong claim in either ([rules and limits](docs/dev/BLIND_FREEZE_2.md)).
- **It holds a conversation.** The chip answers a Windows PC's Ethernet pings
  through an ordinary switch; the PC works out each reply's bytes, the chip
  captures the request and builds and sends the frame. One program also runs SPI,
  I²C, UART and a servo at the same time, with the servo steered by a byte the
  chip has just read from memory.

## What it runs

Every protocol below has run on the FPGA bench against a real part or a Pico 2
peer, judged from a logic-analyser capture.

| | On real hardware |
|---|---|
| Serial | UART (to 230,400 baud), SPI master and target (target in all four modes), I²C, SMBus, 1-Wire, RS-485 |
| Bus and network | CAN receive with ACK, USB low-speed keyboard (Windows enumerates it and it types), 10BASE-T, MDIO |
| Audio, light, motor | I²S, DMX512, WS2812, DShot600, servo PWM, NEC infrared |
| Debug and other | JTAG, SWD, PS/2, IRIG-B, Manchester |

Each is a program on the same silicon. Per-protocol results and records:
[`docs/VERIFICATION.md`](docs/VERIFICATION.md).

## Specs

| | |
|---|---|
| Process | IHP SG13CMOS5L (130 nm), Tiny Tapeout, 8×4 tiles |
| Clock | 60 MHz; signoff setup <!--claim:timing.setup_ns.headline-->+3.85<!--/claim--> ns, hold <!--claim:timing.hold_ns.headline-->+0.07<!--/claim--> ns |
| Engine | 5 lanes on one scheduled engine, 20 opcodes |
| Program memory | 512 bytes in an on-die SRAM |
| Hardware helpers | CRC to 32 bits, NRZI / Manchester coding, clock recovery, CAN and USB receive |
| Status | Precheck and gate-level test pass. Not yet taped out. |

## Documents

| | |
|---|---|
| Architecture | [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) |
| Instruction set | [`docs/ISA.md`](docs/ISA.md) |
| Image bit layout | [`docs/ENCODING.md`](docs/ENCODING.md) |
| Writing a program | [`docs/PROGRAMMING.md`](docs/PROGRAMMING.md) |
| Verification and timing | [`docs/VERIFICATION.md`](docs/VERIFICATION.md) |
| Every published number, with its source and when it is true | [`docs/claims.json`](docs/claims.json) (`python model/claims.py show`) |
| Host interface | [`docs/HOST_INTERFACE.md`](docs/HOST_INTERFACE.md) |
| FPGA bench | [`docs/HW_BENCH.md`](docs/HW_BENCH.md) |
| RTL | [`src/`](src/) |
| AI use | [`docs/AI_USE.md`](docs/AI_USE.md) |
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
