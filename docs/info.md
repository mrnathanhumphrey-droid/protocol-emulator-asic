<!---
This file is used to generate your project datasheet. Please fill in the information
below and delete any unused sections.
-->

## How it works

A **protocol emulator**: one programmable engine that drives and samples pins with
cycle-level timing, so the same silicon can be a UART, an SPI master or target, an
I²C controller, a 1-Wire master or a USB low-speed device, depending on the program
loaded into it. It can also speak protocols nobody had written down at tape-out, as
long as they fit the instruction set and its timing envelope. Fourteen such protocols
(JTAG, SWD, PS/2, MDIO, SPI NOR flash, SPI in all four modes, I²C with a read, SMBus /
PMBus with PEC, IRIG-B, DMX512, I²S, NEC IR, Manchester and 10BASE-T transmit) are
written as programs. Each passes a simulation gate judged by a decoder or peer outside
the chip's own toolchain, and each has also run with the locked RTL on an FPGA at the
chip's 60 MHz clock against a real part or a Pico 2 peer, judged from a logic-analyser
capture. The silicon itself is not yet taped out.

**The engine.** A program is a table: five **lane headers**, then 32-bit **action
words**. Each lane is one protocol stream with its own pins, drive class, bit spacing
and deadline. A non-preemptive EDF scheduler picks the lane whose deadline is earliest,
fetches its next action from the program store (an IHP SRAM macro) and executes it.
Five lanes run concurrently. Every lane's response time is bounded by analysis, and the
RTL is held to that bound by the test suite.

**The instruction set** (one 32-bit action per instruction):

| group | opcodes |
|---|---|
| drive and sample | `LEVEL` `SHIFT` `SHIFTI` `SHIFTIN` `READBIT` `START` `STOP` `DRIVE_SAMPLE` |
| time | `ARM` (wait for an edge, with a timeout; FALLTHROUGH continues on timeout instead of halting) · `REARM` (periodic release, added to the stored timestamp so repeats never drift) · `WIN` (opens a per-lane window; a windowed `ARM` then reports an edge EARLY or LATE) |
| decide | `BRANCH_BIT` · `CMP_BRANCH` (byte against an immediate, under a mask) · `LOOP` |
| coordinate | `POST` · `WAIT` · `OBSERVE` (eight counted inter-lane event flags) |
| generate | `SER` · `SYMDEF` (a shared symbol generator for hardware-timed line codes: NRZI, Manchester, biphase) |
| check | `CRC` (one programmable CRC unit: any polynomial up to 32 bits, either direction, appended on transmit and checked on receive) |

Receive helpers are built in: USB NRZI decode, bit unstuffing and CRC16; clock recovery
for NRZ receive; a CAN-compatible receive with ACK; and the **Protocol Inference Tile**
(SNIFF mode), which captures an unknown bus, infers its timing and framing, and reports
a record the host turns back into a spec.

**Two pin banks.** `uio[7:0]` carries everything that must be able to stop driving:
inputs, **open-drain** lines (I²C) and **tri-state** outputs (an SPI target's MISO).
`uo_out[3:0]` carries push-pull protocol outputs. A pin's drive class is fixed by the
lane that owns it and enforced at the output flop, so an open-drain pin cannot drive a
hard 1: its high phase is a release, and the bus pull-up brings it up. That is also
what lets a peer stretch the clock. `uo_out[6:4]` is a serial view back to the host.

**The toolchain.** `model/pe_proto.py` turns a protocol transaction (an I²C read with
repeated START, an SPI frame, a 1-Wire exchange) into actions, and `model/pe_asm.py`
assembles them into an image. It either accepts the image, with its timing jitter and
schedulability margins, or rejects it, naming the failing lane and inequality. On top of
that, the poset spec compiler (`host/poset`) turns an ordering-and-timing spec, such as
`A -> B within (lo, hi) else abort`, into a program that the chip itself enforces.

## How to test

Everything is observable at the pins. A host (the demo board's <!--claim:host.demo_mcu-->RP2350B<!--/claim-->, or any
microcontroller or FPGA) drives the load sequence and reads the serial view.

**1. Build an image.** Example images are in the repository (`test/corpus_*.hex`; for
instance `corpus_all5.hex` runs five protocols at once). New ones are built with
`model/pe_proto.py` and `model/pe_asm.py`. An image is the **whole 512-byte store**:

| bytes | content |
|---|---|
| 0–29 | the five lane headers |
| 30–31 | MAGIC `0x56 0x32` ("V2") |
| 32–511 | action words, 4 bytes each; unused words hold the filler `3F BF F0 00` |

**2. Load it.**

1. Raise `PROG_MODE` (`ui[7]`). While it is high, all eight `uio` pins are inputs and
   carry the load data. Isolate any peer on `uio` during a load.
2. Pulse `PTR_RST` (`ui[5]`) to zero the write pointer.
3. For each of the 512 bytes: put it on `uio[7:0]`, hold it at least 3 clocks, raise
   `WR` (`ui[6]`) for at least 3 clocks, lower it, then wait at least 3 clocks. The
   pointer auto-increments, so there is no address bus. `WR` is synchronised, not
   sampled directly.
4. Lower `PROG_MODE` to run.

The chip **refuses** a short load, a wrong MAGIC or a reserved opcode: the engine does
not run, and the status frame reports CONFIG_ERR (bit 5). A reload is a clean slate.

**3. Watch it run.** Each lane drives its pins (see the pinout) as its program says.
The host view on `uo[6:4]` sends 12-bit frames. `uo[6]` (VALID) is high for a whole
frame, and its rising edge marks the start. Each frame is shifted out on `uo[4]`
(DATA), one bit per `uo[5]` (STROBE): 8 payload bits LSB first, a 3-bit kind, then a
marker bit.

| marker | kind | frame |
|---|---|---|
| 1 | 7 | **status** byte: bit 0 alive, 1 TX underrun, 2 RX overflow, 3 `ovr` (a lane fault, e.g. a timeout), 4 TX full, 5 CONFIG_ERR, 6 RX drop, 7 clock stretch |
| 0 | 0–4 | a received byte from that lane |
| 0 | 5 | USB bus-reset notice |
| 0 | 6 | window verdict: bit 7 = 1 EARLY, 0 LATE; bits 2:0 = the lane |
| 0 | 7 | a program readback byte |

**4. Send data.** In run mode, a transmitting lane draws bytes from a TX queue. The
host pushes each byte as two nibbles on `ui[4:1]`, high nibble first, each with a
`PUSH` pulse on `ui[6]`, with the queue tag on `{ui[5], ui[0]}`.

A first check needs only a logic analyser: load `test/corpus_spim.hex` and watch the
SPI-master frames on `uo[1:3]`, or load `corpus_all5.hex` and watch all five lanes at
once. The full host contract (load timing, the TX feed rate, SPI-target timing and
the SNIFF record layout) is in `docs/HOST_INTERFACE.md` in the repository.

## External hardware

- A **host** to load programs and read the serial view: the demo board's <!--claim:host.demo_mcu-->RP2350B<!--/claim-->, or any
  microcontroller or FPGA that can drive `ui[7:0]` and `uio[7:0]` and sample `uo[6:4]`.
- **Pull-up resistors** (typically 4.7 kΩ to 3.3 V) on the open-drain lines `uio[1]`
  (SCL) and `uio[2]` (SDA), as any I²C bus needs. Without them a released line floats
  instead of reading high.
- The **peer devices** for whichever protocol is loaded (an I²C or SPI memory, a UART,
  a USB host), connected through Pmods.
- A **logic analyser**, the easiest way to watch the protocol pins.
