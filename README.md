![](../../workflows/gds/badge.svg) ![](../../workflows/docs/badge.svg) ![](../../workflows/test/badge.svg) ![](../../workflows/fpga/badge.svg)

# Protocol Emulator

**One programmable engine that speaks UART, SPI, I²C, 1-Wire and USB low-speed,
and is programmed for JTAG, SWD, MDIO, SMBus, IRIG-B, DMX512, 10BASE-T and more —
with its worst-case timing analysed, not asserted.**

An entry to the Jane Street ASIC competition, for the Tiny Tapeout `sg13cmos5l`
shuttle (IHP 130 nm). A program loaded over the host pins decides which protocol
the silicon speaks, so it can speak one nobody had written down at tape-out, as
long as it fits the instruction set and the timing envelope.

Fourteen protocols, most of them ones the chip was not designed around, are
written as programs for the v2 chip and checked in simulation, each by a decoder
or peer that is not part of the chip's own toolchain: JTAG, SWD, PS/2, MDIO, SPI NOR flash, SPI in all four
modes, I²C at 100 kHz with a read, SMBus / PMBus with PEC, IRIG-B with 1PPS,
DMX512, I²S, NEC IR, Manchester and 10BASE-T transmit
([the table](#fourteen-protocols-as-programs-track-0), with each one's limit).

Five protocol lanes share one engine under non-preemptive EDF. Their response
times are bounded, the bound is cross-checked against an independent
real-time-analysis library, and the RTL is held to it by a test suite in which
every check has been shown to fail on a deliberately broken design.

## Contents

- [Status](#status)
- [How it works](#how-it-works)
- [What v2 adds](#what-v2-adds)
- [Timing](#timing)
- [How it is verified](#how-it-is-verified)
- [On real hardware](#on-real-hardware)
- [Reproduce it](#reproduce-it)
- [Repository map](#repository-map)
- [Open items](#open-items)

## Status

Pre-submission, for the March 2027 `sg13cmos5l` shuttle. v2 is locked: the
tag `v2-lock` (ff9fb2f) is the design of record and has passed its harden of
record; `v2-lock.1` (a62a22c) is the same design on the competition's current
toolchain, and its harden passed too. **v2.1 is locked as well:** the tag
`v2.1-lock` (2a1e61a, 2026-12-13) adds one feature behind a switch, with its
harden of record passed and a complete GitHub run of the suite green on the
tagged commit ([below](#v21--the-reach)). **v2.2 is the latest lock:** the tag
`v2.2-lock` (3206826, 2026-12-16) is v2.1 plus V21-9, the width class's band
without its tolerance term and with two gap tests. It hardened clean on the
competition's toolchain (run 49537013293 on 63004a9: precheck and gate-level test
pass, 0 timing violations; nothing under `src/`, `info.yaml` or the harden
workflow changed after it) and the full suite is green on the tagged commit (run
49933070951, 12 / 12 jobs). **The locked v2.2 chip has run against real parts on
the FPGA prototype** ([below](#the-locked-v22-chip-on-the-bench)): CAN with ACK,
RS-485, PMBus, IR, WS2812 both ways, UART, SPI and more. Nothing has been taped
out.

| | v1 — tagged `v1-lock` | v2 — tagged `v2-lock` |
|---|---|---|
| **Die** | 6×4 tiles, 50 MHz | 8×4 tiles, 60 MHz |
| **Program store** | flops | IHP SRAM macro (256 × 32) |
| **Instruction set** | 8 opcodes | 20 opcodes, 32-bit action word |
| **Protocols** | UART, SPI master + target, I²C, 1-Wire | + USB low-speed device reflexes, + CAN-compatible receive with ACK, + clock-recovered NRZ receive, + protocol inference (PIT), + a programmable CRC unit; + 14 protocols as programs, simulated (Track 0) |
| **Timing** | **closed**: harden of record, slow-corner setup +2.676 ns, hold +0.105 ns, 0 violations at every corner; precheck and gate-level cocotb green | **closed at 60 MHz**: harden of record on the locked RTL (GitHub `harden.yml` run 48554562883, ff9fb2f, Tiny Tapeout's ttihp27a tooling): 57.97 % utilisation, global-route usage 56.57 %, detailed route 36,807 → 0 violations, antenna 0, worst setup +3.54 ns, worst hold +0.066 ns; precheck and gate-level test pass. Two flow settings were changed to get there, neither touching the design: the post-route hold report can no longer stop its step, and the IR-drop report is off, because this tooling's power analysis rejects stripes that cross the SRAM macro's obstruction band. The GDS was checked: there is no metal in that band and no short |
| **Verification** | every gate green at the tag | the same suite, grown to 162 gates, every pre-push gate green at the tag; the coverage re-sweep, the `EN_CRC=0` equivalence proof and the six CI-only gates run locally on the CRC RTL. A complete GitHub run of the whole suite has since passed on `v2.1-lock`, which is v2 plus one switch-guarded feature (run 49116217810, 12 of 12 jobs); on the `v2-lock` commit itself it was never completed (two were cancelled, and later runs dispatched only the parts that changed) |

**v2, by how far each piece is verified.** The evidence behind every line is in
[`docs/V2_STATUS.md`](docs/V2_STATUS.md).

1. **Built and verified:** the Protocol Inference Tile, from capture through
   CRC recovery, the clocked-bus path included; the two-chip round trip, 16 / 16;
   the spec emitter; the SRAM program store; clock-domain crossing, proved; the
   Lean scheduler proofs, now including the buffered fetch engine and the
   FALLTHROUGH path on the RTL's own placement (K6, with each `ARM`'s latches); the v2
   instruction set; the per-lane slot buffer and the FALLTHROUGH `ARM`, with
   the scheduler contracts checked on every simulation; inter-lane event
   flags; the symbol generator; `DRIVE_SAMPLE`; the window counter, with
   its EARLY / LATE notice to the host; the programmable CRC unit; the audit
   of every timer on the chip, each driven past its bound; the full chip at
   60 MHz, through its harden of record.
2. **Built and simulated, hardware pending:** USB low-speed device reflexes,
   never yet run against a real host; clock recovery on lanes 1–4, bit-exact
   in simulation at ±5 % clock offset; the Track 0 protocols not yet on the
   bench. CAN-compatible receive with ACK and RS-485 have now run on real buses
   with the locked chip ([below](#the-locked-v22-chip-on-the-bench)).
3. **Locked, with work still owed:** the RTL is locked at `v2-lock`. Done
   locally on the CRC RTL: the coverage re-sweep, a formal proof that the chip
   is unchanged with the CRC unit switched off, and the six CI-only simulation
   gates. A complete GitHub run of the suite has passed on `v2.1-lock` (v2
   plus one switch-guarded feature); on the `v2-lock` commit itself it is still
   owed.
   In progress: the cycle-by-cycle replay of the RTL against the Lean engine
   model (36 of 36 RTL traces match on every field); the poset language beyond
   `within` / `else`; the host-side validator; the USB keyboard demo. What is
   left, with owners and state, is in the project's plan and to-do list,
   [`docs/V2_PLAN.md`](docs/V2_PLAN.md).

v1 stays locked as the fallback for v1, and v2 stays locked as the fallback
for v2.1. A fix to a locked version gets a new tag (`v2-lock.1`); a tag is never
moved.

### v2.1 — the reach

v2.1 is v2 plus a **pulse-width class** for the Protocol Inference Tile,
behind the build switch `EN_PITW`. With the switch off, the chip is v2.
**Locked 2026-12-13: tag `v2.1-lock` on 2a1e61a.**

- **The prescaler.** The PIT's capture can now count in ticks of 2^s cycles,
  where s is 0 to 15 and is set by the host in byte 2 of the SNIFF image, so slow buses
  (servo frames, IR remotes) fit in its counters. The tick is written into the
  results, and the spec emitter writes times in cycles (`tick N cycles;`).
- **The width class.** Some wires look like a constant level, or like
  nothing in particular, to v2's classifier, and are really time-encoded: the
  information is in how long each pulse lasts. v2.1 recognises two kinds:
  - **pulse width:** two pulse lengths standing for 0 and 1 (DShot, NEC IR,
    WS2812 LED data). The PIT finds the two lengths, each one's mean, and how
    many pulses fit neither. Since V21-9 (after `v2.1-lock`)
    the two lengths must form two separate groups, the gap between them at
    least each group's own spread, so WS2812 with up to ±100 ns of jitter
    reads as pulse width. Exactly timed WS2812 (400 / 800 ns highs) is
    Manchester to v2's classifier and keeps that class.
  - **pulse value:** one pulse per frame whose length is the value (RC servo,
    PWM). The PIT finds the shortest and longest pulse and the frame period.
    An even spread of widths stays pulse value: it is one group, not two.

  Each bus needs the right prescale s; the rule, bus by bus, is in
  [`docs/HOST_INTERFACE.md`](docs/HOST_INTERFACE.md#choosing-the-prescale-for-a-time-encoded-bus-v21-9).

  The record is class 6 ([`docs/HOST_INTERFACE.md`](docs/HOST_INTERFACE.md)),
  and the emitter writes it as `PULSE_WIDTH` or `PULSE_VALUE`.
- **Evidence.** The capture with prescale, bit for bit against a golden
  encoder (`run_pit_capture`, planted faults including prescales outside
  0..15); the width class against a golden model (`run_pit_s12`): DShot,
  NEC and WS2812 with ±100 ns of jitter must come out as pulse width; servo,
  an even spread of pulse widths and a value stream read from its other
  level must come out as pulse value; a three-length signal and exactly
  timed WS2812 must stay out; and every v2 case keeps its v2 result except
  two reviewed ones; 8 planted faults, every one caught; the emitter on prescaled and width
  records, both directions (`run_pit_emit`). **A formal proof that the chip
  with `EN_PITW=0` is v2:** a chip-wide split equivalence for everything
  outside the width class's stage, and, for that stage, a k-induction proof
  that every register it shares with v2 is equal every cycle and the width
  class stays at 0 (two planted faults, each caught). The coverage sweep
  covers or classifies every new point. **All of it is green in a complete
  GitHub run of the suite on the tagged commit** (run 49116217810, 12 of 12
  jobs).
- **Harden of record: passed.** GitHub run 49030728435 (85d7738, the tagged
  design): utilisation 59.73 / 60.88 / 60.89 % at the three placement gates
  (limit 61 %; v2 is 57.97 %), global-route usage 62.65 % (limit 67 %),
  detailed route 44,071 → 0 violations, worst setup +2.93 ns and worst hold
  +0.062 ns over the three corners at 60 MHz; precheck and gate-level test
  pass. It is built on the competition's current toolchain with one synthesis
  setting changed to step around a toolchain bug, reported upstream with a
  reproduction ([`docs/V2_STATUS.md`](docs/V2_STATUS.md), section 4).

---

## How it works

A program is a table: five **lane headers**, then **action words**. The engine
picks the lane whose deadline is earliest, fetches its next action, and drives
the pins.

```
          ui_in   prog · wr/push · ptr · tx nibble  (synchronised, strobe-qualified)
             │
   ┌─────────▼──────────┐      ┌──────────────────────────────┐
   │  loader (pointer)  │─────▶│  pe_store — IHP SRAM macro   │  512 B program
   └────────────────────┘      │  + USB response buffer       │  (of 1 KB)
                               └──────────────┬───────────────┘
                                              │ one shared fetch port
   ┌──────────────────────────────────────────▼───────────────────┐
   │  pe_engine                                                   │
   │   · non-preemptive EDF scheduler over 5 lanes                │
   │   · double-buffered action prefetch (head + spare per lane)  │
   │   · edge capture: reactive release on a peer transition      │
   │   · branch / compare / loop, USB NRZI + unstuff + CRC16      │
   │   · per-pin drive class (push-pull / open-drain / tri-state) │
   └──────────────┬──────────────────────────────┬────────────────┘
                  │ uio[7:0]                     │ uo_out[3:0]
          inputs, open-drain,              push-pull protocol
          tri-state (must release)         outputs (always driven)
```

**The instruction set.** One 32-bit action word per instruction. An action
carries a pin, a level, a delay and a count; a lane header carries the lane's
pins, drive mode, bit spacing, scheduling deadline and program address.

| | opcodes |
|---|---|
| drive and sample | `LEVEL` `SHIFT` `SHIFTI` `SHIFTIN` `READBIT` `START` `STOP` · `DRIVE_SAMPLE` (drive one pin, sample another, one action) |
| time | `ARM` (wait for an edge, with timeout; FALLTHROUGH: on timeout, go on instead of halting; windowed: judge the edge against a `WIN` window) · `REARM` (periodic release) · `WIN` (open a per-lane early / late window) |
| decide | `BRANCH_BIT` · `CMP_BRANCH` (byte vs immediate, under a mask) · `LOOP` (per-lane counter) |
| coordinate | `POST` · `WAIT` (eight counted inter-lane event flags) · `OBSERVE` (read a flag's count without taking it) |
| generate | `SER` · `SYMDEF` (a shared symbol generator: hardware-timed line codes such as NRZI, Manchester, biphase) |
| check | `CRC` (one programmable CRC unit on one lane: any polynomial up to 32 bits, 8 / 16 / 32 bits wide, either direction, init and output inversion; it folds the lane's transmitted and received bytes, appends the CRC on transmit and checks it on receive, the verdict read as virtual pin 13) |

Two choices carry most of the weight:

- **`REARM` adds to the stored timestamp, never to "now".** The relative form
  drifts by the service time on every repeat — 15,260 cycles over a one-second
  delay — and the drift is invisible after a single repeat.
- **`ARM` is the reactive release.** `pin` names the pin to watch, `level` picks
  rise or fall, `delay` is the timeout. The deadline comparator the scheduler
  already has *is* the timeout, so no second comparator was needed.

**The toolchain.** `model/pe_proto.py` turns a protocol transaction — an I²C read
with its repeated START, an SPI frame, a 1-Wire exchange — into actions, and
`model/pe_asm.py` assembles them. What comes back is the image plus a verdict:
accepted, or rejected with the failing lane and inequality named, together with
the program's jitter and pyRTA's margins. "Reprogrammable within its timing" is
something a reader can run rather than take on trust.

**Two pin banks.** `uio` carries everything that must be able to stop driving:
inputs, open-drain lines, tri-state outputs. `uo_out` has no output enable, so
it carries push-pull only. An I²C line must release so the other side can pull
it low, and an SPI target's MISO must release so several targets can share it —
on `uo_out` either would fight the bus.

Pin map, load protocol, serial framing and readback:
[`docs/HOST_INTERFACE.md`](docs/HOST_INTERFACE.md).

---

## What v2 adds

**Decisions on chip.** `BRANCH_BIT`, `CMP_BRANCH` and `LOOP` let a lane react to
what it receives — an address, a PID, a status bit — without a round trip to the
host. A two-pin `ARM` releases when both of its lines sit at one level — USB's
SE0.

**Wait for an edge, else go on.** A FALLTHROUGH `ARM` waits for an edge within
a window and, if none comes, continues at its next action instead of halting
the lane; if the edge comes, the lane jumps one action further. Both next
actions are already on chip when the decision is made: each lane holds its
head, a spare and one buffered word, and a FALLTHROUGH `ARM` fetches its edge
word first. The scheduler's side of this is held to three contracts on every
simulation — the edge's own fetch never races the flush, an edge acts only
from the cycle after the arming, and an armed lane is never chosen before its
deadline — each with a planted defect that must turn it red (13 in
`test/run_ftflush.py`). The fetch engine with this buffer is modelled
cycle-exact in Lean, and its window and restart bounds are proved there. One
placement the buffer cannot serve — a FALLTHROUGH `ARM` at another's PC+1 or
PC+2 — is refused by the loader, and if a raw image bypasses the loader the
lane halts with CONFIG_ERR in hardware (`test/run_v2e2_backstop.py`).

**Early or late, told apart.** `WIN` opens a per-lane 10-bit window in
prescaled ticks (×1, ×16, ×256 or ×4096 of one shared free-running
prescaler). A windowed `ARM` judges its edge against it: below the lower bound
is EARLY, at or after the upper bound is LATE, and either takes the `ARM`'s
timeout path. Each bound is rounded outward by one tick, so a reported
violation is certain and an arrival in that one-tick band is not flagged. The
host receives a notice naming the side and the lane for every window that
fires, with no new status bit ([`docs/HOST_INTERFACE.md`](docs/HOST_INTERFACE.md),
kind 6). An edge that lands before the windowed `ARM` is armed is not missed:
`WIN` snapshots the measured pin, and if the pin has moved to the `ARM`'s level
by the time it arms, the window reads EARLY on its first armed cycle. A pulse
that leaves and returns inside that interval is not seen. The loader accepts
`WIN` directly before the windowed `ARM`, or with one `LEVEL` (the start pin's
own edge) between them, so the window covers the whole interval. Gate:
`test/run_window.py`, with a planted fault that drops the check.

**Clock recovery.** On lanes 1–4 a self-timed `SHIFTIN` can be a recovered
receive: NRZ, re-anchored at every edge of its pin to the edge plus half a bit
— the USB lane's mechanism, generalised. In simulation it is bit-exact at 0,
±3 % and ±5 % clock offset (`test/run_recv.py`).

**CAN-compatible receive with ACK** on one lane: destuffing after five equal
bits, a stuff error on a sixth, CRC15, restart on SOF, and resynchronisation
on recessive-to-dominant edges only, limited by a jump width. The CRC and
stuff verdicts are readable as virtual pins, and the program drives the ACK
slot. It does not send error frames and keeps no error-confinement counters.
In simulation, 8 / 8 bytes at 0 and ±1.5 % clock offset (`test/run_can.py`);
not yet run on a real bus.

**Lanes that coordinate.** Eight counted event flags: `POST` adds one, `WAIT`
holds a lane until a count is available and takes it, `OBSERVE` reads the count
without taking it. The counts are 3-bit with no saturation logic, so the
assembler proves that no flag can ever run 8 ahead — over every path of every
posting lane's control flow — or refuses the program, naming the flag.

**A symbol generator.** One shared generator, owned by one lane, turns a byte
into line-coded edges — NRZI, differential Manchester, biphase — with a
hardware counter timing every edge, so no edge carries the scheduler's
dispatch jitter. One `SER` dispatch per byte; `SYMDEF` configures the code.

**Full duplex in one action.** `DRIVE_SAMPLE` drives one pin and samples
another at the same instant — SPI or JTAG style — with no new state and no new
timed path.

**A CRC unit.** One programmable CRC unit, owned by one lane (`CRC`, opcode 15):
any polynomial up to 32 bits, 8, 16 or 32 bits wide, MSB-first or reflected,
init zeros or ones, output inverted or not. It folds every byte the lane
transmits or receives, one bit a cycle, so it costs no dispatch time. EMIT sends
the CRC as the lane's next transmitted bytes, on a `SHIFT` or on the symbol
generator's `SER`, in place of host bytes; CHECK compares the next received
bytes with it, and the verdict is virtual pin 13, for `BRANCH_BIT`. Bytes on the
owner lane must be at least 11 cycles apart; the loader refuses a program that
could break that, and a part-byte word wherever accumulation may be on, found by
a dataflow over every path of the lane. The gate, `test/run_crc.py`, judges every
width, direction, init and inversion on the wire against a golden model that is
itself checked on the published check values, with five planted faults; every v1
program runs identically with the unit built (`gate_v2_equiv`). With it, the
chip computes 10BASE-T's frame check sequence and SMBus's PEC itself
([`docs/CRC_DESIGN.md`](docs/CRC_DESIGN.md); 9619d27 to b5b5c7d, 634e268).

**USB low-speed device reflexes** on one lane: NRZI receive, bit unstuffing and
re-anchoring on edges, CRC16 checked on chip and exposed as a virtual pin, a
response buffer in the SRAM's spare half, bus reset, device address and token
check. The host microcontroller builds the packets; the chip meets the
turnaround. After the device sends DATA, its wait for the host's handshake is
windowed: if no handshake comes, the wait times out back to the token wait, so
the host's next token is answered rather than swallowed (`test/run_usbaddr.py`,
19 scenarios including a missing and a late ACK). Enumerating as a keyboard on a laptop is the goal and is not yet
done.

**PIT — the Protocol Inference Tile.** Point it at an unknown bus and it records
the edges, classifies each wire (clock, synchronous data, framing, I²C bus,
ambiguous), measures period and phase, decodes asynchronous frames and recovers
the CRC polynomial with its init and xorout — on chip, written to the store.
The CRC solver is checked bit for bit against a frozen golden model on 3,696
sets. A round trip — sniff, emit a spec, assemble, emulate, sniff again — runs
in simulation.

**The SRAM store.** The program lives in the IHP `RM_IHPSG13_1P_256x32` macro,
powered the way Tiny Tapeout's SRAM example does it. No raw input pin reaches
the macro's inputs: a gate proves every one of its 76 input bits is driven only
through registers.

**Clock-domain crossing, proved.** Every host input is synchronised. The data
nibble is not — it is sampled only on the synchronised write edge — and a
yosys induction proof shows no flop changes on a raw qualified pin unless that
edge is up: 11,640 of 11,641 flop bits proven, the one remaining being the
declared synchroniser.

### Fourteen protocols as programs (Track 0)

The point of a programmable engine is the protocols it was not built around.
Each of these is a program image for the v2 chip, built from source by the
toolchain, run in simulation at 60 MHz against a peer model and judged by a
decoder from outside the toolchain — sigrok where it has one. Each gate
(`test/run_<name>.py`) contains a case that proves its judge is looking (a bad
parity, a corrupted CRC, an address nobody answers) and planted faults that
must turn it red. Twelve run on the RTL with nothing added for them; 10BASE-T
and SMBus use the CRC unit. None has run on hardware yet. Gates, judges and
measurements in detail: [`docs/TRACK0_PLAN.md`](docs/TRACK0_PLAN.md).

| protocol | how it is built | outside judge | limit |
|---|---|---|---|
| JTAG IDCODE (`run_jtag`) | TAP walk and 32 TDO bits on the self-clocked shifter, 11 words, TCK 1 MHz | sigrok `jtag`, TAP peer | TCK ≤ 1.5 MHz (every delay ≥ 20 cycles) |
| SWD DPIDR (`run_swd`) | SWCLK driven by `LEVEL` words, SWDIO sampled with the clock low, the turnaround by releasing the pin; 29 words | sigrok `swd`, SW-DP peer | SWCLK 488 kHz: sampling with the clock low avoids racing a target that changes data on the rising edge |
| PS/2, device to host (`run_ps2`) | the chip as host: an `ARM` on each clock fall, then a sample of DATA; 23 words | sigrok `ps2`, keyboard peer; a bad-parity frame flagged | none at PS/2 rates (run at 12.5 kHz) |
| MDIO clause 22 (`run_mdio`) | built as SWD: write a register, read it back, read the PHY ID; 33 words | sigrok `mdio`, PHY peer | MDC 488 kHz (802.3 sets only a 2.5 MHz maximum) |
| SPI NOR flash JEDEC ID (`run_spiflash`) | CS, 9Fh, three bytes in; 8 words, SCK 1 MHz | sigrok `spi` + `spiflash`, flash peer | SCK ≤ 1.5 MHz |
| SPI modes 0–3 (`run_spimodes`) | one program per clock phase, clock inversion for modes 1 and 2 | sigrok `spi` at each mode; at the wrong phase it must not find the ID | SCK ≤ 1.5 MHz |
| I²C 100 kHz read (`run_i2cread`) | pointer write, repeated START, two bytes, STOP; plain and with a 50 µs clock stretch | sigrok `i2c`, 24C02-style target; the UM10204 standard-mode minima measured off the bus, all met | 98.8 kHz measured |
| SMBus / PMBus with PEC (`run_smbus`) | WRITE WORD with its PEC emitted by the CRC unit; READ WORD with its PEC checked on chip and branched on | sigrok `i2c`, an independent CRC-8, SMBus device peer; a corrupted PEC caught on chip | standard mode, 100 kHz |
| IRIG-B (B00x) + 1PPS (`run_irig`) | a 1 ms unit engine fed two bits a millisecond by the host; one `ARM` on an external PPS aligns it | the gate's own frame reader (sigrok has no IRIG decoder); pulse widths by sigrok `pwm` | timed by the chip's clock; locks once to an external PPS and cannot re-lock every second (one loop counter per lane); 1PPS 20 cycles (333 ns) after IRIG |
| DMX512 (`run_dmx`) | break, mark-after-break, 513 slots at 250 kbaud by self-timed `SHIFT` in three `LOOP`s, 20 words, host-fed | sigrok `dmx512`, a wire reader | needs a tight EDF deadline on its lane: every edge within 2 cycles of its grid (E1.11 allows 4.8); a loose deadline puts start bits 12 cycles late |
| I²S, low rate (`run_i2s`) | BCLK and SD from the symbol generator, WS by `LEVEL`; 16 words, 8.01 kHz stereo | sigrok `i2s`, receiver peer | on the generator path BCLK ≥ 238 kHz (bit ≤ 252 cycles) |
| NEC IR (`run_nec`) | a host-fed 562.5 µs unit engine (baseband) and a 38 kHz carrier from one `SHIFT` every 790 cycles | sigrok `ir_nec` (baseband) | carrier 37.97 kHz (2 × 790 cycles); bursts quantised to 13.2 µs |
| Manchester TX (`run_manch`) | the symbol generator's 802.3 Manchester path at 10 Mb/s and 1 Mb/s | an independent edge-interval decoder, sigrok `ook` | bit time 2–252 cycles on the generator |
| 10BASE-T TX (`run_10baset`) | normal link pulses and a 64-byte frame on the generator's Manchester path; the CRC-32 frame check sequence emitted on chip | an independent decoder and `zlib.crc32` | transmit only; the host must feed one byte every 800 ns (48 cycles), and a late byte ends the frame |

One finding came out of this work. The usual I²C repeated START (release SDA,
release SCL, START) does not wait for a target that holds SCL low after its ACK:
START lands with SCL still low, and the target reads it as data. The toolchain's
repeated START now waits for both lines to be high first, by default (4b6132a,
4025e71), with a planted fault that removes the wait.

---

## Timing

The five lanes are derived from the protocols, not chosen:

| lane | `T` | `C` | `n` | `t` | `J` | `D_tol` |
|---|---|---|---|---|---|---|
| UART-tx 115200 | 434 | 3 | 1 | 434 | 1 | 216 |
| SPI-master 1 MHz | 25 | 3 | 1 | 25 | 1 | 23 |
| I²C Fast-mode 397 kHz formula, 393.7 kHz sim, 370.4 kHz board | 45 | 3 | 1 | 45 | 2 | 15 |
| UART-rx 115200 | 4210 | 3 | 10 | 421 | 1 | 213 |
| SPI-target: MISO 1 MHz; MOSI capture 500 kHz | 400 | 3 | 8 | 50 | 1 | 17 |

Cycles at **50 MHz**: period `T`, service time `C` (measured), release jitter
`J`, tolerated response `D_tol`. `n` and `t` describe the bursty lanes — UART-rx
is 10 bits spaced 421 apart, SPI-target 8 bits spaced 50 — because a periodic
model using the outer period alone would understate the burst.

**The scheduler.** Non-preemptive EDF with a deadline-limited interference
bound. Jitter enters through inflated arrival counts `⌈(t + J_j)/T_j⌉` for every
interfering lane, and `J` is derived from the program rather than assumed.

```
r = {16, 12, 7, 15, 9}      min margin 11      bar ≥ 4
```

| | ours | pyRTA | bar |
|---|---|---|---|
| shipped `J = 1` | 9 | **11** — the published bound | PASS both |

The published bound is pyRTA's. Our own analysis is a cross-check that may only
be *more* pessimistic — and a gate fails if it is ever smaller. Removing a lane
can only help non-preemptive EDF, so the five-lane numbers bound every subset;
that argument is checked rather than trusted: 24 of 31 pin-feasible subsets, 54
(lane, subset) pairs, 0 disagreements with pyRTA.

**Refill spacing.** `d_min ≥ D* = 20 → J = 1`: a lane whose actions are at least
20 cycles apart never waits on the shared fetch port. This is carried as a
measured claim, not as a theorem about the shipped engine (the written proof's
status is in [`docs/J_LANE_PROOF.md`](docs/J_LANE_PROOF.md)). What Lean proves
([`lean/JLane/README.md`](lean/JLane/README.md)):
- On a model of the engine's earlier dispatcher, `dstar` gives D* = 20 *given*
  the response bound (R ≤ 14) as a hypothesis, and `dstar39` needs no outside
  hypothesis at d ≥ 39.
- The shipped dispatcher only picks a lane whose next word is already fetched,
  so it cannot stall by construction (`stall_free_bprime`).
- On the engine's model of record, per program rather than per spacing: for a
  program the lane certificate accepts (prefetch slot 2 off), a waiting lane's next word is fetched
  by its release plus the certificate's lateness for that word, and every
  writeback lands within the certificate's bound (`head_rel_K6_t`,
  `wb_closeA_D_rel_t`, and their USB versions).

Zero refill stalls measured at d = 20–60 on v1. On v2 the sweep reads
zero at every point from d = 20 to 60, but its below-D* control reads zero too,
so the v2 zeros are not yet counted as a measurement.

**Why one shared engine, not a barrel.** A barrel gives each lane a fixed time
slice: isolation comes free, but every idle slot is wasted and the slice sets
every lane's resolution. Here a lane costs a header, not a hardware context, and
what sharing costs is bounded — the response times above — rather than designed
away.

### The clock

Programs are written in real time — a rate, or a minimum in nanoseconds — and
the toolchain converts them to cycles for each target, with a 5% guard band on
every minimum. The clock is written once per target: `info.yaml` (the chip,
60 MHz) and `fpga/board.yaml` (the FPGA board, 50 MHz), and a gate holds every
other copy to those two.

- **The formal analysis holds at 50 MHz**, the clock it was derived at. Its
  re-certification at 60 MHz, including USB's data-dependent receive length, is
  an open item.
- **60 MHz is verified in simulation and by the assembler's per-target checks.**
  The shipped I²C, SPI and UART programs are built for both clocks and their wire
  timing must match in nanoseconds.

**Rates, with their conditions.** I²C has three numbers: 397 kHz from the
formula, 393.7 kHz in simulation (ideal edges), 370.4 kHz on the FPGA prototype
with ~3.2 kΩ pull-ups — the chip waits for each real rise of SCL, so the rate
depends on the bus by design.

**UART receive.** `pe_asm` certifies the UART-rx program down to 232
cycles per bit, which is up to about 258.6 kbaud at the 60 MHz design clock.
The simulation bench verifies it at that limit across a ±3% baud-error sweep,
and the FPGA prototype received every byte at ±2.5%. The timing analysis admits
peers only inside that verified ±3%. At 115,200 baud: 521 cycles per
bit, with a 0.032% rate error. 230,400 baud would need 260 cycles per bit,
which is inside the certified range at 60 MHz (at 50 MHz it needed 217,
outside it); no bench or board run has exercised 230,400 baud yet.

---

## How it is verified

The method matters more than the pass count, so here is the method.

**Two independent simulators, cycle-exact at the pins.** Icarus and Verilator
run the same RTL on the same stimulus and must produce byte-identical traces of
every port, every cycle. This found two testbench races that neither simulator
could see alone, and a seed sweep that had silently been testing nothing.

**Every check is tested by breaking the design.** Each check has a deliberate
defect that must turn it red, and the kill is confirmed by the failure
*message*, not just the exit code. Drive an open-drain clock high instead of
releasing it, and the bus check reports 2,680 cycles of a hard-driven high where
the clean design has none.

**Every check is also stubbed.** A meta-test replaces each gate's check with one
that always passes and requires the gate to go red anyway — so a must-fire that
no longer exercises the real check is caught.

**Independent tools carry real weight, and that is checked too.** pyRTA,
TChecker, IMITATOR and sigrok each decide a verdict somewhere; removing each one
must turn its gate red, so no verdict quietly falls back to our own arithmetic.

**Property proofs, not only equivalence.** A Lean model of the engine, which
follows the RTL's own slot placement, proves per-lane response bounds: for a
program the lane certificate accepts (prefetch slot 2 off), every live lane's writeback lands within
the certificate's bound, on ordinary and USB programs (`wb_closeA_D_rel_t`,
`wb_closeA_D_usb_t`). The proofs rest only on Lean's standard axioms, and CI
checks each published theorem's exact list of premises. Every scheduler
premise is shown satisfiable by a concrete scheduler
(`SchedSat.sched_contract_sat`). Every hardware premise is a named RTL contract,
each with a planted-fault check in simulation or marked owed
(`model/rtl_contracts.py`), and the certificate's numbers are checked against
the theorems' numeric premises on all 80 window-certified images in the corpus
(`gate_lane_cert` check 13r). The per-cycle Python model the Lean step mirrors is replayed against
the RTL on every push; the Lean replay of RTL traces (LN1) runs on request.
What is proved, what it rests on and what is open:
[`lean/JLane/README.md`](lean/JLane/README.md).

**Checks on the netlist that ships.** Some properties only exist after
synthesis. The tool flow's own synthesis — not a generic one — is run in CI to
confirm that registers duplicated for timing survive as separate copies, with
the duplication removed as the must-fire.

| | |
|---|---|
| `ci/run_gates.sh` — CI on the integration branches, 11 parallel shards | **162 gates** |
| `.githooks/pre-push` — before anything leaves the machine | **75** of them, locally; a red gate refuses the push |
| `model/gate_mutant_kills.py` — injected defects | **226** planted; **220** with a named killer; **6** declared survivors, each with the reason no check should see it |
| `model/gate_meta.py` — every check stubbed to pass | the gate must still go red |
| `model/gate_formal_miters.py` — SymbiYosys | **2** equivalence proofs; **4** mutants refuted |
| `model/gate_cdc_qual.py` — yosys induction | no flop changes on a raw pin outside its strobe |
| `test/run_pit_gcd.py` — PIT CRC solver vs golden | 3,696 sets bit-exact (nightly); a fixed 214-set subset every push |

### Things found this way

- **Program byte 0 could not be read back.** The read pointer advanced in the
  same cycle the read was requested — and byte 0 is the header that decides
  which physical pin lane 0 drives.
- **An open-drain clock was driven push-pull.** An I²C peer stretching the clock
  would have met a short circuit, not a stretch.
- **75 of the SRAM's 76 input bits had a raw path from an input pin.** A raw
  pin on a macro's input is metastability inside a black box no property can
  see into; the write strobe and data are now registered, and a gate holds it.
- **A timing fix that only the real synthesis could undo.** Duplicated selects
  stayed separate in every generic synthesis we ran and merged back in the
  tool flow's own. Hence the check on the netlist that ships.
- **A test bench that corrupted the program it loaded.** The round-trip
  bench's I²C target ran from reset, so during the image load it read the
  load's own data as SCL / SDA and pulled bits of three program bytes low; the
  emulator then ran a different program. The target now waits until the
  emulator runs, the bench compares the loaded store with the image, and a
  planted fault restores the old wiring (4025e71).

---

## On real hardware

The v1 RTL runs on an Artix-7 FPGA prototype (Puzhi PA100T-EDU), talking to real
parts on a breadboard:

| protocol | part | what was shown |
|---|---|---|
| UART-rx 115,200 baud | USB-UART adapter | every byte received at nominal and ±2.5% baud |
| I²C Fast-mode | MB85RC256V FRAM | write, read back, data kept across a power-off; 370.4 kHz measured |
| 1-Wire | DS18B20 temperature probe | ROM, Convert T and scratchpad read; CRCs valid; every slot inside the datasheet windows |

The I²C and 1-Wire runs are **recorded bench witnesses**: a logic analyser
captured the wire, the decode and timings live in `fpga/witness/`, and CI
re-checks that record on every push — bytes against the program, the part's
answers, the timing windows, and the SHA-256 of the program that ran. The UART
run (2026-10-12) was measured but its raw output was not kept, so it is a dated
account rather than evidence CI can re-check.

### v2 on the bench switchboard

The v2 RTL runs on the same board through a **switchboard**: one bitstream holds
the chip and a small glue design (`fpga/rtl/pe_bench_core.v`) that routes any of
the chip's pins to any of eight board pins, as input, push-pull or open drain,
and replays a recorded host schedule into the chip. Changing protocol means
loading a new routing table and schedule over the UART, not rebuilding the FPGA.
Every program runs first in simulation through the same glue
(`fpga/sim/run_bench_core.py`), then on the board against the real part.

| test | part | result on the board |
|---|---|---|
| SPI flash: JEDEC ID | Winbond W25Q128JV | EF 40 18, 21/21 runs |
| SPI flash: erase, program, SFDP, read back | Winbond W25Q128JV | 4 fresh random bytes read back exactly, 21/21 |
| SPI FRAM: RDID, write, read back | Fujitsu MB85RS64V | ID 04 7F 03 02, fresh bytes read back, 21/21 |
| I²C FRAM: write, read back | Fujitsu MB85RC256V | 21/21 with 4.7 kΩ pull-ups; 97.4 kHz, every I²C timing in spec on the logic analyser |
| 1-Wire temperature | Maxim DS18B20 | ROM and scratchpad CRCs valid, 21/21; a warm-up / cool-down series (24.6 → 33.9 °C in a palm, 31.9 → 23.4 °C released, 190/190 runs) |
| MDIO (Ethernet PHY management) | Microchip LAN8720A | PHY ID 0007 / C0F1, register write and read back, 21/21 |
| I²S audio | TI PCM5102A | 864 samples judged on the logic analyser at 48 kHz; the 1 kHz tone heard on a headset for a 30 s loop |
| 10BASE-T Ethernet: frame on the pins | (logic analyser) | frame decoded, FCS good, link-test pulses |

Every run writes a record (`fpga/bench/switchboard/records/`) that names the
commit, the RTL tree, the bitstream's SHA-256 and its programming log, and keeps
the failures too. For example, the I²C FRAM failed three times on the breakout's
own 10 kΩ pull-ups before the 4.7 kΩ runs, and the logic-analyser captures that
explain why are kept next to them. The test plan and its status table are in
[`docs/HW_VALIDATION_PLAN.md`](docs/HW_VALIDATION_PLAN.md); the wiring for each
test is in [`docs/HW_BENCH.md`](docs/HW_BENCH.md).

The table above is **pre-lock runs on the v2 RTL**. The locked chip's own runs follow.

### The locked v2.2 chip on the bench

The same switchboard, rebuilt from the **locked `v2.2-lock` source** (bitstream
HW-SB5: nothing under `src/` differs from the tag). Every run below is the locked
chip against a real part, judged twice: by the chip's own record over the UART,
and by a logic-analyser capture of the wire checked by an independent judge
(`fpga/host/capture_judge.py`). Where a judge rule was found wrong, it was fixed
with tests that must fail, and the old verdict stays in the record's history.

| test | real part | result on the locked chip |
|---|---|---|
| **The full loop on one wire** (WS2812) | Pico 2 as the source, an 8-LED SK6812 stick | the chip **sniffs** the LED wire, the host derives the protocol's timing from the chip's bytes alone, builds a program, and the chip **speaks** it: its frame equals the source's bit for bit on the analyser; a 20 s light show, 313 / 313 steps in order |
| WS2812 drive | SK6812 stick | 8 pixels lit in order; highs 316–318 / 616 ns on the analyser |
| WS2812 sniff of a real LED's own output | the stick's DOUT, re-timed by the LED | classified as pulse width: 262.5 / 700 ns, 0 misses |
| Pulse-width inference (the v2.1 / V21-9 class) | loopback and Pico frames: WS2812, DShot150 / 300 / 600, SENT | 4 / 4, 8 / 8, 11 / 11 and 6 / 6 configurations pass; each loopback record byte-equal to the simulation's, the Pico runs inside their timing tolerance |
| CAN receive with ACK, 500 kbit/s | 2 × SN65HVD230, a CANable 2.0, a Pico 2 as a second node | the ACK in the ACK slot (2.0 µs, on the wire); frames with a bad CRC or a stuff error **refused** (0 ACKs); ±1.5 % bit rate still received and ACKed |
| RS-485 with driver enable | 2 × MAX3485 | 12 / 12 frames back through the second transceiver; the enable leads the start bit and is released at the stop bit's end, matching the RTL to the cycle |
| PMBus with PEC | TI INA233EVM | calibration written and read back, TI_MFR_ID 5449h; every PEC checked on chip; every transaction closed by a STOP |
| NEC IR receive, fault run | TSOP38238 + a Pico 2 as the remote | malformed repeat codes flagged by the chip |
| UART receive, two modes | Pico 2 | every frame at 0 / ±3 % baud (±5 % with clock recovery), 0 errors; injected bad stop bits and BREAKs flagged |
| SPI target | Pico 2 as master, 500 kHz | bytes right both ways; over-speed and a chip-select glitch fail as designed |
| Event window | Pico 2 as peer | edges just inside / outside each bound judged early / hit / late, within 3 cycles of the simulation's edges |
| Board clock | Pico 2 + logic analyser | the 60 MHz clock within a few ppm |

Every run's record and capture is in `fpga/bench/switchboard/records/` and
`fpga/bench/switchboard/captures/`, failures included; the status of each test is
in [`docs/HW_VALIDATION_PLAN.md`](docs/HW_VALIDATION_PLAN.md) and its wiring in
[`docs/HW_BENCH.md`](docs/HW_BENCH.md). **Next on the bench:** DShot into a real
ESC (sniffed and driven), servo PWM, a DMX512 stage light, USB, 10BASE-T into a PC,
a SENT sensor, and the pre-lock tests above repeated on the lock.

---

## Reproduce it

Everything that gates a push, in one command:

```bash
bash ci/run_gates.sh                 # or one shard: --shard fast
```

By area:

```bash
python test/corpus.py && python test/gate_corpus_trace.py   # two simulators, cycle-exact
python test/run_local.py                                     # cocotb at the pins
python model/gate_formal_miters.py                           # SymbiYosys equivalence
PYRTA_SRC=/path/to/pyrta/src python model/a2/run_a2.py      # the timing analysis
```

Tools: Icarus Verilog, Verilator 5.053 (pinned), Yosys, SymbiYosys, Python 3.11;
CI pins the OSS CAD Suite by date. The harden uses Tiny Tapeout's flow at
LibreLane 3.1.0rc1 (release ttihp27a as re-cut 12-08, action commit 715292c)
and runs only at deliberate checkpoints. On that release v2.1's synthesis needs
one workaround, a yosys 0.71 ABC abort mapped around with `SYNTH_ABC_NEW` and an
area-oriented ABC script (reasons in `src/config.json`; reported upstream as
TinyTapeout/tt-gds-action#54 and librelane/librelane#1099). v2 needs none.

## Repository map

```
src/        the chip: project.v (top, pins, host interface, PIT), pe_engine.v,
            pe_store.v, the IHP cell and SRAM bindings, the PDN script
test/       cocotb suite, Verilog benches, the two-simulator trace corpus, and
            behavioural peers (SPI and I²C FRAM, DS18B20) written from datasheets
model/      the timing model, the CI gates, the protocol front-end and assembler
model/a2/   the EDF analysis, jitter, and the pyRTA cross-check
formal/     SymbiYosys equivalence proofs
lean/       the Lean model of the engine and its proofs
fpga/       the Artix-7 prototype: board top, host scripts, recorded witnesses
ci/         the gate runner, its shard map and pass-token table
docs/       specifications, proofs and the decision record
```

The documents are indexed in [`docs/README.md`](docs/README.md).

## Open items

- **One complete GitHub run of the suite on the locked v2 RTL.** Every gate
  is green locally at the tag; the last two complete runs on GitHub were
  cancelled. The full list, with owners and state, is the project's plan and
  to-do list, [`docs/V2_PLAN.md`](docs/V2_PLAN.md).
- **v2.1:** its complete GitHub suite (running; the harden passed), and
  the `EN_PITW=0` equivalence proof repeated with the width class added.
- **Re-certify the timing analysis at 60 MHz**, including USB's data-dependent
  receive length.
- **USB enumeration end to end** — as a keyboard, on a laptop.
- **Bench runs of the v2 RTL** on the FPGA prototype; hardware runs of the SPI
  target (simulation-witnessed in all four modes today) and of the Track 0
  protocols (simulated only today).
- **The trace corpus at gate level.** The cocotb suite runs on the hardened
  netlist; the corpus bench is ports-only and can, but has not yet.

---

Nathan Humphrey · Apache-2.0
