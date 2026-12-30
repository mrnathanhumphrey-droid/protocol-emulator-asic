# Architecture

The chip is one programmable engine that drives and samples twelve protocol pins
with cycle-level timing. A program is a table in an SRAM macro: five lane
headers, then 32-bit action words. A non-preemptive EDF scheduler picks the lane
whose deadline is earliest, takes its next action from a prefetch slot, and
executes it. Everything a protocol needs beyond that (bit order, drive class,
timing, framing, decisions) is in the program, or in a small set of shared
helper units the program configures.

The design of record is tag `v2.2-lock`. `src/` on this branch is that tag plus
two fixes in `src/pe_engine.v`, V2E7 and V2E8
([V2_DEFECTS.md](dev/V2_DEFECTS.md)), and one layout step in `src/config.json`
(section 9). The RTL is `src/project.v` (top level,
host interface, loader, Protocol Inference Tile), `src/pe_engine.v` (scheduler,
fetch, dispatch, helper units) and `src/pe_store.v` (the program store).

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
   │   · prefetch slots per lane (head, spare, one buffered word) │
   │   · edge capture: reactive release on a peer transition      │
   │   · branch / compare / loop, event flags, window counter     │
   │   · symbol generator, CRC unit, clock recovery, CAN, USB     │
   │   · per-pin drive class (push-pull / open-drain / tri-state) │
   └──────────────┬──────────────────────────────┬────────────────┘
                  │ uio[7:0]                     │ uo_out[3:0]
          inputs, open-drain,              push-pull protocol
          tri-state (must release)         outputs (always driven)
```

## 1. The program image

An image is the whole 512-byte store. The loader refuses anything else.

| bytes | content |
|---|---|
| 0–29 | five lane headers, 6 bytes each |
| 30–31 | magic `0x56 0x32` ("V2") |
| 32–511 | up to 120 action words, 4 bytes each; word `w` at byte `32 + 4w` |

Unused words hold the filler `3F BF F0 00`, a parked, non-driving `REARM`. The
loader refuses a short load, a wrong magic, or a reserved opcode in any word:
the engine does not start and the status frame reports CONFIG_ERR. A SNIFF image
carries `S` `N` in bytes 30–31 instead and starts the Protocol Inference Tile.

The store is the IHP `RM_IHPSG13_1P_256x32` macro (1 KB). The program uses
512 bytes; the other half is the USB response buffer. No raw input pin reaches
the macro: every one of its 76 input bits is driven through registers, and a
gate holds that on every push.

## 2. Lanes

A lane is one protocol stream. Its header fixes:

| field | bits | meaning |
|---|---|---|
| `pin` | 4 | the lane's data pin |
| `clkpin` | 4 | its clock pin, or none (15) |
| `mode` | 1 | 1 push-pull, 0 open-drain |
| `t` | 10 | the lane's bit period in cycles |
| `flags` | 4 | `HALF_HIGH` (a clocked high phase of `t/2`), `CLK_INV` (inverted clock, SPI modes 1 and 2), `SYMGEN` (this lane owns the symbol generator) |
| `dsched` | 8 | the EDF scheduling deadline, cycles after release |
| `dtol` | 8 | the tolerated response, used by the timing analysis |
| `base` | 8 | the lane's first word |
| `order` | 1 | bit order: 0 LSB first (UART), 1 MSB first (I²C, SPI) |

Each lane has a 16-bit release timestamp, compared with a free-running cycle
counter (`now - timestamp >= 0`, modulo 2^16). An action's writeback adds the
action's delay to the stored timestamp, so a periodic program does not drift by
its own service time. Adding the delay to the current time would drift by the
service time on every repeat: 15,260 cycles over a one-second delay.

Lane identity matters in three places: the USB receive runs on lane 0, CAN mode
on lane 1, and clock recovery on lanes 1–4.

## 3. Scheduling, fetch and dispatch

**Dispatch.** The engine dispatches one action at a time. A dispatch takes three
cycles (states IDLE, DRIVE, WB), and the measured service time per action is
`C = 3`. Among released lanes whose next word is already fetched, the scheduler
picks the one with the earliest deadline (`release + dsched`). It never preempts.

**Fetch.** All five lanes share one fetch port into the SRAM. Each lane keeps a
head (the next action), a spare (the one after) and one buffered word, and the
port refills them in the background. The dispatcher only picks a lane whose head
is loaded, so it never spends a cycle waiting on memory. A lane whose actions
are at least `D* = 20` cycles apart never waits on the port either; the assembler
enforces that spacing, which keeps each lane's release jitter at one cycle.

**Reactive release.** An `ARM` parks a lane until an edge (or a level pair) on a
named pin, with an optional timeout. The scheduler's own deadline comparator is
the timeout; there is no second comparator. A FALLTHROUGH `ARM` continues at
the next word on timeout and jumps one further on the edge; both successors are
already on chip when the decision is made.

**Decisions.** `BRANCH_BIT`, `CMP_BRANCH` and `LOOP` are timed actions: the
branch decides at its own release, and its successor releases a fixed wait
`W ≥ 33` cycles later, so the successor's fetch never stalls another lane.

**One shared engine instead of a barrel.** A barrel gives each lane a fixed
time slice: isolation is free, but every idle slot is wasted and the slice sets
every lane's resolution. Here a lane costs a 6-byte header, and the cost of
sharing is bounded by analysis (the response times in
[VERIFICATION.md](VERIFICATION.md#timing)).

## 4. Pins and drive classes

| pin index | pad | class |
|---|---|---|
| 0–7 | `uio[0..7]` | input, open-drain, or tri-state output |
| 8–11 | `uo_out[0..3]` | push-pull output |
| 12–15 | virtual (USB lane / CRC owner): READY, CRC_OK, STUFF_ERR, ADDR_OK | read by `BRANCH_BIT` |

`uio` carries everything that must be able to stop driving: inputs, open-drain
lines and tri-state outputs. `uo_out` has no output enable, so it carries
push-pull only, and an open-drain lane there is refused at load. A pin's drive
class follows the lane that owns it and is enforced at the output flop's D input,
so an open-drain pin cannot drive a hard 1: its high phase is a release, the bus
pull-up brings it up, and a peer can stretch the clock. An SPI target's MISO is
released asynchronously when chip-select deasserts.

The default pin assignment (`info.yaml`) is the five rated lanes: UART TX on
`uo[0]`, SPI master on `uo[1:3]` + `uio[0]`, I²C on `uio[1:2]`, UART RX on
`uio[3]`, SPI target on `uio[4:7]`. A program may assign any lane to any pin its
drive class allows.

## 5. The host interface

The host is a microcontroller (the Tiny Tapeout demo board's <!--claim:host.demo_mcu-->RP2350B<!--/claim-->, or any MCU
or FPGA). The full contract is [HOST_INTERFACE.md](HOST_INTERFACE.md).

- **Load.** Raise `PROG_MODE` (`ui[7]`), pulse `PTR_RST` (`ui[5]`), then write
  512 bytes on `uio[7:0]`, one per `WR` pulse (`ui[6]`). The pointer
  auto-increments. Lower `PROG_MODE` to run. A reload is a clean slate.
- **Transmit data.** In run mode a transmitting action draws from one of four
  TX queues. The host pushes each byte as two nibbles on `ui[4:1]`, high nibble
  first, with the queue tag on `{ui[5], ui[0]}`. The assembler refuses a program
  in which two lanes share a queue or one lane switches queues.
- **Receive and status.** `uo[6:4]` is a serial view: 12-bit frames (8 payload
  bits, a 3-bit kind, a marker), one bit every two clocks. Kinds 0–4 are received
  bytes from that lane; 5 a USB bus reset; 6 a window verdict (EARLY or LATE,
  with the lane); 7 status or readback. Overflow is reported in the stream; the
  chip does not stall. An idle chip is silent.
- **Clock-domain crossing.** Every control input passes a 2- or 3-flop
  synchroniser. The data nibble is not synchronised bit by bit; it is sampled
  only on the synchronised write edge. A yosys induction proof shows no flop
  changes on a raw qualified pin unless that edge is up (11,640 of 11,641 flop
  bits; the remaining one is the declared synchroniser).
- **CONFIG_ERR halts every lane**, so an illegal program does not run at all.

## 6. Helper units

Each unit is shared, configured by the program, and owned by at most one lane
where it holds state.

| unit | what it does | opcodes |
|---|---|---|
| Symbol generator | turns a byte into line-coded edges (NRZI, differential Manchester, biphase, or a custom up-to-4-slot code) with a hardware counter timing every edge, so no edge carries dispatch jitter. One owner lane. | `SER`, `SYMDEF` |
| CRC unit | any polynomial up to 32 bits; width 8 / 16 / 32; MSB-first or reflected; init zeros or ones; output inversion. Folds every byte its owner lane transmits or receives, one bit a cycle; EMIT sends the CRC in place of queue bytes, CHECK compares and exposes the verdict as virtual pin 13. Owner-lane bytes at least 11 cycles apart. Behind build switch `EN_CRC`. | `CRC` |
| Event flags | eight counted flags between lanes. The assembler proves no flag can run 8 ahead on any path, or refuses the program. | `POST`, `WAIT`, `OBSERVE` |
| Window counter | a per-lane 10-bit window in prescaled ticks (×1, ×16, ×256, ×4096). A windowed `ARM` reports an edge EARLY or LATE to the host; bounds are rounded outward, so a reported violation is certain. | `WIN`, `ARM` |
| Clock recovery | on lanes 1–4, a self-timed receive re-anchored at every edge to edge + half a bit. | `SHIFTIN` |
| CAN receive | on lane 1: destuffing, stuff-error on a sixth equal bit, CRC15, restart on SOF, resynchronisation on recessive-to-dominant edges within a jump width of a quarter bit. The program drives the ACK slot. No error frames, no error counters. | `SHIFTIN`, `ARM` |
| USB low-speed device | on lane 0: NRZI receive, bit unstuffing, re-anchoring, CRC16 checked on chip, bus reset, device address and token check, a response buffer in the SRAM's spare half. The host MCU builds the packets; the chip meets the turnaround. | `SHIFTIN`, `ARM`, `LEVEL`, `BRANCH_BIT`, `CMP_BRANCH` |

## 7. The Protocol Inference Tile

Loaded with a SNIFF image, the tile records the edges on chosen `uio` pins into
the store (Rice-coded intervals), then works on the capture:

1. **Roles.** Each wire is classified: clock, synchronous data of a clock, frame
   marker, I²C clock or data, ambiguous.
2. **Timing and class.** Per wire: bit period and phase as 16.4 fixed-point
   cycles, and a class: Manchester, asynchronous NRZ (with its frame length),
   NRZI with stuffing, level code, or, behind build switch `EN_PITW`, pulse width
   (two pulse lengths for 0 and 1: WS2812, DShot, NEC) or pulse value (one
   variable pulse per frame: servo, PWM). A capture prescaler (ticks of 2^s
   cycles, s = 0..15) lets slow buses fit the counters.
3. **CRC.** On a framed wire, the CRC polynomial, init and xorout are recovered
   on chip by a GCD solver.

The results are 136 bytes in the store. The host reads them back and
`model/pit_emit.py` writes them as a text spec that states only what the chip
determined; anything it did not determine is written `? unknown`. The
spec feeds the assembler, so a sniffed bus can become a program.

## 8. Build switches

| switch | off means |
|---|---|
| `EN_CRC` | the chip is formally equivalent to the pre-CRC RTL |
| `EN_PITW` | the chip is formally equivalent to v2 (no pulse-width class) |

Both are on in the design of record. The equivalences are proved with
SymbiYosys ([VERIFICATION.md](VERIFICATION.md)). The chip-wide proofs predate the
V2E7 and V2E8 fixes, which are in the engine whatever the switches are set to.

## 9. Physical design

8×4 Tiny Tapeout tiles on IHP SG13CMOS5L, 60 MHz. The SRAM macro is powered the
way Tiny Tapeout's SRAM example does it: a flow plugin
(`librelane_plugin_sram_pdn.py`) moves the Metal4 stripes onto the macro's power
columns. Harden of record ([VERIFICATION.md](VERIFICATION.md#harden)):
<!--claim:harden.utilisation_pct-->61.39<!--/claim--> % utilisation at sign-off; detailed route 43,771 → 0 violations; worst
setup <!--claim:timing.setup_ns.slow-->+3.31<!--/claim--> / <!--claim:timing.setup_ns.typical-->+8.32<!--/claim--> / <!--claim:timing.setup_ns.fast-->+10.03<!--/claim--> ns and worst hold <!--claim:timing.hold_ns.slow-->+0.090<!--/claim--> / <!--claim:timing.hold_ns.typical-->+0.103<!--/claim--> / <!--claim:timing.hold_ns.fast-->+0.063<!--/claim--> ns
(slow / typical / fast); precheck and gate-level test pass. Two flow settings
differ from the defaults, neither a design change: the post-route hold report
cannot stop its step, and the IR-drop report is off because the tool's power
analysis rejects stripes crossing the macro's obstruction band (the GDS was
checked: no metal in that band). One flow step is added after detailed routing:
`Project.FillWireNotch` (`librelane_plugin_notch_fill.py`) fills the one 0.2099 µm
Metal2 notch the router leaves inside a single wire (rule M2.b asks for 0.21 µm),
and stops the build on any layout that does not have exactly that one flaw. Every per-corner number is in
`model/timing_of_record.json`.

## Sources

Synthesized from `test/pe_isa.py`, `docs/HOST_INTERFACE.md`,
`docs/PORT_SPEC.md`, `docs/dev/CRC_DESIGN.md`, `docs/dev/V2_STATUS.md`,
`model/pit_emit.py`, `src/config.json` and `info.yaml`. Where this page and the
RTL disagree, the RTL is the reference.
