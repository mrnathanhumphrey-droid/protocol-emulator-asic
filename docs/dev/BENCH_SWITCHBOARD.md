# The bench switchboard: one FPGA build for every bench protocol

> **Target RTL (Nathan 12-09):** v2 locks as is; the switchboard targets the v2 RTL (`a1/pitarea` `src`).
> If the PIT width class lands as v2.1, the same switchboard runs it: only the validation repeats.

Agent 2's hardware lane. Decided by Nathan 12-09 (HW_BENCH.md §6b, option A): one bitstream whose glue
connects any chip pin to any board pin at run time, so the Track 0 programs (agent 3, `a3/track0`,
docs/dev/TRACK0_PLAN.md there) and the v1/v2 bench programs all run on one build. **Design only: no RTL
until Nathan's go on this file.**

## 1. What it must carry (read from the records)

| Need | Source |
|---|---|
| **12 chip pins**: `uio[0..7]` = input / open-drain / push-pull, `uo_out[0..3]` = push-pull, no input path. `uio[7]` drives only while `uio[6]` is low. | TRACK0_PLAN engine limits; `src/project.v` |
| **8 board pins**, all confirmed: J11 B20, A20; SD slot AA20 (CLK), AB21 (CMD, 4.7 kΩ pull-up on the board), AB18 (DAT0), AA18 (DAT1), AB22 (DAT2), AA21 (DAT3). LVCMOS33. | `fpga/bench/sd_pinmap/` (measured 12-09) |
| **The PC link**: the board UART P14 / P15 (115200), for loading, configuring, feeding and readback. | `fpga/host/load.py` |
| **A live host feed**: 10BASE-T needs a byte every 48 cycles (800 ns) for a 72-byte frame; DMX512, NEC and IRIG are host-fed too. The PC UART (~11.5 kB/s) cannot keep up, so the feed is **uploaded first and streamed by the glue**. | TRACK0_PLAN #4, #6, #11, #14 |
| **Readback**: the chip's host stream (lane-0 RX bytes, status frames) to the PC, as the glue does today. | `pe_fpga_core.v` HOST_RX |
| **The RTL**: `src` from agent 1's current branch (`a1/pitarea`, the CRC unit included; identical to `a3/track0`'s `src`). | `git diff a1/pitarea a3/track0 -- src` is empty (12-09) |

## 2. The design

### 2a. The routing table
Eight entries, one per board pin, each `{mode[1:0], chip_pin[3:0]}`:

| mode | Board pin behaviour |
|---|---|
| `OFF` (reset value) | input, pad pull-down only; reaches no chip input |
| `IN` | input; drives the chosen `uio[n]`'s input |
| `PP` | push-pull follows the chip pin: `uio_out[n]` while `uio_oe[n]`, else released; `uo_out[n]` always |
| `OD` | open drain: pulls low when the chip drives `uio[n]` low, else released; the pad is also fed back as `uio[n]`'s input |

- A chip `uio` input with no `IN`/`OD` board pin reads **high** (pull-up, as today's PADS model).
- **Refused by the table check in the glue** (the command answers `E`, nothing applied):
  - `IN` / `OD` on a `uo_out` chip pin (they have no input path);
  - two board pins driving one chip input;
  - `PP` on AB21 (CMD): the board's 4.7 kΩ pull-up makes `OD` (or `IN`) the mode there.
- **The 12 chip pins reuse agent 3's numbering** (`uio[0..7]` = 0..7, `uo_out[0..3]` = 8..11), so a
  Track 0 program's pin list maps straight into a table.

### 2b. Safe by default
- Every board pin is `OFF` at configuration, during loading, while the chip is held in reset, and until a
  table has been accepted. A new load returns every pin to `OFF`.
- The routing outputs are registered (one cycle); the latency is fixed and documented per mode, like the
  USB build's `USB_OUT_LAT`.
- The build itself checks it: `build.tcl` refuses a bitstream unless each of the 8 pads sits on an IOBUF
  whose enable is driven only by the routing logic (a netlist check, as `sd_probe`'s IBUF check).

### 2c. The feed buffer
- A BRAM (4 KB) per run, uploaded from the PC before the start; each entry is `{queue tag, byte}`.
- **The chip has no back-pressure pin** (HOST_INTERFACE "Supplying a payload byte"): a push onto a full
  queue is dropped and sets the sticky TX-full flag. The sims' feeder (`test/host_feed.vh`) tops up only
  queues with space by reading the chip top's internal `tx_cnt` (`src/project.v:739`), which the board glue
  cannot see: it is not a pin, and Vivado does not synthesise a hierarchical reference into it.
- **So the bench feeder replays a recorded push schedule:** each entry is `{cycle offset from the chip's
  release, queue tag, byte}`. The schedule is exported from the program's own simulation (the cycles at
  which `host_feed.vh` pushed), and the glue pushes at exactly those cycles with the same push shape (two
  nibble pushes per byte, high nibble first, tag with the high nibble, the `HF_HOLD` hold). This is what a
  real Pico host does: feed on a schedule, with no view inside the chip.
- **Valid where the pop times do not depend on the peer.** TX-paced programs (10BASE-T, DMX512, NEC TX,
  IRIG, I2S, Manchester, SPI master, I2C master) pop on the chip's own clock, so the simulated schedule is
  the real one. A program whose pops wait on a peer's edge needs either a margin (push one slot early, the
  queues are 2 deep) or a schedule anchored to that edge, as the 1-Wire glue anchors to the first DQ fall.
- **The edge-paced feed (glue + simulation done 12-13; the bitstream HW-SB3 is NOT built yet: the
  rebuild waits for the merge of the locked v2.1 src, tag v2.1-lock).** Measured on the bench 12-13: on the MB85RC256V breakout's
  own 10k pull-ups each SCL bit ran ~1.3 + 3.6 / kΩ cycles longer than in the recording (the chip parks
  each clocked shift on the OBSERVED SCL rise, which the pull-up's RC delays), and the drift accumulates
  over the run: the time-paced schedule's 1,500-cycle lag (`bench_feed.lagged`) is used up after ~40
  bits at 10k, and a push lands on a full queue (TX-full). A time schedule cannot cover that spread, so
  the glue gained a second mode, **selected per run by the table**:
  - a table byte with **bit 7** set names **the pacing pin** (at most one; bit 6 stays reserved, both
    refused by the table check). With no pacing pin the feed is time-paced, exactly as before: every
    existing config is unchanged byte for byte.
  - With a pacing pin, each entry's 24-bit offset is **`{N[23:12], d[11:0]}`**: the push goes out `d`
    cycles after the glue saw the pin's **N-th falling edge** since the release (N = 0 is the release
    itself, so the prefill keeps its recorded cycle). The pin is the pad's input through a 2-flop
    synchroniser; a fall counts only after the line was high 8 cycles (a slow, noisy rise cannot add a
    count). The glue sees a fall 4 cycles after the chip's flop drove it (registered pad + 2 sync + count).
  - **Why the falling edge:** on an open-drain bus the fall is *driven* (the chip's pull-down: fast, clean,
    no resistor in it) and already carries all the drift before it; the rise is the pull-up's slow RC,
    the very thing that varies with the board.
  - An entry whose edge has been overtaken by a later one when it comes up goes out at once and sets
    `late` (the run does not count). The mark is paced the same way (`d` capped at 4,095). Loop + a pacing
    pin: `G` refused.
  - **Derivation** (`fpga/sim/bench_feed.edge_paced`): the recording also logs the pacing pin's changes
    (`pushlog_mon.v`, `+EDGEPIN`); each push after the prefill is lagged as before (target = recorded
    cycle + 1,500) and keyed to the last fall the glue has seen by then; a target within 32 cycles of
    the next fall is moved onto it. On the board each push then follows the fall it was recorded after,
    however late that fall comes. Used by **i2cfram** and **ina233** (the I2C programs that write);
    i2cread (a gate arm) and every other program stay time-paced.
  - **Proven in simulation** (`run_bench_core`, `tb_bench_core.v +RISECYC`: an inertial pull-up rise on
    the +PULLUP pins): the PACE arms in `fpga/sim/run_bench_core.py` -- i2cfram passes at the
  plain-10k rise (RISECYC 32) and at 30k (104), ina233 at 10k; the OLD time-paced feed goes TX-full
  at 10k, and at the 12-13 fail capture's own bit (RISECYC 26) it reproduces that failed run's PC
  bytes exactly. A push LATE past the byte window is not a fault on an I2C master (its SHIFT waits
  for the byte): only the early side (TX-full) is.
- It can **loop** the buffer (agent 3's sims cycle a pattern), or run it once.
- Underrun and `tx_full_sticky` are reported back to the PC at the end of a run, and a run with either set
  is marked "does not count", as in the sims.

### 2d. The PC commands (all on the board UART, all answered `K` / `E`)
| Command | Does |
|---|---|
| BREAK + `A5 5A` + image + checksum | the existing loader, unchanged (every pin back to `OFF`) |
| `R` + 8 × `{pace, 0, mode, pin}` + checksum | set the routing table (checked as §2a); `pace` (bit 7) on one entry = the edge-paced feed's pacing pin (§2c) |
| `F` + length + entries + checksum | upload the feed buffer |
| `G` + flags (loop / once) | release the chip, start the feeder |
| `?` | read back: the table, the feed length, the image checksum, status bits (for the record) |
| `B` (12-14) | the chip's STORE after a run: `K`, the 512 store bytes, a checksum. The chip is reset (the readback walk's rewind; the store is unreset) and held in load mode with no write, and its kind-7 frames go to the PC. `E` while a run is live or before an accepted load |

### 2f. The PIT width tests' additions (12-14; a glue change: needs the rebuild HW-SB4)
The v2.1 chip's capture prescaler and pulse-width class run on a **SNIFF image**, and a SNIFF image never
runs the engine (`eng_run` has `~sniff`): the chip cannot make the pulses it measures, and its result is a
results image in the store, which the glue had no way to send to the PC. Two small additions:
- **GEN, the glue's pulse generator.** A feed entry with flag bit 5 (LEVEL) is not pushed: at its offset
  the glue's `gen` line takes the entry's byte bit 0 (a LEVEL entry occupies 4 cycles of the schedule, a
  push 14). A table byte with **bit 6** on an `IN` entry (a uio pin; never AB21; at most one) drives that
  board pad push-pull with `gen` while the run is live, and the same pad -- read back through its input
  buffer, as every IN pad -- is the routed chip input: a loopback through a real pad with nothing wired.
  Refused: bit 6 on OD / PP / OFF, on a uo_out pin, on AB21, twice; a LEVEL entry on the mark.
- **`B`, the store readback** (above): the results image (bytes 2, 28-29, the records at 40 + 10w, ...).
Tests: `fpga/host/pitw.py` (loopback `pitw_lb_*`, the Pico sweep `pitw_pico_*`), arms in
`fpga/sim/run_bench_core.py`, sheets B19 / B20.

A host script `fpga/host/bench.py` runs one test from one config: load, route, feed, run, log, and pulls the
DSLogic capture name into the same record.

### 2e. Records (the v1 pattern)
Each bench result is a witness JSON: bitstream sha256, image / feed / table hashes, the capture's sha256 and
its decoded events, with a CI gate that re-checks it against the program, as
`gate_onewire_hw_witness` / `gate_i2c_hw_witness` do now.

## 3. How it is proven before the bench

1. **The switchboard in simulation, with agent 3's peers.** A glue bench (`fpga/sim/`) instantiates the
   switchboard around the chip and connects agent 3's `tb_t0` peer models to board pins. Each Track 0 program
   runs through the switchboard with its routing table, and must pass the same judge as its own gate
   (`run_spiflash`, `run_mdio`, `run_smbus`, `run_10baset`, ...).
2. **Must-fires** (each must turn the gate red):
   - a table that drives a pin it did not enable;
   - a pin left driven during a load;
   - a feeder that pushes onto a full queue;
   - a bad checksum on `R` / `F` that is accepted anyway.
3. **`test/gate_fpga_synth.py` gains the switchboard variant** (Yosys, in CI). The full Vivado build runs on
   Nathan's machine (1 core, 5 GB cap; 4.1 GB measured 12-09) with its timing in FPGA_BRINGUP's record.
4. **On the board, before any protocol**: the `sd_pinmap` rig, re-run through the switchboard (route the
   Pico tone into a chip input, read it back), proves the routing end to end.

## 4. Order of work (each step its own go)

1. This design, reviewed.
2. The glue RTL + the switchboard simulation with two Track 0 programs (SPI flash JEDEC ID, 10BASE-T) and
   the must-fires.
3. The rest of the Track 0 programs through the switchboard simulation.
4. `gate_fpga_synth` variant; the Vivado build on current RTL; the board smoke test (§3.4).
5. The bench sessions, in HW_BENCH.md §6b order.

## 5. Open points for Nathan

- **How the feeder knows when to push — DECIDED 12-09 (Nathan): option 1.**
  1. **Replay the push schedule recorded in each program's simulation** (§2c). No chip change, and it is
     how a real host must feed. Its limit: peer-paced programs need a margin or an edge anchor.
  2. A debug port that exposes `tx_cnt` from `src/project.v` in FPGA builds only (an `ifdef`). The feeder
     then tops up exactly as the sims do, for every program. It is a change to `src/`, agent 1's lane, so
     it would be a new ask of agent 1.
- **Where the glue lives:** a new `fpga/rtl/pe_bench_core.v` beside `pe_fpga_core.v`, which stays untouched
  (the v1 witnesses' bitstreams were built from it). Recommended.
