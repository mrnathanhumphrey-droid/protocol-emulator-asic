# Hardware validation plan (v2 bench), phased

Written 12-10 by agent 2 for Nathan. This is the one to-do for the hardware arc. Every item ends at a
checkpoint: committed files, a record, and a line in the status table (section 6). Nothing is "done"
until its checkpoint exists.

Sources: docs/HW_BENCH.md (parts, pins, test list), docs/BENCH_SWITCHBOARD.md (the switchboard),
docs/FPGA_BRINGUP.md (build records), test/run_*.py (the protocol programs and their judges).

## 0. What "done" means for one bench test

A test is done when all of these exist:

1. **Config**: `fpga/bench/switchboard/progs/<prog>/` (image, recorded feed, pin table), made by
   `fpga/host/bench.py export`, from a program that PASSED the switchboard simulation.
2. **Wiring sheet**: the exact breadboard rows and board pins, written down before wiring.
3. **Run**: the board programmed by `vivado -mode batch -source fpga/pa100t/program.tcl -tclargs bench
   -log <program log>`, then `bench.py run <port> <config> --record <file> --prog-log <program log>
   [--build-log <vivado build log>]` with every reply K, no underrun / TX-full / late push, and the
   PC's bytes passing the config's PART rule (`expect_pc` only where the real part's answer is known,
   else `part_judge`, fpga/host/part_judges.py -- never the simulated peer's bytes).
4. **Judge**: the program's own judge, on what the PC received and/or on a DSLogic `.dsl` capture.
5. **Record**: `fpga/bench/switchboard/records/<test>_<date>.json`, written by `bench.py run` (required):
   repo-relative paths; commit, branch, `HEAD:src` and `HEAD:fpga/rtl` trees, uncommitted changes;
   bitstream sha256 + size; the programming log's PE_PROGRAM / IDCODE / DONE-high lines; the build
   log's PE_BENCH lines (builds from 12-11 print the src tree); image / feed / table hashes; the PC
   bytes, readback, part verdict. The DSLogic capture is hashed when it is JUDGED
   (fpga/host/capture_judge.py), not at run time, and goes in `captures/`.
6. **Docs**: the row in section 6 here and in HW_BENCH.md updated; one local commit per test.

## Phase A: close what is open now (desk, no hardware)

| # | Item | Blocked by | Checkpoint |
|---|---|---|---|
| A1 | Finish the subagent's switchboard-sim run (I2S, MDIO, I2C read, 1-Wire, NEC IR + carrier all passed arm by arm; full gate running) | it finishing | `GATE bench-core: PASSED` with all arms |
| A2 | Review its diff (bench_feed.py, tb_bench_core.v, run_bench_core.py), commit | A1 | local commit on a2/bench |
| A3 | Export configs for every passing arm | A2 | progs/ folders committed |
| A4 | **One capture judge for every protocol**: generalise `fpga/host/eth_capture_judge.py` (today 10BASE-T only) to read any `.dsl`, map probes to the program's pins, and call that program's own judge (the sim's `remap()` already does the mapping) | A2 | tool + a test that re-judges the stored eth1 capture identically |
| A5 | **Wiring sheet per test** (breadboard rows, board pins, pull-ups, power), in HW_BENCH.md | A3 | one table per test |
| A6 | Owed from the switchboard design: register `run_bench_core` in test/sim_run.py; the `gate_fpga_synth` switchboard variant (Yosys, CI) | A2 | committed; gate green |
| A7 | SPI FRAM config: `run_spifram` exists (MB85RS64V, sigrok-judged); add it as a switchboard arm + export | A2 | arm PASS + config |

## Phase B: bench tests ready once Phase A is checkpointed (parts on hand, programs exist)

Order chosen so each step reuses the last step's wiring where it can, and the simplest proves the
bench before the harder ones.

| # | Test | Part | Program / judge | Needs first |
|---|---|---|---|---|
| B1 | SPI flash JEDEC ID | W25Q128 (soldered) | run_spiflash host judge (EF 40 18 on the PC) | A5 |
| B2 | SPI FRAM read | MB85RS64V | run_spifram (sigrok) | A4, A5, A7 |
| B3 | I2C read | MB85RC256V (v1 part) + 4.7k pull-ups | run_i2cread | A4, A5 |
| B4 | 1-Wire | DS18B20 | run_onewire judge | A4, A5 |
| B5 | MDIO | LAN8720 (PHY ID registers are published) | run_mdio | A4, A5; female jumper wires |
| B6 | I2S audio | PCM5102A (soldered; jumpers set) | run_i2s (sigrok i2s) + a heard tone | A4, A5; first power-up check (below) |
| B7 | NEC IR TX | IR LED + TSOP receiver | run_nec (sigrok ir_nec) on the receiver's output | A4, A5 |
| B8 | 10BASE-T into a PC | SparkFun MagJack breakout + series resistors | Wireshark sees the frame, good FCS | headers on the MagJack? ; resistor values; PC port |

B6 first power-up: the H3L jumper (XSMT) is bridged to H. Power the board from the Pico's 3.3 V first
with the DSLogic on XSMT: Pico stays alive and XSMT reads high = no hidden short.

## Phase C: needs desk work or a decision before it can be benched

| # | Test | What is missing | Who / what decides |
|---|---|---|---|
| C1 | CAN with the USB-CAN dongle | `run_can` is RECEIVE only, no ACK. The dongle will see no ACK and retry / error. Options: (a) receive-only test: dongle in listen-only or a second node ACKs; (b) a CAN ACK program (protocol work) | Nathan |
| C2 | RS-485 | no dedicated program: UART TX (`run_uarttx`) + a direction (DE) pin. Need an arm that drives DE around the frame | protocol subagent |
| C3 | UART receive at 0 / ±3 / ±5 % baud (HW-15) | `run_uartrx` / `run_recv` exist; a Pico script that sends at offset baud rates | desk |
| C4 | Board clock accuracy (HW-5) | a divided clock out on a pin (a program or a glue addition) + a Pico cross-check script | desk |
| C5 | SPI target, Pico as master (HW-6) | `run_spitgt` exists; Pico SPI master script; measures PICO_SPI_SCK for the certificate | desk |
| C6 | Window peer (HW-7) | `run_window` exists; Pico drives edges at set offsets | desk |
| C7 | USB keyboard / device (HW-3) | v1 had its own USB build (`usbdev_fpga.hex`); check it runs through the switchboard (timing is tight) | desk check |
| C8 | WS2812 NeoPixel | program exists (`ws2812_sub3_rearm21`, wire-feed); the T1L fix; a MOSFET level shifter (5 V data) | desk + wiring |
| C9 | Power (INA233EVM) during other tests (HW-14) | `run_smbus` (PMBus with PEC) exists; arm + wiring | desk |
| C10 | DMX512, Manchester, PS/2, JTAG, SWD, IRIG-B | programs pass in sim; no bench part chosen for most (DSLogic-only captures are possible) | Nathan: in or out of the bench set |
| C11 | ESC (DShot / servo PWM) | salvaged ESCs; no program yet; ties to the v2.1 PIT width work | Nathan |
| C12 | Second 10BASE-T receiver (Pico + LAN8720 RMII) | HW_BENCH lists the LAN8720 as a spare for RMII (50 MHz MAC side); B5 uses it for MDIO instead | Nathan |

## Phase D: results of record on the locked RTL

Ordering: the RTL soft lock is ~12-18; the Jane Street submission deadline is 2027-01-18 (Nathan 12-10).
Phase D's records must be complete before the submission. Phases B and C on the current v2 bitstream
are the rehearsal that makes Phase D a re-run, not new work.

| # | Item | Blocked by |
|---|---|---|
| D1 | Rebuild the switchboard on the locked src (v2 lock, or v2.1 if it locks), re-run the sim gate | the lock |
| D2 | Re-run every Phase B / C test on that bitstream; new records | D1 |
| D3 | CI witness gate per test (as gate_i2c_hw_witness / gate_onewire_hw_witness re-check v1 records) | D2 |
| D4 | Push a2/bench (needs Nathan's go) | D3 |

## Decisions for Nathan

1. C1: CAN without an ACK program: receive-only test, or build the ACK program?
2. C10: which of DMX512 / Manchester / PS/2 / JTAG / SWD / IRIG-B go on the bench (DSLogic capture only)?
3. C11 / C12: ESC timing, second Ethernet receiver: in this arc or later?
4. When to push a2/bench (all local now).

## 6. Status (update with every checkpoint)

| Item | State | Record |
|---|---|---|
| Switchboard sim gate (spiflash, 10baset, 5 must-fires) | PASS 12-10 | run_bench_core |
| Switchboard Vivado build | done 12-10 (WNS +1.675, WHS +0.010) | FPGA_BRINGUP HW-SB |
| Board refusal test | PASS 12-10 | FPGA_BRINGUP HW-SB |
| 10BASE-T frame on the pins (DSLogic) | PASS 12-10 | records/eth1_2026-12-10.json |
| B1 SPI flash W25Q128 JEDEC ID | PASS 12-11: EF 40 18 x4 per run (= simulation), 21/21 runs clean | records/spiflash1_2026-12-11.json |
| Records (audit #6): bench.py run --record/--prog-log required, provenance, part rule | DONE 12-11: `bench.py selftest` ok, `part_judges.py` selftest ok; program.tcl `bench` target; build.tcl prints the src tree (takes effect at the next build) | fpga/host/bench.py, fpga/host/part_judges.py |
| I2C FRAM MB85RC256V (audit #1): write 4 fresh bytes at 0010h (2-byte address), random read | DONE 12-11: switchboard arm `i2cfram` PASS (MB85RC256V model PEER 11; part judge read == written 5A C3 0F E1; sigrok i2c exact; UM10204 Sm met, f_SCL 98.5 kHz), 2.6 min, 0.05 GB; exported | progs/i2cfram, fpga/sim/bench_progs.py |
| A1-A7 | open | |
| B1-B8 | open | |
| C1-C12 | open | |
| D1-D4 | open | |
