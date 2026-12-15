# Hardware validation plan (v2 bench), phased

Written 12-10 by agent 2 for Nathan; rebuilt 12-11 after the red-team audit
(an internal red-team review, findings #1-#16, all folded in below). This is the
one to-do for the hardware arc, and **section 6 is THE status table**: docs/HW_BENCH.md §6 / §6b and
docs/V2_PLAN.md's HW rows point here instead of keeping their own state (audit #12).

Sources: docs/HW_BENCH.md (parts, pins, test list, §9 the generated wiring sheets),
docs/BENCH_SWITCHBOARD.md (the switchboard), docs/FPGA_BRINGUP.md (build records),
fpga/sim/bench_progs.py (the programs adapted to the real parts), test/run_*.py (the Track 0
programs and their judges), fpga/host/part_judges.py (the real part's pass rules).

## 0. What "done" means for one bench test

1. **Config**: `fpga/bench/switchboard/progs/<prog>/` (image(s), feed(s), table, part rule), made by
   `fpga/host/bench.py export` from a program whose switchboard-simulation arm PASSED
   (`fpga/sim/run_bench_core.py --arm <prog>`: the program's protocol judge AND its part judge).
2. **Wiring sheet**: docs/HW_BENCH.md §9, GENERATED from the config by `fpga/host/wiring.py`
   (board pin, breadboard row, jumper ends, pull-ups, power, DSLogic probes; audit #5: one source).
3. **Pre-power check** (audit #4): every module of unknown logic voltage is measured with the Pico ADC
   (`fpga/bench/pico/vcheck.py`, a 2:1 divider) before any of its lines touches a pad; safety rules
   S1-S4 (HW_BENCH §8): the Pico's 3V3 never joined to the board's; never drive an unpowered module.
4. **Program the board** with `vivado -mode batch -source fpga/pa100t/program.tcl -tclargs bench
   -log <program log>` (keep the log).
5. **Run**: `bench.py run <port> <config> --record <file> --prog-log <program log> [--build-log ...]`:
   every reply K, no underrun / TX-full / late push, the PC's bytes passing the config's PART rule
   (`expect_pc` only where the real part's answer is known, else `part_judge` -- never the simulated
   peer's bytes, audit #1). Data-slot programs write fresh random bytes every run.
6. **Capture** (where the test has one): `fpga/host/capture_judge.py <.dsl> <config> --record <file>`:
   the probes mapped to the program's pins, the program's own judge, the capture hashed WHEN JUDGED.
7. **Record**: the run record (repo-relative paths; commit, branch, `HEAD:src` / `HEAD:fpga/rtl`
   trees, uncommitted changes; bitstream sha256 + size; the programming log's PE_PROGRAM / IDCODE /
   DONE-high lines; the build log's PE_BENCH lines; image / feed / table hashes; the data written;
   the PC bytes, readback, part verdict; the capture section) in `records/`, the capture in `captures/`.
8. **Docs**: its row in section 6; one local commit.

## 1. Phase A: desk work (no hardware) -- see section 6 for each row's state

| # | Item | Audit |
|---|---|---|
| A1 | The subagent's six arms (I2S, MDIO, I2C read, 1-Wire, NEC, carrier): gate PASSED 12-10, committed b3c2c92 | #13 |
| A2 | Records: provenance, programming log, part rule, data slots, phases, loops (bench.py) | #6, #1 |
| A3 | Programs adapted to the REAL parts, each a switchboard arm + export: MB85RC256V, DS18B20 (whole transaction), LAN8720A, MB85RS64V, W25Q128 data | #1, HW-10 |
| A4 | One capture judge for every program (capture_judge.py), re-judging eth1 identically | A4 |
| A5 | Wiring sheets generated from the configs (wiring.py -> HW_BENCH §9) | #4, #5 |
| A6 | Gate hygiene: run_bench_core fast / slow sets; `run_bench_core` registered in test/sim_run.py (generator `bench_*.hex`); gate_fpga_synth's switchboard variant | #14 |
| A7 | LOOP mode: the glue's LOOP POINT (prologue once, body per period), 10BASE-T at the program's 16 ms, the I2S tone | #2 |
| A8 | NEC: the whole frame on the carrier; IR RECEIVE (TSOP -> chip) | #3, #11 |
| A9 | CAN receive + OUR ACK (the dongle must see it: Nathan) | #10 |
| A10 | RS-485 (TX + DE around the message, receive through the second transceiver) | C2 |
| A11 | UART receive at 0 / +-3 % from the Pico; SPI target with the Pico master; board clock out; Pico scripts (fpga/bench/pico/) | HW-15, HW-6, HW-5 |
| A12 | USB: the glue's bidirectional PP pins + the HI attach pin (a GLUE change: rebuild) | #8 |
| A13 | WS2812 (the T1L fix), INA233 PMBus + PEC, ESC DShot600 / servo PWM | C8, C9, C11 |
| A14 | The switchboard rebuild (the loop point, the USB pins, the src-tree line) -- Nathan's go (Vivado) | #7 |

## 2. Phase B: the bench, in order (each reuses the last one's wiring where it can)

| # | Test | Config | Part rule | Needs |
|---|---|---|---|---|
| B1 | SPI flash W25Q128 JEDEC ID | spiflash | expect_pc EF 40 18 | PASSED 12-11 |
| B1b | W25Q128 data: erase, program fresh bytes, SFDP + read-back | w25q | w25q_data | the B1 wiring + /CS 10k ; PASSED 12-13 |
| B2 | SPI FRAM MB85RS64V | spifram | spi_fram_rs64v | the B1 wiring, FRAM in place ; PASSED 12-13 |
| B3 | I2C FRAM MB85RC256V write + read-back | i2cfram | i2c_fram_readback | the breakout's plain 10k, edge-paced feed; PASSED on HW-SB4 12-14 (section 6) |
| B4 | 1-Wire DS18B20: ROM, Convert T (1.0 s wait), scratchpad | ds18b20 | ds18b20 | the AB18-AB21 jumper ; PASSED 12-13 |
| B5 | MDIO LAN8720A: ID registers + mask write / read-back | lan8720 | lan8720_mdio | vcheck on MDIO; PASSED 12-13 |
| B6 | I2S tone to the PCM5102A (48 kHz, LOOP) | i2s_tone | heard + capture | first power-up check; PASSED 12-13 |
| B7 | NEC IR TX (the whole frame) / IR receive | nec_carrier_full / nec_rx | capture / nec_rx | B7b: 4.7k TSOP OUT pull-up, the Pico remote on GP14; both PASSED on HW-SB4 12-14 (section 6) |
| B8 | 10BASE-T into a PC (LOOP, 16 ms NLPs) | 10baset_loop | Wireshark + capture | HW-SB2 (loop point in) |
| B9 | UART receive 0 / +-3 % (Pico) | uartrx | uart_rx | the Pico |
| B10 | CAN receive + our ACK (dongle, 500 k) | can_ack | can_rx + the dongle's counters | the transceiver, 120 ohm ends |
| B11 | RS-485 back to back | rs485 | rs485 + DE timing on the capture | vcheck on RO |
| B12 | SPI target, Pico master | spitgt | spi_target + the Pico's report | the Pico |
| B13 | INA233EVM PMBus + PEC | ina233 | ina233 | vcheck on SCL / SDA |
| B14 | WS2812B stick | ws2812 | capture + eye | level shifter (1k HV pull-up) |
| B15 | ESC DShot600 / servo PWM (props off) | dshot600 / servo | capture + arming tones | vcheck on the signal |
| B16 | Board clock (1 kHz from 60 MHz) | clockout | capture + Pico ppm | the Pico |
| B17 | USB keyboard on a PC | usb | enumerates + types | HW-SB2 (USB pins in) |
| B19 | v2.1 PIT width LOOPBACK: the glue's generator (GEN, AA20) into the PIT capture on uio[3]; 4 configs: BIN at s 0, VAL at s 3, the separation boundary at s 2 (b = 61 ticks -> BIN; b = 60 = 1.5 a -> no width record) | pitw_lb_bin_s0, pitw_lb_val_s3, pitw_lb_sep_in_s2, pitw_lb_sep_out_s2 | pitw.judge (1 tick) + the record == sim_record byte for byte | NOTHING wired; HW-SB4 (GEN + 'B' are 12-14 glue changes). Built, sim-passed; **ON HARDWARE 12-14: PASS** (section 6) |
| B20 | v2.1 PIT width PICO SWEEP: PIO pulses (pulse_sweep.py) at s 0 / 1 / 3 / 6: BIN, the boundary from both sides (63 / 57 ticks vs 1.5 a = 60), overflow (a 3 ms servo: s 0 no claim, s 1 VAL), below one tick | pitw_pico_bin_s0, pitw_pico_edge_in_s3, pitw_pico_edge_out_s3, pitw_pico_ovf_s0, pitw_pico_val_s1, pitw_pico_below_s6 | pitw.judge: 1 + (2 + W x 100 ppm) / 2^s ticks (+1/16 on a BIN mean); no-claim steps: no width record | the Pico (GP15 -> 330 ohm -> J11 B20, GND only); HW-SB4. Built, sim-passed (4 of 6 steps; the two 3 ms servo steps desk-checked on the golden only); **ON HARDWARE 12-14: 6 / 6 PASS** (section 6) |
| B21 | V21-9 tier 1 LOOPBACK (GEN, AA20 -> uio[3]): real WS2812B / DShot300 / DShot150 / DShot600 / SENT frames, and the chip's own ws2812 / dshot600 outputs replayed cycle for cycle -- which rule claims each wire on the locked chip, and the prescale that moves it into the width class | pitw_t1_lb_ws2812_s0, _ws2812_s2, _chipws_s0, _dshot300_s0, _dshot300_s2, _dshot150_s0, _dshot150_s3, _dshot600_s2, _chipdshot_s0, _sent_s0, _sent_s6 | pitw.judge (CLS: v2's class and no width record; BIN / VAL: 1 tick) + record == sim_record | NOTHING wired; HW-SB4. **ON HARDWARE 12-14: 11 / 11 PASS** (dab7463, records/tier1_lb_2026-12-14_hwsb4/): s 0 WS2812 MANCHESTER, DShot300 / DShot150 / SENT / the chip's dshot600 NRZ_ASYNC; WS2812 s 2 BIN 0.40 / 0.80 us, the chip's ws2812 BIN 0.333 / 0.733, DShot600 s 2 0.633 / 1.267, DShot300 s 2 1.267 / 2.467, DShot150 s 3 2.40 / 4.933, SENT s 6 VAL 21.3 / 153.6 / 36.3 us; every record == sim_record |
| B22 | V21-9 tier 1 PICO FRAMES (pulse_sweep.py steps dshot300 / dshot150 / sent3us / ws2812, DMA-fed) | pitw_t1_pico_dshot300_s0, _dshot300_s2, _dshot150_s3, _sent_s0, _sent_s6, _ws2812_s1 | pitw.judge (tolerance); ws2812_s1 = ONEOF (BIN or MANCHESTER, recorded which) | the Pico (GP15 -> 330 ohm -> J11 B20, GND only); HW-SB4. **ON HARDWARE 12-14: 6 / 6 PASS** (69b99cf; the DMA steps rerun with chained DMA, stall 0, 42f24c1): DShot300 s 0 NRZ_ASYNC, s 2 BIN 1.267 / 2.50 us; DShot150 s 3 BIN 2.50 / 5.033; SENT s 0 NRZ_ASYNC, s 6 VAL 21.3 / 153.6 / 36.3 us; WS2812 s 1 BIN 0.40 / 0.80 (chained DMA; the first run's stretched gaps, stall 1, gave MANCHESTER: the ONEOF's other branch) |
| B23 | V21-9 on a REAL ESC's signal line: DShot300 / DShot150 commands 0 (stop) + 1 (beacon) only, no throttle; props off | pitw_t1_part_esc300_s2, pitw_t1_part_esc150_s3 | pitw.judge (BIN); the ESC's arming tone + beacon beeps noted | the Pico as the FC; ESC on its own current-limited supply, signal ground shared only, BEC lead insulated; HW-SB4. Built, sim-passed (the Pico stand-in), not yet on hardware |
| B24 | V21-9 on a REAL WS2812B: LED 1's own re-timed DOUT | pitw_t1_part_ws2812_dout_s1 | ONEOF (BIN in the WS2812B tables' widths, or MANCHESTER) | strip VDD ~4.3 V (VBUS through a diode), DOUT through 1k / 2.2k to J11 B20, S3 first; HW-SB4. Built (no sim arm: the part's own timing; its stand-in is pitw_t1_pico_ws2812_s1), not yet on hardware |
| B25 | V21-9 on a REAL SENT sensor: TLE4998S3 (its own tick) | pitw_t1_part_tle4998_s6 | VAL V2 inside the SENT ranges for 3 us +- 20 % | sensor at 5 V, open drain pulled to J11 pin 2 (3V3) by 4.7k, S3 first, pin table from the datasheet; HW-SB4. Built (no sim arm; stand-in pitw_t1_pico_sent_s6), not yet on hardware (the sensor is on order) |
| B26 | **THE FULL LOOP on one wire, WS2812 -- the headline test, filmed from a tripod (Nathan 12-15).** (1) the Pico sends real WS2812 frames (pulse_sweep.py step `b26`: pixel 1 RED, 2 GREEN, 3 BLUE at 0x3C, B22's timing, 300 us reset) into J11 B20; (2) the chip SNIFFS them (s 1, budget 2^16): the BIN width record gives T0H / T1H and the store holds the capture; (3) fpga/host/loop_ws2812.py builds a WS2812 PROGRAM FROM THAT RECORD ALONE -- T0H / T1H from the width record, the lows, the bit period, the reset and THE BITS from the chip's own stored capture (bit 0 from its stored low: stage 3 overwrites the capture's first 8 bytes; the stored k nibble proves the opening low was a reset) -- bench_progs.Ws2812.variant (slots a = T0H, a + d = T1H, a + d + c = the bit), exported by bench.py's own path; (4) the chip, loaded with it (the same bitstream), SPEAKS on J11 A20 (B14's pad); (5) a REAL WS2812B stick DECODES it; the DSLogic holds both wires | pitw_t1_pico_b26_s1 (sniff), loop_ws2812 (speak: generated per run into records/loop_ws2812_<date>/; progs/loop_ws2812 = the reference from the simulation's sniff) | sniff: pitw.judge BIN; spec refusals: not BIN, no whole frame (sniff again: up to `--tries` 6, each kept), widths outside BOTH WS2812B tables, not whole pixels, frames differ; program: every slot 1..63 and the generated widths inside every table the sniff is in (the Pico's 0.40 / 0.80 us are the OLDER WS2812B table's, not V5's: a both-tables rule would refuse it); speak: the bench run PASS, its image sha == the generated one, and the capture judge (capture_judge loop_ws2812, probe 0 = J11 B20, probe 1 = J11 A20): the chip's frame == the Pico's frame bit for bit, every chip pulse inside the table(s), its latch, the Pico's frame == the spec's bits; the stick's colours on camera; ONE record, loop.json: sniff tries -> spec -> program (image / feed sha) -> speak record -> verdicts | the B26 sheet `loop_ws2812`: B22's Pico wire (GP15 -> 330 ohm -> row 25 -> J11 B20) and B14's stick block (rows 30-34: shifter, 1k HV pull-up, VBUS) in ONE setup; DSView threshold 1.0 V, trigger probe 1 falling; HW-SB4. **Built, sim-passed 12-15** (fpga/sim/run_loop_ws2812.py, iverilog, 1 core, 0.05-0.06 GB): SNIFF PASS 7.3 min (the switchboard, PEER 23 = the b26 step; a SIM-ONLY mark of 3.8 M cycles, 1.2 x the measured PITDONE 2.98 M -- the config's 8.37 M mark runs ~17 min at ~8,800 cycles/s, the lock's 15 min killed it once): BIN 12.0 / 24.0 ticks, records 40..119 bit-exact vs the golden; the spec from the store alone: 3 pixels 003C00 3C0000 00003C, T0H 400 / T1H 800 / T0L 854 / T1L 452 ns, reset 300.9 us, the opening proof k = 7 (interval 1 >= 89.6 us). SPEAK PASS 0.5 min: the EXPORTED program (slots 24 / 24 / 27, image 0e4cbeca..., feed a1e2f40e...) in the switchboard with the stand-in still on J11 B20: the chip's frame on J11 A20 == the stand-in's bit for bit, 400 / 800 / 850 / 450 ns, latch 347 us. MUST-FIRES RED 0.5 min: mf_table (the width record's T0H moved to 0.20 us: the generator refuses), mf_flip (bit 5 flipped in the spec, generated + spoken: the judge reds on bit 5). The stand-in's phase is set (220 us): at its natural phase the capture opened mid-frame and the spec refused, correctly ("sniff again", pieces of 56 + 44 bits). REAL CHIP DATA: the B22 hardware store (dma_chained/pitw_t1_pico_ws2812_s1) decodes to the Pico's B22 frame 10E040 8020F0 33CC0F (loop_ws2812 selftest). Desk study (golden + decoder, 300 Pico phases): 58 % of sniffs give BIN + a whole frame (MANCHESTER 19 %, VAL 14 %: the Pico's fixed 76-cycle bit), hence `run --tries 6`. Not yet on hardware. Until it runs, the claim is: each half proven on hardware separately (sniff: B20 / B22; speak to real parts: B1-B3, B6, B7) |

## 3. Coverage: every HW row and HW_BENCH §6 row (audit #11)

| Row | Test | Here |
|---|---|---|
| HW-1 | the v2 FPGA build | the switchboard build 12-10; A14 rebuild |
| HW-2 | 1-Wire + I2C re-witness | B4 (whole DS18B20 transaction), B3 (MB85RC256V); faults: 1-Wire probe unplugged (the presence check), I2C NACK / stretching (fpga/bench/pico/i2c_target.py with the i2cfram config) |
| HW-3 | USB keyboard | B17 (A12's glue change; bus reset mid-transfer: open, the host side) |
| HW-4 | the TT board's clock | needs silicon: out of scope here |
| HW-5 | board clock accuracy (OD-7) | B16 |
| HW-6 | SPI target (OD-11) | B12; faults SCK over the limit / CS glitch: spi_master.py modes |
| HW-7 | window peer | PASS in sim 12-11 (bench_progs.WindowPeer + Pico window_peer.py; sheet B18); bench run pending |
| HW-8 | 10BASE-T | eth1 (pins, PASS 12-10), B8 |
| HW-9 | CAN receive + ACK | B10; faults bad CRC15 / stuff error / +-1.5 %: sim arms + fpga/bench/pico/can_frames.py |
| HW-10 | SPI master: JEDEC ID AND a data read | B1, B1b, B2 |
| HW-11 | RS-485 | B11 |
| HW-12 | IR TX and RX | B7 (TX whole frame, RX from the Pico remote); fault bad repeat: ir_remote.py 'badrepeat' |
| HW-13 | I2S | B6 |
| HW-14 | power (INA233) | B13 (PMBus + PEC; the shunt in a supply line is a later step) |
| HW-15 | UART + clock recovery | B9 (0 / +-3 %: uart_rx's certified range); +-5 % is run_recv's recovered receive -- NOT STARTED on the bench; faults bad stop bit / break: uart_sender.py modes |
| new | WS2812, ESC | B14, B15 |
| C10 | DMX512, Manchester, PS/2, JTAG, SWD, IRIG-B | programs pass in sim; no bench part chosen: Nathan decides in / out |
| C12 | a second 10BASE-T receiver (Pico + LAN8720 RMII) | overlaps B8 + eth1 (audit #9): Nathan decides |

## 4. Phase D: results of record on the locked RTL

| # | Item | Blocked by |
|---|---|---|
| D0 | Compare the locked `src` tree with each record's `src_tree`; if only comments / config differ (or Yosys equivalence passes), Nathan decides whether D2 is a spot-check. **DONE 12-14 (c36ddf1, merge of v2.1-lock; then 6f1764b, merge of origin/a1/v21 = 7e296f5):** src 6110f50 (every bench record so far) -> d6b4fcc: 4 files +292/-28; LOGIC changed in project.v only: the PIT capture prescaler (SNIFF image byte 2) and the pulse-width class, both behind the new top parameter EN_PITW (default 1); pe_engine.v a comment; config.json harden-flow keys. The chip's ports are unchanged (the glue instantiates it as before). Not comments-only, so D2 reruns every test (no bench program uses the PIT; every bench image and feed re-exports byte-identical, D1) | the lock |
| D1 | Rebuild the switchboard on the locked src (batching every glue change, A14), re-run the sim gate (fast + slow), RE-EXPORT every config and diff it with the committed one. **DONE 12-14:** GATE bench-core-fast PASSED (38.5 min; 39.1 min again on 6f1764b), GATE bench-core-slow PASSED (97.9 min, 14/14: its first single clean run), peak 0.11 GB, 1 core; 29/29 programs re-exported: 0 image / feed bytes changed, 8 config.json format-only (null data_* keys, longer sim_pc); GATE tracked-images PASSED; HW-SB3 built (FPGA_BRINGUP: WNS +1.797, WHS +0.054, sha256 5e484113…), not yet programmed | the lock |
| D2 | Re-run every Phase B test on that bitstream; new records | D1 |
| D3 | A CI witness gate per test (as gate_i2c_hw_witness / gate_onewire_hw_witness): written with each test's Phase B checkpoint, re-pointed at D2's hashes | D2 |
| D4 | Push a2/bench (Nathan's go) | D3 |

## 5. Decisions for Nathan

1. C10: which of DMX512 / Manchester / PS/2 / JTAG / SWD / IRIG-B go on the bench.
2. C12: the second Ethernet receiver (overlaps B8).
3. A14: the switchboard rebuild -- DONE 12-11 (HW-SB2), on the board since 12-13.
4. When to push a2/bench (all local now).
(Decided: CAN = receive + OUR ACK (Nathan 12-11); ESC in this arc.)

## 6. Status -- THE table (update with every checkpoint)

| Item | State | Record / where |
|---|---|---|
| Switchboard sim gate (spiflash, 10baset, 5 must-fires) | PASS 12-10 | run_bench_core |
| Switchboard Vivado build | done 12-10 (WNS +1.675, WHS +0.010); HW-SB3 on the locked v2.1 src 12-14 (WNS +1.797, WHS +0.054; not programmed, superseded by HW-SB4); **HW-SB4** 12-14 (HW-SB3 + the PIT-width glue GEN / 'B'; WNS +1.659, WHS +0.063, sha256 22e70831…): programmed 12-14 and used for every 12-14 run (re-programmed 12-15, records/prog_bench_2026-12-15_hwsb4.out) | FPGA_BRINGUP HW-SB, HW-SB3, HW-SB4 |
| Board refusal test | PASS 12-10 | FPGA_BRINGUP HW-SB |
| 10BASE-T frame on the pins (DSLogic) | PASS 12-10 | records/eth1_2026-12-10.json |
| B1 SPI flash W25Q128 JEDEC ID | **PASS on HW-SB4 12-14**: EF 40 18 x4 (6347734). Pre-lock: PASS 12-11, 21/21 runs | records/spiflash_2026-12-14_hwsb4.json; records/spiflash1_2026-12-11.json |
| B1b W25Q128 data: erase, program, SFDP, read-back | **PASS on HW-SB4 12-14**: 22/22 (1 + 21 repeats), SR 00, SFDP 53 46 44 50, fresh bytes read back (6347734). Pre-lock: PASS 12-13, 21/21 | records/w25q_2026-12-14_hwsb4.json, records/w25q_repeats_2026-12-14_hwsb4/; records/w25q_2026-12-13.json |
| B2 SPI FRAM MB85RS64V: RDID + write / read-back | **PASS on HW-SB4 12-14**: RDID 04 7F 03 02, 22/22 (1 + 21 repeats), fresh bytes read back (e4e853c). Pre-lock: PASS 12-13, 21/21 | records/spifram_2026-12-14_hwsb4.json, records/spifram_repeats_2026-12-14_hwsb4/; records/spifram_2026-12-13.json |
| B3 I2C FRAM MB85RC256V: write + read-back | **PASS on HW-SB4 12-14 with the breakout's plain 10k** (the edge-paced feed): 23/23 (1 + capture + 21 repeats); capture judge PASS 93.5 kHz, UM10204 ok (2088ee7). History: PASS 12-13 pre-lock with 4.7k added (21/21, 97.4 kHz); FAILED 3x 12-13 on the plain 10k with HW-SB2's time-paced feed (+31 cycles a bit of SCL rise ran the feed out: a dropped push, TX-full; reproduced in simulation) -- the fix was the edge-paced feed (aa6fc0b, 1a7e722) | records/i2cfram_2026-12-14_hwsb4_10k.json, _10k_capture.json, records/i2cfram_repeats_2026-12-14_hwsb4/, captures/i2cfram_2026-12-14_hwsb4_10k.dsl; history: records/i2cfram_2026-12-13_*, captures/i2cfram_* |
| B4 DS18B20: ROM + Convert T + scratchpad | PASS on the pre-HW-SB4 bitstream a9ecd16f; engine unchanged in src since; rerun at the end if time allows. 12-13: ROM 28 8A 7A A9 11 00 00 30, CRCs ok, 22.19-22.25 C, 21/21 runs; palm series HOLD 40/40 (24.6 -> 33.9 C in 87 s), RELEASE 150/150 (31.9 -> 23.4 C in 329 s) | records/ds18b20_2026-12-13.json, records/ds18b20_repeats_2026-12-13/, records/ds18b20_palm_2026-12-13/ |
| B5 LAN8720A MDIO: ID + write / read-back | PASS on the pre-HW-SB4 bitstream a9ecd16f; engine unchanged in src since; rerun at the end if time allows. 12-13: PHY at address 1, ID 0007 / C0F1 (rev 1), 00AA written and read back, 0000 restored, 21/21 runs | records/lan8720_2026-12-13.json, records/lan8720_repeats_2026-12-13/ |
| B6 I2S tone to the PCM5102A | PASS on the pre-HW-SB4 bitstream a9ecd16f; engine unchanged in src since; rerun at the end if time allows. 12-13: first power-up from the Pico 3V3 alone (LED on, no short); capture judge 864 words at 48 kHz; the 1 kHz tone HEARD over a full 30.0 s loop. Fixed on the way: bench.py ended a LOOP run after 2 s when the program sends the PC nothing (drain hold) | records/i2s_tone_2026-12-13.json, records/i2s_tone_2026-12-13_heard.json, captures/i2s_tone_2026-12-13.dsl |
| B7 NEC IR TX: the whole frame on the 38 kHz carrier | **PASS on HW-SB4 12-14** (ab36531): the TSOP38238 decodes address 00 / FF, command 45 / BA from the chip's frame (121 units); carrier 1035 periods, mean 1579.99 cycles (want 1580 +- 6), 100 MHz capture; run4 at 10 MHz PASS too. The first three captures FAILED (probes misplaced; DSView threshold 3.3 V) and are kept | records/nec_carrier_full_2026-12-14_hwsb4_100m.json, _run4.json, captures/nec_carrier_full_2026-12-14_hwsb4_* |
| B7b NEC IR RECEIVE (the Pico 2 as the remote) | **PASS on HW-SB4 12-14** (c308710): the chip decoded 2 whole frames 00 / 45, none wrong; the witness capture shows 4 whole frames. Needed: 4.7k from TSOP OUT to 3V3 (B20's pull-down beat the TSOP's own pull-up), the Pico on GP14, ir_remote.py's PIO hang fixed. Runs 1-12 FAIL kept (Pico hung; no pull-up; legs swapped; a jumper on the receiver's GND row). Fault `badrepeat`: not yet run | records/nec_rx_2026-12-14_hwsb4.json, _run2_witness.json, captures/nec_rx_2026-12-14_hwsb4_run2_witness.dsl |
| B19 PIT width LOOPBACK (4 configs) | **PASS on HW-SB4 12-14, 4 / 4** (a4ff516): bin_s0 + sep_in_s2 passed live; val_s3 + sep_out_s2 chip records == sim_record byte for byte (their records' top-level FAIL is the old self-check line, information only since 81d6f3f) | records/pitw_lb_*_2026-12-14_hwsb4.json |
| B20 PIT width PICO SWEEP (6 configs) | **PASS on HW-SB4 12-14, 6 / 6** (69b99cf), Pico stall 0 | records/pico_width_2026-12-14_hwsb4/ |
| B21 V21-9 tier 1 LOOPBACK (11 configs) | **PASS on HW-SB4 12-14, 11 / 11** (dab7463) | records/tier1_lb_2026-12-14_hwsb4/ |
| B22 V21-9 tier 1 PICO FRAMES (6 configs) | **PASS on HW-SB4 12-14, 6 / 6** (69b99cf; the 3 DMA steps rerun with chained DMA, stall 0: 42f24c1) | records/pico_width_2026-12-14_hwsb4/, .../dma_chained/ |
| Not yet on hardware | **B26 the full loop (WS2812, filmed): built, sim-passed 12-15 (the B26 status row below); filming = the B26 sheet**, B8, B9, B9b, B10 (ACK run + the can_frames Pico runs), B11, B12, B13, B14, B15, B15b, B16, B17, B18, B23, B24, B25 (sensor on order); fault runs B7b badrepeat, B9 / B9b badstop + break. Sheets re-laid 12-15 (A5 row) | HW_BENCH §9 |
| B26 THE FULL LOOP (WS2812, the headline; fpga/host/loop_ws2812.py) | **Built, sim-passed 12-15** (fpga/sim/run_loop_ws2812.py, iverilog, 1 core, 0.05-0.06 GB): SNIFF PASS 7.3 min (the switchboard, PEER 23 = the b26 step; a SIM-ONLY mark of 3.8 M cycles, 1.2 x the measured PITDONE 2.98 M -- the config's 8.37 M mark runs ~17 min at ~8,800 cycles/s, the lock's 15 min killed it once): BIN 12.0 / 24.0 ticks, records 40..119 bit-exact vs the golden; the spec from the store alone: 3 pixels 003C00 3C0000 00003C, T0H 400 / T1H 800 / T0L 854 / T1L 452 ns, reset 300.9 us, the opening proof k = 7 (interval 1 >= 89.6 us). SPEAK PASS 0.5 min: the EXPORTED program (slots 24 / 24 / 27, image 0e4cbeca..., feed a1e2f40e...) in the switchboard with the stand-in still on J11 B20: the chip's frame on J11 A20 == the stand-in's bit for bit, 400 / 800 / 850 / 450 ns, latch 347 us. MUST-FIRES RED 0.5 min: mf_table (the width record's T0H moved to 0.20 us: the generator refuses), mf_flip (bit 5 flipped in the spec, generated + spoken: the judge reds on bit 5). The stand-in's phase is set (220 us): at its natural phase the capture opened mid-frame and the spec refused, correctly ("sniff again", pieces of 56 + 44 bits). REAL CHIP DATA: the B22 hardware store (dma_chained/pitw_t1_pico_ws2812_s1) decodes to the Pico's B22 frame 10E040 8020F0 33CC0F (loop_ws2812 selftest). Desk study (golden + decoder, 300 Pico phases): 58 % of sniffs give BIN + a whole frame (MANCHESTER 19 %, VAL 14 %: the Pico's fixed 76-cycle bit), hence `run --tries 6`. Not yet on hardware. Until it runs, the claim is: each half proven on hardware separately (sniff: B20 / B22; speak to real parts: B1-B3, B6, B7) | fpga/host/loop_ws2812.py, fpga/sim/run_loop_ws2812.py, progs/pitw_t1_pico_b26_s1, progs/loop_ws2812 (reference), sheet B26 |
| A1 six arms | DONE 12-10 (b3c2c92) | |
| A2 records (audit #6) | DONE 12-11 (4f8c3f5): bench.py / part_judges selftests ok | fpga/host/bench.py |
| A3 I2C FRAM MB85RC256V | DONE 12-11 (e52c1a4): arm PASS 2.6 min 0.05 GB; exported | progs/i2cfram |
| A3 LAN8720A MDIO / MB85RS64V / W25Q128 data | DONE 12-11 (8f42e6d): arms lan8720, spifram, w25q PASS together 4.4 min, 0.05 GB; exported | progs/lan8720, progs/spifram, progs/w25q |
| A3 DS18B20 whole transaction (2 phases, 1.0 s Convert T wait) | DONE 12-11 (94f0720): arm PASS 11.3 min, 0.05 GB; 25.0625 C, CRCs, all timing classes; exported | progs/ds18b20 |
| A7 LOOP mode: glue loop point | DONE 12-11 (e0fe01f); in the HW-SB2 bitstream (A14); on the board 12-13: the I2S tone looped a full 30.0 s | fpga/rtl/pe_bench_core.v |
| A7 10BASE-T looped (16 ms NLPs) | PASS 12-11 (e0fe01f): 3 frames over 2 wraps, FCS good, NLPs exactly 960,000 cycles apart; exported; runs on HW-SB2 | progs/10baset_loop |
| A7 I2S tone 48 kHz looped (PCM5102A PLL: no 8 kHz) | PASS 12-11 (e0fe01f): 287 words over 3 periods, sigrok 288; exported; on the board 12-13 (B6) | progs/i2s_tone |
| A9 CAN receive + OUR ACK (5 arms incl. +-1.5 %, bad CRC, stuff error) | PASS 12-11 (e0fe01f): ACK 28-38 cycles into the slot every good frame, none on a bad one; lane_cert form A certifies (max 48 m); exported; runs on HW-SB2 (glue forwards lane 1) | progs/can_ack |
| A10 RS-485 | PASS 12-11 (e0fe01f): DE leads by 1 bit, falls at the stop end, 12 frames looped back; exported; runs on HW-SB2 (lane 1 forward) | progs/rs485 |
| A11 UART receive 0 / +3 / -3 % + bad stop | PASS 12-11 (e0fe01f); exported | progs/uartrx |
| A13 INA233 PMBus + PEC | PASS 12-11 (a9a863d); exported | progs/ina233 |
| A13 WS2812 (T1L fix), DShot600, servo, clock out (HW-5) | PASS 12-11 (f3960dd); exported | progs/ws2812, dshot600, servo, clockout |
| A11 SPI target, Pico master (HW-6) | PASS 12-11 (e0243d2); exported; the Pico master must set MOSI bit 7 before CS (PIO script) | progs/spitgt |
| A12 USB: PP feedback + HI attach pin | PASS 12-11 (238b4d7): pins both ways on 200,254 cycles; in HW-SB2; enumeration = bench (B17) | progs/usb |
| A8 NEC whole frame on the carrier / IR receive | PASS 12-11 (ef20e15): 121 units, sigrok 00 / 45; receive decodes 00 / 45; exported | progs/nec_carrier_full, progs/nec_rx |
| A4 capture judge (any .dsl -> the program's judge) | DONE 12-11: selftest re-judges eth1 identically (2 bursts, FCS 3791d1c5, TP_IDL 18) | fpga/host/capture_judge.py |
| A5 wiring sheets | DONE 12-11 (20 sheets); **RE-LAID 12-15**: 29 sheets, every row in 1..63 with the Pico 2 in rows 2-21 (pin 1 at row 2 col c), parts in 23-56, the VCHECK block in 57-63; per setup one table in J11 order (HW_BENCH §8) + the row map + jumpers / resistors by row + DSLogic probes by row; every Pico sheet has its `mpremote cp` / `exec` lines and the order against `bench.py run`; 4.7k pull-ups where a weak driver meets the pads' pull-down (B7b, B10 TXD, B13); `wiring.py --check` checks the rows | fpga/host/wiring.py |
| A6 gate split + sim_run registration | DONE 12-11 (8049b98): GATE bench-core-fast PASSED 18.1 min; slow: 12/14 in 96.5 min + the 2 fixed PASS in 30.5 min (ef20e15). gate_fpga_synth's switchboard variant: written, UNRUN locally (no yosys; CI runs it) | fpga/sim/run_bench_core.py, test/gate_fpga_synth.py |
| A11 Pico scripts (vcheck, uart_sender, spi_master (PIO), i2c_target, can_frames, ir_remote, clock_check, window_peer, pulse_sweep) | written 12-11 / 12-14. ON THE BENCH: ir_remote.py (B7b PASS 12-14, after its PIO hang fix c308710), pulse_sweep.py (B20 / B22 PASS 12-14). Dry-run on the Pico 12-15: uart_sender.py. Fixed 12-15 on a desk-check, dry run pending: window_peer.py (a Pin() re-init after the StateMachine took B away from the PIO: every pass would be LATE), spi_master.py (MISO in_base Pin(MISO, Pin.IN)), clock_check.py (no edge = a clear stop, not a hang). Not yet run: can_frames, i2c_target (check IRQ_READ_REQ with mem= on the Pico), vcheck | fpga/bench/pico/ |
| A14 switchboard REBUILD (loop point, every-lane forward, USB pins, the src-tree line) | DONE 12-11 as HW-SB2 (e0fd313, src tree 6110f50, WNS +2.658, sha a9ecd16f...); programmed and used for every 12-13 run | FPGA_BRINGUP HW-SB2 |
| HW-7 window peer (Pico edges at set offsets) | PASS in sim 12-11 (see the commit): bench_progs.WindowPeer (run_window's x1 window [100, 300) on lane B = AB18, FALLTHROUGH ARM; a hit pulses SCK, a fired window raises MARK) swept 1 cycle apart by PEER 22 over both bounds: 160 passes, every one decided, 30 early / 51 hit / 32 late (+ no-B lates); bounds at the board pins A fall -> B fall: lo 118, hi 320 (derived 120 / 320 +- 4), a 2-cycle synchroniser band at hi (318 late, 319 hit). Judge (sim and DSLogic capture, capture_judge `window`): monotone up to the band, all three verdicts, verdicts inside the derived window; negative checks (a flipped verdict, no late) red. Bench: Pico window_peer.main(118, 320, 3, 20) = offsets 88 / 115 / 121 / 219 / 317 / 323 / 380; sheet B18. No glue change: runs on HW-SB2 | bench run pending (Nathan) |
| HW-15 +-5 % (run_recv's recovered receive on the bench) | PASS in sim 12-11 (see the commit): bench_progs.UartRec (recovered SHIFTINs on lane 1, 3 pushes a frame) at 0 / +-3 / +-5 % and +-7 %, bad stop (1 framing error), break (seen, pattern resumes); must-fire: plain uart_rx at +7 % red. Runs on HW-SB2 (all-lane RX). Exported | progs/uartrec |
| Phase B on hardware | 13 of 29 tests PASSED: on HW-SB4 (the locked v2.1 src) B1, B1b, B2, B3, B7, B7b, B19, B20, B21, B22; B4, B5, B6 PASS on the pre-HW-SB4 bitstream a9ecd16f; engine unchanged in src since; rerun at the end if time allows (Nathan's ruling). Open: see the 'Not yet on hardware' row | see section 2 |
| B19 / B20 v2.1 PIT width (EN_PITW: prescaler + width class) | **built, sim-passed (12-14); ON HARDWARE 12-14: B19 4 / 4, B20 6 / 6 PASS (rows above)**. Glue: GEN (LEVEL feed entries drive a table-bit-6 IN pad; nothing wired) + 'B' (the store to the PC) -> needs the rebuild **HW-SB4**. Sim arms (run_bench_core, 8 + 2 must-fires, 30.4 min, 0.05 GB): every chip record bit-exact vs the golden on the capture the chip saw; host judge green: lb_bin_s0 37.0 / 75.0 ticks (s 0), lb_val_s3 300 / 600 / Tmin 6000 (s 3), lb_sep_in_s2 BIN 40 / 61, lb_sep_out_s2 (b = 1.5 a) no width record, pico_bin_s0 600.0 / 1200.06 (s 0), pico_edge_in_s3 BIN 40 / 63, pico_edge_out_s3 (57 ticks) no width record, pico_below_s6 no claim (stage 0 refused the bus); must-fires (expected width + tol + 1 tick) RED on both. GATE bench-core-fast PASSED after the glue change (44.6 min, 0.06 GB; incl. pitw_lb_bin_s0 + pitw_lb_mf and the new refusals GEN2 / GENAB21 / GENUO / LVLMARK / LVLORDER / FBIT4 / BNOIMG). pico_ovf_s0 / pico_val_s1 (3 ms servo, 4.2 M-cycle captures): desk-checked on the golden only. Found: model/pit_pw_golden._band divides by zero when a = 0 ticks (a pulse narrower than one tick at s > 0, on a wire stage 0 does not refuse): reported to agent 1, not patched | progs/pitw_*, fpga/host/pitw.py, sheets B19 / B20 |
| D0 lock compare | DONE 12-14: logic changed (PIT only, EN_PITW); ports unchanged; D2 = a full rerun | section 4 |
| D1 sims + re-export + rebuild | DONE 12-14: fast + slow gates PASSED on d6b4fcc, 29 re-exports byte-identical in image / feed, HW-SB3 built (not yet programmed) | section 4, FPGA_BRINGUP HW-SB3 |
| D2-D4 | D2 IN PROGRESS on HW-SB4 (programmed 12-14): B1, B1b, B2, B3, B7, B7b rerun / run on it, plus the new B19-B22; B4, B5, B6 by Nathan's ruling (PASS on the pre-HW-SB4 bitstream a9ecd16f; engine unchanged in src since; rerun at the end if time allows); the rest open (the 'Not yet on hardware' row). Every record before HW-SB4 is a pre-lock rehearsal (src 6110f50 or earlier). D3, D4 open | |
