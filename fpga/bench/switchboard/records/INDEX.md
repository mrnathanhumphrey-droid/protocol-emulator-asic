# Bench records: index (B1..B25)

One row per bench test of `docs/HW_BENCH.md` §9. Paths are relative to this folder
(`fpga/bench/switchboard/records/`); captures are in `../captures/`. Nothing is deleted: superseded
runs and FAIL debugging runs stay as evidence and are listed as such.

**Verdicts.** A record's top-level `verdict` follows `capture_judge.VERDICT_RULE`: PASS only if the
chip verdict (`chip_verdict`: bench.py's own, from the PC's bytes, the readback and the part judge) and
every judged capture verdict (`capture_verdict`) pass. A record without a capture section is judged by
its chip verdict alone. Records re-judged on 12-15 keep the earlier verdict, its judge commit and a note
under `history`; the new judge's file sha256 is in `capture.judge` (or `judge` for a PIT-width record).
Below, "PASS (chip / capture)" gives both halves where a capture exists.

**Bitstreams** (`bitstream_sha256`, docs/FPGA_BRINGUP.md):

| Short | Build | sha256 | src tree |
|---|---|---|---|
| `3ad4e4df` | HW-SB5, the LOCKED v2.2 src (built 12-15) | 3ad4e4df790f8a2dc35b6a62c406a1cda56d28aef152e77932c24b7ef88befb8 | 1bc3a29 |
| `22e70831` | HW-SB4, locked v2.1 (12-14) | 22e70831249e6ef64c219476e43a091f579324a2b1536c96b6f76027e8b14f17 | d6b4fcc |
| `a9ecd16f` | HW-SB2 (built 12-11, run 12-13) | a9ecd16f598f2a5d8d9f99890792ce8cd81dd7300c4c8bbdab3c7fbce2548173 | 6110f50 |
| `db98509b` | HW-SB, the first switchboard (12-10) | db98509b87081664c17a19f909f4ced4a89fbda9aaaf9dbec03a7d6db7af005a | as a3/track0 |

## The tests

| Test | Program | Record(s) of record | Capture(s) | Bitstream | Verdict | Other records (superseded / FAIL debugging) |
|---|---|---|---|---|---|---|
| B1 SPI flash JEDEC ID | `spiflash` | `spiflash_2026-12-14_hwsb4.json` | - | `22e70831` | PASS (EF 40 18 x4) | superseded: `spiflash1_2026-12-11.json` (`db98509b`, PASS) |
| B1b W25Q128 data | `w25q` | `w25q_2026-12-14_hwsb4.json`, `w25q_repeats_2026-12-14_hwsb4/` (21) | - | `22e70831` | PASS 22/22 | superseded: `w25q_2026-12-13.json`, `w25q_repeats_2026-12-13/` (`a9ecd16f`, PASS 21/21) |
| B2 SPI FRAM MB85RS64V | `spifram` | `spifram_2026-12-14_hwsb4.json`, `spifram_repeats_2026-12-14_hwsb4/` (21) | - | `22e70831` | PASS 22/22 | superseded: `spifram_2026-12-13.json`, `spifram_repeats_2026-12-13/` (`a9ecd16f`, PASS 21/21) |
| B3 I2C FRAM MB85RC256V | `i2cfram` | `i2cfram_2026-12-14_hwsb4_10k.json`, `i2cfram_2026-12-14_hwsb4_10k_capture.json`, `i2cfram_repeats_2026-12-14_hwsb4/` (21) | `i2cfram_2026-12-14_hwsb4_10k.dsl` (on `_10k_capture.json`: PASS, 93.5 kHz, UM10204 ok) | `22e70831` | PASS 23/23 (capture run: PASS / PASS) | superseded (4.7k pull-ups, time-paced feed): `i2cfram_2026-12-13_4k7_capture.json` (capture `i2cfram_4k7_2026-12-13.dsl`, PASS / PASS), `i2cfram_repeats_2026-12-13/` (PASS 20/20), all `a9ecd16f`. FAIL debugging (12-13, 10k + a 47k by mistake, `a9ecd16f`): `i2cfram_2026-12-13_fail1_10k_only.json`, `i2cfram_2026-12-13_fail2_with_4k7.json`, `i2cfram_2026-12-13_capture1.json`, `i2cfram_2026-12-13_capture2.json`, `i2cfram_2026-12-13_capture3.json` (all FAIL: TX-full, a dropped push). Their captures, linked 12-15 (no record pointed to them): `_capture1.json` <- `i2cfram_fail_2026-12-13.dsl`, `_capture2.json` <- `i2cfram_fail2_2026-12-13.dsl` (both hold SDA only, on probe 0: SCL was not captured, so the capture judge cannot decode them; FAIL / FAIL), `_capture3.json` <- `i2cfram_fail3_2026-12-13.dsl` (FAIL / FAIL: sigrok event 21 reads data A1 where 10 is due; t_BUF 4650 ns < 4700) |
| B4 1-Wire DS18B20 | `ds18b20` | `ds18b20_2026-12-13.json`, `ds18b20_repeats_2026-12-13/` (20), `ds18b20_palm_2026-12-13/` (190 runs + 2 series) | - | `a9ecd16f` | PASS 21/21; palm series 190/190 | on the pre-HW-SB4 bitstream; the engine is unchanged in src since (only a comment line); rerun at the end if time allows |
| B5 MDIO LAN8720A | `lan8720` | `lan8720_2026-12-13.json`, `lan8720_repeats_2026-12-13/` (20) | - | `a9ecd16f` | PASS 21/21 | on the pre-HW-SB4 bitstream; the engine is unchanged in src since (only a comment line); rerun at the end if time allows |
| B6 I2S tone PCM5102A | `i2s_tone` | `i2s_tone_2026-12-13.json`, `i2s_tone_2026-12-13_heard.json` | `i2s_tone_2026-12-13.dsl` (on `i2s_tone_2026-12-13.json`: PASS, 864 words) | `a9ecd16f` | PASS (capture run: PASS / PASS); heard over a 30 s loop | on the pre-HW-SB4 bitstream; the engine is unchanged in src since (only a comment line); rerun at the end if time allows |
| B7 NEC IR TX, whole frame | `nec_carrier_full` | `nec_carrier_full_2026-12-14_hwsb4_100m.json`; also `nec_carrier_full_2026-12-14_hwsb4_run4.json` (10 MHz) | `nec_carrier_full_2026-12-14_hwsb4_100m.dsl` (PASS: 1035 carrier periods, mean 1579.99 cycles; TSOP decodes 00 / FF / 45 / BA); `nec_carrier_full_2026-12-14_hwsb4_run4_10mhz.dsl` (PASS) | `22e70831` | PASS (PASS / PASS), both | FAIL debugging (kept by ab36531): `nec_carrier_full_2026-12-14_hwsb4.json` (run 1, probes misplaced; `..._run1_probes_misplaced.dsl`), `nec_carrier_full_2026-12-14_hwsb4_run2.json` (DSView threshold 3.3 V; `..._run2_threshold33.dsl`), `nec_carrier_full_2026-12-14_hwsb4_run3.json` (threshold 3.3 V; `..._run3_threshold33.dsl`): each chip PASS / capture FAIL = FAIL. Re-judged 12-15: their top-level verdict had stayed bench.py's PASS; run 2's capture was not linked; every `capture.file` held DSView's file name (kept as `dsview_file`) |
| B7b NEC IR receive | `nec_rx` | `nec_rx_2026-12-14_hwsb4.json` (2 frames 00 / 45); `nec_rx_2026-12-14_hwsb4_run2_witness.json` (the witnessed run) | `nec_rx_2026-12-14_hwsb4_run2_witness.dsl` (on `_run2_witness.json`: PASS, 4 whole frames 00 / FF / 45 / BA at the chip's 140.6 us step, a 5th cut by the capture's end; linked 12-15) | `22e70831` | PASS; witnessed run PASS / PASS | FAIL debugging (c308710): `nec_rx_2026-12-14_hwsb4_run1_pico_hung.json`, `_run2.json`, `_run3.json`, `_run4_flipped.json`, `_run5_newrx_aim.json`, `_run6_aimed.json`, `_run7.json`, `_run8_nopullup.json`, `_run9_pullup_unarmed.json`, `_run10_pullup.json`, `_run11_pullup.json`, `_run12_touching_jumper39.json`. `../captures/nec_rx_idle_selftrigger_2026-12-14.dsl` has no record (an idle self-trigger: one 100 ns spike, not IR). Pico and reload logs: `nec_rx_2026-12-14_hwsb4_logs/`. The 'badrepeat' fault run: not yet run |
| B8 10BASE-T into a PC | `10baset_loop` | step 1 only: `eth1_2026-12-10.json` (eth_capture_judge's format: the frame on the pins) | `eth1_2026-12-10.dsl` (PASS: 2 frames, FCS 3791d1c5, TP_IDL 18) | `db98509b` | step 1 PASS | the MagJack + PC NIC + Wireshark step: not yet run |
| B9 UART receive 0 / +-3 % | `uartrx` | - | - | - | not yet run | capture judge: `uartrx` (the line's bit time vs the asked baud, the bytes) |
| B9b UART receive, clock recovery | `uartrec` | - | - | - | not yet run | capture judge: `uartrec` |
| B10 CAN receive + ACK | `can_ack` | - | - | - | not yet run | no capture judge: the chip record is the verdict |
| B11 RS-485 with DE | `rs485` | - | - | - | not yet run | capture judge: `rs485` (DE lead / lag, the message on DI and RO) |
| B12 SPI target, Pico master | `spitgt`, `spitgt_1m`, `spitgt_m1` | mode 0, 500 kHz: `spitgt_2026-12-15_hwsb5_ok_run5.json`; 1 MHz (MISO only): `spitgt_1m_2026-12-21_hwsb5_ok.json`; mode 1, 500 kHz: `spitgt_m1_2026-12-21_hwsb5_ok_rerun.json` | `spitgt_2026-12-15_hwsb5_ok_run5.dsl`, `spitgt_1m_2026-12-21_hwsb5_ok.dsl`, `spitgt_m1_2026-12-21_hwsb5_ok_rerun.dsl` (each PASS: 6 frames, the bytes, PICO_SPI_SCK) | `3ad4e4df` | PASS 3/3 (PASS / PASS each; 6/6 transactions) | 12-23 `spitgt_1m` reruns, all chip PASS 6/6: `spitgt_1m_2026-12-23_hwsb5_run1_fail.json` (FAIL / FAIL: a bent 330 ohm on SCK, 2-5 SCK edges a frame); `spitgt_1m_2026-12-23_hwsb5_run2_100mhz.json` (PASS / FAIL, capture `..._run2_100mhz.dsl`: SCK low 480 ns < 500); `spitgt_1m_2026-12-23_hwsb5_run3_500mhz_pico_jitter.json` (PASS / FAIL, capture `..._run3_500mhz_pico_jitter.dsl`, renamed from `_ok` 12-23: SCK low 490 ns, a 996 ns period) -- runs 2 and 3 are the PICO's 150 MHz / 37.5 fractional divider (SCK phases 37 / 38 clocks), not the chip; `machine.freq(160_000_000)` makes the 1 MHz divider exact (40). Run 2's `capture.file` pointed at the then-`_ok.dsl` name; corrected 12-23 to `_run2_100mhz.dsl` (its sha256 9c7d3961... is that file). Also: `spitgt_2026-12-15_hwsb5_ok.json` .. `_run4`, `spitgt_2026-12-21_hwsb5_ok.json`, `spitgt_m1_2026-12-21_hwsb5_ok.json` (FAIL), faults `_fast`, `_fast_run2`, `_glitch`. 12-23 modes 2 / 3 (500 kHz, capture-decided): **`spitgt_m2_2026-12-23_hwsb5_ok.json` PASS / PASS** (capture `spitgt_m2_2026-12-23_hwsb5_ok.dsl`: SCK 1 at all 6 CS falls, margin 890 ns from the falls) and **`spitgt_m3_2026-12-23_hwsb5_ok.json` PASS / PASS** (`spitgt_m3_2026-12-23_hwsb5_ok.dsl`, margin 870 ns from the rises); `spitgt_m2_2026-12-23_hwsb5_run1_fail.json` (FAIL: TX-full, MISO FFFF on the Pico, 0/6) and the mode-0 control `spitgt_2026-12-23_hwsb5_control.json` (the same FAIL), then `spitgt_2026-12-23_hwsb5_control2.json` (PASS, 6/6, capture `spitgt_2026-12-23_hwsb5_control2.dsl` not attached). CAUSE of the two FFFF runs (Nathan 12-23): the SCK line OPEN -- Pico GP18 -> row 24 -> 330 ohm -> row 27, the resistor not seated after the board was re-wired; confirmed by the capture (row 27 flat, 0 edges for 200 ms) and by control2 passing 6/6 once it was re-seated. The 12-23 records carry no `bitstream_sha256` (run from a worktree without the .bit) |
| B3b five-lane contention on the bench | `b3b` | - | - | - | not yet run (sim-passed 12-23, PENDING-CAPTURE until the capture judge) | capture judge: `b3b` (target MISO, master frames, UART tx / rx lines); part judge `b3b_rx` (a missing lane-4 payload passes only under the chip's RX-drop flag, status bit 6: Nathan 12-23). 7 of b3b's 11 lines routed: the board has only J11 + the SD sniffer (8 pins); the full 11-line run (a wider glue) waits on a possible PA-200T board |
| B13 INA233EVM PMBus | `ina233` | - | - | - | not yet run | no capture judge: the chip record is the verdict |
| B14 WS2812B stick | `ws2812` | - | - | - | not yet run | capture judge: `ws2812` |
| B15 ESC DShot600 | `dshot600` | - | - | - | not yet run | capture judge: `dshot600` |
| B15b ESC / servo PWM | `servo` | - | - | - | not yet run | capture judge: `servo` |
| B16 board clock accuracy | `clockout` | - | - | - | not yet run | capture judge: `clockout` (streamed; ppm vs the analyser's timebase) |
| B17 USB keyboard | `usb` | - | - | - | not yet run | no capture judge: the chip record and the host's enumeration are the verdict |
| B18 WINDOW peer | `window` | - | - | - | not yet run | capture judge: `window` |
| B19 PIT width loopback | `pitw_lb_bin_s0`, `pitw_lb_val_s3`, `pitw_lb_sep_in_s2`, `pitw_lb_sep_out_s2` | `pitw_lb_bin_s0_2026-12-14_hwsb4.json`, `pitw_lb_val_s3_2026-12-14_hwsb4.json`, `pitw_lb_sep_in_s2_2026-12-14_hwsb4.json`, `pitw_lb_sep_out_s2_2026-12-14_hwsb4.json` | - | `22e70831` | PASS 4/4 (every width record == sim_record) | `val_s3` and `sep_out_s2` were written FAIL at 2088ee7 by the self-check, then a pass criterion; 81d6f3f made it information only and a4ff516 reported them PASS. Re-judged 12-15 offline from their stored store (`capture_judge.py rejudge-pitw`): FAIL -> PASS, the old verdict and problems in `history` |
| B20 PIT width Pico sweep | `pitw_pico_*` | `pico_width_2026-12-14_hwsb4/pitw_pico_bin_s0.json`, `_edge_in_s3.json`, `_edge_out_s3.json`, `_ovf_s0.json`, `_val_s1.json`, `_below_s6.json` (+ the Pico logs `pico_*.log`) | - | `22e70831` | PASS 6/6 | - |
| B21 tier 1 loopback | `pitw_t1_lb_*` | `tier1_lb_2026-12-14_hwsb4/` (11 records) | - | `22e70831` | PASS 11/11 | - |
| B22 tier 1 Pico frames | `pitw_t1_pico_*` | `pico_width_2026-12-14_hwsb4/pitw_t1_pico_sent_s0.json`, `_sent_s6.json`; `pico_width_2026-12-14_hwsb4/dma_chained/pitw_t1_pico_ws2812_s1.json`, `_dshot300_s0.json`, `_dshot300_s2.json`, `_dshot150_s3.json` (+ logs) | - | `22e70831` | PASS 6/6 (Pico stall 0) | superseded: `pico_width_2026-12-14_hwsb4/pitw_t1_pico_ws2812_s1.json`, `_dshot300_s0.json`, `_dshot300_s2.json`, `_dshot150_s3.json` (PASS, but the Pico's DMA stalled once: 69b99cf's rule, not counted until explained; rerun with chained DMA, stall 0, 42f24c1) |
| B23 tier 1 on a real ESC | `pitw_t1_part_esc300_s2`, `pitw_t1_part_esc150_s3` | - | - | - | not yet run | no capture judge: the chip record is the verdict |
| B24 tier 1 on a real WS2812B | `pitw_t1_part_ws2812_dout_s1` | - | - | - | not yet run | no capture judge: the chip record is the verdict |
| B25 tier 1 on a real SENT sensor | `pitw_t1_part_tle4998_s6` | - | - | - | not yet run | no capture judge: the chip record is the verdict |

Not indexed: `prog_bench_2026-12-15_hwsb4.out` (untracked; today's programming output, not a run record).

## How a capture joins a record

Copy DSView's `.dsl` into `../captures/` under a descriptive name, then
`python fpga/host/capture_judge.py <that .dsl> <config.json> --record <the run's record>`.
The judge refuses a capture outside the repo (the record must link the repo path) and a second capture
for a record that already holds one (`--replace-capture` moves the old link to `history`). To re-judge a
stored record with the current judge: `capture_judge.py rejudge <record> [--capture <repo .dsl>]`; a
PIT-width record: `capture_judge.py rejudge-pitw <record>`.
