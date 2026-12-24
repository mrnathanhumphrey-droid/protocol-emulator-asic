# FPGA bring-up: the pre-run step

Board: Puzhi PA100T-EDU (xc7a100tfgg484-2). The board clock is set in `fpga/board.yaml` and nowhere else.

## ⛔ No board session on a pre-F1.5 bitstream (Wilson 11-09)

Every bitstream built before F1.5 has the board glue loading **v1's 256 bytes with no MAGIC**. The v2 chip refuses that load (CONFIG_ERR), so the board sits silent. F1.5 sizes the glue from `PE_STORE_BYTES` and regenerates the board images as v2. Only a bitstream built after it is worth taking to the bench.

## The rule (bundle F1, Wilson 11-09)

**Before any board session, the full Vivado build runs on Nathan's machine. Its WNS and WHS go in the table below.**

- CI's `test/gate_fpga_synth.py` only proves the build parses, elaborates and maps (Yosys `synth_xilinx`, all three variants). It doesn't check timing, and it never runs Vivado.
- A negative WNS or WHS is a failed build: `build.tcl` exits non-zero and writes no bitstream.
- A board session never runs a bitstream that has no row here.

## The store

**The board runs the chip's own store** (Wilson 11-09). `MEM_TYPE` stays at the chip's default, `"sram"`, and no store define is set.
- The arbitration, the one-entry write buffer and its forwarding, and the buffer-read slot in `pe_store.v`'s sram arm are the code that tapes out.
- Only the RAM core differs:
  - The TT flow's `PE_SRAM_MACRO` binds the IHP `RM_IHPSG13_1P_256x32_c2_bm_bist` macro.
  - Here, the inline core is that macro's behaviour.
- The inline core was compared against the PDK's `RM_IHPSG13_1P_core_behavioral_bm_bist.v` (cmos5l, identical to the g2 copy):
  - a write holds `dout`;
  - a read registers `mem[a]`, a one-cycle latency;
  - the macro's write-through needs WEN and REN together, which the store never issues;
  - neither has a reset.
- `test/gate_fpga_synth.py` asserts that this arm was built. It is red if `PE_MEM_FLOPS` or `PE_SRAM_MACRO` reaches this build.

## The command (admin PowerShell, from the repo root)

```powershell
# UART bring-up (default)
& C:\AMDDesignTools\2026.1\Vivado\bin\vivado.bat -mode batch -nojournal -source fpga/pa100t/build.tcl
# 1-Wire on J11
& C:\AMDDesignTools\2026.1\Vivado\bin\vivado.bat -mode batch -nojournal -source fpga/pa100t/build.tcl -tclargs ow
# I2C FRAM on J11
& C:\AMDDesignTools\2026.1\Vivado\bin\vivado.bat -mode batch -nojournal -source fpga/pa100t/build.tcl -tclargs i2c
# USB device on J11 (+ the soft-attach pin on SD DAT0)
& C:\AMDDesignTools\2026.1\Vivado\bin\vivado.bat -mode batch -nojournal -source fpga/pa100t/build.tcl -tclargs usb
```

To read the result:

```powershell
Select-String vivado.log -Pattern 'PE_FPGA: setup WNS'      # vivado.log lands where Vivado was started
Select-String fpga\build\pa100t\timing_summary.rpt -Pattern 'WNS\(ns\)' -Context 0,2
```

The output folder is `fpga/build/pa100t`, `pa100t_ow`, `pa100t_i2c` or `pa100t_usb`.

## The USB build against the chip (Wilson 11-14)

**On the board the USB outputs are 1 cycle later than the chip's, and the inputs 0** —
`model/fpga_consts.usb_out_lat()` / `usb_in_lat()`, read from the glue's `USB_OUT_LAT` and checked
by `fpga/sim/run_fpga_usb.py`. Every WITNESS (hw) comparison subtracts them. The board's handshake
response is the chip's +60/61 plus 1, i.e. **+61/62 against the 78-cycle arming deadline**
(`lane_cert.arm_premise_bounds`), still inside. D+, D− and their output enables register on the
same edge in the glue; the routed-netlist check of that is owed with the VBUS rebuild.

## The record

| date | commit | variant | clock | WNS (ns) | WHS (ns) | LUT / FF | bitstream | note |
|---|---|---|---|---|---|---|---|---|
| 2026-12-09 | **HW-1 v2 bring-up (src afe13ff)** | UART | **60 MHz** | +2.466 | +0.076 | 11,068 / 4,487 | `fpga/build/pa100t/pa100t_top.bit` (sha256 dcd86c16b50563df…) | **The first v2 bitstream, bring-up only: rebuilt after the RTL lock.** Built at 1 core (`general.maxThreads 1`), 9 min, 4.1 GB peak for the whole process tree. **Bench 12-09:** programmed over JTAG (IDCODE 0x13631093, startup status HIGH); clock locked and heartbeat on the LEDs; `fpga/host/load.py COM3 fpga/images/uart_rx_board.hex` answered `K`, and with `--corrupt` answered `E`. |
| 2026-12-10 | **HW-SB bench switchboard (`a2/bench`, src as `a3/track0`)** | UART | **60 MHz** | +1.675 | +0.010 | 12,081 / 5,315 | `fpga/build/pa100t_bench/pa100t_bench.bit` (sha256 db98509b87081664…) | **The switchboard (docs/dev/BENCH_SWITCHBOARD.md), one bitstream for every bench protocol.** Built at 1 core, 11 min, 4.0 GB peak. Pad check green on all 8 pads (site, LVCMOS33, PULLDOWN, DRIVE 8, SLOW, one IOBUF, T only from `u_core/pad_oe_q[i]`); 0 critical warnings. Hold slack is thin (+0.010 ns) but met. Simulation gate `fpga/sim/run_bench_core.py` PASSED first (spiflash, 10baset, 5 must-fires). **Bench 12-10:** JTAG IDCODE 0x13631093, DONE high; `fpga/host/bench.py refusals COM6` PASS (good load K; G with no table, bad R checksum, PP on AB21, IN on chip pin 9, two board pins into one input, bad F checksum all E; good R / F then K and read back as sent). **10BASE-T through the switchboard:** `bench.py run` x87 in 60 s, every run K / ended / no underrun, TX-full or late push; a DSLogic capture (250 MHz, TD+ = J11 A20, TD- = SD CLK AA20) judged by `fpga/host/eth_capture_judge.py` with run_10baset's own judges: 2/2 frames, all 60 bytes, FCS 3791d1c5 (= the simulation's), non-vacuity, TP_IDL 18 cycles, half-bit 48/52 ns, bit 100 ns. Record `fpga/bench/switchboard/records/eth1_2026-12-10.json`, capture `fpga/bench/switchboard/captures/eth1_2026-12-10.dsl`. |
| 2026-12-11 | **HW-SB2 bench switchboard rebuild (commit e0fd313; src tree 6110f50, glue tree eacd546)** | UART | **60 MHz** | +2.658 | +0.040 | 12,144 / 5,384 | `fpga/build/pa100t_bench/pa100t_bench.bit` (sha256 a9ecd16f598f2a5d…) | Adds the glue's loop point, every lane's RX forwarded to the PC, and the USB pins (PP read-back, HI attach pin 12). 1 core, 7.2 min, 4.0 GB peak; pad check green on all 8 pads; 0 critical warnings. Replaces HW-SB on the bench; programmed 12-13 (`program.tcl bench`: IDCODE 0x13631093, End of startup status HIGH) and used for bench tests B1b-B6. |
| 2026-12-14 | **HW-SB3 bench switchboard on the LOCKED v2.1 src (commit 33d4809; src tree d6b4fcc = v2.1-lock, glue tree 1a10781)** | UART | **60 MHz** | +1.797 | +0.054 | 13,047 / 5,484 | `fpga/build/pa100t_bench/pa100t_bench.bit` (sha256 5e4841138762e1f3…) | Phase D1 (docs/HW_VALIDATION_PLAN.md §4): the first switchboard on the locked chip, with the edge-paced feed glue (PACE, BENCH_SWITCHBOARD §2c). Built as HW-SB2 was (fpga/bench/switchboard/build.tcl, Vivado 2026.1 batch, maxThreads 1, 1 core, 5 GB job cap): 5.2 min, 4.10 GB peak; no uncommitted file under src / fpga/rtl / fpga/bench/switchboard; pad check green on all 8 pads (site, LVCMOS33, PULLDOWN, DRIVE 8, SLOW, one IOBUF, T only from `u_core/pad_oe_q[i]`); 0 critical warnings. Sim gates first on the same src: GATE bench-core-fast PASSED, GATE bench-core-slow PASSED (first single clean slow run). Build log kept as `fpga/build/pa100t_bench/vivado_hwsb3.log` (for `bench.py run --build-log`); the HW-SB2 bit kept as `fpga/build/pa100t_bench/pa100t_bench_hwsb2.bit` (sha256 a9ecd16f…). **Not yet programmed.** |
| 2026-12-14 | **HW-SB4 bench switchboard on the LOCKED v2.1 src (commit 54659d2; src tree d6b4fcc = v2.1-lock)** | UART | **60 MHz** | +1.659 | +0.063 | 13,141 / 5,526 | `fpga/build/pa100t_bench/pa100t_bench.bit` (sha256 22e70831249e6ef6…) | HW-SB3 plus the PIT-width glue (GEN pulse generator on a looped-back pad, the 'B' store-readback command; BENCH_SWITCHBOARD §2d/§2f, commit 5b944b3). Every earlier config is byte-identical (GEN / LEVEL use bits HW-SB3 refused). Built as HW-SB3 was (build.tcl, Vivado 2026.1 batch, 1 core, 5 GB job cap): 5.7 min, 4.11 GB peak; pad check green on all 8 pads; 0 critical warnings. Sim gate first: GATE bench-core-fast PASSED on the GEN / 'B' glue (44.6 min). Build log kept as `fpga/build/pa100t_bench/vivado_hwsb4.log` (for `bench.py run --build-log`); the HW-SB3 bit kept as `pa100t_bench_hwsb3.bit` (sha256 5e484113…). **D2 runs on HW-SB4** (supersedes HW-SB3 for the bench). **Not yet programmed.** |
| 2026-12-15 | **HW-SB5 bench switchboard on the LOCKED V21-9 = v2.2 src (commit 9ad90f8; src tree 1bc3a29 = af171d4's, glue tree acc7b8c = HW-SB4's)** | UART | **60 MHz** | +2.643 | +0.053 | 13,233 / 5,514 | `fpga/build/pa100t_bench/pa100t_bench.bit` (sha256 3ad4e4df790f8a2d…) | HW-SB4's glue, unchanged, on V21-9's src (Nathan locked it 12-15): `pe_pit_s12`'s width band without its tolerance term, plus the gap tests; one placement key in src/config.json (the ASIC flow's). Built as HW-SB4 was (build.tcl, Vivado 2026.1 batch, 1 core): built 2026-12-15 14:22, 5.7 min, 4.09 GB peak; no uncommitted file under src / fpga/rtl / fpga/bench/switchboard; pad check green on all 8 pads; 0 critical warnings. Build log kept as `fpga/build/pa100t_bench/vivado_hwsb5.log` (for `bench.py run --build-log`); the HW-SB4 bit kept as `pa100t_bench_hwsb4.bit` (sha256 22e70831…). **Programmed 12-15** (records/prog_bench_2026-12-15_hwsb5.out: IDCODE 0x13631093, End of startup status HIGH); supersedes HW-SB4 for the bench. The PIT-width configs were re-exported and sim-passed on this src (docs/HW_VALIDATION_PLAN.md §6, "V21-9 (locked 12-15)"). |
| 2026-11-14 | **USB (fd30263)** | USB | **60 MHz** | +1.664 | +0.078 | 9,619 / 3,504 | `fpga/build/pa100t_usb/pa100t_usbdev.bit` (sha256 e3770925d8191638…) | **The USB keyboard bring-up build** (Wilson 11-14, comms/USB_PIN_DELTA.md): `build.tcl usb`, image `usbdev_fpga.hex` = the certified `usbdev_dev.hex` (B = 8; **span closure on the flush run owed** -- Wilson 11-21, until `wb_close_spanF` lands). `usb_check` in the routed netlist: D+ B20, D- A20 (IOBUF), pull-up AB18 (OBUFT), all LVCMOS33 SLEW SLOW DRIVE 4, no PULLUP. Glue sim `fpga/sim/run_fpga_usb.py` and the 4-variant `gate_fpga_synth` green. Bench steps: the delta's §6. |
| 2026-11-10 | **F2 (48f512f)** | UART | **60 MHz** | +4.639 | +0.092 | 9,414 / 3,395 | `fpga/build/pa100t/pa100t_top.bit` (sha256 0b79eba89afac536…) | **The board at the chip's own clock** (MMCM ×6, VCO 1200, /20). Image `uart_rx_board.hex`, rebuilt from CLK_HZ (T 521), byte-identical to the chip bench's `test/uart_rx_image.hex`. Loader, 1-Wire, I2C and UART-rx sims green at 60 MHz; fpga-synth green. Supersedes F1.5 for the bench. |
| 2026-11-09 | **F1.5 (485fb29)** | UART | 50 MHz | +7.466 | +0.079 | 9,391 / 3,390 | `fpga/build/pa100t/pa100t_top.bit` (sha256 e6678fce27aa02fe…) | **First bitstream fit for the bench**: the glue loads the whole v2 store (512 bytes, MAGIC); sims green with exact load checks. 224 LUTs as memory (the RAM core plus the 512-byte boot ROM / PC buffer). |
| 2026-11-09 | F1 (work/fpga-f1, on 73a387a) | UART | 50 MHz | +6.970 | +0.078 | 9,335 / 3,388 | `fpga/build/pa100t/pa100t_top.bit` | **F1 as ruled: the chip's own "sram" store** (no store define). The RAM core maps to 176 LUTs of distributed RAM, not block RAM (its byte-mask merge reads the array asynchronously). |
| 2026-11-09 | F1 draft (1ea33ba) | UART | 50 MHz | +7.316 | +0.082 | 9,399 / 3,378 | superseded | Withdrawn draft with `PE_MEM_FLOPS` (the flop store). Kept for comparison. |
| 2026-11-09 | 73a387a + scratch | UART | 60 MHz | +4.586 | +0.069 | 9,406 / 3,383 | scratch only | **Not F1.** Trial for F2: scratch copy with MMCM ×6 and `clock_hz` 60 MHz, plus the F1 fixes. Not for board use. |
