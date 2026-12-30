# Verification

Four kinds of evidence:

| layer | answers | where |
|---|---|---|
| simulation gates | does the RTL do what each protocol needs, judged by something we did not write | `test/`, `ci/run_gates.sh` |
| worst-case response-time analysis | can five lanes sharing one engine each meet their deadline, for every arrival pattern | `model/a2/` |
| formal proofs | equivalences (SymbiYosys), clock-domain crossing (yosys induction), engine timing (Lean 4) | `formal/`, `model/gate_cdc_qual.py`, `lean/JLane/` |
| FPGA bench | does the locked RTL work against real parts, judged from the wire | `fpga/bench/switchboard/` |

The rule across all four: a check counts only if it has been shown to fail.

## Protocols and evidence

**Simulation**: a gate in the test suite, run at 60 MHz against a peer model,
judged by a decoder outside the toolchain (sigrok where it has one), with planted
faults. **Timing analysis**: the protocol is one of the five rated lanes with a
pyRTA response-time bound, or is covered by its own Lean result. **FPGA bench**:
the locked chip against the real part; the record is in
[`fpga/bench/switchboard/records/`](../fpga/bench/switchboard/records/).

| protocol | simulation | timing analysis | FPGA bench, real part | result on the bench |
|---|---|---|---|---|
| UART TX 115200 | [`run_uarttx`](../test/run_uarttx.py) | rated lane | `uart_hello_2026-12-21_hwsb5_take1.json` | 7,696 / 7,696 lines exact from the capture, 0 framing errors |
| UART RX, ±3 % (±5 % with clock recovery) | [`run_uartrx`](../test/run_uartrx.py), [`run_recv`](../test/run_recv.py) | rated lane; timed-automata baud band | `uartrx_2026-12-15_hwsb5_*`, `uartrec_2026-12-15_hwsb5_*`, `uartrx230_2026-12-26_hwsb6_*` | every frame, 0 errors, at 115,200 and at 230,400 baud; bad stop bits and BREAKs flagged |
| SPI master, modes 0–3 | [`run_spiflash`](../test/run_spiflash.py), [`run_spimodes`](../test/run_spimodes.py) | rated lane (1 MHz) | `spiflash_2026-12-19_hwsb5.json`, `w25q_2026-12-19_hwsb5.json`, `spifram_2026-12-19_hwsb5_run2.json`, `spiflash_m3_2026-12-23_hwsb5.json`, `w25q_m3_2026-12-23_hwsb5.json` | W25Q128JV JEDEC ID, erase / program / SFDP / read back in mode 0 and mode 3, mode 3 judged from its capture; MB85RS64V read back |
| SPI target | [`run_spitgt`](../test/run_spitgt.py) | rated lane | `spitgt_2026-12-15_hwsb5_ok_run5.json`, `spitgt_1m_*`, `spitgt_m1_*`, `spitgt_m2_2026-12-23_hwsb5_ok.json`, `spitgt_m3_2026-12-23_hwsb5_ok.json` | Pico 2 as master: all four modes at 500 kHz; at 1 MHz, mode 0 (MISO) and mode 1 both ways (`spitgt_m1_1m_2026-12-24_hwsb5_ok.json`); each run judged from its capture |
| I²C, standard and fast mode | [`run_i2c`](../test/run_i2c.py), [`run_i2cread`](../test/run_i2cread.py) | rated lane | `i2cfram_2026-12-19_hwsb5.json` | MB85RC256V FRAM written and read back, every byte ACKed |
| SMBus / PMBus with PEC | [`run_smbus`](../test/run_smbus.py) | — | `ina233_*` | TI INA233: calibration written and read back, every PEC checked on chip |
| 1-Wire | [`run_onewire`](../test/run_onewire.py) | — | `ds18b20_2026-12-19_hwsb5.json`, `ds18b20_palm_2026-12-19/` | DS18B20: ROM and scratchpad CRCs valid; 190 / 190 runs of a warm-up / cool-down series |
| CAN receive with ACK, 500 kbit/s | [`run_can`](../test/run_can.py) | — | `can_ack_2026-12-19_hwsb5.json`, `can_frames_2026-12-19_hwsb5_*` | ACK in the ACK slot; bad-CRC and stuff-error frames refused; ±1.5 % bit rate received |
| RS-485 with driver enable | [`run_bench_core`](../fpga/sim/run_bench_core.py) | — | `rs485_2026-12-17_hwsb5_run5.json` | 12 / 12 frames; enable edges match the RTL to the cycle |
| USB low speed, device | [`run_usbrx`](../test/run_usbrx.py), [`run_usbaddr`](../test/run_usbaddr.py) and three more | Lean (USB-lane closures) | `usb_2026-12-20_hwsb5_run3.json`, `usb_desc8_2026-12-23_hwsb5.json`, `usb_live_2026-12-26_hwsb6_run7.json` | Windows enumerates the chip as a HID keyboard (address <!--claim:usb.address-->35<!--/claim-->, configured) and it types a <!--claim:usb.note_chars-->196<!--/claim-->-character note into Word, read back equal; the host took all <!--claim:usb.reports_taken-->392<!--/claim--> key reports (a press and a release per character). The 20 s capture, decoded by [`usb_ls_decode.py`](../fpga/host/usb_ls_decode.py), holds the whole enumeration and the first <!--claim:usb.capture_chars-->115<!--/claim--> characters: <!--claim:usb.capture_reports-->229<!--/claim--> / 229 key reports ACKed, <!--claim:usb.capture_crc_errors-->0<!--/claim--> CRC errors. Earlier runs: SETUP ACKed 3.6 bit times after its end of packet (limit 7.5) |
| 10BASE-T transmit | [`run_10baset`](../test/run_10baset.py) | — | `10baset_loop_2026-12-20_hwsb5_run3_p1p2swap.json` | 7,388 frames received by a PC network card, 0 receive errors; frame check sequence computed on chip |
| 10BASE-T two-way ping | [`run_eth_rx`](../fpga/sim/run_eth_rx.py) | — | `eth_ping_2026-12-27_*`, [notes](../fpga/bench/switchboard/records/eth_ping_2026-12-27_NOTES.md) | a Windows PC's ARP and ping requests answered through a stock switch: 5 of 6, 21 of 21 and 21 of 21; all 6 controls silent. The chip captures the request and builds and sends the reply; the PC decodes the capture and supplies the reply's bytes, about 0.3 s a ping. The one miss is unexplained |
| DMX512 | [`run_dmx`](../test/run_dmx.py) | — | `dmx_2026-12-20_hwsb5*.json`, `dmx_*_2026-12-21_*` | a stage light set to seven colours / modes from one image; BREAK 100 µs |
| I²S | [`run_i2s`](../test/run_i2s.py) | — | `am*_2026-12-22_*` | PCM5102A DAC; with DMX512 on a second lane, a <!--claim:i2s_dmx.steps-->10<!--/claim-->-step A-minor sequence, every note within 0.006 cents of design; <!--claim:i2s_dmx.capture_pass-->9<!--/claim--> of the steps' captures judged PASS; step 1's capture FAILed on one bounced DMX edge (148.5 ns against a 130 ns bound) |
| NEC IR, send and receive | [`run_nec`](../test/run_nec.py) | — | `nec_carrier_full_2026-12-19_hwsb5_run4.json`, `nec_rx_*` | 38 kHz carrier decoded by a TSOP38238; frames from a remote decoded, malformed repeats flagged |
| WS2812 | [`run_bench_core`](../fpga/sim/run_bench_core.py) | — | `ws2812_sk_*`, `loop_ws2812_2026-12-16/` | SK6812 stick lit; sniff, derive, speak back bit for bit |
| DShot600 | [`run_bench_core`](../fpga/sim/run_bench_core.py) | — | `dshot600_2026-12-20_hwsb5*.json` | a 4-in-1 drone ESC armed on the chip's frames; 180 / 180 bursts on the analyser |
| Servo PWM | [`run_bench_core`](../fpga/sim/run_bench_core.py) | — | `servo_2026-12-19_hwsb5.json` | SG90 swung and held; 1,000 µs pulses, 20,000 µs period |
| MDIO clause 22 | [`run_mdio`](../test/run_mdio.py) | — | `lan8720_2026-12-22_hwsb5.json` | LAN8720A PHY ID 0007 / C0F1 read; before the lock, register written and read back, 21 / 21 runs |
| JTAG IDCODE | [`run_jtag`](../test/run_jtag.py) | — | `jtag_2026-12-26_hwsb6_*` | a Pico 2 TAP: IDCODE 0x4BA00477 read 8 / 8; BYPASS and a wrong ID judged |
| SWD DPIDR | [`run_swd`](../test/run_swd.py) | — | `swd_2026-12-26_hwsb6_*` | a Pico 2 target: DPIDR 0x2BA01477, ACK OK, parity good, 8 / 8; bad parity, a wrong ID and a target left in JTAG mode all caught |
| PS/2, device to host | [`run_ps2`](../test/run_ps2.py) | — | `ps2_2026-12-26_hwsb6*.json` | a Pico 2 device: 218 / 218 frames; bad parity and bad stop bits flagged |
| IRIG-B + 1PPS | [`run_irig`](../test/run_irig.py) | — | `irig_2026-12-26_hwsb6.json` | day 340, 12:34:56 / :57 / :58 decoded off the wire; locked to a Pico 2's PPS in 12 cycles |
| Manchester TX | [`run_manch`](../test/run_manch.py) | — | `manch10_2026-12-26_hwsb6.json`, `manch1_2026-12-26_hwsb6.json` | 10 and 1 Mb/s: 106 / 106 and 90 / 90 frames; half bit 50.02 / 500.02 ns |
| Five rated lanes at once | [`run_bench_core`](../fpga/sim/run_bench_core.py) (arm `b3b`) | rated lanes | `b3b_2026-12-24_hwsb5.json` | all five lanes running together; <!--claim:five.uart_rx_paired-->64<!--/claim--> / <!--claim:five.uart_rx_frames-->64<!--/claim--> incoming UART frames paired, none dropped; off the pins, <!--claim:five.uart_tx_frames-->74<!--/claim--> outgoing UART frames, <!--claim:five.spi_master_frames-->251<!--/claim--> SPI master frames and <!--claim:five.spi_target_frames-->6<!--/claim--> SPI target frames; 7 of the 11 lines on the analyser (the board has 8 probe pins) |
| Four protocols in one program | [`run_four`](../fpga/sim/run_four.py) | — | `four_*_2026-12-27_*`, [notes](../fpga/bench/switchboard/records/four_2026-12-27_NOTES.md) | SPI flash ID, I²C memory write and read back, UART and a servo together; the servo's next pulse is decided on the chip by the byte the memory returned. Judged from the capture: 13 frames, all four right. Two runs with a loose ground failed and are listed |
| Protocol inference, blind | [`run_blind`](../fpga/sim/run_blind.py) | — | `blind_blind_2026-12-26_214518/`, `blind_blind_2026-12-27_075239/` | rules and code fixed first ([round 1](dev/BLIND_FREEZE.md), [round 2](dev/BLIND_FREEZE_2.md)); a Pico 2 draws each signal and seals the answer. Round 1: 37 of 40. Round 2, listener changed after round 1, new signals: 40 of 40. No wrong claim in either. The PC names the signal from the chip's captures; we chose the eight kinds |
| Protocol inference (unknown bus) | [`run_pit_rt`](../test/run_pit_rt.py), [`run_pit_s12`](../test/run_pit_s12.py) and four more | formal: with the pulse-width class off, the chip equals v2 | `pitw_*`, `loop_ws2812_2026-12-16/` | WS2812, DShot150 / 300 / 600 and SENT frames classified; real ESC, flight-controller and LED wires |

Every row is a program on the same RTL. JTAG, SWD, PS/2, MDIO, SPI flash, the
four SPI modes, I²C with a read, IRIG-B, DMX512, I²S, NEC IR and Manchester use
only the general instruction set; 10BASE-T and SMBus add the general CRC unit.
USB, CAN and clock recovery use dedicated receive hardware.
Limits per protocol (clock rates, feed rates, what is transmit-only) are in
section 1 below and in [`dev/TRACK0_PLAN.md`](dev/TRACK0_PLAN.md).

## Timing

The five rated lanes, in cycles at 60 MHz: period `T`, service time `C`
(measured), burst length `n` and spacing `t`, release jitter `J`, tolerated
response `D_tol`.

| lane | `T` | `C` | `n` | `t` | `J` | `D_tol` |
|---|---|---|---|---|---|---|
| UART-tx 115200 | 521 | 3 | 1 | 521 | 1 | 260 |
| SPI-master 1 MHz | 30 | 3 | 1 | 30 | 1 | 28 |
| I²C Fast-mode 397 kHz formula, 393.7 kHz sim, 370.4 kHz board | 54 | 3 | 1 | 54 | 2 | 18 |
| UART-rx 115200 | 5060 | 3 | 10 | 506 | 1 | 257 |
| SPI-target: MISO 1 MHz; MOSI capture 500 kHz | 480 | 3 | 8 | 60 | 1 | 21 |

Worst-case response times, per lane, under non-preemptive EDF:

```
r = {16, 12, 7, 15, 9}      min margin 14      bar ≥ 4
```

| | ours | pyRTA | bar |
|---|---|---|---|
| shipped `J = 1` | 13 | **14** — the published bound | PASS both |

The jitter term holds under a stated program condition: `d_min ≥ D* = 20 → J = 1`
(a lane whose actions are at least 20 cycles apart never waits on the shared
fetch port). It is measured and enforced by the assembler. Lean proves it on
the proof model only for programs that never arm, under premises it does not
discharge; for the shipped engine in general it has no proof (see the limits at
the end of this page). Removing a lane
can only help non-preemptive EDF, so the five-lane numbers bound every subset;
that is checked against pyRTA on all 31 subsets, every one of which fits the pins (80 lane–subset
pairs), with 0 disagreements. The whole analysis suite is green at 60 MHz,
<!--claim:a2.passed-->48<!--/claim--> of <!--claim:a2.total-->48<!--/claim--> gates, bound to commit <!--claim:a2.commit-->e085a56d<!--/claim--> (`model/a2_of_record.json`).

The assembler certifies the UART receive program down to 232
cycles per bit, which is up to about 258.6 kbaud at the 60 MHz design clock.
At 115,200 baud: 521 cycles per bit, with a 0.032% rate error.
230,400 baud needs 260 cycles per bit,
which is inside the certified range; it ran on the bench at 0 and ±3 %
(`uartrx230_2026-12-26_hwsb6_*`).

## 1. The gate suite

`ci/run_gates.sh` is the one entry point, run in CI on the integration branches in
<!--claim:gates.shards.head-->11<!--/claim--> shards: **<!--claim:gates.tag-->164<!--/claim--> gates at the `v2.2-lock` tag**, and
<!--claim:gates.head-->168<!--/claim--> on the branch head (added after the tag: the RTL-contract monitors,
`test/run_contracts.py`, the engine proof `model/gate_engine_proof.py`, this ledger's `model/gate_claims.py`, and the bit-layout gate `model/gate_encoding_doc.py`; the only changes under `src/` are the V2E7 and V2E8 fixes in `pe_engine.v`, docs/dev/V2_DEFECTS.md, and the layout step `Project.FillWireNotch` in `config.json`). <!--claim:gates.prepush.head-->80<!--/claim--> of them also run before every push
(`.githooks/pre-push`), and a red gate refuses the push. A complete GitHub run of
the suite is green on the tagged commit of `v2.2-lock` ([run <!--claim:ci.run_of_record-->49933070951<!--/claim-->](https://github.com/mrnathanhumphrey-droid/protocol-emulator-asic/actions/runs/49933070951), 12
of 12 jobs). Every number on this page is in the claims ledger, `docs/claims.json`,
computed from its source by `model/claims.py` and checked by `model/gate_claims.py`.

**Every check is tested by breaking the design.** At the `v2.2-lock` tag,
<!--claim:mutants.tag.planted-->240<!--/claim--> defects are planted in the RTL or the benches;
<!--claim:mutants.tag.killed-->233<!--/claim--> have a named gate that kills them, and <!--claim:mutants.tag.survivors-->7<!--/claim--> are declared
survivors, each with the reason no check should see it
(`model/gate_mutant_kills.py`). On the branch head, which adds one planted fault in a
test-side contract monitor (`M_CMON_DISP_UNREL`, `test/contract_mon.v`) and the three must-fires `M_FT_TMO_SCAN`, `M_FT_TMO_WIDE` (V2E7) and `M_V2E2_WIDE` (V2E8), the count is <!--claim:mutants.head.planted-->244<!--/claim--> planted,
<!--claim:mutants.head.killed-->237<!--/claim--> killed and <!--claim:mutants.head.survivors-->7<!--/claim--> survivors. A kill is confirmed by its failure message: drive an open-drain clock high instead of releasing it, and the
bus check must report the 2,680 cycles of hard-driven high the clean design does
not have.

**Every check is also stubbed.** `model/gate_meta.py` replaces each gate's check
with one that always passes and requires the gate to go red anyway, so a planted
fault that no longer exercises the real check is caught.

**Removing an independent judge turns its gate red.** sigrok decoders,
pyRTA, TChecker and IMITATOR each decide a verdict somewhere; removing each one
must turn its gate red, so no verdict falls back to our own arithmetic.

**Two simulators, cycle-exact at the pins.** Icarus Verilog and Verilator run
the same RTL on the same stimulus and must produce byte-identical traces of every
port on every cycle, over a corpus of protocol programs. This found two testbench
races that neither simulator could see alone.

**Protocol gates.** Each protocol program runs at 60 MHz against a peer model
written from the part's datasheet and is judged by a decoder outside the
toolchain (sigrok's where it has one: `spi`, `spiflash`, `i2c`, `jtag`, `swd`,
`ps2`, `mdio`, `dmx512`, `i2s`, `ir_nec`, `ook`; otherwise an independent decoder
or `zlib.crc32`). Each has a case that proves the judge is looking (a bad
parity, a corrupted CRC, an address nobody answers) and planted faults.

| protocol | limit, as measured |
|---|---|
| JTAG | TCK ≤ 1.5 MHz |
| SWD, MDIO | clock 488 kHz (sampled with the clock low) |
| SPI | SCK ≤ 1.5 MHz |
| I²C | 98.8 kHz standard mode, UM10204 minima measured off the bus; fast mode <!--claim:i2c.fast_khz.simulated-->393.7<!--/claim--> kHz in simulation, <!--claim:i2c.fast_khz.board-->370.4<!--/claim--> kHz on the bench with ~3.2 kΩ pull-ups (397 kHz by formula; not 400) |
| DMX512 | every edge within 2 cycles of its grid with a tight EDF deadline (E1.11 allows 4.8) |
| I²S | on the symbol-generator path, BCLK ≥ 238 kHz |
| IRIG-B | locks once to an external PPS; it does not re-lock every second |
| 10BASE-T | transmit: the host must feed a byte every 800 ns. Receive: short frames only (ARP and small pings, shown on the bench), captured on the chip and decoded by the PC, through a LAN8720 that turns the cable's signal into logic levels |
| CAN | receive and ACK only: no error frames, no error counters |
| UART RX | certified to 232 cycles per bit (≈ 258.6 kbaud); simulated across ±3 % baud error |

**The coverage sweep** reports every RTL point no simulation reaches, and each
uncovered point has a written reason. **Gate-level simulation:** the cocotb
suite runs on the hardened netlist in the GDS workflow.

## 2. Worst-case response-time analysis

Five lanes share one non-preemptive EDF scheduler. Each rated lane is modelled
from its protocol: period, measured service time `C = 3`, burst shape, and a
release jitter `J` derived from each program. The bound uses
inflated arrival counts `⌈(t + J_j)/T_j⌉` for every interfering lane.

- The **published bound is pyRTA's**, an independent real-time analysis library
  pinned by commit. Our own recurrence is a cross-check that may only be more
  pessimistic; a gate fails if it is ever smaller.
- At 60 MHz: response times `r = {16, 12, 7, 15, 9}` cycles for UART TX, SPI
  master, I²C, UART RX, SPI target; minimum margin 14 against a bar of 4.
- Removing a lane can only help non-preemptive EDF, so five-lane numbers bound
  every subset; checked against pyRTA on all 31 subsets, every one of which fits the
  pins (80 lane–subset pairs), 0 disagreements.
- UART conformance is also posed as a timed-automata query (TChecker, IMITATOR),
  which computes the tolerated baud band.
- **Per-program certificates.** The assembler computes each program's minimum
  action spacing and jitter, and `model/lane_cert.py` gives each lane a
  response bound; `model/gate_lane_cert.py` checks every program the assembler
  certifies (90), each under its own certificate. Every program with an
  open-drain clocked lane is also held to the SDA-hold gap rule, whether or
  not any lane is late: each release gap after a hold-loading dispatch must be
  at least the lane's response bound + 2 + the hold (23 cycles), so the hold
  never gates a pick (Lean `HoldInv.hold_invisible`, `HoldInv.gap_rule_chip`).
  A word the chip refuses (a clocked action with no bits, or a delay at or
  below the hold) stops the engine before it drives, so it loads no hold.
  Three stress images fail the rule and are not certified: `ckdense`,
  `ckhold_over`, `half_image`.
- The analysis suite runs <!--claim:a2.passed-->48<!--/claim--> of <!--claim:a2.total-->48<!--/claim--> gates green at 60 MHz, recorded against
  commit <!--claim:a2.commit-->e085a56d<!--/claim--> (`model/a2_of_record.json`; the re-certification at 60 MHz
  was 0e94f47a, and the record is re-bound whenever its inputs move).

## 3. Formal proofs

**Equivalence (SymbiYosys).** Three proofs run on every push
(`model/gate_formal_miters.py`), each lifted verbatim from the shipped RTL text,
with six mutants that must be refuted:
- the scheduler's tree-shaped five-way earliest-deadline select equals the
  serial loop it replaced;
- the flat AND-OR pick of the winner's head equals the indexed mux it replaced;
- with the pulse-width class switched off (`EN_PITW=0`), the inference tile's
  classifier stage equals v2's, every shared register equal every cycle.

Two more were run at the locks: a chip-wide split equivalence showing that with
`EN_PITW=0` everything outside that stage is v2, and a proof that with the CRC
unit switched off (`EN_CRC=0`) the chip is the pre-CRC RTL. Both predate the V2E7
and V2E8 fixes in `src/pe_engine.v`.

**The scheduler's and the fetch path's contracts, on the engine's Verilog
(k-induction, `model/gate_engine_proof.py`).** The Lean closures take facts about
the RTL as premises (`model/rtl_contracts.py`), each checked by a simulation
monitor. Twenty of them are also proved whole on `src/pe_engine.v` at the chip's
own parameters, for every program and every pin waveform in the scope below, with
no limit on run length:
- the dispatcher names only a live lane whose release time has come
  (`disp_released_only`), whose next word is loaded (`sched_bprime`), and it names
  one whenever such a lane is ready (`sched_names_ready`);
- the lane it names has the earliest deadline, compared as the RTL compares it, on
  16-bit wrapped keys (`edf_order`);
- an untimed `ARM` is never released (`untimed_unreleased`), and an edge acts only
  on a lane armed in an earlier cycle (`K10`);
- a lane is never flushed twice within 2 cycles (`K8`), and the prefetch slot never
  serves a halted lane (`slot_req_live`);
- at a FALLTHROUGH `ARM`'s edge the lane keeps its edge word if it is loaded and
  nothing else (`K1`, `K2`, `K3`), and a fetch in flight for it is killed and files
  nothing (`K5`);
- the port issues no fetch for a lane in the cycle its edge or its timeout flushes
  it (`K9`);
- the prefetch slot: when a request is raised, how long it lasts, whom it serves
  first, and what it may not overtake (`K12`, `K13`, `issue_at_capture`,
  `slot_fcfs_capture`, `slot_below_usb_rx`, `slot_traffic_iff_arm`), and no fetch past
  a branch (`no_fetch_past_branch`).

Seven more are proved in part, and the gate prints what each leaves out: `K11`,
`flag_gate`, `K4`, `K6`, `K7`, `pedge` and `slot_owe`.

*The discard at a timeout* (the property V2E7 broke): from a FALLTHROUGH `ARM`'s
timeout until the lane's next `ARM` of that kind is fetched, no word fetched as its
edge word is in either slot or in the buffer, none is in flight unless killed, and
none is still owed. So a lane that timed out cannot run the edge path's word.

This is an induction proof: 108 properties, 212 solver runs. Each step starts from
any state the proved properties allow, and the base checks 20 cycles from reset. 20
cycles is too short to reach a first timeout, so timeouts from reset are checked by
simulation (`test/run_ftflush.py`, `test/run_contracts.py`), not by this proof. The
gate also shows that 16 situations (a timeout with the edge word in each place it can
be, for one) are allowed by the assumptions, and that 45 faulty engines are refuted,
50 refutations in all, each at the property it breaks.

Scope, three premises: a lane past its release is under 24,576 cycles late unless a
`FLAG_WAIT` or an untimed `ARM` holds it (S1), a windowed `ARM` names one pin (S2),
and a recovered-receive bit is at least 16 cycles (S3). The gate checks all three on
every certified image.

**Clock-domain crossing (yosys induction, `model/gate_cdc_qual.py`).** No flop
changes on a raw strobe-qualified pin unless the synchronised strobe is up:
11,640 of 11,641 flop bits proven, the remaining one the declared synchroniser.
A second gate proves every one of the SRAM macro's 76 input bits is driven only
through registers.

**Lean 4 (`lean/JLane/`).** At the `v2.2-lock` tag: <!--claim:lean.files.tag-->151<!--/claim--> files and
<!--claim:lean.theorems.tag-->966<!--/claim--> published theorems checked by `model/gate_lean_build.py`; on the branch
head, <!--claim:lean.files.head-->180<!--/claim--> files and <!--claim:lean.theorems.head-->1,234<!--/claim--> (proof work after the tag; the only
RTL changes since are the V2E7 and V2E8 fixes). A model of the engine's fetch and
dispatch, placed the way the RTL places its slots. The closures below are stated
on this model; where it differs from the RTL is listed at the end of this page.
[LEAN_IN_PLAIN_WORDS.md](LEAN_IN_PLAIN_WORDS.md) gives the same on one page,
without Lean.
- For every program the lane certificate accepts (with prefetch slot 2 off),
  every live lane's writeback lands within the certificate's bound, and a
  waiting lane's next word is fetched in time; on ordinary programs and on
  programs with the USB lane (`wb_closeA_D_rel_t`, `head_rel_K6_t`,
  `wb_closeA_D_usb_t`).
- On a model of the RTL's own step (`runBPR6`: the slots placed as the RTL places
  them, lanes halting by timeout), the same three conclusions hold for programs
  with plain `ARM` edges, whether the head is held at the edge or empty until its
  refill (`closeA_joint_rel_t_PSH`), and with `FLAG_WAIT`
  (`closeA_joint_rel_t_PSHFO`). For `FLAG_WAIT`, that each acknowledgement's
  writeback happens is derived from a progress lemma; which writebacks count as
  acknowledgements is a premise (see the limits). Both closures take as scope
  that no lane parks (`hpk`). These two were proved after `v2.2-lock` (12-25). Each of their <!--claim:lean.premises.psh-->43<!--/claim--> and <!--claim:lean.premises.pshfo-->44<!--/claim--> premises is classed in
  `model/gate_lean_build.py` as one of: a certificate condition checked per
  image by `gate_lane_cert` (the restart terms at every plain edge, check 20p);
  an RTL contract with a monitor and a planted fault (`model/rtl_contracts.py`:
  <!--claim:contracts.head.present-->42<!--/claim--> of <!--claim:contracts.head.total-->42<!--/claim--> on the branch head; at the tag, <!--claim:contracts.tag.present-->12<!--/claim--> of the then
  <!--claim:contracts.tag.total-->29<!--/claim--> had their planted fault, the rest owed); or a scope condition
  (`hpk`, and for `_PSHFO` the compiler's acknowledgement obligation), listed
  under the limits below.
- `gate_lane_cert` evaluates the certificate conditions on each program's
  certified numbers. The step from those numbers to the premise as stated over
  a run is made by the certificate tool (`model/lane_cert.py`), not proved in
  Lean.
- The shipped dispatcher never spends a cycle on a lane whose next word is
  missing (`stall_free_bprime`).
- The scheduler premises are shown satisfiable together by one concrete
  scheduler (`sched_contract_sat`; `edf_sched_sat` with the EDF contract), and
  two premise pairs that cannot hold together are proved so
  (`global_names_ready_unsat`, `k11_prio_unsat`). That audit found ten earlier
  theorems vacuous; they were rewired. This covers the scheduler premises only,
  not a closure's whole premise set.
- Standard axioms only (`propext`, `Quot.sound`): no `sorry`, no `axiom`, no
  `native_decide`, no Mathlib. CI checks each published theorem's exact premise
  list (`model/gate_lean_build.py`).
- The certificate's numbers are checked against the theorems' numeric premises
  on all 90 programs the assembler certifies (`gate_lane_cert` check 13r): the
  window-scheme closure, the EDF closure (`K6Edf`), the grid route on K6
  (`K6Grid`, two programs) and the gap up to the next job's lateness
  (`K6GapL`, the five SPI-target programs) -- each on K6's armed run.
- A per-cycle Python twin of the Lean step is replayed against RTL traces on
  every push (`model/gate_replay_k6.py`).

## 4. FPGA bench

The locked `v2.2` source, unchanged (nothing under `src/` differs from the tag),
is built with a small glue design (`fpga/rtl/pe_bench_core.v`), the switchboard,
for an Artix-7 board at 60 MHz, the chip's own clock. The glue routes any chip
pin to any of eight board pins as input, push-pull or open-drain, and replays a
recorded host schedule into the chip. Changing protocol means loading a new
routing table and schedule over the UART, not a new build. The glue itself was
rebuilt as the bench grew (HW-SB to HW-SB6; HW-SB6 adds the live host feed USB
enumeration needs). The PASS records ran on <!--claim:bench.bitstreams-->7<!--/claim--> builds; HW-SB5 and
HW-SB6 are the `v2.2-lock` source, the earlier ones earlier RTL (v2.1-lock for HW-SB4).
Each record names its bitstream's SHA-256 and `src` tree, and the index below
lists every build.

1. **Simulation first.** Every bench program runs through the same glue in
   simulation (`fpga/sim/run_bench_core.py`) before it touches the board.
2. **A record per run.** `fpga/host/bench.py` writes a record that names the
   commit, the RTL tree, the bitstream's SHA-256 and its programming log, the
   image and feed hashes, and the chip's own verdict (its bytes, the readback,
   a judge for the real part's answers). Failures are kept.
3. **A capture judged from outside.** For most runs a logic analyser records the
   wire, and `fpga/host/capture_judge.py` decodes it (sigrok where possible) and
   judges it against the protocol's timing. USB low-speed captures are decoded
   by `fpga/host/usb_ls_decode.py` (NRZI, unstuffing, CRC5 and CRC16), which
   is independent of the chip's USB logic. A record is PASS only if the chip's
   verdict and every capture verdict pass. Where a judge rule was found wrong it
   was fixed with tests that must fail, and the old verdict stays in the record's
   history.

The results by protocol are in [Protocols and evidence](#protocols-and-evidence) above;
the index of every record in
[`fpga/bench/switchboard/records/INDEX.md`](../fpga/bench/switchboard/records/INDEX.md),
generated from the records by `fpga/host/records_index.py`; the status table and
test order in [HW_VALIDATION_PLAN.md](HW_VALIDATION_PLAN.md);
the wiring in [HW_BENCH.md](HW_BENCH.md). Examples of failures kept on record: an
I²C FRAM that failed three times on the breakout's own 10 kΩ pull-ups with an
older host feed; a DMX step judged RED on one bounced edge (148.5 ns against a
130 ns bound); a 10BASE-T capture judged FAIL on pad skew while the PC's network
card received every frame.

An earlier v1 run (I²C FRAM, DS18B20) is kept as a recorded witness in
`fpga/witness/`, re-checked by CI on every push: bytes against the program, the
part's answers, the timing windows, and the hash of the program that ran.

## Harden

Tiny Tapeout's flow (LibreLane 3.1.0rc1, release ttihp27a), GitHub `harden.yml`
[run <!--claim:harden.run-->52680396610<!--/claim-->](https://github.com/mrnathanhumphrey-droid/protocol-emulator-asic/actions/runs/52680396610) on commit <!--claim:harden.commit-->5b14b27<!--/claim-->, `v2.2-lock` plus the V2E7 and V2E8 fixes and the Metal2 notch fill: precheck and
gate-level test pass; <!--claim:harden.utilisation_pct-->61.39<!--/claim--> % utilisation at sign-off (the placer's target
density is 60 %); detailed route
43,771 → 0 violations; worst setup <!--claim:timing.setup_ns.slow-->+3.31<!--/claim--> / <!--claim:timing.setup_ns.typical-->+8.32<!--/claim--> / <!--claim:timing.setup_ns.fast-->+10.03<!--/claim--> ns and worst hold
<!--claim:timing.hold_ns.slow-->+0.090<!--/claim--> / <!--claim:timing.hold_ns.typical-->+0.103<!--/claim--> / <!--claim:timing.hold_ns.fast-->+0.063<!--/claim--> ns (slow / typical / fast corner), 0 violations at
60 MHz. Records: `model/timing_of_record.json`, `model/harden_of_record.json`.
The tool flow's own synthesis also runs in CI, to confirm that registers
duplicated for timing survive as separate copies; generic synthesis kept them
apart where the real flow merged them back, so the check runs on the real
flow's netlist.

## Found this way

- **Program byte 0 could not be read back.** The read pointer advanced in the
  cycle the read was requested, and byte 0 decides which pin lane 0 drives.
- **An open-drain clock was driven push-pull.** A peer stretching the clock would
  have met a short.
- **75 of the SRAM's 76 input bits had a raw path from an input pin**:
  metastability inside a black box no property can see into.
- **The usual I²C repeated START** does not wait for a target holding SCL low
  after its ACK; START lands with SCL low and the target reads data.
- **A test bench corrupted the program it loaded**: a peer running from reset
  read the load's own data as bus traffic and pulled three program bytes low.
- **Ten Lean theorems were vacuous**, resting on premises that cannot hold
  together; found by requiring every theorem's scheduler premises to be
  satisfiable together.
- **The timing certificate was one cycle optimistic** after a pin edge; found
  when its numbers were checked against the Lean premises.

## What is not yet proven or shown

- **The refill-spacing rule `D* = 20` has no general proof** for the shipped
  engine; it is measured. What Lean does prove:
  - after `v2.2-lock`, with the shipped dispatcher rule, on the proof model (`runBT6`,
    not the RTL step), `D* = 20` gives `J = 1` only for programs with no `ARM` at
    all, equal relative deadlines and every delay at least 20 (`dstar20_k6`). Its
    premises include the on-time certificate, the span fact (one writeback moves a
    lane's release by 20) and the run invariants, which it does not discharge.
    `gate_lane_cert` check 13e evaluates these premises and reports them, but
    they are not gated per image;
  - on a plain program (no `ARM`, no edge, no slot request, and the branch-1
    target premise `hbr1`) the port budget is proved to be 0 (`dstar_k6_b0`).
    The result carries to the RTL step while nothing is armed or halted, no
    lane parks and no watchdog fires (`head_rtl_of_k6`);
  - on an earlier dispatcher model, `D* = 20` given the response bound as a
    hypothesis (`dstar`), and without it at a spacing of 39 (`dstar39`).

  For programs that arm, and for unequal deadlines, no Lean result covers
  `D* = 20`. Measured on v1: zero stalls from d = 20 to 60, and the below-`D*`
  controls stalled. On v2 (`test/run_dstar_check.py`, rebuilt 12-24 in 98ff9b07):
  zero blocked cycles at every point from d = 20 to 60, and the controls with all
  five lanes at 19 and at 18 cycles do stall, so the instrument can see one. The
  three cells with all five lanes at exactly 20 give no reading yet (the bench's
  judge drops every release interval of one lane), so the script, run by hand and
  not in CI, still ends FAILED on that judge question, and the sweep's cells are
  not yet a committed record.
- **Programs that use prefetch slot 2** are outside the Lean closure.
- **The RTL-step closures assume no lane parks** (`hpk`). A clock-stretch park
  is possible on 9 of the certified images (18 of 186 image and slot-depth
  cases, all I2C or open-drain clocked lanes); those rest on the proof-model
  closures above, whose step differs from the RTL's at plain `ARM` edges. The
  certificate does check each park's timing on those images (check 20p: 138
  park rises and the 78 that also retire, into their successor and its refill;
  least margin 16 cycles), but no Lean closure covers them.
- **`FLAG_WAIT`'s obligation is the compiler's.** `closeA_joint_rel_t_PSHFO`
  assumes that each acknowledgement a `WAIT` needs is either a `POST` already
  written back before the `WAIT`'s cycle, or a setting lane whose next writeback
  in the wait window is the `POST`; a program-order fact the compiler must
  establish, not checked by the gates. `OBSERVE` moves neither flag count (two
  RTL contracts, each with a planted fault).
- **The Lean replay of RTL traces** runs on request only, and is
  to be re-run on the v2 RTL. Its record predates v2 (`gate_ln1_record` marks
  it stale). The Python twin of the Lean step is replayed against RTL traces on
  every push (`model/gate_replay_k6.py`). The twin has one term the Lean step takes
  as a premise instead: the port's scan passes over a lane flushed in the same
  cycle, which the engine proof covers (`K9`). The step-by-step comparisons between
  that twin and the Lean step (`model/diff_step_*.py`) are not in a gate.
- **The equivalence proofs compare the RTL with a build switch off against the
  earlier RTL.** The scheduler contracts of section 3 are proved on the RTL; there
  is no proof of the whole RTL against a specification.
- **On the bench, not yet:** a SENT sensor (SENT frames from a stand-in are
  classified). Five lanes at once ran on real parts with 7 of their 11 lines on
  the analyser; the full 11-line run needs a board with more probe pins.
- **The two-simulator corpus has not run at gate level**; the cocotb suite has.
