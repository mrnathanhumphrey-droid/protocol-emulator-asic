# Documentation

Start with the first six. Everything in [`dev/`](dev/) is the design record and
working logs, dated and kept as written; where a number there differs from a page
here, the page here and the CI gates (`ci/run_gates.sh`) are current.

## Read first

| document | what it is |
|---|---|
| [ARCHITECTURE.md](ARCHITECTURE.md) | the engine, the lanes, the fetch port, the helper units, the inference tile, the physical design |
| [ISA.md](ISA.md) | image layout, header and action-word encodings, every opcode, the timing rules |
| [PROGRAMMING.md](PROGRAMMING.md) | writing, assembling and running a program, with worked examples |
| [VERIFICATION.md](VERIFICATION.md) | simulation gates, worst-case response-time analysis, formal and Lean proofs, the FPGA bench, and what is not yet proven |
| [LEAN_IN_PLAIN_WORDS.md](LEAN_IN_PLAIN_WORDS.md) | the Lean timing proofs on one page, without Lean: what is proved, what each result assumes and how that is checked, what is not covered, how to rebuild |
| [AI_USE.md](AI_USE.md) | how AI agents were used and how their work is checked |

## Reference

| document | what it is |
|---|---|
| [ENCODING.md](ENCODING.md) | the 512-byte image bit by bit: every header and action-word field, its RTL decode line, the reserved values, a worked decode of a shipped image |
| [HOST_INTERFACE.md](HOST_INTERFACE.md) | pins, load protocol and timing, TX queues, serial framing, status byte, readback, SNIFF image layout, SPI-target timing |
| [HOST_FIRMWARE.md](HOST_FIRMWARE.md) | what the chip requires of the host microcontroller's firmware |
| [PORT_SPEC.md](PORT_SPEC.md) | the fetch port and dispatch pipeline, read from the RTL |
| [J_LANE_PROOF.md](J_LANE_PROOF.md) | the per-lane jitter argument from the RTL, and where it stops |
| [info.md](info.md) | the Tiny Tapeout datasheet page |

## Hardware bench

| document | what it is |
|---|---|
| [flex/README.md](flex/README.md) | the flexibility trial: two AI models program the chip for randomly drawn protocols, first try on hardware; results so far, rules and evidence |
| [HW_VALIDATION_PLAN.md](HW_VALIDATION_PLAN.md) | the bench test plan and its status table: every run, its record and capture, failures kept |
| [HW_BENCH.md](HW_BENCH.md) | parts, pins and the wiring sheet for every bench test |
| [`../fpga/bench/switchboard/records/`](../fpga/bench/switchboard/records/) | one record per run, with its index |

## Paper and film

| | |
|---|---|
| [Paper](https://media.resolveresearcher.com/protocol-emulator/paper.pdf) | the write-up, a draft that is updated as it changes |
| [Film](https://resolveresearcher.com/protocol-emulator/#film) | 1:19 on the bench: UART, Ethernet, a stage light, a USB keyboard, music with lights |

## Design record (`dev/`)

| group | documents |
|---|---|
| status and plan | [V2_STATUS.md](dev/V2_STATUS.md) (evidence by tier), [V2_PLAN.md](V2_PLAN.md) (working plan and decision log), [V2_DEFECTS.md](dev/V2_DEFECTS.md), [V1_ERRATA.md](dev/V1_ERRATA.md), [SCOPE.md](dev/SCOPE.md) (v1's claims) |
| protocols as programs | [TRACK0_PLAN.md](dev/TRACK0_PLAN.md) (fourteen protocols: fit, gate, outside judge, limit), [CE5_LOG.md](dev/CE5_LOG.md) (1-Wire on the frozen ISA) |
| units | [CRC_DESIGN.md](dev/CRC_DESIGN.md), [PIN_FIELDS.md](dev/PIN_FIELDS.md), [RUNG4_CONVENTION.md](dev/RUNG4_CONVENTION.md), [P1_WINDOW_LOWERING.md](dev/P1_WINDOW_LOWERING.md), [PRICING_CLKREC_CANACK.md](dev/PRICING_CLKREC_CANACK.md) |
| bench design | [BENCH_SWITCHBOARD.md](dev/BENCH_SWITCHBOARD.md), [FPGA_BRINGUP.md](dev/FPGA_BRINGUP.md) |
| timing analysis | [A2_FRAMEWORK.md](dev/A2_FRAMEWORK.md), [A2_GREEN_RESULTS.md](dev/A2_GREEN_RESULTS.md), [A2_CLOSE_RESULTS.md](dev/A2_CLOSE_RESULTS.md), the [scheduling literature brief](dev/SCHEDULING_LITERATURE_BRIEF.md) and [Spuri extract](dev/SPURI_RR2772_EXTRACT.md), the `SPEC_V4_*` analysis notes |
| timed automata | [TA01_RESULTS.md](dev/TA01_RESULTS.md), [TA01bc_RESULTS.md](dev/TA01bc_RESULTS.md), [TA02_RESULTS.md](dev/TA02_RESULTS.md), [TA02_FORWARD_PLAN.md](dev/TA02_FORWARD_PLAN.md) |
| Lean replay | [S6_K6_REPOINT_MAP.md](dev/S6_K6_REPOINT_MAP.md), [REPLAY_FIELD_MAP.md](dev/REPLAY_FIELD_MAP.md) |
| pre-registrations | questions written down, with what would count as an answer, before they were measured: [ARCH_PREREG_01.md](dev/ARCH_PREREG_01.md), [PREREG_C_SAT.md](dev/PREREG_C_SAT.md), [PREREG_C_CLOCKED.md](dev/PREREG_C_CLOCKED.md), [PREREG_J_LANE.md](dev/PREREG_J_LANE.md), [PREREG_U_PORT.md](dev/PREREG_U_PORT.md) |
| verification method | [SPEC_V4_TWO_SIM.md](dev/SPEC_V4_TWO_SIM.md), [SPEC_V4_CORPUS.md](dev/SPEC_V4_CORPUS.md), [SPEC_V4_COVERAGE_SWEEP.md](dev/SPEC_V4_COVERAGE_SWEEP.md), [SPEC_V4_COCOTB_REWRITE.md](dev/SPEC_V4_COCOTB_REWRITE.md), [SPEC_V4_I2C_CERTIFIED.md](dev/SPEC_V4_I2C_CERTIFIED.md), [SPEC_V4_REVERSE_TRACE.md](dev/SPEC_V4_REVERSE_TRACE.md), [SPEC_V4_R2_FLOW_CROSSCHECK.md](dev/SPEC_V4_R2_FLOW_CROSSCHECK.md) |
| earlier evidence | [SILICON_EVIDENCE.md](dev/SILICON_EVIDENCE.md), [ADOPT_RESET_NETWORK.md](dev/ADOPT_RESET_NETWORK.md), [REACH.md](dev/REACH.md) |
| working logs | `PHASE1_CLOSEOUT*.md`, [RESUME_CLOCKED_ARC.md](dev/RESUME_CLOCKED_ARC.md), `redteam/`, `archive/` |

The full per-file index of `dev/` is [dev/README.md](dev/README.md).
