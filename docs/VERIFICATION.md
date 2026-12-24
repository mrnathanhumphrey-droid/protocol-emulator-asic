# Verification

Four kinds of evidence, each with its own job:

| layer | answers | where |
|---|---|---|
| simulation gates | does the RTL do what each protocol needs, judged by something we did not write | `test/`, `ci/run_gates.sh` |
| worst-case response-time analysis | can five lanes sharing one engine each meet their deadline, for every arrival pattern | `model/a2/` |
| formal proofs | equivalences (SymbiYosys), clock-domain crossing (yosys induction), engine timing (Lean 4) | `formal/`, `model/gate_cdc_qual.py`, `lean/JLane/` |
| FPGA bench | does the locked RTL work against real parts, judged from the wire | `fpga/bench/switchboard/` |

The rule across all four: a check counts only if it has been shown to fail.

## 1. The gate suite

`ci/run_gates.sh` is the one entry point: **164 gates** in 11 shards, run in CI
on the integration branches. 77 of them also run before every push
(`.githooks/pre-push`), and a red gate refuses the push. A complete GitHub run of
the suite is green on the tagged commit of `v2.2-lock` ([run 49933070951](https://github.com/mrnathanhumphrey-droid/protocol-emulator-asic/actions/runs/49933070951), 12
of 12 jobs).

**Every check is tested by breaking the design.** 240 defects are planted in the
RTL or the benches; 233 have a named gate that kills them, and 7 are declared
survivors, each with the reason no check should see it
(`model/gate_mutant_kills.py`). A kill is confirmed by the failure message, not
the exit code: drive an open-drain clock high instead of releasing it, and the
bus check must report the 2,680 cycles of hard-driven high the clean design does
not have.

**Every check is also stubbed.** `model/gate_meta.py` replaces each gate's check
with one that always passes and requires the gate to go red anyway, so a planted
fault that no longer exercises the real check is caught.

**Independent judges carry real weight, and that is checked.** sigrok decoders,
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
| I²C | 98.8 kHz standard mode, UM10204 minima measured off the bus; fast mode 393.7 kHz in simulation, 370.4 kHz on the bench with ~3.2 kΩ pull-ups |
| DMX512 | every edge within 2 cycles of its grid with a tight EDF deadline (E1.11 allows 4.8) |
| I²S | on the symbol-generator path, BCLK ≥ 238 kHz |
| IRIG-B | locks once to an external PPS, not every second |
| 10BASE-T | transmit only; the host must feed a byte every 800 ns |
| CAN | receive and ACK only: no error frames, no error counters |
| UART RX | certified to 232 cycles per bit (≈ 258.6 kbaud); simulated across ±3 % baud error |

**The coverage sweep** reports every RTL point no simulation reaches, and each
uncovered point has a written reason. **Gate-level simulation:** the cocotb
suite runs on the hardened netlist in the GDS workflow.

## 2. Worst-case response-time analysis

Five lanes share one non-preemptive EDF scheduler. Each rated lane is modelled
from its protocol: period, measured service time `C = 3`, burst shape, and a
release jitter `J` derived from the program rather than assumed. The bound uses
inflated arrival counts `⌈(t + J_j)/T_j⌉` for every interfering lane.

- The **published bound is pyRTA's**, an independent real-time analysis library
  pinned by commit. Our own recurrence is a cross-check that may only be more
  pessimistic; a gate fails if it is ever smaller.
- At 60 MHz: response times `r = {16, 12, 7, 15, 9}` cycles for UART TX, SPI
  master, I²C, UART RX, SPI target; minimum margin 14 against a bar of 4.
- Removing a lane can only help non-preemptive EDF, so five-lane numbers bound
  every subset; checked against pyRTA on 24 of 31 pin-feasible subsets
  (54 lane–subset pairs), 0 disagreements.
- UART conformance is also posed as a timed-automata query (TChecker, IMITATOR),
  which computes the tolerated baud band instead of testing points.
- **Per-program certificates.** The assembler computes each program's minimum
  action spacing and jitter, and `model/lane_cert.py` gives each lane a
  response bound; `model/gate_lane_cert.py` checks 80 window-certified images.
- The analysis suite runs 48 of 48 gates green at 60 MHz, recorded against
  commit 0e94f47a (`model/a2_of_record.json`).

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
unit switched off (`EN_CRC=0`) the chip is the pre-CRC RTL.

**Clock-domain crossing (yosys induction, `model/gate_cdc_qual.py`).** No flop
changes on a raw strobe-qualified pin unless the synchronised strobe is up:
11,640 of 11,641 flop bits proven, the remaining one the declared synchroniser.
A second gate proves every one of the SRAM macro's 76 input bits is driven only
through registers.

**Lean 4 (`lean/JLane/`, 151 files).** A model of the engine's fetch and
dispatch, placed the way the RTL places its slots.
- For every program the lane certificate accepts (with prefetch slot 2 off),
  every live lane's writeback lands within the certificate's bound, and a
  waiting lane's next word is fetched in time; on ordinary programs and on
  programs with the USB lane (`wb_closeA_D_rel_t`, `head_rel_K6_t`,
  `wb_closeA_D_usb_t`).
- The shipped dispatcher never spends a cycle on a lane whose next word is
  missing (`stall_free_bprime`).
- Every scheduler premise is shown satisfiable by one concrete scheduler
  (`sched_contract_sat`), and two premise pairs that cannot hold together are
  proved so (`global_names_ready_unsat`, `k11_prio_unsat`). That audit found ten
  earlier theorems vacuous; they were rewired.
- Standard axioms only (`propext`, `Quot.sound`): no `sorry`, no `axiom`, no
  `native_decide`, no Mathlib. CI checks each published theorem's exact premise
  list (`model/gate_lean_build.py`).
- The certificate's numbers are checked against the theorems' numeric premises
  on all 80 window-certified images (`gate_lane_cert` check 13r).
- A per-cycle Python twin of the Lean step is replayed against RTL traces on
  every push (`model/gate_replay_k6.py`).

## 4. FPGA bench

The locked `v2.2` source, unchanged (nothing under `src/` differs from the tag),
is built with a small glue design (`fpga/rtl/pe_bench_core.v`) into one bitstream
for an Artix-7 board at 60 MHz, the chip's own clock. The glue routes any chip
pin to any of eight board pins as input, push-pull or open-drain, and replays a
recorded host schedule into the chip. Changing protocol means loading a new
routing table and schedule over the UART, never rebuilding the FPGA.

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
   shares nothing with the chip's USB logic. A record is PASS only if the chip's
   verdict and every capture verdict pass. Where a judge rule was found wrong it
   was fixed with tests that must fail, and the old verdict stays in the record's
   history.

The results by protocol are in the [README](../README.md#protocols-and-evidence);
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
[run 49537013293](https://github.com/mrnathanhumphrey-droid/protocol-emulator-asic/actions/runs/49537013293) on commit 63004a9, the `v2.2-lock` design: precheck and
gate-level test pass; 61.36 % utilisation at sign-off; detailed route
49,895 → 0 violations; worst setup +3.85 / +8.58 / +10.24 ns and worst hold
+0.267 / +0.173 / +0.072 ns (slow / typical / fast corner), 0 violations at
60 MHz. Records: `model/timing_of_record.json`, `model/harden_of_record.json`.
The tool flow's own synthesis also runs in CI, to confirm that registers
duplicated for timing survive as separate copies; generic synthesis kept them
apart where the real flow merged them back, which is why the check exists.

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
  together; found by requiring every premise set to be satisfiable.
- **The timing certificate was one cycle optimistic** after a pin edge; found
  when its numbers were checked against the Lean premises.

## What is not yet proven or shown

- **No silicon.** Everything on hardware is the RTL on an FPGA; pads, I/O timing
  and the SRAM macro differ on the ASIC.
- **The refill-spacing rule `D* = 20` is measured, not proved** for the shipped
  engine. Lean proves `D* = 20` on an earlier dispatcher model given the response
  bound as a hypothesis, and without it at a spacing of 39. On v2 the stall sweep
  reads zero from d = 20 to 60, but its below-`D*` control also reads zero, so
  those zeros are not yet counted as a measurement.
- **17 of the 29 RTL contracts the Lean proofs rest on have no planted-fault
  check yet** (12 of them used by the closures of record). They are stated and
  cited to RTL lines.
- **Programs that use prefetch slot 2** are outside the Lean closure.
- **The Lean replay of RTL traces** runs on request, not on every push, and is
  to be re-run on the v2 RTL; the Python twin is replayed on every push.
- **The equivalence proofs are switch-off equivalences**, not a proof of the RTL
  against a specification.
- **USB enumeration end to end** has not run. Attach, the SETUP handshake and the
  first data stage of GET_DESCRIPTOR (8 bytes, ACKed by the host) have.
- **On the bench, not yet:** a SENT sensor, JTAG, SWD, PS/2, IRIG-B and
  Manchester on their own, and five lanes under full contention on real parts
  (simulated, not yet captured).
- **The two-simulator corpus has not run at gate level**; the cocotb suite has.
- **230,400 baud UART** is inside the certified range at 60 MHz but has not run.
