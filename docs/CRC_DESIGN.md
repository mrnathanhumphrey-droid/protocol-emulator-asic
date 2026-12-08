# CRC (opcode 15): a programmable CRC unit on the chip

**Ruled:** Nathan, 2026-12-06: build it before the lock. The competition brief says: "the more of
the protocol work (line coding, CRC, clock recovery) your chip does itself, the better."
**Status:** design, agent 1. Line numbers cite `src/pe_engine.v` at c77d2f2.

## What it does

One CRC unit, bound to one lane (the **owner**, like the symbol generator's owner). A program:

1. **configures** a polynomial (any, up to 32 bits), a width (8, 16 or 32), a direction, an
   initial value and an output inversion;
2. **accumulates** the CRC over every byte the owner lane transmits (SHIFT / SHIFTI / SER) or
   receives (SHIFTIN), while accumulation is on;
3. **emits** the CRC: the next *n* bytes the owner lane loads for transmit come from the CRC
   instead of the host queue. That is how 10BASE-T appends its CRC-32 and SMBus appends its PEC;
4. **checks** the CRC: the next *n* bytes the owner lane receives are compared with the CRC's
   bytes, and virtual pin 13 (CRC_OK) reads the verdict on the owner lane, for BRANCH_BIT.

The same unit covers CRC-32 (Ethernet), CRC-8 (SMBus PEC, poly 0x07), CRC-16 variants, and any
CRC a protocol written after tape-out needs, within those widths.

## Why bytes, not wire bits

The symbol generator loads the next byte while the previous one is still on the wire
(`hb` / `sr`, pe_engine.v:6235-6237). A CRC fed from wire bits would not be final when the first
CRC byte loads. So the unit takes each **byte at its load point**, in wire order (`l_tx` holds
wire order; pe_engine.v:2775-2782), and folds it in **serially, 1 bit per cycle, over 8
cycles**. That costs no extra dispatch time.

The tightest byte rate it must keep up with is 10BASE-T: one byte per 48 cycles (Manchester at
3 cycles per half-bit). The symbol generator's fastest rate is 16 cycles per byte, and a
self-timed SHIFT is at least 24 cycles per byte. **Contract:** bytes on the owner lane are at
least 9 cycles apart. The ISA layer refuses a program that could load faster, and a simulation
monitor (CRCOVR) fires if a byte arrives while the unit is still busy.

## The word (opcode 15, `CRC`)

It is an ordinary timed word: a **real delay**, no pin effect, and the PC moves to PC+1, as with
WIN, OBSERVE and POST. Pricing and certificates therefore need no new dispatch kind. `mod`
selects the sub-op, and the 15 bits `{pin, level, count, q, pinb}` carry the payload:

| mod | name | payload |
|---|---|---|
| 0 | POLY_LO | poly[14:0] |
| 1 | POLY_HI | poly[29:15] |
| 2 | START | poly[31:30], width (0: 8, 1: 16, 2: 32), dir (0: MSB-first / left-shift, 1: reflected / right-shift), init (0: zeros, 1: ones), xorout (0: none, 1: invert). Binds the owner to this word's lane, loads the init value, and turns accumulation on |
| 3 | CTRL | sub-command in `pin[1:0]`: 0 PAUSE, 1 RESUME, 2 EMIT `count` bytes, 3 CHECK `count` bytes |

`q` is 0. The opcode's reserved note said "q = which accumulator"; there is one accumulator, and
the field is used as payload in mod 0/1.

## Emit and check

The CRC's bytes come straight from the register, in wire order:
- **reflected:** byte *k* = `crc[8k+7 : 8k]`;
- **MSB-first:** byte *k* = bit-reverse of `crc[W-1-8k -: 8]`, since `l_tx` holds wire order;
- each is XORed with 0xFF when xorout is set.

The byte goes into a **registered** staging byte, so the transmit source mux sees a flop, not
logic. During EMIT, the owner lane's byte load (the SHIFT lazy load, pe_engine.v:5267-5281, and
the SER load, pe_engine.v:5375-5379) takes the staged byte instead of `host_data`, with
`host_valid` forced on, and the host queue is not popped.

CHECK compares each received byte (the SHIFTIN push, pe_engine.v:5319-5330) with the staged
byte. Any mismatch sets a sticky `crc_bad`. CRC_OK on the owner lane is `!crc_bad`, which is
valid once the CHECK count is done. VPIN 13 is chosen by: CRC owner lane, then CAN_L, then the
USB lane (rx_vpin, pe_engine.v:2857). Owning the CRC from the USB or CAN lane while those modes
are on is refused.

The USB buffer send (q=3) is excluded from accumulation, because the host has already coded it
(map H6).

## Size (desk)

| | flops |
|---|---|
| crc + poly | 64 |
| configuration (width, dir, init, xorout, owner, acc, emit/check count, bad) | ~17 |
| serial staging byte + bit count + busy | 12 |
| staged output byte + byte index | 10 |
| **total** | **~103** |

That is about 4.9k µm² of flops at ~48 µm² each, plus about 2k of XOR and mux logic: roughly 7k
µm², or **+0.6 % utilisation** (55.8 % → about 56.4 %; the J1 gate is 58 %). An `EN_CRC` switch
follows the fallback ladder.

**Timing risks to measure at the harden:**
- the new source mux in front of `host_data`, on the pin path flagged by ruling PR2;
- the 32-bit poly-gated XOR, which is one level per cycle and should be easy at 60 MHz.

## Evidence (same standard as every primitive)

- **A golden model** in `test/crc_model.py`, checked against published check values: CRC-32
  "123456789" → 0xCBF43926, CRC-8/SMBUS → 0xF4, CRC-16/CCITT-FALSE → 0x29B1.
- **A gate, `test/run_crc.py`:** TX append on SHIFT and on SER (10BASE-T-like), RX check
  pass and fail, with both directions, all three widths and both init / xorout settings.
- **Must-fires:**
  - M_CRC_NO_INIT (the init is not loaded);
  - M_CRC_POLY_BIT (one poly bit is stuck);
  - M_CRC_EMIT_HOST (emit falls through to the host queue);
  - M_CRC_CHECK_ALWAYS_OK;
  - M_CRC_DIR (direction ignored).
- **Monitor:** CRCOVR, a byte arriving while the unit is busy.
- **Registries**, per the map's section 5: pe_isa (encoders and refusals), project.v BUILT_OPS
  and EN_CRC, gen_op_reads, gate_mutant_arms, gate_mutant_kills, monitor_mustfire, gate_coverage
  (re-anchor, classify, FALLBACK_*), benchset arms, gate_stored_numbers, the runner
  registration files, gate_reset_audit, and the lint gates.
- **Proof:** formal equivalence showing nothing moves when EN_CRC=0, then the six CI-only
  gates, then a harden for area, timing and hold.

## Build log

Agent 1's builder (a1/crc), 12-06. Append-only; each step's commit is named in the next entry.

- **S1 -- the golden model and the ISA.** `test/crc_model.py`: the bit-serial model (configure,
  fold wire-order bytes, emit, check) and its self-test -- CRC-32 "123456789" 0xCBF43926,
  CRC-8/SMBUS 0xF4, CRC-16/CCITT-FALSE 0x29B1, each equal to an independent byte-wise
  reference, plus 480 random frames over every width x direction x init x xorout (PASSED).
  `test/pe_isa.py`: OP_CRC = 15 in BUILT_OPS (out of RESERVED_OPCODES), `act_crc_poly_lo / _hi /
  _start / _ctrl / _config`, `crc_payload`, and `crc_problems` (called from `flag_problems`).
  START's fields (the design left the bit positions open): pinb[1:0] = poly[31:30], pinb[3:2] =
  width, count[0] = reflected, count[1] = init ones, count[2] = xorout; pin, level, q, count[3]
  zero. CTRL: pin[1:0] = sub-command, count = bytes; pin[3:2], level, q, pinb zero.
- **Correction to the contract (found at the build): 11 cycles, not 9.** The staged byte is a
  register (the design's choice for timing), so after a fold's 8 cycles it is final one cycle
  later; and an emitted byte's first bit is read at its DRIVE, one cycle before the writeback
  that is its load point. Byte events on the owner lane must therefore be >= 11 cycles apart
  (`CRC_MIN_SPACING`; the RTL's busy window `crc_tmr` is 10 after a fold, 2 after an emit /
  check byte). No real configuration is near it: a self-timed SHIFT byte takes >= 24 cycles
  (3-cycle dispatch per bit), the symbol generator's fastest byte 16. Only SER words with
  delays < 11, or a TX byte < 11 cycles after an RX push, can violate it; pe_isa refuses both.
- **Decisions the design did not state.** (1) Bytes taken by EMIT or compared by CHECK are not
  folded in. (2) CRC_OK reads 0 while a CHECK count is still pending (valid once done), and
  `crc_bad` clears at START and at each CHECK. (3) A TX underrun's byte (0x00 on the wire) is
  folded, as it is what the wire carried. (4) POLY words are accepted from any lane (START binds
  the owner); a CTRL from a non-owner lane is refused by the RTL (config_err), POLY / START on a
  non-owner lane by pe_isa. (5) A START mid-fold abandons the fold. (6) SHIFTI is folded but
  never replaced by EMIT; DRIVE_SAMPLE on the owner lane is refused by pe_isa (the unit does not
  see its bytes). (7) Owner-lane byte words must carry 8 bits (SHIFT / SER count 7, SHIFTIN 8).
- **S2 -- the RTL.** `src/pe_engine.v`: the `crc_*` block (101 flops), the EMIT mux in `tx_bit`,
  the SHIFT lazy load and the SER load; the CHECK compare at the SHIFTIN push; VPIN 13 = owner
  lane's CRC_OK first, then CAN_L, then USB; `OP_CRC: ;` in the drive case; the refusal in the
  writeback case; the sim-only CRCOVR monitor; mutants M_CRC_NO_INIT, M_CRC_POLY_BIT (bit 5),
  M_CRC_EMIT_HOST, M_CRC_CHECK_ALWAYS_OK, M_CRC_DIR. `src/project.v`: EN_CRC (default 1), passed
  through; BUILT_OPS 0x01c3_bfff, bit 15 dropped at EN_CRC = 0.
- **S3 -- the gate.** `test/tb_crc.v` + `test/run_crc.py`: 7 SHIFT TX arms, 2 SER arms
  (Manchester CRC-32, NRZ CRC-16), 8 RX arms (5 pass, 3 corrupted) -- widths 8 / 16 / 32, both
  directions, both inits, both xorouts, both lane orders -- each judged on the wire against the
  model; faults (non-owner CTRL, EN_CRC = 0, the CRCOVR planted case); every mutant red on
  exactly its predicted arms. `GATE crc: PASSED` (76 s, iverilog, 1 core). Registered:
  sim_run scratch generator, the two declared must-fire runs in test/monitor_mustfire.py.
- **Commits:** S1 9619d27, S2 8540acd, S3 34efc9e.
- **S4 -- the registries and the static gates.** pe_isa: `crc_problems` moved into
  `branch_problems` (the refusal aggregate gen_op_reads' filler-flip must-fire reads: a REARM
  filler with its opcode bit 3 flipped is now a lone CRC POLY word, and only the aggregate refuses
  it). gen_op_reads: CRC in the op list, `crc_payload` an immediate wire (CRC reads no pin index),
  21 SITES; op_reads.json regenerated. The CTRL sub-command is read through `crc_payload`, not
  `a_pin`, and `tx_bit` kept to two lines (M_TX_PRELOAD's arm budget). gate_mutant_arms EXPECT and
  gate_mutant_kills KILLERS for the five mutants; run_crc in ci/run_gates.sh, prepush, the fast
  shard and gate_tokens; gate_stored_numbers: crc_model CHECKS / WIDTHS, pe_isa CRC_WIDTHS,
  run_crc ARMS / MUTANTS classified. Coverage: run_crc.coverage_arms (17 clean arms + the
  non-owner refusal planted at load) on tb_crc in benchset (531 arms), sim_run COV_WRITERS,
  gate_wire_feed WITNESS (sim) rows for the 15 TX / RX images, v3_table.vh regenerated,
  branch_budget.json regenerated (+18 images, all certified, nothing else moved). To make the
  sweep's images admissible the RX arms run at 48 cycles a bit (at 24 the branch lane's r 28 > T
  24 is a 1.6a QUEUE refusal) and the SER arms' CTRL EMIT at 24 cycles (>= D*). gate_coverage:
  the 121 anchors re-keyed by the exact difflib map from c77d2f2 (model/reanchor.py's
  global-shift heuristic stopped on six duplicated texts -- several shifts in one edit), EN_CRC
  in FALLBACK_SWITCHES / FALLBACK_PASS_MORE and one DEAD_CONFIG point (`if (EN_CRC != 0)`'s
  else). The CRC block's own branch points are new and UNCLASSIFIED until the sweep reads them.
  README / V2_STATUS (20 opcodes) and HOST_INTERFACE (opcode 15's row). GREEN: one-encoder,
  op-reads, mutant-arms, mutant-kills, stored-numbers, gates-complete, except, v2_plan,
  runner-registry, benchset, wire-feed, admissible-images, gen_branch_budget --check,
  bench-lint, bench-race, tb-elaborates, rtl-lint (Verilator 5.053, PDK models), slang-lint,
  reset-audit (on a fresh generic yosys netlist: 21 s, 0.5 GB, 1 core; 101 new CRC flops, all
  reset). `GATE crc: PASSED` again after the arm-timing changes (83 s). gate_sim_runs is red on
  `trace_completed (shell)` at the base commit too (not this change).
- **S4 commit:** bdf6589.
- **S5 -- nothing moved for existing images.** gate_v2_equiv PASSED (344 s: every v1 program runs
  identically on v2 with the unit built; the reserved-opcode refusal now injects 14, still the
  lowest unbuilt). Primitive gates on the CRC RTL: run_symgen PASSED (22 s), run_uarttx PASSED
  (171 s), run_usbcrc PASSED (71 s), run_can PASSED (31 s), run_flags PASSED (208 s); iverilog,
  one at a time, 1 core. EN_CRC = 0 itself is exercised by run_crc (the loader refuses opcode 15).
  Run since (12-07 / 12-08, V2_PLAN VER-3 / VER-7 / VER-8): the coverage sweep (a5bddb1: the CRC
  block's lines covered, the CRCOVR monitor classified; GATE coverage PASSED on the finished RTL,
  6e05832); the eqsplit formal equivalence at EN_CRC = 0 (ffed851: PROVEN against 4025e71, the
  must-fire NOT PROVEN); the six CI-only gates (all PASSED locally on 6e05832). NOT RUN: any
  harden (area, timing on the tx_bit / host_ord mux, hold) -- PHY-5, after the push.
