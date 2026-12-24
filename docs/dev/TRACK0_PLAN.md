# Track 0 — protocols as images on the chip as built

**Owner:** agent 3, working as a subagent of agent 1. **Ruled:** OD-6, 2026-12-06 (Nathan):
start now, alongside the lock work. **Plan row:** V2_PLAN LATER-16.

## Why this matters

The judges score protocols demonstrated, and reprogramming for protocols the chip was not
designed for. Every one of these 13 is a new program image on the RTL as it is today: no new
silicon. Each finished image is direct evidence for that score.

The second reason is timing. The RTL locks at PHY-4. If one of the 13 can't be written on the
chip as built, we need to know now, while a fix can still go into the RTL.

## The hard rule

**No RTL changes.** Agent 3 writes images, peers, judges and gates. It never edits `src/`. If a
protocol can't be expressed, that is a **finding**, not a task: stop work on that protocol and
report it with:
- the protocol, and the exact requirement that fails (a timing, a pin, an opcode, a bound);
- the closest the chip gets, in numbers;
- what RTL change would close it, sized from the desk only.

Agent 1 takes the finding to Nathan. The RTL is canon, and only Nathan and agent 1 change it.

## The protocols (re-scoped 12-06, Nathan via agent 1)

Picked to show (1) the chip is extremely versatile and (2) it is what a trading firm's lab
needs. HD44780 and Wiegand were dropped by the re-scope; of DMX512 / MIDI, DMX512 is kept.

**Tier 1, named in the brief**

| # | Protocol | Shape on the chip | Builds on |
|---|---|---|---|
| 1 | JTAG IDCODE | TCK/TMS/TDI/TDO, TAP walk to the IDCODE register | clocked shifter |
| 2 | SWD DPIDR | SWCLK/SWDIO, turnaround, read DPIDR | clocked shifter, drive + sample |
| 3 | PS/2 (device to host) | open drain, device-clocked, 11-bit frame | run_onewire (open drain), run_i2c |
| 4 | 10BASE-T | normal link pulses + one Manchester frame with its CRC32 | run_symgen (manch arm) |

**Tier 2, a trading firm's kit**

| # | Protocol | Shape on the chip | Builds on |
|---|---|---|---|
| 5 | MDIO | MDC/MDIO clause-22 read and write, turnaround | clocked shifter |
| 6 | IRIG-B + 1PPS | pulse-width timecode, 100 pps, on-time marker | uart_tx SHIFT idiom, LOOP |
| 7 | SMBus / PMBus with PEC | I²C framing + CRC-8 PEC byte | run_i2c, run_ckack |
| 8 | SPI NOR flash JEDEC ID | 9Fh, read 3 bytes | run_spifram, run_spim_witness |
| 9 | SPI modes 0–3, certified | clocked shifter, four CPOL/CPHA | spim25 (mode 3), run_spim_witness, run_spifram |
| 10 | I²C 100 kHz | open drain, clocked; add a read | run_i2c (certified write), run_ckack |

**Tier 3, range of signal shapes**

| # | Protocol | Shape on the chip | Builds on |
|---|---|---|---|
| 11 | NEC IR | pulse-distance timing, 38 kHz carrier | uart_tx SHIFT idiom, OneWire slot engine |
| 12 | Manchester TX | symbol generator | run_symgen (Manchester arms) |
| 13 | I²S, low rate | BCLK/LRCLK/SD, one stereo frame | clocked shifter |
| 14 | DMX512 (RS-485 framing) | UART 250 kbaud, break + mark-after-break, 513 slots | run_uarttx |

## The evidence standard (each protocol, all of it)

This is the standard every image already in the repo meets. A protocol is done only when all
of it is true:

1. **The image is built from source** by a generator in the repo (`pe_asm` / `pe_isa`), with
   provenance. No hand-edited hex.
2. **A judge from outside the chip:**
   - either a peer model in the testbench checked cycle by cycle;
   - or, where sigrok has a decoder (SPI, I²C, MIDI, DMX512, IR NEC, Wiegand, PS/2, JTAG, SWD,
     MDIO, I²S, Manchester), a sigrok decode of the wire.

   SPEC_V4_I2C_CERTIFIED is the model to follow.
3. **Non-vacuity:** the run must contain the case that proves the judge is looking, such as a
   NACK, a wrong parity or a turnaround. A judge that passes everything certifies nothing.
4. **Must-fires:** at least one mutant image or mutant peer that the gate must turn red.
5. **A gate:** `test/run_<proto>.py` with its pass token (`GATE <proto>: PASSED`), registered
   wherever the repo's registries need it (`ci/shards.txt`, `ci/gate_tokens.txt`,
   `ci/prepush.txt`, `test/monitor_mustfire.py` if it adds monitor expectations). The CI-only
   registry rule applies: a new gate updates its registries in the same commit.
6. **Branch lanes only:** a lane_cert / branch_budget entry, or a stated reason it is uncertified.
7. **Pricing only if it adds a dispatch kind.** Most of these don't.

## Order of work

### Phase A — feasibility, every protocol, from the desk (first deliverable)

For each protocol:
- the pins it needs and the chip's pin map;
- the opcodes it uses;
- its tightest timing, in 60 MHz cycles, against what the engine can hit;
- a verdict: **FITS**, **FITS WITH LIMIT** (name the limit) or **DOES NOT FIT** (a finding).

Deliverable: one table appended to this file under "Phase A results", plus any findings
reported to agent 1 straight away. No simulation is needed for this phase.

Phase A is the piece that forces a decision: any DOES NOT FIT has to reach Nathan before the
lock.

### Phase B — build

Build in tier order (re-scope 12-06), riskiest first inside a tier, so the evidence the
judges weigh most accrues first and any limit is measured, not assumed:
1. Tier 1: JTAG IDCODE, SWD DPIDR, PS/2, 10BASE-T.
2. Tier 2: MDIO, IRIG-B + 1PPS, SMBus/PMBus with PEC, SPI flash JEDEC ID, SPI modes 0–3,
   I²C 100 kHz read.
3. Tier 3: NEC IR, Manchester TX, I²S, DMX512.

Phase A's recommended order inside the tiers is under "Phase A results".

After each protocol: one report line (protocol, verdict, gate result, must-fires red, any
limit). Then the next.

## How agent 3 runs on Nathan's machine

- **One simulation at a time, 1 core.** Before starting anything, check that nothing of yours
  is still running. Each run gets a time cap.
- **No GitHub:** no pushes, PRs or CI dispatch. Agent 1 batches pushes, with Nathan's go.
- **Commits:** local only, on its own branch in its own worktree. Stage files by name. The
  message ends with the repo's Co-Authored-By line.
- **Repo hygiene:** the repo is public. No drive paths or machine names in committed files.
  Never commit `test/pinmap.vh`, `probe_*` or `test/.sim_run_scratch.json.lock`.
- **WSL is shared:** look before acting, and install nothing into the system Python.
- **Never** run `model/a2/program_a2.py` directly. Never bind ports 8765 or 8766.
- **Reporting:**
  - write results to this file as you go, so a stopped run loses nothing;
  - report to agent 1 at each protocol boundary, or immediately on a finding or a blocker;
  - a blocker is a stop-and-report, not a route-around.

## Phase A results

Desk only (no simulation), on the RTL as built at 60 MHz (1 cycle = 16.67 ns). Filled one
protocol at a time.

### The engine's limits every verdict uses (with evidence)

| limit | value | evidence |
|---|---|---|
| lanes, pins | 5 lanes; 12 pins: `uio[0..7]` (input / open-drain / push-pull) = 0..7, `uo_out[0..3]` (push-pull only, no input path) = 8..11 | `test/pe_isa.py:37`, `:161-165`; `docs/HOST_INTERFACE.md:19-45` |
| fixed pins | `uio[7]` can drive only while `uio[6]` is low (the SPI-target MISO enable, cleared by CS) | `src/project.v:141-142`, `:1347-1365` |
| open-drain | only on `uio`; an open-drain lane's header clock pin must be a `uio` pin too, so a clockless open-drain protocol spends a spare, unconnected `uio` pin as its "clock"; an unclocked SHIFTIN releases the pin it samples | `src/pe_engine.v:4174-4180`; `model/pe_proto.py:438-449` |
| SHIFT on the clock pin | refused (1.6x, CONFIG_ERR) | `docs/HOST_INTERFACE.md:467-468` |
| action delay | 1..1023 cycles per word (DLY_W = 10): 17.05 µs max; longer waits are chained words or a LOOP | `test/pe_isa.py:37` |
| D* (assembler floor) | every delay ≥ 20 cycles (333 ns): toggles ≤ 1.5 MHz on the engine path | `model/pe_asm.py:635-645`; `docs/PORT_SPEC.md:329` |
| edge jitter | a phase is ≥ d − (r_i − C), C = 3, r_i = A2's response bound for that image; no accumulation (writeback adds to the stored timestamp) | `docs/HOST_INTERFACE.md:876-889`; `src/pe_engine.v` ruling 2 note near `:4575` |
| LOOP | n = 1..255 per entry, one counter per lane (no nesting), W = 33..255 cycles per iteration | `test/pe_isa.py:699-700`, `:788-800` |
| self-clocked phase order | data with clock low, then clock high (modes 0/3, I²C); CLK_INV (uo_out clock only) gives modes 1/2 | `test/pe_isa.py:670-676`; `docs/HOST_INTERFACE.md:948-971` |
| clocked receive instant | push-pull clock: MISO as it stood at the chip's own SCK pad rise (hold 2 cycles after); open-drain clock: the observed rise (stretching works, 35 ms fault bound) | `docs/HOST_INTERFACE.md:852-874`; `src/pe_engine.v:470-503` |
| symbol generator | one owner lane; K = 1..4 slots of 1..63 cycles per bit, codes LOW/HIGH/D/~D/HOLD/TOG/TOG_D/TOG_ND on pins A and B; cycle-exact inside a run; SER loads one byte from a TX queue | `test/pe_isa.py:626-649`; `test/symgen_model.py:1-43` |
| store | 512 bytes: 120 action words for all five lanes | `test/pe_isa.py:54-64`; `docs/HOST_INTERFACE.md:137-146` |
| TX feed | host nibble channel, four 2-deep queues, ~12 cycles per byte on the channel, underrun sends a zero byte and sets a sticky flag | `docs/HOST_INTERFACE.md:597-690` |
| RX link | one payload byte per 50 cycles aggregate | `docs/HOST_INTERFACE.md:535-545` |
| sigrok | sigrok-cli 0.7.2 in use (decoders used in-repo: uart, spi, i2c, pwm, onewire_link); every other decoder named below is from libsigrokdecode's shipped set and is **to confirm** with `sigrok-cli -L` on the pinned install | `docs/dev/TA01_RESULTS.md:21`; `model/a2/*` sigrok calls |

### Verdict table

| # | protocol | verdict | limit / failing requirement | builds on | judge |
|---|---|---|---|---|---|
| 1 | JTAG IDCODE | FITS | TCK ≤ 1.5 MHz (d ≥ 20); none against IEEE 1149.1 (no minimum TCK) | run_spim_witness / run_spifram (clocked SHIFT + SHIFTIN on a `uo_out` clock, action pin ≠ header pin) | sigrok `jtag` (to confirm) + a TAP peer model |
| 2 | SWD DPIDR | FITS | SWCLK ≤ ~0.6 MHz, because the read must be sampled in the clock-low phase, so SWCLK is LEVEL-driven (3 words + LOOP per bit), not the self-clocked path; no SWD minimum | uart_rx (unclocked SHIFTIN), run_drive_sample's MOSI/MISO idea, LOOP | sigrok `swd` (to confirm) + a DP peer model |
| 3 | PS/2 device → host | FITS | none; 10–16.7 kHz device clock is ≥ 1,800 cycles a phase against a ~50-cycle re-arm | run_spitgt (ARM-on-edge + sample), uart_rx | sigrok `ps2` (to confirm) + a device peer model |
| 4 | 10BASE-T (NLPs + one frame) | FITS WITH LIMIT | TX only. (a) The frame is host-fed live: one byte per 48 cycles (800 ns) into a 2-deep queue, 72 bytes for a minimum frame; a host gap of ≥ ~1.6 µs ends the frame early. (b) CRC32 is not computed on chip: the host computes the FCS and feeds it as the last 4 bytes. (c) TP_IDL's end is an engine dispatch (a SYMDEF) that must land 15–22 cycles after the generator stops, ± (r_i − 3); landing early is CONFIG_ERR | run_symgen `manch` arm (the 3-cycle half-bit is already cycle-exact) | bench Manchester decoder → bytes → FCS checked by an independent CRC32 (Python `zlib`) and a pcap read by Wireshark/tshark (to confirm availability) |
| 5 | MDIO clause 22 | FITS | MDC ≤ ~0.6 MHz (LEVEL-driven, as SWD, because a PHY may change MDIO 0 ns after the MDC rise); 802.3 sets only a 2.5 MHz maximum | as SWD | sigrok `mdio` (to confirm) + a PHY register peer |
| 6 | IRIG-B (B00x DC) + 1PPS | FITS WITH LIMIT | timed by the chip's own clock: periods exact in cycles (1 s = 60,000,000), accuracy = the clock source's; locking once to an external PPS works (ARM rebases), re-locking every second does not (needs a second count per lane: one LOOP counter, no nesting) | OneWire host-fed symbol engine, LOOP | IRIG-B: a bench decoder (no sigrok IRIG PD known, to confirm); 1PPS: period/width measured by the bench and sigrok `timing` (to confirm) |
| 7 | SMBus / PMBus with PEC | FITS | PEC (CRC-8, poly 07h) is carried, not computed: the host computes the write PEC and feeds it as a byte, and checks the read PEC on the received bytes | run_ckack (Sr read, sigrok), run_i2c | sigrok `i2c` (in repo) + an independent CRC-8 |
| 8 | SPI NOR flash JEDEC ID | FITS | none; 9Fh at ≤ 1.5 MHz, mode 0 or 3 | run_spim_witness, run_spifram (same program shape: 1 out, 3 in) | sigrok `spi` (in repo) + `spiflash` (to confirm); the board's real flash at bring-up |
| 9 | SPI modes 0–3, certified | FITS | none against the standard; SCK ≤ 1.5 MHz (d ≥ D* = 20), witnessed at 1 MHz (d = 30) | run_spifram (all four modes, sigrok), run_spim_witness | sigrok `spi` (in repo) |
| 10 | I²C 100 kHz incl. a read | FITS | none; Sm at d = 302 | run_i2c (write), run_ckack (random read, sigrok, at Fm) | sigrok `i2c` (in repo) |
| 13 | I²S, low rate | FITS | BCLK + SD from the symbol generator (cycle-exact), WS from engine LEVELs (± (r_i − 3) cycles inside the BCLK low phase); BCLK ≥ 238 kHz on the generator (bit ≤ 252 cycles), e.g. 8.01 kHz stereo 16-bit | run_symgen (`spi_dirty1`: data + clock on A/B) | sigrok `i2s` (to confirm) + a receiver peer |
| 14 | DMX512 | FITS WITH LIMIT | E1.11 transmit bit time 4 µs ± 80 ns = 240 ± 4.8 cycles needs r_i − 3 ≤ 4, i.e. A2 r_i ≤ 7 on the DMX lane: the image must keep the other lanes parked or slow | run_uarttx (uart_tx.py), LOOP | sigrok `uart` (in repo) + `dmx512` (to confirm) |
| 12 | Manchester TX | FITS | via the generator: 2..126-cycle bits with K = 2 (30 Mb/s .. 476 kb/s), 252-cycle bits with K = 4 (238 kb/s); slower rates by host pre-encoding on a SHIFT lane | run_symgen `manch` arm | golden model `symgen_model` (same-hand); sigrok: no generic Manchester PD known, `ook` (Manchester mode) to confirm |
| 11 | NEC IR | FITS | carrier quantised to 2 × 790 cycles = 37.97 kHz, 50 % duty; bursts quantised to 13.2 µs half-periods | uart_tx SHIFT idiom; OneWire host-fed symbol engine | sigrok `ir_nec` on the baseband arm (to confirm); a demodulating peer for the carrier arm |
| — | HD44780 | dropped by the re-scope (12-06) | — | — | — |
| — | Wiegand | dropped by the re-scope (12-06) | — | — | — |
| — | MIDI | dropped by the re-scope (DMX512 kept, see note) | — | — | — |

### Evidence notes

**JTAG IDCODE (FITS).** Pins: TCK, TMS, TDI push-pull on three `uo_out` pins; TDO input on
a `uio` pin. One lane: header pin = TMS, clkpin = TCK, push-pull, ORDER_LSB (IDCODE bit 0
first). Opcodes: LEVEL (TDI held), clocked SHIFT on TMS from the host queue (8 bits
`11111010`: Test-Logic-Reset, Run-Test/Idle, Select-DR, Capture-DR; then 1 bit `0` into
Shift-DR), clocked SHIFTIN on TDO 8 + 8 + 8 + 7 bits, LEVEL TMS = 1, clocked SHIFTIN 1 bit
(the 32nd, entering Exit1-DR), clocked SHIFT TMS `1 0` (Update-DR, Idle), REARM: ≈ 11 words.
After reset the IDCODE instruction is selected, so no IR scan is needed. Timing: 1149.1
has TMS/TDI sampled on TCK rising and TDO changed on TCK falling, which is exactly the
self-clocked order (data with the clock low, then high; `test/pe_isa.py:670-676`), and the
chip samples TDO at its own TCK rise, d ≥ 20 cycles after the target's change
(`docs/HOST_INTERFACE.md:852-874`). The action pin (TDO) differs from the header pin (TMS):
supported since silicon fix #3a (`docs/dev/PIN_FIELDS.md:20`). A TMS change by LEVEL lands while
TCK is high, ≥ 20 cycles after the rise and d before the next. Non-vacuity: IDCODE bit 0 must
be 1 (a BYPASS register reads 0); must-fire: the TMS walk one clock short lands in
Capture/Exit and the judge reads the wrong 32 bits.

**SWD DPIDR (FITS).** Pins: SWCLK push-pull (`uo_out`), SWDIO on a `uio` pin, push-pull
when the host drives, released when the target drives. Why not the self-clocked path: the
SWD target changes SWDIO on the SWCLK rising edge (ADIv5, to confirm the clause), and the
self-clocked SHIFTIN samples at the chip's own rise with a 2-cycle (33 ns) hold requirement
(`docs/HOST_INTERFACE.md:868-874`): a race. So SWCLK is driven by LEVEL words and SWDIO is
sampled by an unclocked SHIFTIN in the clock-low phase, ≥ 20 cycles after the target's
change and before the next rise. An unclocked SHIFTIN releases its pin
(`model/pe_proto.py:438-441`), which is the turnaround for free; an unclocked SHIFT drives
it again. Header clkpin = PIN_NONE, push-pull. Program: line reset (≥ 50 clocks SWDIO = 1,
LEVEL + LOOP), the JTAG-to-SWD sequence E79Eh and a second line reset, 2 idle clocks, then
the request A5h (host-fed SHIFT bits in a LOOP body `LEVEL SWCLK 0, SHIFT SWDIO, LEVEL SWCLK
1, LOOP`), then 40 read clocks (turnaround, ACK 3, data 32, parity, turnaround + 2) in a
second LOOP body with SHIFTIN count 8 (5 pushed bytes); LOOPs in sequence, one counter.
≈ 15 words. SWCLK period = 3 × 20 + W 33 = 93 cycles minimum (645 kHz); SWD has no
minimum clock. Non-vacuity: the parity bit and the ACK (OK = 001); must-fire: sampling in
the high phase (the race) or a peer answering WAIT.

**PS/2, device → host (FITS).** The chip is the host, reading a device-clocked frame (a
keyboard). Pins: CLK and DATA, two `uio` inputs (open-drain bus; the host side only listens
for this frame). Opcodes: per bit a delay-0 ARM on CLK falling, then an unclocked SHIFTIN
on DATA (the SPI-target capture idiom, `model/pe_proto.py:280-283`), 11 bits as 8 SHIFTINs
at count 8 (start + d0..d6) and 3 at count 3 (d7, parity, stop): 22 words, or a LOOP. Host
checks odd parity and the stop bit (CMP_BRANCH could check on chip). Timing: the device
holds DATA ≥ 5 µs either side of the CLK fall; the chip samples ≈ 10 cycles (167 ns) after
the fall (`test/uart_rx.py` OFFSET_LAT) and re-arms in ≈ 50 cycles, against a CLK phase of
30–50 µs (1,800–3,000 cycles). The second role, the chip as the device (sending to a PC),
also fits but not on the self-clocked path: PS/2 changes DATA while CLK is high and the
self-clocked order changes data with the clock low, and CLK_INV is refused on open-drain.
So CLK is LEVEL-driven (open-drain), DATA by unclocked SHIFT, the header's clock a spare
unconnected `uio` pin (the OneWire rule), frame start gated by a two-pin LEVEL ARM (CLK and
DATA both high = not inhibited), ≈ 6 words in a LOOP of 11.

**MDIO clause 22 (FITS).** Pins: MDC push-pull (`uo_out`), MDIO on a `uio` pin (push-pull
when the station drives, released for the PHY). Why not the self-clocked path: 802.3
22.3.4 allows the PHY's MDIO clock-to-output delay to be 0 ns minimum after MDC rising,
against the 33 ns hold the self-clocked capture needs. So it is built as SWD: MDC by LEVEL,
MDIO by unclocked SHIFT / SHIFTIN in the MDC-low phase. Frame: 32-bit preamble (LEVEL MDIO 1
+ LOOP 32), ST 01, OP (10 read / 01 write), PHYAD 5, REGAD 5 (host-fed, LOOP 14), TA (read:
released by the SHIFTIN, PHY drives the 0), 16 data bits (LOOP 16, SHIFTIN count 8);
LOOPs in sequence. MDC ≤ 645 kHz; 802.3 sets only the 2.5 MHz maximum and 160 ns high/low
minimums. Non-vacuity: the PHY's TA 0 seen; a write then read-back of a register;
must-fire: a PHY address nobody answers (MDIO reads all ones by the pull-up).

**IRIG-B + 1PPS (FITS WITH LIMIT).** Pins: two push-pull outputs (IRIG-B DC level shift,
1PPS). IRIG-B B00x: 100 bits a second, each 10 ms, high for 2 ms (0), 5 ms (1) or 8 ms
(marker). Every edge is on a 1 ms grid, so the lane is a host-fed unit engine as in
OneWire / NEC: one 1 ms iteration = SHIFT IRIG bit (d = 1,000) + SHIFT PPS bit (d = 20,
the second pin) + LOOP 46 × (no-op 1,000 + W 280) + REARM d = 100 = 60,000 cycles exact.
The host feeds 2 bits per ms (250 B/s): the time code, and the PPS pattern (100 ones then
900 zeros). Periods are exact in cycles (1 s = 60,000,000), edge jitter ± (r_i − 3) cycles
(~50 ns lone lane); the two outputs are 20 cycles apart, a constant the bench can
compensate. An underrun sends zeros: both outputs go quiet, fail-silent. The limit: the
timebase is the chip's own clock, so accuracy is the clock source's (feed the chip a
disciplined clock for a real timestamping reference). One ARM on an external reference PPS
at start aligns the frame (the ARM rebases the lane to the edge, `src/pe_engine.v:1805-1814`).
Re-aligning every second would need the lane to count 1,000 units, but a lane has one LOOP
counter and no nesting (`test/pe_isa.py:788-800`), and the flag route fails on timing: a
lane released by WAIT keeps a stale stamp capped at 2^14 late and runs its next delays
early (`src/pe_engine.v:3108-3115`). The RTL change that would close it, from the desk: a
second per-lane loop counter (8 flops a lane, 40 flops, plus decode of a nested LOOP), or a
×1,024 delay prescale bit on no-op words.

**SMBus / PMBus with PEC (FITS).** Pins and program as I²C (open-drain `uio[1]`/`uio[2]`,
START / STOP / Sr generated by `model/pe_proto.I2C`), at d = 302 (≈ 100 kHz, inside SMBus's
10–100 kHz). The chip's stretch fault bound is 35 ms, the SMBus tTIMEOUT maximum
(`src/pe_engine.v:470-503`). PEC: SMBus CRC-8 (x⁸ + x² + x + 1) over every byte including
the address bytes. The chip has no CRC-8 (CRC_RX, opcode 15, reserved and unbuilt,
`test/pe_isa.py:134-142`), so the PEC is carried: on a write the host computes it and pushes
it as the last byte; on a read (PMBus READ_VOUT 8Bh: S addr+W cmd Sr addr+R lo hi PEC NACK
P) the PEC is received as a byte and checked by the host. Non-vacuity: a peer that returns a
corrupted PEC must turn the host check red; the master's NACK on the PEC byte is decoded by
sigrok.

**SPI NOR flash JEDEC ID (FITS).** Same pins and program shape as the FRAM:
`pe_proto.SPI.transactions([(1, 3)])` — CS low, 9Fh out, 3 bytes in, CS high: 5 words. The
flash changes MISO on SCK falling (hold ≥ 0 after it) and the chip samples at its own rise,
d ≥ 20 cycles later. Read-ID clocks reach tens of MHz with no minimum. Non-vacuity: the
three ID bytes are not all FFh (an absent part reads FF by the pull-up); must-fire: the
existing `M_CKRX_HEADER_PIN`. The board's real configuration flash is the foreign witness at
bring-up (with the FPGA held off the flash bus).

**I²S, low rate (FITS).** Pins: BCLK, WS, SD push-pull. Two ways, both expressible:
- *Generator:* A = SD, B = BCLK, K = 4 slots, A = [D, HOLD, HOLD, HOLD], B = [LOW, LOW, HIGH,
  HIGH]: SD changes at BCLK falling, the receiver samples at rising, cycle-exact. Bits ≤ 252
  cycles, so BCLK ≥ 238 kHz: 8.01 kHz stereo 16-bit is 234-cycle bits (slots 58/59). WS is a
  LEVEL on the owner lane, timed to change mid-BCLK-low with the LSB of the previous word,
  ± (r_i − 3) cycles against a 117-cycle low phase. SER every 8 bits (1,872 cycles, so SER
  + a no-op).
- *Engine:* self-clocked SHIFT 8 bits + SHIFT 7 bits + LEVEL WS + SHIFT 1 bit per 16-bit
  word (ORDER_MSB) at any d ≥ 20
  (BCLK ≤ 1.5 MHz), with BCLK's high phase stretched by the LEVEL's delay once a word
  (I²S receivers are static; sigrok is edge-based).

### Findings and recommended Phase B order

**No DOES NOT FIT.** Every protocol is expressible on the RTL as built; nothing needs to reach
Nathan before the lock as a blocker. Two limits are worth his sight because an RTL change
would remove them:
- IRIG-B / 1PPS cannot re-lock to an external PPS every second (one LOOP counter per lane,
  no nesting); fix sized above (≈ 40 flops + decode).
- 10BASE-T's frame depends on the host feeding a byte every 800 ns, and its FCS is host-
  computed (no on-chip CRC32; opcode 15 CRC_RX is reserved and unbuilt).

Three re-designs against the plan's "shape" column, all inside the ISA: SWD and MDIO read in
the clock-low phase on LEVEL-driven clocks (the self-clocked capture would race a target
that changes data on the rising edge); NEC IR and IRIG-B are host-fed unit engines, not the
symbol generator (its slots stop at 63 cycles).

Recommended Phase B order (tier order kept; inside each tier, the riskiest first):
1. Tier 1: **10BASE-T** (most limits to measure: host feed rate, TP_IDL window, seam), then
   SWD DPIDR (the LEVEL-clocked read), JTAG IDCODE, PS/2.
2. Tier 2: IRIG-B + 1PPS (FITS WITH LIMIT: measure the edge jitter and the 60 M-cycle
   period on a shortened bench), MDIO, SMBus/PMBus with PEC, SPI flash JEDEC ID, SPI modes
   0–3, I²C 100 kHz read.
3. Tier 3: DMX512 (FITS WITH LIMIT: measure the worst bit width), I²S, NEC IR, Manchester TX.

**10BASE-T (FITS WITH LIMIT), TX: normal link pulses + one frame.**
- *Pins:* TD+ and TD− as the generator's pins A and B (B = the complement), push-pull,
  on two `uo_out` pins, into the magnetics through the usual series resistors.
- *The 3-cycle half-bit is already done:* the generator's `manch` configuration is
  10 Mb/s Manchester at 60 MHz, 802.3 polarity, LSB first, two slots of 3 cycles, and
  `run_symgen` judges it cycle for cycle against the golden model
  (`test/symgen_model.py:123-127`, `test/run_symgen.py:56-63`). Inside a run the
  generator is cycle-exact and its slot counter is independent of dispatch, so the
  engine's D* = 20 never touches the 6-cycle bit. The engine only has to *load* a byte
  every 48 cycles (SER, delay 48 ≥ D*; seam bound B ≥ 2J + 2 = 4).
- *The frame:* preamble 7 × 55h + SFD D5h + 60 bytes + FCS = 72 bytes on the wire. SER
  pops from a TX queue only (`src/pe_engine.v:5363-5383`), so every frame byte is host-fed:
  one per 48 cycles (800 ns), the channel at 25 % of its 12-cycle byte, refill within
  800 ns of each pop, push ≥ 6 cycles before the slot (`docs/HOST_INTERFACE.md:638-690`).
  An empty holding register at a byte boundary ends the run (`src/pe_engine.v:6240`), so a
  late host truncates the frame. Program: either 72 SER words at d = 48 (fits: 72 + the
  rest ≈ 92 of 120 words), or a LOOP of 4 SERs (delays 40, 40, 40, 39 + W 33 = 192 = 4 ×
  48), which stays inside the one-byte holding window by ~15 cycles and must pass
  `pe_asm.check_symgen_seam`.
- *CRC32:* the chip has none (CRC_RX, opcode 15, is reserved and unbuilt,
  `test/pe_isa.py:134-142`). The host computes the FCS over the frame and feeds it as the
  last four bytes, complemented, in 802.3's bit order. Stated as host-computed, not
  on-chip.
- *TP_IDL (end of frame):* 802.3 holds the line high for at least 250 ns after the last
  bit, then returns to zero (14.3.1.2.1; the 250–375 ns figures to confirm against the
  standard). The Manchester config is written with idle A = 1, B = 0, so when the frame
  ends the pins go to the high state at once (`src/pe_engine.v:6240`); the next SYMDEF
  word 0 (the NLP config, idle 0/0) ends it, because the stopped generator drives its
  idle levels every cycle (`src/pe_engine.v:6230`). That SYMDEF is a dispatch on the
  lane's timestamp: placed at stop + 18 cycles it lands in a 15–22-cycle window with
  ± (r_i − 3) jitter, 3 cycles for a lone lane. It must never land while the generator
  is busy: SYMDEF then is CONFIG_ERR and halts the engine (`src/pe_engine.v:5419`).
  The engine cannot override the generator's pins with LEVEL instead: once the first SER
  runs, the generator writes its pins last, every cycle, until reset
  (`src/pe_engine.v:5374`, `:5665-5690`).
- *Normal link pulses:* 100 ns positive pulse every 16 ± 8 ms. Not on the engine path
  (D* = 20 cycles = 333 ns minimum pulse). On the generator: a second config, K = 2 slots
  [6, 1], A = [HIGH, LOW], B = [LOW, LOW], idle 0/0, and one SER with nbits = 1: a
  6-cycle = 100 ns pulse, then idle. The SER needs a host byte (an empty queue loads
  nothing, `src/pe_engine.v:5375-5382`): one byte per 16 ms. The 16 ms gap is 960,000
  cycles: three LOOPs of no-ops in sequence (each ≤ 255 × 1,278 cycles). Switching
  between the two configs costs 3 SYMDEF words each way, only while the generator is
  stopped.
- *RX is out of scope:* receiving 10 Mb/s needs a sample every 3 cycles; the recovered
  receive is a dispatch per bit at d ≥ D* = 20. Not asked for; stated so the claim is
  "transmits 10BASE-T".
- *The decisive Phase B measurement:* one simulated frame (≈ 3,456 cycles of frame plus
  one NLP interval shortened by bench parameter) with the host feed at the contract rate,
  decoded by a bench Manchester decoder and the FCS checked by an independent CRC32; plus
  the TP_IDL hold measured on the wire. Must-fires: one FCS bit flipped by the host (the
  judge goes red), and the host feed stalled one byte (the frame truncates, judge red).

**SPI modes 0–3 (FITS).** Pins: SCLK, MOSI, CS push-pull on `uo_out` 9–11, MISO input on
`uio[0]` (the shipped map); CLK_INV needs the `uo_out` clock, which this is. Opcodes: LEVEL
(CS, SCK park for mode 0/2), self-clocked SHIFT and SHIFTIN (level = 1), REARM; header
ORDER_MSB, FLAG_CLK_INV for modes 1/2 (`model/pe_proto.py:186-226`). Tightest timing: the
peer's MISO must be stable from the SCK rise to 2 cycles after it (33 ns); the shortest SCK
phase is d − (r_i − 3): 30 − 3 = 27 cycles (450 ns) for a lone lane at 1 MHz. No SPI minimum
is violated. Already measured: `run_spifram` decodes modes 1 and 2 with sigrok (39 and 38
reads, `docs/HOST_INTERFACE.md:967-971`) and modes 0/3; Phase B packages one gate with all
four modes judged by sigrok in the same run, a must-fire (M_CKRX_HEADER_PIN, the existing
one), and a CS-frame mode check off the trace.

**I²C 100 kHz with a read (FITS).** Pins: SCL, SDA open-drain on `uio[1]`, `uio[2]`.
Opcodes: START, STOP, LEVEL, self-clocked SHIFT / SHIFTIN, REARM (`model/pe_proto.py:67-163`).
Tightest timing: Sm tLOW ≥ 4.7 µs = 282 cycles, tHIGH ≥ 4.0 µs = 240 cycles; the shipped Sm
delay is 302 (`test/make_smoke_image.py:362`, t_LOW + jitter), and the HIGH counts from the
observed rise, so stretching is honoured (`docs/dev/PIN_FIELDS.md:22`). The read already exists
and is certified by sigrok at Fm (`run_ckack`: S A0 A 01 A 23 A Sr A1 A data A data NACK P,
non-vacuity by the NACK and an unanswered address). Phase B: the same program at d = 302.

**DMX512 (FITS WITH LIMIT), kept over MIDI.** Why DMX512: it shows more of the engine
(a 92 µs break and 12 µs mark-after-break in the same lane as a 250 kbaud data run, 513
slots fed live by the host) and its timing is tight enough to be a real test; MIDI is the
existing UART at a slower rate. Pins: one push-pull TX (`uo_out[0]`) into an RS-485 driver
(DE tied on, or a second push-pull pin). Opcodes: LEVEL (break 5,520 cycles as six words, or
a LOOP; MAB 720 cycles), then per slot LEVEL start (240), self-timed SHIFT of 8 bits
(`act_shift_timed`, d = 240), LEVEL stop + LOOP W making 480 cycles; 513 slots as LOOPs of
255 + 255 + 3 (one counter, used in sequence, not nested). Timing: 250 kbaud = 240 cycles
exactly (0 % rate error). The tight requirement is E1.11's transmit bit time 3.92–4.08 µs
(to confirm against the standard's table): ± 4.8 cycles. A bit is a dispatch gap, so its
width is 240 ± (r_i − 3). A lone lane with parked neighbours: the SPI-target image's A2 r_i is
6 (`docs/HOST_INTERFACE.md:779-782`), giving ± 3 cycles (50 ns) — inside. Busy co-resident
lanes push r_i to ~12 (± 9 cycles, 150 ns) — outside the transmit spec, though any receiver
sampling mid-bit still reads it. Host feed: one byte per 2,640 cycles (44 µs), refill within
44 µs of each pop. **The single measurement that decides it:** A2's r_i for the built DMX
image (pe_asm computes it) and the measured worst bit width on the wire; size: one lane,
one frame ≈ 1.27 M cycles. (MIDI, dropped: 31,250 baud = 1,920 cycles per bit exceeds the
1,023-cycle delay field, so each bit would be two words — a SHIFT and a no-op — or a LOOP;
it fit, at ≈ 20 words TX and ≈ 24 RX.)

**Manchester TX (FITS).** Pins: A (and B as the complement for a differential pair), any
pins, push-pull. Opcodes: SYMDEF × 3 (config), SER per byte, header FLAG_SYMGEN
(`test/run_symgen.py:101-130`). The `manch` arm is 10BASE-T-rate Manchester (3-cycle
half-bits, 802.3 polarity, LSB first) and is judged cycle for cycle against the golden model
(`test/symgen_model.py:123-127`). Inside a byte run the generator is cycle-exact (no dispatch
jitter); the only constraint is SER's cadence (seam bound B ≥ 2J + 2) and the host feed:
at 10 Mb/s one byte per 48 cycles (800 ns), i.e. the host channel at 25 % of its 12-cycle
byte. Slower rates: K = 4 slots of 63 reach 252-cycle bits; below that the host pre-encodes
two line bits per data bit onto a self-timed SHIFT at d = half-bit (20..1023).

**NEC IR (FITS), built differently from the plan's guess.** The symbol generator's slots
(≤ 63 cycles) cannot reach NEC's 562.5 µs unit (33,750 cycles) or the 38 kHz half-period
(789.5 cycles), and DRIVE_SAMPLE adds nothing. Two arms, both on one push-pull pin:
- *Baseband* (what a TSOP receiver outputs, what sigrok `ir_nec` decodes): every NEC element
  is a whole number of 562.5 µs units (leader 16 + 8, bit 0 = 1 + 1, bit 1 = 1 + 3, end 1),
  so the host feeds the frame as unit bits (≤ 153 units ≈ 20 bytes) and the lane is a
  per-unit engine, as in OneWire (`model/pe_proto.py:407-500`): SHIFT one bit (d = 1,000),
  a LOOP of 26 no-ops (1,000 + W 250 each), REARM — 33,750 cycles a unit, exact.
- *Carrier*: the host feeds carrier half-periods as bits (1010… inside a burst, 00… in a
  space) to a self-timed SHIFT at d = 790: 37.97 kHz, 50 % duty, ~10.7 kB per 67.5 ms
  frame (9.5 kB/s feed). Bursts quantise to 13.2 µs; 562.5 µs becomes 43 half-periods
  (566 µs, +0.6 %).
Engine jitter (≤ ~10 cycles, 0.17 µs) is negligible against either. Underrun sends zeros =
carrier off, so the polarity is chosen so an underrun is silence.

## Progress

(one line per protocol: date, verdict, gate, commit)

- 2026-12-06: Phase A desk verdicts for all 14 protocols of the re-scoped list (above); no
  gates yet.
- 2026-12-06: SWD DPIDR -- built: `test/run_swd.py` on `test/tb_t0.v` (SW-DP peer), `GATE swd: PASSED`. Two DPIDR reads (0x2BA01477): host samples == peer == sigrok `swd` (LINERESET, JTAG->SWD, IDCODE, OK, value); non-vacuity: the peer refuses the second loop's switch sequence as a malformed request. Must-fires red: noswitch (ACK 111, and sigrok red), highsample (the clock-high sample race: ACK 001 shifted), badpar (parity). Limit as Phase A: SWCLK 488 kHz (123-cycle LEVEL-driven period), 29 of 120 words.
- 2026-12-06: JTAG IDCODE -- built: `test/run_jtag.py` on `tb_t0` (TAP peer), `GATE jtag: PASSED`. TMS walk Test-Logic-Reset -> Shift-DR by self-clocked SHIFT, 32 TDO bits by self-clocked SHIFTIN (8+8+8+7, TMS 1, 1), 11 words, TCK 1 MHz: chip == TAP == sigrok `jtag` (DR TDO 0x4ba00477). Must-fires red: short (walk one clock short: chip one bit late while sigrok still reads the IDCODE -- chip != sigrok), bypass (BYPASS reads 0: host and sigrok red). No limit beyond TCK <= 1.5 MHz.
- 2026-12-06: PS/2 device -> host -- built: `test/run_ps2.py` on `tb_t0` (keyboard peer, 12.5 kHz), `GATE ps2: PASSED`. The chip as host: 11 x (ARM CLK fall, SHIFTIN DATA), 23 words; five frames 1C F0 1C 5A AA: chip == device == sigrok `ps2`, the deliberately bad-parity frame flagged by both (non-vacuity). Must-fire red: late (sample after the device moves DATA). Finding about the judge, not the chip: the pinned sigrok `ps2` decoder closes a stop bit on the next falling edge and so misreads back-to-back frames; the gate decodes each frame's own slice.
- 2026-12-06: MDIO clause 22 -- built: `test/run_mdio.py` on `tb_t0` (PHY peer, PHYAD 3), `GATE mdio: PASSED`. Per loop: write reg 16 = BEEF, read it back, read reg 2 (PHY ID 0141); chip == PHY == sigrok `mdio` (its WRITE / READ summaries). MDC LEVEL-driven, 488 kHz, MDIO sampled MDC-low; 33 words. Must-fires red: wrongphy (no answer: TA 1), highsample (the MDC-high race). Note: TA's first bit is unjudgeable on chip -- the releasing SHIFTIN samples the station's own last bit (CE5 OW2); 802.3 gives it no value, the PHY's 0 is judged.
- 2026-12-06: SPI NOR flash JEDEC ID -- built: `test/run_spiflash.py` on `tb_t0` (flash peer, any mode; run in mode 0), `GATE spiflash: PASSED`. CS, 9Fh, three self-clocked SHIFTIN bytes, 8 words, SCK 1 MHz: chip == flash == sigrok `spi`+`spiflash` (RDID EF 40 18). Must-fires red: wrongcmd (9Dh: FF FF FF), M_CKRX_HEADER_PIN build (chip reads 00, sigrok still reads the ID). No limit beyond SCK <= 1.5 MHz.
- 2026-12-06: SPI modes 0-3 certified -- built: `test/run_spimodes.py` on `tb_t0` (flash peer in each mode), `GATE spimodes: PASSED`. One READ JEDEC ID program per CPHA (park SCK low / high before CS), CLK_INV for modes 1 and 2; per mode: CPOL measured at every CS fall, chip == target == sigrok `spi`(cpol, cpha)+`spiflash`, and sigrok at the wrong CPHA does not find the ID. Must-fires red: mismatch, noinv, nopark. Program note (not a chip limit): a self-clocked SHIFTIN leaves SCK low, so the mode-3/1 program needs one LEVEL word to park SCK high before each select.
- 2026-12-06: I2C 100 kHz read -- built: `test/run_i2cread.py` on `tb_t0` (UM10204 24C02-style target), `GATE i2cread: PASSED`. Pointer write, Sr, two bytes (ACK, NACK), STOP at d = 302: chip == target == sigrok `i2c` (the whole sequence), plain and with a 50 us clock stretch after every target ACK; UM10204 Sm minima measured off the bus all met (t_LOW 4.88 us, t_HIGH 5.08, t_HD;STA 4.83, t_SU;STA 5.08, t_SU;STO 5.03, t_BUF 10.07, t_SU;DAT 4.55; f_SCL 98.8 kHz). Must-fires red: wrongaddr, fast (d = 150: t_LOW 2.3 us), noguard. **Finding (front-end, not RTL):** the Sr idiom `LEVEL SDA 1, LEVEL SCL 1, START` (run_ckack, `model/pe_proto.I2C` rule rstart) does not wait for a target that stretches SCL after the ACK before the Sr: LEVEL is not clocked and does not park on the observed rise, so START lands with SCL held low and the target reads it as data (measured: the noguard arm). Fixed in this image by a two-pin LEVEL ARM (SDA and SCL high) + a no-op d before START: 2 words.
- 2026-12-06: IRIG-B + 1PPS -- built: `test/run_irig.py` on `tb_t0` (reference PPS source), `GATE irig: PASSED`. A 1 ms unit engine (two host bits a unit, BRANCH_BIT on an output-only pin as the loop, so the lock ARM runs once): realtime arm at U = 60,000 -- IRIG edges 120,000 cycles apart (+-1 measured), lock latency 6 cycles after the reference edge, 1PPS 19-20 cycles after IRIG; frame arm at U = 300 -- one B00x frame decoded (day 340 12:34:56, year 26, SBS 45296), sigrok `pwm` duties only 20/50/80 %. Must-fires red: shortunit, badframe. **Limits as Phase A, now measured:** the timebase is the chip clock; one-time lock only; PPS-to-IRIG offset 20 cycles (333 ns) +- jitter. No sigrok IRIG decoder exists (checked on the pinned install): the frame reader is this gate's, the pulse widths are sigrok's.
- 2026-12-06: DMX512 -- built: `test/run_dmx.py` on `tb_t0` (observed outputs), `GATE dmx: PASSED`. BREAK 100 us, MAB 12 us, 513 slots 8N2 at 250 kbaud (self-timed SHIFT in three LOOPs, 20 words), host-fed: wire reader == host bytes, every edge within 2 cycles of its grid (E1.11 allows 4.8), sigrok `dmx512` == host bytes. **The limit, measured and re-stated:** the lever is the DMX lane's EDF deadline. At D_sched 20 every edge is on grid, parked or beside four D* neighbours; at D_sched 255 the parked lanes' keep-alive REARMs (D_sched 200) win ties and every start bit lands 12 cycles late (r_i - C = 12 > 4.8) -- the `loose` must-fire. Must-fires red: loose, shortmab, shortbreak. Note: a 24-cycle mark between slots (E1.11 allows it) because sigrok's dmx512 0.5.3 misses a start bit that follows the second stop bit directly.
- 2026-12-06: I2S low rate -- built: `test/run_i2s.py` on `tb_t0`, `GATE i2s: PASSED`. BCLK + SD from the symbol generator (4 slots 58/59/58/59: 234-cycle bits, BCLK 256.4 kHz, fs 8.01 kHz), WS by LEVEL on the owner lane, an always-taken BRANCH closing a 7,488-cycle stereo-frame body (16 words): receiver == sigrok `i2s` == the host's L/R samples; every WS change exactly 58 cycles into the LSB's low phase (window 1..116). Must-fires red: wslate, sdrise. No limit beyond the generator's BCLK floor (bit <= 252 cycles: >= 238 kHz) on this path.
- 2026-12-06: NEC IR -- built: `test/run_nec.py` on `tb_t0` (observed outputs), `GATE nec: PASSED`. Baseband: a 562.5 us (33,750-cycle) unit engine, host-fed unit bits, one full frame decoded by sigrok `ir_nec` (leader, address 00, command 45, complements right). Carrier: one SHIFT every 790 cycles (LOOP + BRANCH, no seam), phase-continuous bursts: period exactly 1,580 cycles = 37.97 kHz, the envelope of the first 40 units == the frame's. Must-fires red: badcmd (sigrok `Command# error`), fastcarrier (period 1,400). Cost note: ~25 min of simulation (two 4.4 M-cycle real-time frames); t0_common now kills the whole process tree on a timeout and scales the timeout with the run's length (a 600 s timeout had left an orphaned vvp).
- 2026-12-06: Manchester TX -- built: `test/run_manch.py` on `tb_t0`, `GATE manch: PASSED`. The symbol generator's 802.3 Manchester path (A, and B as its complement) at 10 Mb/s (3-cycle half-bits) and 1 Mb/s, host-fed frames 55x4 D5 DE AD BE, judged independently of symgen_model: an edge-interval decoder (short/long classes, sync on the first long, SFD alignment) reads D5 DE AD BE in every frame, B is A's complement throughout, and sigrok `ook` (Manchester, invert=yes -- it decodes the G. E. Thomas convention, measured) finds the SFD + payload once a frame. Must-fires red: thomas, skew. No limit beyond the generator's bit range (2..252 cycles).
- 2026-12-06: 10BASE-T TX -- built on the CRC unit (merge of a1/crc, 28f98f5): `test/run_10baset.py`, `GATE 10baset: PASSED`. One 16 ms loop: a 64-byte frame (preamble, SFD, ff..ff / 02:00:00:00:00:01 / 88b5 / 46 bytes) on the generator's Manchester path at 3 cycles a half-bit, the FCS emitted ON CHIP by CRC EMIT (CRC-32 reflected, init ones, xorout): an independent decoder + zlib.crc32 agree (FCS 3791d1c5, residue 2144DF1C), a flipped payload bit fails the check (non-vacuity); TP_IDL 18 cycles (250-375 ns window); a normal link pulse every 16 ms, 6 cycles (100 ns) wide. Must-fires red: M_CRC_EMIT_HOST (FCS = host bytes 01555555), noemit (DEADBEEF), nlpfast (4 ms). Phase A's limit (b) (host-computed FCS) is gone; (a) stands: **the host must feed the frame's bytes at one per 48 cycles (800 ns, 1.25 MB/s)** -- a late byte ends the frame. tshark is not installed (checked), so the Ethernet parse is the gate's own. CI cost ~7 min.
- 2026-12-06: SMBus / PMBus with PEC -- built on the CRC unit: `test/run_smbus.py` on `tb_t0` (an SMBus device with its own CRC-8 PEC), `GATE smbus: PASSED`. WRITE WORD VOUT_COMMAND 0CCDh: the PEC 39h emitted ON CHIP (CRC EMIT), the device ACKs it; READ WORD READ_VOUT after a guarded repeated START: the PEC 79h (the Sr address included) CHECKED ON CHIP (CRC CHECK + BRANCH_BIT on VPIN 13). sigrok `i2c` and an independent CRC-8 agree; UM10204 Sm timing met. Non-vacuity: the device's inverted PEC is caught (the verdict pin, uo_out[3], pulled low). Must-fires red: M_CRC_CHECK_ALWAYS_OK, noemit. **Finding (toolchain, not RTL):** `pe_isa.crc_problems` refuses every non-byte word on the CRC owner lane, PAUSED or not (design decision 7), so it refuses all 11 I2C ACK slots of this image; the RTL folds only while accumulation is on, and PAUSE / RESUME around each 1-bit word gives the right PEC (measured). The gate requires those 11 to be crc_problems' ONLY complaints until the rule is refined. Program rules found: a word after a clocked SHIFTIN times SCL's HIGH (CRC CTRL words at 20 cycles gave a 733 ns t_HIGH: they carry d); an open-drain lane's LEVEL can only pull a uo_out pin low (the verdict is a sticky low). The guarded Sr is sr_guard's two words built from pe_isa encoders; the a1/pitarea helper was not merged.
- 2026-12-06: agent 1's ruling applied -- a1/pitarea merged (5a699ca); `pe_isa.crc_problems`' whole-byte rule now refuses a non-byte word only where accumulation MAY be on (`crc_acc_may_on`, a dataflow over `lane_reach`: START / RESUME on, PAUSE off, joins on-if-any); run_crc gains its static must-fires (pause skipped on one branch path -> refused, no PAUSE -> refused, PAUSE on every path -> accepted); the SMBus image is accepted with no exemption; run_smbus and run_i2cread build the guarded Sr from `pe_proto.sr_guard`. Rerun green: run_crc, run_smbus, run_10baset, run_i2cread, pe_asm, admissible_images, mutant_arms, mutant_kills, stored_numbers, except.
