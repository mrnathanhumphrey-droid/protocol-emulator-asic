# Track 0 — 13 protocols as images on the chip as built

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

## The 13

| # | Protocol | Shape on the chip | Builds on |
|---|---|---|---|
| 1 | SPI modes 0–3, certified | clocked shifter, four CPOL/CPHA | spim25 (mode 3), run_spim_witness, run_spitgt |
| 2 | I²C 100 kHz | open drain, clocked | run_i2c (certified write); add a read |
| 3 | MIDI | UART 31,250 baud, TX and RX | run_uarttx, run_uartrx |
| 4 | DMX512 (RS-485 framing) | UART 250 kbaud, break + mark-after-break, 513 slots | run_uarttx |
| 5 | Manchester TX | symbol generator | run_symgen (Manchester arms) |
| 6 | NEC IR | pulse-distance timing on DRIVE / the symbol generator | run_drive_sample, run_symgen |
| 7 | Wiegand | two open-drain lines, pulse per bit | run_drive_sample |
| 8 | PS/2 (device to host) | open drain, device-clocked, 11-bit frame | run_onewire (open drain), run_i2c |
| 9 | JTAG IDCODE | TCK/TMS/TDI/TDO, TAP walk to the IDCODE register | clocked shifter |
| 10 | SWD DPIDR | SWCLK/SWDIO, turnaround, read DPIDR | clocked shifter, drive + sample |
| 11 | MDIO | MDC/MDIO clause-22 read and write, turnaround | clocked shifter |
| 12 | I²S, low rate | BCLK/LRCLK/SD, one stereo frame | clocked shifter |
| 13 | HD44780 | 4-bit parallel + RS/E, init sequence + a write | pin count is the question |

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

### Phase A — feasibility, all 13, from the desk (first deliverable)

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

Build in this order, so the evidence accrues fastest and the riskiest fits are tested
earliest:
1. The three nearest to existing gates: SPI modes 0–3 certified, MIDI, I²C 100 kHz read.
2. Every protocol Phase A marked FITS WITH LIMIT, so the limit is measured, not assumed.
3. The rest, the most judge-visible first: JTAG IDCODE, SWD DPIDR, NEC IR, DMX512, PS/2,
   Wiegand, MDIO, I²S, Manchester TX, HD44780.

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

(agent 3 fills this in)

## Progress

(one line per protocol: date, verdict, gate, commit)
