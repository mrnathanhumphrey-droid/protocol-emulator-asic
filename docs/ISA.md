# Instruction set

One 32-bit action word per instruction, five lanes, 20 opcodes. The bit layout of
the image, every header field and every action-word field, each cited to the RTL
line that decodes it, is written in [ENCODING.md](ENCODING.md);
[`test/pe_isa.py`](../test/pe_isa.py) is its reference implementation, and
`model/gate_encoding_doc.py` checks on every push that the two, the RTL, and the
layout tables on this page agree. This page is a reader's summary.

## Image layout

| bytes | content |
|---|---|
| 0–29 | five lane headers, 6 bytes each, lane 0 first |
| 30–31 | magic `0x56 0x32` |
| 32–511 | action words, 4 bytes each, big-endian; word `w` at byte `32 + 4w` (120 words) |

Unused words: `3F BF F0 00` (a parked `REARM` on no pin).

## Lane header (48 bits, big-endian)

| bits | field | width | meaning |
|---|---|---|---|
| 47:44 | `pin` | 4 | data pin |
| 43:40 | `clkpin` | 4 | clock pin; 15 = none |
| 39 | `mode` | 1 | 1 push-pull, 0 open-drain |
| 38:29 | `t` | 10 | bit period, cycles |
| 28:25 | `flags` | 4 | bit 0 `HALF_HIGH`, bit 1 `CLK_INV`, bit 2 `SYMGEN`, bit 3 reserved (refused) |
| 24:17 | `dsched` | 8 | EDF deadline, cycles after release |
| 16:9 | `dtol` | 8 | tolerated response (analysis only) |
| 8:1 | `base` | 8 | first word index |
| 0 | `order` | 1 | 0 LSB first, 1 MSB first |

## Action word (32 bits, big-endian)

| bits | field | width | usual meaning |
|---|---|---|---|
| 31:27 | `op` | 5 | opcode |
| 26:23 | `pin` | 4 | pin 0–11, a virtual pin 12–15, or 15 = none |
| 22 | `level` | 1 | level to drive, edge to wait for, or "self-clocked" on a shift |
| 21:12 | `delay` | 10 | cycles from this action's release to the next (0–1023) |
| 11:8 | `count` | 4 | bit count, or modifier bits |
| 7:6 | `q` | 2 | TX queue |
| 5:2 | `pinb` | 4 | second pin |
| 1:0 | `mod` | 2 | modifier |

Several opcodes reuse fields for immediates and targets; each is listed below.
A field an opcode does not read must be 0, and the encoder refuses a value that
does not fit its field rather than truncating it.

**Pins.** 0–7 = `uio[0..7]`, 8–11 = `uo_out[0..3]`, 15 = none. Virtual pins,
readable by `BRANCH_BIT`: 12 READY (USB response buffer sent), 13 CRC_OK (CRC
unit or USB CRC16 or CAN CRC15 verdict), 14 STUFF_ERR, 15 ADDR_OK (USB token
address check; USB lane only).

## Opcodes

| op | name | what it does | fields |
|---|---|---|---|
| 0 | `LEVEL` | drive `pin` to `level` (a release on an open-drain pin) | `mod` 1: complementary pair (`pinb` = not `level`); `mod` 3: both `pin` and `pinb` low (USB SE0) |
| 1 | `SHIFT` | transmit bits from the lane's TX queue `q` | `level` 1 on a lane with a clock pin: self-clocked, drives both clock phases, a whole byte in one action; `mod[1]` self-timed: `count + 1` bits, one per `delay`; otherwise one bit per action |
| 2 | `SHIFTIN` | receive bits into the lane's RX register; a full byte goes to the host | self-clocked (`level` 1, clock pin) or self-timed (`mod[1]`, `count` bits). With `level` 1 and self-timed: the USB receive on lane 0 (NRZI, unstuffing, `mod[0]` feeds CRC16), the recovered NRZ receive on lanes 1–4, CAN mode on lane 1 with `mod[0]` |
| 3 | `READBIT` | sample one bit of `pin`, unclocked | |
| 4 | `START` | I²C START on the lane's data and clock pins | |
| 5 | `STOP` | I²C STOP | |
| 6 | `ARM` | park the lane until an edge on `pin` (`level` 1 rise, 0 fall); `delay` is the timeout, 0 = none | `count[0]` HALF: rebase to edge + `t/2`; `count[1]` QUAL (USB): only after an SE0 run; `count[2]` WINDOWED: judge against the preceding `WIN`, `delay` is the upper bound; `mod[0]`: release when `pin` and `pinb` both sit at `level`; `mod[1]` FALLTHROUGH: a timeout continues at PC+1, an edge goes to PC+2. Without FALLTHROUGH a timeout halts the lane |
| 7 | `REARM` | periodic release: adds `delay` to the stored timestamp | `level` 1: loop to `base`; `level` 0: repeat this word (park) |
| 8 | `BRANCH_BIT` | sample `pin`; equal to `level` → word `delay`, else next | wait `W` = `{count, pinb}`, 33–255 cycles to the successor's release |
| 9 | `CMP_BRANCH` | compare the lane's received byte, in wire order, with an immediate under a mask | immediate `{pin, delay[9:7], level}`; target `delay[6:0]`; `W` as above; `q[0]` invert; `q[1]` compare the USB packet's PID; `mod` mask: `FF`, `FE`, `F0`, `0F` |
| 10 | `LOOP` | run the body from word `delay[6:0]` to here exactly `n` times, then fall through | `n` = `{pin, delay[9:7], level}`, 1–255; `W` as above |
| 11 | `SHIFTI` | transmit an 8-bit immediate, self-timed | byte spread over `{count, q, delay[9:8]}`; bit time `delay[7:0]` |
| 12 | `DRIVE_SAMPLE` | drive `pin` and sample `pinb` at the same instant, `count + 1` bits | `mod[1]`: drive from the TX queue instead of `level` |
| 13 | `SER` | hand one byte to the symbol generator; pins A = `pin`, B = `pinb` | `count` = bits − 1; `delay` = the byte time; `q` the queue |
| 15 | `CRC` | configure or control the CRC unit; the first `START` sub-op binds the owner lane | `mod` 0 / 1: polynomial low / high 15 bits; 2 START (width, direction, init, xorout); 3 CTRL: `pin[1:0]` PAUSE, RESUME, EMIT `count` bytes, CHECK `count` bytes |
| 16 | `POST` | add one count to event flag `pinb[2:0]` at writeback | |
| 17 | `WAIT` | hold the lane until flag `pinb[2:0]` has a count, then take it | |
| 22 | `SYMDEF` | write symbol-generator config word `mod` (0–2) from the 25 bits between `op` and `mod` | slot lengths and per-pin slot codes (low, high, data, not-data, hold, toggle) |
| 23 | `OBSERVE` | copy flag `pinb[2:0]`'s count into the RX register, take nothing | for `CMP_BRANCH` |
| 24 | `WIN` | open the lane's 10-bit window at writeback | lower bound `{count, q, pinb}`; `mod` prescale ×1 / ×16 / ×256 / ×4096 |

Reserved and refused at load: 14, 18–21. Unassigned, also refused at load: 25–31.

## Timing rules

These are enforced by the assembler; the ones marked *chip* are also enforced in
hardware with CONFIG_ERR.

| rule | value |
|---|---|
| minimum spacing between a lane's timed actions | `D* = 20` cycles (a delay-0 `ARM` is the one exception) |
| branch / loop wait `W` | 33–255 cycles |
| CRC owner lane: bytes apart | ≥ 11 cycles |
| a lane co-resident with the USB receive | every action ≥ 57 cycles apart, `dsched` ≥ USB lane's + 17 |
| a FALLTHROUGH `ARM` at another FALLTHROUGH `ARM`'s PC+1 or PC+2 | refused (*chip*) |
| open-drain lane on `uo_out` | refused (*chip*) |
| a second symbol-generator owner | refused (*chip*) |
| CRC: one owner lane; whole-byte words wherever accumulation may be on (a dataflow over every path); not on the USB or CAN receive lane | refused; a `CRC` control word from a non-owner lane is also refused (*chip*) |
| a TX queue used by two lanes, or a lane using two queues | refused |
| `WIN` placement | directly before its windowed `ARM`, or with one `LEVEL` between |
| event flag counts | the assembler proves no flag runs 8 ahead on any path, or refuses |

## The assembler's verdict

`model/pe_asm.py` either refuses a program (illegal: the failing lane and rule
named) or builds it and stamps it with a timing certificate: the program's
minimum action spacing `d_min`, its jitter `J`, and whether it is certified.
`--require-cert` turns an uncertified stamp into a refusal. See
[PROGRAMMING.md](PROGRAMMING.md).

## Where the detail lives

- The bit layout, field by field, with a worked decode: [ENCODING.md](ENCODING.md)
- Encodings and every refusal: [`test/pe_isa.py`](../test/pe_isa.py)
- Host side of the ISA (load, queues, frames): [HOST_INTERFACE.md](HOST_INTERFACE.md)
- CRC unit: [dev/CRC_DESIGN.md](dev/CRC_DESIGN.md)
- Fetch and dispatch, read from the RTL: [PORT_SPEC.md](PORT_SPEC.md)
- Which pin field each datapath reads: [dev/PIN_FIELDS.md](dev/PIN_FIELDS.md)
