# Blind protocol test: the rules, frozen before the first blind trial

Written 2026-12-26, before any blind trial was run. The code is the commit this file is added on top of:
`47519d152f2346379d898b9d82935e4d22e47e71`. Nothing in the listener, the playback, the judge or the signal generator changes until all
40 trials are done.

## The test

1. A Raspberry Pi Pico 2 draws one signal from its hardware random source: the kind, wires, rates, data and CRC. It
   plays the signal on up to three wires and prints only the sha256 of its answer behind 16 random bytes.
2. The chip (the RTL on the FPGA at 60 MHz) listens. The PC names the signal from the chip's captures alone.
3. The claim, and the playback program built from it, are written to the record. Only then may the answer be asked for.
4. The chip plays the program on three other lines, and the Pico records them.
5. The Pico reveals its answer. It must match the sha256 from step 1. The judge scores the claim and the playback.

The draw is uniform over eight kinds: WS2812, DShot, UART, UART with a CRC, SPI, I2C, and two decoys the listener has
no name for (SENT and random edges). The count of each kind is not fixed in advance.

## The count

**40 trials, started one after another. Every trial started is one of the 40.** No trial is repeated, replaced or left out.

- If a run stops (a cable, the board, a program error), the trial it stopped in is VOID and counts as one of the 40.
  The remaining trials go on in a new run with the same code.
- If a bug is found, it is reported. It is not fixed before the 40 are done.

## The verdicts

| Verdict | Meaning | Counts as right |
|---|---|---|
| NAMED AND PLAYED BACK | kind and every claimed detail right, and the playback passed the judge | yes |
| DECOY REFUSED | a decoy, answered UNKNOWN | yes |
| NAMED, NO PLAYBACK | right, but no program could be built | no |
| NOT NAMED | a real protocol, answered UNKNOWN or NO SIGNAL | no |
| FAIL | a wrong claim, a named decoy, or a playback the judge refused | no |
| VOID | the trial did not finish | no |

The headline is the number right out of 40. Reported beside it: the number of trials with a wrong claim, the decoys
refused, every miss by name, and any detail the listener left out (`score.missing` in the record). A trial can be
right with a detail left out; those are counted separately.

## The limits

As in the code: `score` and `near_width` in `fpga/host/blind.py`, `judge` in `fpga/host/blind_play.py`.

| What | Limit |
|---|---|
| Pulse width, named | 4 % or 1.6 cycles, the larger |
| UART bit time, named | 1 % or 0.6 cycle, the larger |
| SPI / I2C half clock, named | 2 % or 0.6 cycle, the larger |
| Pulse width, played back | 1 % or 1.6 cycles, the larger |
| UART bit, played back | 1 % or 0.6 cycle, the larger; every edge within 0.25 bit of its place |
| SPI half clock, played back | 3 % or 1.5 cycles, the larger |
| I2C half clock, played back | 15 % or 1.5 cycles, the larger |
| Wires, SPI mode, data | exact |
| CRC, named | the same check bytes on 24 fresh frames |
| CRC, played back | right on every frame; at least 3 whole frames (UART, SPI, I2C) |

## What this test does not show

- We chose the eight kinds, and the listener was written knowing them. The draw is blind; the pool is not.
- The practice runs, with known signals, are in `fpga/bench/switchboard/records/blind_practice_*`, failures included.
  The pulse-width limit was widened during practice, before this freeze; the reason is in `near_width`.

## sha256 of the main files (git's bytes)

| File | sha256 |
|---|---|
| `fpga/host/blind.py` | `4040686d73b8e636ae95fb2a0dc9563eec4655eb512df78ffa1a64821130630d` |
| `fpga/host/blind_play.py` | `42d3d4591463157f38fcd92e324f7713ccbb7725e14aaa1e3086dca737a0fc79` |
| `fpga/host/blind_bench.py` | `d121b09b1de4f3609c70a205f84d04da4e0c17a18b84593366dae3ca7da58625` |
| `fpga/bench/pico/blind_src.py` | `c373a9597f0a171c8cf0386b298b0d4672edd3128c117359e4410d5128cefb84` |
| `fpga/bench/pico/blind_rec.py` | `90426bf082b9c76c253688552ffbab04b46dbc8a14dd97e6dd67a5c25d5ad7f5` |

Bitstream: `09872a6945bba64229bf2054fe67b5855a8d0715671f7283c357a9867ee0d95a`
