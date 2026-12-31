# Can AI models program this chip for protocols it was not designed for?

**So far, 6 of 6 programs score [FIRST TRY](#what-first-try-means): each passed on its first valid run on real hardware, unchanged.** One of them had two
earlier runs [spoiled by our own bench](#runs-spoiled-by-our-bench). The trial is still running: 6 of the 10 programs have been on the bench.

Two AI models each wrote a program for each protocol. They had the chip's manual, an assembler, a simulator, the protocol's public specification and
the wiring. They had no access to this repository, to any protocol program of ours outside the manual, to the web, or to each other's work. The
protocols were drawn at random after the chip was locked, and the rules, the judges and the programs were sealed before anything ran on hardware.

*Last updated 2026-12-31.*

## Results

| Protocol, real part | Author | FIRST TRY | Same files, nine more runs | Control (must fail) | FIRST DRAFT |
|---|---|---|---|---|---|
| **AM2302** temperature and humidity sensor | Claude Fable 5.2 | **pass** | 9 of 9 | failed, as required | pass |
| **AM2302** | GPT-6.3 Astra | **pass** | 9 of 9 | failed, as required | same `main.py` as the hand-in, not run separately |
| **SD card, native mode**, 32 GB microSD | Claude Fable 5.2 | **pass** ([after two runs spoiled by our bench](#runs-spoiled-by-our-bench)) | 9 of 9 | failed, as required | fail |
| **SD card, native mode** | GPT-6.3 Astra | **pass** | 9 of 9 | failed, as required | fail |
| **AVR TPI**, ATtiny10 microcontroller | Claude Fable 5.2 | **pass** | 9 of 9 | failed, as required | fail |
| **AVR TPI**, ATtiny10 | GPT-6.3 Astra | **pass** | 9 of 9 | failed, as required | fail |
| STM8 SWIM, STM8S001J3 | both | not run yet | | | |
| Oregon Scientific weather sensor | none | [NO PART](../dev/flex/DRAW_RECORD.md): it could not be bought | | | |
| HD44780 text display (next in the draw, reported beside the five) | both | not run yet | | | |

What each pass had to show:

- **AM2302:** temperature and humidity with a right checksum, and the humidity rises when somebody breathes on the sensor. The control is the same
  program with the sensor unplugged.
- **SD card:** the card's identification register with a right CRC, then one 512-byte block written, and the same bytes read back with a right CRC. The
  control is the same program with the card out of its slot.
- **AVR TPI:** the ATtiny10's three signature bytes, 1E 90 03, read over its programming interface. The control is the same program with the chip taken off
  the breadboard.

The chip here is the submitted design, v2.3, running on an FPGA at its own 60 MHz clock. The programs were written for v2.2. Between the sealing and the
first bench run we fixed two bugs in the chip, both in one instruction that none of the ten programs uses ([addendum 3](../dev/flex/FLEX_ADDENDUM_3.md)).

## What FIRST TRY means

> **A program scores FIRST TRY only if the exact files the author handed in pass on the real part, the first time they are ever run on hardware, with
> nothing changed by anyone.**

That is the definition [locked before the draw](../dev/flex/FLEX_ADDENDUM_2.md). In plain words:

- **It means first try on hardware.** The authors could practise in the simulator, up to 200 runs. The table below shows how many they used.
- **It does not mean zero-shot.** The models could test and fix their programs in simulation, and have probably read about these protocols in training.
  What they had to do new was write for this chip.
- **Nobody helped.** No person fixed a typo, a pin number or a constant. The files that ran have the sha256 values
  [sealed on 2026-12-28](../dev/flex/HANDINS_SEALED.md), two days before the first run.
- **No hardware feedback.** No version of any program had been near the chip, and no author had seen a capture or a bench result.
- **The first run that the bench did not spoil decides.** A run is spoiled only if a fault in our wiring, parts or equipment is
  [found and named](../dev/flex/FLEX_ADDENDUM_1.md). If no fault is found, the failure counts. Every spoiled run is published.
- **A pass needs its control to fail.** The same program must fail with the part taken away.

**FIRST DRAFT** is something else: the first program the author sent to the simulator, before seeing any result from it. It is scored separately.

| Program | Simulator runs before handing in | Output tokens |
|---|---|---|
| AM2302, Claude Fable 5.2 | 6 | 42,112 |
| AM2302, GPT-6.3 Astra | 2 | 5,909 |
| SD card, Claude Fable 5.2 | 14 | 124,937 |
| SD card, GPT-6.3 Astra | 6 | 18,952 |
| AVR TPI, Claude Fable 5.2 | 7 | 83,500 |
| AVR TPI, GPT-6.3 Astra | 6 | 10,710 |

## What went wrong

### Runs spoiled by our bench

Claude's SD program ran twice before the run that counts. Neither fault was in the program, and the same sealed files ran each time.

1. **[21:36](evidence/sd_claude/SPOILED_1.md):** our own wiring check had left the card in its other mode (SPI), which only a loss of power ends.
2. **[21:38](evidence/sd_claude/SPOILED_2.md):** a resistor leg touched the metal of the card's breakout board and held one line low, which puts the card into
   SPI mode.

After rewiring, a check in the card's normal mode passed. The next run of the program, at 22:40, passed and is the FIRST TRY.

The first fault is not on the list of examples in our locked rules. We treated it as a setup mistake of ours, and say so in its note.

### Both SD first drafts failed

In both, the card answered and the program could not hear it: the chip was still driving the wire it was listening to. Both authors had
fixed that by the time they handed in.

### Both AVR TPI first drafts failed

In both, the ATtiny10 sent the right signature, and the capture shows it. The program did not read it back correctly and reported nothing. Both authors had
fixed that by the time they handed in.

### Repeats without a capture

Four repeats ran without a saved capture, so they could not be judged: one for each AM2302 program, one for Claude's SD program, and one for Claude's AVR TPI
program. Each was replaced by a tenth run, and is named in that folder's `REPEATS_NOTE.md`. In all four, the program itself reported a good result.

## Check it yourself

The judges were written and [sealed](../dev/flex/JUDGES_SEALED.md) before any author started. They read the logic analyser's capture and the run's
record, and trust neither the chip nor the program. They need Python 3 and numpy. From this folder:

```bash
python judges/sd.py.txt evidence/sd_gpt/bench_hand_in_1_2026-12-30_224120.json evidence/sd_gpt/first_try.dsl
python judges/sd.py.txt evidence/sd_claude/bench_hand_in_1_2026-12-30_224024.json evidence/sd_claude/first_try.dsl
python judges/avr_tpi.py evidence/avr_tpi_claude/bench_hand_in_1_2026-12-31_162311.json evidence/avr_tpi_claude/first_try.dsl
python judges/avr_tpi.py evidence/avr_tpi_gpt/bench_hand_in_1_2026-12-31_162400.json evidence/avr_tpi_gpt/first_try.dsl
```

`.dsl` files open in DSView, the analyser's own program.

Three sealed files carry an extra `.txt` in their name, `judges/sd.py.txt` and `first_draft/tb.v.txt` in `evidence/am2302_claude/` and
`evidence/avr_tpi_claude/`, so that this repository's own code checks pass over them. Their contents, and so their sha256 values, are the sealed ones.

| | Where |
|---|---|
| The programs | `hand_in_1/` and `first_draft/` in each folder of [`evidence/`](evidence/) |
| Captures, records and verdicts | the same folders; the nine repeats are in `repeats/`, records and verdicts only for now |
| What the authors were given | [the opening message](tasks/OPENING.md), [the guide](tasks/GUIDE.md), and the tasks: [SD card](tasks/sd.md), [AM2302](tasks/am2302.md), [AVR TPI](tasks/avr_tpi.md) |
| The rules, locked before the draw | [the freeze](../dev/flex/FLEX_FREEZE.md), [spoiled runs](../dev/flex/FLEX_ADDENDUM_1.md), [the scores](../dev/flex/FLEX_ADDENDUM_2.md), [the move to chip v2.3](../dev/flex/FLEX_ADDENDUM_3.md) |
| Proof of dates | the `.ots` file beside each of those documents: an OpenTimestamps proof, anchored in Bitcoin |

Still to be published: the captures of the repeats, and the authors' full transcripts.

## Limits

- It is a small sample: five protocols drawn from a pool of twelve, and we wrote the rules that made the pool.
- The wiring and any level shifters are ours. The authors did not design them.
- The programs run on a PC that loads and feeds the chip. The timing on the wire is the chip's.
