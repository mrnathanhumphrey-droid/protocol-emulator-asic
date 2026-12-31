# Flexibility trial: the rules, locked before the draw

Written 2026-12-27, before the draw and before any program for a protocol in the pool was written.

**The question:** can the locked chip run a protocol it was not designed for, on a real bought part, from a program written
after the lock by an author who has never seen this repository?

The chip is tag `v2.2-lock`, commit 3206826a. The bench runs its FPGA build at 60 MHz (bitstream sha256
`09872a6945bba64229bf2054fe67b5855a8d0715671f7283c357a9867ee0d95a`). Neither changes during the trial.

## The pool

It starts from every name in sigrok's public protocol decoder list (sigrok.org/wiki/Protocol_decoders, revision 16688, plus
one name found only in its source tree): 209 names.

| Step | Rule | Left |
|---|---|---|
| 1 | Not a wire protocol of its own; already in our repository; electrically impossible for the chip; or no real part on sale | 39 |
| 2 | No in-stock US seller found for the main part: LANC, SBUS, RC-5, floppy, PT2272, DCC, TLC5620, SLE4442 | 31 |
| 3 | Close relative of a protocol we already run: it sends its bits the same way, with the same turn-taking | 16 |
| 4 | Parts cost over $50: HDMI-CEC, DALI, Commodore IEC, SAE J1850 | 12 |

Out at step 3: MIDI, Modbus RTU, LIN, ISO 7816 (UART); RDM (DMX512); Microwire, SSI (SPI); digital caliper (PS/2); SDQ
(1-Wire); TDM audio (I2S); cJTAG (JTAG); RC-6, Sony SIRC (NEC infrared); step/direction (servo PWM); MMC (SD, which stays).

| Protocol | Real part | What counts as success |
|---|---|---|
| AM2302 | Seeed 101020019 | Temperature and humidity with a right checksum, and the humidity rises when breathed on |
| AVR PDI | Microchip ATXMEGAE5-XPLD | The device ID of the ATxmega32E5 |
| Oregon Scientific | THGR122NX sensor, 433.92 MHz receiver | The decoded value equals the sensor's own display |
| SD native mode | any microSD card | Its ID register with a right CRC, and a written block reads back |
| S/PDIF | coax to analog audio converter | The converter's output is the tone that was sent |
| STM8 SWIM | ST STM8S001J3M3 | Bytes written to its memory read back |
| USB Power Delivery | USB-C charger, 30 W or more | The charger's list of voltages, and a 5 V request accepted |
| Wiegand 26 | Seeed 113020002 | The number printed on the card, both parity bits right |
| UNI/O | Microchip 11LC010 | Written bytes read back after a power cycle |
| AVR TPI | Microchip ATtiny10 | Signature 1E 90 03 |
| IrDA SIR | Microchip MCP2120 | It turns our pulses into the right serial text, and its pulses are read rightly |
| HD44780 | Adafruit 181 display | The chosen text on the glass |

If a named part cannot be bought, another part that speaks the same protocol may stand in, and the record says so.

**Known before the draw:** old planning notes in the repository name Wiegand and HD44780 as ideas that were dropped, and a
comment in a test model names S/PDIF's line code. There is no program for any of the 12.

## The draw

drand's quicknet chain, round **35219812**, published 2026-12-28 13:00:00 UTC (8:00 AM Eastern). `draw.py` ranks the names
by sha256(randomness + "|" + name), lowest first. The first five are the trial. AVR PDI and AVR TPI are siblings, so
whichever ranks second of the two is skipped; that makes each a little less likely than the others (34 % against 43 %).

**No replacements.** Every drawn protocol is in the count, whatever happens to it. If no part can be bought in time, it is
reported as NO PART, and the next in rank is run and reported beside the five, not instead of it.

## The authors

- Two for each protocol, one Claude model and one GPT model: **10 programs**. The exact models are in the record.
- Each works in a new session with no web access. It is given the chip's manual (`ISA.md`, `PROGRAMMING.md`,
  `HOST_INTERFACE.md`), the assembler, a simulator that runs a program and returns the pin waveforms, the public spec
  below, the part's wiring, and the row of the table above.
- It is not given the repository, any protocol program of ours, our planning notes, or the other author's work. If the
  manual holds an example program, it stays in and is named in the record.
- Limit for each program: 200 simulator runs and 200,000 output tokens. Every transcript is published whole.
- The package is tried first on one protocol we already run. That practice is not counted.

## The judges

After the draw, a separate session writes one judge for each drawn protocol from the public spec and the table above. The
judges are timestamped before any author starts. A judge reads the logic analyser's capture where the signal can be captured,
and must first refuse planted bad captures. What the part itself shows (a display, a tone) is recorded on video or audio.

## The count

| Result | Meaning |
|---|---|
| FIRST TRY | passes on the bench as handed in |
| AFTER FEEDBACK | passes within two repair rounds; the author sees only the judge's output and the capture |
| FAIL | anything else, a program that was never finished included |

Every pass needs a control, named before the run (part unplugged, wrong address, wrong key or wrong checksum), that fails.
A run spoiled by our own wiring or a broken part is recorded and run again with the same program.

The headline is the number of the 10 programs that passed, the first-try count beside it, and every failure by name.
Beside it: for how many of the five protocols at least one author passed.

## What this trial does not show

- We wrote the rules that cut the list, knowing the names on it.
- Five protocols is a small sample.
- Level shifters, sockets and wiring are ours, made after the draw. The authors do not design them.
- The simulator's model of each part, if an author wants one, is the author's own.

## sha256

`draw.py`: `3b219698577ef4b2f5b35e41233345eaa014953c0c6ab7b1389c82fc6662a4c6`

| Spec | Source | sha256 |
|---|---|---|
| am2302.pdf | cdn-shop.adafruit.com, AM2302 datasheet | `e2827d9b41ae5e3d578580bc4f9c13865169a2ea6336f5a85d8d13d0279b2b43` |
| hd44780.pdf | Hitachi HD44780U | `4324d67ec14fc8e7ba8cf7db7256749c9b80b94b3f8bedfa614a0d2839c7dea9` |
| irda.pdf | Microchip DS21618B, MCP2120 | `084e618aaa15a6a89feaa09f954965cc3ad99151ab5209559c364caa702865cf` |
| oregon.c | rtl_433 source, oregon_scientific.c | `51290bd9bd4c0395f861872a217e2e7d6d088ffdcfab6c5bb59ef7c053abe471` |
| pdi.pdf | Microchip 8331F, XMEGA AU manual | `adba6ee1b1d988a6c8dd76b8d77d0dcbcb115f9140641bbffcff8ebc379a398d` |
| sd.pdf | SD Physical Layer Simplified Specification 3.01 | `91c67d3f7807548a786a12bec610e906ae3b2f6ca3cc953b1a29008ae2415cc6` |
| spdif.pdf | EBU Tech 3250 | `36bdc1e8eafb41e2f755bda5f891019aea948b151e30a9243c2dfb7980d07e06` |
| swim.pdf | ST UM0470 | `abe08511d04706e0f2727187e272512bd8c3fd52129024163bf6426c169d71dd` |
| tpi.pdf | Atmel AVR918 | `4d0d17ce18381772489f41ddf82a538a725002721b92b6bfcec39c45ba2a4dab` |
| tpi_attiny10.pdf | Atmel 8127, ATtiny10 datasheet | `5a57fb72501944cc9c7ac638c1d47c9f7cd143b4820eec26c729f42bbc5a3c43` |
| unio.pdf | Microchip DS22076D | `ce7537d7e9641b30d74aa610eda159750476fba0e4ecfa0eb26d606986272fc8` |
| usbpd.pdf | USB PD R3.3 V1.0, usb.org | `b034a7ffe6bf29af0d6d448ea493580f2f32bb4a2d357941b0747ad17d085d46` |
| wiegand.html | Seeed wiki, Grove 125KHz RFID Reader | `785d52b496ef9a3a83c0c8d2c62c1b5c820c0f13fba9d4b7b22305d3c172a8c8` |
