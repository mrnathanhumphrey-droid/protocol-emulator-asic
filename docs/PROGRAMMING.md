# Programming the chip

A program is five lane headers and a list of action words per lane
([ISA.md](ISA.md)). There are three ways to write one, from lowest to highest
level:

| layer | file | input |
|---|---|---|
| encoder | [`test/pe_isa.py`](../test/pe_isa.py) | Python calls, one per action word (`act`, `act_shift_clocked`, `act_loop`, ...) |
| assembler | [`model/pe_asm.py`](../model/pe_asm.py) | per-lane action tuples and headers (Python, or a JSON file on the command line) |
| protocol front-end | [`model/pe_proto.py`](../model/pe_proto.py) | a transaction: "write 3 bytes, then read 2"; START, repeated START, STOP and chip-select framing are generated from context |

Every image, however it was written, goes through the same legality checks, and
the assembler stamps it with a timing certificate. Programs are written in real
time where it matters (a rate, or a minimum in nanoseconds); `model/clock.py`
converts to cycles for the target clock, with a 5 % guard band on every minimum.

## Assemble from the command line

A program file:

```json
{"lanes": {"0": [[1, 8, 1, 25, 0], [1, 8, 0, 25, 0], [7, 0, 1, 25, 0]],
           "2": [[1, 2, 1, 45, 1], [7, 0, 1, 45, 0]]},
 "headers": {"0": [8, 9, 1, 25, 50, 75], "2": [2, 1, 0, 45, 90, 135]}}
```

Each action is `[op, pin, level, delay, queue]`; each header is
`[pin, clkpin, mode, t, dsched, dtol]` (optionally `flags`, `order`). Lane 0 here
shifts bits from queue 0 on `uo[0]` with its clock on `uo[1]`; lane 2 is an
open-drain clocked lane on `uio[2]` / `uio[1]` fed from queue 1. Both end in a
looping `REARM`.

```
$ python model/pe_asm.py --program demo.json --out demo.hex
CERT {"J": 1, "d_min": 25, "reason": "pe_asm.compute_j", "status": "certified"}
certified: J 1 at d_min 25 (pe_asm.compute_j; R certified where owed)
```

Put both lanes on queue 0 and the program is refused, with the reason:

```
REJECTED: TX queue 0 is consumed by BOTH lane 0 and lane 2. Consumption order is
the EDF interleave, so the host cannot know which lane receives a byte it pushed;
give each transmitting lane its own queue.
```

Space a lane's actions 12 cycles apart and the image builds, but uncertified;
`--require-cert` turns that into a refusal:

```
UNCERTIFIED: compute_j refuses: d_min = 12 is below D* = 20: with 5 lanes a refill
occupies the single fetch port for 4 cycles, so 5 lanes consuming one action every
12 cycles saturate it. LANE 0 carries the tightest spacing. The timing guarantee is
SCOPED to d_min >= D*; below it the steady-state jitter is measured at 8..12 and no
bound is published.
```

`--out` writes the 512-byte image and a `.cert.json` beside it.

## Example 1: SPI NOR flash, READ JEDEC ID

From [`test/run_spiflash.py`](../test/run_spiflash.py). Lane 0, push-pull, MSB
first; SCK = `uo[1]`, MOSI = `uo[2]`, CS = `uo[3]`, MISO = `uio[0]`; SCK 1 MHz
(`D = 30` cycles at 60 MHz). Eight words.

```python
import pe_isa as I
SCK, MOSI, CS, MISO = I.UO1, I.UO2, I.UO3, 0
D = 30

def program():
    return ([I.act(I.OP_LEVEL, SCK, 0, D),           # mode 0: SCK parked low
             I.act(I.OP_LEVEL, CS, 0, D),            # select
             I.act_shift_clocked(MOSI, D, 8)]        # 9Fh, from the host's queue
            + [I.act_shiftin_clocked(MISO, D, 8)] * 3   # manufacturer, type, capacity
            + [I.act(I.OP_LEVEL, CS, 1, D),          # deselect
               I.act(I.OP_REARM, 0, 1, D)])          # loop to the first word

def image():
    # pin, clock pin, push-pull, t, flags, dsched, dtol, bit order
    lane0 = (MOSI, SCK, 1, D, 0, 2 * D, 3 * D, I.ORDER_MSB)
    return T.image(program(), lane0, used={MISO})    # test/t0_common.py parks the other lanes
```

The gate judges it three ways: the host reads `EF 40 18` (not `FF FF FF`, which
would be the pull-up), sigrok's `spi` + `spiflash` decoders find the same command
and ID on the simulated wire, and an RTL mutant that samples the wrong pin must
turn it red. On the bench the same program read `EF 40 18` from a W25Q128JV.

## Example 2: I²C FRAM random read, from a transaction

From [`model/pe_proto.py`](../model/pe_proto.py). The MB85RC256V random read is
`S A0 A 01 A 23 A Sr A1 A data A data NACK P`. Written as a transaction:

```python
m = I2C(sda=2, scl=1, d=d, nc_count=0, rules=GUARDED_RSTART_RULES)
lanes = {0: m.transaction([("write", 3), ("read", 2)])}
headers = {0: m.header(flags)}
```

The front-end tracks the SCL level each action leaves behind and picks the
condition sequence from it, so the repeated START and STOP are always well
formed. Its repeated START waits for both lines to be high first, because a
target may stretch SCL after its ACK. That case was found by this work: the usual
sequence lands START with SCL still low, and the target reads it as data.

## Example 3: DMX512, 513 slots in 20 words

From [`test/run_dmx.py`](../test/run_dmx.py). BREAK, mark-after-break, a start
code and 512 slots at 250 kbaud, 8N2. Three `LOOP`s in sequence send 255 + 255 + 3
slots; the host feeds the levels.

```python
TX, BIT, MTBS = I.UO1, 240, 24              # 250 kbaud at 60 MHz; 24-cycle mark between slots
def program(brk=6000, mab=720):
    p = [I.act(I.OP_LEVEL, TX, 0, 1000)]     # BREAK: TX low ...
    rest = brk - 1000
    while rest > 0:                          # ... extended by no-ops (delay is 10 bits)
        x = min(rest, 1000)
        p.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
        rest -= x
    p.append(I.act(I.OP_LEVEL, TX, 1, mab))  # MAB
    for n in (255, 255, 3):
        head = len(p)
        p += [I.act(I.OP_LEVEL, TX, 0, BIT),                    # start bit
              I.act_shift_timed(TX, BIT, 8),                    # 8 data bits from the queue
              I.act(I.OP_LEVEL, TX, 1, 2 * BIT + MTBS - I.BR_W_MIN),  # 2 stop bits + mark
              I.act_loop(n, head, I.BR_W_MIN)]
    p.append(I.act(I.OP_REARM, 0, 1, I.BR_W_MIN))                 # next BREAK
    return p
```

What it shows about the timing model: with a tight EDF deadline on its lane
(`dsched` 20) every edge sits within 2 cycles of its grid while four other lanes
toggle at full rate; with a loose deadline (255) each start bit lands 12 cycles
late, outside E1.11's 4.8. The gate keeps that loose case as a must-fail. On the
bench this program, with only the frame bytes changed, set a stage light's colour.

## Example 4: a program the chip derived itself

From [`fpga/host/loop_ws2812.py`](../fpga/host/loop_ws2812.py), run on the bench
on 2026-12-16 (`fpga/bench/switchboard/records/loop_ws2812_2026-12-16/`).

1. **Sniff.** A Pico 2 sends WS2812 frames into `uio[3]`; the chip runs a SNIFF
   image. The pulse-width class reports two pulse populations and the store
   holds the capture.
2. **Spec.** The host reads only the chip's bytes: the two high widths from the
   width record, the lows, the bit period and the latch gap from the capture.
   Here: T0H 333.3 ns, T1H 733.3 ns, a 79-cycle bit, inside the WS2812B-V5,
   WS2812B and SK6812 tables.
3. **Program.** The spec becomes a symbol-generator program: slots `[20, 24, 35]`
   cycles (high; data; low), the frame's GRB bytes as the feed.
4. **Speak.** The same bitstream, loaded with that image, drives `uo[1]` into an
   LED stick. The logic analyser holds both wires; the capture judge requires the
   chip's bits to equal the Pico's.

The PIT's text form, from [`model/pit_emit.py`](../model/pit_emit.py), says only
what the chip determined:

```
spec sniff is
  captured at 60000000 Hz;
  wire uio0 : NRZ_ASYNC idle 1 rate 2500000.000 Bd frame 10 bits given all-wires-sniffed;
  wire uio1 : role CLOCK;
  wire uio2 : role SYNC_DATA of uio1 change 0;
  ? unknown uio4.encoding -- non-harmonic rival;
  crc on uio0 : width 16 refin refout poly 0x1021 frame 3 bytes init 0xFFFF xorout 0x0000 source catalogue "CRC-16/MODBUS" class 1;
end sniff;
```

## Running a program

**In simulation.** Each protocol gate builds its image, runs the RTL at 60 MHz
against a peer model and judges the wire:

```bash
python test/run_spiflash.py        # prints GATE spiflash: PASSED
python test/run_dmx.py
```

**Through the FPGA bench glue, in simulation.** Every bench program first runs
through the same glue the board uses:

```bash
python fpga/sim/run_bench_core.py --arm spiflash
```

**On the FPGA prototype.** `fpga/host/bench.py export <prog>` records a program's
image, push schedule and pin-routing table; `bench.py run <port> <config.json>
--record FILE --prog-log FILE` loads it over the board's UART and writes the run
record. Wiring per test: [HW_BENCH.md](HW_BENCH.md).

**On silicon or any host.** Load the 512-byte image as in
[HOST_INTERFACE.md](HOST_INTERFACE.md), push TX bytes as nibble pairs with their
queue tag, and read the 12-bit frames on `uo[6:4]`. `test/corpus_all5.hex` runs
all five rated lanes at once.

## More programs

| program | file |
|---|---|
| JTAG IDCODE, SWD DPIDR, PS/2, MDIO, IRIG-B, I²S, NEC IR, Manchester, 10BASE-T, SMBus with PEC | `test/run_<name>.py` |
| CAN receive with ACK, USB low-speed device | `test/run_can.py`, `test/run_usbaddr.py` |
| every bench program (WS2812, DShot600, servo, RS-485, the audio-and-lights sequence) | `fpga/sim/bench_progs.py`, `fpga/bench/switchboard/progs/` |
| order-and-timing specs (`A -> B within (lo, hi) else abort`) compiled to programs | `host/poset/` |
