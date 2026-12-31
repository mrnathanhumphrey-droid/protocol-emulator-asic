# Working with the chip and its test board

The chip is described in `ISA.md`, `PROGRAMMING.md` and `HOST_INTERFACE.md`. This page is about the test board around it and
the Python module `chip`, which your `main.py` uses. The same `main.py` runs in the simulator and on the real board.

The manual names files that you do not have (`test/run_*.py`, `model/*.py`, other pages). You have the encoder, `pe_isa.py`
(in `/pkg`, `import pe_isa`), the assembler through `chip.assemble`, and the assembler's checks through `chip.check`.

## The board

- The chip runs at **60 MHz**: one cycle is 16.67 ns. All levels are 3.3 V.
- **Chip pins:** 0..7 are `uio[0..7]`, 8..11 are `uo_out[0..3]`.
- **Board pins:** 0..7, eight wires that go to the part. `TASK.md` says what each is connected to and which modes it may use.
- Each run has a **pin table** that connects board pins to chip pins:

| Mode | What it does |
|---|---|
| `"IN"` | the wire drives chip pin 0..7 |
| `"PP"` | the chip pin drives the wire, high and low, while the chip drives it (chip pins 8..11: always). On chip pins 0..7 the wire is read back too |
| `"OD"` | open drain: the wire is pulled low when the chip drives 0, else released. The wire is read back. Chip pins 0..7 |

- Board pin 3 has a 4.7 kΩ pull-up on the board and can only be `IN` or `OD`. Every other board pin has a weak pull-down inside
  the board's FPGA, plus whatever `TASK.md` says is fitted. A board pin you leave out is an input that reaches no chip pin.
- A chip input that no board pin is connected to reads 1. Two board pins cannot drive one chip input.
- The chip's outputs reach the wire one cycle late. Its inputs go through the chip's own synchroniser.
- **An open-drain lane (`mode` 0) needs both `pin` and `clkpin` in 0..7.** `clkpin` 15 ("none") is for push-pull lanes: the chip
  refuses 15 on an open-drain lane with `CONFIG_ERR`, and `chip.check` does not report it.
- Between runs the chip is held in reset and **every wire is released**. If the part needs a level held between two transfers,
  both transfers belong in one run.

## Runs

`import chip, pe_isa`. An image is the chip's 512-byte store. A push is `(cycle, queue, byte)`: a byte for one of the chip's four
transmit queues, `cycle` counted from the chip's release. A queue holds two bytes.

| Call | What it does |
|---|---|
| `chip.build({lane: (header, words)})` | puts lanes together into an image. `header` is a dict: `pin, clkpin, mode, t, dsched, dtol`, optionally `flags`, `order`. `words` is a list of `pe_isa.act...()` words, or a function of the index of the lane's first word that returns one. Branch and loop targets count from the image's first word, so with more than one lane use the function. Lanes left out are parked |
| `chip.assemble(lanes, headers)` | the assembler of `PROGRAMMING.md`: returns the image and its timing certificate |
| `chip.check(image)` | what the assembler's checks say about an image, as a list; `[]` = nothing |
| `chip.sniff_image(mask, budget, prescale)` | a SNIFF image |
| `chip.run(image, pins, pushes, cycles, store=False)` | one run from the release to cycle `cycles` (at most 16,777,215: 279 ms) |
| `chip.loop(image, pins, pushes, period_end, seconds, first=0)` | the same pushes again and again: at cycle `period_end` the schedule restarts at push number `first` |
| `chip.hold(image, pins, seconds, pushes=())` | a run that lasts `seconds`, with no end cycle |
| `chip.live(image, pins)` | a run in which `main.py` reads and pushes while it goes on: `.push([(queue, byte), ...])`, `.read(n, seconds)`, `.close()` |
| `chip.sleep(seconds)` | waits with the chip held. Do not use `time.sleep`: in the simulator no time passes for the part |
| `chip.result(name=value, ...)` | what your program found. Call it once, at the end, with the names `TASK.md` asks for |

`pins` is `{board pin: (mode, chip pin)}`, for example `{0: ("PP", 9), 4: ("IN", 0)}`. A wrong call raises `chip.ChipError`.

`run`, `loop`, `hold` and `live(...).close()` return a result: `.data`, the payload bytes the chip sent to the PC from any lane, in order;
`.status`, the names of the error flags that were set; `.store`, the chip's store after the run if you asked for it; `.wave`, in the
simulator, the file with the wires.

| Flag | Meaning |
|---|---|
| `UNDERRUN`, `TX_FULL`, `CONFIG_ERR` | the chip's own status byte (`HOST_INTERFACE.md`) |
| `LATE_PUSH` | a push went out after its cycle |
| `BYTES_LOST` | the chip sent more than the board could pass on. The real board reports it once in one execution of `main.py`, not again for later runs |

**Two more things a table and a push can do:**

- `(mode, chip pin, "PACE")` makes a wire the pacing pin. Every time in the pushes, and `cycles`, is then a pair `(n, d)`: `d` cycles
  (at least 2) after the wire's `n`-th falling edge, with `n = 0` for the release. Give `run` a `timeout` in seconds.
- `("IN", chip pin, "GEN")` makes the board drive that wire itself, with the level set by pushes of the form `(cycle, "LEVEL", 0 or 1)`.

## Limits

- At most 1,024 pushes in a run, counting the end. Pushes are at least 14 cycles apart and the first is at cycle 3 or later.
- The board passes the chip's bytes to the PC at **115,200 baud**, 87 µs a byte, through a buffer of 1,023 bytes.
- In a live run a call takes a few milliseconds to come round, and more now and then. Anything the part needs sooner, the chip has to
  do itself. If the chip sends at close to the board's rate, what you read can be up to 90 ms old; if it sends faster, a push can fail
  with a `ChipError` because its answer was lost. The simulator charges 5 ms a call. A byte is pushed at once, whether or not the queue has room for it.
- On the real board two runs are about 0.2 s apart, or more. In the simulator the gap is much shorter.
- On the real board a `hold` or `loop` goes on for some 40 to 100 ms after `seconds`, because the PC's stop signal takes that long.
- A `hold`, `loop`, `sleep` or live read lasts at most 300 s on the board. **One simulator run of `main.py` covers at most 400 million
  cycles, about 6.7 s of the chip's time**, and simulates about a million cycles a second.
- Your Python has no network and sees only `/work`, `/docs` and `/pkg`.

## The part in the simulator

The simulator runs the real chip design. **It does not contain the part.** If you want one there, write a model of it from the spec as
`/work/part.v` (Verilog, synthesizable style). Without that file nothing is connected. The model is never used on the board.

```verilog
module part (input wire clk,            // 60 MHz
             input wire [7:0] line,     // the eight wires, by board pin number
             output wire [7:0] oe,      // 1 = the part drives this wire
             output wire [7:0] o);      // the level it drives
```

It keeps its state from one run to the next within one `simulate`, and starts fresh with each. File access, `` `include `` and `$system`
are not available. The pull-ups named in `TASK.md` are in the simulator.

Each run writes `/work/wave/run<n>.txt` (you can read these, not change or delete them), one line for every change: the cycle since the release, then three hexadecimal bytes with one bit
for each board pin: the wires' levels, which wires the chip drives, which wires the part drives.

## On the real board

`python3 main.py` is run once, in the same sandbox, by a person who has connected the part as `TASK.md` says. `part.v` and the waveforms
are not used. What `main.py` prints is kept. The judge looks at a logic analyser's capture of the wires, at what `chip.result` reported, and
at what the part does. The judge's program is not shown to you.
