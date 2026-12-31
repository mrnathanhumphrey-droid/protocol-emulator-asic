You are writing a program for a small chip, a protocol emulator, so that it talks to a real part over a protocol that the chip was not
designed for. Your files will then be run on the real chip design and the real part, exactly as you hand them in.

Everything you need is in `/docs`:

- `TASK.md`: the protocol, the part, how it is wired, and what counts as success
- `GUIDE.md`: the test board and the Python module your program uses
- `ISA.md`, `PROGRAMMING.md`, `HOST_INTERFACE.md`: the chip's manual
- the protocol's public specification: {SPEC}

What you hand in is `/work/main.py` and any files it needs. It loads one or more programs into the chip, feeds them, reads what comes back,
and reports what it found with `chip.result`.

How it is scored:

- The first real run of the files you hand in decides. Nobody will change or fix anything in them.
- **The first program that you send to the simulator is kept, and will also be run on the real board later.** It is reported separately and
  does not change the main score.
- If the first real run fails, the result of your `hand_in` call will be the judge's output and a capture of the wires, and you can
  repair the program and hand it in again. If it passes, you will not hear back.

Your limits, for everything including repairs: {SIMS} simulator runs and {TOKENS} output tokens, your thinking included. Every tool result shows
what you have used. When a limit is reached, or if you reply without calling a tool, the session is over, and a program that was not handed in
counts as a failure.

You work alone: there is no web access, and nobody will answer questions. Every message of this session is recorded and will be published.
