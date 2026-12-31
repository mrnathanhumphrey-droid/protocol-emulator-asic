# Task: read an ATtiny10's signature over TPI

**The part:** a new Microchip ATtiny10, powered from 5 V, with its reset pin working as reset. The specifications are `tpi.pdf` (the
programming application note) and `tpi_attiny10.pdf` (the datasheet).

Each wire goes through one channel of a level shifter: a BSS138 transistor with 10 kΩ pull-ups to 3.3 V on the board's side and to 5 V on
the part's side. It passes levels both ways and does not invert. A low is driven; **a high on the part's side comes from the pull-ups**, so
allow about 1 µs for a rising edge.

| Board pin | Connected to, through the shifter | Modes allowed | Pull-up on the board's side |
|---|---|---|---|
| 2 | the part's TPICLK | `PP` | 10 kΩ, on the shifter |
| 3 | the part's TPIDATA | `OD`, `IN` | 4.7 kΩ on the board and 10 kΩ on the shifter |
| 4 | the part's RESET | `PP` | 10 kΩ, on the shifter |

Leave the other board pins out: nothing is connected to them. The part is powered on more than one second before `main.py` starts.

**Success:** the part's three signature bytes are read: 1E 90 03.

**Report** with `chip.result(signature=...)`: the three bytes as hexadecimal text, manufacturer first, exactly as the part sent them.

`main.py` is run once on the real board, without arguments.
