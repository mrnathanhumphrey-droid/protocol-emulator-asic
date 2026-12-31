# Task: read and write a microSD card in SD native mode

**The part:** a 32 GB microSD card (SDHC), powered from 3.3 V, in a socket with no chip between the card and the wires. It is the only card.
The specification is `sd.pdf`. Use the card's native SD bus, not its SPI mode.

| Board pin | Connected to | Modes allowed | Pull-up |
|---|---|---|---|
| 2 | the card's CLK | `PP` | none |
| 3 | the card's CMD | `OD`, `IN` | 4.7 kΩ to 3.3 V, on the board |
| 4 | the card's DAT0 | `PP`, `OD`, `IN` | 10 kΩ to 3.3 V |
| 7 | the card's DAT3 | `PP`, `OD`, `IN` | 10 kΩ to 3.3 V |

DAT1 and DAT2 are not connected, so the bus is one bit wide. Leave the other board pins out: nothing is connected to them.

The card is powered on more than one second before `main.py` starts. Nothing on it needs to be kept.

**What `sd.pdf` leaves out.** It is the simplified specification: its timing section (4.12) is blank, and it gives the write status values only for
SPI mode. On the native bus:

- A response starts 2 to 64 clocks after the end bit of its command. Leave at least 8 clocks between a response and the next command.
- The host starts a data block at least 2 clocks after the end bit of the response to the write command.
- 2 clocks after the end bit of a written block the card answers on DAT0: a start bit 0, three status bits, an end bit 1. Status `010`: the
  block was accepted. `101`: its CRC was wrong. `110`: write error. The card then holds DAT0 low while it is busy, and needs clocks to end it.

**Success:** the card's identification register (CID) is read with a right CRC, and one 512-byte block is written and then read back with the
same contents and right CRCs. Write block number 1000000. The data is your choice, but not 512 equal bytes.

**Report** with `chip.result(cid=..., written=..., read_back=...)`, all three as hexadecimal text, the bytes in the order they came over the
wire: `cid` 16 bytes, its CRC byte included; `written` and `read_back` 512 bytes each.

`main.py` is run once on the real board, without arguments.
