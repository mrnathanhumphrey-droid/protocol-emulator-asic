# Flexibility trial: the draw, and one part that could not be bought

Written 2026-12-28, after the draw. The locked rules (`FLEX_FREEZE.md` and its two addenda) are unchanged.

## The draw

drand quicknet round 35219812, published 2026-12-28 13:00:00 UTC. Randomness
`eb75000d647732a0559e0660f411c4d5b841f1bcb05d0329d81fa0a6aaf642b0`. `python draw.py 35219812` gives:

| Rank | Protocol | |
|---|---|---|
| 1 | SD native mode | drawn |
| 2 | AM2302 | drawn |
| 3 | AVR TPI | drawn |
| 4 | STM8 SWIM | drawn |
| 5 | Oregon Scientific | drawn |
| 6 | HD44780 | next in rank |
| 7 to 11 | USB Power Delivery, UNI/O, S/PDIF, Wiegand 26, IrDA SIR | |

AVR PDI was skipped as the sibling of AVR TPI, as the rules say.

## Oregon Scientific: NO PART

The sensor named in the table, the THGR122NX, could not be bought on 2026-12-28. Amazon listed it as "currently unavailable", and one
Oregon Scientific store showed it as out of stock. Another store page said "in stock", but the page was dated 2016 and showed a
price of $0.00, so nothing was ordered from it. We did not find a part from another maker that we could confirm speaks the same protocol.

This was our mistake: we put the sensor in the pool without making sure that it could still be bought.

By the rules, Oregon Scientific stays in the count as **NO PART**, and the next in rank, **HD44780**, is run and reported
beside the five, not instead of it.
