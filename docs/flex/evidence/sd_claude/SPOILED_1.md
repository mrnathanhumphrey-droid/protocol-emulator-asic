# SD, Claude: the run of 2026-12-30 21:36 was spoiled by the bench (addendum 1)
**Fault: the card was not taken out and put back after our own wiring dry run.** Our dry run (21:35) puts the card in its SPI mode, which
only a loss of power ends. The task promises the program a freshly powered card, in its native mode.

How it was found:
1. Nate confirmed that the card had not been out of its slot since the dry run.
2. The capture (`spoiled_1_card_not_reseated.dsl`): the program sent correct CMD0 and CMD8 three times. The card answered none of them.
3. 21:37, card and wires untouched, our dry run again: the card ignored the native commands and answered every SPI command. In the dry run of
   21:35, freshly powered, it had answered the native ones. Both records are in `spoiled_1_evidence/`.

Whose mistake: the agent's. It started the run without asking whether the card had been put back.
Addendum 1's list of bench faults does not name this one. It is a setup mistake of ours, treated as a bench fault, and stated here openly.
Repair: card out, count to 5, card in. The same program runs again, unchanged. Its author is not shown this run.
From now on the agent asks "card reseated?" after every dry run and does not start a counted run without a yes.
