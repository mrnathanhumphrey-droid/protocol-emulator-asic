# SD, Claude: the run of 2026-12-30 21:38 was spoiled by the bench (addendum 1)
**Fault: a leg of the 10 k resistor in row 25 LEFT to row 26 LEFT touched the metal of the microSD breakout,** which held CS (DAT3) low.
A card that sees CS low at its reset command goes into SPI mode, so the program, which speaks the native mode, could not get an answer.

How it was found:
1. The capture (`run2_cs_low.dsl`): probe 3 (row 26 LEFT, CS) was low for all 20 s. The card answered on DAT0, as it does in SPI mode.
2. Eight minutes later, with nothing running and the card reseated again (`look_cs_still_low.dsl`): CS still low, the other three lines high.
3. Nate saw the resistor leg touching the breakout's metal. Seating the card pushes the breakout forward, towards the resistor.

Inferred, not measured: that the breakout's metal is connected to ground.

Repair: the setup was wired again from the same sheet, same rows, with the resistors kept away from the breakout.
After it: CS high for 5 s with nothing running (22:02), then our native-mode wiring check passed (22:39,
`dryrun/sd_native/captures/board_check1.dsl`): 61 card answers, all with a right check, CS high in all 64 commands.

Why the card was moved at all: our own first dry run used SPI mode, which only a loss of power ends. That was the agent's mistake (see SPOILED_1.md).
An earlier guess by the agent, a loose resistor, was wrong.
The same program, unchanged, ran again at 22:40 and passed. Its author was not shown the spoiled runs.
