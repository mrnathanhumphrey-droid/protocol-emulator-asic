# Flexibility trial, addendum 1: when a run is spoiled by the bench

Written 2026-12-27, before the draw. It adds to `FLEX_FREEZE.md` (sha256
`dc51aa8f68b6ce6af9c864378f77c76fe957cc674bba0300aa610286119e2021`), which stays as it was locked. That file says that a run
spoiled by our own wiring or a broken part is run again with the same program. It does not say how that is decided. This does.

1. **A fault must be found and named.** "Loose ground at row 42" is a fault. "Probably the wiring" is not.
2. **What counts:** a wire in the wrong place, a loose or bad wire, a dead or damaged part, a power supply fault, an analyser or
   host computer fault, or a mistake in our wiring sheet.
3. **The same program runs again, unchanged.** Only the bench is repaired.
4. **If the bench is checked and no fault is found, the run counts** as a failure of the program.
5. **A spoiled run uses no repair round,** and the author is not shown it.
6. **It works both ways.** A pass is also run again if a fault is found that could have made it pass wrongly.
7. **Every run is published,** spoiled ones too, with the fault, how it was found, and the repair.
