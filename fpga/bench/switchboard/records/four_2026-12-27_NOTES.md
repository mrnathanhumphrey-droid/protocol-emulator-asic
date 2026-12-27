# Four protocols at once, on the bench, 2026-12-27 (HW-SB6)

One program: SPI flash identity, I2C memory write and read back, UART text at 115200, and a servo whose next pulse is
decided on the chip by the last byte the memory returned. 13 frames of 20 ms a run. Every attempt is listed, in order.

| Record | Wiring | Result |
|---|---|---|
| `four_run_..._114924` | as the sheet | PASS, 10 runs, 130 frames |
| `four_capture_..._115021`, capture `four_2026-12-27_hwsb6.dsl` | probes 2 and 4 on the wrong rows | the PC's bytes PASS; the capture cannot be judged (no flash select on it) |
| `four_capture_..._115334`, capture `..._run2.dsl` | the memory's ground had come loose when the probes were moved | FAIL. The memory's reads were not acknowledged; the servo stayed at 1000 us in all 13 frames while the PC sent R in some |
| the same capture judged: `four_wires_..._120436` | as above | FAIL: the flash and serial are right, the memory's reads are not acknowledged |
| `four_run_..._115534` | the same, wires pressed but not reseated | FAIL, 10 runs |
| `four_run_..._120058` | ground wires reseated | PASS, 10 runs, 130 frames |
| `four_capture_..._120116`, capture `..._run3.dsl`, verdict `four_wires_..._120131` | as the sheet | **PASS on the wires**, 13 frames, all four protocols |
| `four_run_..._120302` | the flash's data-out jumper pulled | stops itself after one bad flash read, 3 runs (the check for a good run says FAIL, as it must) |
| `four_run_..._120422` | the jumper put back | PASS, 10 runs, 130 frames |

The loose ground was an accident, not a planned fault. That it was the ground is inferred: reseating the ground wires
cured it. The PC supplies the bytes written to the memory; lanes cannot pass bytes to each other.
