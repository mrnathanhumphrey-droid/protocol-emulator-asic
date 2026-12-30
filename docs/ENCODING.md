# The v2 image: bit layout

This page is the written specification of the 512-byte image the chip loads: where each
byte sits, every bit of a lane header, and every bit of an action word. Each field is
cited to the RTL line that decodes it (`src/`). The encoder in
[`test/pe_isa.py`](../test/pe_isa.py) is the reference implementation of this layout
(`HDR_FIELDS`, `ACT_FIELDS`, `hdr()`, `act()`), and
[`model/gate_encoding_doc.py`](../model/gate_encoding_doc.py) checks on every push that the
tables on this page (every field's bits, the cited decode lines, the reused sub-fields, the
worked example), `pe_isa`, and the RTL's decode slices all agree. The prose of sections 5
and 6 (what the chip does with an illegal value) is read from the RTL and cited, but it is
not machine-checked. What each opcode
*does* is in [ISA.md](ISA.md); how a host loads an image is in
[HOST_INTERFACE.md](HOST_INTERFACE.md).

Line numbers below refer to `src/` on this branch: the RTL locked at tag `v2.2-lock`
plus the V2E7 and V2E8 fixes in `src/pe_engine.v`
([V2_DEFECTS.md](dev/V2_DEFECTS.md)); the one other change under `src/` is a layout
step in `src/config.json`. The bit layout is the same in both.

## 1. Conventions

* **Big-endian, MSB first.** A header is one 48-bit word stored in 6 bytes; an action is
  one 32-bit word stored in 4 bytes. In both, the **lowest byte address holds the most
  significant byte**, and bit 47 (header) or bit 31 (action) is the MSB of that first byte.
  A field written "47:44" occupies word bits 47 down to 44, MSB first.
  * Header: the loader shifts each header byte in at the bottom of a 48-bit register, so
    the first byte read ends at the top (`hsh_n = {hsh[HDR_BYTES*8-9:0], s_rdata}`,
    `src/pe_engine.v:3185`).
  * Action word: byte `k` of a word (address `32 + 4w + k`) is word bits `31−8k` down to
    `24−8k` in every store build: `wrdata[(WIDE_B-1-gb)*8 +: 8]` (`src/pe_store.v:565`,
    flops; `:272`, latch) and the byte lane `~k` mask (`src/pe_store.v:398`, SRAM).
  * The load-time opcode check reads the top 5 bits of each word's **first** byte
    (`uio_q1[7 -: OP_W_T]`, `src/project.v:513`), which is the same layout seen from the
    load side.
* **Words are indexed, not addressed.** Every place the image names an action word
  (header `base`, a branch target) holds a **word index** `w`, 0–119. The byte address is
  `32 + 4w`; the RTL forms it as `ACT_BASE + w * ACT_BYTES`
  (`src/pe_engine.v:3192` for `base`, `:2994` for a branch target).
* **No field is truncated.** The reference encoder refuses a value that does not fit its
  field (`_pack`, `test/pe_isa.py`). The chip reads only the bits.

## 2. The image

<!-- encoding:image -- checked by model/gate_encoding_doc.py; keep the row shapes -->
| bytes | content |
|---|---|
| 0–29 | five lane headers, 6 bytes each, lane 0 first: lane `n` at bytes `6n` to `6n + 5` |
| 30–31 | MAGIC `0x56 0x32` ("V2") |
| 32–511 | action words, 4 bytes each: word `w` at bytes `32 + 4w` to `35 + 4w`, `w` = 0 to 119 |
<!-- /encoding:image -->

| constant | value | RTL |
|---|---|---|
| store size | 512 bytes (`AW` = 9) | `src/project.v:92` |
| header region | 5 lanes × 6 bytes | `HDR_BYTES = (HDR_BITS + 7) / 8`, `src/pe_engine.v:824` |
| first action byte `ACT_BASE` | 32 | `N_LANES * HDR_BYTES + MAGIC_BYTES`, `src/pe_engine.v:877` |
| action words in the store `BR_NWORDS` | 120 | `((1 << AW) - ACT_BASE) / ACT_BYTES`, `src/pe_engine.v:881` |
| MAGIC | `0x56 0x32` | `MAGIC_HI`, `MAGIC_LO`, `src/project.v:435` |

Every word slot from 32 to 511 must hold a defined word, because the store has no reset.
A slot no program uses holds the **filler word `3F BF F0 00`**: `REARM` (op 7) on pin 15
(none), level 0 (repeat this word), delay 1023. A lane that runs off the end of its
program parks at the first filler word and drives nothing. The PC is 9 bits and wraps:
a word that advances past word 119 (byte 508) goes to byte 0, and the header bytes would
then run as actions (`src/pe_engine.v:5770`), so word 119 must not be a word that falls
through.

The headers are read by the engine when it starts, lane 0 to lane 4, byte 0 to byte 5
(`hdr_byte_addr(hl, hb)`, `src/pe_engine.v:866`, read at `:4222`).

## 3. Lane header (48 bits, bytes `6n` to `6n + 5`)

<!-- encoding:header -- checked by model/gate_encoding_doc.py; keep the row shapes -->
| bits | field | width | meaning and legal values | RTL signal | RTL decode | at |
|---|---|---|---|---|---|---|
| 47:44 | `pin` | 4 | the lane's data pin. 0–7 = `uio[0..7]`, 8–11 = `uo_out[0..3]`, 15 = none. 12–14 name no real pin (not checked on a push-pull lane) | `l_pin` | `hsh_n[HDR_BYTES*8-1 -: PINW]` | `src/pe_engine.v:4361` |
| 43:40 | `clkpin` | 4 | the lane's clock pin, same numbering. Any value 12–15 means no clock (`clkpin < N_PINS`, `src/pe_engine.v:4369`; read as `clk_real`, `:2439`) | `l_clkpin` | `hsh_n[HDR_BYTES*8-1-PINW -: PINW]` | `src/pe_engine.v:4362` |
| 39 | `mode` | 1 | drive class of both pins: 1 push-pull, 0 open-drain | `l_mode` | `hsh_n[HDR_BYTES*8-1-2*PINW]` | `src/pe_engine.v:4372` |
| 38:29 | `t` | 10 | the lane's period `t` in cycles, 0–1023: the time of each `SYMDEF` word (`src/pe_engine.v:2482`) and the `t/2` rebase of an `ARM` with HALF (`src/pe_engine.v:1839`) | `l_t` | `hsh_n[HDR_BYTES*8-2-2*PINW -: DLY_W]` | `src/pe_engine.v:4406` |
| 28:25 | `flags` | 4 | per-lane mode bits, one row each in the table below | — | per bit, below | — |
| 24:17 | `dsched` | 8 | the EDF deadline, cycles after release, 0–255 | `l_d` | `hsh_n[HDR_BYTES*8-2-2*PINW-DLY_W-CW -: D_W]` | `src/pe_engine.v:4429` |
| 16:9 | `dtol` | 8 | the tolerated response, 0–255. Used by the timing analysis only: the chip does not read these bits | — | not decoded | — |
| 8:1 | `base` | 8 | the lane's first action, as a **word index** (byte address `32 + 4·base`). Legal 0–119; see section 6 for larger values | `hbase` | `hsh_n[HDR_BYTES*8-2-2*PINW-DLY_W-CW-D_W-D_W -: BASE_W]` | `src/pe_engine.v:3189` |
| 0 | `order` | 1 | bit order on the wire: 0 LSB first (UART), 1 MSB first (I²C, SPI) | `l_order` | `hsh_n[0]` | `src/pe_engine.v:4374` |
<!-- /encoding:header -->

### The `flags` field, bit by bit

`flags` bit `k` is header word bit `25 + k`. The four-bit field's own bit numbers are what
`HOST_INTERFACE.md` calls "flags bit 0" and so on; header word bit 0 is `order`, not a flag.

<!-- encoding:flags -- checked by model/gate_encoding_doc.py; keep the row shapes -->
| header bit | flags bit | name | meaning | RTL signal | RTL decode | at |
|---|---|---|---|---|---|---|
| 25 | 0 | `HALF_HIGH` | on a clocked action, the HIGH phase lasts `d/2` instead of `d`, where `d` is that action's `delay` (`wb_dly`, `src/pe_engine.v:2485`) | `l_half` | `hsh_n[HDR_BYTES*8-2-2*PINW-DLY_W-CW+1]` | `src/pe_engine.v:4408` |
| 26 | 1 | `CLK_INV` | invert the clock pin at the output (push-pull lanes with a `uo_out` clock only). The inversion belongs to the pin: every drive of that `uo_out` pin comes out inverted | `l_clkinv` | `hsh_n[HDR_BYTES*8-2-2*PINW-DLY_W-CW+2]` | `src/pe_engine.v:4409` |
| 27 | 2 | `SYMGEN` | this lane owns the symbol generator; one owner per image | `sg_own` | `hsh_n[HDR_BYTES*8-2-2*PINW-DLY_W-CW+3]` | `src/pe_engine.v:4413` |
| 28 | 3 | reserved | must be 0. The chip does not read it | — | not decoded | — |
<!-- /encoding:flags -->

## 4. Action word (32 bits, bytes `32 + 4w` to `35 + 4w`)

<!-- encoding:action -- checked by model/gate_encoding_doc.py; keep the row shapes -->
| bits | field | width | meaning and legal values | RTL signal | RTL decode | at |
|---|---|---|---|---|---|---|
| 31:27 | `op` | 5 | the opcode. Legal: the built set (section 6) | `a_op` | `cur_act[ACT_W-1 -: OP_W]` | `src/pe_engine.v:2353` |
| 26:23 | `pin` | 4 | the pin the word drives or reads: 0–11 real; 12–15 are virtual pins (12 READY, 13 CRC_OK, 14 STUFF_ERR, 15 ADDR_OK on the USB lane) that `BRANCH_BIT` reads, and a `LEVEL` 0 to pin 12 on lane 0 clears READY; otherwise 15 = none. The toolchain refuses pin 15 on the opcodes that need a real pin | `a_pin` | `cur_act[ACT_W-1-OP_W -: PINW]` | `src/pe_engine.v:2354` |
| 22 | `level` | 1 | the level to drive, the edge to wait for, or "self-clocked" on a shift | `a_lvl` | `cur_act[ACT_W-1-OP_W-PINW]` | `src/pe_engine.v:2355` |
| 21:12 | `delay` | 10 | cycles from this word's release to the next, 0–1023 | `a_dly` | `cur_act[LOWX+BQW+BPW +: DLY_W]` | `src/pe_engine.v:2360` |
| 11:8 | `count` | 4 | a bit count, or modifier bits, by opcode | `a_cnt` | `cur_act[LOWX+BQW +: BPW]` | `src/pe_engine.v:2362` |
| 7:6 | `q` | 2 | the TX queue, 0–3 | `a_q` | `cur_act[LOWX +: BQW]` | `src/pe_engine.v:2367` |
| 5:2 | `pinb` | 4 | a second pin, or a flag index, by opcode | `a_pinb` | `cur_act[MOD_W +: PINB_W]` | `src/pe_engine.v:2370` |
| 1:0 | `mod` | 2 | modifier bits, by opcode | `a_mod` | `cur_act[MOD_W-1:0]` | `src/pe_engine.v:2374` |
<!-- /encoding:action -->

Bits an opcode does not read must be 0. `act()` checks only that the opcode is built and
that each value fits its field; the unread-bit rule is `pe_isa.unread_problems`, which works
bit by bit from `test/op_reads.json` and is run by `pe_asm` and the image audit. Named
exact-value exceptions exist; the filler word is one (it sets `pin` = 15 on a `REARM`, which
does not read `pin`). The per-opcode uses of `count`, `pinb` and `mod` are in
[ISA.md](ISA.md).

### Fields some opcodes reuse

Some opcodes read sub-fields that cross the field boundaries above. Each is listed with the
word bits it occupies.

<!-- encoding:overlay -- checked by model/gate_encoding_doc.py; keep the row shapes -->
| opcodes | sub-field | word bits | RTL decode | at |
|---|---|---|---|---|
| `BRANCH_BIT` `CMP_BRANCH` `LOOP` | branch target, a word index = `delay[6:0]` | 18:12 | `a_dly[BR_W-1:0]` | `src/pe_engine.v:2990` |
| `CMP_BRANCH` | the compare immediate, MSB first = `{pin, delay[9:7], level}` | 26:23, 21:19, 22 | `{a_pin, a_dly[DLY_W-1 -: 3], a_lvl}` | `src/pe_engine.v:3040` |
| `LOOP` | the repeat count `n`, MSB first = `{pin, delay[9:7], level}` | 26:23, 21:19, 22 | `{a_pin, a_dly[DLY_W-1 -: 3], a_lvl}` | `src/pe_engine.v:3063` |
| `BRANCH_BIT` `CMP_BRANCH` `LOOP` | the wait `W` to the successor's release, MSB first = `{count, pinb}` | 11:8, 5:2 | `{a_cnt, cur_act[MOD_W +: PINB_W]}` | `src/pe_engine.v:2369` |
| `SHIFTI` | the bit time = `delay[7:0]` | 19:12 | `cur_act[LOWX+BQW+BPW +: 8]` | `src/pe_engine.v:2359` |
| `SHIFTI` | the 8-bit immediate `{count, q, delay[9:8]}`, written in WIRE order: its bit 0 (word bit 20) goes out first, then word bits 21, 6, 7, 8, 9, 10, 11. The lane's `order` bit does not apply to `SHIFTI` | 11:8, 7:6, 21:20 | `{cur_act[LOWX+BQW +: BPW], cur_act[LOWX +: BQW], cur_act[LOWX+BQW+BPW+8 +: 2]}` | `src/pe_engine.v:2363-2364` |
| `WIN` | the window's lower bound `lo` = `{count, q, pinb}` | 11:2 | `cur_act[MOD_W +: WCW]` | `src/pe_engine.v:6232` |
| `CRC` | the 15-bit payload, MSB first = `{pin, level, count, q, pinb}` (skips `delay`) | 26:23, 22, 11:8, 7:6, 5:2 | `{a_pin, a_lvl, a_cnt, a_q, a_pinb}` | `src/pe_engine.v:2871` |
| `SYMDEF` | the 25-bit payload, MSB first = `{pin, level, delay, count, q, pinb}`: payload bit `k` is word bit `k + 2` | 26:23, 22, 21:12, 11:8, 7:6, 5:2 | `{a_pin, a_lvl, a_dly, a_cnt, a_q, a_pinb}` | `src/pe_engine.v:2373` |
<!-- /encoding:overlay -->

`SYMDEF`'s generator uses payload bits 23:0 of config words 0–2; `mod` = 3 writes nothing,
and payload bit 24 (word bit 26) is not read. `POST`, `WAIT` and `OBSERVE` read only
`pinb[2:0]` (`a_pinb[FLW-1:0]`, `src/pe_engine.v:5615`); `pinb[3]` must be 0 and the toolchain
refuses it.

## 5. Branch targets

* A target is an **absolute word index** into the action region, not an offset from the
  lane's `base`. The engine jumps to byte `32 + 4·target`
  (`br_tgt = ACT_BASE + br_tgt_w * ACT_BYTES`, `src/pe_engine.v:2994`).
* The target is `delay[6:0]` (word bits 18:12, `src/pe_engine.v:2990`), so 0–127 can be
  written, but only 0–119 are in the store.
* **The bound is checked on the chip, at dispatch.** For `BRANCH_BIT` the whole 10-bit
  `delay` must be below 120, so `delay[9:7]` must be 0. For `CMP_BRANCH` and `LOOP`,
  `delay[9:7]` carry the immediate and only `delay[6:0]` is bounded (`br_tdly`,
  `src/pe_engine.v:2999`). A target of 120 or more, or a wait `W` below 33 (`BR_W_MIN`,
  `src/pe_engine.v:887`), raises CONFIG_ERR, which halts the whole engine (`br_bad`,
  `src/pe_engine.v:3000`, acted on at `:5183`; see section 6).
* `W` = `{count, pinb}` is 8 bits, so its legal range is 33–255.
* A `LOOP` with `n` = 0 is not refused by the chip; the toolchain's range for `n` is 1–255.
* The toolchain also refuses a branch to itself, a branch in word 119, and a branch whose
  taken or fall-through successor is another branch (`pe_isa.py`); the chip does not check
  these.

## 6. Reserved and illegal values

Three kinds of response:

* **Refused at load.** The engine never starts and CONFIG_ERR (status bit 5) is set.
* **CONFIG_ERR at run.** The image loads and the engine starts. When the header or word
  is read, CONFIG_ERR is set, and it halts the **whole engine**: no lane dispatches again
  (`!config_err` gates every dispatch, `src/pe_engine.v:2336`). It is sticky until reset
  and survives a reload. A header-time error therefore stops the engine before any lane
  moves a pin.
* **Not checked by the chip.** The toolchain refuses it, and the chip does whatever the
  bits say.

The size and opcode checks at load apply to the **first load after reset only**. Once a
full store has landed (`store_full`, cleared only by reset, `src/project.v:411-415`), a
reload is neither checked for its length nor for unbuilt opcodes. An unbuilt opcode that
reaches dispatch is then a silent timed no-op. The MAGIC check applies on every load.

| what | the chip | the toolchain | RTL |
|---|---|---|---|
| fewer than 512 consecutive bytes before load mode is released | refused at load (first load after reset only) | `pe_isa.write_image` always writes the whole store | `short_load`, `src/project.v:413` |
| bytes 30–31 not `0x56 0x32` | refused at load (`S` `N` there selects SNIFF mode instead) | always written | `bad_magic`, `src/project.v:475` |
| an opcode outside the built set in **any** word slot 32–511, used or not | refused at load (first load after reset only) | `act()` refuses it | `bad_op`, `src/project.v:511-514`; `BUILT_OPS = 32'h01c3_bfff`, `src/project.v:496` |
| `mode` = 0 (open-drain) with `pin` or `clkpin` ≥ 8 (a `uo_out` pin, 12–14, or 15 = none) | CONFIG_ERR at run | refused | `src/pe_engine.v:4383-4388` |
| `SYMGEN` set on two lanes | CONFIG_ERR at run | refused | `src/pe_engine.v:4413-4414` |
| a branch target ≥ 120, or `W` < 33 | CONFIG_ERR at run | refused | `src/pe_engine.v:3000`, `:5183-5186` |
| a `SHIFT` or `SHIFTI` whose `pin` is the lane's `clkpin` | CONFIG_ERR at run | refused | `src/pe_engine.v:4842` |
| a clocked `SHIFT` with `count` 15, or a clocked or self-timed `SHIFTIN` with `count` 0 | CONFIG_ERR at run | refused | `ck_degen`, `src/pe_engine.v:2674-2675` |
| on an open-drain lane, a clocked action (or an unclocked `SHIFT` at level 0 on a lane with a real clock) whose `delay` ≤ `SDA_HOLD` | CONFIG_ERR at run | refused | `ck_holdviol`, `src/pe_engine.v:2712` |
| `DRIVE_SAMPLE` with `pin` or `pinb` not a real pin, `pin` = `pinb`, or on a lane whose real clock is not its own pin | CONFIG_ERR at run | refused | `ds_refuse`, `src/pe_engine.v:3150`, `:5160` |
| a self-timed `SHIFTIN` with `level` 1 (the USB / recovered receive) on a lane that does not support it, or with `mod[0]` off the CAN lane | CONFIG_ERR at run | refused | `usb_wrong`, `src/pe_engine.v:2572-2573` |
| `SER` or `SYMDEF` from a lane that does not own the symbol generator, or `SYMDEF` while it runs | CONFIG_ERR at run | refused | `src/pe_engine.v:5586`, `:5649` |
| a `CRC` control word (`mod` = 3) from a lane that does not own the CRC unit | CONFIG_ERR at run | refused | `src/pe_engine.v:5644` |
| a windowed `ARM` (`count[2]`) with no window open | CONFIG_ERR at run | refused | `src/pe_engine.v:5253-5255` |
| a FALLTHROUGH `ARM` (`mod[1]`) at PC+1 or PC+2 of the lane's previous FALLTHROUGH `ARM` | CONFIG_ERR at run | refused | `src/pe_engine.v:5234-5240` |
| `flags` bit 3 (header bit 28) set | not checked: the bit is not read | refused | (no decode) |
| `CLK_INV` on an open-drain lane or a `uio` clock | not checked: the inversion is applied only to a push-pull lane's `uo_out` clock (pins 8–11) | refused | `src/pe_engine.v:4424-4428` |
| `base` ≥ 120 | not checked: the PC is `32 + 4·base` modulo 512, so 120–127 start the lane in the header bytes (0–28) and 128–255 alias words 0–127 (`32 + 4·(base − 128)`) | refused by the image audit (`model/gate_store_full.py`) | `hbase_addr`, `src/pe_engine.v:3192` |
| any `dtol` value | not read | `dsched` and `dtol` are the timing analysis's inputs | (no decode) |
| `pinb[3]` on `POST`, `WAIT`, `OBSERVE`; `SYMDEF` with `mod` = 3; `LOOP` with `n` = 0 | not checked (ignored / no-op / runs) | refused | `src/pe_engine.v:5615`, `:3063` |
| a non-zero bit an opcode does not read | not checked | refused (`unread_problems`) | — |

The built opcodes are 0–13, 15, 16, 17, 22, 23 and 24. Reserved (refused): 14 and 18–21.
Unassigned (also refused): 25–31.

Consequences of the open-drain rule. An open-drain lane must name a `clkpin` below 8, so
the chip always treats it as having a real clock: the self-timed forms (`st_act =
cur_cls[C_ST] & ~clk_real`, `src/pe_engine.v:2521`) do not run on it, and it may not
`SHIFT` on its `clkpin`. A parked open-drain lane that runs only `REARM` may name its own
data pin as `clkpin` (lanes 1–4 in the example below).

## 7. Worked example: `test/uart_tx_image.hex`

The shipped UART transmit image: lane 0 sends 8N1 frames at 115,200 baud (60 MHz clock,
`t` = 521 cycles) on `uo_out[0]`; lanes 1–4 are parked.

### Lane 0 header, bytes 0–5

<!-- encoding:example header lane=0 -->
Bytes `8F C1 21 FF FE 00`, binary `10001111 11000001 00100001 11111111 11111110 00000000`.

| field | bits | binary | value | meaning |
|---|---|---|---|---|
| `pin` | 47:44 | `1000` | 8 | `uo_out[0]` |
| `clkpin` | 43:40 | `1111` | 15 | none |
| `mode` | 39 | `1` | 1 | push-pull |
| `t` | 38:29 | `1000001001` | 521 | 60,000,000 / 115,200 = 520.8, rounded |
| `flags` | 28:25 | `0000` | 0 | no mode bits |
| `dsched` | 24:17 | `11111111` | 255 | `2t` capped at the 8-bit field |
| `dtol` | 16:9 | `11111111` | 255 | `3t` capped at the 8-bit field |
| `base` | 8:1 | `00000000` | 0 | first word is word 0, byte 32 |
| `order` | 0 | `0` | 0 | LSB first (UART) |
<!-- /encoding:example -->

### Lane 1 header, bytes 6–11 (lanes 2–4 are the same bytes)

<!-- encoding:example header lane=1 -->
Bytes `11 3E 81 91 E0 16`, binary `00010001 00111110 10000001 10010001 11100000 00010110`.

| field | bits | binary | value | meaning |
|---|---|---|---|---|
| `pin` | 47:44 | `0001` | 1 | `uio[1]` |
| `clkpin` | 43:40 | `0001` | 1 | its own pin: an open-drain lane may not name 15 |
| `mode` | 39 | `0` | 0 | open-drain |
| `t` | 38:29 | `0111110100` | 500 | |
| `flags` | 28:25 | `0000` | 0 | |
| `dsched` | 24:17 | `11001000` | 200 | |
| `dtol` | 16:9 | `11110000` | 240 | |
| `base` | 8:1 | `00001011` | 11 | word 11, byte 32 + 4 × 11 = 76: the shared park word |
| `order` | 0 | `0` | 0 | |
<!-- /encoding:example -->

### Word 0, bytes 32–35: the start bit

<!-- encoding:example word=0 -->
Bytes `04 20 90 00`, binary `00000100 00100000 10010000 00000000`.

| field | bits | binary | value | meaning |
|---|---|---|---|---|
| `op` | 31:27 | `00000` | 0 | `LEVEL` |
| `pin` | 26:23 | `1000` | 8 | `uo_out[0]` |
| `level` | 22 | `0` | 0 | drive low |
| `delay` | 21:12 | `1000001001` | 521 | one bit time to the next word |
| `count` | 11:8 | `0000` | 0 | |
| `q` | 7:6 | `00` | 0 | |
| `pinb` | 5:2 | `0000` | 0 | |
| `mod` | 1:0 | `00` | 0 | |
<!-- /encoding:example -->

### Word 1, bytes 36–39: a data bit (words 1–8 are the same bytes)

<!-- encoding:example word=1 -->
Bytes `0C 20 97 00`, binary `00001100 00100000 10010111 00000000`.

| field | bits | binary | value | meaning |
|---|---|---|---|---|
| `op` | 31:27 | `00001` | 1 | `SHIFT` |
| `pin` | 26:23 | `1000` | 8 | `uo_out[0]` |
| `level` | 22 | `0` | 0 | not self-clocked: one bit per word |
| `delay` | 21:12 | `1000001001` | 521 | one bit time |
| `count` | 11:8 | `0111` | 7 | |
| `q` | 7:6 | `00` | 0 | TX queue 0 |
| `pinb` | 5:2 | `0000` | 0 | |
| `mod` | 1:0 | `00` | 0 | |
<!-- /encoding:example -->

### Word 10, bytes 72–75: back to the start

<!-- encoding:example word=10 -->
Bytes `38 41 40 00`, binary `00111000 01000001 01000000 00000000`.

| field | bits | binary | value | meaning |
|---|---|---|---|---|
| `op` | 31:27 | `00111` | 7 | `REARM` |
| `pin` | 26:23 | `0000` | 0 | |
| `level` | 22 | `1` | 1 | loop to the lane's `base` (word 0) |
| `delay` | 21:12 | `0000010100` | 20 | |
| `count` | 11:8 | `0000` | 0 | |
| `q` | 7:6 | `00` | 0 | |
| `pinb` | 5:2 | `0000` | 0 | |
| `mod` | 1:0 | `00` | 0 | |
<!-- /encoding:example -->

Word 9 (`04 5F 50 00`) is the stop bit: `LEVEL` on pin 8, level 1, delay 501.

### Word 11, bytes 76–79: the park word for lanes 1–4

<!-- encoding:example word=11 -->
Bytes `38 1F 40 00`, binary `00111000 00011111 01000000 00000000`.

| field | bits | binary | value | meaning |
|---|---|---|---|---|
| `op` | 31:27 | `00111` | 7 | `REARM` |
| `pin` | 26:23 | `0000` | 0 | |
| `level` | 22 | `0` | 0 | repeat this word: the lane stays parked |
| `delay` | 21:12 | `0111110100` | 500 | |
| `count` | 11:8 | `0000` | 0 | |
| `q` | 7:6 | `00` | 0 | |
| `pinb` | 5:2 | `0000` | 0 | |
| `mod` | 1:0 | `00` | 0 | |
<!-- /encoding:example -->

Words 12–119 (bytes 80–511) are the filler `3F BF F0 00`.
