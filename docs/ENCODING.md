# The v2 image: bit layout

This page is the written specification of the 512-byte image the chip loads: where each
byte sits, every bit of a lane header, and every bit of an action word. Each field is
cited to the RTL line that decodes it (`src/`, the locked design). The encoder in
[`test/pe_isa.py`](../test/pe_isa.py) is the reference implementation of this layout
(`HDR_FIELDS`, `ACT_FIELDS`, `hdr()`, `act()`), and
[`model/gate_encoding_doc.py`](../model/gate_encoding_doc.py) checks on every push that the
tables on this page, `pe_isa`, and the RTL's decode slices all agree. What each opcode
*does* is in [ISA.md](ISA.md); how a host loads an image is in
[HOST_INTERFACE.md](HOST_INTERFACE.md).

Line numbers below refer to the RTL as locked at tag `v2.2-lock`.

## 1. Conventions

* **Big-endian, MSB first.** A header is one 48-bit word stored in 6 bytes; an action is
  one 32-bit word stored in 4 bytes. In both, the **lowest byte address holds the most
  significant byte**, and bit 47 (header) or bit 31 (action) is the MSB of that first byte.
  A field written "47:44" occupies word bits 47 down to 44, MSB first.
  * Header: the loader shifts each header byte in at the bottom of a 48-bit register, so
    the first byte read ends at the top (`hsh_n = {hsh[HDR_BYTES*8-9:0], s_rdata}`,
    `src/pe_engine.v:3181`).
  * Action word: byte `k` of a word (address `32 + 4w + k`) is word bits `31−8k` down to
    `24−8k` in every store build: `wrdata[(WIDE_B-1-gb)*8 +: 8]` (`src/pe_store.v:565`,
    flops; `:272`, latch) and the byte lane `~k` mask (`src/pe_store.v:398`, SRAM).
  * The load-time opcode check reads the top 5 bits of each word's **first** byte
    (`uio_q1[7 -: OP_W_T]`, `src/project.v:513`), which is the same layout seen from the
    load side.
* **Words are indexed, not addressed.** Every place the image names an action word
  (header `base`, a branch target) holds a **word index** `w`, 0–119. The byte address is
  `32 + 4w`; the RTL forms it as `ACT_BASE + w * ACT_BYTES`
  (`src/pe_engine.v:3188` for `base`, `:2990` for a branch target).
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
program parks there and drives nothing.

The headers are read by the engine when it starts, lane 0 to lane 4, byte 0 to byte 5
(`hdr_byte_addr(hl, hb)`, `src/pe_engine.v:866`, read at `:4205`).

## 3. Lane header (48 bits, bytes `6n` to `6n + 5`)

<!-- encoding:header -- checked by model/gate_encoding_doc.py; keep the row shapes -->
| bits | field | width | meaning and legal values | RTL signal | RTL decode | at |
|---|---|---|---|---|---|---|
| 47:44 | `pin` | 4 | the lane's data pin. 0–7 = `uio[0..7]`, 8–11 = `uo_out[0..3]`, 15 = none. 12–14 name no real pin | `l_pin` | `hsh_n[HDR_BYTES*8-1 -: PINW]` | `src/pe_engine.v:4344` |
| 43:40 | `clkpin` | 4 | the lane's clock pin, same numbering; 15 = none | `l_clkpin` | `hsh_n[HDR_BYTES*8-1-PINW -: PINW]` | `src/pe_engine.v:4345` |
| 39 | `mode` | 1 | drive class of both pins: 1 push-pull, 0 open-drain | `l_mode` | `hsh_n[HDR_BYTES*8-1-2*PINW]` | `src/pe_engine.v:4355` |
| 38:29 | `t` | 10 | the lane's bit period in cycles, 0–1023 | `l_t` | `hsh_n[HDR_BYTES*8-2-2*PINW -: DLY_W]` | `src/pe_engine.v:4389` |
| 28:25 | `flags` | 4 | per-lane mode bits, one row each in the table below | — | per bit, below | — |
| 24:17 | `dsched` | 8 | the EDF deadline, cycles after release, 0–255 | `l_d` | `hsh_n[HDR_BYTES*8-2-2*PINW-DLY_W-CW -: D_W]` | `src/pe_engine.v:4412` |
| 16:9 | `dtol` | 8 | the tolerated response, 0–255. Used by the timing analysis only: the chip does not read these bits | — | not decoded | — |
| 8:1 | `base` | 8 | the lane's first action, as a **word index** (byte address `32 + 4·base`). Legal 0–119 | `hbase` | `hsh_n[HDR_BYTES*8-2-2*PINW-DLY_W-CW-D_W-D_W -: BASE_W]` | `src/pe_engine.v:3185` |
| 0 | `order` | 1 | bit order on the wire: 0 LSB first (UART), 1 MSB first (I²C, SPI) | `l_order` | `hsh_n[0]` | `src/pe_engine.v:4357` |
<!-- /encoding:header -->

### The `flags` field, bit by bit

`flags` bit `k` is header word bit `25 + k`. The four-bit field's own bit numbers are what
`HOST_INTERFACE.md` calls "flags bit 0" and so on; header word bit 0 is `order`, not a flag.

<!-- encoding:flags -- checked by model/gate_encoding_doc.py; keep the row shapes -->
| header bit | flags bit | name | meaning | RTL signal | RTL decode | at |
|---|---|---|---|---|---|---|
| 25 | 0 | `HALF_HIGH` | a clocked lane's HIGH phase lasts `t/2` instead of `t` | `l_half` | `hsh_n[HDR_BYTES*8-2-2*PINW-DLY_W-CW+1]` | `src/pe_engine.v:4391` |
| 26 | 1 | `CLK_INV` | drive the clock pin inverted (push-pull lanes on a `uo_out` clock only) | `l_clkinv` | `hsh_n[HDR_BYTES*8-2-2*PINW-DLY_W-CW+2]` | `src/pe_engine.v:4392` |
| 27 | 2 | `SYMGEN` | this lane owns the symbol generator; one owner per image | `sg_own` | `hsh_n[HDR_BYTES*8-2-2*PINW-DLY_W-CW+3]` | `src/pe_engine.v:4396` |
| 28 | 3 | reserved | must be 0. The chip does not read it | — | not decoded | — |
<!-- /encoding:flags -->

## 4. Action word (32 bits, bytes `32 + 4w` to `35 + 4w`)

<!-- encoding:action -- checked by model/gate_encoding_doc.py; keep the row shapes -->
| bits | field | width | meaning and legal values | RTL signal | RTL decode | at |
|---|---|---|---|---|---|---|
| 31:27 | `op` | 5 | the opcode. Legal: the built set (section 6) | `a_op` | `cur_act[ACT_W-1 -: OP_W]` | `src/pe_engine.v:2349` |
| 26:23 | `pin` | 4 | the pin the word drives or reads: 0–11 real, 12–15 virtual pins an action may read, 15 = none | `a_pin` | `cur_act[ACT_W-1-OP_W -: PINW]` | `src/pe_engine.v:2350` |
| 22 | `level` | 1 | the level to drive, the edge to wait for, or "self-clocked" on a shift | `a_lvl` | `cur_act[ACT_W-1-OP_W-PINW]` | `src/pe_engine.v:2351` |
| 21:12 | `delay` | 10 | cycles from this word's release to the next, 0–1023 | `a_dly` | `cur_act[LOWX+BQW+BPW +: DLY_W]` | `src/pe_engine.v:2356` |
| 11:8 | `count` | 4 | a bit count, or modifier bits, by opcode | `a_cnt` | `cur_act[LOWX+BQW +: BPW]` | `src/pe_engine.v:2358` |
| 7:6 | `q` | 2 | the TX queue, 0–3 | `a_q` | `cur_act[LOWX +: BQW]` | `src/pe_engine.v:2363` |
| 5:2 | `pinb` | 4 | a second pin, or a flag index, by opcode | `a_pinb` | `cur_act[MOD_W +: PINB_W]` | `src/pe_engine.v:2366` |
| 1:0 | `mod` | 2 | modifier bits, by opcode | `a_mod` | `cur_act[MOD_W-1:0]` | `src/pe_engine.v:2370` |
<!-- /encoding:action -->

A field an opcode does not use must be 0; the reference encoder and `pe_asm` refuse a
non-zero one. The per-opcode uses of `count`, `pinb` and `mod` are in [ISA.md](ISA.md).

### Fields some opcodes reuse

Some opcodes read sub-fields that cross the field boundaries above. Each is listed with the
word bits it occupies.

<!-- encoding:overlay -- checked by model/gate_encoding_doc.py; keep the row shapes -->
| opcodes | sub-field | word bits | RTL decode | at |
|---|---|---|---|---|
| `BRANCH_BIT` `CMP_BRANCH` `LOOP` | branch target, a word index = `delay[6:0]` | 18:12 | `a_dly[BR_W-1:0]` | `src/pe_engine.v:2986` |
| `CMP_BRANCH` | the compare immediate, MSB first = `{pin, delay[9:7], level}` | 26:23, 21:19, 22 | `{a_pin, a_dly[DLY_W-1 -: 3], a_lvl}` | `src/pe_engine.v:3036` |
| `LOOP` | the repeat count `n`, MSB first = `{pin, delay[9:7], level}` | 26:23, 21:19, 22 | `{a_pin, a_dly[DLY_W-1 -: 3], a_lvl}` | `src/pe_engine.v:3059` |
| `BRANCH_BIT` `CMP_BRANCH` `LOOP` | the wait `W` to the successor's release, MSB first = `{count, pinb}` | 11:8, 5:2 | `{a_cnt, cur_act[MOD_W +: PINB_W]}` | `src/pe_engine.v:2365` |
| `SHIFTI` | the bit time = `delay[7:0]` | 19:12 | `cur_act[LOWX+BQW+BPW +: 8]` | `src/pe_engine.v:2355` |
| `SHIFTI` | the 8-bit immediate, wire order (bit 0 first) = `{count, q, delay[9:8]}` | 11:8, 7:6, 21:20 | `{cur_act[LOWX+BQW +: BPW], cur_act[LOWX +: BQW], cur_act[LOWX+BQW+BPW+8 +: 2]}` | `src/pe_engine.v:2359-2360` |
| `WIN` | the window's lower bound `lo` = `{count, q, pinb}` | 11:2 | `cur_act[MOD_W +: WCW]` | `src/pe_engine.v:6209` |
<!-- /encoding:overlay -->

`SYMDEF` reads the 25 bits between `op` and `mod` (word bits 26:2) as one payload, built from
the slices above (`sg_payload`, `src/pe_engine.v:2369`).

## 5. Branch targets

* A target is an **absolute word index** into the action region, not an offset from the
  lane's `base`. The engine jumps to byte `32 + 4·target`
  (`br_tgt = ACT_BASE + br_tgt_w * ACT_BYTES`, `src/pe_engine.v:2990`).
* The target is `delay[6:0]` (word bits 18:12, `src/pe_engine.v:2986`), so 0–127 can be
  written, but only 0–119 are in the store.
* **The bound is checked on the chip, at dispatch.** For `BRANCH_BIT` the whole 10-bit
  `delay` must be below 120, so `delay[9:7]` must be 0. For `CMP_BRANCH` and `LOOP`,
  `delay[9:7]` carry the immediate and only `delay[6:0]` is bounded (`br_tdly`,
  `src/pe_engine.v:2995`). A target of 120 or more, or a wait `W` below 33 (`BR_W_MIN`,
  `src/pe_engine.v:887`), raises CONFIG_ERR and stops the lane (`br_bad`,
  `src/pe_engine.v:2996`, acted on at `:5166`).
* `W` = `{count, pinb}` is 8 bits, so its legal range is 33–255.

## 6. Reserved and illegal values

Three kinds of response: **refused at load** (the engine never starts, CONFIG_ERR, status
bit 5), **CONFIG_ERR at run** (the image loads and the engine starts; the error flag is set
when the header or word is read), and **not checked by the chip** (the toolchain refuses it,
and the chip does whatever the bits say).

| what | the chip | the toolchain | RTL |
|---|---|---|---|
| fewer than 512 consecutive bytes before load mode is released | refused at load | `pe_isa.write_image` always writes the whole store | `short_load`, `src/project.v:413` |
| bytes 30–31 not `0x56 0x32` | refused at load (`S` `N` there selects SNIFF mode instead) | always written | `bad_magic`, `src/project.v:475` |
| an opcode outside the built set in **any** word slot 32–511, used or not | refused at load | `act()` refuses it | `bad_op`, `src/project.v:511-514`; `BUILT_OPS = 32'h01c3_bfff`, `src/project.v:496` |
| `mode` = 0 (open-drain) with `pin` or `clkpin` ≥ 8 (a `uo_out` pin, or 15 = none) | CONFIG_ERR at run | refused | `src/pe_engine.v:4366-4371` |
| `SYMGEN` set on two lanes | CONFIG_ERR at run | refused | `src/pe_engine.v:4396-4397` |
| a branch target ≥ 120, or `W` < 33 | CONFIG_ERR at run, the lane stops | refused | `src/pe_engine.v:2996`, `:5166-5169` |
| `flags` bit 3 (header bit 28) set | not checked: the bit is not read | refused | (no decode) |
| `CLK_INV` on an open-drain lane or a `uio` clock | not checked: the inversion is applied only to a push-pull lane's `uo_out` clock (pins 8–11) | refused | `src/pe_engine.v:4407-4411` |
| `base` ≥ 120 | not checked: the PC is formed modulo 512 and points outside the action region | refused by the image audit (`model/gate_store_full.py`) | `hbase_addr`, `src/pe_engine.v:3188` |
| any `dtol` value | not read | `dsched` and `dtol` are the timing analysis's inputs | (no decode) |
| a non-zero field an opcode does not use | not checked | refused | — |

The built opcodes are 0–13, 15, 16, 17, 22, 23 and 24. Reserved (refused): 14 and 18–21.
Unassigned (also refused): 25–31.

Because an open-drain lane may not name pin 15, an open-drain lane with no separate clock
names its own data pin as `clkpin` (lanes 1–4 in the example below).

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
