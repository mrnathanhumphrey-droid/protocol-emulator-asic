"""gen_op_reads -- WHICH ACTION-WORD FIELDS EACH OPCODE READS, GENERATED FROM THE
ENGINE'S DECODE (Wilson 11-14: "read, not assumed").

    python model/gen_op_reads.py --write    write test/op_reads.json
    python model/gen_op_reads.py [--check]  the gate (CI runs it with no arguments): the tracked table equals a fresh
                                            extraction, every engine read site is covered
                                            (token: GATE op-reads: PASSED)

⛔⛔ WHY. pe_asm filled every action's `count` with 8 and corpus stamped a lane's TX
queue on every word of that lane, so fields an op never reads carried assembler
defaults -- and a later bit assignment (ARM's HALF / QUAL / FALLTHROUGH, 11-14) would
have collided with them. The rule (Wilson 11-14): pe_asm writes 0 in every field an
op does not read, and pe_isa refuses a nonzero value there -- on every opcode, from
THIS table, never from a list typed in pe_isa.

HOW THE TABLE IS READ OFF src/pe_engine.v:
  * the FIELDS are the decode slices `a_pin a_lvl a_dly a_cnt a_q a_pinb a_mod` (and
    the head-word slices of `l_act`/`u_head`/`hact`, the pre-decode `w[...]`), plus
    the DERIVED wires built from them (DERIVED below: each names the fields its own
    definition reads -- the definition line is a covered site);
  * every line inside a `case (a_op)` arm is attributed to THAT ARM'S opcodes,
    found from the arm labels in the RTL itself;
  * every other line that names a field or a derived wire must match a SITE below
    (an exact substring of the line), which states the opcodes that reach it and
    why -- or the IGNORE list (transport, declarations, resets). A line that names a
    field and matches nothing is RED: a new engine read cannot slip past the table.
Bit-level reads are kept where the RTL takes them: ARM reads count[0] (HALF) and
count[1] (QUAL) and mod[0] (LEVEL2) / mod[1] (FALLTHROUGH).

THE ONE EXEMPTION (Wilson 11-14, option 1): the store filler, `pe_isa.STORE_FILLER`
(REARM with pin = PIN_NONE, ruling M1's defined non-driving word, generated into the
RTL as PE_STORE_FILLER). REARM does not read `pin`, so the filler is exempt BY EXACT
VALUE ONLY -- that one word, byte-identical; any other REARM with a nonzero pin is
refused. pe_isa reads the filler from the same generator that writes it.

⛔⛔ THE PIN_NONE TABLE (Wilson 11-14, ruling (a): "refuse it wherever it has no
defined meaning"), generated here into test/op_reads.json's `pin_none`:
  * WHICH OPS READ `pin` AS A PIN INDEX is read off the decode: an op whose pin
    reaches a pin-index use (`pin_in[a_pin]`, `pin_out[a_pin]`, `pin_real`,
    `rx_vpin`, `l_armpin`, the head's capture pin, ...) -- as opposed to the
    IMMEDIATE ops (CMP_BRANCH, LOOP), whose `pin` is only the high nibble of
    `cmp_imm` / `lp_n` and never names a pin;
  * PIN_NONE itself (`{PINW{1'b1}}`, 15) and VPIN_ADDR_OK (15) are read off the RTL;
  * THE THREE DEFINED MEANINGS, each verified against its RTL (an anchor that
    must be present, or the gate is red):
      LEVEL       the no-op idiom (level 0, mod 0, pinb 0): the OP_LEVEL arm is
                  guarded by `pin_real`, so nothing is driven;
      REARM       the store filler, BY EXACT VALUE (REARM reads no pin);
      BRANCH_BIT  on the USB lane with USB live, pin 15 reads ADDR_OK
                  (`rx_bit = pin_real ? pin_in[a_pin] : rx_vpin`, `rx_vpin`'s
                  ADDR_OK term, `usb_aok_v` gated by `usb_l0`);
  * every other index op on PIN_NONE (ARM, STOP, READBIT, START, SHIFT, SHIFTI,
    SHIFTIN) has NO defined meaning and pe_isa refuses it (`pin_none_problems`).
"""
from __future__ import annotations

import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ENGINE = os.path.join(ROOT, "src", "pe_engine.v")
OUT = os.path.join(ROOT, "test", "op_reads.json")

FIELDS = ("pin", "level", "delay", "count", "q", "pinb", "mod")
FULL = {"pin": 0xF, "level": 0x1, "delay": 0x3FF, "count": 0xF, "q": 0x3, "pinb": 0xF, "mod": 0x3}
OPS = ("LEVEL", "SHIFT", "SHIFTIN", "READBIT", "START", "STOP", "ARM", "REARM",
       "BRANCH_BIT", "CMP_BRANCH", "LOOP", "SHIFTI", "SER", "SYMDEF", "FLAG_SET", "FLAG_WAIT",
       "OBSERVE", "DRIVE_SAMPLE", "WIN", "CRC")
ALL = OPS

#: base decode tokens -> (field, mask). A bit-select `a_cnt[0]` reads only that bit.
BASE = {"a_pin": "pin", "a_lvl": "level", "a_dly": "delay", "a_cnt": "count",
        "a_q": "q", "a_pinb": "pinb", "a_mod": "mod"}

#: derived wires -> {field: the ops whose decode reaches that field through the wire}
#: (None = every op that uses the wire). Read off each wire's own definition: a field
#: the definition takes only under a class gate is restricted to that class's ops, so
#: a shared arm or an every-op site does not spread it (e.g. `a_dly_wb` is the delay
#: for every op but the branch wait -- count + pinb -- only for a branch).
_BR = ("BRANCH_BIT", "CMP_BRANCH", "LOOP")
DERIVED = {
    "pin_real": {"pin": None}, "pinb_real": {"pinb": None}, "rx_vpin": {"pin": None},
    "rx_bit": {"pin": None},
    "ck_shift": {"level": ("SHIFT", "SHIFTI")}, "ck_shiftin": {"level": ("SHIFTIN",)},
    "ck_nbits": {"count": ("SHIFT", "SHIFTI", "SHIFTIN"), "level": ("SHIFT", "SHIFTI", "SHIFTIN")},
    "st_lastix": {"count": ("SHIFT", "SHIFTI", "SHIFTIN")},
    "a_dly_wb": {"delay": None, "count": _BR, "pinb": _BR},
    "a_dly_sg": {"delay": None, "count": _BR, "pinb": _BR},
    "shi_imm": {"count": ("SHIFTI",), "q": ("SHIFTI",), "delay": ("SHIFTI",)},
    "br_wait": {"count": _BR, "pinb": _BR},
    "br_tgt_w": {"delay": _BR}, "br_tdly": {"delay": _BR},
    "br_bit_take": {"pin": ("BRANCH_BIT",), "level": ("BRANCH_BIT",)},
    "cmp_src": {"q": ("CMP_BRANCH",)},
    "cmp_imm": {"pin": ("CMP_BRANCH",), "delay": ("CMP_BRANCH",), "level": ("CMP_BRANCH",)},
    "cmp_mask": {"mod": ("CMP_BRANCH",)},
    # the symbol generator's config payload (Wilson 11-17): SYMDEF reads every field
    # between the opcode and mod as DATA -- an immediate, never a pin index
    "sg_payload": {f: ("SYMDEF",) for f in ("pin", "level", "delay", "count", "q", "pinb")},
    # OBSERVE's value (Wilson 11-19): flag pinb[2:0]'s available count, and its reverse
    "obs_cnt": {"pinb": ("OBSERVE",)},
    "obs_rev": {"pinb": ("OBSERVE",)},
    # DRIVE_SAMPLE (Wilson 11-20): mod[1] picks the driven bit (level, or the TX
    # register through tx_bit -- its queue `q`); pinb is the sampled pin
    "ds_bit": {"level": ("DRIVE_SAMPLE",), "q": ("DRIVE_SAMPLE",)},
    "ds_refuse": {"pin": ("DRIVE_SAMPLE",), "pinb": ("DRIVE_SAMPLE",)},
    "ds_rx": {"pinb": ("DRIVE_SAMPLE",)},
    "ds_asm": {"pinb": ("DRIVE_SAMPLE",)}, "ds_asm_rev": {"pinb": ("DRIVE_SAMPLE",)},
    "br_cmp_take": {f: ("CMP_BRANCH",) for f in ("pin", "delay", "level", "q", "mod")},
    "lp_n": {"pin": ("LOOP",), "delay": ("LOOP",), "level": ("LOOP",)},
    "usb_send": {"q": ("SHIFT",)}, "uc_hold": {"level": ("SHIFT", "SHIFTI")},
    "tx_bit": {"count": ("SHIFTI",), "q": ("SHIFT", "SHIFTI"), "delay": ("SHIFTI",)},
    # the CRC unit (opcode 15, 12-06): CRC's payload -- the 15 bits {pin, level, count, q, pinb},
    # DATA (polynomial bits / START's fields / CTRL's sub-command and count), never a pin index
    "crc_payload": {f: ("CRC",) for f in ("pin", "level", "count", "q", "pinb")},
}

#: derived wires through which `pin` is an IMMEDIATE (a number), never a pin index
IMMEDIATE_WIRES = ("cmp_imm", "lp_n", "br_cmp_take", "sg_payload", "crc_payload")

#: ⛔⛔ THE DEFINED MEANINGS OF PIN_NONE (Wilson 11-14), each with the RTL it rests
#: on: every anchor must match exactly one engine line, or the table is not
#: generated (a refactor that drops the guard drops the meaning).
PIN_NONE_DEFINED = {
    "LEVEL": {
        "meaning": "the no-op idiom: drives nothing",
        "form": {"level": 0, "mod": 0, "pinb": 0},
        "rtl": ["OP_LEVEL, OP_START, OP_STOP: if (pin_real) begin",
                "wire pin_real = (a_pin < N_PINS"]},
    "REARM": {
        "meaning": "the store filler, by exact value (REARM reads no pin)",
        "exact": "STORE_FILLER",
        "rtl": ["localparam [PINW-1:0] PIN_NONE = {PINW{1'b1}};"]},
    "BRANCH_BIT": {
        "meaning": "on the USB lane with USB live, pin 15 reads ADDR_OK",
        "lane": "USB_LANE", "usb_live": True,
        "rtl": ["wire       rx_bit     = pin_real ? pin_in[a_pin] : rx_vpin;",
                "(a_pin == VPIN_ADDR_OK)   ? usb_aok_v  : 1'b0;",
                "wire       usb_aok_v   = usb_l0 & usb_tok;",
                "wire       usb_l0      = usb_on & (cur == USB_LANE[LW-1:0]);"]},
}

C_SHIFT = ("SHIFT", "SHIFTI")            # pre_cls C_SHIFT is SHIFT or SHIFTI
#: (exact substring of the line, ops, why) -- every field-naming line outside an arm
SITES = [
    ("wire [OP_W-1:0]  a_op    = cur_act[", "DEF", "the opcode itself"),
    ("wire [PINW-1:0]  a_pin   = cur_act[", "DEF", "decode slice"),
    ("wire             a_lvl   = cur_act[", "DEF", "decode slice"),
    ("wire [DLY_W-1:0] a_dly   = cur_cls[C_SHI] ? {{(DLY_W-8){1'b0}}, cur_act[", "DEF", "decode slice (SHIFTI: 8 bits)"),
    (": cur_act[LOWX+BQW+BPW +: DLY_W];", "DEF", "decode slice"),
    ("wire [BPW-1:0]   a_cnt   = cur_cls[C_SHI] ? 4'd7 : cur_act[", "DEF", "decode slice"),
    ("wire [7:0]       shi_imm = {cur_act[", "DEF", "SHIFTI immediate"),
    ("cur_act[LOWX+BQW+BPW+8 +: 2]};", "DEF", "SHIFTI immediate"),
    ("assign           a_q     = cur_act[", "DEF", "decode slice"),
    ("wire [BPW+PINB_W-1:0] br_wait = {a_cnt, cur_act[", "DEF", "branch wait"),
    ("wire [MOD_W-1:0] a_mod  = cur_act[", "DEF", "decode slice"),
    ("wire [PINB_W-1:0] a_pinb = cur_act[", "DEF", "decode slice"),
    ("wire [BQW-1:0]   a_q;", "DEF", "declaration"),
    ("assign host_q    = a_q;", C_SHIFT + ("CMP_BRANCH", "SER", "DRIVE_SAMPLE"),
     "host_q -> project.v q_sel -> tx_valid/tx_head/do_popq, consumed only on SHIFT/SHIFTI "
     "and SER (the generator's byte: host_valid, host_pop); CMP_BRANCH reads a_q itself"),
    ("wire           fl_hw = (l_act[hix[gi]][ACT_W-1 -: OP_W] == OP_FLAG_WAIT);", ("FLAG_WAIT",),
     "the event-flag ENABLE: is the head a WAIT (its opcode)"),
    ("wire [FLW-1:0] fl_hi = l_act[hix[gi]][MOD_W +: FLW];", ("FLAG_WAIT",),
     "the event-flag ENABLE: the head WAIT's flag index, pinb[2:0]"),
    ("wire [7:0]    obs_cnt  = {{(8-FCW){1'b0}}, fl_post[a_pinb[FLW-1:0]] - fl_cons[a_pinb[FLW-1:0]]};",
     "DEF", "OBSERVE's value: the flag's available count"),
    ("wire [7:0]    obs_rev  = {obs_cnt[0], obs_cnt[1], obs_cnt[2], obs_cnt[3],", "DEF",
     "OBSERVE's value, reversed for an MSB-first lane"),
    ("obs_cnt[4], obs_cnt[5], obs_cnt[6], obs_cnt[7]};", "DEF",
     "OBSERVE's value, reversed (continued)"),
    ("wire [ACT_W-OP_W-MOD_W-1:0] sg_payload = {a_pin, a_lvl, a_dly, a_cnt, a_q, a_pinb};", "DEF",
     "SYMDEF's payload: every field between the opcode and mod"),
    ("wire pin_real = (a_pin < N_PINS", "DEF", "pin index guard"),
    ("wire       ds_bit     = a_mod[1] ? tx_bit : a_lvl;", "DEF", "DRIVE_SAMPLE: the driven bit"),
    ("wire       ds_refuse  = ~pin_real | ~pinb_real | (a_pin == a_pinb) | (clk_real & (ck_pin != l_pin[cur]));", "DEF",
     "DRIVE_SAMPLE's refusals"),
    ("wire       ds_rx      = ds_bit;", "DEF", "mutant"),
    ("wire       ds_rx      = pinb_real ? pin_in[a_pinb] : 1'b0;", "DEF", "DRIVE_SAMPLE: the sample"),
    ("wire [7:0] ds_asm     = {ds_rx, l_rx[cur][7:1]};", "DEF", "DRIVE_SAMPLE: the RX shift"),
    ("wire [7:0] ds_asm_rev = {ds_asm[0], ds_asm[1], ds_asm[2], ds_asm[3],", "DEF",
     "DRIVE_SAMPLE: the RX shift, reversed"),
    ("ds_asm[4], ds_asm[5], ds_asm[6], ds_asm[7]};", "DEF", "DRIVE_SAMPLE: reversed (continued)"),
    ("if ((a_op == OP_DRIVE_SAMPLE) && a_mod[1] && !ds_refuse && tx_bitp[cur] == a_cnt) begin",
     ("DRIVE_SAMPLE",), "DRIVE_SAMPLE's TX byte end at bit `count`"),
    ("wire pin_real = 1'b1;", "DEF", "mutant"),
    ("wire pinb_real = (a_pinb < N_PINS", "DEF", "pinb index guard"),
    ("wire ck_shift   = clk_real & a_lvl & cur_cls[C_SHIFT];", "DEF", "clocked SHIFT"),
    ("wire ck_shiftin = clk_real & a_lvl & cur_cls[C_SHIFTIN];", "DEF", "clocked SHIFTIN"),
    ("wire [DLY_W-1:0] a_dly_wb = a_is_br ? {DLY_W{1'b0}} : a_dly;", "DEF", "mutant arm"),
    ("wire [DLY_W-1:0] a_dly_wb = a_is_br ? {{(DLY_W-BPW-PINB_W){1'b0}}, br_wait} : a_dly;", "DEF", "writeback delay"),
    ("wire [DLY_W-1:0] a_dly_sg = (a_op == OP_SYMDEF) ? l_t[cur_rel] : a_dly_wb;", "DEF",
     "writeback delay (SYMDEF: the lane's header period, its delay bits are payload)"),
    ("wire [DLY_W-1:0] a_dly_sg = (a_op == OP_SYMDEF) ? l_t[cur_rel] : a_dly_wb + {{(DLY_W-1){1'b0}}, (a_op == OP_ARM) & a_mod[1]};",
     "DEF", "mutant arm (M_FT_TMO_LATE, RTL-14)"),
    ("wire [DLY_W-1:0] a_dly_sg = (a_op == OP_SYMDEF) ? l_t[cur_rel] : a_dly_wb + {{(DLY_W-1){1'b0}}, (a_op == OP_ARM) & ~a_mod[1]};",
     "DEF", "mutant arm (M_ARM_TMO_LATE, RTL-19)"),
    ("? (a_dly >> 1) : a_dly_sg;", ALL, "the writeback timestamp advance: every op's delay (branch: its wait)"),
    ("wire [BPW-1:0] ck_nbits = ck_shift ? (a_cnt", "DEF", "clocked bit count"),
    (": a_cnt;", ("SHIFT", "SHIFTI", "SHIFTIN"), "ck_nbits, read by the clocked shift path"),
    ("wire [BPW-1:0] st_lastix = cur_cls[C_SHIFT] ? a_cnt", "DEF", "self-timed last bit"),
    ("wire usb_send = st_act & cur_cls[C_SHIFT]", "DEF", "USB buffer send"),
    ("(st_act & cur_cls[C_SHIFTIN] & (a_cnt == {BPW{1'b0}})) | usb_wrong;", ("SHIFTIN",), "zero-count self-timed SHIFTIN refusal"),
    ("wire uc_hold = cur_cls[C_SHIFT] & clk_real & ~a_lvl;", "DEF", "unclocked hold"),
    ("& (a_dly <= SDA_HOLD[DLY_W-1:0]);", ("LEVEL", "START", "STOP") + C_SHIFT + ("SHIFTIN", "READBIT"),
     "the SDA hold rule on driving / sampling ops"),
    ("wire act_retire = ~ck_hold_eff & (~cur_cls[C_REARM] | a_lvl);", ("REARM",), "REARM's level: loop vs chain"),
    (": cur_cls[C_SHI] ? shi_imm[0]", "DEF", "tx_bit"),
    ("wire       rx_vpin    = (a_pin == VPIN_READY)", "DEF", "virtual pins"),
    ("(a_pin == VPIN_CRC_OK)", "DEF", "virtual pins"),
    ("(a_pin == VPIN_STUFF_ERR)", "DEF", "virtual pins"),
    ("(a_pin == VPIN_ADDR_OK)", "DEF", "virtual pins"),
    ("wire       usb_clr_lvl = (st == ST_WB) & (a_op == OP_LEVEL) & (a_pin == VPIN_READY) &", ("LEVEL",), "READY clear"),
    ("~a_lvl & (cur == USB_LANE[LW-1:0]);", ("LEVEL",), "READY clear"),
    ("wire       rx_bit     = pin_in[a_pin];", "DEF", "mutant"),
    ("wire       rx_bit     = pin_real ? pin_in[a_pin] : rx_vpin;", "DEF", "sampled bit"),
    ("wire [AW-1:0] br_tgt_w = {{(AW-BR_W){1'b0}}, a_dly[BR_W-1:0]};", "DEF", "branch target"),
    ("wire [DLY_W-1:0] br_tdly = (a_op[1:0] != 2'b00)", "DEF", "branch target"),
    ("| (br_wait < BR_W_MIN[BPW+PINB_W-1:0]);", ("BRANCH_BIT", "CMP_BRANCH", "LOOP"), "br_bad: wait below the floor"),
    ("wire          br_bit_take = (rx_bit != a_lvl);", "DEF", "mutant"),
    ("wire          br_bit_take = (rx_bit == a_lvl);", "DEF", "BRANCH_BIT decision"),
    ("wire [7:0]    cmp_src  = a_q[1] ? usb_pidc : cmp_rx;", "DEF", "CMP source"),
    ("wire [7:0]    cmp_imm  = {a_pin, a_dly[DLY_W-1 -: 3], a_lvl} + 8'd1;", "DEF", "mutant"),
    ("wire [7:0]    cmp_imm  = {a_pin, a_dly[DLY_W-1 -: 3], a_lvl};", "DEF", "CMP immediate"),
    ("wire [7:0]    cmp_mask = (a_mod == 2'd1)", "DEF", "CMP mask"),
    (": (a_mod == 2'd3) ? 8'h0F : 8'hFF;", "DEF", "CMP mask"),
    ("wire          br_cmp_take = (((cmp_src ^ cmp_imm) & cmp_mask) == 8'h00) ^ a_q[0];", "DEF", "CMP decision"),
    ("wire [7:0]    lp_n    = {a_pin, a_dly[DLY_W-1 -: 3], a_lvl} + 8'd1;", "DEF", "mutant"),
    ("wire [7:0]    lp_n    = {a_pin, a_dly[DLY_W-1 -: 3], a_lvl};", "DEF", "LOOP count"),
    ("l_armpin[cur]  <= a_pin;", ("ARM",), "ARM latch (inside `if (a_op == OP_ARM)`)"),
    ("l_armedge[cur] <= a_lvl;", ("ARM",), "ARM latch"),
    ("l_arm2[cur]    <= a_mod[0];", ("ARM",), "ARM latch"),
    ("l_armpinb[cur] <= a_pinb;", ("ARM",), "ARM latch"),
    ("l_armhalf[cur] <= a_cnt[0];", ("ARM",), "ARM latch: HALF = count[0]"),
    ("l_armqual[cur] <= a_cnt[1];", ("ARM",), "ARM latch: QUAL = count[1]"),
    ("l_armft[cur]   <= a_mod[1] && (EN_SLOTBUF != 0);", ("ARM",), "ARM latch: FALLTHROUGH = mod[1] (0 when the slot buffer is switched off)"),
    ("notmo_n[cur]   = (a_dly == {DLY_W{1'b0}});", ("ARM",), "ARM latch: no timeout"),
    ("if (cur == USB_LANE[LW-1:0] && !a_lvl &&", ("ARM", "LEVEL"), "USB pair latch"),
    ("((a_op == OP_ARM && a_mod[0]) || (a_op == OP_LEVEL && a_mod == 2'b11)) &&", ("ARM", "LEVEL"), "USB pair latch"),
    ("a_pin < N_UIO[PINW-1:0] && a_pinb < N_UIO[PINB_W-1:0]) begin", ("ARM", "LEVEL"), "USB pair latch"),
    ("usb_sp <= a_pin;", ("ARM", "LEVEL"), "USB pair latch"),
    ("usb_sn <= a_pinb;", ("ARM", "LEVEL"), "USB pair latch"),
    ("if (usb_act & ~usb_stuff & (a_mod[0] | usb_new))", ("SHIFTIN",), "USB receive CRC (C_USB)"),
    ("usb_crc <= a_mod[0] ?", ("SHIFTIN",), "USB receive CRC"),
    ("end else if (a_lvl) begin", ("REARM",), "writeback: REARM level (loop back)"),
    ("if (cur_cls[C_SHIFT] && (!ck_shift || ck_is_low) && l_bitp_shared == a_cnt) begin", C_SHIFT, "TX byte boundary"),
    ("if (cur_cls[C_SHIFT] && tx_bitp[cur] == a_cnt) begin", C_SHIFT, "TX byte boundary (mutant)"),
    ("if (cur_cls[C_SHIFT] && (!ck_shift || ck_is_low) && tx_bitp[cur] == a_cnt) begin", C_SHIFT, "TX byte boundary"),
    # head-word reads (the prefetched head, before dispatch)
    ("op = w[ACT_W-1 -: OP_W];", "DEF", "pre-decode: the opcode"),
    ("pre_cls[C_ST]      = (((op == OP_SHIFT) || (op == OP_SHIFTIN)) && w[1]) || (op == OP_SHIFTI);",
     ("SHIFT", "SHIFTIN"), "pre-decode: mod[1] = self-timed"),
    ("pre_cls[C_USB]     = (op == OP_SHIFTIN) && w[1] && w[ACT_W-1-OP_W-PINW];", ("SHIFTIN",), "pre-decode: USB receive"),
    ("wire [PINW-1:0] ck_rpin = l_act[hix[gi]][ACT_W-1-OP_W -: PINW];", ("SHIFTIN", "READBIT"),
     "the clocked receive's capture pin, from the head"),
    ("assign ck_dly[gi] = l_act[hix[gi]][LOWX+BQW+BPW +: DLY_W];", ALL, "the head's delay (clocked park rebase)"),
    ("wire [PINW-1:0]  u_pin   = u_head[ACT_W-1-OP_W -: PINW];", ("SHIFTIN",), "USB re-anchor: the head receive's pin"),
    ("wire [TS_W-1:0]  u_half   = {{(TS_W-DLY_W+1){1'b0}}, u_head[LOWX+BQW+BPW+1 +: DLY_W-1]};", ("SHIFTIN",),
     "USB re-anchor: half the head receive's delay"),
    ("else if (l_cls[hix[ln]][C_REARM] && hact[ACT_W-1-OP_W-PINW])", ("REARM",), "want_fetch: REARM level"),
    ("else if (l_cls[hix[ln]][C_REARM] && !hact[ACT_W-1-OP_W-PINW])", ("REARM",), "want_fetch: REARM level"),
    # the slot buffer (piece 2, 11-22): a chaining REARM is a no-prefetch word, and a looping
    # one's successor is the loop base -- the slot request reads REARM's level, as want_fetch does
    ("(l_cls[hix[gi]][C_REARM] & ~l_act[hix[gi]][ACT_W-1-OP_W-PINW]);", ("REARM",),
     "slot request: the head's no-prefetch REARM"),
    ("(l_cls[six[gi]][C_REARM] & ~l_act[six[gi]][ACT_W-1-OP_W-PINW]);", ("REARM",),
     "slot request: the spare's no-prefetch REARM"),
    ("wire [AW-1:0] sq_a0 = (l_cls[lx][C_REARM] && l_act[lx][ACT_W-1-OP_W-PINW])", ("REARM",),
     "slot request: a looping REARM's successor is the loop base"),
    # piece 4 (K10): the ARM word in its writeback -- the K10 check, and M_K10_EARLY's arm
    ("wire arm_on = l_armed[gi] | ((st == ST_WB) && (cur == gi) && (cur_act[ACT_W-1 -: OP_W] == OP_ARM));",
     "DEF", "mutant"),
    ("if (arm_hit[ck_k] && st == ST_WB && cur == ck_k[LW-1:0] && cur_act[ACT_W-1 -: OP_W] == OP_ARM)", "DEF",
     "sim-only check: the ARM word's own writeback cycle (K10)"),
    # the park (Wilson 11-23, item 2): an ARM's writeback on a lane still marked parked
    ("if (st == ST_WB && cur_act[ACT_W-1 -: OP_W] == OP_ARM && l_ckpark[cur])", "DEF",
     "sim-only check: an ARM writing back on a parked lane (PARKARM)"),
    # piece 3 (K6, Wilson 11-22): an FT ARM's writeback does not swap -- ARM's mod[1]
    ("wire                  ft_k6     = (EN_SLOTBUF != 0) && (a_op == OP_ARM) && a_mod[1] && !ft_spt;", ("ARM",),
     "K6: the retiring FT ARM keeps its head slot (no swap)"),
    # the fallback ladder (11-24): with the slot buffer switched off, an FT ARM is refused at dispatch
    ("if ((EN_SLOTBUF == 0) && (a_op == OP_ARM) && a_mod[1]) begin", ("ARM",),
     "fallback ladder: an FT ARM refused (config_err) when EN_SLOTBUF = 0"),
    # the V2E2 backstop (Wilson 12-01): an FT ARM (mod[1]) at the last FT ARM's PC+1 / PC+2 halts
    ("if (a_mod[1] && (EN_SLOTBUF != 0)) begin", ("ARM",),
     "V2E2 backstop: the FT ARM's (mod[1]) placement check and the last-FT-ARM record"),
    # the window counter (12-01): WIN opens the window -- lo = {count, q, pinb}, prescale = mod;
    # the WINDOWED ARM (count[2]) is judged against it, its delay = hi
    ("w_lo[i]  <= cur_act[MOD_W +: WCW];", ("WIN",), "WIN: lo = {count, q, pinb} (word bits 11:2)"),
    ("w_ps[i]  <= a_mod;", ("WIN",), "WIN: the prescale = mod"),
    ("w_snap[i] <= pin_real ? pin_in[a_pin] : 1'b0;", ("WIN",), "WIN: B = pin, snapshotted for the blind interval (Wilson 12-01)"),
    ("w_pe[cur]    <= pin_real ? ((pin_in[a_pin] != w_snap[cur]) && (pin_in[a_pin] == a_lvl)) : 1'b0;", ("ARM",), "windowed ARM: B (pin) moved to the target (level) since WIN -- the blind-interval EARLY"),
    ("l_armwin[cur]  <= a_cnt[2] && (EN_WIN != 0);", ("ARM",),
     "ARM latch: WINDOWED = count[2] (0 when the window counter is switched off)"),
    ("if (a_cnt[2]) begin", ("ARM",), "the WINDOWED ARM's dispatch: no window open -> refused"),
    ("w_hi[cur]    <= a_dly;", ("ARM",), "the WINDOWED ARM: its delay is the window's hi"),
    # clock recovery (Wilson 11-26): the recovered receive (a USB-class SHIFTIN off the USB lane,
    # on a REC_MASK lane) and CAN mode (its mod[0], on CAN_LANE)
    ("(~rec_lane[cur] | (a_mod[0] & ~((cur == CAN_LANE[LW-1:0]) & CAN_ON)));", ("SHIFTIN",),
     "usb_wrong: a USB-class SHIFTIN off the USB lane refused unless recovered; mod[0] = CAN only on CAN_LANE"),
    ("wire can_act   = st_act & cur_cls[C_USB] & a_mod[0] & (cur == CAN_L) & CAN_ON;", ("SHIFTIN",),
     "CAN mode: the USB-class SHIFTIN's mod[0] on CAN_LANE"),
    ("wire [ACT_W-1:0] r_head  = l_act[hix[gi]];", ("SHIFTIN",),
     "clock recovery: the head SHIFTIN word (its pin, mod[0] and delay, sliced from r_head)"),
    ("if (rx_bit == can_prev) can_serr <= 1'b1;", ("SHIFTIN",), "CAN STUFF_ERR (inside `if (can_act)`)"),
    ("can_run <= (rx_bit == can_prev) ? can_run + 3'd1 : 3'd1;", ("SHIFTIN",), "CAN run count"),
    ("can_crc <= {can_crc[13:0], 1'b0} ^ ((rx_bit ^ can_crc[14]) ? 15'h4599 : 15'h0000);", ("SHIFTIN",),
     "CAN CRC15"),
    ("can_prev <= rx_bit;", ("SHIFTIN",), "CAN run tracker"),
    ("wire ck_hrl = l_cls[hix[gi]][C_REARM] && !l_act[hix[gi]][ACT_W-1-OP_W-PINW];", ("REARM",),
     "sim-only checker: the head's no-prefetch REARM"),
    ("wire ck_srl = l_cls[six[gi]][C_REARM] && !l_act[six[gi]][ACT_W-1-OP_W-PINW];", ("REARM",),
     "sim-only checker: the spare's no-prefetch REARM"),
    # derived-wire uses, attributed by the class that gates each (pre_cls: C_SHIFT =
    # SHIFT|SHIFTI, C_SHIFTIN, C_ST = self-timed SHIFT|SHIFTIN|SHIFTI, C_BR = branches)
    ("wire ck_act     = ck_shift | ck_shiftin;", "DEF", "clocked action"),
    ("wire ppc_set    = (st == ST_WB) & ck_shiftin & ck_is_high & l_mode[cur];", ("SHIFTIN",), "clocked capture"),
    ("wire [BPW-1:0] st_lastix_e = cur_cls[C_SHIFTIN] ? st_lastix + 4'd8 : st_lastix;", "DEF", "mutant"),
    ("wire [BPW-1:0] st_lastix_e = st_lastix;", ("SHIFT", "SHIFTI", "SHIFTIN"), "self-timed last bit"),
    ("wire st_last  = usb_send ? (usb_bcnt == usb_blen - 7'd1) : (st_last_b & ~cur_cls[C_SHIFT]);", "DEF", "mutant"),
    ("wire st_last  = usb_send ? (usb_bcnt == usb_blen - 7'd1) : st_last_b;", ("SHIFT", "SHIFTI", "SHIFTIN"), "self-timed hold"),
    ("wire ck_degen = (ck_act & (ck_nbits == {BPW{1'b0}})) |", ("SHIFT", "SHIFTI", "SHIFTIN"), "zero-bit clocked refusal"),
    ("wire ck_holdviol = (ck_act | uc_hold) & ~l_mode[cur] & (SDA_HOLD != 0)", ("SHIFT", "SHIFTI", "SHIFTIN"), "hold violation"),
    ("wire ck_bits_done = (l_ckbit[cur] == ck_nbits);", ("SHIFT", "SHIFTI", "SHIFTIN"), "clocked bits done"),
    ("wire ck_retire  = (ck_shift   & ck_is_high & ck_bits_done) |", ("SHIFT", "SHIFTI"), "clocked retire"),
    ("(ck_shiftin & ck_is_coll);", ("SHIFTIN",), "clocked retire"),
    ("wire ck_consume = ck_shiftin & (ck_is_coll |", ("SHIFTIN",), "clocked consume"),
    ("wire [1:0] ck_norm = ck_shift", ("SHIFT", "SHIFTI", "SHIFTIN"), "clocked phase"),
    ("wire tx_bit   = l_tx[cur][0];", "DEF", "mutant"),
    ("wire tx_bit   = l_txv[cur] ? l_tx[cur][0]", "DEF", "the TX bit"),
    ("assign     usb_sent    = (st == ST_WB) & usb_send & act_retire;", ("SHIFT",), "USB send done"),
    ("wire [AW-1:0] br_tgt   = ACT_BASE[AW-1:0] + (br_tgt_w + {{(AW-1){1'b0}}, 1'b1}) * ACT_BYTES[AW-1:0];", "DEF", "mutant"),
    ("wire [AW-1:0] br_tgt   = ACT_BASE[AW-1:0] + br_tgt_w * ACT_BYTES[AW-1:0];", ("BRANCH_BIT", "CMP_BRANCH", "LOOP"), "branch target"),
    ("wire          br_bad   = (br_tdly >= BR_NWORDS[DLY_W-1:0])", ("BRANCH_BIT", "CMP_BRANCH", "LOOP"), "branch refusal"),
    ("wire [7:0]    cmp_mask = 8'hFF;", "DEF", "mutant"),
    ("wire          br_cmp_take = (((cmp_src ^ cmp_imm) & cmp_mask) == 8'h00);", "DEF", "mutant"),
    ("wire [7:0]    lp_eff  = (lp_cur == 8'd0) ? lp_n : lp_cur;", ("LOOP",), "LOOP count"),
    ("wire       usb_dec    = (rx_bit == usb_prev);", ("SHIFTIN",), "USB NRZI decode"),
    ("wire       rx_bit_sel = ck_shiftin ? ck_rxbit : usb_act ? usb_dec : rx_bit;", ("SHIFTIN",), "receive bit"),
    ("br_take_q <= a_op[1] ? br_loop_take : a_op[0] ? br_cmp_take : br_bit_take;", ("BRANCH_BIT", "CMP_BRANCH", "LOOP"), "branch decision"),
    ("if (usb_send) usb_bcnt <= act_retire ? 7'd0 : usb_bcnt + 7'd1;", ("SHIFT",), "USB send count"),
    ("usb_prev <= rx_bit;", ("SHIFTIN",), "USB NRZI tracker"),
    ("if (ck_shiftin & ck_is_high) begin", ("SHIFTIN",), "clocked capture"),
    ("if (usb_send && act_retire) begin", ("SHIFT",), "USB send retire"),
    # the CRC unit (opcode 15, Nathan 12-06): its payload, START's fields, CTRL's sub-command, and
    # the owner lane's byte events (a SHIFT / SHIFTI load, a SHIFTIN push)
    ("crc_payload = {a_pin, a_lvl, a_cnt, a_q, a_pinb};", "DEF", "CRC's payload: the 15 bits between delay and mod"),
    ("wire          crc_emit_tx = crc_emit_on & cur_cls[C_SHIFT] & ~cur_cls[C_SHI] & ~usb_send;", C_SHIFT,
     "CRC EMIT replaces a SHIFT's queue byte (never the USB buffer send: SHIFT's q)"),
    ("wire       crc_txld  = (st == ST_WB) & crc_mine & cur_cls[C_SHIFT] & (~ck_shift | ck_is_low) &", C_SHIFT,
     "CRC: a SHIFT / SHIFTI byte load (a clocked SHIFT's LOW phase: level)"),
    ("~l_txv[cur] & ~usb_send;", ("SHIFT",), "CRC: the USB buffer send is not a byte the unit sees (SHIFT's q)"),
    ("wire [7:0] crc_txb   = cur_cls[C_SHI] ? shi_imm : host_valid ? host_ord : 8'h00;", ("SHIFTI",),
     "CRC: SHIFTI's immediate is the byte folded"),
    ("(~ck_shiftin | ck_consume) & ~xs_stuff &", ("SHIFTIN",), "CRC: a SHIFTIN's push (a clocked SHIFTIN: level)"),
    ("(rx_bitp[cur] == a_cnt - {{(BPW-1){1'b0}}, 1'b1});", ("SHIFTIN",), "CRC: a SHIFTIN's push at bit count - 1"),
    ("wire [31:0] crc_initm = (a_pinb[3:2] == 2'd0) ? 32'h0000_00FF :", ("CRC",), "CRC START: the width (pinb[3:2]) sizes the init"),
    ("(a_pinb[3:2] == 2'd1) ? 32'h0000_FFFF : 32'hFFFF_FFFF;", ("CRC",), "CRC START: the width sizes the init"),
    ("if (crc_wb && a_mod == 2'd0) crc_poly[14:0]  <= crc_payload[14:0];", ("CRC",), "CRC POLY_LO (mod 0)"),
    ("if (crc_wb && a_mod == 2'd1) crc_poly[29:15] <= crc_payload[14:0];", ("CRC",), "CRC POLY_HI (mod 1)"),
    ("if (crc_wb && a_mod == 2'd2) begin", ("CRC",), "CRC START (mod 2)"),
    ("crc_poly[31:30] <= a_pinb[1:0];", ("CRC",), "CRC START: poly[31:30] = pinb[1:0]"),
    ("crc_wsel  <= a_pinb[3:2];", ("CRC",), "CRC START: width = pinb[3:2]"),
    ("crc_dir   <= a_cnt[0];", ("CRC",), "CRC START: reflected = count[0]"),
    ("crc_reg   <= a_cnt[1] ? crc_initm : 32'h0000_0000;", ("CRC",), "CRC START: init ones = count[1]"),
    ("crc_xo    <= a_cnt[2];", ("CRC",), "CRC START: xorout = count[2]"),
    ("if (crc_wb && a_mod == 2'd3 && crc_mine) begin", ("CRC",), "CRC CTRL (mod 3)"),
    ("case (crc_payload[1+BPW+BQW+PINB_W +: 2])", ("CRC",), "CRC CTRL: the sub-command, pin[1:0]"),
    ("2'd2: begin crc_n <= a_cnt; crc_chk <= 1'b0; crc_idx <= 2'd0; end", ("CRC",), "CRC EMIT: count bytes"),
    ("default: begin crc_n <= a_cnt; crc_chk <= 1'b1;", ("CRC",), "CRC CHECK: count bytes"),
]
#: lines that move or declare a word without reading a field
IGNORE = ("l_act[i]  <= {ACT_W{1'b0}};", "reg [ACT_W-1:0] l_act ", "reg [CLS_W-1:0] l_cls ",
          "assign hw[gi] = l_act[hix[gi]];", "reg [ACT_W-1:0] w_act;",
          "wire [ACT_W-1:0] u_head  = l_act[hix[USB_LANE]];", "hact   = l_act [hix[ln]];",
          "l_act [cix] <= s_wrdata[", "l_act [six[i]] <= l_buf[i];", "l_act [hix[i]] <= l_buf[i];",
          "l_act [hix[i]] <= ft_kv[i][3] ? cap_word : l_buf[i];")

TOKEN = re.compile(r"\b(%s)\b(\[(\d+)\])?" % "|".join(list(BASE) + list(DERIVED)))
HEAD = re.compile(r"\b(cur_act|l_act|u_head|hact)\s*\[|\bw\[")


def _read(path):
    with open(path, encoding="utf-8", errors="replace") as fh:
        return fh.read().replace("\r\n", "\n").split("\n")


def regions(lines):
    """[(first, last, (ops...))] for every `case (a_op)` arm, from the labels."""
    out = []
    i = 0
    lab = re.compile(r"^\s+((?:OP_[A-Z_]+\s*,\s*)*OP_[A-Z_]+|default)\s*:")
    while i < len(lines):
        if re.search(r"\bcase \(a_op\)", lines[i]):
            depth, j, cur = 0, i + 1, None
            while j < len(lines):
                s = lines[j]
                if re.search(r"\bcase\b", s) and not s.strip().startswith("//"):
                    depth += 1
                if re.search(r"\bendcase\b", s):
                    if depth == 0:
                        break
                    depth -= 1
                m = lab.match(s) if depth == 0 else None
                if m:
                    if cur:
                        out.append((cur[0], j - 1, cur[1]))
                    ops = tuple(x.strip()[3:] for x in m.group(1).split(",")) if m.group(1) != "default" else ()
                    cur = (j, ops)
                j += 1
            if cur:
                out.append((cur[0], j - 1, cur[1]))
            i = j
        i += 1
    return out


def _pin_index(line, op=None):
    """True when the line reaches `pin` (for `op`) through a PIN-INDEX use --
    anything but an IMMEDIATE wire."""
    for m in TOKEN.finditer(line):
        tok = m.group(1)
        if tok == "a_pin":
            if not any(w in line for w in IMMEDIATE_WIRES):
                return True
        elif tok in DERIVED and tok not in IMMEDIATE_WIRES and "pin" in DERIVED[tok]:
            ops = DERIVED[tok]["pin"]
            if op is None or ops is None or op in ops:
                return True
    return False


def extract(lines=None, idx=None):
    """(table {op: {field: mask}}, [problem]). `idx`, a set, collects the ops
    that read `pin` as a PIN INDEX (the PIN_NONE table)."""
    idx = set() if idx is None else idx
    lines = _read(ENGINE) if lines is None else lines
    regs = regions(lines)
    table = {op: {f: 0 for f in FIELDS} for op in OPS}
    probs, used_sites = [], set()

    def fields_of(line, op=None):
        """{field: mask} the line reads -- for `op` when given (derived wires
        carry only the fields their definition reaches for that op)."""
        out = {}
        for m in TOKEN.finditer(line):
            tok, bit = m.group(1), m.group(3)
            if tok in BASE:
                f = BASE[tok]
                out[f] = out.get(f, 0) | ((1 << int(bit)) if bit is not None else FULL[f])
            else:
                for f, ops in DERIVED[tok].items():
                    if op is None or ops is None or op in ops:
                        out[f] = out.get(f, 0) | FULL[f]
        return out

    for n, raw in enumerate(lines):
        line = raw.split("//", 1)[0]
        if not line.strip():
            continue
        fl = fields_of(line)
        if not fl and not HEAD.search(line):
            continue
        reg = [r for r in regs if r[0] <= n <= r[1]]
        if reg:
            for op in reg[0][2]:
                for f, mk in fields_of(line, op).items():
                    table[op][f] |= mk
                if _pin_index(line, op):
                    idx.add(op)
            continue
        if any(ig in raw for ig in IGNORE):
            continue
        hit = [s for s in SITES if s[0] in raw]
        if not hit:
            probs.append("pe_engine.v:%d names a field and is covered by no SITE: %s" % (n + 1, raw.strip()[:100]))
            continue
        used_sites.add(hit[0][0])
        anchor, ops, _why = hit[0]
        if ops == "DEF":
            continue
        # head-word / pre-decode sites name the field by slice, not by token
        for op in ops:
            for f, mk in (fields_of(line, op) if fl else _head_fields(raw)).items():
                table[op][f] |= mk
            if (_pin_index(line, op) if fl else "pin" in _head_fields(raw)):
                idx.add(op)
    for a, _o, _w in SITES:
        c = sum(1 for l in lines if a in l)
        if c != 1 and a not in ("& (a_dly <= SDA_HOLD[DLY_W-1:0]);",):
            probs.append("SITE anchor matches %d engine lines (want 1): %s" % (c, a[:80]))
    # the opcode field itself is read by every op
    return table, probs


def _head_fields(raw):
    """Fields a head-word / pre-decode slice line reads (by its slice text)."""
    out = {}
    if "ACT_W-1-OP_W -: PINW" in raw:
        out["pin"] = FULL["pin"]
    if "ACT_W-1-OP_W-PINW]" in raw:
        out["level"] = FULL["level"]
    if "LOWX+BQW+BPW" in raw:
        out["delay"] = FULL["delay"]
    if "w[1]" in raw:
        out["mod"] = out.get("mod", 0) | 0x2
    # the event-flag index: pinb[2:0] (the slice just above mod), Wilson 11-19
    if "[MOD_W +: FLW]" in raw:
        out["pinb"] = out.get("pinb", 0) | 0x7
    # WIN's lo (12-01): {count, q, pinb}, the WCW = 10 bits just above mod
    if "[MOD_W +: WCW]" in raw:
        for f in ("pinb", "q", "count"):
            out[f] = out.get(f, 0) | FULL[f]
    return out


def pin_none_table(lines=None, table=None, idx=None):
    """(the `pin_none` section, [problem]) -- generated from the decode: the
    PIN_NONE value, the ops reading `pin` as an index, the immediate ops, and
    the three defined meanings, each held to its RTL anchors."""
    lines = _read(ENGINE) if lines is None else lines
    probs = []
    if table is None or idx is None:
        idx = set()
        table, p = extract(lines, idx)
        probs += p
    src = "\n".join(lines)
    m = re.search(r"localparam \[PINW-1:0\] PIN_NONE = \{PINW\{1'b1\}\};", src)
    n_pins = re.search(r"parameter integer N_PINS\s*=\s*(\d+)", src)
    pinw = None
    if n_pins:
        n = int(n_pins.group(1))
        pinw = 1 if n <= 2 else 2 if n <= 4 else 3 if n <= 8 else 4 if n <= 16 else 5
    if not m or pinw is None:
        probs.append("PIN_NONE: `localparam [PINW-1:0] PIN_NONE = {PINW{1'b1}}` or N_PINS not found")
        return None, probs
    pin_none = (1 << pinw) - 1
    va = re.search(r"VPIN_ADDR_OK = (\d+)'d(\d+);", src)
    if not va or int(va.group(2)) != pin_none:
        probs.append("PIN_NONE: VPIN_ADDR_OK is not %d in the RTL -- BRANCH_BIT's meaning moved" % pin_none)
    for op, d in PIN_NONE_DEFINED.items():
        for a in d["rtl"]:
            c = sum(1 for ln in lines if a in ln)
            if c != 1:
                probs.append("PIN_NONE %s (%s): RTL anchor matches %d line(s), want 1: %s"
                             % (op, d["meaning"], c, a))
    if table["REARM"]["pin"]:
        probs.append("PIN_NONE REARM: REARM now reads `pin` -- the filler's exemption has no basis")
    if "LEVEL" not in idx or "BRANCH_BIT" not in idx:
        probs.append("PIN_NONE: LEVEL / BRANCH_BIT no longer read `pin` as an index")
    imm = sorted(op for op in OPS if table[op]["pin"] and op not in idx)
    sec = {"value": pin_none,
           "index_ops": sorted(idx),
           "immediate_ops": imm,
           "defined": {op: {k: v for k, v in d.items() if k != "rtl"}
                       for op, d in PIN_NONE_DEFINED.items()},
           "refused": sorted(op for op in idx if op not in PIN_NONE_DEFINED)}
    return sec, probs


def write(table, pin_none):
    with open(OUT, "w", encoding="utf-8", newline="\n") as fh:
        json.dump({"_doc": "GENERATED by model/gen_op_reads.py from src/pe_engine.v -- "
                           "the bits of each field each opcode reads, and the PIN_NONE "
                           "table (Wilson 11-14); never edit by hand",
                   "reads": table, "pin_none": pin_none}, fh, indent=1, sort_keys=True)
        fh.write("\n")


def load():
    with open(OUT, encoding="utf-8") as fh:
        return json.load(fh)["reads"]


def load_pin_none():
    with open(OUT, encoding="utf-8") as fh:
        return json.load(fh).get("pin_none")


def check():
    idx = set()
    table, probs = extract(idx=idx)
    pn, p2 = pin_none_table(table=table, idx=idx)
    probs += p2
    try:
        tracked, tracked_pn = load(), load_pin_none()
    except (OSError, ValueError) as exc:
        tracked, tracked_pn = None, None
        probs.append("test/op_reads.json unreadable: %s" % exc)
    if tracked is not None and tracked != table:
        probs.append("test/op_reads.json is STALE against the engine -- run model/gen_op_reads.py")
    if tracked is not None and tracked_pn != pn:
        probs.append("test/op_reads.json's PIN_NONE table is STALE against the engine -- "
                     "run model/gen_op_reads.py --write")
    return table, probs


def refused_pn(I, word, whole=False):
    """True when pe_isa's PIN_NONE rule (or, `whole`, the whole aggregate)
    refuses `word` on lane 1 (no USB)"""
    img = I.full_store(I.join_image(
        [I.hdr(0, 0, 1, 500, 0, 200, 240, I.ACT_BASE + I.ACT_BYTES)]
        + [I.hdr(1, 1, 1, 40, 0, 40, 60, I.ACT_BASE)]
        + [I.hdr(n, n, 1, 500, 0, 200, 240, I.ACT_BASE + I.ACT_BYTES) for n in range(2, I.N_LANES)],
        [word, I.act(I.OP_REARM, 0, 0, 500)]))
    return bool(I.branch_problems(img) if whole else I.pin_none_problems(img))


def must_fires(table):
    rows = []
    lines = _read(ENGINE)
    # a new engine read site no SITE covers
    planted = lines + ["  wire planted_read = a_cnt[2] & cur_cls[C_REARM];"]
    rows.append(("an uncovered engine read site (planted)",
                 any("covered by no SITE" in p for p in extract(planted)[1])))
    # a perturbed table
    bad = json.loads(json.dumps(table))
    bad["REARM"]["pin"] = FULL["pin"]
    rows.append(("a perturbed table (REARM made to read pin)", bad != extract()[0]))
    # ---- the refusal itself (pe_isa.unread_problems), Wilson 11-14 ----------
    sys.path.insert(0, os.path.join(ROOT, "test"))
    import pe_isa as I
    def refused(word):
        img = I.full_store(I.join_image([I.hdr(0, I.PIN_NONE, 1, 40, 0, 40, 60, I.ACT_BASE)]
                                        + [I.hdr(1, I.PIN_NONE, 1, 500, 0, 200, 240, I.ACT_BASE)] * (I.N_LANES - 1),
                                        [word]))
        return bool(I.unread_problems(img))
    rows.append(("an ARM with count = 8 is refused",
                 refused(I.act(I.OP_ARM, 0, 0, 0, count=8))))
    rows.append(("a LEVEL with q = 1 (the old lane tag) is refused",
                 refused(I.act(I.OP_LEVEL, 0, 1, 20, q=1))))
    # the store filler: exempt by EXACT value only
    fill = bytes(I.STORE_FILLER)
    rows.append(("control: the exact filler is ACCEPTED", not refused(fill)))
    # ⛔ EVERY one-bit flip of the filler must be refused (Wilson 11-14), NONE
    # OPEN -- by the whole refusal aggregate (pe_isa.branch_problems). The three
    # opcode-bit flips that were OPEN (ARM, STOP, READBIT on PIN_NONE) are now
    # refused by the PIN_NONE table (pe_isa.pin_none_problems).
    accepted = []
    for byte in range(len(fill)):
        for bit in range(8):
            w = bytearray(fill)
            w[byte] ^= 1 << bit
            img = I.full_store(I.join_image(
                [I.hdr(0, I.PIN_NONE, 1, 40, 0, 40, 60, I.ACT_BASE)]
                + [I.hdr(1, I.PIN_NONE, 1, 500, 0, 200, 240, I.ACT_BASE)] * (I.N_LANES - 1),
                [bytes(w)]))
            if not I.branch_problems(img):
                accepted.append((byte, bit, I._unpack(I.ACT_FIELDS, bytes(w), I.ACT_BYTES)))
    for byte, bit, x in accepted:
        print("  *** filler flip byte %d bit %d ACCEPTED: %s" % (byte, bit, x))
    print("  filler flips: %d of %d refused, %d OPEN" % (len(fill) * 8 - len(accepted),
                                                      len(fill) * 8, len(accepted)))
    rows.append(("all %d filler bit flips refused, none OPEN" % (len(fill) * 8),
                 not accepted and len(fill) * 8 == 32))
    # ⛔ the PIN_NONE table's own must-fires (Wilson 11-14)
    for nm, word in (("ARM", I.act(I.OP_ARM, I.PIN_NONE, 0, 200)),
                     ("STOP", I.act(I.OP_STOP, I.PIN_NONE, 0, 40)),
                     ("READBIT", I.act(I.OP_READBIT, I.PIN_NONE, 0, 40)),
                     ("LEVEL level 1", I.act(I.OP_LEVEL, I.PIN_NONE, 1, 40))):
        rows.append(("%s on PIN_NONE is refused" % nm, refused_pn(I, word)))
    rows.append(("control: the LEVEL no-op idiom is ACCEPTED",
                 not refused_pn(I, I.act(I.OP_LEVEL, I.PIN_NONE, 0, 40), whole=True)))
    # the table: a dropped RTL guard, or a defined meaning lost, is red
    lines = [l.replace("OP_LEVEL, OP_START, OP_STOP: if (pin_real) begin",
                       "OP_LEVEL, OP_START, OP_STOP: begin") for l in _read(ENGINE)]
    rows.append(("the LEVEL arm's pin_real guard dropped -> table red",
                 any("PIN_NONE LEVEL" in q for q in pin_none_table(lines)[1])))
    lines = [l.replace("VPIN_ADDR_OK = 4'd15;", "VPIN_ADDR_OK = 4'd11;") for l in _read(ENGINE)]
    rows.append(("ADDR_OK moved off 15 -> table red",
                 any("VPIN_ADDR_OK" in q for q in pin_none_table(lines)[1])))
    rows.append(("a REARM with pin 15 not byte-identical to the filler is refused",
                 refused(I.act(I.OP_REARM, I.PIN_NONE, 0, 500))))
    return rows


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if "--write" in argv:      # a gate runs with no arguments: the default is the check
        idx = set()
        table, probs = extract(idx=idx)
        pn, p2 = pin_none_table(table=table, idx=idx)
        probs += p2
        for p in probs:
            print("  *** " + p)
        if probs:
            return 1
        write(table, pn)
        print("  -> %s" % os.path.relpath(OUT, ROOT))
        return 0
    print("GATE op-reads -- the fields each opcode reads, generated from the engine's decode")
    table, probs = check()
    for op in OPS:
        print("  %-11s %s" % (op, " ".join("%s=%#x" % (f, table[op][f]) for f in FIELDS if table[op][f])))
    pn = load_pin_none() or {}
    print("  PIN_NONE = %s: index ops %s; immediate (pin is a number) %s"
          % (pn.get("value"), pn.get("index_ops"), pn.get("immediate_ops")))
    for op, d in sorted((pn.get("defined") or {}).items()):
        print("    DEFINED  %-10s %s" % (op, d["meaning"]))
    print("    REFUSED  %s, and any op not listed" % ", ".join(pn.get("refused") or []))
    for label, red in must_fires(table):
        print("  must-fire: %-46s %s" % (label[:46], "ok" if red else "*** FAILED"))
        if not red:
            probs.append("must-fire failed: " + label)
    for p in probs:
        print("  *** " + p)
    print("  GATE op-reads: %s" % ("PASSED" if not probs else "FAILED"))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
