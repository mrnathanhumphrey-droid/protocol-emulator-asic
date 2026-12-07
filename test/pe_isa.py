"""pe_isa -- THE ONE ENCODER. Field widths, the packers, and the host stream.

Everything that knows how a program byte or a host push is laid out lives here
and nowhere else.

⛔⛔⛔ WHY THIS MODULE EXISTS, FROM FOUR ACTUAL DEFECTS. The two-copies failure
is this project's most reliable bug:

  * `tb_smoke` kept a private `exp_act[23:2]` slice of the action word, and
    broke the moment a queue field used the padding;
  * `run_local.py` kept a third copy of the source list and could not elaborate
    at all, while its comment claimed it matched CI;
  * `periodic_equivalence` certified a lane table nobody used any more, which is
    why `lane_digest` exists;
  * `gate_pyrta`, `gate_rearm` and `gate_pin_subsets` each built their own pyRTA
    task set and all three reported the wrong answer at once.

R1/R2's host model pushes bytes through the `ui_in` nibble channel, and `pe_asm`
emits the image that consumes them. Written separately, those two are the same
defect waiting: the program would say "queue 1" and the host stream would push
to queue 2, and every test would pass on both sides of a mismatch.
⇒ One module owns the encoding AND the push sequence for a transfer.

⚠ WHAT THIS CANNOT COVER: the Verilog side. `src/pe_engine.v` derives the same
widths in its own language, so `model/gate_one_encoder.py` extracts those
localparams and checks they agree with the values here -- a cross-language
check, because a Python module cannot be imported by a testbench.
"""

from __future__ import annotations

import hashlib

# ---------------------------------------------------------------------------
# WIDTHS -- the single source. `gate_one_encoder.py` checks the RTL agrees.
# ---------------------------------------------------------------------------
N_LANES, AW, DLY_W, PINW, CW, D_W = 5, 9, 10, 4, 4, 8
CNT_W = 4                  # the per-action count field
BQW = 2                    # TX queue index, in what used to be zero padding
N_TXQ = 1 << BQW           # TX queues the tag can name
# ⭐⭐ v2 STEP 2 (Wilson ruling on design 5cf27c1f, 10-25): THE 32-BIT WORD.
# The 24-bit v1 word was full (24 of 24, 8 of 8 opcodes) and six v1 images use
# up to 71 actions -- more than a 256-byte store holds at 4 bytes each -- so
# the word and the store grow together: AW 8 -> 9 (512 B), and the header's
# `base` becomes a WORD INDEX (BASE_W = 8 bits, up to 256 words), so the
# header stays 48 bits. Opcodes widen 3 -> 5 (v1's 8 keep their values);
# PINB is a second pin, MOD two per-action modifier bits.
OP_W, PINB_W, MOD_W = 5, 4, 2
BASE_W = 8                 # header `base`: a word index into the action region

# ⭐ THE HEADER'S LAST SPARE BIT IS THE BIT-ORDER BIT (Wilson's ruling 1).
# The header was 47 bits in 6 bytes with ONE spare at the bottom; `order` takes
# it, so the layout is now exactly 48 of 48 and the word is full.
HDR_BITS = PINW * 2 + 1 + DLY_W + CW + D_W + D_W + BASE_W + 1  # +1 mode, +1 order
HDR_BYTES = (HDR_BITS + 7) // 8
ACT_W = OP_W + PINW + 1 + DLY_W + CNT_W + BQW + PINB_W + MOD_W
ACT_BYTES = (ACT_W + 7) // 8
HDR_REGION = N_LANES * HDR_BYTES          # 30: the five lane headers
# ⛔ BYTES 30-31 ARE A 16-BIT MAGIC + VERSION (Wilson Q3): in v1 byte 30 was
# the first action's first byte and could hold any value, so a single version
# byte cannot reliably refuse a v1 image; two bytes leave 1 in 65,536. They
# also align the action region: word w sits at byte ACT_BASE + 4w.
MAGIC = bytes((0x56, 0x32))               # "V2"
ACT_BASE = HDR_REGION + len(MAGIC)        # 32

OP_LEVEL, OP_SHIFT, OP_SHIFTIN, OP_READBIT = 0, 1, 2, 3
OP_START, OP_STOP, OP_ARM, OP_REARM = 4, 5, 6, 7
# ⭐ v2 PRIMITIVE 1 (Wilson 10-26/27, option A): branch on a sampled bit
OP_BRANCH_BIT = 8
# ⭐ v2 PRIMITIVE 2 (Wilson 10-27): the same timed branch, its condition a
# masked compare of the lane's received byte (WIRE order) with an immediate.
# 8 and 9 differ only in bit 0 -- the RTL's one-compare branch decode.
OP_CMP_BRANCH = 9
# ⭐ v2 PRIMITIVE 2, bundle 2: LOOP -- repeat a body n times (a per-lane
# counter), the same timed branch. 8..11 share op[4:2] = 0b010.
OP_LOOP = 10
# ⭐ v2 PRIMITIVE 3, bundle 2 (Wilson 11-08): SHIFTI -- SHIFT of an 8-bit
# immediate (wire order, bit 0 first), always self-timed. Not a branch: the
# RTL's pre-decode excludes 11 from op[4:2] = 0b010.
OP_SHIFTI = 11
#: the symbol generator (Wilson 11-17, option (c) K = 4): SER hands it one byte
#: (pin = A, pinb = B, q = the TX queue, count = bits - 1, delay = the byte
#: time); SYMDEF writes config word `mod` (0..2) from the 25 bits between the
#: opcode and `mod`. See src/pe_engine.v `pe_symgen`.
OP_SER = 13
#: DRIVE_SAMPLE (Wilson 11-20, option (A)): drive `pin`, sample `pinb` AT THE DRIVE
#: INSTANT (the pad DS_SAMPLE_AGE cycles before this drive reaches it, model/clock.py)
#: into RX with SHIFTIN's byte push. mod[1]: the driven bit -- 0 `level`, 1 the TX
#: register (SHIFT's byte load / underrun, queue `q`). count = bits - 1 for both
#: pointers. Refused: pin or pinb not a real pin, pin == pinb, a lane with a real
#: clock pin distinct from its own pin (`drive_sample_problems`; the RTL raises config_err on each).
OP_DRIVE_SAMPLE = 12
MOD_DS_TX = 0x2
OP_SYMDEF = 22
#: inter-lane event flags (Wilson 11-19, the 11-09 semantics): POST adds one count
#: to flag pinb[2:0] at its writeback; WAIT holds its lane (an ENABLE) until a count
#: is available and consumes one when picked. 8 flags, counts mod 8; pinb[3] must be 0.
OP_FLAG_SET = 16          # POST
OP_FLAG_WAIT = 17         # WAIT
N_FLAGS = 8
FLAG_OPS = (OP_FLAG_SET, OP_FLAG_WAIT)
BRANCH_OPS = (OP_BRANCH_BIT, OP_CMP_BRANCH, OP_LOOP)
BRANCH_NAMES = {OP_BRANCH_BIT: "BRANCH_BIT", OP_CMP_BRANCH: "CMP_BRANCH", OP_LOOP: "LOOP"}
#: CMP_BRANCH's mask modes (mod[1:0]), in the byte's natural order
CMP_MASK_ALL, CMP_MASK_NO_BIT0, CMP_MASK_HI, CMP_MASK_LO = 0, 1, 2, 3
CMP_MASKS = {0: 0xFF, 1: 0xFE, 2: 0xF0, 3: 0x0F}
OPCODES = {
    "LEVEL": OP_LEVEL, "SHIFT": OP_SHIFT, "SHIFTIN": OP_SHIFTIN,
    "READBIT": OP_READBIT, "START": OP_START, "STOP": OP_STOP,
    "ARM": OP_ARM, "REARM": OP_REARM, "BRANCH_BIT": OP_BRANCH_BIT,
    "CMP_BRANCH": OP_CMP_BRANCH, "LOOP": OP_LOOP, "SHIFTI": OP_SHIFTI,
    "DRIVE_SAMPLE": OP_DRIVE_SAMPLE,
}
# ⭐ RESERVED WITH THE FORMAT (frozen once, Wilson): one opcode per master-list
# primitive, each with the field map it will use, shown here to fit ONE 32-bit
# word (no multi-word actions -- Wilson Q2). RESERVED means NOT DECODED: the
# assembler refuses them and the RTL gives them no behaviour until a primitive
# step builds one (branches vs prefetch is that tier's problem, Wilson pt 1).
#: ⭐ v2 (Wilson 10-26): the BUILT opcodes; the loader refuses an image holding
#: any other (src/project.v `bad_op`, CONFIG_ERR), and `act()` refuses to encode
#: one. ONE definition: the RTL's copy (project.v `BUILT_OPS`, a mask over the
#: 2**OP_W opcodes) is held to `BUILT_MASK` by model/gate_one_encoder.py, and each
#: primitive that lands adds its opcode IN THE COMMIT THAT BUILDS IT.
#: ⭐ A SET, NOT A LIMIT (v2 final batch, 11-19): it was `N_BUILT_OPS`, "below
#: this is built", which held while primitives landed in opcode order. The batch
#: builds SER (13) and SYMDEF (22) with 12, 14 and 18..21 still reserved, so a
#: limit would un-refuse those; the loader now tests membership.
#: 0..11 (SHIFTI, 11, was the last built in order); SER 13 and SYMDEF 22, the
#: symbol generator (Wilson 11-17)
BUILT_OPS = frozenset(range(12)) | {12, 13, 15, 16, 17, 22, 23, 24}   # + DRIVE_SAMPLE 12, CRC 15, POST 16, WAIT 17, OBSERVE 23, WIN 24
BUILT_MASK = sum(1 << _o for _o in BUILT_OPS)
#: the opcode the refusal must-fires inject: the LOWEST one not built
OP_UNBUILT = min(set(range(1 << OP_W)) - BUILT_OPS)
RESERVED_OPCODES = {
    # 11 was ARM2: built instead as ARM's mod[0] (primitive 3 bundle 1); 11 is SHIFTI
    14: ("FRAC_TX", "pin, delay = integer bit time, {count, mod} = fraction"),
    18: ("RESP", "q = response buffer, count = length"),
    19: ("WAITQ", "q = the TX queue awaited, delay = timeout"),
    20: ("NIBBLE_LOAD", "q = queue, count = nibble lane"),
    21: ("RX_STATUS", "mod = status kind"),
}
#: OBSERVE (Wilson 11-19, a FREE opcode, 23): the non-blocking look -- flag
#: pinb[2:0]'s available count (posted - consumed, mod 8) into the lane's RX
#: register, for CMP_BRANCH; consumes nothing. Built; `observe_rx_problems` refuses
#: one that would clobber a received byte the program still reads.
OP_OBSERVE = 23
#: WIN (the window counter, design draft 1 12-01; Wilson's §6 rulings owed before merge):
#: an ordinary timed word with no pin effect that OPENS the lane's window at its writeback --
#: a 10-bit up-counter from 0 in prescaled ticks. lo = {count, q, pinb} (word bits 11:2, the
#: fields WIN has no other use for), mod = prescale (0 x1, 1 x16, 2 x256, 3 x4096), pin and
#: level zero (reserved). The WINDOWED ARM after it (count[2]) carries hi in its delay field,
#: in the same ticks: an edge below lo is EARLY, the count reaching hi is LATE, and both take
#: the ARM's timeout path. See `act_win` / `win_problems`.
OP_WIN = 24
WIN_PRESCALE = (1, 16, 256, 4096)
WIN_W = 10
#: CRC (opcode 15, Nathan 12-06, docs/CRC_DESIGN.md): the programmable CRC unit, built in the
#: slot reserved as CRC_RX. ONE unit, bound to ONE lane (the OWNER: the lane of its START word).
#: An ordinary timed word with no pin effect (a real delay, PC+1). `mod` is the sub-op and the 15
#: bits {pin, level, count, q, pinb} the payload: 0 POLY_LO poly[14:0], 1 POLY_HI poly[29:15],
#: 2 START (poly[31:30], width, direction, init, xorout; binds the owner, loads init, accumulates),
#: 3 CTRL (pin[1:0]: 0 PAUSE, 1 RESUME, 2 EMIT `count` bytes, 3 CHECK `count` bytes). The owner's
#: transmitted (SHIFT / SHIFTI / SER) and received (SHIFTIN) bytes fold in serially, 1 bit per
#: cycle; EMIT puts the CRC's bytes on the wire in place of the queue's, CHECK compares the
#: received ones and VPIN 13 (CRC_OK) reads the verdict on the owner lane. See act_crc_* and
#: crc_problems; test/crc_model.py is the golden model.
OP_CRC = 15
CRC_POLY_LO, CRC_POLY_HI, CRC_START, CRC_CTRL = 0, 1, 2, 3
CRC_PAUSE, CRC_RESUME, CRC_EMIT, CRC_CHECK = 0, 1, 2, 3
CRC_WIDTHS = {8: 0, 16: 1, 32: 2}           # START's width code
#: ⭐ THE BYTE-SPACING CONTRACT, in cycles between two byte events on the owner lane (a TX
#: byte's load at its first bit, an RX byte's push at its last). The fold takes 8 cycles and the
#: staged output byte is one more register; an emitted byte's first bit is read at its DRIVE, a
#: cycle before its writeback -- so a byte event must come >= 8 + 1 + 1 + 1 = 11 cycles after the
#: one before it (the design draft said 9; corrected at the build, 12-06, docs/CRC_DESIGN.md
#: build log). The RTL's busy window is the same 10 cycles, and its CRCOVR monitor fires on a
#: byte event inside it.
CRC_MIN_SPACING = 11
N_OPCODES = 1 << OP_W                     # 32; 25..31 unassigned (15 CRC, 22 SYMDEF, 23 OBSERVE, 24 WIN)
MOD_TIMEOUT_FALLTHROUGH, MOD_UNDERRUN_FILL1 = 0x1, 0x2   # reserved modifiers

# pin indices: 0..7 = uio, 8..11 = uo_out[0..3]
N_UIO = 8
UO0, UO1, UO2, UO3 = 8, 9, 10, 11
N_PINS = UO3 + 1                    # 12 real pins: 8 `uio` + 4 `uo_out`
PIN_NONE = (1 << PINW) - 1          # the reserved non-driving index

# ---- the field order, declared as data so the digest covers it ------------
HDR_FIELDS = (("pin", PINW), ("clkpin", PINW), ("mode", 1), ("t", DLY_W),
              ("flags", CW), ("dsched", D_W), ("dtol", D_W), ("base", BASE_W),
              ("order", 1))

# ⛔⛔ BIT ORDER IS A PER-LANE PROPERTY, AND IT HAD BEEN AN UNSTATED GLOBAL.
# `OP_SHIFT` emits `l_tx[0]` first, so the wire order was LSB-FIRST for every
# lane -- while I2C and SPI mode 0 are both MSB-first and UART really is
# LSB-first. One engine-wide order cannot serve both.
# ⭐ A LANE RUNS ONE PROTOCOL, so the setting belongs in the lane header, not
# in each action: per-action it would be 5 x N_ACTIONS bits to say the same
# thing, and there is no spare action bit anyway (ACT_W is 24 of 24).
#     ORDER_LSB = 0   UART: first bit out is the LSB (and the default, so
#                     every image written before this field is unchanged)
#     ORDER_MSB = 1   I2C, SPI mode 0: first bit out is the MSB
# ⚠ THE DOCSTRING BELOW USED TO CLAIM THE LANES SHIFT MSB-FIRST, which was the
# OPPOSITE of what the RTL did, and it went unnoticed because nothing decoded
# the wire against a standard -- and the one byte a bench checked end to end
# (0x5A) is a BIT-REVERSAL PALINDROME that matched either way. sigrok reading
# a pushed 0x05 as 7-bit address 0x50 is what settled it.
ORDER_LSB, ORDER_MSB = 0, 1

# ⛔⛔ RULING CE1 + CE2 (HDR) -- THE 4-BIT FIELD THAT WAS `c` IS NOW `flags`.
# `c` was a stale copy of the inter-dispatch spacing C, written `2` from when
# C measured 2 (it measures 3; that value lives in the analysis, not here).
# The RTL loaded it into `l_c` and NOTHING read it, nor did any tool -- so the
# four bits were free, and they are now per-lane MODE BITS:
#     bit0  FLAG_HALF_HIGH  CE1: a clocked lane's HIGH phase lasts d/2, not d
#                           (I2C Fm up to ~397 kHz; refused when d/2 < D*)
#     bit1  FLAG_CLK_INV    CE2: the clock pin is driven INVERTED (push-pull
#                           only) -- SPI mode 3 -> mode 1, mode 0 -> mode 2
#     bits2-3 RESERVED      must be 0: kept for the 60 MHz branch. `hdr()`
#                           refuses them, as do `pe_asm` and the image audit.
# ⭐ EVERY EXISTING IMAGE WRITES 0, so each runs byte-identically to before
# (the builders' old `c = 2` would now have meant CLK_INV -- they were updated,
# and the lockstep proves nothing moved).
FLAG_HALF_HIGH, FLAG_CLK_INV = 0x1, 0x2
#: bit2 FLAG_SYMGEN (Wilson 11-17): this lane owns the symbol generator (SER /
#: SYMDEF). ONE owner per image: a second is refused here (`symgen_problems`) and
#: by the RTL (config_err).
FLAG_SYMGEN = 0x4
FLAG_RESERVED = 0x8
ACT_FIELDS =(("op", OP_W), ("pin", PINW), ("level", 1), ("delay", DLY_W),
              ("count", CNT_W), ("q", BQW), ("pinb", PINB_W), ("mod", MOD_W))


def _pack(fields, values, nbytes):
    w = 0
    for (name, width), val in zip(fields, values):
        # ⛔⛔ A VALUE THAT DOES NOT FIT ITS FIELD IS REFUSED, NEVER MASKED
        # (WF2, found by N1). This used to `& ((1 << width) - 1)` silently: a
        # UART-tx header asking for D_sched 434 / D_tol 868 in 8-bit fields was
        # encoded as 178 / 100 -- an image saying different numbers than its
        # program, with D_sched > D_tol, and pe_asm none the wiser.
        if not 0 <= int(val) < (1 << width):
            raise ValueError("field %s = %d does not fit its %d-bit field "
                             "(0..%d) -- the encoder refuses rather than "
                             "truncating" % (name, int(val), width,
                                             (1 << width) - 1))
        w = (w << width) | int(val)
    total = sum(width for _n, width in fields)
    w <<= (nbytes * 8 - total)          # MSB-align; spare lands at the bottom
    return w.to_bytes(nbytes, "big")


#: the largest D_sched / D_tol a header field holds
D_MAX = (1 << D_W) - 1


def d_fields(d):
    """The conventional (D_sched, D_tol) = (2d, 3d) for a lane at delay `d`,
    each CAPPED at its 8-bit field (Wilson 11-03). A tighter tolerance is the
    safe side; the encoder itself still REFUSES an over-wide field, so the cap
    is said here, once, by the caller's choice. At 50 MHz no shipped delay
    reached the cap; at 60 the Fm delay (87: 3d = 261) and Sm (302) do."""
    return min(2 * d, D_MAX), min(3 * d, D_MAX)


def hdr(pin, clkpin, mode, t, flags, dsched, dtol, base,
        order=ORDER_LSB) -> bytes:
    """`mode`: 1 = push-pull, 0 = open-drain.
    `flags`: FLAG_HALF_HIGH | FLAG_CLK_INV, or 0 (see FLAG_* above). The
    reserved bits are REFUSED here, at the one encoder.
    `order`: ORDER_LSB (0) or ORDER_MSB (1) -- which end of the byte goes out
    first. See ORDER_LSB above for why it is per LANE.

    ⛔ Open-drain is only meaningful on a `uio` pin: `uo_out` has no enable, so
    an open-drain lane there drives low once and sticks. The chip now REFUSES
    such a program (1.6s, `config_err`) -- it is not merely discouraged.
    ⭐ `order` DEFAULTS TO LSB, which is what the engine did before the field
    existed, so every image written without it is bit-identical to one written
    with `order = ORDER_LSB` -- the same property the `q` field has.
    """
    if int(flags) & ~(FLAG_HALF_HIGH | FLAG_CLK_INV | FLAG_SYMGEN):
        raise ValueError("header flags 0x%X set a RESERVED bit (only "
                         "HALF_HIGH = 1, CLK_INV = 2 and SYMGEN = 4 exist)" % int(flags))
    return _pack(HDR_FIELDS,
                 (pin, clkpin, mode, t, flags, dsched, dtol, base_word(base), order),
                 HDR_BYTES)


def base_word(base) -> int:
    """`base` (a BYTE address, as every builder writes it) -> the header's word
    index. ⛔ Refused unless it is word-aligned inside the action region: v2's
    words sit at ACT_BASE + ACT_BYTES * w, nowhere else."""
    b = int(base)
    if b < ACT_BASE or (b - ACT_BASE) % ACT_BYTES:
        raise ValueError("base %d is not a word address (ACT_BASE %d + %d*w)"
                         % (b, ACT_BASE, ACT_BYTES))
    return (b - ACT_BASE) // ACT_BYTES


def join_image(headers, prog) -> bytes:
    """THE ONE ASSEMBLER of an image's bytes: the five headers, the MAGIC, the
    action words. Every builder goes through here, so no image can omit the
    magic or misplace word 0."""
    h = b"".join(headers)
    if len(h) != HDR_REGION:
        raise ValueError("headers are %d bytes, want %d" % (len(h), HDR_REGION))
    return h + MAGIC + b"".join(prog)


def bitrev8(b: int) -> int:
    """Reverse the bits of a byte.

    ⭐ SHARED, because the host needs the same function the RTL implements: a
    test that wants 0xA0 on an MSB-first wire has to know what to push, and a
    second private copy of a bit reversal is the kind of thing that disagrees
    in one place only.
    """
    return int("{:08b}".format(int(b) & 0xFF)[::-1], 2)


def act(op, pin, level, delay, count=0, q=0, pinb=0, mod=0) -> bytes:
    """`q` names the TX QUEUE this action draws its payload from; `pinb` and
    `mod` are v2's second pin and modifier bits (0 for every v1 action).

    ⛔ A RESERVED opcode (8..31) is refused here until its primitive is built
    -- reserving is not decoding (Wilson, step 2).
    """
    if int(op) not in BUILT_OPS:
        raise ValueError("opcode %d is RESERVED (%s), not built"
                         % (int(op), RESERVED_OPCODES.get(int(op), ("unassigned",))[0]))
    return _pack(ACT_FIELDS, (op, pin, level, delay, count, q, pinb, mod), ACT_BYTES)


# ---- the symbol generator's two words (Wilson 11-17) --------------------------
#: slot codes, per pin per slot (3 bits): the spare codes 5-7 are in (Wilson 11-19)
SG_LOW, SG_HIGH, SG_D, SG_ND, SG_HOLD, SG_TOG, SG_TOG_D, SG_TOG_ND = range(8)
SG_KMAX, SG_LEN_W, SG_CODE_W, SG_LAT_W = 4, 6, 3, 8
#: SYMDEF's word: the opcode, the 25-bit payload, `mod` (which config word)
SYMDEF_FIELDS = (("op", OP_W), ("payload", ACT_W - OP_W - MOD_W), ("mod", MOD_W))


def act_post(flag, delay) -> bytes:
    """POST: one more count on event flag `flag` (0..7), at this word's writeback;
    `delay` is the word's own (an ordinary word otherwise)."""
    if not 0 <= int(flag) < N_FLAGS:
        raise ValueError("POST flag %d: 0..%d" % (int(flag), N_FLAGS - 1))
    return act(OP_FLAG_SET, 0, 0, delay, pinb=int(flag))


def act_wait(flag, delay) -> bytes:
    """WAIT: the lane is not eligible until flag `flag` (0..7) has a count, and
    consumes one when picked -- an ENABLE, not a timeout: no fall-through."""
    if not 0 <= int(flag) < N_FLAGS:
        raise ValueError("WAIT flag %d: 0..%d" % (int(flag), N_FLAGS - 1))
    return act(OP_FLAG_WAIT, 0, 0, delay, pinb=int(flag))


def act_observe(flag, delay) -> bytes:
    """OBSERVE: flag `flag` (0..7)'s available count into the lane's RX register, in
    the order CMP_BRANCH compares (`act_cmp_branch(count, ...)` matches); no consume."""
    if not 0 <= int(flag) < N_FLAGS:
        raise ValueError("OBSERVE flag %d: 0..%d" % (int(flag), N_FLAGS - 1))
    return act(OP_OBSERVE, 0, 0, delay, pinb=int(flag))


def act_win(lo, prescale, delay, pin=0, level=0) -> bytes:
    # PLACEMENT (agent 2 / Wilson 12-01): WIN, then A's LEVEL, then the windowed ARM covers the
    # whole blind interval from A to the arming; WIN directly before the ARM leaves [A, WIN] (about
    # D* + L) unseen. pe_isa accepts both: at most one LEVEL between WIN and its windowed ARM.
    """WIN: open the lane's window at this word's writeback. `lo` (0..1023) is in ticks of
    `prescale` cycles (1, 16, 256 or 4096); `delay` is this word's own release delay, i.e. the
    time to the windowed ARM that must follow it. lo rides in {count, q, pinb} (bits 11:2).
    `pin` / `level` name B -- the windowed ARM's pin and its edge's target level (1 rise,
    0 fall): WIN snapshots B there, and the ARM's writeback fires EARLY if B has moved to the
    target since (the BLIND INTERVAL, Wilson 12-01 -- an edge between WIN's writeback and the ARM
    being armed, ~delay + 3 cycles, is not seen as an edge). A B that toggles out and back
    inside the blind interval is invisible; a B that merely rests at the target does not fire."""
    lo, delay = int(lo), int(delay)
    if not 0 <= lo < (1 << WIN_W):
        raise ValueError("WIN lo %d: 0..%d ticks" % (lo, (1 << WIN_W) - 1))
    if prescale not in WIN_PRESCALE:
        raise ValueError("WIN prescale %r: one of %s" % (prescale, WIN_PRESCALE))
    return act(OP_WIN, int(pin), int(level), delay, count=lo >> (BQW + PINB_W),
               q=(lo >> PINB_W) & ((1 << BQW) - 1), pinb=lo & ((1 << PINB_W) - 1),
               mod=WIN_PRESCALE.index(prescale))


def win_lo(x):
    """A WIN word's lo (ticks), from its unpacked fields."""
    return (x["count"] << (BQW + PINB_W)) | (x["q"] << PINB_W) | x["pinb"]


# ---- the CRC unit's words (opcode 15, Nathan 12-06; see OP_CRC) -----------------------------
#: the payload: 15 bits {pin, level, count, q, pinb}, MSB first (the RTL's `crc_payload`)
CRC_PAYLOAD_W = PINW + 1 + CNT_W + BQW + PINB_W


def _crc_word(sub, payload, delay) -> bytes:
    p = int(payload)
    if not 0 <= p < (1 << CRC_PAYLOAD_W):
        raise ValueError("CRC payload 0x%X wider than %d bits" % (p, CRC_PAYLOAD_W))
    return act(OP_CRC, p >> (1 + CNT_W + BQW + PINB_W), (p >> (CNT_W + BQW + PINB_W)) & 1,
               int(delay), count=(p >> (BQW + PINB_W)) & ((1 << CNT_W) - 1),
               q=(p >> PINB_W) & ((1 << BQW) - 1), pinb=p & ((1 << PINB_W) - 1), mod=int(sub))


def crc_payload(x):
    """a CRC word's 15-bit payload, from its unpacked fields"""
    return ((((((x["pin"] << 1) | x["level"]) << CNT_W | x["count"]) << BQW | x["q"])
             << PINB_W) | x["pinb"])


def act_crc_poly_lo(poly, delay) -> bytes:
    """CRC POLY_LO: poly[14:0] into the unit's polynomial register."""
    return _crc_word(CRC_POLY_LO, int(poly) & 0x7FFF, delay)


def act_crc_poly_hi(poly, delay) -> bytes:
    """CRC POLY_HI: poly[29:15] into the unit's polynomial register."""
    return _crc_word(CRC_POLY_HI, (int(poly) >> 15) & 0x7FFF, delay)


def act_crc_start(poly, width, reflected, init_ones, xorout, delay) -> bytes:
    """CRC START: poly[31:30], the width (8 / 16 / 32), the direction (reflected =
    right-shift, the reflected polynomial; else MSB-first, the normal one), the initial value
    (all ones or zeros) and the output inversion. Binds the unit to THIS word's lane, loads the
    initial value and turns accumulation on. Fields: pinb[1:0] poly[31:30], pinb[3:2] width,
    count[0] reflected, count[1] init ones, count[2] xorout; pin, level, q, count[3] zero."""
    if width not in CRC_WIDTHS:
        raise ValueError("CRC width %r: one of 8, 16, 32" % (width,))
    if int(poly) >> width:
        raise ValueError("CRC poly 0x%X wider than %d bits" % (int(poly), width))
    return act(OP_CRC, 0, 0, int(delay),
               count=int(bool(reflected)) | (int(bool(init_ones)) << 1) | (int(bool(xorout)) << 2),
               q=0, pinb=((int(poly) >> 30) & 3) | (CRC_WIDTHS[width] << 2), mod=CRC_START)


def act_crc_ctrl(sub, delay, count=0) -> bytes:
    """CRC CTRL: sub-command `sub` in pin[1:0] -- CRC_PAUSE / CRC_RESUME accumulation, CRC_EMIT
    the next `count` transmitted bytes from the CRC, CRC_CHECK the next `count` received ones."""
    if sub not in (CRC_PAUSE, CRC_RESUME, CRC_EMIT, CRC_CHECK):
        raise ValueError("CRC CTRL sub-command %r" % (sub,))
    if not 0 <= int(count) < (1 << CNT_W):
        raise ValueError("CRC CTRL count %r" % (count,))
    return act(OP_CRC, int(sub), 0, int(delay), count=int(count), mod=CRC_CTRL)


def act_crc_config(poly, width, reflected, init_ones, xorout, delay) -> list:
    """the three words that configure and START the unit (POLY_LO, POLY_HI, START)"""
    return [act_crc_poly_lo(poly, delay), act_crc_poly_hi(poly, delay),
            act_crc_start(poly, width, reflected, init_ones, xorout, delay)]


def _crc_byte_time(x, h):
    """the fewest cycles one byte of this owner-lane word takes, or None if it carries no byte"""
    op = x["op"]
    if op == OP_SER:
        return x["delay"]
    if op == OP_SHIFTI:
        return 8 * (x["delay"] & 0xFF)
    if op in (OP_SHIFT, OP_SHIFTIN):
        return 8 * x["delay"]
    return None


def crc_problems(img):
    """[problem]: the CRC unit's refusals (docs/CRC_DESIGN.md). The RTL raises config_err on
    a CTRL from a lane that does not own the unit; the rest are the contract the RTL assumes:
      * ONE owner (every START on one lane), every CRC word on it, a START before any CTRL;
      * the must-be-zero fields (START: pin, level, q, count[3]; CTRL: pin[3:2], level, q,
        pinb; PAUSE / RESUME: count), a width code of 3, a polynomial wider than the width
        or zero, an EMIT / CHECK count of 0 or past the width's bytes;
      * the owner is not the USB lane with a USB receive / buffer send, nor CAN_LANE with a
        CAN-mode receive (VPIN 13 is theirs there, and their bytes are not the unit's);
      * the owner's byte words fold WHOLE BYTES: SHIFT / SHIFTIN self-timed or clocked, 8
        bits (SHIFT / SER count 7, SHIFTIN count 8) -- WHEREVER ACCUMULATION MAY BE ON
        (`crc_acc_may_on`, a dataflow over `lane_reach`: agent 1's ruling 12-06). A non-byte
        word (an I2C ACK slot) is allowed only where every path to it has a CTRL PAUSE in
        effect: the RTL folds a byte event only while accumulation is on (`crc_fold =
        crc_acc & ...`), measured by test/run_smbus.py; DRIVE_SAMPLE is refused there;
      * THE BYTE-SPACING CONTRACT (CRC_MIN_SPACING): a byte word's byte time >= 11 cycles,
        and from a SHIFTIN's push (its last bit) to the next TX byte's load >= 11."""
    lp = lane_programs(img)
    has = {ln: [x for x in acts if x["op"] == OP_CRC] for ln, (_h, acts) in lp.items()}
    reach = lane_reach(img)
    if not any(has.values()):
        return []
    probs = []
    owners = sorted(ln for ln, ws in has.items() if any(x["mod"] == CRC_START for x in ws))
    if len(owners) != 1:
        probs.append("CRC: START on lanes %s -- the unit has ONE owner, bound by its START"
                     % owners)
    owner = owners[0] if owners else None
    for ln, ws in sorted(has.items()):
        if ws and ln != owner:
            probs.append("lane %d: CRC words on a lane that does not own the unit (owner %s)"
                         % (ln, owner))
    if owner is None:
        return probs
    h, acts = lp[owner]
    if owner == USB_LANE and any(is_usb_rx(x) or (x["op"] == OP_SHIFT and x["q"] == USB_BUF_Q
                                                 and x["mod"] & MOD_SELF_TIMED) for x in acts):
        probs.append("lane %d: the CRC owner is the USB lane in USB mode -- its CRC_OK and its "
                     "bytes belong to the USB receive" % owner)
    if owner == CAN_LANE and any(x["op"] == OP_SHIFTIN and x["level"] and x["mod"] & MOD_PAIR
                                 and x["mod"] & MOD_SELF_TIMED for x in acts):
        probs.append("lane %d: the CRC owner is CAN_LANE in CAN mode -- its CRC_OK is CRC15's"
                     % owner)
    clocked = h["clkpin"] < N_PINS and h["clkpin"] != h["pin"]
    poly, width, started = 0, None, False
    last_rx = None                     # cycles since the last SHIFTIN's push, or None
    for i, x in enumerate(acts):
        w = h["base_word"] + i
        op = x["op"]
        if op == OP_CRC:
            m = x["mod"]
            if m == CRC_POLY_LO:
                poly = (poly & ~0x7FFF) | crc_payload(x)
            elif m == CRC_POLY_HI:
                poly = (poly & ~(0x7FFF << 15)) | (crc_payload(x) << 15)
            elif m == CRC_START:
                poly = (poly & 0x3FFFFFFF) | ((x["pinb"] & 3) << 30)
                wc = x["pinb"] >> 2
                if x["pin"] or x["level"] or x["q"] or x["count"] & 8:
                    probs.append("word %d: CRC START sets a must-be-zero field (pin, level, q, "
                                 "count[3])" % w)
                if wc not in CRC_WIDTHS.values():
                    probs.append("word %d: CRC START width code %d (0: 8, 1: 16, 2: 32)" % (w, wc))
                    width = 32
                else:
                    width = {v: k for k, v in CRC_WIDTHS.items()}[wc]
                if poly == 0 or poly >> width:
                    probs.append("word %d: CRC START polynomial 0x%X is zero or wider than %d "
                                 "bits" % (w, poly, width))
                started = True
            else:
                sub = x["pin"] & 3
                if x["pin"] >> 2 or x["level"] or x["q"] or x["pinb"]:
                    probs.append("word %d: CRC CTRL sets a must-be-zero field (pin[3:2], level, "
                                 "q, pinb)" % w)
                if not started:
                    probs.append("word %d: CRC CTRL before the lane's START" % w)
                elif sub in (CRC_EMIT, CRC_CHECK):
                    if not 1 <= x["count"] <= width // 8:
                        probs.append("word %d: CRC %s count %d -- 1..%d for a %d-bit CRC"
                                     % (w, "EMIT" if sub == CRC_EMIT else "CHECK", x["count"],
                                        width // 8, width))
                elif x["count"]:
                    probs.append("word %d: CRC PAUSE / RESUME with a nonzero count" % w)
        if op == OP_DRIVE_SAMPLE:
            probs.append("word %d: DRIVE_SAMPLE on the CRC owner lane -- the unit does not see "
                         "its bytes" % w)
        bt = _crc_byte_time(x, h)
        if bt is not None:
            if bt < CRC_MIN_SPACING:
                probs.append("word %d: byte time %d cycles on the CRC owner lane -- the unit "
                             "needs >= %d between bytes" % (w, bt, CRC_MIN_SPACING))
            if op != OP_SHIFTIN and last_rx is not None and last_rx < CRC_MIN_SPACING:
                probs.append("word %d: a TX byte %d cycles after the last received byte's push "
                             "-- the unit needs >= %d" % (w, last_rx, CRC_MIN_SPACING))
            last_rx = x["delay"] if op == OP_SHIFTIN else None
        elif last_rx is not None:
            last_rx += dispatch_delay(x, h)
    # the whole-byte rule, over EVERY reachable word, where accumulation may be on
    rh, rwords = reach[owner]
    may_on = crc_acc_may_on(rh, rwords)
    for off, x in rwords:
        op = x["op"]
        if op not in (OP_SHIFT, OP_SHIFTIN, OP_SER) or not may_on.get(off):
            continue
        w = rh["base_word"] + off
        if op in (OP_SHIFT, OP_SHIFTIN):
            ck = clocked and x["level"] == 1
            if not ck and not x["mod"] & MOD_SELF_TIMED:
                probs.append("word %d: a single-bit %s on the CRC owner lane where accumulation "
                             "may be on -- the unit folds whole bytes (self-timed or clocked), "
                             "or PAUSE it on every path first" % (w, "SHIFT" if op == OP_SHIFT
                                                                   else "SHIFTIN"))
        want = 8 if op == OP_SHIFTIN else 7
        if x["count"] != want:
            probs.append("word %d: a byte word on the CRC owner lane must carry 8 bits where "
                         "accumulation may be on (count %d, want %d) -- or PAUSE it on every "
                         "path first" % (w, x["count"], want))
    return probs


def crc_acc_may_on(h, rwords):
    """{offset: True if accumulation MAY be on when that word executes}, a forward dataflow
    over the lane's reachable words (`lane_reach`: next word, branch / LOOP targets, an FT
    ARM's PC+2, a looping REARM back to the base). Accumulation is off at reset; START and
    CTRL RESUME turn it on, CTRL PAUSE off; every other word passes it through; at a join it
    is on if it may be on along ANY predecessor (agent 1's ruling, 12-06)."""
    base = h["base_word"]
    words = dict(rwords)

    def succ(off, x):
        op = x["op"]
        if op == OP_REARM:
            return [0] if x["level"] else [off]          # looping -> base; chaining parks
        out = [off + 1]
        if op == OP_ARM and x["mod"] & ARM_MOD_FT:
            out.append(off + 2)
        if op in BRANCH_OPS:
            out.append(branch_target(x) - base)
        return [o for o in out if o in words]

    def after(x, on):
        if x["op"] == OP_CRC:
            if x["mod"] == CRC_START:
                return True
            if x["mod"] == CRC_CTRL:
                sub = x["pin"] & 3
                if sub == CRC_RESUME:
                    return True
                if sub == CRC_PAUSE:
                    return False
        return on

    may = {off: False for off in words}
    changed = True
    while changed:
        changed = False
        for off in sorted(words):
            out = after(words[off], may[off])
            for s2 in succ(off, words[off]):
                if out and not may[s2]:
                    may[s2] = True
                    changed = True
    return may


def act_drive_sample(pin, pinb, delay, level=0, tx=False, nbits=8, q=0) -> bytes:
    """DRIVE_SAMPLE: drive `pin` (`level`, or the TX register's next bit when `tx`)
    and sample `pinb` into RX at the drive instant; the byte pushes after `nbits`."""
    if not 1 <= int(nbits) <= 8:
        raise ValueError("nbits %r outside 1..8" % (nbits,))
    if tx and level:
        raise ValueError("DRIVE_SAMPLE from the TX register reads no level")
    return act(OP_DRIVE_SAMPLE, pin, level, delay, count=int(nbits) - 1,
               q=q if tx else 0, pinb=pinb, mod=MOD_DS_TX if tx else 0)


def drive_sample_problems(img):
    """[problem]: DRIVE_SAMPLE's refusals (Wilson 11-20), each the RTL's `ds_refuse`:
    pin or pinb not a real pin, pin == pinb, or a CLOCKED lane -- a real clock pin
    distinct from the lane's own pin (`flag_problems`' `clocked`; an unclocked
    open-drain lane names its own pin) -- clocked lanes keep SHIFT / SHIFTIN. And
    (compiler only, Wilson 11-20) pinb on an output-only `uo_out` pin (>= N_UIO)."""
    probs = []
    for ln, (h, acts) in sorted(lane_reach(img).items()):
        for i, x in acts:
            if x["op"] != OP_DRIVE_SAMPLE:
                continue
            if x["pin"] >= N_PINS or x["pinb"] >= N_PINS:
                probs.append("lane %d word %d: DRIVE_SAMPLE pin %d / pinb %d -- both must "
                             "be real pins" % (ln, i, x["pin"], x["pinb"]))
            elif x["pin"] == x["pinb"]:
                probs.append("lane %d word %d: DRIVE_SAMPLE drives and samples the same "
                             "pin %d" % (ln, i, x["pin"]))
            elif x["pinb"] >= N_UIO:
                # Wilson 11-20: a `uo_out` pin (8-11) has no input -- it always samples 0
                probs.append("lane %d word %d: DRIVE_SAMPLE samples pinb %d, an output-only "
                             "uo_out pin (no input; it always reads 0)" % (ln, i, x["pinb"]))
            if h["clkpin"] < N_PINS and h["clkpin"] != h["pin"]:
                probs.append("lane %d word %d: DRIVE_SAMPLE on a clocked lane (clock pin "
                             "%d) -- refused in the first cut; use SHIFT / SHIFTIN"
                             % (ln, i, h["clkpin"]))
    return probs


def observe_rx_problems(img):
    """[problem]: RX LIVENESS for OBSERVE (Wilson 11-19). OBSERVE overwrites the lane's
    RX register, so it is refused (naming the instructions) where RX holds a value the
    program still reads:
      * a receive IN PROGRESS (a partial byte): the next receive continues it;
      * a received byte not yet read, followed (through the OBSERVE) by a CMP_BRANCH
        on RX -- the CMP that would have read that byte reads the count instead.
    Conservative by construction: a program that means the CMP for the count puts
    the OBSERVE before the receive, or reads the received byte first."""
    out = []
    nwords = (STORE_BYTES - ACT_BASE) // ACT_BYTES
    for ln in range(N_LANES):
        h = read_header(img, ln)
        b0 = (h["base"] - ACT_BASE) // ACT_BYTES
        seen, said = set(), set()
        todo = [(b0, None, None, None)]          # (word, bits mod 8, unread rx word, obs word)
        while todo:
            w, st, rxw, obw = todo.pop()
            if (w, st, rxw, obw) in seen or not 0 <= w < nwords:
                continue
            seen.add((w, st, rxw, obw))
            a = ACT_BASE + w * ACT_BYTES
            x = _unpack(ACT_FIELDS, img[a:a + ACT_BYTES], ACT_BYTES)
            n = _rx_bits(h, x)
            if x["op"] == OP_OBSERVE:
                if st is not None and st % 8 and ("p", w) not in said:
                    said.add(("p", w))
                    out.append("lane %d word %d: OBSERVE during a receive (%d bit(s) of a byte "
                               "in RX) -- it would clobber the byte being received"
                               % (ln, w, st % 8))
                nst, rxw2, obw2 = 0, rxw, w
            elif x["op"] == OP_CMP_BRANCH and not x["q"] >> 1:
                if rxw is not None and obw is not None and ("c", rxw, obw, w) not in said:
                    said.add(("c", rxw, obw, w))
                    out.append("lane %d: OBSERVE at word %d overwrites the byte received at "
                               "word %d before CMP_BRANCH at word %d reads it (RX liveness)"
                               % (ln, obw, rxw, w))
                nst, rxw2, obw2 = st, None, None
            elif n:
                nst = 0 if n >= 8 else ((0 if st is None else st) + n) % 8
                rxw2, obw2 = (w if nst == 0 else rxw), None
            else:
                nst, rxw2, obw2 = st, rxw, obw
            if x["op"] == OP_REARM:
                if x["level"]:
                    todo.append((b0, nst, rxw2, obw2))
                continue
            todo.append((w + 1, nst, rxw2, obw2))
            if x["op"] == OP_ARM and x["mod"] & ARM_MOD_FT:    # RTL-8 (12-03): the FT edge path, PC+2
                todo.append((w + 2, nst, rxw2, obw2))
            if x["op"] in BRANCH_OPS:
                todo.append((branch_target(x), nst, rxw2, obw2))
    return out


def flag_word_problems(img):
    """[problem]: an event-flag word with pinb[3] set -- the index is pinb[2:0]
    (8 flags); pinb[3] is reserved and must be 0."""
    out = []
    for ln, (_h, acts) in sorted(lane_reach(img).items()):
        for i, x in acts:
            if x["op"] in FLAG_OPS + (OP_OBSERVE,) and x["pinb"] >= N_FLAGS:
                out.append("lane %d word %d: %s flag index pinb = %d -- pinb[3] must be 0 "
                           "(8 flags)" % (ln, i, {OP_FLAG_SET: "POST", OP_FLAG_WAIT: "WAIT",
                                                  OP_OBSERVE: "OBSERVE"}[x["op"]], x["pinb"]))
    return out


#: the lag bound (Wilson 11-19, the 11-09 semantics): the counts are mod 8 with no
#: saturation, so the compiler must PROVE posted - consumed <= FLAG_LAG_MAX on every
#: flag at every instant, and refuses an image where it cannot (`flag_lag_problems`).
FLAG_LAG_MAX = 7
#: must-fire switch (run_flags): the positive-cycle check off -- a POST inside a loop
#: then reads as a finite count, and the free-running poster is accepted
LAG_NO_CYCLE_MUT = False


def _lane_cfg(img, ln):
    """{word: (action, [successors])}: every word reachable from lane `ln`'s base
    (absolute word indices). Over-approximates control flow: a branch, a LOOP and a
    FALLTHROUGH ARM take both ways; a looping REARM returns to the base, a chaining
    REARM repeats itself (it posts nothing)."""
    h = read_header(img, ln)
    base = (h["base"] - ACT_BASE) // ACT_BYTES
    nwords = (STORE_BYTES - ACT_BASE) // ACT_BYTES
    g, todo = {}, [base]
    while todo:
        w = todo.pop()
        a = ACT_BASE + w * ACT_BYTES
        if w in g or not 0 <= w < nwords or a + ACT_BYTES > len(img):
            continue
        x = _unpack(ACT_FIELDS, img[a:a + ACT_BYTES], ACT_BYTES)
        if x["op"] == OP_REARM:
            succ = [base] if x["level"] else [w]
        else:
            succ = [w + 1]
            if x["op"] == OP_ARM and x["mod"] & ARM_MOD_FT:
                succ.append(w + 2)
            if x["op"] in BRANCH_OPS:
                succ.append(branch_target(x))
        g[w] = (x, succ)
        todo.extend(succ)
    for w in g:
        g[w] = (g[w][0], [v for v in g[w][1] if v in g])
    return base, g


def _max_prefix(base, g, weight):
    """the largest sum of `weight(word)` over any executed prefix of the lane (the
    empty prefix counts: >= 0), or None when a positive-weight cycle is reachable
    (the count has no bound). Longest path by Bellman-Ford from the base."""
    if not g:
        return 0
    dist = {base: weight(g[base][0])}
    for it in range(len(g) + 1):
        changed = False
        for u in list(dist):
            for v in g[u][1]:
                d = dist[u] + weight(g[v][0])
                if d > dist.get(v, -10 ** 9):
                    dist[v] = d
                    changed = True
        if not changed:
            break
        if it == len(g) and not LAG_NO_CYCLE_MUT:
            return None                          # still growing: a positive cycle
    return max(0, max(dist.values()))


def flag_lag_bound(img, f):
    """-> (bound or None, how): the best proved bound on posted(f) - consumed(f).
    Sound at every instant: each lane's executed words are a path prefix of its CFG
    (POST counts at its writeback, WAIT consumes at its pick, one word after another),
    and consumed(x) <= posted(x) for every flag.
      R1  posted(f) <= the sum over posting lanes of their most POSTs(f) on a prefix;
      R2  one posting lane P, an ack flag g posted by ONE lane W, weights a, b >= 1:
          a*posted(f) <= b*consumedP(g) + k1,  k1 = max prefix of P (+a POST f, -b WAIT g);
          b*posted(g) <= a*consumedW(f) + k2,  k2 = max prefix of W (+b POST g, -a WAIT f);
          consumedP(g) <= posted(g) and consumedW(f) <= consumed(f), so
          a*(posted(f) - consumed(f)) <= k1 + k2: the lag <= (k1 + k2) // a.
          g = f (P consumes its own flag, a = b): the lag <= k1 // a."""
    cfgs = {ln: _lane_cfg(img, ln) for ln in range(N_LANES)}

    def has(ln, op, fl):
        return any(x["op"] == op and x["pinb"] == fl for x, _s in cfgs[ln][1].values())

    def wt(pairs):
        """weight of a word: the sum of w over (op, flag, w) it matches"""
        return lambda x: sum(w for op, fl, w in pairs if x["op"] == op and x["pinb"] == fl)

    posters = [ln for ln in range(N_LANES) if has(ln, OP_FLAG_SET, f)]
    if not posters:
        return 0, "never posted"
    best, how = None, ""
    tot = 0
    for ln in posters:
        k = _max_prefix(*cfgs[ln], wt([(OP_FLAG_SET, f, 1)]))
        tot = None if (k is None or tot is None) else tot + k
    if tot is not None:
        best, how = tot, "R1: at most %d POSTs in all" % tot
    if len(posters) == 1:
        P = posters[0]
        wts = range(1, FLAG_LAG_MAX + 2)
        for gf in range(N_FLAGS):
            if gf == f:
                for a in wts:
                    k1 = _max_prefix(*cfgs[P], wt([(OP_FLAG_SET, f, a), (OP_FLAG_WAIT, f, -a)]))
                    if k1 is not None and (best is None or k1 // a < best):
                        best, how = k1 // a, "R2: lane %d consumes its own flag, k1 = %d" % (P, k1)
                continue
            gposters = [ln for ln in range(N_LANES) if has(ln, OP_FLAG_SET, gf)]
            if len(gposters) != 1 or not has(P, OP_FLAG_WAIT, gf):
                continue
            W = gposters[0]
            for a in wts:
                for b in wts:
                    k1 = _max_prefix(*cfgs[P], wt([(OP_FLAG_SET, f, a), (OP_FLAG_WAIT, gf, -b)]))
                    if k1 is None:
                        continue
                    k2 = _max_prefix(*cfgs[W], wt([(OP_FLAG_SET, gf, b), (OP_FLAG_WAIT, f, -a)]))
                    if k2 is None:
                        continue
                    bd = (k1 + k2) // a
                    if best is None or bd < best:
                        best, how = bd, ("R2: lane %d acks through flag %d (lane %d), a %d b %d, "
                                         "k1 %d + k2 %d" % (P, gf, W, a, b, k1, k2))
    return best, how


def flag_lag_problems(img):
    """[problem]: a flag whose lag (posted - consumed) the compiler cannot prove
    <= FLAG_LAG_MAX: the mod-8 counts would wrap and a WAIT would block on a full
    flag (Wilson 11-19: no saturation; the compiler refuses what it cannot prove)."""
    out = []
    for f in range(N_FLAGS):
        b, how = flag_lag_bound(img, f)
        if b is None:
            out.append("flag %d: no bound on posted - consumed (a POST in a loop with no "
                       "acknowledgement the analysis can use) -- the mod-8 count could "
                       "wrap" % f)
        elif b > FLAG_LAG_MAX:
            out.append("flag %d: posted - consumed can reach %d (%s) -- over %d, the mod-8 "
                       "count would wrap" % (f, b, how, FLAG_LAG_MAX))
    return out


def act_ser(pin_a, pin_b, nbits, byte_time, q=0) -> bytes:
    """SER: hand the generator one byte from TX queue `q`; `nbits` bits of it go
    out (1..8); `byte_time` is the word's delay, the lane's own cadence (the
    compiler's seam bound: B >= 2J + 2). `pin_b` = PIN_NONE for a single pin."""
    if not 1 <= int(nbits) <= 8:
        raise ValueError("SER nbits %d: 1..8" % int(nbits))
    return act(OP_SER, pin_a, 0, byte_time, count=int(nbits) - 1, q=q, pinb=pin_b)


def act_symdef(lens, code_a, code_b, idle_a=0, idle_b=0, lat=1) -> list:
    """SYMDEF: the generator's config as its THREE words (mod 0, 1, 2).
    `lens`: K = 1..4 slot lengths, 1..63 cycles; `code_a` / `code_b`: K codes
    (SG_*); `lat`: the start latency, cycles (>= 1; the compiler sets J + 1)."""
    k = len(lens)
    if not 1 <= k <= SG_KMAX or len(code_a) != k or len(code_b) != k:
        raise ValueError("SYMDEF: K = %d slots with %d / %d codes (K 1..%d, one code "
                         "per slot per pin)" % (k, len(code_a), len(code_b), SG_KMAX))
    if not all(1 <= int(n) < (1 << SG_LEN_W) for n in lens):
        raise ValueError("SYMDEF slot lengths %s: 1..%d" % (list(lens), (1 << SG_LEN_W) - 1))
    if not all(0 <= int(c) < (1 << SG_CODE_W) for c in list(code_a) + list(code_b)):
        raise ValueError("SYMDEF codes: 0..%d" % ((1 << SG_CODE_W) - 1))
    if not 1 <= int(lat) < (1 << SG_LAT_W):
        raise ValueError("SYMDEF LAT %d: 1..%d" % (int(lat), (1 << SG_LAT_W) - 1))
    pad = SG_KMAX - k                       # unused slots: length 1, code HOLD (never reached)
    lens = list(lens) + [1] * pad
    code_a = list(code_a) + [SG_HOLD] * pad
    code_b = list(code_b) + [SG_HOLD] * pad
    w0 = (k - 1) | (int(idle_a) << 2) | (int(idle_b) << 3) | (int(lat) << 4)
    w1 = sum(int(n) << (SG_LEN_W * j) for j, n in enumerate(lens))
    w2 = (sum(int(c) << (SG_CODE_W * j) for j, c in enumerate(code_a))
          | sum(int(c) << (SG_CODE_W * (SG_KMAX + j)) for j, c in enumerate(code_b)))
    return [_pack(SYMDEF_FIELDS, (OP_SYMDEF, w, idx), ACT_BYTES)
            for idx, w in enumerate((w0, w1, w2))]


# ---------------------------------------------------------------------------
# THE SELF-CLOCKED SHIFTS -- named constructors, because the field is overloaded
# ---------------------------------------------------------------------------
# ⛔⛔ `level = 1` ON A SHIFT OR SHIFTIN WHOSE LANE HAS A REAL CLOCK PIN MEANS
# "SELF-CLOCKED": the action drives BOTH clock phases itself and carries a whole
# byte, instead of one bit per action. 20 actions per I2C wire byte become 2.
#
# WHY AN OVERLOADED FIELD AT ALL -- there was nothing else. Measured: ACT_FIELDS
# is 24 of 24 bits, HDR_FIELDS is 48 of 48, and all 8 opcodes are used. And
# `level` is the RIGHT field to overload rather than merely the available one:
# on a self-clocked shift "the clock level to write this dispatch" is vacuous,
# because the action writes both levels.
#
# ⛔ THE UART CASE IS DEFINED AND UNCHANGED: with NO real clock pin
# (`clkpin = PIN_NONE`), `level` keeps its exact old meaning. Self-clocking
# requires `clk_real` AND `level = 1`. A UART lane has no clock pin, so nothing
# a UART program can write is reinterpreted.
#
# ⚠ SUPPORTED PHASE ORDER, and the limitation stated rather than omitted: the
# self-clocked order is DATA WITH THE CLOCK LOW, THEN CLOCK HIGH -- data settles
# while the clock is low and is read on the rise. That is I2C, and SPI MODES 0
# AND 3, which covers both FRAM parts. SPI MODES 1 AND 2 change data on the
# RISING edge and need the reverse order: they are NOT expressible as a
# self-clocked shift and stay on the unclocked idiom (`level = 0` plus
# `OP_LEVEL` for the clock), which is untouched and still available.
#
# ⇒ These constructors exist so no caller has to write the bare `1`. `pe_asm`
#   refuses a raw `level = 1` SHIFT on a real-clock lane that did not come
#   through them, so the overload stays visible in the toolchain.
SELF_CLOCKED = 1        # the `level` value that means "self-clocked"


#: BRANCH_BIT's WAIT W: the branch is a TIMED action (Wilson 10-27, R2b). It
#: samples at its own release and its successor releases W later, so the
#: successor's refill -- which option A cannot start before the bit decides
#: it -- has the window every ordinary action has. W >= D* + B: the port's
#: throughput floor D* = N_LANES * L_REFILL plus the EDF blocking of the
#: other lanes at the dispatch spacing C (model/a2/gate_j_program.py).
#: ⛔ R2b measured the zero-time branch: ~4-5 stall cycles per branch at any
#: spacing, and ordinary actions on OTHER lanes pushed past A2's bound.
BR_L_REFILL, BR_C_SPACING = 4, 3
#: ⛔ 32 -> 33 (Nate 10-28, measured: rulings/p2b_wmin_sweep): with all five
#: lanes at W = 32 a branch successor stalled ONE cycle (at cold start); 33 is
#: the smallest W with 0 stalls on every variant. The +1 is J_WINNER_REG, the
#: winner-registration cycle: B = (k - 1) * C + 1 = 13 = A2's own r - C, so
#: W_MIN = D* + (r - C).
BR_J_WINNER_REG = 1
BR_W_MIN = N_LANES * BR_L_REFILL + (N_LANES - 1) * BR_C_SPACING + BR_J_WINNER_REG  # 33
BR_W_MAX = (1 << (CNT_W + PINB_W)) - 1                              # 255


def branch_wait(x):
    """W from an unpacked word: `count` is its high nibble, `pinb` its low."""
    return (x["count"] << PINB_W) | x["pinb"]


def dispatch_delay(x, hdr, half_phase=False):
    """⭐⭐ THE ONE PRICE OF A WORD (Wilson 11-22, closing the class): the cycles its
    writeback adds to the lane's timestamp -- the RTL's `wb_dly` (src/pe_engine.v,
    `a_dly_wb` / `a_dly_sg` / `wb_dly`). Every tool that prices a word calls this; the
    stamp, A2 and lane_cert each decided it on their own, and two of the three read
    SYMDEF's payload as a delay at different times. `x`: an unpacked word; `hdr`: its
    lane's header (read_header). The delay field is the delay EXCEPT:
      * SYMDEF: config payload -> the header period `t` (`a_dly_sg`);
      * a branch (BRANCH_OPS): its target -> the wait W (`a_dly_wb`, branch_wait);
      * SHIFTI: the immediate rides above the low 8 bits -> those 8 (`a_dly` for C_SHI);
      * `half_phase`: the HIGH phase of a HALF_HIGH lane's clocked action -> the delay
        halved (`a_dly >> 1`; the caller knows the phase, the word does not).
    SER, DRIVE_SAMPLE, POST, WAIT and OBSERVE carry their real delay in the field (WAIT's
    hold on a flag gates its readiness, not its delay)."""
    op = x["op"]
    sym = globals().get("OP_SYMDEF")
    if sym is not None and op == sym:
        return hdr["t"]
    if op in BRANCH_OPS:
        return branch_wait(x)
    d = x["delay"] & 0xFF if op == OP_SHIFTI else x["delay"]
    return d >> 1 if half_phase else d


def act_branch_bit(pin, level, target, wait) -> bytes:
    """BRANCH_BIT (opcode 8, primitive 1): sample `pin` (READBIT's sample) at
    the branch's writeback; if it equals `level`, continue at word `target`,
    else at the next word. TIMED: the successor releases `wait` (W) cycles
    after the branch, W in count:pinb (8 bits), BR_W_MIN <= W <= BR_W_MAX.
    The target is delay[6:0]; delay[9:7], q and mod are must-be-zero."""
    w = int(wait)
    if not BR_W_MIN <= w <= BR_W_MAX:
        raise ValueError("branch wait W = %d outside %d..%d (W >= D* + B)"
                         % (w, BR_W_MIN, BR_W_MAX))
    t = int(target)
    if not 0 <= t < (STORE_BYTES - ACT_BASE) // ACT_BYTES:
        raise ValueError("branch target word %d outside the store (0..%d)"
                         % (t, (STORE_BYTES - ACT_BASE) // ACT_BYTES - 1))
    return act(OP_BRANCH_BIT, pin, level, t,
               count=w >> PINB_W, pinb=w & ((1 << PINB_W) - 1))


def act_cmp_branch(byte, target, wait, mask=CMP_MASK_ALL, inv=False, pid=False) -> bytes:
    """CMP_BRANCH (opcode 9, primitive 2): at the branch's DRIVE, compare the
    lane's received byte -- in WIRE order, the RTL reverses an MSB-first lane's
    register (Nate 10-28) -- with `byte` under `mask` (CMP_MASK_*); taken on
    a match, or on a MISMATCH with `inv`. Target and wait W exactly as
    BRANCH_BIT's. The immediate is {pin, delay[9:7], level}; q[0] = inv,
    mod = the mask mode.
    q[1] = `pid` (bundle 6, Wilson 11-09): compare the USB lane's LATCHED PID
    (bits 8-15 of the current packet; 0x00 after a bad SYNC) instead of the
    received byte. USB lane only. A self-timed receive cannot branch between
    consecutive bits, so every decision on a packet is made after it ends."""
    b, t, w = int(byte), int(target), int(wait)
    if not 0 <= b <= 0xFF:
        raise ValueError("CMP byte %r outside 0..255" % (byte,))
    if not BR_W_MIN <= w <= BR_W_MAX:
        raise ValueError("branch wait W = %d outside %d..%d (W >= D* + B)"
                         % (w, BR_W_MIN, BR_W_MAX))
    nw = (STORE_BYTES - ACT_BASE) // ACT_BYTES
    if not 0 <= t < nw:
        raise ValueError("branch target word %d outside the store (0..%d)" % (t, nw - 1))
    if int(mask) not in CMP_MASKS:
        raise ValueError("CMP mask mode %r is not one of %s" % (mask, sorted(CMP_MASKS)))
    return act(OP_CMP_BRANCH, b >> 4, b & 1, t | (((b >> 1) & 7) << 7),
               count=w >> PINB_W, pinb=w & ((1 << PINB_W) - 1),
               q=(1 if inv else 0) | (2 if pid else 0), mod=int(mask))


def cmp_byte(x):
    """CMP_BRANCH's immediate from an unpacked word."""
    return (x["pin"] << 4) | (((x["delay"] >> 7) & 7) << 1) | x["level"]


def branch_target(x):
    """A branch op's target word: BRANCH_BIT uses the whole delay field
    (delay[9:7] must be zero, so >= 120 is the refusal), CMP_BRANCH delay[6:0]."""
    return x["delay"] if x["op"] == OP_BRANCH_BIT else x["delay"] & 0x7F


def act_loop(n, head, wait) -> bytes:
    """LOOP (opcode 10, primitive 2 bundle 2): the body [head .. this word]
    runs EXACTLY n times per entry (1..255), then falls through; the lane's
    counter is 0 again at the exit. head = delay[6:0] (BACKWARD), W =
    count:pinb, n = {pin, delay[9:7], level}; q and mod must be zero."""
    n, t, w = int(n), int(head), int(wait)
    if not 1 <= n <= 255:
        raise ValueError("LOOP count %r outside 1..255" % (n,))
    if not BR_W_MIN <= w <= BR_W_MAX:
        raise ValueError("branch wait W = %d outside %d..%d" % (w, BR_W_MIN, BR_W_MAX))
    return act(OP_LOOP, n >> 4, n & 1, t | (((n >> 1) & 7) << 7),
               count=w >> PINB_W, pinb=w & ((1 << PINB_W) - 1))


def loop_count(x):
    return cmp_byte(x)                       # the same {pin, delay[9:7], level}


#: ARM's `mod[0]` (v2 primitive 3 bundle 1): two-pin LEVEL mode
ARM_MOD_LEVEL2 = 1
#: ⭐ THE ARM/DISPATCHER BATCH (Wilson 11-14) -- three explicit modifiers:
#:   mod[1]   FALLTHROUGH: a timeout retires to PC+1, an edge goes to PC+2
#:   count[0] HALF: rebase to the edge + l_t/2 (the lane's period, its header t)
#:   count[1] QUAL: (USB lane) an edge fires only after an SE0 run >= USB_N_J
#:   count[2] WINDOWED (12-01, the window counter): the ARM is judged against the window the
#:            WIN word just before it opened; its delay is hi, in that window's ticks
#: q[1:0] and count[3] are RESERVED and refused. count[3] (Wilson 12-01, OD-5): refused so a
#: stray bit is caught, never ignored, and the bit stays clean for later. pe_asm writes 0 in
#: every field an ARM does not read (11-14), and the 12-01 scan found count[3] on no ARM word
#: of any tracked image (48 images, 180 ARM words) -- so the refusal regenerates nothing.
ARM_MOD_FT = 2
ARM_CNT_HALF, ARM_CNT_QUAL, ARM_CNT_WIN = 1, 2, 4
ARM_CNT_RESERVED = ARM_CNT_WIN     # was reserved; kept as a name for the old must-fire images
ARM_CNT_RESERVED3 = 8             # count[3]: reserved, refused (Wilson 12-01, OD-5)


def act_arm(pin, edge, timeout, half=False, qual=False, ft=False):
    """An EDGE ARM with the 11-14 modifiers: `half` (rebase to edge + l_t/2),
    `qual` (USB lane: only after an SE0 run >= USB_N_J), `ft` (timeout falls
    through to PC+1; the edge goes to PC+2)."""
    return act(OP_ARM, pin, edge, timeout,
               count=(ARM_CNT_HALF if half else 0) | (ARM_CNT_QUAL if qual else 0),
               mod=ARM_MOD_FT if ft else 0)


def act_arm2(pin, pinb, level, timeout, ft=False) -> bytes:
    """The TWO-PIN LEVEL ARM (primitive 3 bundle 1, Wilson 11-08): release when
    BOTH `pin` and `pinb` sit at `level` (0 = both low, USB's SE0; 1 = both
    high). A level, not an edge, so it fires at once if the condition already
    holds. `timeout` is ARM's (0 = none). Both pins must be `uio` inputs."""
    return act(OP_ARM, pin, level, timeout, pinb=pinb,
               mod=ARM_MOD_LEVEL2 | (ARM_MOD_FT if ft else 0))


def arm_problems(img):
    """[problem] for every ARM the chip would never fire usefully: `mod[1]`
    set (reserved); an EDGE ARM with `pinb` set (unread there); a two-pin
    LEVEL ARM naming a pin outside the `uio` input bank (`pin_in` ties the
    `uo_out` bank LOW, so a both-low ARM there would fire at once -- the chip
    guards it by never firing) or naming the same pin twice (one pin's level is
    an edge ARM's job)."""
    out = []
    nwords = (STORE_BYTES - ACT_BASE) // ACT_BYTES
    for w in range(nwords):
        a = ACT_BASE + w * ACT_BYTES
        if a + ACT_BYTES > len(img):
            break
        x = _unpack(ACT_FIELDS, img[a:a + ACT_BYTES], ACT_BYTES)
        if x["op"] == OP_WIN:
            # the windowed ARM is the NEXT word, or the one after A's LEVEL: WIN, A, ARM -- the
            # placement that opens the window and B's snapshot before A moves its pin, so the whole
            # blind interval from A to the arming is covered (agent 2 / Wilson 12-01)
            def _w(k):
                o = a + k * ACT_BYTES
                return (_unpack(ACT_FIELDS, img[o:o + ACT_BYTES], ACT_BYTES)
                        if o + ACT_BYTES <= len(img) else None)
            nxt = _w(1)
            if nxt is not None and nxt["op"] == OP_LEVEL:
                nxt = _w(2)
            if nxt is None or nxt["op"] != OP_ARM or not nxt["count"] & ARM_CNT_WIN:
                out.append("word %d: WIN not followed by a WINDOWED ARM -- a window "
                           "nothing judges" % w)
            elif (x["pin"], x["level"]) != (nxt["pin"], nxt["level"]):
                out.append("word %d: WIN names B as pin %d level %d, its windowed ARM waits on "
                           "pin %d level %d -- the blind-interval snapshot would watch the wrong "
                           "pin (Wilson 12-01)" % (w, x["pin"], x["level"], nxt["pin"], nxt["level"]))
            continue
        if x["op"] != OP_ARM:
            continue
        # the 11-14 modifiers (Wilson): each combination the chip cannot honour
        ft, half = x["mod"] & ARM_MOD_FT, x["count"] & ARM_CNT_HALF
        qual = x["count"] & ARM_CNT_QUAL
        if ft and x["delay"] == 0:
            out.append("word %d: ARM FALLTHROUGH with no timeout -- nothing to fall "
                       "through on" % w)
        # ⭐ POS-4 (Wilson 12-01, OD-12 route (b)): a HALF FALLTHROUGH ARM whose edge word
        # (PC+2) is a USB receive is judged with the lane by `arm_lane_problems`, which lifts
        # the refusal on the USB lane only (the ready-by-edge bound); every other HALF + FT
        # stays refused here
        pc2 = (_unpack(ACT_FIELDS, img[a + 2 * ACT_BYTES:a + 3 * ACT_BYTES], ACT_BYTES)
               if a + 3 * ACT_BYTES <= len(img) else None)
        if half and ft and not (pc2 is not None and is_usb_rx(pc2)):
            out.append("word %d: ARM HALF with FALLTHROUGH -- the edge path (PC+2) is "
                       "not prefetched, so a half-bit sample after it would be late "
                       "(Wilson 11-14 correction B)" % w)
        if x["q"]:
            out.append("word %d: ARM q = %d must be zero (reserved)" % (w, x["q"]))
        if x["count"] & ARM_CNT_RESERVED3:
            out.append("word %d: ARM count[3] must be zero (reserved, Wilson 12-01)" % w)
        if x["count"] & ARM_CNT_WIN:
            # the windowed ARM (12-01): its window is the WIN word just before it
            prev = (_unpack(ACT_FIELDS, img[a - ACT_BYTES:a], ACT_BYTES)
                    if w > 0 else None)
            if prev is not None and prev["op"] == OP_LEVEL and w > 1:      # WIN, A's LEVEL, ARM
                prev = _unpack(ACT_FIELDS, img[a - 2 * ACT_BYTES:a - ACT_BYTES], ACT_BYTES)
            if x["mod"] & ARM_MOD_LEVEL2:
                out.append("word %d: WINDOWED two-pin LEVEL ARM -- a level already true "
                           "would be EARLY at once" % w)
            if x["delay"] == 0:
                out.append("word %d: WINDOWED ARM with delay 0 -- the window needs hi" % w)
            if prev is None or prev["op"] != OP_WIN:
                out.append("word %d: WINDOWED ARM not preceded by a WIN word -- no window "
                           "to judge it against" % w)
            elif win_lo(prev) >= x["delay"]:
                out.append("word %d: WINDOWED ARM hi %d <= the WIN's lo %d -- an empty window"
                           % (w, x["delay"], win_lo(prev)))
        if (half or qual) and x["mod"] & ARM_MOD_LEVEL2:
            out.append("word %d: ARM HALF / QUAL are EDGE modifiers; a two-pin LEVEL "
                       "ARM cannot take them" % w)
        if not x["mod"] & ARM_MOD_LEVEL2:
            if x["pinb"]:
                out.append("word %d: edge ARM pinb = %d must be zero" % (w, x["pinb"]))
            continue
        for f in ("pin", "pinb"):
            if x[f] >= N_UIO:
                out.append("word %d: two-pin ARM %s = %d is not a uio input (0..%d) -- "
                           "the uo_out bank reads LOW, so the chip never fires it"
                           % (w, f, x[f], N_UIO - 1))
        if x["pin"] == x["pinb"]:
            out.append("word %d: two-pin ARM names pin %d twice -- one pin's level "
                       "is an edge ARM" % (w, x["pin"]))
    return out


# ---------------------------------------------------------------------------
# v2 primitive 3, bundle 2 (Wilson 11-08): the PAIR, SHIFTI, the SELF-TIMED BYTE
# ---------------------------------------------------------------------------
#: mod bits: [0] = drive / release `pinb` as the pair; [1] on SHIFT/SHIFTIN =
#: the self-timed byte; mod = 11 on LEVEL (level 0) = SE0, both pins low.
MOD_PAIR, MOD_SELF_TIMED = 1, 2
MOD_SE0 = 3


def act_level_pair(pin, pinb, level, delay) -> bytes:
    """LEVEL on a complementary pair: `pin` = level, `pinb` = ~level."""
    return act(OP_LEVEL, pin, level, delay, pinb=pinb, mod=MOD_PAIR)


def act_se0(pin, pinb, delay) -> bytes:
    """SE0: both pins of the pair driven LOW -- the ONLY encoding that does it."""
    return act(OP_LEVEL, pin, 0, delay, pinb=pinb, mod=MOD_SE0)


def act_shifti(byte, pin, delay, pinb=None) -> bytes:
    """Shift `byte` out of the word, bit 0 first (wire order), `delay` cycles a
    bit (<= 255), 8 bits in ONE action (the RTL fixes its count at 7 = 8 bits). `pinb` set: the complementary pair."""
    b, d = int(byte), int(delay)
    if not 0 <= b <= 255 or not 0 < d <= 255:
        raise ValueError("SHIFTI byte %r / delay %r out of range" % (byte, delay))
    return act(OP_SHIFTI, pin, 0, d | ((b & 3) << 8), count=b >> 4, q=(b >> 2) & 3,
               pinb=0 if pinb is None else pinb, mod=0 if pinb is None else MOD_PAIR)


def shifti_byte(x):
    """the immediate of an unpacked SHIFTI word, wire order"""
    return (x["count"] << 4) | (x["q"] << 2) | (x["delay"] >> 8)


def act_shift_timed(pin, delay, nbits=8, q=0, pinb=None) -> bytes:
    """An unclocked SHIFT of `nbits` queue bits in ONE action (self-timed).
    `count = nbits - 1`: OP_SHIFT's existing convention."""
    if not 1 <= int(nbits) <= 8:
        raise ValueError("nbits %r outside 1..8" % (nbits,))
    return act(OP_SHIFT, pin, 0, delay, count=int(nbits) - 1, q=q, pinb=0 if pinb is None else pinb,
               mod=MOD_SELF_TIMED | (0 if pinb is None else MOD_PAIR))


def act_shiftin_timed(pin, delay, nbits=8, pinb=None) -> bytes:
    """An unclocked SHIFTIN of `nbits` bits in ONE action (self-timed); `pinb`
    set: the pair's second pin is released with the data pin."""
    return act(OP_SHIFTIN, pin, 0, delay, count=nbits, pinb=0 if pinb is None else pinb,
               mod=MOD_SELF_TIMED | (0 if pinb is None else MOD_PAIR))


# ---------------------------------------------------------------------------
# v2 primitive 3, bundle 3 (Wilson 11-08): the USB RECEIVE -- NRZI decode,
# unstuffing and re-anchoring on the self-timed SHIFTIN, ONE lane only
# ---------------------------------------------------------------------------
#: the one USB-capable lane (the RTL's `USB_LANE`; run_usbrx's wrong-lane image
#: checks the chip refuses the encoding anywhere else)
USB_LANE = 0
#: bundle 4: the USB lane's flags as VIRTUAL PINS past the real ones -- read by
#: BRANCH_BIT (the RTL's VPIN_*). Bundle 5 built READY's source (the response
#: buffer): READY sets when the host's packet has fully landed and clears only
#: by the program (`act_ready_clear`, after an ACK).
VPIN_READY, VPIN_CRC_OK, VPIN_STUFF_ERR = 12, 13, 14
#: bundle 6 (Wilson 11-09): 15 = ADDR_OK, the token check latched at the
#: token's last bit (CRC5 good and ADDR = the device or the pending address).
#: It is also PIN_NONE: the chip gates it on the live USB lane, so a read of
#: PIN_NONE anywhere else is the 0 it always was; pe_isa refuses BRANCH_BIT on
#: it outside the USB lane.
VPIN_ADDR_OK = 15
VPINS_BUILT = (VPIN_READY, VPIN_CRC_OK, VPIN_STUFF_ERR, VPIN_ADDR_OK)
#: bundle 5: the TX tag / queue that IS the response buffer while the USB lane
#: is live, and the buffer's packet limit in bits
USB_BUF_Q, USB_BUF_MAX_BITS = 3, 112

#: ⭐ HOW MANY DISPATCHES AN ACTION MAY TAKE BEFORE IT RETIRES (Wilson 11-14):
#: the ONE source for progress.vh's per-action liveness bound (generated into
#: test/progress_bounds.vh by test/gen_progress_bounds.py) and for the
#: admissibility gate's retire spacing. Read off the engine's hold rule,
#: `ck_hold = (ck_act & ~ck_retire) | (st_act & ~(st_last & ~xs_stuff))` (xs_stuff: USB or CAN)
#: (pe_engine.v): an action is re-dispatched on the same PC only while it holds.
#:   ck_shift    clocked SHIFT: LOW + HIGH per bit, bits = count + 1 (4-bit)
#:   ck_shiftin  clocked SHIFTIN: LOW + HIGH per bit plus the trailing COLL
#:   st_shift    self-timed SHIFT / SHIFTI: one per bit, last index = count
#:   st_shiftin  self-timed SHIFTIN: one per bit, last index = count - 1
#:   usb_rx      the USB receive (a self-timed SHIFTIN): its bits plus one
#:               dispatch per stuffed bit -- n + floor((5 + n) / 6), the
#:               worst-case stuffing A2's certificate uses
#:   can_rx      CAN mode on CAN_LANE (Wilson 11-26): its bits plus one dispatch per stuffed
#:               bit, one per 5 -- n + floor((4 + n) / 5)
#:   usb_send    the buffer send: held for the packet's wire length, at most
#:               USB_BUF_MAX_BITS (the host loads it already stuffed)
#:   other       one dispatch
DISPATCH_KINDS = ("ck_shift", "ck_shiftin", "st_shift", "st_shiftin", "usb_rx",
                  "can_rx", "usb_send", "other")


def usb_stuffed_bits(n):
    """n data bits plus worst-case stuffing: n + floor((5 + n) / 6)."""
    return n + (5 + n) // 6


def can_stuffed_bits(n):
    """n data bits plus worst-case CAN stuffing (one per 5): n + floor((4 + n) / 5)."""
    return n + (4 + n) // 5


def dispatch_max(kind, count=0):
    """The most dispatches an action of `kind` with this 4-bit `count` takes
    before it retires (see DISPATCH_KINDS). Count arithmetic is the engine's
    own 4-bit wrap."""
    m = (1 << CNT_W) - 1
    if kind == "ck_shift":
        # count 15 wraps to 0 bits: degenerate, refused (ck_degen) -- one dispatch
        return max(1, 2 * ((count + 1) & m))
    if kind == "ck_shiftin":
        return 2 * (count & m) + 1
    if kind == "st_shift":
        return (count & m) + 1
    if kind == "st_shiftin":
        return ((count - 1) & m) + 1
    if kind == "usb_rx":
        return usb_stuffed_bits(((count - 1) & m) + 1)
    if kind == "can_rx":
        return can_stuffed_bits(((count - 1) & m) + 1)
    if kind == "usb_send":
        return USB_BUF_MAX_BITS
    if kind == "other":
        return 1
    raise ValueError("unknown dispatch kind %r" % (kind,))
#: bundle 6 (Wilson 11-09, step 7a §3a, E2): the TX tag that is the USB CONTROL
#: CHANNEL while the USB lane is live -- one-byte records, never queued. A USB
#: image may not draw queue 2. The buffer's length byte carries the endpoint
#: in bit 7.
USB_CTL_Q = 2
CTL_RST_ACK = 0x01


def ctl_pending_addr(addr):
    """the control record that writes the pending address (1aaaaaaa)"""
    if not 0 <= int(addr) <= 0x7F:
        raise ValueError("USB address %r outside 0..127" % (addr,))
    return 0x80 | int(addr)


def buf_len_byte(bits, ep=0):
    """the buffer's byte 0: the packet length in bits (1..112), the endpoint in bit 7"""
    if not 1 <= int(bits) <= USB_BUF_MAX_BITS or ep not in (0, 1):
        raise ValueError("buffer length %r / endpoint %r out of range" % (bits, ep))
    return (int(ep) << 7) | int(bits)


def act_send_buf(pin, pinb, delay) -> bytes:
    """Bundle 5: send the WHOLE response buffer on the pair (`pin` = D-,
    `pinb` = D+, complement) as ONE held action, `delay` cycles a bit: a
    self-timed SHIFT drawing queue 3, which the chip maps to the buffer while
    the USB lane is live. Its length is the buffer's (bits); READY is not
    touched -- with no ACK, the next IN sends the same packet again."""
    return act(OP_SHIFT, pin, 0, delay, count=7, q=USB_BUF_Q, pinb=pinb,
               mod=MOD_SELF_TIMED | MOD_PAIR)


def act_ready_clear(delay) -> bytes:
    """Bundle 5: clear READY -- a LEVEL writing 0 to virtual pin 12 (no new
    opcode). The program does it after an ACK; it also rewinds the load
    address for the host's next packet."""
    return act(OP_LEVEL, VPIN_READY, 0, delay)


def act_shiftin_usb(pin, delay, nbits=8, crc=False):
    """A USB receive of `nbits` DECODED bits in ONE action: a self-timed
    SHIFTIN (mod[1]) with `level` set, on the USB lane, clockless. Each
    dispatch samples `pin`; the bit is NRZI-decoded (1 = no change), a bit
    after six ones is unstuffed (dropped, not counted; a 1 there is a stuffing
    error), and every edge re-anchors the next sample to edge + d/2.
    `crc`: the byte's bits also feed the RX CRC16 (bundle 4, mod[0]) -- set on
    the data and CRC bytes, not on SYNC or the PID."""
    if not 1 <= int(nbits) <= 8:
        raise ValueError("nbits %r outside 1..8" % (nbits,))
    return act(OP_SHIFTIN, pin, 1, delay, count=int(nbits),
               mod=MOD_SELF_TIMED | (MOD_PAIR if crc else 0))


#: CLOCK RECOVERY (Wilson 11-26): the lanes on which the USB-class receive word (a self-timed
#: SHIFTIN with `level` set) is the RECOVERED RECEIVE -- NRZ (no NRZI, no unstuffing, no CRC),
#: every edge of its pin re-anchoring the next sample to edge + d/2. The RTL's REC_MASK default
#: (src/pe_engine.v, bit i = lane i); lane USB_LANE keeps the USB meaning.
REC_LANES = (1, 2, 3, 4)
#: CAN-COMPATIBLE RECEIVE WITH ACK (Wilson 11-26): ONE lane, the RTL's CAN_LANE default. On it a
#: recovered receive with mod[0] set is CAN MODE -- NRZ destuffing after 5 equal bits (a 6th sets
#: STUFF_ERR), CRC15 (0x4599, init 0) over the destuffed bits, re-anchor on recessive->dominant
#: edges only, clamped to the SJW. Verdicts: VPIN 13 = CRC15_OK, 14 = STUFF_ERR on this lane. The
#: SOF is the lane's edge ARM (it restarts the run and the CRC). No error frames, no confinement.
CAN_LANE = 1


def act_shiftin_can(pin, delay, nbits=8):
    """A CAN-MODE receive of `nbits` DESTUFFED bits on CAN_LANE (stuff bits are dropped, not
    counted), each feeding CRC15; sampled at edge + d/2 after every recessive->dominant edge."""
    if not 1 <= int(nbits) <= 8:
        raise ValueError("nbits %r outside 1..8" % (nbits,))
    return act(OP_SHIFTIN, pin, 1, delay, count=int(nbits), mod=MOD_SELF_TIMED | MOD_PAIR)


def act_shiftin_rec(pin, delay, nbits=8):
    """A RECOVERED receive of `nbits` NRZ bits in one action, on a REC_LANES lane: sampled at
    edge + d/2 after every edge of `pin` (clock recovery). `delay` = the bit time d."""
    if not 1 <= int(nbits) <= 8:
        raise ValueError("nbits %r outside 1..8" % (nbits,))
    return act(OP_SHIFTIN, pin, 1, delay, count=int(nbits), mod=MOD_SELF_TIMED)


def usb_problems(img):
    """[problem] for a USB receive the chip refuses (config_err) or never
    meant: outside the USB lane, or with the pair bit (the receive watches one
    pin; the bus turnaround is the pair's own SHIFTIN / READBIT)."""
    out = []
    progs = lane_reach(img)
    for ln, (h, acts) in progs.items():
        for i, x in acts:
            if x["op"] == OP_SHIFTIN and x["mod"] & MOD_SELF_TIMED and x["level"]:
                w = h["base_word"] + i
                if ln != USB_LANE and ln not in REC_LANES:
                    out.append("word %d (lane %d): a USB-class receive outside the USB lane "
                               "(lane %d) and the recovered-receive lanes %s -- CONFIG_ERR in "
                               "silicon" % (w, ln, USB_LANE, list(REC_LANES)))
                if ln != USB_LANE and x["mod"] & MOD_PAIR and ln != CAN_LANE:
                    out.append("word %d (lane %d): CAN mode (a recovered receive with mod[0]) "
                               "off the CAN lane (%d) -- CONFIG_ERR in silicon" % (w, ln, CAN_LANE))
                if x["pinb"]:
                    out.append("word %d: a USB receive with pinb %d set -- mod[0] here is "
                               "the CRC enable, not the pair" % (w, x["pinb"]))
    # ⛔⛔ THE DEADLINE RULE (Wilson 11-08). A receive sample is taken at its
    # writeback, so it waits for the dispatcher: behind at most ONE other
    # lane's 3-cycle service (J = 2) only if no other ready lane's EDF deadline
    # is earlier. The USB lane's D_sched must therefore be STRICTLY the earliest
    # of all lanes. A RULE, not a hardware priority bit: the scheduler stays
    # the EDF one the Lean `dstar` results and the R bound assume. Raw-loaded
    # programs bypass this check; a bad one breaks only its own USB timing.
    # bundle 5: READY's clear and the buffer send (q = 3 is the buffer only
    # when the USB lane carries a USB receive; otherwise it is a plain queue)
    usb_live = USB_LANE in progs and any(
        x["op"] == OP_SHIFTIN and x["mod"] & MOD_SELF_TIMED and x["level"]
        for _i, x in progs[USB_LANE][1])
    for ln, (h, acts) in progs.items():
        for i, x in acts:
            w = h["base_word"] + i
            if x["op"] == OP_LEVEL and x["pin"] in (VPIN_CRC_OK, VPIN_STUFF_ERR):
                out.append("word %d: LEVEL on virtual pin %d -- only READY (12) can be "
                           "written, and only cleared" % (w, x["pin"]))
            if x["op"] == OP_LEVEL and x["pin"] == VPIN_READY:
                if ln != USB_LANE:
                    out.append("word %d (lane %d): READY cleared outside the USB lane" % (w, ln))
                if x["level"] or x["mod"] or x["pinb"]:
                    out.append("word %d: READY can only be CLEARED (level 0, no pair) -- the "
                               "host's last byte sets it" % w)
            if (ln == USB_LANE and usb_live and x["op"] == OP_SHIFT and x["q"] == USB_BUF_Q
                    and x["mod"] & MOD_SELF_TIMED):
                if not x["mod"] & MOD_PAIR:
                    out.append("word %d: the buffer send without the pair (D+/D-)" % w)
                if x["count"] != 7:
                    out.append("word %d: the buffer send's count must be 7 (byte framing)" % w)
            # bundle 6: the latched-PID compare and ADDR_OK exist only on the
            # live USB lane; queue 2 is the control channel there
            if x["op"] == OP_CMP_BRANCH and x["q"] >> 1 and (ln != USB_LANE or not usb_live):
                out.append("word %d (lane %d): CMP_BRANCH on the latched PID (q[1]) off the "
                           "live USB lane -- it reads 0x00 there" % (w, ln))
            if (x["op"] == OP_BRANCH_BIT and x["pin"] == VPIN_ADDR_OK
                    and (ln != USB_LANE or not usb_live)):
                out.append("word %d (lane %d): BRANCH_BIT on ADDR_OK (15) off the live USB "
                           "lane -- it is PIN_NONE there and reads 0" % (w, ln))
            if usb_live and x["op"] == OP_SHIFT and x["q"] == USB_CTL_Q:
                out.append("word %d (lane %d): a SHIFT draws queue %d in a USB image -- tag %d "
                           "is the USB control channel while the USB lane is live (step 7a "
                           "E2), so that queue never fills" % (w, ln, USB_CTL_Q, USB_CTL_Q))
    # ⭐ THE MARGIN, DERIVED (Wilson 11-13: adopt 17). The RTL's EDF key is the
    # ABSOLUTE deadline ts + D_sched, so "strictly earliest" relative D_sched
    # was not enough (measured: margin 1 waited 10 cycles, bytes wrong). The
    # Lean theorems `usb_wins` / `usb_j2` (lean/JLane/JLane/EdfUsb.lean) give
    # J <= 2 under the hypothesis `hmargin`: every other live lane's D_sched >=
    # the USB lane's + USB_DEADLINE_MARGIN (= R_USB = 17). Read from
    # proof_constants (usb_deadline_margin), never typed here.
    # MUST-FIRES (run_usbrx U5): margin 16 refused, margin 17 accepted.
    uh = progs.get(USB_LANE)
    if uh and any(x["op"] == OP_SHIFTIN and x["mod"] & MOD_SELF_TIMED and x["level"]
                  for _i, x in uh[1]):
        margin = usb_deadline_margin()
        for ln, (h, _acts) in progs.items():
            if ln != USB_LANE and h["dsched"] < uh[0]["dsched"] + margin:
                out.append("lane %d: D_sched %d is less than the USB lane's %d + the margin %d "
                           "(usb_wins / usb_j2, hypothesis hmargin) -- the USB receive sample "
                           "would not be decided within J <= 2"
                           % (ln, h["dsched"], uh[0]["dsched"], margin))
    return out


def usb_deadline_margin():
    """The proof's USB deadline margin (proof_constants.load()['usb_deadline_margin'])."""
    import os
    import sys
    here = os.path.dirname(os.path.abspath(__file__))
    mdir = os.path.join(os.path.dirname(here), "model")
    if mdir not in sys.path:
        sys.path.insert(0, mdir)
    import proof_constants
    return proof_constants.load()["usb_deadline_margin"]


def pair_problems(img):
    """[problem] for the bundle-2 encodings the chip would run wrongly or never
    meant: SE0 with level 1 (only LEVEL level 0 drives both low); LEVEL mod 10
    (reserved); a pair on START/STOP; a pair or self-timed byte on an
    open-drain lane or a clocked lane (the pair is push-pull, the self-timed
    byte clockless); a pair whose pinb is its own pin, not real, or another
    lane's header pin; a self-timed count of 0; SHIFTI on a clocked lane or with
    level set."""
    out = []
    progs = lane_reach(img)
    owner = {}
    for ln, (h, _acts) in progs.items():
        for f in ("pin", "clkpin"):
            if h[f] < N_PINS:
                owner.setdefault(h[f], set()).add(ln)
    for ln, (h, acts) in progs.items():
        clocked = h["clkpin"] < N_PINS
        for i, x in acts:
            w = h["base_word"] + i
            op, m = x["op"], x["mod"]
            if op in (OP_START, OP_STOP) and m:
                out.append("word %d: START/STOP mod must be zero" % w)
            if op == OP_LEVEL:
                if m == 2:
                    out.append("word %d: LEVEL mod 10 is reserved" % w)
                if m == MOD_SE0 and x["level"]:
                    out.append("word %d: SE0 (LEVEL mod 11) needs level 0" % w)
            timed = op == OP_SHIFTI or (op in (OP_SHIFT, OP_SHIFTIN) and m & MOD_SELF_TIMED)
            # a USB receive (self-timed SHIFTIN + level) uses mod[0] as its CRC enable
            usb = op == OP_SHIFTIN and m & MOD_SELF_TIMED and x["level"]
            pair = op in (OP_LEVEL, OP_SHIFT, OP_SHIFTI, OP_SHIFTIN, OP_READBIT) and m & MOD_PAIR and not usb
            if op == OP_READBIT and m & MOD_SELF_TIMED:
                out.append("word %d: READBIT mod[1] must be zero" % w)
            if timed and clocked:
                out.append("word %d (lane %d): a self-timed byte / SHIFTI on a CLOCKED "
                           "lane -- the clock pin keeps the clocked machinery" % (w, ln))
            if timed and op == OP_SHIFTIN and x["count"] == 0:
                out.append("word %d: self-timed SHIFTIN count 0 (no bits)" % w)
            if op == OP_SHIFTI and x["level"]:
                out.append("word %d: SHIFTI level must be zero" % w)
            if pair:
                if not h["mode"]:
                    out.append("word %d (lane %d): the pair needs a PUSH-PULL lane" % (w, ln))
                if x["pinb"] >= N_PINS or x["pinb"] == x["pin"]:
                    out.append("word %d: pair pinb %d is not a real second pin" % (w, x["pinb"]))
                elif owner.get(x["pinb"], set()) - {ln}:
                    out.append("word %d: pair pinb %d is lane %s's header pin"
                               % (w, x["pinb"], sorted(owner[x["pinb"]] - {ln})))
            elif op in (OP_LEVEL, OP_SHIFT, OP_SHIFTI, OP_SHIFTIN) and x["pinb"] and not timed:
                out.append("word %d: pinb %d set without the pair" % (w, x["pinb"]))
    return out


def act_shift_clocked(pin, delay, nbits=8, q=0) -> bytes:
    """A self-clocked transmit of `nbits` bits (a whole byte by default).

    ⛔ `count = nbits - 1` BECAUSE THAT IS THE EXISTING `OP_SHIFT` CONVENTION,
    not an off-by-one: the engine compares the PRE-increment `tx_bitp` against
    `a_cnt`, which is also the comparison the host-byte load uses -- so the
    load and the retire coincide, which is what makes a clocked byte reload the
    next payload exactly when it finishes the current one.
    """
    if not 1 <= int(nbits) <= 8:
        raise ValueError("nbits %r outside 1..8" % (nbits,))
    return act(OP_SHIFT, pin, SELF_CLOCKED, delay, count=int(nbits) - 1, q=q)


def act_shiftin_clocked(pin, delay, nbits=8) -> bytes:
    """A self-clocked receive of `nbits` bits. `nbits = 1` is an I2C ACK slot.

    ⛔ `count = nbits` HERE, against `nbits - 1` for the transmit, because the
    two opcodes already counted differently before this existed: `OP_SHIFTIN`
    compares against `a_cnt - 1`. The asymmetry is PRE-EXISTING SEMANTICS
    PRESERVED, and these constructors are where it stops being a trap.

    ⚠ A clocked receive of `n` bits takes `2n + 1` dispatches, not `2n`. The bit
    is captured on the OBSERVED clock rise, which lands in the idle window after
    the high phase, so a trailing COLLECT phase retires the action with the last
    bit in hand. Store cost is unchanged -- it is still ONE action.
    """
    if not 1 <= int(nbits) <= 8:
        raise ValueError("nbits %r outside 1..8" % (nbits,))
    return act(OP_SHIFTIN, pin, SELF_CLOCKED, delay, count=int(nbits))


# ---------------------------------------------------------------------------
# RULING M -- THE STORE IS WRITTEN WHOLE, AND WHAT FILLS IT IS DEFINED
# ---------------------------------------------------------------------------
# ⛔⛔ THE STORE HAS NO RESET, AND THAT REACHES SILICON. A 51-byte image left 205
# of 256 store bytes NEVER WRITTEN, holding whatever powered up. If any lane's
# PC reaches past its program -- a lane with no terminating REARM, a header
# `base` outside the image, or the 8-bit PC wrapping into the header area --
# the engine executes RANDOM ACTIONS ON REAL PINS: the silent class. Found as a
# bench symptom (the readback seeds disagreeing past byte 51), but the defect is
# the chip's.
# ⇒ Every image is written to all 2^AW bytes, and the bytes past the program
#   hold ONE defined word, chosen for what it does if it is ever executed:
#
#     a CHAINING REARM (level 0) on PIN_NONE, maximum delay.
#
#   * NON-DRIVING: OP_REARM moves no pin (`OP_ARM, OP_REARM: ;` in the dispatch
#     arm), and PIN_NONE is the reserved non-driving index besides.
#   * IT TERMINATES THE RUN-OFF: a chaining REARM does not retire
#     (`act_retire` excludes `OP_REARM` at level 0), so the PC never advances --
#     a lane that falls off its program PARKS at the first filler word instead
#     of walking on into the next lane's code or wrapping into the headers.
#   * IT IS ALREADY THE PARKED-LANE IDIOM (`act(OP_REARM, 0, 0, 500)`) and is
#     classified DEFINED in `model/gate_degenerate_fields.py`.
#   * MAXIMUM DELAY so a parked-off lane costs one dispatch per 1023 cycles.
#   * DISTINCTIVE by PIN_NONE + delay 1023, which no shipped program uses:
#     `test/clocked_conform.vh` asserts the prefetch never captures it.
#   ⛔ count = 0 AND q = 0, as in every REARM the suite already ships. The count
#     is unread on OP_REARM, but `q` is NOT inert: `host_q = a_q` steers the TX
#     queue mux in `project.v` for as long as the action is current. Nothing
#     pops on a REARM, but a filler that moved that mux would be a word that
#     "drives nothing" except a select line -- so it does not.
# ⚠ NOT A REFUSAL, AND THAT IS A DECLARED LIMIT: no encoding in the current ISA
# is refused for every lane (each refusal depends on the lane's header), so a
# run-off is SAFE but SILENT. The audit (`model/gate_store_full.py`) refuses
# such a program statically instead.
STORE_BYTES = 1 << AW
STORE_FILLER = act(OP_REARM, PIN_NONE, 0, (1 << DLY_W) - 1)


def full_store(img: bytes) -> bytes:
    """`img` padded to all STORE_BYTES with the filler word, ALIGNED.

    The filler starts at the image's end, which is an action boundary (headers
    then whole actions), so a run-off PC lands on a whole filler word. 2^AW is
    not a multiple of ACT_BYTES, so the last partial word gets the filler's
    leading bytes -- written, and unreachable by any PC that a whole filler word
    before it has already parked.
    """
    img = bytes(img)
    # ⭐ IDEMPOTENT on an image that is already the whole store -- every
    # tracked image now is, so a reader that pads defensively must not refuse
    # one. Whether its tail really is the filler is `gate_store_full`'s check.
    if len(img) == STORE_BYTES:
        return img
    if len(img) > STORE_BYTES:
        raise ValueError("image is %d bytes, over the %d-byte store"
                         % (len(img), STORE_BYTES))
    if len(img) < ACT_BASE or (len(img) - ACT_BASE) % ACT_BYTES:
        raise ValueError("image ends mid-action (%d bytes), so the filler "
                         "would be misaligned" % len(img))
    if img[HDR_REGION:ACT_BASE] != MAGIC:
        raise ValueError("image bytes %d-%d are %s, not the v2 magic %s -- built "
                         "without join_image(), or a v1 image"
                         % (HDR_REGION, ACT_BASE - 1, img[HDR_REGION:ACT_BASE].hex(),
                            MAGIC.hex()))
    pad = STORE_BYTES - len(img)
    reps = (STORE_FILLER * (pad // ACT_BYTES + 1))[:pad]
    return img + reps


def write_image(path, img) -> bytes:
    """THE ONE WRITER of a `.hex` image: always the full store (ruling M1).

    ⛔ Every image writer goes through here so no path can emit a short image;
    `model/gate_store_full.py` refuses any tracked image under STORE_BYTES.
    Returns the bytes written.
    """
    full = full_store(img)
    text = "".join("%02x\n" % b for b in full)
    # an identical file is left untouched: parallel gate lanes rebuild the same generated
    # images, and a rewrite of the same bytes would only open a window where another lane
    # reads a half-written file (the content -- the only thing a reader judges -- is equal)
    try:
        with open(path, encoding="ascii", newline="") as fh:
            if fh.read() == text:
                return full
    except (OSError, UnicodeDecodeError):
        pass
    with open(path, "w", encoding="ascii", newline="\n") as fh:
        fh.write(text)
    return full


def _unpack(fields, raw, nbytes):
    """The inverse of `_pack`: {name: value}."""
    w = int.from_bytes(raw, "big") >> (nbytes * 8 - sum(x for _n, x in fields))
    out = {}
    for name, width in reversed(fields):
        out[name] = w & ((1 << width) - 1)
        w >>= width
    return out


def read_header(img, ln):
    """Lane `ln`'s header as {name: value}, with `base` decoded to the BYTE
    address every caller uses (the raw word index kept as `base_word`).
    ⛔ THE ONE HEADER DECODER: v2 made `base` a word index, and every private
    `_unpack(HDR_FIELDS, ...)` that read it as a byte address went wrong at
    once (found 10-25: gate_degenerate_fields.walk, gate_store_full, test.py)."""
    h = _unpack(HDR_FIELDS, img[ln * HDR_BYTES:(ln + 1) * HDR_BYTES], HDR_BYTES)
    h["base_word"] = h["base"]
    h["base"] = ACT_BASE + ACT_BYTES * h["base"]
    return h


def lane_programs(img):
    """{lane: (header dict, [action dict, ...])}: each lane's actions from its
    header's base through its first OP_REARM, which is how every builder here
    ends a lane (a loop, or the parked lane's chaining wait)."""
    out = {}
    for ln in range(N_LANES):
        h = read_header(img, ln)
        acts, a = [], h["base"]
        while a + ACT_BYTES <= len(img) and len(acts) <= STORE_BYTES:
            x = _unpack(ACT_FIELDS, img[a:a + ACT_BYTES], ACT_BYTES)
            acts.append(x)
            if x["op"] == OP_REARM:
                break
            a += ACT_BYTES
        out[ln] = (h, acts)
    return out


def lane_reach(img):
    """{lane: (header dict, [(offset, action dict), ...])}: EVERY word reachable from the
    lane's base -- the next word, a branch's target, a FALLTHROUGH ARM's PC+2 (its edge), a
    looping REARM back to the base (a chaining REARM parks) -- sorted, `offset` = word index
    minus the header's base word, so for the first section it is `lane_programs`' index.
    ⛔ (agent 2, 12-06) `lane_programs` stops at the FIRST REARM: on usbdev that hid lane
    0's FT ARMs at words 90 and 102 from every per-word refusal built on it. The refusals
    walk this instead; the walk is proof_constants.lane_words' (the certificates' graph)."""
    nwords = (STORE_BYTES - ACT_BASE) // ACT_BYTES
    out = {}
    for ln in range(N_LANES):
        h = read_header(img, ln)
        seen, todo, words = set(), [h["base_word"]], []
        while todo:
            w = todo.pop()
            a = ACT_BASE + w * ACT_BYTES
            if w in seen or not 0 <= w < nwords or a + ACT_BYTES > len(img):
                continue
            seen.add(w)
            x = _unpack(ACT_FIELDS, img[a:a + ACT_BYTES], ACT_BYTES)
            words.append((w - h["base_word"], x))
            if x["op"] == OP_REARM:
                continue
            todo.append(w + 1)
            if x["op"] == OP_ARM and x["mod"] & ARM_MOD_FT:
                todo.append(w + 2)
            if x["op"] in BRANCH_OPS:
                todo.append(branch_target(x))
        out[ln] = (h, sorted(words, key=lambda p: p[0]))
    return out


# ⛔⛔ RULING RC4 -- AN I2C LANE IS MSB-FIRST, AND THE ORDER IS DERIVED, NOT
# DEFAULTED. `hdr()`'s default is LSB (UART's order, and every image written
# before the field existed), and every I2C builder inherited it: SIX clocked
# images framed I2C on an LSB-first lane, so `5B` went out as `DA` -- correct
# silicon faithfully sending the wrong byte, found on the first foreign decode
# (sigrok). ⇒ A lane whose program uses START/STOP framing is I2C, so its
# order is MSB; builders take the order from `order_for`, and `i2c_order_
# problems` refuses an image where the two disagree.
I2C_ORDER = ORDER_MSB


def branch_problems(img):
    """[problem] for every BRANCH_BIT in `img` the chip would refuse or that
    makes no sense (Wilson 10-26 Q4/Q5): a target outside the store (also
    refused at runtime), a SELF-target (waiting on a pin is ARM's job), a
    branch in the store's LAST word (its not-taken successor is off the end),
    a pin that is not real, a WAIT W below BR_W_MIN (also refused at
    runtime), a must-be-zero field set (q, mod), or a branch->branch CHAIN
    (either successor a BRANCH_BIT: Wilson 10-27 Q2, refused statically
    until timed chains are measured)."""
    out = []
    nwords = (STORE_BYTES - ACT_BASE) // ACT_BYTES
    for w in range(nwords):
        a = ACT_BASE + w * ACT_BYTES
        if a + ACT_BYTES > len(img):
            break
        x = _unpack(ACT_FIELDS, img[a:a + ACT_BYTES], ACT_BYTES)
        if x["op"] not in BRANCH_OPS:
            continue
        nm = BRANCH_NAMES[x["op"]]
        t = branch_target(x)
        if t >= nwords:
            out.append("word %d: %s target %d is outside the store "
                       "(0..%d) -- the chip refuses it at dispatch" % (w, nm, t, nwords - 1))
        elif t == w:
            out.append("word %d: %s targets ITSELF -- a self-branch "
                       "busy-polls; waiting on a pin is ARM's job" % (w, nm))
        if w == nwords - 1:
            out.append("word %d: %s is the store's LAST word -- its "
                       "not-taken successor is off the end" % (w, nm))
        if x["op"] == OP_BRANCH_BIT and x["pin"] >= N_PINS and x["pin"] not in VPINS_BUILT:
            out.append("word %d: BRANCH_BIT samples pin %d, which is neither a real pin "
                       "nor a built virtual pin (13 CRC_OK, 14 STUFF_ERR; 12 READY "
                       "comes with bundle 5's buffer)" % (w, x["pin"]))
        if branch_wait(x) < BR_W_MIN:
            out.append("word %d: %s wait W = %d is below D* + B = %d -- "
                       "the successor's refill has no window; the chip refuses "
                       "it at dispatch" % (w, nm, branch_wait(x), BR_W_MIN))
        for kind, s in (("not-taken", w + 1), ("taken", t)):
            sa = ACT_BASE + s * ACT_BYTES
            if s < nwords and s != w and sa + ACT_BYTES <= len(img) and \
                    _unpack(ACT_FIELDS, img[sa:sa + ACT_BYTES], ACT_BYTES)["op"] in BRANCH_OPS:
                out.append("word %d: %s's %s successor (word %d) is a "
                           "branch -- a branch->branch chain, refused until "
                           "timed chains are measured (Wilson 10-27 Q2)"
                           % (w, nm, kind, s))
        if x["op"] == OP_BRANCH_BIT:
            for f in ("q", "mod"):
                if x[f]:
                    out.append("word %d: BRANCH_BIT field %s = %d must be zero" % (w, f, x[f]))
        elif x["op"] == OP_LOOP:
            for f in ("q", "mod"):
                if x[f]:
                    out.append("word %d: LOOP field %s = %d must be zero" % (w, f, x[f]))
    return (out + cmp_byte_problems(img) + loop_problems(img) + arm_problems(img)
            + arm_lane_problems(img) + pair_problems(img) + usb_problems(img)
            + unread_problems(img) + pin_none_problems(img) + crc_problems(img))


# ---------------------------------------------------------------------------
# ⛔⛔ ZERO IN EVERY FIELD AN OP DOES NOT READ (Wilson 11-14). The table of which
# bits of which field each opcode reads is GENERATED from the engine's decode
# (model/gen_op_reads.py -> test/op_reads.json, held fresh by its --check gate);
# a nonzero value in a field the op does not read is REFUSED, on every opcode --
# an assembler default there (pe_asm's count 8, corpus's lane queue tag) would
# collide with any future bit assignment, as it did with ARM's HALF / QUAL.
# THE ONE EXEMPTION, BY EXACT VALUE (Wilson 11-14, option 1): STORE_FILLER, the
# defined non-driving word (ruling M1) -- REARM with pin = PIN_NONE, and REARM
# does not read `pin`. Exactly that word, byte-identical; this module is also
# what writes it into the RTL (PE_STORE_FILLER), so there is one source.
# ---------------------------------------------------------------------------
_OP_NAME = None
_READS = None


def _op_reads():
    global _READS, _OP_NAME
    if _READS is None:
        import json as _json
        import os as _os
        with open(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),
                                "op_reads.json"), encoding="utf-8") as fh:
            _READS = _json.load(fh)["reads"]
        _OP_NAME = {v: k[3:] for k, v in globals().items()
                    if k.startswith("OP_") and isinstance(v, int) and k[3:] in _READS}
    return _READS, _OP_NAME


def reads_field(op, field):
    """The bit mask of `field` that opcode `op` reads (0 = not read)."""
    reads, name = _op_reads()
    nm = name.get(op)
    return reads[nm][field] if nm else 0


def unread_problems(img):
    """[problem] for every action word holding a nonzero value in a field (or
    field bit) its opcode does not read -- STORE_FILLER exempt by exact value."""
    reads, name = _op_reads()
    out = []
    nwords = (min(len(img), STORE_BYTES) - ACT_BASE) // ACT_BYTES
    for w in range(nwords):
        a = ACT_BASE + w * ACT_BYTES
        raw = bytes(img[a:a + ACT_BYTES])
        if raw == STORE_FILLER:
            continue
        x = _unpack(ACT_FIELDS, raw, ACT_BYTES)
        nm = name.get(x["op"])
        if nm is None:
            # an opcode the engine does not DECODE (its `case (a_op)` has no arm
            # for it): every field is unread, so the word is refused outright --
            # a one-bit flip of the filler's opcode lands here (Wilson 11-14)
            out.append("word %d: opcode %d is not decoded by the engine (no arm in "
                       "src/pe_engine.v's `case (a_op)`, test/op_reads.json)" % (w, x["op"]))
            continue
        for f in ("pin", "level", "delay", "count", "q", "pinb", "mod"):
            extra = x[f] & ~reads[nm][f]
            if extra:
                out.append("word %d: %s field %s = %d has bit(s) %#x the engine "
                           "does not read -- must be zero (test/op_reads.json)"
                           % (w, nm, f, x[f], extra))
    return out


_PIN_NONE_TAB = None


def _pin_none_table():
    global _PIN_NONE_TAB
    if _PIN_NONE_TAB is None:
        import json as _json
        import os as _os
        with open(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),
                                "op_reads.json"), encoding="utf-8") as fh:
            _PIN_NONE_TAB = _json.load(fh)["pin_none"]
    return _PIN_NONE_TAB


def pin_none_problems(img):
    """⛔⛔ PIN_NONE IS REFUSED WHEREVER IT HAS NO DEFINED MEANING (Wilson 11-14,
    ruling (a)). The table is GENERATED from the engine's decode
    (model/gen_op_reads.py -> test/op_reads.json `pin_none`):
      LEVEL       defined: the no-op idiom (level 0, mod 0, pinb 0) -- drives nothing;
      REARM       defined: the store filler, by EXACT value (unread_problems);
      BRANCH_BIT  defined: on the live USB lane pin 15 reads ADDR_OK (off it,
                  usb_problems refuses it);
      the immediate ops (CMP_BRANCH, LOOP): `pin` is a number, not a pin;
      every other op -- ARM, STOP, READBIT, START, SHIFT, SHIFTI, SHIFTIN, and any
      op the table does not list -- is REFUSED on PIN_NONE."""
    tab = _pin_none_table()
    reads, name = _op_reads()
    pn = tab["value"]
    out = []
    nwords = (min(len(img), STORE_BYTES) - ACT_BASE) // ACT_BYTES
    for w in range(nwords):
        a = ACT_BASE + w * ACT_BYTES
        raw = bytes(img[a:a + ACT_BYTES])
        if raw == STORE_FILLER:
            continue
        x = _unpack(ACT_FIELDS, raw, ACT_BYTES)
        nm = name.get(x["op"])
        if x["pin"] != pn or nm is None or nm in tab["immediate_ops"]:
            continue        # undecoded ops: unread_problems refuses them outright
        d = tab["defined"].get(nm)
        if nm == "REARM":
            continue        # REARM reads no pin: unread_problems refuses all but the filler
        if d is None:
            out.append("word %d: %s on PIN_NONE (%d) has no defined meaning -- refused "
                       "(the PIN_NONE table, test/op_reads.json; Wilson 11-14)" % (w, nm, pn))
            continue
        bad = {f: x[f] for f, v in d.get("form", {}).items() if x[f] != v}
        if bad:
            out.append("word %d: %s on PIN_NONE outside its defined form %s (%s)"
                       % (w, nm, d["form"], ", ".join("%s = %d" % kv for kv in sorted(bad.items()))))
    return out


def is_usb_rx(x):
    """the USB receive's encoding: a self-timed SHIFTIN with `level` set (act_shiftin_usb;
    the RTL's pre-decode class C_USB). It IS a USB receive only on USB_LANE."""
    return x["op"] == OP_SHIFTIN and bool(x["mod"] & MOD_SELF_TIMED) and bool(x["level"])


def pos4_lift_problem(owners, edge_word, arm_lanes):
    """'' when a FALLTHROUGH ARM's SHIFT-class edge word may stand (POS-4, Wilson 12-01 OD-12
    route (b)), else why not. The lift holds ONLY where the ready-by-edge bound was shown
    (docs/V2_PLAN.md POS-4; usbdev.hs_edge_bound): the region runs on USB_LANE alone, the edge
    word is a USB receive, and no other lane's region holds an ARM -- the edge word is fetched
    FIRST by the ARM's slot request (piece 3), which an older request from another ARM lane
    would be served ahead of (FCFS by capture), and the bound counts none."""
    if list(owners) != [USB_LANE]:
        return "lifted only on the USB lane (%d) alone, POS-4" % USB_LANE
    if not is_usb_rx(edge_word):
        return "lifted only for a USB receive there, POS-4"
    other = sorted(l for l in arm_lanes if l != USB_LANE)
    if other:
        return ("lifted only with no ARM on another lane (lanes %s hold one: their slot "
                "requests are outside POS-4's ready-by-edge bound)" % other)
    return ""


_POS4_TAG = "POS-4 LIFTED"


def pos4_lifted(img):
    """{word index of every FALLTHROUGH ARM whose SHIFT-class edge word the POS-4 lift admits}
    -- read by model/lane_cert.py, which certifies that edge word as ready at the edge (the
    ready-by-edge bound) instead of refilled after the flush"""
    return {int(p.split()[1]) for p in arm_lane_problems(img, report_lifted=True)
            if p.endswith(_POS4_TAG)}


def arm_lane_problems(img, report_lifted=False):
    """[problem] for the 11-14 ARM modifiers that need the LANE: QUAL off the
    USB lane (the SE0 counter watches the USB pair only), and a FALLTHROUGH
    ARM whose edge path's first word (PC+2) is a SHIFT / SHIFTIN / SHIFTI --
    PC+2 is fetched only after the edge, so a timing-critical first word would
    start late (Wilson 11-14 correction B; "prefetch PC+2 for a FALLTHROUGH
    ARM" is a poset-fabric requirement), or that has no PC+2 at all.

    ⭐ RE-CHECKED AFTER THE SLOT BUFFER (12-01, Wilson's to-do): KEPT, with a narrower
    reason. Piece 3 fetches the edge word FIRST at the FT ARM's capture and the flush
    KEEPS it (K1-K3), so "fetched only after the edge" no longer holds when the word
    has arrived. But it need not have: the flush's no-edge-word arm (refetch PC+2,
    agent 2's `flush_empty_of_absent`) IS REACHED in the coverage sweep -- it is not
    classified unreachable -- so an edge can beat the edge word under port contention,
    and a SHIFT / SHIFTIN / SHIFTI (or a HALF sample, `arm_problems`) there would start
    late. Lift both refusals, with their must-fires flipped, only when a ready-by-the-
    edge bound is proved (the S3 option-2 shape: round-robin wait, port contention, K13
    USB priority) -- certification work, after piece 5.

    ⭐ LIFTED FOR ONE CASE (POS-4, Wilson 12-01 OD-12 route (b)): on USB_LANE alone, with a
    USB receive as the edge word and no ARM on any other lane, both refusals (this one and
    `arm_problems`' HALF + FT) are lifted -- the ready-by-edge bound is shown for it
    (usbdev.hs_edge_bound: the edge word lands before the host's earliest SOP; measured on
    every run_usbaddr / run_usbrst scenario; the engine's FTUSB check reports a USB-lane
    HALF FT edge whose head is empty after the flush). The same placement on any other lane
    (the recovered-receive lanes included), a non-USB edge word, or an image with another ARM
    lane stays refused (`pos4_lift_problem`)."""
    out = []
    # ⚠ EVERY word of a lane's REGION, base to the next lane's base -- not
    # `lane_programs`' walk, which stops at the first REARM: an FT ARM's timeout
    # word IS typically a REARM, and the USB program's RTOP and arm_j sit past
    # its first one, where that walk never looked.
    hs = {ln: read_header(img, ln) for ln in range(N_LANES)}
    bases = sorted({h["base"] for h in hs.values()})
    end = min(len(img), STORE_BYTES)
    words = []
    a = ACT_BASE
    while a + ACT_BYTES <= end:
        words.append(_unpack(ACT_FIELDS, img[a:a + ACT_BYTES], ACT_BYTES))
        a += ACT_BYTES
    # POS-4's premise: the lanes whose region holds an ARM (each raises slot requests that
    # are served FCFS ahead of a younger one)
    arm_lanes = set()
    for ln, h in hs.items():
        lo = h["base"]
        hi = min([b for b in bases if b > lo] + [end])
        if any(words[(b - ACT_BASE) // ACT_BYTES]["op"] == OP_ARM
               for b in range(lo, hi, ACT_BYTES) if (b - ACT_BASE) // ACT_BYTES < len(words)):
            arm_lanes.add(ln)
    for ln, h in hs.items():
        lo = h["base"]
        hi = min([b for b in bases if b > lo] + [end])
        if ln != min(l for l, hh in hs.items() if hh["base"] == lo):
            continue                       # parked lanes share one region: scan it once
        for a in range(lo, hi, ACT_BYTES):
            i = (a - ACT_BASE) // ACT_BYTES
            if i >= len(words):
                break
            x = words[i]
            if x["op"] != OP_ARM:
                continue
            owners = [l for l, hh in hs.items() if hh["base"] == lo]
            if x["count"] & ARM_CNT_QUAL and USB_LANE not in owners:
                out.append("word %d (lane %d): ARM QUAL off the USB lane (%d) -- the "
                           "SE0 counter watches the USB pair only" % (i, ln, USB_LANE))
            if x["mod"] & ARM_MOD_FT:
                if a + 2 * ACT_BYTES >= hi or i + 2 >= len(words):
                    out.append("word %d (lane %d): FALLTHROUGH ARM with no edge path "
                               "(PC+2)" % (i, ln))
                elif words[i + 2]["op"] in (OP_SHIFT, OP_SHIFTIN, OP_SHIFTI):
                    why = pos4_lift_problem(owners, words[i + 2], arm_lanes)
                    if why:
                        out.append("word %d (lane %d): FALLTHROUGH ARM's edge path starts "
                                   "with a SHIFT/SHIFTIN -- PC+2 is not prefetched (%s)"
                                   % (i, ln, why))
                    elif report_lifted:
                        out.append("word %d (lane %d): %s" % (i, ln, _POS4_TAG))
                # ⛔ V2E2 (docs/V2_DEFECTS.md, Wilson 11-25): a FALLTHROUGH ARM at another FT ARM's
                # PC+1 or PC+2 raises no slot request (cap_isarm: no nested raise) yet its writeback
                # still takes K6's no-swap (ft_k6 tests mod[1], not whether the ARM raised): a second
                # copy of its PC+1 (SLOTORD) and an untagged PC+2 the K6 drop cannot see (FTTMO).
                # A PLAIN ARM there is legal: ft_k6 and the FT timeout path both need mod[1]
                # (0 / 2,448 synthetic runs, 0 / 1,140 on usbdev, the FT control live).
                for k in (1, 2):
                    j = i + k
                    if (a + k * ACT_BYTES < hi and j < len(words) and words[j]["op"] == OP_ARM
                            and words[j]["mod"] & ARM_MOD_FT):
                        out.append("word %d (lane %d): FALLTHROUGH ARM at the PC+%d of the FALLTHROUGH "
                                   "ARM at word %d -- a nested FT ARM breaks the lane's word order "
                                   "(V2E2); a plain ARM there is legal" % (j, ln, k, i))
    return out


def loop_problems(img):
    """LOOP's structural refusals (Wilson 10-27 Q5 + addition 2): n = 0; a
    head that is not BACKWARD; a LOOP inside another LOOP's body (one counter
    per lane); and a BREAK-OUT -- a BRANCH_BIT / CMP_BRANCH whose target leaves
    the body, or a REARM inside it -- which would leave the counter non-zero
    so the next entry starts mid-count."""
    out, words = [], []
    nwords = (STORE_BYTES - ACT_BASE) // ACT_BYTES
    for w in range(nwords):
        a = ACT_BASE + w * ACT_BYTES
        if a + ACT_BYTES > len(img):
            break
        words.append(_unpack(ACT_FIELDS, img[a:a + ACT_BYTES], ACT_BYTES))
    for w, x in enumerate(words):
        if x["op"] != OP_LOOP:
            continue
        h = branch_target(x)
        if loop_count(x) == 0:
            out.append("word %d: LOOP count n = 0 (1..255)" % w)
        if h >= w:
            out.append("word %d: LOOP head word %d is not BACKWARD" % (w, h))
            continue
        for b in range(h, w):
            y = words[b]
            if y["op"] == OP_LOOP:
                out.append("word %d: LOOP inside LOOP word %d's body -- one counter "
                           "per lane, no nesting" % (b, w))
            elif y["op"] in (OP_BRANCH_BIT, OP_CMP_BRANCH) and not h <= branch_target(y) <= w:
                out.append("word %d: %s jumps OUT of LOOP word %d's body -- a break-out "
                           "leaves the counter mid-count (Wilson 10-27)" % (b, BRANCH_NAMES[y["op"]], w))
            elif y["op"] == OP_REARM:
                out.append("word %d: REARM inside LOOP word %d's body -- a break-out "
                           "(the lane restarts with the counter mid-count)" % (b, w))
    return out


def _rx_bits(h, x):
    """Bits one action shifts into its lane's l_rx: a clocked SHIFTIN its
    count, a SELF-TIMED SHIFTIN (v2 primitive 3 bundle 2, mod[1]; a USB
    receive drops its stuffed bits, so it too shifts exactly `count`) its
    count, any other unclocked SHIFTIN or a READBIT one, anything else none."""
    if x["op"] == OP_SHIFTIN:
        clocked = h["clkpin"] < N_PINS and x["level"] == 1
        timed = h["clkpin"] >= N_PINS and x["mod"] & MOD_SELF_TIMED
        return x["count"] if (clocked or timed) else 1
    return 1 if x["op"] == OP_READBIT else 0


def cmp_byte_problems(img):
    """[problem] for every CMP_BRANCH that could compare a PARTIAL byte (Wilson
    10-27 addition 1). `l_rx` is a shift register, so a CMP is legal only where
    the bits its lane has shifted in since its last byte boundary are a
    multiple of 8 on EVERY path that reaches it -- and some byte must have
    arrived. ⛔ STATIC ONLY, stated: the RTL has no byte-complete flag
    (`rx_bitp` is the SHIFTIN unit pointer and READBIT does not move it)."""
    out = []
    nwords = (STORE_BYTES - ACT_BASE) // ACT_BYTES
    for ln in range(N_LANES):
        h = read_header(img, ln)
        b0 = (h["base"] - ACT_BASE) // ACT_BYTES
        seen, todo, bad = set(), [(b0, None)], set()
        while todo:
            w, st = todo.pop()
            if (w, st) in seen or not 0 <= w < nwords:
                continue
            seen.add((w, st))
            a = ACT_BASE + w * ACT_BYTES
            x = _unpack(ACT_FIELDS, img[a:a + ACT_BYTES], ACT_BYTES)
            # bundle 6: a CMP on the latched PID (q[1]) does not read l_rx
            if (x["op"] == OP_CMP_BRANCH and not x["q"] >> 1
                    and (st is None or st % 8) and w not in bad):
                bad.add(w)
                out.append("lane %d word %d: CMP_BRANCH compares %s -- l_rx is a "
                           "shift register, so only a whole byte is compared "
                           "(Wilson 10-27)" % (ln, w, "a byte NOTHING received"
                           if st is None else "after %d bit(s) of a byte" % (st % 8)))
            n = _rx_bits(h, x)
            # ⭐ l_rx is EIGHT bits: one action that shifts in a whole byte or
            # more (a self-timed / USB receive, bundle 2-3) leaves it holding
            # exactly that byte, whatever partial bits came before (bundle 5's
            # READBIT pair release, for one) -- the register is realigned
            nst = st if n == 0 else (0 if n >= 8 else ((0 if st is None else st) + n) % 8)
            if x["op"] == OP_OBSERVE:
                nst = 0          # OBSERVE writes a whole byte (the count) into RX
            if x["op"] == OP_REARM:
                if x["level"]:
                    todo.append((b0, nst))
                continue
            todo.append((w + 1, nst))
            # RTL-8 (12-03): a FALLTHROUGH ARM's EDGE path goes to PC+2 -- walked like _lane_cfg
            # does, or a CMP after a partial byte on the edge path was accepted
            if x["op"] == OP_ARM and x["mod"] & ARM_MOD_FT:
                todo.append((w + 2, nst))
            if x["op"] in BRANCH_OPS:
                todo.append((branch_target(x), nst))
    return out


def order_for(ops):
    """The bit order a lane's program requires: MSB-first if it frames with
    START/STOP (I2C), else the LSB default."""
    return I2C_ORDER if any(o in (OP_START, OP_STOP) for o in ops) else ORDER_LSB


def i2c_order_problems(img, exempt=()):
    """-> [str]: every lane whose program uses OP_START/OP_STOP but whose
    header is LSB-first. `exempt` names lanes excused BY NAME by the caller."""
    probs = []
    for ln, (h, acts) in sorted(lane_reach(img).items()):
        ops = [x["op"] for _i, x in acts]
        if ln in exempt or order_for(ops) == h["order"]:
            continue
        if order_for(ops) == I2C_ORDER:
            probs.append("lane %d frames with START/STOP (I2C) but its header "
                         "is LSB-first: every byte would go out bit-reversed "
                         "(I2C is MSB-first, UM10204 3.1.5)" % ln)
    return probs


def flag_problems(img, d_star):
    """-> [str]: every header whose mode bits the chip must not be given
    (ruling HDR, CE1, CE2). ONE implementation, called by `pe_asm` on the
    image it assembles and by the image audit on every tracked image.

      * a RESERVED bit (3) set -- kept for the 60 MHz branch (bit 2 is
        FLAG_SYMGEN since 11-19: `symgen_problems`, called from here);
      * CLK_INV on an open-drain lane (an I2C clock is released, not driven:
        there is no level to invert), on a lane with no distinct real clock,
        or on a `uio` clock (the XOR would land after the last flop -- F2);
      * HALF_HIGH on a lane with a clocked action whose d/2 < `d_star`: the
        HIGH phase is a dispatch gap, and J = 1 holds only for gaps >= D*.
    `d_star` is passed in, because D* belongs to the analysis, not here."""
    probs = []
    for ln, (h, acts) in sorted(lane_reach(img).items()):
        f = h["flags"]
        if f & FLAG_RESERVED:
            probs.append("lane %d sets RESERVED header flag bit(s) 0x%X"
                         % (ln, f & FLAG_RESERVED))
        clocked = h["clkpin"] < N_PINS and h["clkpin"] != h["pin"]
        if f & FLAG_CLK_INV:
            if h["mode"] != 1:
                probs.append("lane %d: CLK_INV on an OPEN-DRAIN lane -- a "
                             "released clock has no level to invert" % ln)
            elif not clocked:
                probs.append("lane %d: CLK_INV with no distinct real clock "
                             "pin" % ln)
            elif h["clkpin"] < N_UIO:
                probs.append("lane %d: CLK_INV on a `uio` clock (pin %d) -- "
                             "only a `uo_out` clock can be inverted before a "
                             "flop (F2)" % (ln, h["clkpin"]))
        if f & FLAG_HALF_HIGH:
            for _i, x in acts:
                if (x["op"] in (OP_SHIFT, OP_SHIFTIN) and x["level"] == 1
                        and clocked and x["delay"] // 2 < d_star):
                    probs.append("lane %d: HALF_HIGH with a clocked action at "
                                 "d = %d: its HIGH phase d/2 = %d is under "
                                 "D* = %d, so J = 1 would not hold for that "
                                 "gap" % (ln, x["delay"], x["delay"] // 2,
                                          d_star))
                    break
    probs += symgen_problems(img)
    probs += flag_word_problems(img)
    probs += flag_lag_problems(img)
    probs += observe_rx_problems(img)
    probs += drive_sample_problems(img)
    return probs


def symgen_problems(img):
    """[problem]: the symbol generator's ownership (Wilson 11-17). ONE owner lane
    (header FLAG_SYMGEN) per image, and SER / SYMDEF only on that lane -- the RTL
    raises config_err on either, the USB_LANE precedent; this refuses them first."""
    probs = []
    lp = lane_reach(img)
    owners = [ln for ln, (h, _a) in sorted(lp.items()) if h["flags"] & FLAG_SYMGEN]
    if len(owners) > 1:
        probs.append("FLAG_SYMGEN on lanes %s -- the symbol generator has ONE owner"
                     % owners)
    for ln, (h, acts) in sorted(lp.items()):
        if h["flags"] & FLAG_SYMGEN:
            continue
        for _i, x in acts:
            if x["op"] in (OP_SER, OP_SYMDEF):
                probs.append("lane %d: %s on a lane without FLAG_SYMGEN -- only the "
                             "owner lane drives the symbol generator"
                             % (ln, "SER" if x["op"] == OP_SER else "SYMDEF"))
                break
    return probs


#: test/imgpatch.vh's patch slots (+PATCH0..3)
N_PATCH = 4


def patch_plusargs(clean, refused):
    """["+PATCHk=(addr << 8) | byte"] that turn the CLEAN twin's full store into the
    REFUSED one as the bench loads it (test/imgpatch.vh, 11-20): the image on disk
    stays admissible, the refused word is planted at load. Refuses more than
    N_PATCH differing bytes or a store-size mismatch."""
    a, b = full_store(bytes(clean)), full_store(bytes(refused))
    if len(a) != len(b):
        raise ValueError("patch_plusargs: store sizes differ (%d, %d)" % (len(a), len(b)))
    d = [(i, b[i]) for i in range(len(a)) if a[i] != b[i]]
    if not d or len(d) > N_PATCH:
        raise ValueError("patch_plusargs: %d differing bytes (1..%d allowed)" % (len(d), N_PATCH))
    return ["+PATCH%d=%d" % (k, (i << 8) | v) for k, (i, v) in enumerate(d)]


def filler_vh() -> str:
    """The filler word for the bench, GENERATED so it is never typed twice."""
    word = int.from_bytes(STORE_FILLER, "big") >> (ACT_BYTES * 8 - ACT_W)
    return ("`ifndef PE_STORE_FILLER_VH\n`define PE_STORE_FILLER_VH\n"
            "/* store_filler.vh -- GENERATED by test/pe_isa.py. DO NOT EDIT.\n"
            " * The word every image's unused store bytes hold (ruling M): a\n"
            " * chaining OP_REARM on PIN_NONE at maximum delay. A correctly\n"
            " * terminated program never FETCHES it.\n */\n"
            "localparam [%d:0] PE_STORE_FILLER = %d'h%0*x;\n"
            "// v2: the word's width, so a bench sizes its action registers from\n"
            "// the ONE encoder instead of typing them (tb_smoke, clocked_conform)\n"
            "localparam integer PE_ACT_W = %d;\n"
            "localparam integer PE_ACT_BYTES = %d;\n"
            "// v2: the store size, so no bench types 256 (or 512)\n"
            "localparam integer PE_STORE_BYTES = %d;\n"
            "// v2 (Wilson 10-26): an opcode the loader refuses (the lowest not\n"
            "// built), and the opcode's width (tb_trace's +RESOP_AT arm)\n"
            "localparam integer PE_OP_UNBUILT = %d;\n"
            "localparam integer PE_OP_W = %d;\n"
            "// v2: the action region's first byte (BRANCH_BIT targets, branch_check)\n"
            "localparam integer PE_ACT_BASE = %d;\n"
            "// v2: the branch opcodes (branch_check.vh)\n"
            "localparam integer PE_OP_BRANCH_BIT = %d;\n"
            "localparam integer PE_OP_CMP_BRANCH = %d;\n"
            "localparam integer PE_OP_LOOP = %d;\n"
            "`endif\n"
            % (ACT_W - 1, ACT_W, (ACT_W + 3) // 4, word, ACT_W, ACT_BYTES,
               STORE_BYTES, OP_UNBUILT, OP_W, ACT_BASE, OP_BRANCH_BIT, OP_CMP_BRANCH, OP_LOOP))


# ---------------------------------------------------------------------------
# THE HOST STREAM -- the other half, and the reason this module is shared
# ---------------------------------------------------------------------------
def host_pushes(byte, queue):
    """The pushes that deliver one payload byte to one TX queue.

    Returns [(nibble, tag)] in order. Two pushes per byte, **HIGH NIBBLE
    FIRST**, and the tag accompanies BOTH -- the hardware latches it with the
    high nibble, so a host that changed it between pushes would split the byte
    across two queues; repeating it is what makes that impossible from this
    side too.

    ⛔ THE ORDER IS A RULING, NOT A CONVENTION: high-nibble-first matches the
    bit order the lane's `order` header bit selects, so a byte reads the
    same way on the wire as it was pushed.
    """
    if not 0 <= queue < N_TXQ:
        raise ValueError("TX queue %d outside 0..%d" % (queue, N_TXQ - 1))
    b = int(byte) & 0xFF
    return [((b >> 4) & 0xF, queue), (b & 0xF, queue)]


def host_stream(payload, queue):
    """The push sequence for a whole payload, one queue."""
    out = []
    for b in payload:
        out += host_pushes(b, queue)
    return out


# ---------------------------------------------------------------------------
# THE DIGEST -- printed by every artefact, so a private copy is detectable
# ---------------------------------------------------------------------------
def digest() -> str:
    """A hash over every field width, the packing ORDER, and the push shape.

    ⚠ WHAT IT CATCHES AND WHAT IT DOES NOT. Artefacts that import this module
    cannot disagree, so a matching digest is not the interesting case: the
    digest exists so that an artefact which reintroduces a PRIVATE copy and
    prints a digest computed from it shows up as a mismatch within one run.
    `gate_one_encoder.py` additionally greps for second definitions of the
    packers, because a copy that prints nothing would otherwise be invisible.
    """
    h = hashlib.sha256()
    for name, width in HDR_FIELDS:
        h.update(("H:%s:%d;" % (name, width)).encode())
    for name, width in ACT_FIELDS:
        h.update(("A:%s:%d;" % (name, width)).encode())
    h.update(("B:%d,%d,%d,%d,%d;" % (HDR_BITS, HDR_BYTES, ACT_W, ACT_BYTES,
                                     ACT_BASE)).encode())
    h.update(("M:%s,%d,%d;" % (MAGIC.hex(), AW, BASE_W)).encode())
    h.update(("P:%s;" % (host_pushes(0xA5, 1),)).encode())
    return h.hexdigest()[:12]
