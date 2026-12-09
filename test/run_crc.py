#!/usr/bin/env python3
"""run_crc -- the CRC unit gate (opcode 15, Nathan 12-06, docs/CRC_DESIGN.md), judged against
the golden model test/crc_model.py byte for byte on the wire.

One chip, test/tb_crc.v. Lane 0 owns the unit (its START); lanes 1-4 are parked.

  TX ON SHIFT (UART-shaped, self-timed SHIFT, D cycles a bit, uio[0]): idle, a one-bit LOW
    marker, the data bytes from TX queue 0, a CTRL EMIT (one bit time), then the CRC's W/8
    bytes from the unit -- no pop. The wire is decoded at mid-bit from the marker and must
    equal the model's data bytes and the model's CRC bytes; the unit's fold (CF) and emit (CT)
    events must be exactly those bytes, in order.
  TX ON SER (the symbol generator): a 10BASE-T-like Manchester arm (CRC-32, 48 cycles a byte)
    and an NRZ arm (CRC-16 MSB-first): the generator's loads (SG) must be the data bytes then the
    CRC's, and the pins must equal test/symgen_model.py fed those bytes, cycle for cycle.
  RX CHECK (self-timed SHIFTIN on uio[2] after an edge ARM, DR cycles a bit): the bench sends a
    start bit, the data, one pad bit (the CTRL CHECK), then the CRC -- true, or with one bit
    flipped (non-vacuity). BRANCH_BIT on VPIN 13 (CRC_OK) drives uio[1] high (pass) or low
    (fail): it must read the model's verdict; CF / CT as above.
  Across the arms: both directions, widths 8 / 16 / 32, init zeros and ones, xorout on and off,
    and both lane bit orders.
  THE UNIT'S STATE AFTER USE (12-07: the coverage sweep showed every arm configured the unit
    once, on lane 0, and never paused it):
    t_pause   PAUSE / RESUME around one byte mid-frame: the byte is sent, not folded; the
              emitted CRC is the model's over the other bytes
    q_reconf  owner lane 3 re-STARTs the unit four times in one frame stream (CRC-32C, CRC-32K
              reflected, CRC-16/CCITT, CRC-8/SMBUS), each frame EMITted and judged; then a
              RESET, and lane 4 CHECKs a CRC-32C frame (tb_crc's +IMG2 phase)
    q_bad     owner lane 4 CHECKs a CRC-32K (MSB-first) frame with a flipped CRC bit (CRC_OK 0);
              then a RESET, and lane 2 CHECKs a good CRC-8/SMBUS frame (CRC_OK 1)
    Between them every polynomial bit is set and cleared, every width code is entered and left,
    and the owner moves over lanes 3, 4 and 2. (Not lane 1 when these arms were written: lane_cert
    then read every VPIN 13 branch on CAN_LANE as CAN's CRC15 branch. Closed 12-07 by the owner
    rule, lane_cert.crc_owned_words: after the lane's own START, VPIN 13 is the unit's CRC_OK.
    Lane 2 KEPT 12-08: moved to lane 1, the sweep lost 9 pe_engine toggle points only this phase
    reaches -- g_ckld[2].ck_srl, hc[2][4], l_act[5][0], l_cls[4][4], l_cls[5][4]. Lane 1 as owner
    is covered by lane_cert's owner-rule must-fires and run_crc's lane-1 rx_image.)
  FAULTS: a CTRL from a lane that does not own the unit (config_err; pe_isa refuses it too);
    the EN_CRC = 0 build (the loader refuses opcode 15: bad_op, nothing runs -- runstart's
    declared must-fire); SER bytes 4 cycles apart, past pe_isa's spacing refusal (the CRCOVR
    monitor must fire: a declared must-fire).
  STATIC: pe_isa's refusal aggregate (branch_problems, crc_problems in it) accepts every clean
    arm image and refuses the fault images.
  MUST-FIRES (each a planted RTL mutant; its predicted arms must go RED, the rest stay green):
    M_CRC_NO_INIT          START loads zeros: every init-ones arm
    M_CRC_POLY_BIT         polynomial bit 5 stuck at 0: every arm whose polynomial has it
    M_CRC_EMIT_HOST        EMIT falls through to the host queue: every TX arm
    M_CRC_CHECK_ALWAYS_OK  CRC_OK reads 1: every corrupted-CRC RX arm
    M_CRC_DIR              the direction ignored (MSB-first): every reflected arm

iverilog on Windows, one simulation at a time. POSITIVE TOKEN: `GATE crc: PASSED`.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
from toolchain import banner, tool      # noqa: E402
import pe_isa as I                      # noqa: E402
import sim_run                          # noqa: E402
import crc_model as C                   # noqa: E402
import symgen_model as M                # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

BENCH = "test/tb_crc.v"
RTL = ["src/pe_engine.v", "src/pe_store.v", "src/project.v"]
GEN = "run_crc"
PTX, PVD, PRX = 0, 1, 2             # uio[0] TX / symbol-generator A, uio[1] verdict / B, uio[2] RX
D = 24                              # SHIFT bit time (8 D = 192 >= CRC_MIN_SPACING)
DR = 48                             # SHIFTIN bit time: the RX lane's period (the branch lane's
                                    # response r 28 fits T 48; at 24 it is a 1.6a QUEUE refusal)
T_SYMDEF = 40                       # the SER arms' header period (SYMDEF's delay)
DELTA = 24                          # the SER arms' CTRL EMIT delay (>= D*), taken off the SER before it
BR_W = 40                           # BRANCH_BIT's wait (>= BR_W_MIN)
RXT = 300                           # the RX stream's first cycle
SIM_TIMEOUT = 600                   # seconds per simulation

# ---- the CRC configurations (crc_model.Crc kwargs) ----------------------------------------
CRC32 = dict(width=32, poly=0xEDB88320, reflected=True, init_ones=True, xorout=True)
SMBUS = dict(width=8, poly=0x07, reflected=False, init_ones=False, xorout=False)
CCITT = dict(width=16, poly=0x1021, reflected=False, init_ones=True, xorout=False)
X25R = dict(width=16, poly=0x8408, reflected=True, init_ones=True, xorout=True)      # CRC-16/X-25
MAXIM = dict(width=8, poly=0x8C, reflected=True, init_ones=False, xorout=True)       # reflected 0x31, inverted
BZIP2 = dict(width=32, poly=0x04C11DB7, reflected=False, init_ones=True, xorout=True)
ARC_M = dict(width=16, poly=0x8005, reflected=False, init_ones=False, xorout=False)  # MSB-first on an LSB lane
R16X = dict(width=16, poly=0x8408, reflected=True, init_ones=False, xorout=True)
CRC32C = dict(width=32, poly=0x82F63B78, reflected=True, init_ones=True, xorout=True)     # iSCSI / SCTP
CRC32K_R = dict(width=32, poly=0xEB31D82E, reflected=True, init_ones=True, xorout=True)   # Koopman, reflected
CRC32K_M = dict(width=32, poly=0x741B8CD7, reflected=False, init_ones=True, xorout=False)  # Koopman, MSB-first

DATA9 = b"123456789"
DATA4 = bytes((0xA5, 0x3C, 0x96, 0x0F))
DATA6 = bytes((0x01, 0x80, 0x55, 0xAA, 0xFF, 0x00))

#: name -> (kind, crc cfg, data, lane MSB-first, extra)
ARMS = {
    "t_crc32":  ("tx", CRC32, DATA9, False, None),
    "t_smbus":  ("tx", SMBUS, DATA4, True, None),
    "t_ccitt":  ("tx", CCITT, DATA6, True, None),
    "t_x25":    ("tx", X25R, DATA4, False, None),
    "t_maxim":  ("tx", MAXIM, DATA6, False, None),
    "t_bzip2":  ("tx", BZIP2, DATA4, True, None),
    "t_arc_m":  ("tx", ARC_M, DATA4, False, None),
    "s_manch32": ("ser", CRC32, DATA6, False, "manch"),
    "s_nrz16":  ("ser", CCITT, DATA4, True, "nrz"),
    "r_crc32_ok":  ("rx", CRC32, DATA6, False, None),
    "r_crc32_bad": ("rx", CRC32, DATA6, False, (2, 0x10)),
    "r_smbus_ok":  ("rx", SMBUS, DATA4, True, None),
    "r_smbus_bad": ("rx", SMBUS, DATA4, True, (0, 0x01)),
    "r_ccitt_ok":  ("rx", CCITT, DATA6, True, None),
    "r_r16x_ok":   ("rx", R16X, DATA4, False, None),
    "r_r16x_bad":  ("rx", R16X, DATA4, False, (1, 0x80)),
    "r_bzip2_ok":  ("rx", BZIP2, DATA4, True, None),
}

#: THE STATE-AFTER-USE ARMS (12-07): name -> [phase, phase 2 after a reset (optional)].
#: A phase is ("txs", owner lane, lane MSB-first, script) -- script items ("cfg", cfg),
#: ("data", bytes), ("pause",), ("resume",), ("emit", n); the first item is a cfg -- or
#: ("rx", owner lane, lane MSB-first, (cfg, data, flip)).
SEQ = {
    "t_pause": [("txs", 0, True, [("cfg", SMBUS), ("data", DATA6[:2]), ("pause",),
                                  ("data", DATA6[2:3]), ("resume",), ("data", DATA6[3:]),
                                  ("emit", 1)])],
    "q_reconf": [("txs", 3, False, [("cfg", CRC32C), ("data", DATA4), ("emit", 4),
                                    ("cfg", CRC32K_R), ("data", DATA6[:4]), ("emit", 4),
                                    ("cfg", CCITT), ("data", bytes((0x5A, 0xC3))), ("emit", 2),
                                    ("cfg", SMBUS), ("data", bytes((0x42, 0x99))), ("emit", 1)]),
                 ("rx", 4, False, (CRC32C, DATA6, None))],
    "q_bad": [("rx", 4, True, (CRC32K_M, DATA4, (1, 0x04))),
              ("rx", 2, True, (SMBUS, DATA4, None))],
}
NAMES = list(ARMS) + list(SEQ)


def phases(name):
    """every arm as its list of phases (an ARMS arm is one phase on lane 0)"""
    if name in SEQ:
        return SEQ[name]
    kind, cfg, data, msb, extra = ARMS[name]
    if kind == "rx":
        return [("rx", 0, msb, (cfg, data, extra))]
    if kind == "ser":
        return [("ser", 0, msb, (cfg, data, extra))]
    return [("txs", 0, msb, [("cfg", cfg), ("data", data), ("emit", cfg["width"] // 8)])]


def arm_cfgs(name):
    out = []
    for kind, _o, _m, body in phases(name):
        out += [it[1] for it in body if it[0] == "cfg"] if kind == "txs" else [body[0]]
    return out


MUTANTS = [
    ("M_CRC_NO_INIT", "START loads zeros", lambda a: any(c["init_ones"] for c in arm_cfgs(a))),
    ("M_CRC_POLY_BIT", "polynomial bit 5 stuck at 0", lambda a: any(c["poly"] & 0x20 for c in arm_cfgs(a))),
    ("M_CRC_EMIT_HOST", "EMIT falls through to the host queue",
     lambda a: any(p[0] in ("txs", "ser") for p in phases(a))),
    ("M_CRC_CHECK_ALWAYS_OK", "CRC_OK reads 1",
     lambda a: any(p[0] == "rx" and p[3][2] is not None for p in phases(a))),
    ("M_CRC_DIR", "the direction ignored", lambda a: any(c["reflected"] for c in arm_cfgs(a))),
]


def cfg_words(cfg, delay):
    return I.act_crc_config(cfg["poly"], cfg["width"], cfg["reflected"], cfg["init_ones"],
                            cfg["xorout"], delay)


def park(prog, n_lanes_from=1, extra=None):
    """append the parked lanes' shared REARM; -> (headers for lanes 1..4, prog)"""
    lp = I.ACT_BASE + len(prog) * I.ACT_BYTES
    prog = prog + [I.act(I.OP_REARM, 0, 0, 500)]
    hdrs = []
    for n in range(n_lanes_from, I.N_LANES):
        base = extra[n] if extra and n in extra else lp
        hdrs.append(I.hdr(n + 2, n + 2, 0, 500, 0, 200, 240, base))
    return hdrs, prog


def lane0_hdr(msb, t=D, flags=0):
    ds, dt = I.d_fields(t)
    return I.hdr(PTX, I.PIN_NONE, 1, t, flags, ds, dt, I.ACT_BASE,
                 order=I.ORDER_MSB if msb else I.ORDER_LSB)


def tx_image(cfg, data, msb, bt=D):
    nb = cfg["width"] // 8
    prog = cfg_words(cfg, D) + [I.act(I.OP_LEVEL, PTX, 1, D), I.act(I.OP_LEVEL, PTX, 0, D)]
    prog += [I.act_shift_timed(PTX, bt) for _ in data]
    prog += [I.act_crc_ctrl(I.CRC_EMIT, D, nb)] + [I.act_shift_timed(PTX, bt) for _ in range(nb)]
    prog += [I.act(I.OP_LEVEL, PTX, 1, D)]
    hdrs, prog = park(prog)
    return I.join_image([lane0_hdr(msb)] + hdrs, prog)


def place(owner, h_owner, prog):
    """the image with `h_owner` on lane `owner` and every other lane parked on the shared REARM
    (lane n on pin n + 2; lane 0, when parked, on the owner's pin) -- park()'s layout when the
    owner is lane 0"""
    lp = I.ACT_BASE + len(prog) * I.ACT_BYTES
    prog = prog + [I.act(I.OP_REARM, 0, 0, 500)]
    hdrs = []
    for n in range(I.N_LANES):
        if n == owner:
            hdrs.append(h_owner)
        else:
            p = (n if n else owner) + 2
            hdrs.append(I.hdr(p, p, 0, 500, 0, 200, 240, lp))
    return I.join_image(hdrs, prog)


def txs_model(script, msb):
    """the script against the model -> (feed bytes, [(cycles from the marker's fall, wire
    byte)], folded wire bytes, emitted wire bytes, cycles from the marker to the end). The
    first item's cfg STARTs the unit ahead of the marker; every later cfg is a re-START."""
    feed, wire, cf, ct = [], [], [], []
    t, c = D, C.Crc(**script[0][1])
    for it in script[1:]:
        op = it[0]
        if op == "cfg":
            c = C.Crc(**it[1])
            t += 3 * D
        elif op == "data":
            for b, w in zip(it[1], C.lane_wire(it[1], msb)):
                feed.append(b)
                wire.append((t, w))
                if c.acc:
                    cf.append(w)
                    c.fold_wire_byte(w)
                t += 8 * D
        elif op in ("pause", "resume"):
            c.acc = op == "resume"
            t += D
        else:
            t += D
            for w in c.emit(it[1]):
                ct.append(w)
                wire.append((t, w))
                t += 8 * D
    return feed, wire, cf, ct, t + D


def txs_image(owner, msb, script):
    """a TX frame stream from a script: the first cfg ahead of the start marker, then the
    script's words, each SHIFT a self-timed byte (8 D), each CRC word one bit time (D)"""
    prog = cfg_words(script[0][1], D) + [I.act(I.OP_LEVEL, PTX, 1, D), I.act(I.OP_LEVEL, PTX, 0, D)]
    for it in script[1:]:
        op = it[0]
        if op == "cfg":
            prog += cfg_words(it[1], D)
        elif op == "data":
            prog += [I.act_shift_timed(PTX, D) for _ in it[1]]
        elif op == "pause":
            prog += [I.act_crc_ctrl(I.CRC_PAUSE, D)]
        elif op == "resume":
            prog += [I.act_crc_ctrl(I.CRC_RESUME, D)]
        else:
            prog += [I.act_crc_ctrl(I.CRC_EMIT, D, it[1])] + [I.act_shift_timed(PTX, D)
                                                               for _ in range(it[1])]
    prog += [I.act(I.OP_LEVEL, PTX, 1, D)]
    return place(owner, lane0_hdr(msb), prog)


def acc_image(kind):
    """the whole-byte rule's static must-fires (agent 1's ruling 12-06): lane 0 STARTs the unit,
    then a 1-bit unclocked SHIFT. `skip`: a BRANCH_BIT whose taken path jumps over the PAUSE
    (refused); `none`: no PAUSE (refused); `paused`: PAUSE, the 1-bit word, RESUME, a byte
    (accepted)"""
    one = I.act(I.OP_SHIFT, PTX, 0, D, count=0)
    prog = cfg_words(SMBUS, D)
    if kind == "skip":
        k = len(prog)
        prog += [I.act_branch_bit(PRX, 1, k + 2, BR_W), I.act_crc_ctrl(I.CRC_PAUSE, D), one]
    elif kind == "none":
        prog += [one]
    else:
        prog += [I.act_crc_ctrl(I.CRC_PAUSE, D), one, I.act_crc_ctrl(I.CRC_RESUME, D),
                 I.act_shift_timed(PTX, D)]
    hdrs, prog = park(prog)
    return I.join_image([lane0_hdr(True)] + hdrs, prog)


def rx_image(cfg, data, msb, owner=0):
    nb = cfg["width"] // 8
    prog = cfg_words(cfg, DR) + [I.act_arm(PRX, 0, 0, half=True), I.act(I.OP_READBIT, PRX, 0, DR)]
    prog += [I.act_shiftin_timed(PRX, DR) for _ in data]
    prog += [I.act_crc_ctrl(I.CRC_CHECK, DR, nb)] + [I.act_shiftin_timed(PRX, DR) for _ in range(nb)]
    k = len(prog)
    # BRANCH_BIT on CRC_OK: taken (1) -> word k + 3 (uio[1] HIGH), else uio[1] LOW
    prog += [I.act_branch_bit(I.VPIN_CRC_OK, 1, k + 3, BR_W),
             I.act(I.OP_LEVEL, PVD, 0, DR), I.act(I.OP_REARM, 0, 0, 500),
             I.act(I.OP_LEVEL, PVD, 1, DR)]
    return place(owner, lane0_hdr(msb, t=DR), prog)


def sg_cfg(kind, msb):
    if kind == "manch":
        c = M.manchester()
    else:
        c = M.Cfg([D], [M.D], [M.HIGH], msb=msb)
    c.lat = 8
    return c


def ser_image(cfg, data, msb, kind):
    c = sg_cfg(kind, msb)
    b = c.byte_cycles
    nb = cfg["width"] // 8
    prog = I.act_symdef(c.lens, c.code_a, c.code_b, c.idle_a, c.idle_b, c.lat)
    prog += cfg_words(cfg, T_SYMDEF)
    prog += [I.act_ser(PTX, PVD, 8, b) for _ in data[:-1]]
    prog += [I.act_ser(PTX, PVD, 8, b - DELTA), I.act_crc_ctrl(I.CRC_EMIT, DELTA, nb)]
    prog += [I.act_ser(PTX, PVD, 8, b) for _ in range(nb)]
    hdrs, prog = park(prog)
    ds, dt = I.d_fields(T_SYMDEF)
    h0 = I.hdr(PTX, I.PIN_NONE, 1, T_SYMDEF, I.FLAG_SYMGEN, ds, dt, I.ACT_BASE,
               order=I.ORDER_MSB if c.msb else I.ORDER_LSB)
    return I.join_image([h0] + hdrs, prog)


def nonowner_image(clean=False):
    """lane 0 owns the unit (START); lane 1 sends a CTRL -- refused (config_err). `clean`: lane
    1's CTRL is a LEVEL on PIN_NONE instead -- the admissible twin the coverage sweep loads, the
    CTRL planted at load (test/imgpatch.vh)"""
    prog = cfg_words(CRC32, D) + [I.act(I.OP_LEVEL, PTX, 1, D)]
    lp = I.ACT_BASE + len(prog) * I.ACT_BYTES
    prog += [I.act(I.OP_REARM, 0, 0, 500)]
    l1 = I.ACT_BASE + len(prog) * I.ACT_BYTES
    prog += [I.act(I.OP_LEVEL, I.PIN_NONE, 0, 200) if clean else I.act_crc_ctrl(I.CRC_PAUSE, 200),
             I.act(I.OP_REARM, 0, 0, 500)]
    hdrs = [lane0_hdr(False)]
    for n in range(1, I.N_LANES):
        hdrs.append(I.hdr(n + 2, n + 2, 1 if n == 1 else 0, 500, 0, 200, 240, l1 if n == 1 else lp))
    return I.join_image(hdrs, prog)


def overrun_image():
    """four SERs 4 cycles apart on the owner lane (the generator's NRZ config), past pe_isa:
    the second byte reaches the unit inside the first one's fold"""
    c = sg_cfg("nrz", False)
    prog = I.act_symdef(c.lens, c.code_a, c.code_b, c.idle_a, c.idle_b, c.lat)
    prog += cfg_words(CRC32, T_SYMDEF) + [I.act_ser(PTX, PVD, 8, 4) for _ in DATA4]
    hdrs, prog = park(prog)
    ds, dt = I.d_fields(T_SYMDEF)
    h0 = I.hdr(PTX, I.PIN_NONE, 1, T_SYMDEF, I.FLAG_SYMGEN, ds, dt, I.ACT_BASE)
    return I.join_image([h0] + hdrs, prog)


# ---- simulation ------------------------------------------------------------------------------
def run(cmd):
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
                          errors="replace", timeout=SIM_TIMEOUT)


def build(out, defines=(), params=()):
    r = run([tool("iverilog"), "-g2012", "-I", ROOT, "-o", out, "-s", "tb_crc"]
            + ["-D%s" % d for d in defines] + ["-P%s" % p for p in params] + [BENCH] + RTL)
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (out, (r.stdout + r.stderr)[-600:]))


def write(tmp, name, img):
    p = os.path.join(tmp, "crc_%s.hex" % name)
    if not os.path.isfile(p):
        I.write_image(p, img)
        sim_run.scratch_image(GEN, p)
    return p


def sim(vvp, img, args):
    r = run(sim_run.vvp([vvp, "+IMG=%s" % img] + list(args), images=[img]))
    return r.stdout + r.stderr


def feed_args(data):
    return ["+FEEDN=%d" % len(data), "+FEEDH=%s" % bytes(data).hex()]


def events(out, tag):
    return [(int(c), int(b)) for c, b in re.findall(r"^%s (\d+) (\d+)$" % tag, out, re.M)]


def wave(out, ncyc):
    """per-cycle (oe[3:0], out[3:0]) strings from the EV lines"""
    ev = [(int(c), oe, o) for c, oe, o in re.findall(r"^EV (\d+) ([01]{4}) ([01]{4})$", out, re.M)]
    cur, j, w = ("0000", "0000"), 0, []
    for c in range(ncyc + 1):
        while j < len(ev) and ev[j][0] <= c:
            cur = (ev[j][1], ev[j][2])
            j += 1
        w.append(cur)
    return w


def pin(w, t, p):
    """(oe, out) of uio[p] at cycle t"""
    oe, o = w[t]
    return int(oe[3 - p]), int(o[3 - p])


def flt(out):
    m = re.search(r"^FLT cfg=(\d) ovr=(\d) und=([01]+) badop=(\d)$", out, re.M)
    return (int(m.group(1)), int(m.group(2)), m.group(3), int(m.group(4))) if m else None


def common(name, out, cf_want, ct_want):
    probs = []
    if "END" not in out:
        return ["%s: the bench did not finish: %s" % (name, out[-300:])]
    f = flt(out)
    if f is None or f[0] or f[1] or f[3]:
        probs.append("%s: faults %s" % (name, f))
    cf = [b for _c, b in events(out, "CF")]
    ct = [b for _c, b in events(out, "CT")]
    if cf != cf_want:
        probs.append("%s: folded %s, want %s" % (name, [hex(x) for x in cf], [hex(x) for x in cf_want]))
    if ct != ct_want:
        probs.append("%s: emitted / checked %s, want %s"
                     % (name, [hex(x) for x in ct], [hex(x) for x in ct_want]))
    if "*** ASSERT pe_engine CRCOVR" in out:
        probs.append("%s: CRCOVR fired" % name)
    return probs


def judge_tx(name, cfg, data, msb, out, ncyc):
    wire_d, wire_c = C.run_frame(cfg, data, msb)
    probs = common(name, out, wire_d, wire_c)
    if probs and "did not finish" in probs[0]:
        return probs
    w = wave(out, ncyc)
    ts = next((t for t in range(1, ncyc) if pin(w, t - 1, PTX) == (1, 1) and pin(w, t, PTX) == (1, 0)), None)
    if ts is None:
        return probs + ["%s: no start marker on uio[0]" % name]
    n = len(data)

    def byte_at(t0):
        v = 0
        for j in range(8):
            t = t0 + j * D + D // 2
            oe, o = pin(w, t, PTX)
            if not oe:
                return None
            v |= o << j
        return v
    got_d = [byte_at(ts + D + 8 * D * k) for k in range(n)]
    got_c = [byte_at(ts + D + 8 * D * n + D + 8 * D * k) for k in range(len(wire_c))]
    if got_d != wire_d:
        probs.append("%s: data on the wire %s, want %s" % (name, got_d, wire_d))
    if got_c != wire_c:
        probs.append("%s: CRC on the wire %s, want %s" % (name, [hex(x) for x in got_c if x is not None],
                                                         [hex(x) for x in wire_c]))
    f = flt(out)
    if f and f[2][-1] != "0":
        probs.append("%s: lane 0 underran" % name)
    return probs


def ser_expect(cfg, data, msb, kind):
    c = sg_cfg(kind, msb)
    wire_d, wire_c = C.run_frame(cfg, data, c.msb)
    host = list(data) + [C.bitrev8(b) if c.msb else b for b in wire_c]
    return c, wire_d, wire_c, host


def judge_ser(name, cfg, data, msb, kind, out, ncyc):
    c, wire_d, wire_c, host = ser_expect(cfg, data, msb, kind)
    probs = common(name, out, wire_d, wire_c)
    if probs and "did not finish" in probs[0]:
        return probs
    sg = [b for _c, b in events(out, "SG")]
    if sg != host:
        probs.append("%s: generator loads %s, want %s" % (name, [hex(x) for x in sg], [hex(x) for x in host]))
    b = c.byte_cycles
    mo, _und, ovr = M.run(c, {k * b: v for k, v in enumerate(host)}, c.lat + len(host) * b + 4 * c.bit_cycles + 10)
    mw = [(a, bb) for a, bb, _r in mo]
    w = wave(out, ncyc)
    rw = [(pin(w, t, PTX)[1], pin(w, t, PVD)[1]) for t in range(len(w))]
    drv = [t for t in range(len(w)) if pin(w, t, PTX)[0] and pin(w, t, PVD)[0]]
    idle = (c.idle_a, c.idle_b)
    t_r = next((t for t in range(drv[0], len(rw)) if rw[t] != idle), None) if drv else None
    t_m = next((t for t in range(len(mw)) if mw[t] != idle), None)
    if t_r is None or t_m is None:
        return probs + ["%s: no waveform (RTL %s, model %s)" % (name, t_r, t_m)]
    nn = min(len(host) * b + 2 * c.bit_cycles, len(mw) - t_m, len(rw) - t_r)
    k = next((k for k in range(nn) if rw[t_r + k] != mw[t_m + k]), None)
    if k is not None:
        probs.append("%s: cycle +%d after the first edge: RTL A,B = %s, model %s"
                     % (name, k, rw[t_r + k], mw[t_m + k]))
    if ovr:
        probs.append("%s: the model overran" % name)
    return probs


def rx_stream(cfg, data, msb, flip):
    wire_d, wire_c = C.run_frame(cfg, data, msb)
    sent_c = list(wire_c)
    if flip:
        sent_c[flip[0]] ^= flip[1]
    bits = [0]
    for b in wire_d:
        bits += [(b >> i) & 1 for i in range(8)]
    bits += [1]
    for b in sent_c:
        bits += [(b >> i) & 1 for i in range(8)]
    v = 0
    for x in bits:
        v = (v << 1) | x
    return wire_d, wire_c, sent_c, len(bits), v


def judge_rx(name, cfg, data, msb, flip, out, ncyc, owner=0):
    wire_d, wire_c, _s, _n, _v = rx_stream(cfg, data, msb, flip)
    probs = common(name, out, wire_d, wire_c)
    if probs and "did not finish" in probs[0]:
        return probs
    want = 0 if flip else 1
    w = wave(out, ncyc)
    t = next((t for t in range(len(w)) if pin(w, t, PVD)[0]), None)
    got = pin(w, t, PVD)[1] if t is not None else None
    if got != want:
        probs.append("%s: CRC_OK verdict on uio[1] = %s, want %d" % (name, got, want))
    rx = [int(d) for _c, d, ln in re.findall(r"^RX (\d+) (\d+) (\d+)$", out, re.M) if int(ln) == owner]
    n = len(data)
    host_d = list(data)
    if rx[:n] != host_d:
        probs.append("%s: received %s, want %s" % (name, rx[:n], host_d))
    return probs


def uart_byte(w, t0):
    """the self-timed byte whose first bit starts at cycle t0 (LSB-first in time), or None"""
    v = 0
    for j in range(8):
        oe, o = pin(w, t0 + j * D + D // 2, PTX)
        if not oe:
            return None
        v |= o << j
    return v


def judge_txs(name, owner, msb, script, out, ncyc):
    _feed, wire, cf, ct, _end = txs_model(script, msb)
    probs = common(name, out, cf, ct)
    if probs and "did not finish" in probs[0]:
        return probs
    w = wave(out, ncyc)
    ts = next((t for t in range(1, ncyc) if pin(w, t - 1, PTX) == (1, 1) and pin(w, t, PTX) == (1, 0)), None)
    if ts is None:
        return probs + ["%s: no start marker on uio[0]" % name]
    got = [uart_byte(w, ts + off) for off, _b in wire]
    want = [b for _off, b in wire]
    if got != want:
        k = next(i for i in range(len(want)) if got[i] != want[i])
        probs.append("%s: wire byte %d of %d = %s, want 0x%02x" % (name, k, len(want), got[k], want[k]))
    f = flt(out)
    if f and f[2][-1 - owner] != "0":
        probs.append("%s: lane %d underran" % (name, owner))
    return probs


def phase_image(ph):
    kind, owner, msb, body = ph
    if kind == "txs":
        return txs_image(owner, msb, body)
    cfg, data, _flip = body
    return rx_image(cfg, data, msb, owner)


def phase_ncyc(ph):
    kind, _owner, msb, body = ph
    if kind == "txs":
        return 400 + txs_model(body, msb)[4]
    cfg, data, _flip = body
    return RXT + ((len(data) + cfg["width"] // 8) * 8 + 2) * DR + 600


def phase_args(ph, sfx=""):
    """the plusargs of one phase; phase 2 (sfx "2") is RX-only -- tb_crc feeds no host there"""
    kind, _owner, msb, body = ph
    if kind == "rx":
        cfg, data, flip = body
        _wd, _wc, _s, nbits, v = rx_stream(cfg, data, msb, flip)
        return ["+NCYC%s=%d" % (sfx, phase_ncyc(ph)), "+RXN%s=%d" % (sfx, nbits),
                "+RXH%s=%x" % (sfx, v), "+RXT%s=%d" % (sfx, RXT), "+RXD%s=%d" % (sfx, DR)]
    assert not sfx, "a TX phase 2: tb_crc feeds the host in phase 1 only"
    return ["+NCYC=%d" % phase_ncyc(ph)] + feed_args(txs_model(body, msb)[0])


def judge_phase(name, ph, out):
    kind, owner, msb, body = ph
    if kind == "txs":
        return judge_txs(name, owner, msb, body, out, phase_ncyc(ph))
    cfg, data, flip = body
    return judge_rx(name, cfg, data, msb, flip, out, phase_ncyc(ph), owner)


def seq_images(name):
    return [phase_image(ph) for ph in SEQ[name]]


def seq_args(name, paths):
    """the plusargs of SEQ arm `name` given its phase images' paths (the first is +IMG)"""
    phs = SEQ[name]
    args = ["+IMG=%s" % paths[0]] + phase_args(phs[0])
    if len(phs) > 1:
        args += ["+IMG2=%s" % paths[1]] + phase_args(phs[1], "2")
    return args


def run_seq(vvp, tmp, name):
    phs = SEQ[name]
    paths = [write(tmp, name if k == 0 else "%s_p2" % name, img)
             for k, img in enumerate(seq_images(name))]
    r = run(sim_run.vvp([vvp] + seq_args(name, paths), images=paths))
    out = r.stdout + r.stderr
    parts = re.split(r"^PHASE 2$", out, flags=re.M)
    if len(parts) != len(phs):
        return ["%s: %d phase(s) in the output, want %d: %s" % (name, len(parts), len(phs), out[-300:])]
    probs = []
    for k, (ph, part) in enumerate(zip(phs, parts)):
        probs += judge_phase("%s/%d" % (name, k + 1), ph, part)
    return probs


def ncyc_of(name):
    kind, cfg, data, msb, extra = ARMS[name]
    nbytes = len(data) + cfg["width"] // 8
    if kind == "tx":
        return 400 + (nbytes * 8 + 4) * D
    if kind == "ser":
        c = sg_cfg(extra, msb)
        return 600 + nbytes * c.byte_cycles + 8 * c.bit_cycles
    return RXT + (nbytes * 8 + 2) * DR + 600


def arm_image(tmp, name):
    """(image, its scratch path under `tmp`; None when `tmp` is None)"""
    kind, cfg, data, msb, extra = ARMS[name]
    if kind == "tx":
        img = tx_image(cfg, data, msb)
    elif kind == "ser":
        img = ser_image(cfg, data, msb, extra)
    else:
        img = rx_image(cfg, data, msb)
    return img, (write(tmp, name, img) if tmp else None)


def arm_args(name):
    """the plusargs of arm `name` (its image aside)"""
    kind, cfg, data, msb, extra = ARMS[name]
    ncyc = ncyc_of(name)
    if kind == "rx":
        _wd, _wc, _s, nbits, v = rx_stream(cfg, data, msb, extra)
        return ["+NCYC=%d" % ncyc, "+RXN=%d" % nbits, "+RXH=%x" % v, "+RXT=%d" % RXT, "+RXD=%d" % DR]
    return ["+NCYC=%d" % ncyc] + feed_args(data)


#: THE COVERAGE SWEEP'S CRC ARMS: this gate's own clean arms on tb_crc, and the non-owner
#: refusal (its clean twin on disk, the CTRL planted at load). The sweep measures REACH; every
#: verdict stays judged here. Left out: the EN_CRC = 0 build (DEAD_CONFIG), the CRCOVR planted
#: case and the mutants (red on purpose).
COV_DIR = "probe_cov_crc"
#: the images model/gate_wire_feed.py registers as WITNESS (sim), by the names written below (its
#: rule: the runner names each image it witnesses)
WITNESSED = ("crc_t_crc32.hex", "crc_t_smbus.hex", "crc_t_ccitt.hex", "crc_t_x25.hex",
             "crc_t_maxim.hex", "crc_t_bzip2.hex", "crc_t_arc_m.hex",
             "crc_r_crc32_ok.hex", "crc_r_crc32_bad.hex", "crc_r_smbus_ok.hex",
             "crc_r_smbus_bad.hex", "crc_r_ccitt_ok.hex", "crc_r_r16x_ok.hex",
             "crc_r_r16x_bad.hex", "crc_r_bzip2_ok.hex",
             # the state-after-use arms (12-07): each phase's image, the _p2 after the reset
             "crc_t_pause.hex", "crc_q_reconf.hex", "crc_q_reconf_p2.hex", "crc_q_bad.hex",
             "crc_q_bad_p2.hex")


def coverage_arms():
    """[(label, plusargs)] for test/benchset.py's tb_crc; images under COV_DIR, "crc_"-prefixed"""
    os.makedirs(os.path.join(ROOT, COV_DIR), exist_ok=True)
    assert set(WITNESSED) <= ({"crc_%s.hex" % n for n in ARMS} | {"crc_%s.hex" % n for n in SEQ}
                              | {"crc_%s_p2.hex" % n for n in SEQ if len(SEQ[n]) > 1})
    out = []
    for name in ARMS:
        img, _p = arm_image(None, name)
        f = "%s/crc_%s.hex" % (COV_DIR, name)
        I.write_image(os.path.join(ROOT, f), img)
        sim_run.cov_image(GEN, os.path.join(ROOT, f))
        out.append(("crc_" + name, ["+IMG=" + f] + arm_args(name)))
    for name in SEQ:
        fs = []
        for k, img in enumerate(seq_images(name)):
            f = "%s/crc_%s%s.hex" % (COV_DIR, name, "" if k == 0 else "_p2")
            I.write_image(os.path.join(ROOT, f), img)
            sim_run.cov_image(GEN, os.path.join(ROOT, f))
            fs.append(f)
        out.append(("crc_" + name, seq_args(name, fs)))
    f = "%s/crc_f_nonowner.hex" % COV_DIR
    I.write_image(os.path.join(ROOT, f), nonowner_image(clean=True))
    sim_run.cov_image(GEN, os.path.join(ROOT, f))
    out.append(("crc_f_nonowner", ["+IMG=" + f, "+NCYC=1500", "+QUIESCENT"]
                + I.patch_plusargs(nonowner_image(clean=True), nonowner_image())))
    return out


def run_arm(vvp, tmp, name):
    if name in SEQ:
        return run_seq(vvp, tmp, name)
    kind, cfg, data, msb, extra = ARMS[name]
    _img, p = arm_image(tmp, name)
    ncyc = ncyc_of(name)
    if kind == "rx":
        return judge_rx(name, cfg, data, msb, extra, sim(vvp, p, arm_args(name)), ncyc)
    out = sim(vvp, p, arm_args(name))
    if kind == "tx":
        return judge_tx(name, cfg, data, msb, out, ncyc)
    return judge_ser(name, cfg, data, msb, extra, out, ncyc)


def run_all(vvp, tmp, names=None):
    rep = {}
    for name in (names or NAMES):
        rep[name] = run_arm(vvp, tmp, name)
    return rep


#: the two runs declared in test/monitor_mustfire.py (matched there by build, image and plusargs):
#: run_crc:crc:crc_f_overrun:FEEDH=a53c960f,FEEDN=4,NCYC=3000 -- the CRCOVR planted case
#: run_crc:crc_en0:crc_t_crc32:FEEDH=313233343536373839,FEEDN=9,NCYC=2000 -- the EN_CRC = 0 build


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("CRC -- the CRC unit (opcode 15) against its golden model, byte for byte on the wire")
    print("=" * 78)
    probs = []
    mp = C.self_test()
    probs += ["crc_model: " + x for x in mp]
    tmp = tempfile.mkdtemp(prefix="pe_crc_")
    vvp = os.path.join(tmp, "crc.vvp")
    build(vvp)
    print("\n  the arms (clean build)")
    rep = run_all(vvp, tmp)
    for name, pr in rep.items():
        if name in SEQ:
            print("    %-12s %s: %s" % (name, " | ".join("%s lane %d" % (p[0], p[1]) for p in SEQ[name]),
                                        "matches the model" if not pr else "*** " + pr[0]))
            probs += pr
            continue
        kind, cfg, data, msb, extra = ARMS[name]
        print("    %-12s %-3s w%-2d %s init %d xo %d %s lane: %s"
              % (name, kind, cfg["width"], "refl" if cfg["reflected"] else "msb ", cfg["init_ones"],
                 cfg["xorout"], "MSB" if msb else "LSB",
                 "matches the model" if not pr else "*** " + pr[0]))
        probs += pr

    print("\n  the faults (RTL) and the refusals (pe_isa)")
    for name in NAMES:
        imgs = seq_images(name) if name in SEQ else [arm_image(tmp, name)[0]]
        for img in imgs:
            sp = I.branch_problems(img)
            if sp:
                probs.append("pe_isa refused the clean arm %s: %s" % (name, sp))
    print("    pe_isa accepts every clean arm image: %s"
          % ("yes" if not any("pe_isa refused" in x for x in probs) else "*** NO"))
    # the whole-byte rule's dataflow (agent 1's ruling 12-06): a non-byte word is refused iff
    # accumulation MAY be on there (crc_acc_may_on over lane_reach)
    for name, img, want_refused in (("pause_skipped", acc_image("skip"), True),
                                    ("no_pause", acc_image("none"), True),
                                    ("paused", acc_image("paused"), False)):
        sp = [x for x in I.branch_problems(img) if "accumulation may be on" in x]
        ok = bool(sp) == want_refused
        print("    %-13s a 1-bit SHIFT on the owner lane, %s: pe_isa %s"
              % (name, {"pause_skipped": "after a branch whose one path skips the PAUSE",
                        "no_pause": "with no PAUSE at all",
                        "paused": "with a PAUSE on every path"}[name],
                 ("refuses" if sp else "accepts") + ("" if ok else " ***")))
        if not ok:
            probs.append("whole-byte dataflow: %s %s" % (name, "accepted" if want_refused
                                                         else "refused: %s" % sp))
    # a non-owner CTRL: config_err (RTL), refused (pe_isa)
    p = write(tmp, "f_nonowner", nonowner_image())
    out = sim(vvp, p, ["+NCYC=1500", "+QUIESCENT"])
    f = flt(out)
    ok = f is not None and f[0] == 1
    sp = I.branch_problems(nonowner_image())
    print("    nonowner   CTRL on lane 1 (lane 0 owns the unit): config_err %s, pe_isa %s"
          % (f[0] if f else None, "refuses" if sp else "*** ACCEPTS"))
    if not ok:
        probs.append("nonowner: config_err %s, want 1" % (f,))
    if not sp:
        probs.append("pe_isa accepted a CTRL on a non-owner lane")
    # bytes 8 cycles apart: CRCOVR must fire (a declared clean-build must-fire)
    p = write(tmp, "f_overrun", overrun_image())
    out = sim(vvp, p, ["+NCYC=3000"] + feed_args(DATA4))
    fired = "*** ASSERT pe_engine CRCOVR" in out
    sp = I.branch_problems(overrun_image())
    print("    overrun    four SERs 4 cycles apart: CRCOVR %s, pe_isa %s"
          % ("fires" if fired else "*** SILENT", "refuses" if sp else "*** ACCEPTS"))
    if not fired:
        probs.append("overrun: CRCOVR did not fire")
    if not any("byte time" in x for x in sp):
        probs.append("pe_isa accepted bytes 8 cycles apart: %s" % sp)
    # EN_CRC = 0: the loader refuses opcode 15, nothing runs
    v0 = os.path.join(tmp, "crc_en0.vvp")
    build(v0, params=["tb_crc.EN_CRC_CFG=0"])
    p = write(tmp, "t_crc32", tx_image(CRC32, DATA9, False))
    out = sim(v0, p, ["+NCYC=2000"] + feed_args(DATA9))
    f = flt(out)
    quiet = not events(out, "CF") and not events(out, "CT")
    print("    EN_CRC=0   the CRC-32 TX image: bad_op %s, no fold / emit %s"
          % (f[3] if f else None, "yes" if quiet else "*** NO"))
    if not (f and f[3] == 1 and quiet):
        probs.append("EN_CRC=0: bad_op %s, quiet %s" % (f, quiet))

    print("\n  must-fires")
    for d, what, pred in MUTANTS:
        mv = os.path.join(tmp, "crc_%s.vvp" % d)
        build(mv, [d])
        mrep = run_all(mv, tmp)
        red = sorted(a for a, pr in mrep.items() if pr)
        want = sorted(a for a in NAMES if pred(a))
        print("    %-22s %-38s RED on %d: %s" % (d, what, len(red), ", ".join(red) or "*** NONE"))
        if red != want:
            probs.append("%s: red on %s, predicted %s" % (d, red, want))
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE crc: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
