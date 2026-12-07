#!/usr/bin/env python3
"""v2 PIT item 2 (Wilson 11-06): THE ROUND TRIP -- sniff -> spec -> assemble ->
emulate -> sniff the emulation -> compare the records.

Per case:
  1. ORIGINAL: the case's bus sniffed on tb_pit (the pit gates' own run); its
     results bytes 0..135 (bit-exact with the frozen golden, gated elsewhere).
  2. SPEC: pit_emit.emit(results), then pit_emit.parse(spec) -- the round trip
     works from the PARSED SPEC only, never from the original bytes.
  3. EMULATE: a program pe_asm assembles from the spec's claims AT THE TARGET
     CLOCK (real-time rates converted by clock.hz()), with seeded random
     payloads at the claimed frame length and the CRC computed from the spec's
     parameters (D3). No CRC claimed -> payloads with no CRC.
  4. SNIFF IT: test/tb_rt.v, the emulator chip's pins wired to a second chip
     in SNIFF mode with the original case's sniff image (mask, budget).
  5. COMPARE (D2, one-sided): every field the spec CLAIMED must come back --
     roles, change level, class, idle, frame bits, CRC width / poly / refin /
     refout / frame exact; init / xorout as the same class (the record holds
     the class's canonical member, so equal); the bit period within
     max(1/16 cycle, the scheduler-jitter bound) in real time. Every field
     the spec left UNKNOWN must not come back confident. Phase and the
     evidence counts are not claimed and not compared.
A claim the emulator cannot drive is NOT EMULABLE (D4): counted apart, never
a pass, and red only for a ruled case. D4, data phase (Wilson 11-17): data
changing late in the sample edge's own level (dirty_rise / dirty_fall) --
the self-clocked shifter fixes MOSI's change point; pinned by DATA_PHASE_NE,
the data-phase fabric candidate is not adopted for v2 (OD-9, 12-06).
                                                    token: GATE pit-rt: PASSED
"""
from __future__ import annotations

import os
import random
import sys
import tempfile
import time

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

# ⭐ CI RUNS THIS ON VERILATOR (Wilson 11-12: GATE, "Verilator where the runtime
# needs it"; iverilog took 186 s + 1,179 s for two of run_pit_s3's cases). An
# explicit PE_SIM wins (iverilog nightly / at the lock). Set before run_pit_capture
# is imported, which reads it.
os.environ.setdefault("PE_SIM", "verilator")
from toolchain import banner, tool          # noqa: E402
import pe_isa as I                          # noqa: E402
import pe_asm                               # noqa: E402
import clock                                # noqa: E402
import sim_run                              # noqa: E402
import run_pit_capture as RP                # noqa: E402
import run_pit_s0 as R0                     # noqa: E402
import run_pit_s12 as R12                   # noqa: E402
import run_pit_s3 as R3                     # noqa: E402  (patches R12.sim to keep the whole dump)
import run_pit_clk as C                     # noqa: E402  (the clocked cases)
import corpus                               # noqa: E402  (the SPI master / I2C pin map)
import pe_proto                             # noqa: E402
import pit_s0_golden as S0                  # noqa: E402
import pit_emit as E                        # noqa: E402
from gate_j_program import D_STAR           # noqa: E402
from make_smoke_image import OP_LEVEL, OP_REARM, OP_SHIFT, PIN_NONE   # noqa: E402

BENCH, TOP = "test/tb_rt.v", "tb_rt"
P_TX_UO = 0                 # the UART-tx lane's pin: uo_out[0] (pinmap P_TX_UO, pe pin 8)
P_TX = 8
GAP_BITS = 40               # idle between messages: > async_bytes' 20-bit message gap
SEED = 20261106
MSG_GAP_BITS = 20          # pit_golden.async_bytes' message gap
STOP_MIN = 13              # the lane's tightest admissible delay here (pe_asm's 1.6a verdict)
LOOP_W = I.BR_W_MIN        # LOOP's wait: the shortest the ISA allows (33)

#: the ruled cases (Wilson 11-06, D4): these must PASS -- NOT EMULABLE is red here
RULED = {"s3_uart", "s3_modbus", "s3_crc32_full", "s3_cut_full",
         "i2c_pec", "i2c_sr", "spi_m0", "no_cs", "no_clean_edge", "both_levels"}
#: the clocked emulation's delays: SPI at the original benches' half period;
#: I2C at the shippable Fm delay (D1 refuses a clocked open-drain d <= SDA_HOLD)
SPI_D = 20
SPI_GAP, SPI_IDLE = 600, 1000          # CS high between frames / first in each loop
from make_smoke_image import D_FM_SHIPPABLE as I2C_D   # noqa: E402
#: the clocked refusals (golden WHY3 6..10): a refused bus emulates nothing (D3)
CLK_REFUSALS = {"no clocked bus with a data wire", "no clocked bus with frame markers",
                "CS active level unclear", "no clean sample edge (data changes on both clock edges)",
                "no clean sample edge (data changes in both clock levels)"}


class Refused(Exception):
    pass


#: the must-fires' cases: a claimed init on UART, SPI and I2C; a claimed
#: SPI mode at each CPOL
MUTANT_CASES = ("s3_modbus", "spi_m0", "i2c_pec")
CPOL_CASES = ("spi_m0", "spi_m3")

#: ⛔ D4, DATA PHASE (Wilson 11-17): a spec whose SPI mode AGREES with its sample edge but
#: whose data CHANGE LEVEL differs from that mode's natural one (data moving late in the
#: sample edge's own level: pit-clk's dirty_rise / dirty_fall) is NOT EMULABLE -- the
#: self-clocked shifter fixes MOSI's change point relative to SCK, and a bit-banged master
#: does not fit the store. PINNED: exactly these cases raise it (one outside the set is
#: red; a listed one that does not is red). The data-phase option on the self-clocked
#: shifter is NOT adopted for v2 (OD-9, Nathan 12-06): both cases are synthetic captures,
#: no named protocol needs that change point, and the waveform is reachable by program
#: image -- the symbol generator drives the dirty data phase (SYMDEF + SER, one owner
#: lane, transmit side), checked cycle-exact by run_symgen's `spi_dirty1` arm.
#: ⛔ A spec whose mode CONTRADICTS its own sample edge (the CPOL must-fire) is emulated as
#: before and must FAIL -- checked below: the CPOL must-fires must come back FAIL, never
#: NOT EMULABLE, so loosening this rule to catch them turns the gate red.
DATA_PHASE_NE = {"dirty_rise", "dirty_fall"}
DATA_PHASE_WHY = ("data phase fixed by the self-clocked shifter; no data-phase option -- returns "
                  "to the round trip if the V2_MASTER_LIST data-phase candidate is adopted")
# mode -> its sample edge, from the descriptor decode's own table (pit_emit.SPI_MODE:
# (CPOL, sample-on-rise) -> mode), so there is one source for it
SPI_EDGE = {m: ("rise" if rise else "fall") for (_cpol, rise), m in E.SPI_MODE.items()}
# mode -> the clock level data changes in: the change edge is the other one, and data
# then sits in the level that edge leads into (a rise -> 1)
SPI_CHG = {m: (1 if e == "fall" else 0) for m, e in SPI_EDGE.items()}


def emit_wrong_cpol(results):
    """THE MUTANT DESCRIPTOR: the spec's SPI mode with CPOL flipped (mode ^ 2)"""
    import re
    return re.sub(r"(spi mode )([0-3])", lambda m: m.group(1) + str(int(m.group(2)) ^ 2), E.emit(results), count=1)


def emit_wrong_init(results):
    """THE MUTANT EMITTER: the spec's crc init written with its low bit flipped"""
    import re
    return re.sub(r"(init 0x)([0-9A-F]+)", lambda m: m.group(1) + "%0*X" % (len(m.group(2)), int(m.group(2), 16) ^ 1),
                  E.emit(results), count=1)


# ---------------------------------------------------------------------------
# the emulation, from the PARSED spec
# ---------------------------------------------------------------------------
class NotEmulable(Exception):
    pass


def uart_program(T, lens):
    """the UART-tx 8N1 lane (test/uart_tx.py's frame): one message per entry of
    `lens` -- GAP_BITS of idle, then that many byte frames written ONCE and run
    by the chip's own LOOP (primitive 2; Wilson 11-06: the store holds any L).
    Between two bytes of a message the line idles the stop bit plus LOOP's
    wait W (LOOP_W cycles), far under async_bytes' 20-bit message gap -- the
    run measures it. Too big for the store -> NOT EMULABLE (program size)."""
    seq = []
    for L in lens:
        # the idle FIRST: uo_out[0] leaves reset low, so the line must go high
        # before the first start bit, and the sniffer opens inside this gap
        g = GAP_BITS * T
        while g > I.D_MAX:
            seq.append((OP_LEVEL, P_TX, 1, I.D_MAX, 0))
            g -= I.D_MAX
        seq.append((OP_LEVEL, P_TX, 1, g, 0))
        head = len(seq)
        seq += [(OP_LEVEL, P_TX, 0, T, 0)] + [(OP_SHIFT, P_TX, 0, T, 0, 7)] * 8
        # the stop bit + LOOP's wait idle a WHOLE number of bit times (k T):
        # a 1.4-bit run between bytes is not a multiple of the bit and pulled
        # stage 1's period off by 2/16 cycle (measured, s3_crc32_full)
        k = max(2, -(-(LOOP_W + STOP_MIN) // T))
        seq += [(OP_LEVEL, P_TX, 1, k * T - LOOP_W, 0), (I.OP_LOOP, L, head, LOOP_W, 0)]
    # the REARM's D* is idle time too: taken from the loop's first gap
    seq[0] = seq[0][:3] + (seq[0][3] - D_STAR,) + seq[0][4:]
    seq.append((OP_REARM, 0, 1, D_STAR, 0))
    try:
        return pe_asm.assemble({0: seq}, {0: (P_TX, PIN_NONE, 1, T, min(T, 255), min(2 * T, 255))})
    except pe_asm.Reject as e:
        raise NotEmulable("program size / timing: %d-message loop %s at T=%d -- %s" % (len(lens), list(lens), T, e))


def target_cycles(p16, cap_hz):
    """the claimed bit period (real time) in whole cycles of the target clock"""
    return round(p16 / 16.0 / cap_hz * clock.hz())


def crc_frames(c, rng, lens, nbytes, frame=None):
    """seeded random frames cycling through `lens` (whole frame bytes), the CRC
    computed from the spec's parameters (Rocksoft, as the spec writes them);
    no CRC claimed -> plain random frames"""
    msgs = []
    while sum(map(len, msgs)) < nbytes:
        L = lens[len(msgs) % len(lens)]
        if c is None:
            msgs.append([rng.getrandbits(8) for _ in range(L)])
        else:
            p = (c["width"], c["poly"], c["init"], c["xorout"], c["reflected"])
            msgs.append(R3.frame([rng.getrandbits(8) for _ in range(L - c["width"] // 8)], *p))
    return msgs


def clocked_emulation(cl, rng, nbytes=3000):
    """the clocked bus from the spec's ROLES: a SYNC_DATA wire, its clock, and a
    FRAME wire of that clock (SPI) or none (I2C: the record does not store the
    bus kind -- a claimed CRC with no frame wire is stage 3's I2C signature).
    The spec claims the data's CHANGE LEVEL, not the SPI mode: change 0 is
    mode 0 (data with SCK low, read on the rise), change 1 mode 1 (CLK_INV on
    mode 3). CS active low, MSB first: neither is in the record."""
    unk = dict(cl["unknown"])
    if unk.get("crc") in CLK_REFUSALS:
        if cl["crc"] is not None:
            raise Refused("*** a refusal (%s) AND a crc claim" % unk["crc"])
        raise Refused(unk["crc"])
    bus = cl.get("bus")
    data = [w for w, v in sorted(cl["roles"].items()) if v["role"] == "SYNC_DATA"]
    if not data:
        raise NotEmulable("no NRZ_ASYNC or SYNC_DATA wire claimed")
    d = bus["wire"] if bus else data[0]
    ck = cl["roles"][d]["of"]
    fr = [w for w, v in sorted(cl["roles"].items()) if v["role"] == "FRAME" and v["of"] == ck]
    chg = cl["roles"][d]["change"]
    # the spec's BUS LINE (Wilson 11-06) states the kind, the SPI mode and CS's
    # polarity; a record without one (none here) falls back to the roles
    if bus and bus["kind"] == "i2c":
        fr = []
    mode = bus["mode"] if bus and bus["mode"] is not None else (0 if chg == 0 else 1)
    # D4, data phase (DATA_PHASE_NE above): the mode agrees with the sample edge, the
    # claimed change level is not the mode's -- the shifter cannot drive it
    if fr and bus and bus["mode"] is not None and bus["edge"] == SPI_EDGE[mode] and chg != SPI_CHG[mode]:
        raise NotEmulable(DATA_PHASE_WHY)
    cs_hi = bool(bus and bus["cs"] == "high")
    c = cl["crc"] if cl["crc"] is not None and cl["crc"]["wire"] == d else None
    if c is not None and c["init"] is None:
        raise NotEmulable("CRC poly claimed with init / xorout UNKNOWN: no payload rule ruled yet")
    if c is not None and c["reflected"]:
        raise NotEmulable("a reflected CRC on a clocked bus: the master shifts MSB first")
    L = c["frame"] if c is not None else 3
    # D3 as amended: L, L+1, L (the same rule as UART)
    lens = (L, L + 1, L) if c is not None else (L,)
    msgs = crc_frames(c, rng, lens, nbytes)
    if fr:
        # mode -> the master: CPOL 0 programs park SCK low (mode0), CLK_INV
        # flips the pin: 0 = park, 1 = idle-high program + inv, 2 = park + inv, 3 = idle high
        park, inv = mode in (0, 2), mode in (1, 2)
        m = pe_proto.SPI(corpus.P_M_MOSI, corpus.P_M_SCLK, corpus.P_M_CS, corpus.P_M_MISO,
                         SPI_D, pe_proto.ORDER_MSB, nc_count=0, mode0=park)
        acts = m.transactions([(n, 0) for n in lens])
        # CS high for SPI_GAP between frames (the original benches' gap: stage
        # 0 needs two WHOLE CS frames in the first capture), and a long idle
        # first in each loop for the sniffer to open in
        acts = [a[:3] + (SPI_GAP,) + a[4:] if a[0] == OP_LEVEL and a[1] == corpus.P_M_CS and a[2] == 1 else a
                for a in acts]
        if park:
            # mode 0 / 2: SCK back to the parked level before CS rises -- a SHIFT ends with SCK high
            # (docs/RESUME_CLOCKED_ARC.md, "a program wanting one mode throughout
            # parks SCK with an OP_LEVEL"); otherwise CS rises with SCK high and
            # falls with it low, and stage 0 cannot call it a frame wire
            out = []
            for a in acts:
                if a[0] == OP_LEVEL and a[1] == corpus.P_M_CS and a[2] == 1:
                    out.append((OP_LEVEL, corpus.P_M_SCLK, 0, SPI_D, 0, 0))
                out.append(a)
            acts = out
        acts = [(OP_LEVEL, corpus.P_M_CS, 1, SPI_IDLE, 0, 0)] + acts
        if cs_hi:                           # CS active HIGH: every CS level inverted
            acts = [a[:2] + (1 - a[2],) + a[3:] if a[0] == OP_LEVEL and a[1] == corpus.P_M_CS else a
                    for a in acts]
        lanes = {0: acts}
        hdr = {0: m.header(I.FLAG_CLK_INV if inv else 0)}
        route = {ck: 0x10 | (corpus.P_M_SCLK - I.N_UIO), d: 0x10 | (corpus.P_M_MOSI - I.N_UIO),
                 fr[0]: 0x10 | (corpus.P_M_CS - I.N_UIO)}
        what = "SPI mode %d%s d=%d, %s-byte frames, %s" % (mode, " CS active-high" if cs_hi else "", SPI_D,
                                                        "/".join(map(str, sorted(set(lens)))),
                                                        crc_what(c))
    else:
        if chg != 0:
            raise NotEmulable("I2C data changing with SCL high is not I2C")
        # ⛔ count 0 on every word that does not read it (LEVEL / REARM / START /
        # STOP: test/op_reads.json; Wilson 11-14 reserved-bit option 1)
        m = pe_proto.I2C(corpus.P_SDA, corpus.P_SCL, I2C_D, nc_count=0)
        # the role's I2C TAG says stage 0 typed the pair by its START / STOP
        # structure (the plain clocked test failed on them): one transaction a
        # frame, START .. STOP. Untagged: one transaction, START, L, Sr, L+1,
        # Sr, L, STOP -- the repeated START exercised
        tagged = cl["roles"][d]["i2c"]
        if tagged:
            acts = []
            for n in lens:
                acts += m.transaction([("write", n)], loop=False)
            acts.append((OP_REARM, 0, 1, I2C_D, 0, 0))
        else:
            acts = m.transaction([("write", n) for n in lens])
        lanes = {0: acts}
        hdr = {0: m.header()}
        route = {ck: 0x20 | corpus.P_SCL, d: 0x20 | corpus.P_SDA}
        ack = (corpus.P_SCL, corpus.P_SDA)
        what = "I2C d=%d, %s-byte frames, %s, %s" % (
            I2C_D, "/".join(map(str, sorted(set(lens)))),
            "START .. STOP each" if tagged else "repeated STARTs", crc_what(c))
    try:
        img = pe_asm.assemble(lanes, hdr)
    except pe_asm.Reject as e:
        raise NotEmulable("pe_asm refused the %s program: %s" % ("SPI" if fr else "I2C", e))
    rt = 0
    for w, code in route.items():
        rt |= code << (8 * w)
    return img, [b for mm in msgs for b in mm], rt, what, SPI_IDLE // 2 if fr else 2000, (None if fr else ack)


def crc_what(c):
    if c is None:
        return "NO CRC (the spec claims none)"
    return "CRC-%d poly %#x init %#x xorout %#x" % (c["width"], c["poly"], c["init"], c["xorout"])


def emulation(cl, rng, nbytes=4000):
    """-> (emulator image, feed bytes, ROUTE, what, warm cycles) from the parsed claims."""
    ua = [w for w, v in cl["wires"].items() if v["cls"] == "NRZ_ASYNC"]
    if not ua:
        return clocked_emulation(cl, rng)
    if len(ua) > 1:
        raise NotEmulable("%d UART wires: the round trip drives one" % len(ua))
    w = ua[0]
    v = cl["wires"][w]
    if v["fb"] != 10 or v["idle"] != 1:
        raise NotEmulable("frame %s bits idle %s: the UART-tx lane is 8N1, idle high" % (v["fb"], v["idle"]))
    T = target_cycles(v["p16"], cl["clock_hz"])
    c = cl["crc"]
    msgs = []
    if c is not None and c["wire"] == w and c["init"] is not None:
        nb = c["width"] // 8
        L = c["frame"]
        if L <= nb:
            raise NotEmulable("CRC frame %d bytes leaves no payload" % L)
        p = (c["width"], c["poly"] | 0, c["init"], c["xorout"], c["reflected"])
        # D3 as amended twice (Wilson 11-06): L, L+1, L repeating -- >= 4 frames
        # of L for the polynomial and >= 2 of L+1 for init / xorout (the
        # solver's two lengths) inside the ~6 frames the edge capture holds
        lens = (L, L + 1, L)
        while sum(map(len, msgs)) < nbytes:
            msgs.append(R3.frame([rng.getrandbits(8) for _ in range(lens[len(msgs) % 3] - nb)], *p))
        what = "8N1 T=%d, %d/%d-byte frames, CRC-%d poly %#x init %#x xorout %#x%s" % (
            T, L, L + 1, c["width"], c["poly"], c["init"], c["xorout"], " refl" if c["reflected"] else "")
    elif c is not None and c["wire"] == w:
        raise NotEmulable("CRC poly claimed with init / xorout UNKNOWN: no payload rule ruled yet")
    else:
        L = 6
        lens = (L,)
        while sum(map(len, msgs)) < nbytes:
            msgs.append([rng.getrandbits(8) for _ in range(L)])
        what = "8N1 T=%d, %d-byte frames, NO CRC (the spec claims none)" % (T, L)
    img = uart_program(T, lens)
    feed = [b for m in msgs for b in m]
    route = 0x10 | P_TX_UO
    # the sniffer opens half-way into the first message's leading idle
    return img, feed, route << (8 * w), what, GAP_BITS * T // 2, None


# ---------------------------------------------------------------------------
# the run
# ---------------------------------------------------------------------------
def build(out, defines=()):
    if RP.SIM == "verilator":
        return RP.vl_build(out, defines, bench=BENCH, top=TOP)
    r = RP.run([tool("iverilog"), "-g2012", "-I", ROOT, "-o", out, "-s", TOP]
               + ["-D%s" % d for d in defines] + [BENCH] + RP.RTL)
    if r.returncode != 0:
        raise RuntimeError("build failed: %s" % (r.stdout + r.stderr)[-400:])


def sim(vvp, tmp, tag, simg, eimg, feed, route, ncyc, warm, ack=None):
    ip = os.path.join(tmp, "pitcap_rt_%s.hex" % tag)
    I.write_image(ip, simg)
    sim_run.scratch_image(RP.GEN, ip)
    ep = os.path.join(tmp, "rt_%s_emu.hex" % tag)
    I.write_image(ep, eimg)
    sim_run.scratch_image("run_pit_rt", ep)
    fp = os.path.join(tmp, "rt_%s.feed" % tag)
    with open(fp, "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%02x\n" % b for b in feed))
    op = os.path.join(tmp, "rt_%s.out" % tag)
    args = [vvp, "+IMG=%s" % ip, "+EIMG=%s" % ep, "+NBYTES=%d" % I.STORE_BYTES, "+OUT=%s" % op,
            "+FEED=%s" % fp, "+ROUTE=%016x" % route, "+NCYC=%d" % ncyc, "+WARM=%d" % warm]
    if ack:                                 # an I2C target that ACKs every byte (tb_rt)
        args.append("+ACK=%x%x" % ack)
    cmd = RP.simcmd(args, images=[ip, ep])
    if RP.SIM == "verilator":               # simcmd translates only its own path plusargs
        cmd = [a.split("=", 1)[0] + "=" + RP.wsl_path(a.split("=", 1)[1])
               if isinstance(a, str) and a.startswith(("+EIMG=", "+FEED=")) else a for a in cmd]
    r = RP.run(cmd)
    mem, st, h, lv0, log, loadbad = {}, None, None, None, [], None
    if not os.path.isfile(op):
        raise RuntimeError("tb_rt wrote no dump: %s" % (r.stdout + r.stderr)[-600:])
    with open(op, encoding="ascii") as fh:
        for ln in fh:
            t = ln.split()
            if t and t[0] == "M":
                mem[int(t[1])] = int(t[2], 16) if all(ch in "0123456789abcdefABCDEF" for ch in t[2]) else -1
            elif t and t[0] == "S":
                st = dict(kv.split("=") for kv in t[1:])
            elif t and t[0] == "L":
                lv0 = int(t[1], 16)
            elif t and t[0] == "E":
                log.append((int(t[1]), int(t[2], 16)))
            elif t and t[0] == "H":
                h = dict(kv.split("=") for kv in t[1:])
            elif t and t[0] == "B":
                loadbad = int(t[1])
    if h is not None:
        h["lv0"], h["log"], h["loadbad"] = lv0, log, loadbad
    return mem, st, h


def idle_runs(log, lv0, w, bit):
    """the measured idle (high) runs on wire w, in bit times, split at the
    decoder's message gap (pit_golden.async_bytes: msg_gap_bits = 20)
    -> (longest run INSIDE a message, shortest run BETWEEN messages)"""
    lv, t0, runs = (lv0 >> w) & 1, None, []
    for t, m in log:
        if not m >> w & 1:
            continue
        if lv == 1 and t0 is not None:
            runs.append((t - t0) / bit)
        lv ^= 1
        t0 = t
    inside = [r for r in runs if r < MSG_GAP_BITS]
    between = [r for r in runs if r >= MSG_GAP_BITS]
    return max(inside, default=None), min(between, default=None)


def lens_of(what):
    import re
    m = re.search(r"([\d/]+)-byte frames", what)
    return [int(x) for x in m.group(1).split("/")] if m else []


def results_of(mem):
    if any(mem.get(i, -1) < 0 for i in range(E.RESULTS_BYTES)):
        return None
    return bytes(mem[i] for i in range(E.RESULTS_BYTES))


def compare(a, b, tol16):
    """one-sided: every claim of `a` (the original spec) must come back in `b`
    (the regenerated record); every UNKNOWN of `a` must not come back confident.
    -> [problems], [notes]"""
    bad, notes = [], []
    for w, v in a["roles"].items():
        # the I2C TAG is provenance (Wilson 11-06): which of stage 0's tests
        # typed the pair, not a property of the bus -- written, not compared
        if {k: x for k, x in (b["roles"].get(w) or {}).items() if k != "i2c"} !=                 {k: x for k, x in v.items() if k != "i2c"}:
            bad.append("uio%d role %s -> %s" % (w, v, b["roles"].get(w)))
    for w, v in a["wires"].items():
        u = b["wires"].get(w)
        if u is None:
            bad.append("uio%d: claimed %s, came back with no claim" % (w, v["cls"]))
            continue
        for k in ("cls", "idle", "fb", "given"):
            if u[k] != v[k]:
                bad.append("uio%d %s %s -> %s" % (w, k, v[k], u[k]))
        # in real time, as 16ths of the ORIGINAL capture's cycle
        d = abs(u["p16"] * a["clock_hz"] / b["clock_hz"] - v["p16"])
        notes.append("uio%d period %s -> %s (16ths of a cycle; tolerance %d)" % (w, v["p16"], u["p16"], tol16))
        if d > tol16:
            bad.append("uio%d bit period %d/16 -> %d/16 cycles, off by %.1f/16 > %d/16"
                       % (w, v["p16"], u["p16"], d, tol16))
    ba, bb = a.get("bus"), b.get("bus")
    if ba:
        if not bb:
            bad.append("bus on uio%d claimed (%s), came back with none" % (ba["wire"], ba["kind"]))
        else:
            for k in ("wire", "kind", "edge", "cs") + (("mode",) if ba["mode"] is not None else ()):
                if bb[k] != ba[k]:
                    bad.append("bus %s %s -> %s" % (k, ba[k], bb[k]))
    c, d = a["crc"], b["crc"]
    if c:
        if not d:
            bad.append("crc on uio%d claimed, came back with none" % c["wire"])
        else:
            for k in ("wire", "width", "reflected", "poly", "frame"):
                if d[k] != c[k]:
                    bad.append("crc %s %s -> %s" % (k, c[k], d[k]))
            if c["init"] is not None and (d["init"], d["xorout"]) != (c["init"], c["xorout"]):
                bad.append("crc init/xorout %#x/%#x -> %s/%s (not the same class)" % (
                    c["init"], c["xorout"], d["init"], d["xorout"]))
    # one-sided: an UNKNOWN must not come back as a confident value
    bk = {f for f, _ in b["unknown"]}
    for f, why in a["unknown"]:
        if f in bk:
            continue
        w = f.split(".")[0]
        conf = None
        if f == "crc" and d:
            conf = "crc on uio%d poly %#x" % (d["wire"], d["poly"])
        elif f.endswith(".crc") and d:
            conf = "poly %#x" % d["poly"]
        elif f.endswith((".crc.init", ".crc.xorout")) and d and d["init"] is not None:
            conf = "init %#x" % d["init"]
        elif f.endswith(".encoding") and w[3:].isdigit() and (b["wires"].get(int(w[3:])) or {}).get("cls"):
            conf = b["wires"][int(w[3:])]["cls"]
        elif f.endswith(".rate") and w[3:].isdigit() and int(w[3:]) in b["wires"]:
            conf = "a rate"
        elif f.endswith(".bus.mode") and bb and bb["mode"] is not None:
            conf = "SPI mode %d" % bb["mode"]
        if conf:
            bad.append("UNKNOWN %s came back confident: %s" % (f, conf))
        else:
            notes.append("UNKNOWN %s stays undetermined (reason now differs)" % f)
    return bad, notes


def originals():
    """[(name, kind, case)] -- the UART cases (gate pit-s3), the clocked ones (pit-clk)."""
    return [(c[0], "uart", c) for c in R3.cases()] + [(c[0], "clk", c) for c in C.case_list()]


def original_results(kind, vo, tmp, name, case):
    """(results bytes 0..135, the sniff image) of the case's own tb_pit run"""
    if kind == "uart":
        R12.run_case(vo, tmp, case, name)
        return results_of(R3.R12_MEM.get(name, {})), RP.sniff_image(case[2], case[3])
    _n, waves, b0, _want = case
    img = RP.sniff_image(0x00, b0 or C.BUDGET_B)
    _log, mem, _pre, _lv0, _st, _arm = C.sim(vo, tmp, name, img, RP.waves_to_stim(waves, pre=True),
                                              R0.NCYC_MAX * 40)
    return results_of(mem), img


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("PIT ROUND TRIP -- sniff -> spec -> pe_asm -> emulate -> sniff -> compare (Wilson 11-06)")
    print("=" * 78)
    only = set(filter(None, os.environ.get("PE_RT_CASES", "").split(",")))
    tmp = tempfile.mkdtemp(prefix="pe_pitrt_")
    vo = os.path.join(tmp, "orig.vvp")
    RP.build(vo)
    vr = os.path.join(tmp, "rt.vvp")
    build(vr)
    tol16 = 1                    # 1/16 cycle; the scheduler-jitter bound if larger (measured below)
    probs, counts, seen = [], {"PASS": 0, "FAIL": 0, "NOT EMULABLE": 0}, set()
    def one(name, kind, case, emit=E.emit, label="", vbin=None):
        """one round trip; the regenerated record is compared with the ORIGINAL
        RECORD's claims (E.claims of its bytes), never with the spec: a wrong
        spec would be emulated and 'reproduced' (the must-fire)."""
        t0 = time.time()
        orig, simg = ORIG.get(name) or original_results(kind, vo, tmp, name, case)
        ORIG[name] = (orig, simg)
        seen.add(name)
        if orig is None:
            probs.append("%s: the original run left results bytes unwritten" % name)
            return
        spec = emit(orig)
        cl = E.parse(spec)                 # the emulator reads the SPEC
        ref = E.claims(orig)               # the comparison reads the original RECORD
        print("  --- %s%s: the spec" % (name, label))
        for ln in spec.splitlines()[1:]:
            print("      " + ln)
        try:
            eimg, feed, route, what, warm, ack = emulation(cl, random.Random("%d|%s" % (SEED, name)))
        except NotEmulable as e:
            counts["NOT EMULABLE"] += 1
            print("  %-16s NOT EMULABLE: %s" % (name, e))
            if name in RULED:
                probs.append("%s: NOT EMULABLE, but a ruled case: %s" % (name, e))
            if not label and (str(e) == DATA_PHASE_WHY) != (name in DATA_PHASE_NE):
                probs.append("%s: data-phase D4 pin broken -- %s" % (
                    name, "raised outside DATA_PHASE_NE" if name not in DATA_PHASE_NE
                    else "listed in DATA_PHASE_NE but NOT EMULABLE for another reason: %s" % e))
            return "NOT EMULABLE"
        except Refused as e:
            # D3: a refused bus emulates nothing; the spec must claim nothing
            # beyond the refusal (no CRC; the refusal's reason on its line)
            ok = not str(e).startswith("***")
            counts["PASS" if ok else "FAIL"] += 1
            print("  %-16s %-6s %6.1fs  REFUSED, nothing emulated: %s" % (
                name, "PASS" if ok else "FAIL", time.time() - t0, e))
            if not ok:
                probs.append("%s: %s" % (name, e))
            return "REFUSED"
        mem, st, h = sim(vbin or vr, tmp, name, simg, eimg, feed, route, R0.NCYC_MAX * 40, warm, ack)
        regen = results_of(mem)
        bad, notes = [], []
        if regen is None:
            bad.append("the emulation's sniff left results bytes unwritten (pc %s)" % (st or {}).get("pc"))
        else:
            cl2 = E.parse(E.emit(regen))
            bad, notes = compare(ref, cl2, tol16)
            notes.append("stop: original %s, regenerated %s (partial is not compared)" % tuple(
                "partial %s after %d records" % x["partial"] if x["partial"] else "budget / complete"
                for x in (cl, cl2)))
        for w, v in cl["wires"].items():
            if h and v["cls"] == "NRZ_ASYNC" and regen is not None:
                # what the frozen decoder made of the emulation's capture: a
                # message split by a gap inside it shows as a length outside
                # the emulated set
                G = S0.frozen_model()
                cap = S0.stored_capture(h["log"], h["lv0"] or 0, RP.PG.budget_cycles(case[3]), R0.NCYC_MAX)
                c2 = cl2["wires"].get(w)
                if cap and c2 and c2["fb"]:
                    dm = G.async_bytes(G.wire_ivs(cap, w, h["lv0"] or 0), c2["p16"], c2["fb"])
                    notes.append("uio%d decoded message lengths %s (emulated %s)" % (
                        w, [len(m) for m in dm], "/".join(map(str, sorted(set(lens_of(what)))))))
            if h and v["cls"] == "NRZ_ASYNC":
                mi, mb = idle_runs(h["log"], h["lv0"] or 0, w, v["p16"] / 16.0)
                notes.append("uio%d high runs: longest %s bit times inside a message (data 1s included), "
                             "shortest %s between messages (the decoder splits at %d)" % (
                                 w, "%.2f" % mi if mi is not None else "-",
                                 "%.2f" % mb if mb is not None else "-", MSG_GAP_BITS))
                if mi is not None and mi >= MSG_GAP_BITS:
                    bad.append("uio%d: a gap inside a message reaches the message gap" % w)
        idle = sum(1 << w for w, v in cl["wires"].items() if v.get("idle") == 1)
        if h and h.get("lv0") is not None and (h["lv0"] & idle) != idle:
            bad.append("the sniffer opened on a non-idle line (start levels %02x)" % h["lv0"])
        # the emulator must run ITS image: tb_rt compares the loaded store with it (B line;
        # 12-06: the I2C ACK target pulled SDA into the load and rewrote program words)
        if h and h.get("loadbad") != 0:
            bad.append("the emulator's store did not load its image (%s byte(s) differ)" % h.get("loadbad"))
        if h and (h.get("underrun") != "00000" or h.get("full") != "0"):
            bad.append("host feed: underrun %s, overrun %s -- the emulation was starved" % (h["underrun"], h["full"]))
        verdict = "FAIL" if bad else "PASS"
        counts[verdict] += 1
        print("  %-16s %-6s %6.1fs  emulated: %s" % (name, verdict, time.time() - t0, what))
        for n in notes:
            print("      . " + n)
        if regen is not None and bad:
            print("      regenerated spec:")
            for ln in E.emit(regen).splitlines()[2:-1]:
                print("        " + ln)
        probs.extend("%s: %s" % (name, b) for b in bad)
        return verdict

    ORIG = {}
    for name, kind, case in originals():
        if only and name not in only:
            continue
        got = one(name, kind, case)
        # the D4 data-phase pin, its other half: a listed case must come back NOT EMULABLE
        if name in DATA_PHASE_NE and got != "NOT EMULABLE":
            probs.append("%s: listed in DATA_PHASE_NE but came back %s, not NOT EMULABLE" % (name, got))
    missing_dp = sorted(DATA_PHASE_NE - seen) if not only else []
    if missing_dp:
        probs.append("DATA_PHASE_NE names cases the gate no longer has: %s" % missing_dp)
    print("  round trips: %d PASS, %d FAIL, %d NOT EMULABLE" % (counts["PASS"], counts["FAIL"], counts["NOT EMULABLE"]))
    # ⛔ THE MUST-FIRE (Wilson 11-06): an emitter that writes a WRONG CRC INIT
    # must fail the round trip -- one UART, one SPI, one I2C case
    if not only and os.environ.get("PE_RT_MUTANTS", "1") == "1":
        print("  must-fires: the emitter writes init ^ 1 / the descriptor's CPOL flipped (each must FAIL):")
        cs = {n: (k, c) for n, k, c in originals()}
        keep = (list(probs), dict(counts))
        for n, emit, lab in [(n, emit_wrong_init, "wrong init") for n in MUTANT_CASES] + \
                [(n, emit_wrong_cpol, "CPOL flipped") for n in CPOL_CASES]:
            before = len(probs)
            got = one(n, cs[n][0], cs[n][1], emit=emit, label=" [mutant: %s]" % lab)
            red = len(probs) > before
            # ⛔ the CPOL must-fires must FAIL BY COMPARISON (Wilson 11-17): NOT EMULABLE
            # here would mean the D4 data-phase rule swallowed a mode that contradicts its
            # own sample edge (spi_m0 is RULED, so a swallowed one would still read red)
            if lab == "CPOL flipped" and got != "FAIL":
                keep[0].append("must-fire: CPOL flipped on %s came back %s, not FAIL "
                               "(the data-phase D4 rule must not catch it)" % (n, got))
            why = probs[before:]
            del probs[before:]
            print("    %-16s %-13s %s%s" % (n, lab, "red (fires)" if red else "*** stayed GREEN",
                                     "".join("\n        : " + w for w in why)))
            if not red:
                keep[0].append("must-fire: %s passed the round trip on %s" % (lab, n))
        probs[:], counts = keep[0], keep[1]
    # ⛔ THE LOAD CHECK'S MUST-FIRE (12-06): tb_rt's I2C ACK target live during the
    # emulator's load (M_RT_ACK_IN_LOAD, the old wiring) pulls SDA into the image bytes;
    # i2c_sr's round trip must go red on the load check (the B line), not pass
    if not only and os.environ.get("PE_RT_MUTANTS", "1") == "1":
        vm = os.path.join(tmp, "rt_ack_in_load.vvp")
        build(vm, ["M_RT_ACK_IN_LOAD"])
        cs = {n: (k, c) for n, k, c in originals()}
        keep = (list(probs), dict(counts))
        before = len(probs)
        one("i2c_sr", cs["i2c_sr"][0], cs["i2c_sr"][1], vbin=vm, label=" [mutant: M_RT_ACK_IN_LOAD]")
        why = probs[before:]
        red = any("did not load its image" in w for w in why)
        print("    %-16s %-13s %s%s" % ("i2c_sr", "ACK in load", "red (fires)" if red else "*** stayed GREEN",
                                     "".join("\n        : " + w for w in why)))
        probs[:], counts = keep[0], keep[1]
        if not red:
            probs.append("must-fire: M_RT_ACK_IN_LOAD (the ACK target live in the load) did not fail "
                         "i2c_sr's load check")
    miss = sorted(RULED - seen) if not only else []
    for n in miss:
        probs.append("%s: a ruled case that never ran" % n)
    for p in probs:
        print("  *** " + p)
    print("  GATE pit-rt: %s" % ("FAILED" if probs else "PASSED"))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
