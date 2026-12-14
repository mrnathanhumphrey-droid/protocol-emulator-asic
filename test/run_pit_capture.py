#!/usr/bin/env python3
"""v2 PIT chunk 1 gate: the SNIFF capture, BIT FOR BIT (Wilson 10-28).

THE ONE CLAIM: for every case, the store bytes the RTL writes in SNIFF mode
(capture 128..511, status 2 / 28 / 29) equal model/pit_capture_golden.py's
encoding of the SAME edge log -- the bench's own record of every change of the
masked synchronised uio bus -- byte for byte; and each must-fire (k off by
one, a mask bit dropped, no overrun stop) breaks that equality.

Cases: SPI mode 0 and 3 with CS, SPI with the wire mask 0x03, I2C, two UARTs
at 2:1, and a fast line that must OVERRUN.   token: GATE pit-capture: PASSED
"""
from __future__ import annotations

import os
import random
import re
import subprocess
import sys
import tempfile

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from toolchain import banner, tool          # noqa: E402
import pe_isa as I                          # noqa: E402
import sim_run                              # noqa: E402
import pit_capture_golden as PG             # noqa: E402

BENCH = "test/tb_pit.v"
RTL = ["src/pe_engine.v", "src/pe_store.v", "src/project.v"]
GEN = "run_pit_capture"
NCYC = 60000
MUTANTS = [("M_PIT_K_OFF1", "k one too large"), ("M_PIT_MASK_DROP", "mask bit 0 never recorded"),
           ("M_PIT_NO_OVERRUN", "no stop on an accumulator overrun"),
           ("M_PIT_WHY_DROP", "the stop reason always reads FULL"),
           ("M_PIT_NO_SAT", "the interval wraps instead of saturating"),
           # Wilson 10-29: a quiet bus must END on its budget (disabled -> the hang)
           ("M_PIT_NO_BUDGET", "the budget never expires (the hang)"),
           ("M_PIT_LV0_INV", "one wire's starting level inverted"),
           # v2.1 (12-09): the prescaler -- intervals in ticks of 2^s cycles, clamped after the division
           ("M_PIT_PRE_AFTER_SAT", "clamp in cycles, then shift (the 1.09 ms ceiling kept)"),
           ("M_PIT_PRE_RECORD_ONE", "a record restarts the interval at 1, not this cycle's tick"),
           ("M_PIT_PRE_PHASE", "the tick phase is not re-anchored at the PIT's cycle 0"),
           ("M_PIT_PRE_ECHO_DROP", "status byte 2 does not echo the prescale")]
#: ⭐ each must-fire runs ONLY the cases it targets (Wilson 11-05, red-team 3),
#: and must go red on EVERY one of them. Measured 11-05 on the full run: each
#: target below was red there (K_OFF1 on 8 cases, LV0_INV on all 10, ...).
MUTANT_CASES = {"M_PIT_K_OFF1": ["spi0"], "M_PIT_MASK_DROP": ["spi0", "spi0_mask03"],
                "M_PIT_NO_OVERRUN": ["fast_overrun"], "M_PIT_WHY_DROP": ["fast_overrun"],
                "M_PIT_NO_SAT": ["long_gap"], "M_PIT_NO_BUDGET": ["quiet_budget", "budget_mid"],
                "M_PIT_LV0_INV": ["i2c"],
                "M_PIT_PRE_AFTER_SAT": ["pre_sat_ticks"],
                "M_PIT_PRE_RECORD_ONE": ["pre_s5_servo", "pre_zero_iv"],
                "M_PIT_PRE_PHASE": ["pre_s5_servo"],
                "M_PIT_PRE_ECHO_DROP": ["pre_s5_servo", "pre_s15"]}
RNG = random.Random(20261028)


def sniff_image(mask, b=0, pre=0):
    # v2.1 ruling Q8: the RTL latches byte 2's low nibble only; a non-zero high nibble is REFUSED here
    # (and by image_universe's scan), never written for the chip to ignore
    if not 0 <= pre <= 15:
        raise ValueError("SNIFF image byte 2: prescale %r is not 0..15 (the high nibble must be 0)" % (pre,))
    img = bytearray(I.STORE_BYTES)
    img[0] = mask
    img[1] = b                             # the budget: 2^b cycles, 0 = off
    img[2] = pre                           # v2.1: the prescale s (tick = 2^s cycles), 0 = v2
    img[30], img[31] = 0x53, 0x4E          # the SNIFF magic 'S' 'N'
    return bytes(img)


def waves_to_stim(waves, t0=50, pre=False):
    """{wire: [(level, cycles)]} -> [(cycle, uio value)] (one line per change).
    pre=True: the starting levels go at cycle -1, which tb_pit drives BEFORE
    the PIT starts (so they are the start levels, not an edge at t0 - 1)."""
    ev = {}
    for w, segs in waves.items():
        t, prev = t0, None
        for lvl, c in segs:
            if prev is not None and lvl != prev:
                ev.setdefault(t, {})[w] = lvl
            elif prev is None:
                ev.setdefault(-1 if pre else t0 - 1, {})[w] = lvl
            prev = lvl
            t += c
    out, v = [], 0
    for t in sorted(ev):
        for w, lvl in ev[t].items():
            v = (v & ~(1 << w)) | (lvl << w)
        out.append((t, v))
    return out


def spi(mode, nbytes=40, half=19):
    cpol, cpha = mode >> 1, mode & 1
    sck, mosi, cs = [(cpol, 100)], [(0, 103 - (half if cpha == 0 else 0))], [(1, 90), (0, 10)]
    for k in range(nbytes):
        b = RNG.getrandbits(8)
        for i in range(7, -1, -1):
            sck += [(1 - cpol, half), (cpol, half)]
            mosi.append(((b >> i) & 1, 2 * half))
        if k % 4 == 3:
            g = 200 + RNG.randint(0, 80)
            sck.append((cpol, g))
            mosi.append((mosi[-1][0], g))
            cs += [(0, 4 * 16 * half + 10), (1, g - 20), (0, 10)]
    return {0: sck, 1: mosi, 2: cs}


def i2c(nbytes=30, q=23):
    scl, sda = [(1, 120)], [(1, 120)]
    for k in range(nbytes):
        if k % 3 == 0:
            sda.append((0, q)); scl.append((1, q))
        b = RNG.getrandbits(8)
        for i in list(range(7, -1, -1)) + [None]:
            bit = 0 if i is None else (b >> i) & 1
            scl.append((0, q)); sda.append((sda[-1][0], q // 2)); sda.append((bit, q - q // 2))
            scl.append((1, 2 * q)); sda.append((bit, 2 * q))
        if k % 3 == 2:
            scl.append((0, q)); sda.append((0, q)); scl.append((1, 4 * q))
            sda.append((0, q)); sda.append((1, 3 * q))
    return {3: scl, 4: sda}


def uarts():
    def u(P, n):
        s = [(1, 3 * P)]
        for _ in range(n):
            b = RNG.getrandbits(8)
            s.append((0, P)); s += [((b >> i) & 1, P) for i in range(8)]
            s.append((1, P + RNG.randint(P, 12 * P)))
        return s
    return {5: u(40, 60), 6: u(80, 30)}


def fast():
    """two wires toggling on alternate cycles: during the RAW phase a 24-bit
    record arrives every cycle against a one-byte-per-cycle drain -- the
    accumulator MUST overflow (the stop reason is checked, not just the flag)."""
    return {6: [((k & 1), 2) for k in range(200)], 7: [(0, 1)] + [((k & 1), 2) for k in range(200)]}


def long_gap():
    """a line that IDLES past the 16-bit interval (Nate / Wilson 10-28: real buses
    sit idle between bursts, so the saturated interval is in nearly every real
    capture). Two gaps over 0xFFFF cycles: one inside the 16 RAW records (the
    raw interval field saturates) and one after k is chosen (the coded record's
    ESCAPE carries the saturated interval)."""
    segs, lvl = [(1, 60)], 0
    for gap_at, n in ((None, 8), (70000, 12), (90000, 10)):
        if gap_at:
            segs.append((lvl, gap_at))
            lvl ^= 1
        for _ in range(n):
            segs.append((lvl, 50 + RNG.randint(0, 20)))
            lvl ^= 1
    return {5: segs}


def servo(frames=3):
    """v2.1: a servo-shaped line scaled to the bench -- highs of 70,000-130,000 cycles (past the
    16-bit cycle interval) and 200,000-cycle lows, sniffed at s = 5 (tick 32 cycles): every
    interval fits in ticks, and the edges fall on arbitrary cycles inside a tick."""
    segs = [(0, 1000)]
    for _ in range(frames):
        segs += [(1, 70000 + RNG.randint(0, 60000)), (0, 200000 + RNG.randint(0, 97))]
    return {1: segs}


def zero_iv():
    """v2.1: two wires toggling within one tick at s = 4 (16 cycles): the second change of each pair
    lands in the same tick as the first, so its STORED interval is 0 -- legal only with the prescaler."""
    a, b = [(0, 100)], [(0, 103)]
    for k in range(24):
        a += [(1 - (k & 1), 160)]
        b += [(1 - (k & 1), 160)]
    return {2: a, 3: b}


def sat_ticks():
    """v2.1: a gap of 150,000 cycles at s = 1 is 75,000 ticks, past 0xFFFF: the clamp holds in TICKS.
    The 100,000-cycle gap (50,000 ticks) is what clamping in cycles first would cut to 0xFFFF >> 1."""
    segs = [(1, 60)]
    lvl = 0
    for gap in (100000, 150000, 400):
        segs.append((lvl, gap)); lvl ^= 1
        for _ in range(6):
            segs.append((lvl, 300 + RNG.randint(0, 50))); lvl ^= 1
    return {4: segs}


def slow15():
    """v2.1: s = 15 (tick 32,768 cycles): a few edges a handful of ticks apart."""
    return {6: [(0, 5000)] + [((k & 1) ^ 1, 40000 + RNG.randint(0, 60000)) for k in range(6)]}


CASES = [("spi0", spi(0), 0x00), ("spi3", spi(3), 0x00), ("spi0_mask03", spi(0), 0x03),
         ("i2c", i2c(), 0x00), ("uarts_2to1", uarts(), 0x00), ("fast_overrun", fast(), 0x00),
         ("long_gap", long_gap(), 0x00),
         # Wilson 10-29: the BUDGET stop. A QUIET bus (three edges, then nothing)
         # must still end -- on its budget, 2^12 cycles -- and write its status;
         # a busy line must stop mid-stream at 2^13, its later edges unrecorded.
         ("quiet_budget", {3: [(1, 300), (0, 40), (1, 40), (0, 40)]}, 0x00),
         ("budget_mid", {2: [((k & 1), 50) for k in range(1200)]}, 0x00),
         # Wilson 11-04: a budget with bit 5 SET (b = 33, 2^33 cycles) -- after
         # the real-time scaling no case set bud_cfg[5] / pit_bud[5]. The budget
         # never expires inside the run, so the capture stops FULL as spi0 does;
         # a dropped bit 5 would leave b = 1 and stop it on its budget at once.
         ("spi0_b33", spi(0), 0x00),
         # v2.1 (12-09): the prescaler (SNIFF image byte 2 = s)
         ("pre_s5_servo", servo(), 0x00), ("pre_zero_iv", zero_iv(), 0x00),
         ("pre_sat_ticks", sat_ticks(), 0x00), ("pre_s15", slow15(), 0x00)]
#: per-case PIT cycles where a case outlasts NCYC (the long gaps: 160k + bursts)
NCYC_FOR = {"long_gap": 175000, "pre_s5_servo": 1100000, "pre_sat_ticks": 300000, "pre_s15": 600000}
#: per-case budget exponent (SNIFF image byte 1); every other case runs with it off
BUDGET_FOR = {"quiet_budget": 12, "budget_mid": 13, "spi0_b33": 33,
              # v2.1: each prescale case ends on its budget, so its status bytes (byte 2's s) are written
              "pre_s5_servo": 20, "pre_zero_iv": 13, "pre_sat_ticks": 18, "pre_s15": 19}
#: per-case prescale s (SNIFF image byte 2); every other case runs at 0, the v2 capture
PRE_FOR = {"pre_s5_servo": 5, "pre_zero_iv": 4, "pre_sat_ticks": 1, "pre_s15": 15}
#: the cases whose budget must be what stops them (spi0_b33's must NOT be)
BUDGET_STOPS = {"quiet_budget", "budget_mid", "pre_s5_servo", "pre_zero_iv", "pre_sat_ticks", "pre_s15"}


def run(cmd):
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")


#: PE_DEFINES (comma list): defines added to EVERY build of the PIT benches -- the
#: store arm (Wilson 11-07: PE_MEM_LATCH runs the PIT gates on the latch fallback)
ENV_DEFINES = tuple(filter(None, os.environ.get("PE_DEFINES", "").split(",")))


def build(out, defines=(), iverilog=None, extra=()):
    defines = tuple(defines) + ENV_DEFINES
    if SIM == "verilator" and iverilog is None and not extra:
        return vl_build(out, defines)
    r = run([iverilog or tool("iverilog"), "-g2012", "-I", ROOT, "-o", out, "-s", "tb_pit"]
            + ["-D%s" % d for d in defines] + [BENCH] + RTL + list(extra))
    if r.returncode != 0:
        raise RuntimeError("build failed: %s" % (r.stdout + r.stderr)[-400:])


# ---------------------------------------------------------------------------
# PE_SIM=verilator (Wilson 11-05): Verilator is the DEVELOPMENT engine, iverilog
# the certifying one (CI + the lock). Step A: s3_uart 30.6x, s3_modbus 57.9x,
# both byte-identical. The bound (cell-model) arm always stays on iverilog.
# The source tree is SNAPSHOT once per process, at the first build, so a must-
# fire built later in the run never sees an edit made while the gate runs; each
# build is cached by the snapshot's hash + the defines + the Verilator binary.
# ---------------------------------------------------------------------------
SIM = os.environ.get("PE_SIM", "iverilog")
# ⛔ TWO HOSTS (Wilson 11-12, the gcd CI home): on Windows the build and the
# binary run in WSL through `wsl`; on a Linux runner (CI) there is no `wsl`
# and Verilator is native -- the pin comes from PE_VERILATOR (ci/tools.sh
# ruling V), never a bare `verilator` from PATH. Same commands, no WSL hop.
NATIVE = os.name != "nt"
VL = (os.environ.get("PE_VERILATOR") if NATIVE else None) \
    or "/opt/oss-cad-suite-2026-09-30/bin/verilator"     # CI's pinned suite (test.yaml)
VL_FLAGS = ["--binary", "--timing", "-O3", "-j", "16", "-Wno-fatal", "-Wno-lint", "-Wno-style"]
# ⛔ THE RANDOM START-UP ARM (Wilson 11-05, red-team item 1): Verilator is
# 2-state and starts every register at 0, so a MISSING RESET -- a real silicon
# bug -- passes silently until the iverilog lock. PE_VL_XINIT=<seed> builds with
# --x-initial unique and runs with every unreset register (and every memory) at
# random values from that fixed seed; the gate must stay green.
XINIT = os.environ.get("PE_VL_XINIT")
if XINIT:
    VL_FLAGS = VL_FLAGS + ["--x-initial", "unique"]
WSL = [] if NATIVE else ["wsl", "-d", "Ubuntu", "--"]
_SNAP = {}


def wsl_path(p):
    """the path as the Verilator host sees it: /mnt/<drive>/... through WSL,
    unchanged on a native Linux host"""
    if NATIVE:
        return os.path.abspath(p)
    p = os.path.abspath(p).replace("\\", "/")
    return "/mnt/%s%s" % (p[0].lower(), p[2:])


def _snapshot():
    """(hash, WSL path) of a copy of src/ and test/*.v, *.vh, taken once"""
    if not _SNAP:
        import hashlib
        import shutil
        files = sorted([os.path.join("src", f) for f in os.listdir(os.path.join(ROOT, "src"))] +
                       [os.path.join("test", f) for f in os.listdir(HERE) if f.endswith((".v", ".vh"))])
        files = [f for f in files if os.path.isfile(os.path.join(ROOT, f))]
        h = hashlib.sha256()
        for f in files:
            h.update(f.replace("\\", "/").encode() + b"\0" + open(os.path.join(ROOT, f), "rb").read() + b"\0")
        key = h.hexdigest()[:16]
        import tempfile
        d = os.path.join(os.environ.get("PE_VL_SNAP") or (
            os.path.join(tempfile.gettempdir(), "pe_vlsnap") if NATIVE else r"R:\claude_scratch\vlsnap"), key)
        os.makedirs(os.path.dirname(d), exist_ok=True)
        if not os.path.isdir(d):
            tmp = d + ".part%d" % os.getpid()
            for f in files:
                os.makedirs(os.path.join(tmp, os.path.dirname(f)), exist_ok=True)
                shutil.copyfile(os.path.join(ROOT, f), os.path.join(tmp, f))
            try:
                os.rename(tmp, d)
            except OSError:                    # a parallel process made it first
                shutil.rmtree(tmp, ignore_errors=True)
        _SNAP.update(key=key, path=wsl_path(d))
    return _SNAP["key"], _SNAP["path"]


def vl_build(out, defines=(), bench=BENCH, top="tb_pit"):
    defines = tuple(dict.fromkeys(tuple(defines) + ENV_DEFINES))
    """build `top` (tb_pit by default) on Verilator into a WSL-native cache; `out` names the binary"""
    import hashlib
    key, snap = _snapshot()
    bk = hashlib.sha256(("%s|%s|%s|%s|%s|%s" % (key, sorted(defines), VL, VL_FLAGS, bench, top)).encode()).hexdigest()[:16]
    b = "$HOME/vlcache/%s" % bk
    sh = ('set -e; B=%s; if [ ! -x "$B/obj_dir/vtb" ]; then rm -rf "$B.p$$"; mkdir -p "$B.p$$"; '
          'cp -r %s/. "$B.p$$"/; cd "$B.p$$"; %s %s -I. --top-module %s -o vtb %s %s %s '
          '> build.log 2>&1 || { tail -30 build.log; exit 1; }; cd /; '
          'mv -T "$B.p$$" "$B" 2>/dev/null || rm -rf "$B.p$$"; fi; echo "$B/obj_dir/vtb"') % (
        b, snap, VL, " ".join(VL_FLAGS), top, " ".join("-D%s" % d for d in defines), bench, " ".join(RTL))
    host = ["bash", "-c", sh] if NATIVE else ["wsl", "-d", "Ubuntu", "--exec", "bash", "-c", sh]
    r = subprocess.run(host, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise RuntimeError("verilator build failed: %s" % (r.stdout + r.stderr)[-600:])
    with open(out, "w", encoding="ascii") as fh:
        fh.write("VLBIN %s\n" % r.stdout.strip().splitlines()[-1])


def simcmd(args, images):
    """the run's command: vvp on an iverilog build, the WSL binary on a Verilator
    one (paths in the plusargs translated). Both go through sim_run's lookup."""
    with open(args[0], "rb") as fh:
        head = fh.read(6)
    if head != b"VLBIN ":
        return sim_run.vvp(args, images)
    vbin = open(args[0], encoding="ascii").read().split(None, 1)[1].strip()
    plus = []
    for a in args[1:]:
        k, eq, v = a.partition("=")
        plus.append(k + eq + (wsl_path(v) if k in ("+IMG", "+IMG2", "+STIM", "+STIM2", "+OUT", "+MEM") else v))
    if XINIT:
        plus += ["+verilator+rand+reset+2", "+verilator+seed+%d" % int(XINIT)]
    # the arm's identity for the monitor judge: the marker file's name (the
    # cached binary is hash-named, so it would not say which build this is)
    return sim_run.argv(WSL + [vbin] + plus, images, arm=os.path.basename(args[0]))


def sim(vvp, tmp, name, img, stim, vvp_bin=None):
    ip = os.path.join(tmp, "pitcap_%s.hex" % name)
    I.write_image(ip, img)
    sim_run.scratch_image(GEN, ip)
    sp = os.path.join(tmp, "pitcap_%s.stim" % name)
    with open(sp, "w", encoding="ascii", newline="\n") as fh:
        for t, v in stim:
            fh.write("%d %02x\n" % (t, v))
    op = os.path.join(tmp, "pitcap_%s.out" % name)
    args = [vvp, "+IMG=%s" % ip, "+NBYTES=%d" % I.STORE_BYTES, "+STIM=%s" % sp,
            "+OUT=%s" % op, "+NCYC=%d" % NCYC_FOR.get(name[:-2] if name.endswith("_m") else name, NCYC)]
    r = run(simcmd(args, images=[ip]) if vvp_bin is None
            else sim_run.argv([vvp_bin, "-n"] + args, images=[ip]))
    log, mem, lv0 = [], {}, None
    with open(op, encoding="ascii") as fh:
        for ln in fh:
            t = ln.split()
            if t and t[0] == "L":
                lv0 = int(t[1], 16)
            elif t and t[0] == "E":
                log.append((int(t[1]), int(t[2], 16)))
            elif t and t[0] == "M":
                mem[int(t[1])] = int(t[2], 16) if re.fullmatch(r"[0-9a-fA-F]+", t[2]) else -1
    return log, mem, lv0, r.stdout + r.stderr


def compare(log, mem, lv0, name):
    """-> [problem]: every RTL byte against the golden encoding of the log, the
    starting-levels byte against the bench's own view at cycle 0."""
    base = name[:-2] if name.endswith("_m") else name
    pre = PRE_FOR.get(base, 0)
    cap, n, ovf, why = PG.encode(log, PG.budget_cycles(BUDGET_FOR.get(base, 0)), NCYC_FOR.get(base, NCYC), pre)
    probs = []
    for i in range(PG.CAP_BYTES):
        if mem.get(PG.CAP_BASE + i) != cap[i]:
            probs.append("capture byte %d: RTL %s, golden %02x" % (PG.CAP_BASE + i, mem.get(PG.CAP_BASE + i), cap[i]))
            break
    want = PG.status(n, why, pre)
    want[PG.SLV_AT] = lv0
    for a, v in want.items():
        if mem.get(a) != v:
            probs.append("status byte %d: RTL %s, golden %02x" % (a, mem.get(a), v))
    return probs, n, ovf, why


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("PIT CAPTURE -- SNIFF mode, bit for bit against model/pit_capture_golden.py")
    print("=" * 78)
    tmp = tempfile.mkdtemp(prefix="pe_pitcap_")
    probs, whys = [], set()
    vvp = os.path.join(tmp, "pit.vvp")
    # ⭐ THE BOUND STORE (Wilson 11-03): the tapeout config builds pe_store on
    # IHP stock cells (PE_IHP_CELLS, src/pe_cells_ihp.v). One PIT case runs on
    # the generic and on the bound cells, ON THE SAME SIMULATOR (the bound
    # arms' -- gate_store_latch.cells_sim), and the stored bytes must be
    # BYTE-IDENTICAL as well as bit-exact against the golden encoder. No PDK
    # models or a simulator that cannot drive them = COULD NOT RUN, red.
    # ⛔ FIRST, and the gate STOPS red if it cannot run (Wilson 11-05, red-team
    # 2): it used to run last, after minutes of cases, and a simulator that
    # cannot drive the cell models read all -1 without saying so. The probe is
    # gate_store_latch's: a transparent sg13cmos5l_dlhq_1 must read q=1.
    print("  bound store (PE_IHP_CELLS on the PDK's cell models)")
    import gate_store_latch as GSL
    models = GSL.pdk_models()
    civ, cvvp = GSL.cells_sim()
    if models is not None:
        pv = os.path.join(tmp, "probe.v")
        with open(pv, "w", encoding="utf-8") as fh:
            fh.write(GSL.PROBE)
        pb = os.path.join(tmp, "probe.vvp")
        b = run([civ, "-g2012", "-o", pb, "-s", "tb_probe", pv] + models)
        r = run(GSL.cells_run(cvvp, [pb])) if b.returncode == 0 else None
        if r is None or "PROBE q=1" not in r.stdout:
            probs.append("COULD NOT RUN the bound PIT case: %s does not drive the PDK models "
                         "(a transparent sg13cmos5l_dlhq_1 read %s)"
                         % (civ, (r.stdout.strip() if r else "a build failure")[-40:]))
            models = None
    if models is None:
        if not probs:
            probs.append("COULD NOT RUN the bound PIT case: no PDK stdcell models")
    else:
        name, waves, mask = CASES[0]
        got = {}
        for arm, defs, extra in (("generic", [], []),
                                 ("bound", ["PE_IHP_CELLS"], ["src/pe_cells_ihp.v"] + models)):
            bv = os.path.join(tmp, "pit_%s.vvp" % arm)
            try:
                build(bv, defs, civ, extra)
            except RuntimeError as exc:
                probs.append("COULD NOT RUN the bound PIT case (%s build): %s" % (arm, exc))
                break
            got[arm] = sim(bv, tmp, "%s_%s" % (name, arm), sniff_image(mask, BUDGET_FOR.get(name, 0), PRE_FOR.get(name, 0)),
                           waves_to_stim(waves), cvvp)
        if len(got) == 2:
            same = got["generic"][1] == got["bound"][1]
            p = compare(got["bound"][0], got["bound"][1], got["bound"][2], name)[0]
            print("    %-14s on %s: bound %s generic (%d store bytes), %s" % (
                name, os.path.basename(civ), "==" if same else "!=", len(got["bound"][1]),
                "bit-exact" if not p else "*** " + p[0]))
            if not same:
                diff = sorted(a for a in set(got["generic"][1]) | set(got["bound"][1])
                              if got["generic"][1].get(a) != got["bound"][1].get(a))
                probs.append("bound store: %d byte(s) differ from the generic run, first at %s"
                             % (len(diff), diff[:1]))
            probs += ["bound %s: %s" % (name, x) for x in p]
    if probs:
        for p_ in probs:
            print("  *** " + p_)
        print("  GATE pit-capture: FAILED")
        return 1
    print()
    build(vvp)
    for name, waves, mask in CASES:
        log, mem, lv0, raw = sim(vvp, tmp, name, sniff_image(mask, BUDGET_FOR.get(name, 0), PRE_FOR.get(name, 0)), waves_to_stim(waves))
        p, n, ovf, why = compare(log, mem, lv0, name)
        print("  %-14s edges %5d  records %4d  stop %-7s %s" % (name, len(log), n, why,
                                                                    "bit-exact" if not p else "*** " + p[0]))
        if not log:
            p.append("no edge was logged -- the case is vacuous")
        whys.add(why)
        if name == "long_gap":
            # the case is vacuous unless an interval really passes 0xFFFF in BOTH
            # phases: one among the 16 raw records, one among the coded ones
            ivs = [b[0] - a[0] for a, b in zip([(0, 0)] + log, log)]
            if not (any(i > PG.SAT for i in ivs[:PG.N_RAW]) and any(i > PG.SAT for i in ivs[PG.N_RAW:n])):
                p.append("no saturated interval in both the raw and the coded phase -- vacuous")
        if name in PRE_FOR:
            # v2.1 vacuity: each prescale case must exercise what it is named for
            s, ivc = PRE_FOR[name], [b[0] - a[0] for a, b in zip([(0, 0)] + log, log)][:n]
            ivt = [PG.ticks(b[0], s) - PG.ticks(a[0], s) for a, b in zip([(0, 0)] + log, log)][:n]
            need = {"pre_s5_servo": any(c > PG.SAT for c in ivc) and all(i <= PG.SAT for i in ivt),
                    "pre_zero_iv": 0 in ivt,
                    "pre_sat_ticks": any(i > PG.SAT for i in ivt) and any(PG.SAT < c and i <= PG.SAT for c, i in zip(ivc, ivt)),
                    "pre_s15": len(set(ivt)) > 1}[name]
            if not need:
                p.append("the prescale case does not exercise what it is named for -- vacuous")
        if name in BUDGET_STOPS and why != "budget":
            p.append("the budget case stopped on %r, not its budget" % why)
        if name == "spi0_b33" and why != "full":
            p.append("the 2^33 budget case stopped on %r, not FULL" % why)
        if name == "fast_overrun" and why != "overrun":
            p.append("the overrun case stopped on %r, not an overrun" % why)
        probs += ["%s: %s" % (name, x) for x in p]
    # the stop-reason bit is checked in BOTH directions only if both reasons occur
    if not {"overrun", "full", "budget"} <= whys:
        probs.append("the cases stop on %s only -- the stop-reason bit is not checked both ways"
                     % sorted(map(str, whys)))
    print("\n  must-fires")
    for define, what in MUTANTS:
        mv = os.path.join(tmp, "pit_%s.vvp" % define.lower())
        build(mv, [define])
        broke, want = [], MUTANT_CASES[define]
        for name, waves, mask in CASES:
            if name not in want:
                continue
            log, mem, lv0, _raw = sim(mv, tmp, name + "_m", sniff_image(mask, BUDGET_FOR.get(name, 0), PRE_FOR.get(name, 0)),
                                      waves_to_stim(waves))
            if compare(log, mem, lv0, name + "_m")[0]:
                broke.append(name)
        missed = [c for c in want if c not in broke]
        print("    %-18s %-36s %s" % (define, what, ("RED on " + ", ".join(broke)) if not missed
                                     else "*** SURVIVED on %s ***" % ", ".join(missed)))
        if missed:
            probs.append("%s survived on %s" % (define, ", ".join(missed)))
    # v2.1 ruling Q8: the image builder refuses a prescale the chip would not latch (byte 2's high nibble)
    for pre_bad in (16, 0x14, -1):
        try:
            sniff_image(0x01, 0, pre_bad)
            red = False
        except ValueError:
            red = True
        print("    %-18s %-36s %s" % ("Q8 pre=%d" % pre_bad, "SNIFF image refuses a prescale outside 0..15",
                                     "red ok" if red else "*** ACCEPTED ***"))
        if not red:
            probs.append("sniff_image accepted prescale %d (ruling Q8)" % pre_bad)
    if sniff_image(0x01, 0, 15)[2] != 15:
        probs.append("sniff_image did not write prescale 15 to byte 2 (the Q8 control)")
    print()
    for p_ in probs:
        print("  *** " + p_)
    print("  GATE pit-capture: %s" % ("FAILED" if probs else "PASSED"))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
