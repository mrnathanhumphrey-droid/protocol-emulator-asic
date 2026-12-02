"""run_symgen -- the symbol generator (Wilson 11-17, option (c) K = 4), judged
cycle for cycle against its golden model (test/symgen_model.py).

Lane 0 owns the generator (header FLAG_SYMGEN). Its program: SYMDEF's three
config words, then one SER per byte (pin A = uio[0], pin B = uio[1], 8 bits,
delay = the byte time B), then a park. tb_pair feeds TX queue 0 with
A5 3C 96 0F. The model runs the same config on the same bytes with a load every
B cycles; the RTL's uio[1:0] waveform, from its first change away from the idle
levels, must equal the model's from its own, through the frame and the underrun
back to idle.

Configurations (each a table instance from the 11-17 study):
  ws2812     pulse width: 4 slots of 19, A = HIGH, D, LOW, LOW
  manch      10BASE-T Manchester: 2 half-bits of 3, A = ~D, D; B the complement
  nrzi       NRZI (spare code TOGGLE-if-~D): one slot of 5, idle A = 1
  biphase    biphase-mark (spare codes TOGGLE, TOGGLE-if-D): 2 halves of 3
  spi_dirty1 the data-phase case, SPI mode 1: data one cycle before the clock edge
Must-fire: M_SG_NOSPARE reads the spare codes 5-7 as HOLD; nrzi and biphase
must go red.

T9 (RTL-10, the symbol generator latency): the arms above align the RTL on its first
edge, so they cannot see the START LATENCY. The lat_* arms send ONE SER (A5) at the
extremes -- LAT 1 and 255 against slot lengths 1 and 63, K = 1 and 4 -- and judge the
first edge ABSOLUTELY: tb_pair's +SGLD prints the load strobe (SG, the cycle after the
SER's dispatch) and the first edge must land exactly SG + LAT + LAT_PIPE (the generator
starts LAT edges after it samples the load, + 1 for the engine's pin register), then
match the model cycle for cycle through the byte and back to idle (the first slot of
the first byte included). Must-fire M_SG_LAT_LONG (the countdown loaded with LAT, not
LAT - 1): every lat_* arm red one cycle late, the aligned arms still green.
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
import symgen_model as M                # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

BENCH = "test/tb_pair.v"
RTL = ["src/pe_engine.v", "src/pe_store.v", "src/project.v"]
GEN = "run_symgen"
PA, PB = 0, 1                       # uio[0], uio[1]
FEED = (0xA5, 0x3C, 0x96, 0x0F)     # tb_pair's +FEED=1 bytes (host_feed.vh)
T_SYMDEF = 40                       # lane 0's header period: SYMDEF's delay
LAT = 8                             # the start latency (>= J + 1 with lanes 1-4 parked)

CFGS = {
    "ws2812": M.ws2812(19),
    "manch": M.manchester(),
    "nrzi": M.nrzi(5),
    "biphase": M.biphase_mark(3),
    "spi_dirty1": M.spi_dirty(1, 30),
}
SPARE = ("nrzi", "biphase")          # the arms that use codes 5-7
#: T9: the single-SER latency arms (name -> config), judged by lat_judge
LAT_CASES = {
    "lat1_len1": M.Cfg([1], [M.D], [M.LOW], lat=1),
    "lat1_len63": M.Cfg([63], [M.D], [M.ND], lat=1),
    "lat255_len1": M.Cfg([1] * 4, [M.HIGH, M.D, M.LOW, M.LOW], [M.LOW] * 4, lat=255),
    "lat255_len63": M.Cfg([63] * 4, [M.HIGH, M.D, M.LOW, M.LOW],
                          [M.LOW, M.HIGH, M.HOLD, M.LOW], lat=255),
}
LAT_BYTE = FEED[0]                  # the one byte a lat_* arm sends
LAT_PIPE = 2                        # SG -> first edge = LAT + 2 (derived; measured 12-02)
MUTANTS = [("M_SG_NOSPARE", "the spare codes 5-7 read as HOLD", SPARE),
           ("M_SG_LAT_LONG", "the start latency one cycle long", tuple(LAT_CASES))]


def cfg_with_lat(c):
    c.lat = LAT
    return c


def image(c, second_owner=False, mode=1, nopin=False, extra=()):
    """`mode`: the owner lane's drive class (0 = open-drain: it names its own pin as
    the clock, the unclocked load rule). `nopin`: the FIRST SER names PIN_NONE for both
    pins (pe_isa's PIN_NONE table refuses it: the coverage sweep plants it at load).
    `extra`: words after the three SYMDEF words (the coverage sweep's mod-3 arm)."""
    l0 = I.ACT_BASE
    prog = I.act_symdef(c.lens, c.code_a, c.code_b, c.idle_a, c.idle_b, c.lat) + list(extra)
    b = c.byte_cycles
    prog += [I.act_ser(PA, PB, c.nbits, b) for _ in FEED]
    if nopin:
        prog[len(prog) - len(FEED)] = I.act_ser(I.PIN_NONE, I.PIN_NONE, c.nbits, b)
    lp = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    order = I.ORDER_MSB if c.msb else I.ORDER_LSB
    hdrs = [I.hdr(PA, PA if mode == 0 else I.PIN_NONE, mode, T_SYMDEF, I.FLAG_SYMGEN,
                  2 * T_SYMDEF, 3 * T_SYMDEF, l0, order=order)]
    for n in range(1, I.N_LANES):
        fl = I.FLAG_SYMGEN if (second_owner and n == 1) else 0
        hdrs.append(I.hdr(n + 2, n + 2, 0, 500, fl, 200, 240, lp))
    return I.join_image(hdrs, prog)


def lat_image(c):
    """T9: lane 0's SYMDEF words, then ONE SER (8 bits, its delay the byte time capped at
    the 10-bit field: nothing follows it), then a park"""
    l0 = I.ACT_BASE
    prog = I.act_symdef(c.lens, c.code_a, c.code_b, c.idle_a, c.idle_b, c.lat)
    prog += [I.act_ser(PA, PB, c.nbits, min(c.byte_cycles, (1 << I.DLY_W) - 1))]
    lp = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    hdrs = [I.hdr(PA, I.PIN_NONE, 1, T_SYMDEF, I.FLAG_SYMGEN, 2 * T_SYMDEF, 3 * T_SYMDEF,
                  l0, order=I.ORDER_MSB if c.msb else I.ORDER_LSB)]
    for n in range(1, I.N_LANES):
        hdrs.append(I.hdr(n + 2, n + 2, 0, 500, 0, 200, 240, lp))
    return I.join_image(hdrs, prog)


def lat_judge(name, c, out, ncyc):
    """[problem], measured: T9 on one lat_* run. The first edge away from idle lands
    exactly SG + LAT + LAT_PIPE; from there the pins equal the model's (one load at 0,
    whose own first change is at LAT + 1) for the byte plus 2 bit times."""
    sg = [int(x) for x in re.findall(r"^SG (\d+)$", out, re.M)]
    m = re.search(r"^FLT cfg=(\d) ovr=(\d)$", out, re.M)
    if not m or (m.group(1), m.group(2)) != ("0", "0"):
        return ["%s: faults %s" % (name, m.group(0) if m else "no FLT line")], None
    if len(sg) != 1:
        return ["%s: %d load strobes, want 1" % (name, len(sg))], None
    ev = [(int(t), oe, o) for t, oe, o in re.findall(r"^EV (\d+) (\d\d) (\d\d)$", out, re.M)]
    cur, j, rw, drv0 = ("00", "00"), 0, [], None
    for t in range(ncyc):
        while j < len(ev) and ev[j][0] <= t:
            cur = (ev[j][1], ev[j][2])
            j += 1
        if drv0 is None and cur[0] == "11":
            drv0 = t
        rw.append((int(cur[1][1]), int(cur[1][0])))
    idle = (c.idle_a, c.idle_b)
    t_r = first_change(rw, idle, drv0) if drv0 is not None else None
    mo, _und, ovr = M.run(c, {0: LAT_BYTE}, c.lat + c.byte_cycles + 4 * c.bit_cycles + 10)
    mw = [(a, b) for a, b, _r in mo]
    t_m = first_change(mw, idle)
    if t_r is None or t_m != c.lat + 1:
        return ["%s: first edge RTL %s, model %s (want the model's at LAT + 1 = %d)"
                % (name, t_r, t_m, c.lat + 1)], None
    lat = t_r - sg[0]
    probs = []
    if lat != c.lat + LAT_PIPE:
        probs.append("%s: first edge %d cycles after the load strobe, want LAT + %d = %d"
                     % (name, lat, LAT_PIPE, c.lat + LAT_PIPE))
    n = c.byte_cycles + 2 * c.bit_cycles
    k = next((k for k in range(n) if rw[t_r + k] != mw[t_m + k]), None)
    if k is not None:
        probs.append("%s: cycle +%d after the first edge: RTL A,B = %s, model %s"
                     % (name, k, rw[t_r + k], mw[t_m + k]))
    if ovr:
        probs.append("%s: the model overran" % name)
    return probs, lat


def lat_all(vvp, tmp):
    """T9: every lat_* arm -> (problems, {name: (problems, measured latency)})"""
    probs, rep = [], {}
    for name, c in LAT_CASES.items():
        p = os.path.join(tmp, "symgen_%s.hex" % name)
        if not os.path.isfile(p):
            I.write_image(p, lat_image(c))
            sim_run.scratch_image(GEN, p)
        ncyc = 400 + c.lat + 2 * c.byte_cycles
        r = run(sim_run.vvp([vvp, "+IMG=%s" % p, "+FEED=1", "+SGLD", "+NCYC=%d" % ncyc],
                            images=[p]))
        out = r.stdout + r.stderr
        pr, lat = lat_judge(name, c, out, ncyc) if "END" in out else (
            ["%s: the bench did not finish" % name], None)
        rep[name] = (pr, lat)
        probs += pr
    return probs, rep


def run(cmd):
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")


def build(out, defines=()):
    r = run([tool("iverilog"), "-g2012", "-I", ROOT, "-o", out, "-s", "tb_pair"]
            + ["-D%s" % d for d in defines] + [BENCH] + RTL)
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (out, (r.stdout + r.stderr)[-400:]))


#: the refusal / fault arms: name -> (what, expected (config_err, overrun))
FAULTS = {
    # a refusal sets config_err AND the sticky fault, as every refusal does
    "nonowner": ("SER on lane 1, which does not own the generator", (1, 1)),
    "busy": ("SYMDEF while the generator holds a byte", (1, 1)),
    "overrun": ("three SERs 50 cycles apart against a 608-cycle byte", (0, 1)),
}


def fault_image(kind, clean=False):
    """ws2812's config on owner lane 0, then the fault: a non-owner SER (lane 1),
    a SYMDEF right after a SER, or SERs faster than the byte time. `clean`
    (nonowner only): lane 1's SER is a LEVEL on PIN_NONE instead -- the admissible
    twin the coverage sweep loads, the SER planted at load (test/imgpatch.vh)."""
    c = cfg_with_lat(M.ws2812(19))
    l0 = I.ACT_BASE
    prog = I.act_symdef(c.lens, c.code_a, c.code_b, c.idle_a, c.idle_b, c.lat)
    if kind == "busy":
        prog += [I.act_ser(PA, PB, 8, c.byte_cycles)] + I.act_symdef(
            c.lens, c.code_a, c.code_b, c.idle_a, c.idle_b, c.lat)[:1]
    elif kind == "overrun":
        prog += [I.act_ser(PA, PB, 8, 50) for _ in range(3)]
    lp = l0 + len(prog) * I.ACT_BYTES
    prog.append(I.act(I.OP_REARM, 0, 0, 500))
    l1 = lp + I.ACT_BYTES
    if kind == "nonowner":
        w1 = (I.act(I.OP_LEVEL, I.PIN_NONE, 0, c.byte_cycles) if clean
              else I.act_ser(PA, PB, 8, c.byte_cycles))
        prog += [w1, I.act(I.OP_REARM, 0, 0, 500)]
    hdrs = [I.hdr(PA, I.PIN_NONE, 1, T_SYMDEF, I.FLAG_SYMGEN, 2 * T_SYMDEF, 3 * T_SYMDEF,
                  l0, order=I.ORDER_MSB)]
    for n in range(1, I.N_LANES):
        base = l1 if (kind == "nonowner" and n == 1) else lp
        hdrs.append(I.hdr(n + 2, n + 2, 1 if base == l1 else 0, 500, 0, 200, 240, base))
    return I.join_image(hdrs, prog)


def two_owner_image():
    """manch's image with lane 1 ALSO flagged FLAG_SYMGEN, built by the encoder"""
    return image(cfg_with_lat(M.manchester()), second_owner=True)


def faults(vvp, img, ncyc=3000):
    r = run(sim_run.vvp([vvp, "+IMG=%s" % img, "+FEED=1", "+NCYC=%d" % ncyc], images=[img]))
    m = re.search(r"^FLT cfg=(\d) ovr=(\d)$", r.stdout + r.stderr, re.M)
    return (int(m.group(1)), int(m.group(2))) if m else None


def rtl_wave(vvp, img, ncyc):
    """per-cycle (a, b) of uio[0] / uio[1] from tb_pair's change events, and
    whether both pins were driven at every change after the first SER."""
    r = run(sim_run.vvp([vvp, "+IMG=%s" % img, "+FEED=1", "+NCYC=%d" % ncyc], images=[img]))
    out = r.stdout + r.stderr
    m = re.search(r"^FLT cfg=(\d) ovr=(\d)$", out, re.M)
    if m and (m.group(1), m.group(2)) != ("0", "0"):
        return [], True, "a clean configuration raised a fault: " + m.group(0)
    ev = [(int(c), oe, o) for c, oe, o in re.findall(r"^EV (\d+) (\d\d) (\d\d)$", out, re.M)]
    cur, j, w = ("00", "00"), 0, []
    for c in range(ncyc):
        while j < len(ev) and ev[j][0] <= c:
            cur = (ev[j][1], ev[j][2])
            j += 1
        w.append(cur)
    return w, ("END" in out), out[-300:]


def first_change(seq, idle, start=0):
    for t in range(start, len(seq)):
        if seq[t] != idle:
            return t
    return None


def judge(name, c, w):
    """[problem]: the RTL's driven waveform from its first change away from idle
    equals the model's from its own, for the frame plus 2 bit times of idle."""
    b = c.byte_cycles
    loads = {k * b: v for k, v in enumerate(FEED)}
    ncyc = c.lat + len(FEED) * b + 4 * c.bit_cycles + 10
    mo, _und, ovr = M.run(c, loads, ncyc)
    mw = [(a, bb) for a, bb, _r in mo]
    idle = (c.idle_a, c.idle_b)
    drv = [t for t, (oe, _o) in enumerate(w) if oe == "11"]
    if not drv:
        return ["%s: the generator never drove uio[1:0] (no SER reached it?)" % name]
    rw = [(int(o[1]), int(o[0])) for _oe, o in w]
    t_r = first_change(rw, idle, drv[0])
    t_m = first_change(mw, idle)
    if t_r is None or t_m is None:
        return ["%s: no waveform (RTL first change %s, model %s)" % (name, t_r, t_m)]
    n = min(len(FEED) * b + 2 * c.bit_cycles, len(mw) - t_m, len(rw) - t_r)
    for k in range(n):
        if rw[t_r + k] != mw[t_m + k]:
            return ["%s: cycle +%d after the first edge: RTL A,B = %s, model %s (RTL edge at %d)"
                    % (name, k, rw[t_r + k], mw[t_m + k], t_r)]
    if ovr:
        return ["%s: the model overran (the test's loads are too fast)" % name]
    return []


#: THE COVERAGE SWEEP'S symbol-generator ARMS (11-20): this gate's own cases on tb_pair --
#: the five configs and the three fault images -- so the generator's lines are reached
#: in the sweep and not only here. The sweep measures REACH; the waveforms and the
#: (config_err, overrun) verdicts stay judged by this runner.
COV_DIR = "probe_cov_symgen"


def coverage_arms():
    """[(label, plusargs)] for test/benchset.py's tb_pair; images under COV_DIR,
    "symgen_"-prefixed (the image universe keys images by name)."""
    os.makedirs(os.path.join(ROOT, COV_DIR), exist_ok=True)
    out = []
    for name, c0 in CFGS.items():
        c = cfg_with_lat(c0)
        f = "%s/symgen_%s.hex" % (COV_DIR, name)
        I.write_image(os.path.join(ROOT, f), image(c))
        sim_run.cov_image("run_symgen", os.path.join(ROOT, f))
        ncyc = 400 + c.lat + len(FEED) * c.byte_cycles + 8 * c.bit_cycles
        out.append(("sg_" + name, ["+IMG=" + f, "+FEED=1", "+NCYC=%d" % ncyc]))
    for kind in FAULTS:
        f = "%s/symgen_f_%s.hex" % (COV_DIR, kind)
        # the non-owner refusal: its CLEAN twin on disk, the SER planted as tb_pair
        # loads it (a refused image cannot be a sweep arm's +IMG: gate_admissible_
        # images' HDR check); it retires nothing (config_err first): QUIESCENT
        nonown = kind == "nonowner"
        I.write_image(os.path.join(ROOT, f), fault_image(kind, clean=nonown))
        sim_run.cov_image("run_symgen", os.path.join(ROOT, f))
        q = (I.patch_plusargs(fault_image(kind, clean=True), fault_image(kind))
             + ["+QUIESCENT"]) if nonown else []
        out.append(("sg_f_" + kind, ["+IMG=" + f, "+FEED=1", "+NCYC=3000"] + q))
    # 11-20 (gate_coverage 3395, 4334, 4603/4604/4612/4613, 5007), all on ws2812's
    # config: SERs with no host byte queued (no +FEED: the underrun), an open-drain
    # owner lane, a SYMDEF word with mod 3 (no config word: the config case's
    # `default`), and two refusals planted at load on the clean image (imgpatch.vh;
    # a refused image cannot be in the universe): a SER on PIN_NONE (pe_isa's
    # PIN_NONE table; the generator drives no pin) and a second owner lane
    c = cfg_with_lat(M.ws2812(19))
    ncyc = 400 + c.lat + len(FEED) * c.byte_cycles + 8 * c.bit_cycles
    ws = "%s/symgen_ws2812.hex" % COV_DIR
    out.append(("sg_nofeed", ["+IMG=" + ws, "+NCYC=%d" % ncyc]))
    mod3 = I._pack(I.SYMDEF_FIELDS, (I.OP_SYMDEF, 0, 3), I.ACT_BYTES)
    for k, img in (("od", image(c, mode=0)), ("mod3", image(c, extra=[mod3]))):
        f = "%s/symgen_x_%s.hex" % (COV_DIR, k)
        I.write_image(os.path.join(ROOT, f), img)
        sim_run.cov_image("run_symgen", os.path.join(ROOT, f))
        out.append(("sg_" + k, ["+IMG=" + f, "+FEED=1", "+NCYC=%d" % ncyc]))
    out.append(("sg_nopin", ["+IMG=" + ws, "+FEED=1", "+NCYC=%d" % ncyc]
                + I.patch_plusargs(image(c), image(c, nopin=True))))
    out.append(("sg_f_owner2", ["+IMG=" + ws, "+FEED=1", "+NCYC=3000", "+QUIESCENT"]
                + I.patch_plusargs(image(c), image(c, second_owner=True))))
    return out


def run_all(vvp, tmp, tag=""):
    probs, rep = [], {}
    for name, c0 in CFGS.items():
        c = cfg_with_lat(c0)
        p = os.path.join(tmp, "symgen_%s.hex" % name)
        if not os.path.isfile(p):
            I.write_image(p, image(c))
            sim_run.scratch_image(GEN, p)
        ncyc = 400 + c.lat + len(FEED) * c.byte_cycles + 8 * c.bit_cycles
        w, ended, tail = rtl_wave(vvp, p, ncyc)
        if ended and not w:
            probs.append("%s: %s" % (name, tail))
            rep[name] = [tail]
            continue
        if not ended:
            probs.append("%s: the bench did not finish: %s" % (name, tail))
            continue
        pr = judge(name, c, w)
        rep[name] = pr
        probs += pr
    return probs, rep


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("SYMGEN -- the symbol generator against its golden model, cycle for cycle")
    print("=" * 78)
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_symgen_")
    if True:
        vvp = os.path.join(tmp, "symgen.vvp")
        build(vvp)
        p, rep = run_all(vvp, tmp)
        for name in CFGS:
            r = rep.get(name)
            print("    %-11s %s" % (name, "matches the model" if r == [] else
                                    ("*** %s" % r[0]) if r else "*** not judged"))
        probs += p
        print("\n  T9 (RTL-10): the start latency and the slot extremes, one SER, judged absolutely")
        lp, lrep = lat_all(vvp, tmp)
        for name, c in LAT_CASES.items():
            pr, lat = lrep[name]
            print("    %-12s LAT %3d, K %d, len %2d: first edge SG + %s (want %d); %s"
                  % (name, c.lat, len(c.lens), c.lens[0], lat, c.lat + LAT_PIPE,
                     "then the model, cycle for cycle" if not pr else "*** " + pr[0]))
        probs += lp
        print("\n  the faults (RTL) and the refusals (pe_isa)")
        for kind, (what, want) in FAULTS.items():
            fp = os.path.join(tmp, "symgen_f_%s.hex" % kind)
            img = fault_image(kind)
            I.write_image(fp, img)
            sim_run.scratch_image(GEN, fp)
            got = faults(vvp, fp)
            ok = got == want
            print("    %-9s %-52s (cfg_err, overrun) = %s %s"
                  % (kind, what, got, "ok" if ok else "*** want %s" % (want,)))
            if not ok:
                probs.append("fault arm %s: got %s, want %s" % (kind, got, want))
            if kind == "nonowner":
                sp = I.symgen_problems(img)
                print("    %-9s %-52s %s" % ("", "pe_isa on the same image",
                                           "refused" if sp else "*** ACCEPTED"))
                if not sp:
                    probs.append("pe_isa accepted SER on a non-owner lane")
        sp2 = I.symgen_problems(two_owner_image())
        print("    %-9s %-52s %s" % ("2owners", "FLAG_SYMGEN on two lanes (pe_isa)",
                                   "refused" if sp2 else "*** ACCEPTED"))
        if not sp2:
            probs.append("pe_isa accepted two FLAG_SYMGEN owners")
        for name, c0 in CFGS.items():
            sp3 = I.symgen_problems(image(cfg_with_lat(c0)))
            if sp3:
                probs.append("pe_isa refused the valid %s image: %s" % (name, sp3))
        print("\n  must-fires")
        for d, what, arms in MUTANTS:
            mv = os.path.join(tmp, "symgen_%s.vvp" % d)
            build(mv, [d])
            _mp, mrep = run_all(mv, tmp)
            _lp, lrep = lat_all(mv, tmp)
            mrep.update({k: v[0] for k, v in lrep.items()})
            red = [a for a in arms if mrep.get(a)]
            print("    %-14s %-36s %s" % (d, what, ("RED on %s" % ", ".join(red)) if red
                                         else "*** SURVIVED"))
            if sorted(red) != sorted(arms):
                probs.append("%s survived on %s" % (d, sorted(set(arms) - set(red))))
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE symgen: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
