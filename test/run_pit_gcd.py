#!/usr/bin/env python3
"""v2 PIT stage 3 pieces 2-3 bench (Wilson 11-05): the CRC-polynomial GCD and
the init / xorout solver on pe_pit_s12, started AT the GCD (tb_gcd.v) on
PRELOADED stores of decoded messages [len][bytes...] from 128; the whole
16-byte record at 120..135 compared BIT FOR BIT with the frozen golden's
(model/pit_golden.py: crc_poly_gcd_s3_last, io_evidence, crc_init_xorout,
canonical_member -- composed as stage3_rc composes them, with the REASON CODE in
the record's byte 8, bits 3..0; Wilson 11-06: the last message is never
evidence for the polynomial either).

Preloading is the only way to reach the capacity rule -- no real capture can
(<= 314 stored edges, ~157 decoded bytes).

THE SETS:
  * random -- framed traffic over five CRCs plus unframed noise; a third with
    long frames and padding (the capacity rule), duplicates (d = 0) and single
    bit flips mixed in.
  * directed count ties -- ⛔ ON RECORD (Wilson 11-05): 600 random sets never
    reached the count tie-break; a mutant with the count rule FLIPPED passed
    600/600. These 40 sets are two valid groups with the same bit order and the
    same differences used but different counts (the bigger one padded with
    copies of its own first frame), each checked here, before the run, to pick
    the BIGGER group -- so a flipped count rule cannot match. Measured: the
    flipped mutant 0/40.
  * directed solver cases -- each kind checked against the golden before it is
    kept (random sets rarely carry one CRC at two lengths): a kernel class of
    size 2 on a REFLECTED CRC and on a normal one; the second length with
    exactly 2 frames; a corrupted frame in the longer length (io_ok = 0, where
    the clean set solves); the last frame never evidence (io_ok = 0, where one
    more message after it solves); one length only; no init solves.
  * plain solver sets -- one CRC at 2-3 lengths, both bit orders, catalogue and
    random polynomials, one frame in five corrupted at random.
The messages must be untouched up to the record's last write (option (a),
Wilson 11-05: 128..135 are the record's, written LAST): they are checked from
the store as that write starts (tb_gcd's snapshot).
                                                    token: GATE pit-gcd: PASSED
"""
from __future__ import annotations

import os
import random
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from toolchain import banner                # noqa: E402
# ⭐ THE CI SUBSET RUNS ON VERILATOR (Wilson 11-11); `--full` and `--find-kills`
# keep iverilog, the certifying engine at the lock. An explicit PE_SIM wins.
# (Read by run_pit_capture at import, so it is set before that import.)
if "--full" not in sys.argv and "--find-kills" not in sys.argv:
    os.environ.setdefault("PE_SIM", "verilator")
import pe_isa                               # noqa: E402  STORE_BYTES
import run_pit_capture as RP                # noqa: E402
import run_pit_s3 as R3                     # noqa: E402
import pit_s0_golden as S0                  # noqa: E402

G = S0.frozen_model()
BENCH = "test/tb_gcd.v"
DEC_AT = 128
REC_AT = 120
WC = {8: 1, 16: 2, 32: 3}                   # the record's width code
CRCS = [(16, 0x8005, 0xFFFF, 0, True), (8, 7, 0, 0, False), (32, 0x04C11DB7, 0xFFFFFFFF, 0xFFFFFFFF, True),
        (16, 0x1021, 0, 0, False), (16, 0x1021, 0xFFFF, 0, False), None]
N_RANDOM, N_TIE, N_SOLVE, N_EACH = 3000, 40, 600, 8
SEED, TIE_SEED, SOLVE_SEED = 20261105, 20261106, 20261107
#: published Rocksoft polynomials (width, poly) for the solver sets
POLYS = [(8, 0x07), (8, 0x31), (8, 0x9B), (16, 0x8005), (16, 0x1021), (32, 0x04C11DB7)]


def golden_io(msgs):
    """(res, io): the frozen golden's GCD and solver, as stage3 composes them"""
    res = G.crc_poly_gcd_s3_last(msgs)
    if res["status"] != "OK":
        return res, {}
    ev = G.io_evidence(msgs, res)
    return res, G.canonical_member(ev, res, G.crc_init_xorout(ev, res))


def golden_rec(msgs):
    """the 16 record bytes the golden's result implies (wire 0) -- stage3's lines"""
    res, io = golden_io(msgs)
    rec = [1 << 3, 0, 0, min(len(msgs), 255)] + [0] * 12
    if res["status"] == "OK":
        rec[0] |= 1 << 4 | (1 << 6 if res["reflected"] else 0)
        rec[1] = WC[res["width"]] | min(res["frame_len"], 63) << 2
        rec[2] = min(res["diffs_used"], 255)
        rec[4:8] = list(res["poly"].to_bytes(4, "little"))
        if io.get("init") is not None:
            rec[0] |= 1 << 5 | (1 << 7 if io["class_size"] > 1 else 0)
            rec[8:12] = list(io["init"].to_bytes(4, "little"))
            rec[12:16] = list(io["xorout"].to_bytes(4, "little"))
    why = res.get("why") if res["status"] != "OK" else io.get("why") if io.get("init") is None else None
    if why is not None:
        rec[G.WHY3_AT] |= G.WHY3[why]
    return rec, dict(res, io=io)


def random_sets(n, seed):
    rng = random.Random(seed)
    out = []
    for t in range(n):
        msgs = []
        long_ = t % 3 == 2                                  # a third with long frames (capacity)
        for _ in range(rng.randint(1, 4)):
            p = rng.choice(CRCS)
            L = rng.randint(20, 80) if long_ else rng.randint(1, 12)
            for _ in range(rng.randint(1, 8)):
                d = [rng.getrandbits(8) for _ in range(L)]
                msgs.append(R3.frame(d, *p) if p else d + [rng.getrandbits(8) for _ in range(2)])
        if long_:
            msgs += [[rng.getrandbits(8)] for _ in range(rng.randint(0, 40))]
        if rng.random() < 0.3:
            msgs.append(list(rng.choice(msgs)))             # a duplicate: d = 0
        if rng.random() < 0.3:
            m = rng.choice(msgs)
            m[rng.randrange(len(m))] ^= 1 << rng.randrange(8)
        rng.shuffle(msgs)
        while sum(len(m) + 1 for m in msgs) > 384 - (0 if long_ else 200):
            msgs.pop()
        out.append(msgs)
    return out


def tie_sets(n, seed):
    """the directed count ties (see the docstring); every set is checked to
    have teeth before it is kept"""
    rng = random.Random(seed)
    nr = [p for p in CRCS if p and not p[4]]
    out = []
    while len(out) < n:
        pa, pb = rng.choice(nr), rng.choice(nr)
        la, lb = rng.sample(range(2, 13), 2)
        A = [R3.frame([rng.getrandbits(8) for _ in range(la)], *pa) for _ in range(5)]
        A = [A[0]] * rng.randint(2, 4) + A[1:]               # count 6..8, used 4
        B = [R3.frame([rng.getrandbits(8) for _ in range(lb)], *pb) for _ in range(5)]
        if len(A[0]) == len(B[0]):
            continue
        # a 1-byte tail: the last message is never evidence (Wilson 11-06),
        # so without it the group that comes last would lose a member
        tail = [[rng.getrandbits(8)]]
        ra, rb = G.crc_poly_gcd_s3_last(A + tail), G.crc_poly_gcd_s3_last(B + tail)
        if ra["status"] != "OK" or rb["status"] != "OK" or ra["reflected"] or rb["reflected"] \
                or ra["diffs_used"] != rb["diffs_used"]:
            continue
        msgs = (B + A if rng.random() < 0.5 else A + B) + tail  # first appearance both ways
        if G.crc_poly_gcd_s3_last(msgs).get("frame_len") != len(A[0]):
            continue
        out.append(msgs)
    return out


def _crc_set(rng, w, p, refl, lens, counts):
    """frames of one CRC (one init / xorout) at the given data lengths"""
    ini, xo = rng.getrandbits(w), rng.getrandbits(w)
    return [R3.frame([rng.getrandbits(8) for _ in range(L)], w, p, ini, xo, refl)
            for L, c in zip(lens, counts) for _ in range(c)]


def _pick(rng):
    w, p = rng.choice(POLYS)
    if rng.random() < 0.4:
        p = rng.getrandbits(w) | 1
    return w, p


def solve_sets(n, seed):
    """one CRC at 2-3 lengths (one with >= 4 frames, so the GCD finds g),
    shuffled, one in five with a corrupted bit, then a 1-byte open tail"""
    rng = random.Random(seed)
    out = []
    for _ in range(n):
        w, p = _pick(rng)
        lens = rng.sample(range(1, 11), rng.randint(2, 3))
        ms = _crc_set(rng, w, p, rng.random() < 0.5, lens,
                      [rng.randint(4, 5)] + [rng.randint(2, 4) for _ in lens[1:]])
        rng.shuffle(ms)
        if rng.random() < 0.2:
            m = rng.choice(ms)
            m[rng.randrange(len(m))] ^= 1 << rng.randrange(8)
        out.append(ms + [[rng.getrandbits(8)]])
    return out


KINDS = ("kernel2_refl", "kernel2_norm", "second_len_2", "corrupt_long", "last_not_ev", "one_len", "no_solve")


def directed_sets(n, seed):
    """[(kind, msgs)]: n of each kind, each kind checked against the golden"""
    rng = random.Random(seed)
    kinds = {k: [] for k in KINDS}

    def want(kind, ms):
        if len(kinds[kind]) < n:
            kinds[kind].append(ms)

    def solved(ms):
        res, io = golden_io(ms)
        return res["status"] == "OK", io

    for _ in range(200000):
        if all(len(v) >= n for v in kinds.values()):
            break
        w, p = _pick(rng)
        refl = rng.random() < 0.5
        L1, L2 = sorted(rng.sample(range(1, 11), 2))
        base = _crc_set(rng, w, p, refl, [L1, L2], [5, 2])     # the second length: exactly 2 frames
        tail = [[rng.getrandbits(8)]]
        g, io = solved(base + tail)
        if not (g and io.get("init") is not None):
            continue
        want("second_len_2", base + tail)
        if io["class_size"] == 2:
            want("kernel2_refl" if refl else "kernel2_norm", base + tail)
        bad = [list(m) for m in base]                         # a corrupted frame in the longer length
        bad[5][rng.randrange(len(bad[5]))] ^= 1 << rng.randrange(8)
        g2, io2 = solved(bad + tail)
        if g2 and io2.get("init") is None:
            want("corrupt_long", bad + tail)
        g3, io3 = solved(base)                                # no tail: L2's second frame is LAST
        if g3 and io3.get("init") is None:
            want("last_not_ev", base)
        g4, io4 = solved(base[:5] + tail)
        if g4 and io4.get("why") == "one frame length only":
            want("one_len", base[:5] + tail)
        other = base[:5] + _crc_set(rng, w, p, refl, [L2], [2])  # L2 from another (init, xorout)
        g5, io5 = solved(other + tail)
        if g5 and io5.get("why") == "no init solves the two lengths":
            want("no_solve", other + tail)
    thin = [k for k, v in kinds.items() if len(v) < n]
    assert not thin, "directed sets: never came up: %s" % thin
    return [(k, m) for k in KINDS for m in kinds[k]]


def store_image(msgs):
    """(store bytes, end address): the messages length-prefixed from DEC_AT"""
    mem = [0] * pe_isa.STORE_BYTES                  # the store's size from the one encoder
    p = DEC_AT
    for m in msgs:
        mem[p] = len(m)
        mem[p + 1:p + 1 + len(m)] = m
        p += 1 + len(m)
    return mem, p


def write_store(path, mem):
    with open(path, "w", encoding="ascii", newline="\n") as fh:
        fh.write("\n".join("%02x" % b for b in mem) + "\n")


#: ⭐ THE COVERAGE SWEEP'S ARMS (Wilson 11-13: the v2 benches join the sweep,
#: then what is left of the 791 is classified). pe_pit_s12 holds 583 of them
#: and only this bench reaches it alone. The sweep measures REACH; bit-exactness
#: stays judged here. The sets: every directed one (the solver's branches), the
#: ties, every set a must-fire mutant is killed on (BX_LOW / BX_K4), and a
#: seeded few of the random and solve breadth.
COV_DIR = "probe_cov_gcd"
COV_BREADTH = 8


def coverage_arms():
    """[(label, plusargs)] for test/benchset.py; writes each store under COV_DIR."""
    sets, _solver = all_sets()
    kinds = {}
    for i, (k, _m) in enumerate(sets):
        kinds.setdefault(k, []).append(i)
    idx = set(BXLOW_KILLS) | set(BXK4_KILLS)
    for k, ii in kinds.items():
        idx |= set(ii if k not in ("random", "solve") else ii[:COV_BREADTH])
    os.makedirs(os.path.join(ROOT, COV_DIR), exist_ok=True)
    arms = []
    for i in sorted(idx):
        msgs = sets[i][1]
        mem, end = store_image(msgs)
        mp = "%s/g%d.hex" % (COV_DIR, i)
        write_store(os.path.join(ROOT, mp), mem)
        arms.append(("%s%d" % (sets[i][0], i),
                     ["+MEM=" + mp, "+OUT=%s/g%d.out" % (COV_DIR, i), "+END=%x" % end,
                      "+NMSG=%d" % min(len(msgs), 255), "+NCYC=50000000"]))  # clock-ok: tb_gcd's own cycle budget, not a frequency
    return arms


def run_one(args):
    vbin, tmp, i, msgs, ncyc = args
    mem, p = store_image(msgs)
    mp, op = os.path.join(tmp, "g%s.hex" % i), os.path.join(tmp, "g%s.out" % i)
    write_store(mp, mem)
    cmd = RP.simcmd([vbin, "+MEM=" + mp, "+OUT=" + op, "+END=%x" % p, "+NMSG=%d" % min(len(msgs), 255)]
                    + (["+NCYC=%d" % ncyc] if ncyc else []), [])
    r = RP.run(cmd)
    if r.returncode != 0:
        raise RuntimeError("sim failed: %s" % (r.stdout + r.stderr)[-400:])
    # ⛔ the s12 note's assertions (pe_pit_s12) STOP the run: the record is then
    # missing, which is red below -- and the line is reported, never read past
    asrt = "*** ASSERT pe_pit_s12" in (r.stdout + r.stderr)
    got, st, pre = {}, {}, {}
    if os.path.exists(op):
        with open(op, encoding="ascii") as fh:
            for ln in fh:
                t = ln.split()
                if not t:
                    continue
                if t[0] == "M":
                    got[int(t[1])] = int(t[2], 16) if t[2] not in ("xx", "zz") else -1
                elif t[0] == "P":
                    pre[int(t[1])] = int(t[2], 16) if t[2] not in ("xx", "zz") else -1
                elif t[0] == "N":
                    st = dict(kv.split("=") for kv in t[1:])
    want, res = golden_rec(msgs)
    g = [got.get(REC_AT + k, -1) for k in range(16)]
    intact = st.get("snap") == "1" and all(pre.get(a) == mem[a] for a in range(DEC_AT, p))
    good = not record_problems(g, want, st.get("done") == "1", intact, asrt)
    return good, g, want, res, int(st.get("cyc", -1)), intact, asrt


def record_problems(got, want, done, intact, asrt):
    """THE ONE VERDICT (the meta seam): [problem] unless the 16-byte record is the
    golden's, the run reached its end, the messages are intact and no s12
    assertion fired. Used by the clean sets (must be empty) and by the must-fires'
    record arm (must not be) -- stubbed clean, both s12 mutants survive."""
    p = []
    if got != want:
        p.append("record RTL %s, golden %s" % (bytes(max(0, v) for v in got).hex(), bytes(want).hex()))
    if not done:
        p.append("the run did not reach done")
    if not intact:
        p.append("messages clobbered before the record's last write")
    if asrt:
        p.append("a pe_pit_s12 s12 assertion fired")
    return p


#: ⭐ THE s12 NOTE'S MUST-FIRES (Wilson 11-09 correction). Each mutant runs on the
#: sets that reach the divisions and the gcd swap (the solver sets + directed),
#: in TWO arms, so neither requirement is met by the other:
#:   assert  -- built as is: pe_pit_s12's assertion must FIRE on some set;
#:   record  -- built with PE_S12_NOASSERT: the record itself must stop being
#:              bit-exact on some set (an assertion's stop is not a wrong answer).
#: 12-02 (store go): piece 3's datapath is the BYTE ENGINE (a, b, u, v in the
#: store's spare half); the 11-09 note's three mutants went with the datapath
#: they planted faults in (the step flags, the divisor mask, the swap tree).
MUTANTS = [("M_BX_LOW", "the byte engine's writes into 256..383 (no spare-half bit)"),
           ("M_BX_K4", "an upward byte-engine pass a byte short (bit 32)")]
#: PE_GCD_RTL_DIR: build the RTL from another tree (the before/after cycle
#: comparison); PE_GCD_CYCLES: write each set's cycle count there.
RTL_DIR = os.environ.get("PE_GCD_RTL_DIR", ROOT)


def build(vbin, defines=()):
    rtl = [os.path.join(RTL_DIR, f) for f in RP.RTL]
    if RP.SIM == "verilator":
        RP.vl_build(vbin, defines, bench=BENCH, top="tb_gcd")
        return
    r = RP.run([RP.tool("iverilog"), "-g2012", "-I", ROOT, "-o", vbin, "-s", "tb_gcd"]
               + ["-D%s" % d for d in defines] + [BENCH] + rtl)
    if r.returncode != 0:
        raise RuntimeError("build failed: %s" % (r.stdout + r.stderr)[-400:])


#: ⭐ THE CI SUBSET (Wilson 11-11): the full set runs nightly (`--full`) and
#: on iverilog at the lock; CI runs a FIXED subset on Verilator. The subset is
#: (indices into the full list, which is seeded and therefore fixed):
#:   * a fixed sample of the sets whose record M_BX_LOW breaks;
#:   * a fixed sample of the sets whose record M_BX_K4 breaks;
#:   * a fixed random sample of the rest, for breadth.
#: ⛔ THE SUBSET PROVES ITSELF: both mutants must die ON IT, in both arms, every
#: run -- a drift in the set generator that moved the killing sets out of the
#: subset makes the gate red, never quietly weaker.
#: measured 12-02 (Verilator, the record arm on the 656 solver sets): M_BX_LOW
#: breaks 580; 40 of them (random.Random(20261202).sample)
BXLOW_KILLS = [3050, 3055, 3084, 3118, 3126, 3167, 3190, 3194, 3211, 3219, 3232, 3241, 3273, 3275, 3298, 3314, 3315, 3365, 3377, 3393, 3403, 3404, 3428, 3445, 3469, 3474, 3482, 3520, 3535, 3538, 3554, 3584, 3589, 3590, 3621, 3630, 3657, 3672, 3686, 3691]
#: ... M_BX_K4 breaks 78; 40 of them (random.Random(20261202).sample)
BXK4_KILLS = [3055, 3089, 3113, 3135, 3163, 3175, 3185, 3210, 3223, 3234, 3242, 3245, 3249, 3256, 3266, 3270, 3278, 3279, 3281, 3335, 3336, 3346, 3349, 3352, 3358, 3402, 3460, 3526, 3531, 3538, 3542, 3546, 3566, 3573, 3591, 3600, 3612, 3621, 3646, 3658]
N_BREADTH_CI, CI_SEED = 150, 20261111


def all_sets():
    solver = ([("solve", m) for m in solve_sets(N_SOLVE, SOLVE_SEED)] + directed_sets(N_EACH, SOLVE_SEED + 1))
    sets = ([("random", m) for m in random_sets(N_RANDOM, SEED)] + [("tie", m) for m in tie_sets(N_TIE, TIE_SEED)]
            + solver)
    return sets, list(range(len(sets) - len(solver), len(sets)))


def ci_subset(n_sets):
    rng = random.Random(CI_SEED)
    chosen = set(BXLOW_KILLS) | set(BXK4_KILLS)
    rest = [i for i in range(n_sets) if i not in chosen]
    return sorted(chosen | set(rng.sample(rest, N_BREADTH_CI)))


#: ⛔ THE MUST-FIRE ARMS ARE CAPPED (11-12). A mutant that breaks the swap compare
#: (M_LTTREE_NOEQ) can stop the GCD from converging; with no assertion (the
#: record arm) each such set ran tb_gcd's default 50,000,000-cycle cap -- hours
#: per set on iverilog, so `--full` never finished. The arms now run at
#: MUT_CAP_X times the clean pass's own maximum: a set that hits it does not
#: reach done, which record_problems reads as red -- the kill is unchanged,
#: only the wait is bounded. The clean pass keeps the bench default.
MUT_CAP_X = 2


def run_idx(vbin, tmp, sets, idxs, tag, ncyc=None):
    with ThreadPoolExecutor(14) as ex:
        return list(ex.map(run_one, [(vbin, tmp, "%s%d" % (tag, i), sets[i][1], ncyc) for i in idxs]))


def main() -> int:
    mode = "full" if "--full" in sys.argv else "kills" if "--find-kills" in sys.argv else "ci"
    print("PIT stage 3 pieces 2-3: the GCD and the solver (tb_gcd, preloaded stores) vs the frozen golden"
          " [%s]" % {"full": "FULL set", "kills": "--find-kills", "ci": "CI subset"}[mode])
    if RP.SIM == "iverilog":
        banner("iverilog", "vvp")
    tmp = tempfile.mkdtemp(prefix="pe_gcd_")
    sets, solver = all_sets()
    if mode == "kills":
        for define, _what in MUTANTS:
            mv = os.path.join(tmp, "gcd_%s_record.vvp" % define.lower())
            build(mv, [define, "PE_S12_NOASSERT"])
            rr = run_idx(mv, tmp, sets, solver, "k")
            print("KILLS %s %s" % (define, ",".join(str(i) for i, x in zip(solver, rr) if not x[0])))
        return 0
    idxs = list(range(len(sets))) if mode == "full" else ci_subset(len(sets))
    mf_idxs = solver if mode == "full" else idxs
    if mode == "ci" and not (BXLOW_KILLS and BXK4_KILLS):
        print("  *** the CI subset's kill lists are empty -- run --find-kills")
        print("GATE pit-gcd: FAILED")
        return 1
    vbin = os.path.join(tmp, "gcd.vvp")
    build(vbin)
    ok, tot = {}, {}
    cand = refused = cmax = shown = io_ok = kern = asserts = 0
    cycles = []
    rr = run_idx(vbin, tmp, sets, idxs, "c")
    for k, (i, (good, g, want, res, cyc, intact, asrt)) in enumerate(zip(idxs, rr), 1):
        kind = sets[i][0]
        ok[kind] = ok.get(kind, 0) + good
        tot[kind] = tot.get(kind, 0) + 1
        io_ok += res["io"].get("init") is not None
        kern += res["io"].get("class_size", 0) > 1
        cand += res["status"] == "OK"
        refused += res.get("why") == "insufficient store for the GCD"
        asserts += asrt
        cmax = max(cmax, cyc)
        cycles.append("%d %s %d" % (i, kind, cyc))
        if not good and shown < 5:
            shown += 1
            print("  *** %s set %d: RTL %s / golden %s %s%s%s" % (kind, i, bytes(max(0, v) for v in g).hex(),
                  bytes(want).hex(), res.get("why", ""), "" if intact else " (MESSAGES CLOBBERED)",
                  " (pe_pit_s12 ASSERTION FIRED)" if asrt else ""))
    if os.environ.get("PE_GCD_CYCLES"):
        with open(os.environ["PE_GCD_CYCLES"], "w", encoding="ascii", newline="\n") as fh:
            fh.write("\n".join(cycles) + "\n")
    print("  %d sets: %d with a polynomial, %d refused for space, %d with init/xorout (%d kernel classes); "
          "max %d cycles" % (len(idxs), cand, refused, io_ok, kern, cmax))
    for k in tot:
        print("  %-14s %4d / %4d bit-exact" % (k, ok[k], tot[k]))
    good = all(ok[k] == tot[k] for k in tot) and asserts == 0
    if asserts:
        print("  *** pe_pit_s12's s12 assertion fired on %d set(s)" % asserts)
    mcap = MUT_CAP_X * cmax
    print("\n  must-fires (s12 note), on %d sets; cycle cap %d (%dx the clean max)" % (len(mf_idxs), mcap, MUT_CAP_X))
    if cmax <= 0:
        print("  *** the clean pass reported no cycle count -- no cap to set")
        good = False
    for define, what in MUTANTS:
        arms = {}
        for arm, defs in (("assert", [define]), ("record", [define, "PE_S12_NOASSERT"])):
            mv = os.path.join(tmp, "gcd_%s_%s.vvp" % (define.lower(), arm))
            build(mv, defs)
            r2 = run_idx(mv, tmp, sets, mf_idxs, "m%s" % arm, ncyc=mcap if cmax > 0 else None)
            arms[arm] = (sum(1 for x in r2 if x[6]), sum(1 for x in r2 if not x[0]))
        fired = arms["assert"][0] > 0
        broke = arms["record"][1] > 0 and arms["record"][0] == 0
        print("    %-15s %-48s assertion %s (%d sets); record %s (%d sets not bit-exact)"
              % (define, what, "FIRED" if fired else "*** SILENT", arms["assert"][0],
                 "RED" if broke else "*** SURVIVED", arms["record"][1]))
        good = good and fired and broke
    print("GATE pit-gcd: %s" % ("PASSED" if good else "FAILED"))
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
