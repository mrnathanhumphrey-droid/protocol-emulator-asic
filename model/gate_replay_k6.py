"""REPLAY-K6 GATE -- the K6 model (step_b.step_bpr6) against the RTL, field by field, on every push.

⛔⛔ WHY (item 7, 12-07). `model/replay_k6.py` replays an RTL tr_mon trace (+K6COLS) against the
K6 model and checks K6Tag.TagProv every cycle. Until now it ran by hand: 58 RTL-6 traces (agent 1,
a1/pitarea) and 16 hnpf traces (item 6) all GREEN, recorded nowhere a push could break. An RTL or
model change that splits them would go unseen until the next hand run.

EXPORT FROM THE COMMIT UNDER TEST (LN1's rule): every trace is simulated HERE from the checked-out
RTL (tb_arm2 + test/tr_mon.v, +K6COLS) into a fresh temp directory; no stored CSV is replayed.

THE RUNS: run_ftflush's 16 images (the slot buffer's FT flush set) with the edge never / at
2, 5, 10, 30 cycles after arming (uio[0], +PHA), and gate_lane_cert check 26's hnpf image (an FT
ARM whose PC+2 is a no-prefetch word) with the edge on uio[1] (+PHB) never / at 2, 5, 10, 20, 30,
plus +PHA 30. NCYC rows each.

CHECKS (judge):
  1. replay_k6's own self-test (synthetic traces; TagProv judged on them since 7a).
  2. every run: no pe_engine assertion, the trace is NCYC rows, the replay is not refused, no
     field diverges, K6Tag.TagProv holds on every lane every cycle.
  3. summed over the runs, each situation is exercised at least once: FT writebacks, no-swap
     writebacks, tagged issues, flushes, timeouts, TagProv iss fired. Reported, not required:
     survives and TagProv surv (no run reaches a survive -- owed, S6_K6_REPOINT_MAP.md) and
     TagProv ret.
MUST-FIRES (each RED through judge):
  M_RK6_FLIP    a field flipped mid-trace in one real trace (the replay reads the trace)
  M_RK6_NWRAW   the model with the no-swap writeback taken raw (step_b K6_MUT "nw_raw")
  M_RK6_ASSERT  a run with one pe_engine assertion
  M_RK6_VACUOUS the runs with no tagged issue (coverage floor)
Verdict: `GATE replay-k6: PASSED`.
"""
import os
import re
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, "model"), os.path.join(ROOT, "test")]
from toolchain import banner, tool        # noqa: E402
import pe_isa as I                        # noqa: E402
import sim_run                            # noqa: E402
import run_arm2 as A                      # noqa: E402
import run_ftflush as RF                  # noqa: E402
import replay_k6 as R                     # noqa: E402
import step_b as B                        # noqa: E402
import gate_lane_cert as LC               # noqa: E402

GEN = "gate_replay_k6"
NCYC = 4000
PHA_RUNS = (-1, 2, 5, 10, 30)
HNPF_RUNS = [(-1, p) for p in (-1, 2, 5, 10, 20, 30)] + [(30, -1)]
#: required at least once over the runs. "surv" (a fetch surviving its lane's timeout as the kept
#: word) and TagProv `surv` / `ret` are REPORTED, not required: no run here reaches a survive
#: (measured 12-07, 87 runs; owed in docs/S6_K6_REPOINT_MAP.md: a trace built for it).
COUNTS = ("ftw", "nwk", "pet", "flush", "tmo")
FIRED = ("iss",)


def build(out):
    r = A.run([tool("iverilog"), "-g2012", "-I", ROOT, "-o", out, "-s", "tb_arm2", "-s", "tr_mon",
               "-DE=tb_arm2.dut.u_eng", "-DCLK=tb_arm2.clk", A.BENCH, "test/tr_mon.v"] + A.RTL)
    if r.returncode != 0:
        raise SystemExit("*** build failed\n" + (r.stdout + r.stderr)[-800:])


def images(tmp):
    out = {}
    for k in RF.IMAGES:
        out[k] = os.path.join(tmp, "replayk6_%s.hex" % k)
        I.write_image(out[k], RF.image(k))
        sim_run.scratch_image(GEN, out[k])
    out["hnpf"] = os.path.join(tmp, "replayk6_hnpf.hex")
    I.write_image(out["hnpf"], LC._ft_prem_image(I, "hnpf"))
    sim_run.scratch_image(GEN, out["hnpf"])
    return out


def plan(imgs):
    runs = [(k, pha, -1) for k in RF.IMAGES for pha in PHA_RUNS]
    return runs + [("hnpf", pha, phb) for pha, phb in HNPF_RUNS]


def trace(vvp, img, pha, phb, tr):
    args = [vvp, "+IMG=" + img, "+IDLE=1", "+PHA=%d" % pha, "+PHB=%d" % phb,
            "+NCYC=%d" % NCYC, "+PHA_ABS=-1", "+QUIESCENT", "+SLOTSTAT", "+K6COLS",
            "+TRACE=" + tr, "+MAXROWS=%d" % NCYC]
    r = A.run(sim_run.vvp(args, images=[img]))
    return len(re.findall(r"^\s*\*\*\* ASSERT", r.stdout + r.stderr, re.M))


def judge(recs):
    """recs: [(name, asserts, rep)] -> problems (empty = holds)."""
    probs = []
    tot = dict.fromkeys(COUNTS, 0)
    fired = dict.fromkeys(FIRED, 0)
    for name, asserts, rep in recs:
        if asserts:
            probs.append("%s: %d pe_engine assertion(s)" % (name, asserts))
        if rep.get("refused"):
            probs.append("%s: replay refused: %s" % (name, rep["refused"]))
            continue
        if rep["rows"] < NCYC:
            probs.append("%s: trace has %d rows (< %d)" % (name, rep["rows"], NCYC))
        if rep["divergence"]:
            row, bad = rep["divergence"]
            probs.append("%s: diverges at row %d: %s" % (name, row, bad[:3]))
        if rep["tagprov_bad"]:
            probs.append("%s: TagProv fails: first %s" % (name, rep["tagprov_bad"][:3]))
        for c in COUNTS:
            tot[c] += rep["count"][c]
        for c in FIRED:
            fired[c] += rep["fired"][c]
    for c in COUNTS:
        if not tot[c]:
            probs.append("not exercised: %s (0 over %d runs)" % (c, len(recs)))
    for c in FIRED:
        if not fired[c]:
            probs.append("not exercised: TagProv %s never fired" % c)
    return probs


def main():
    print("=" * 78)
    print("REPLAY-K6 GATE -- the K6 model against the RTL, field by field, TagProv every cycle")
    print("=" * 78)
    banner("iverilog", "vvp")
    ok = True
    st = R.self_test()
    print("  replay_k6 self-test: %s" % ("PASSED" if st == 0 else "*** FAILED"))
    ok = ok and st == 0
    tmp = tempfile.mkdtemp(prefix="pe_replayk6_")
    vvp = os.path.join(tmp, "replayk6.vvp")
    build(vvp)
    imgs = images(tmp)
    recs, files = [], []
    for k, pha, phb in plan(imgs):
        name = "%s pha %d phb %d" % (k, pha, phb)
        tr = os.path.join(tmp, "trace_%s_a%d_b%d.csv" % (k, pha, phb))
        na = trace(vvp, imgs[k], pha, phb, tr)
        rep = R.replay_file(tr, imgs[k])
        recs.append((name, na, rep))
        files.append((tr, imgs[k]))
    probs = judge(recs)
    tot = {c: sum(r[2].get("count", {}).get(c, 0) for r in recs) for c in COUNTS + ("surv",)}
    fir = {c: sum(r[2].get("fired", {}).get(c, 0) for r in recs) for c in ("iss", "ret", "surv")}
    print("  %d runs x %d cycles (%d images): %d rows replayed" % (
        len(recs), NCYC, len(imgs), sum(r[2].get("rows", 0) for r in recs)))
    print("  seen: FT writebacks %(ftw)d (no-swap %(nwk)d), tagged issues %(pet)d, flushes "
          "%(flush)d, timeouts %(tmo)d, survives %(surv)d" % tot)
    print("  TagProv fired: iss %(iss)d ret %(ret)d surv %(surv)d (ret, surv reported, not required)"
          % fir)
    for p in probs:
        print("  *** " + p)
    ok = ok and not probs
    print("  --- must-fires: each must go RED ---")
    mf = []
    # M_RK6_FLIP: one real trace, `sel` of lane 0 flipped at its middle row
    tr0, img0 = files[0]
    _m, rows = R.read_trace(tr0)
    mid = len(rows) // 2
    rows[mid]["sel"][0] = not rows[mid]["sel"][0]
    mf.append(("M_RK6_FLIP", judge([("flip", 0, R.replay_file(tr0, img0, rows=rows))])))
    # M_RK6_NWRAW: the model's no-swap writeback taken raw, against every real trace
    B.K6_MUT = "nw_raw"
    try:
        mrec = [(n, 0, R.replay_file(t, i)) for (n, _a, _r), (t, i) in zip(recs, files)]
    finally:
        B.K6_MUT = None
    mf.append(("M_RK6_NWRAW", judge(mrec)))
    # M_RK6_ASSERT: one run carries a pe_engine assertion
    mf.append(("M_RK6_ASSERT", judge([(recs[0][0], 1, recs[0][2])] + recs[1:])))
    # M_RK6_VACUOUS: only the runs with no tagged issue
    mf.append(("M_RK6_VACUOUS", judge([r for r in recs if not r[2]["count"]["pet"]])))
    for name, p in mf:
        print("  must-fire %-14s %s" % (name, ("red  ok -- " + p[0][:70]) if p
                                         else "*** STAYED GREEN"))
        ok = ok and bool(p)
    print()
    print("  GATE replay-k6: %s" % ("PASSED" if ok else "*** FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
