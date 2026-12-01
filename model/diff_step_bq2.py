"""Differential sign-off: model/step_b.py's step_bq2 against Lean ArmL2.stepBQ2 via #eval.

The two-pin level ARM (Wilson 11-24, "every kind of arming the RTL has goes into the model"; the
park clears it, 11-23): the latch l_arm2 -- an ARM's writeback sets it from mod[0]
(ext["arm2_w"]), the clocked park clears it, otherwise it holds -- on top of step_bpq. Built on
diff_step_bpq (its random state, header and renderer); each case adds a random arm2 latch and the
ARM's mod[0].
Usage: python model/diff_step_bq2.py [N] [SEED] [MUT]   (defaults 1000, 7, none); rc 0 = no
mismatch. MUT plants a fault in the Python side:
  park_keeps   the park leaves l_arm2 as it was
  arm_ignores  an ARM does not latch mod[0]
python model/diff_step_bq2.py --fixed : each planted fault on one hand-built state (an arming
writeback / a park on lane 0, every latch flipped against the right answer): clean 0 mismatches,
planted caught -- deterministic.
Needs the Lean library built (lake build).
"""
import copy, os, random, subprocess, sys, tempfile

WT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(WT, "model"))
import step_b as S  # noqa: E402
import diff_step_bpq as BQ  # noqa: E402
import diff_step_btr as D  # noqa: E402

K = S.K


def render(Q2):
    head, usb = BQ.render(Q2["Q"]).rsplit("|", 1)
    return "|".join([head, ",".join(D.b(Q2["arm2"][l]) for l in range(K)), usb])


def rand_case(rng):
    Q, P, ext = BQ.rand_case(rng)
    Q2 = {"Q": Q, "arm2": [rng.random() < 0.5 for _ in range(K)]}
    ext["arm2_w"] = rng.random() < 0.5
    return Q2, P, ext


def lean_case(i, Q2, P, ext):
    line = BQ.lean_case(i, Q2["Q"], P, ext)

    def rep1(s, a, b):
        assert s.count(a) == 1, (i, a[:60])
        return s.replace(a, b)
    qw = "true" if ext["qual_w"] else "false"
    wnk = " (tb1 %s) (tb1 %s) %s (tn1 %s) (" % (D.lb(ext["wd"]), D.lb(ext["nw"]),
                                               "true" if ext.get("pet") else "false",
                                               D.ln(ext["k"]))
    line = rep1(line, "renderQ (stepBPQ ", "renderQ2 (stepBQ2 ")
    line = rep1(line, "(fun _ => %s)%s{ B := (" % (qw, wnk),
                "(fun _ => %s) (fun _ => %s)%s{ Q := { B := ("
                % (qw, "true" if ext["arm2_w"] else "false", wnk))
    line = rep1(line, " } : EngBQ)) ++ ", " }, arm2 := tb1 %s } : EngBQ2)) ++ "
                % D.lb(Q2["arm2"]))
    return line


# the library root does not import ArmL2 until it is wired at the gate: import it here too
HEADER = "import JLane.ArmL2\n" + BQ.HEADER + r'''def renderQ2 (Q2 : EngBQ2) : String :=
  renderQ Q2.Q ++ "|" ++ csv (lanes.map fun l => rb (Q2.arm2 l))

'''


def planted(mut):
    if mut is None:
        return S.step_bq2

    def f(P, Q2, ext):
        out = S.step_bq2(P, Q2, ext)
        A = Q2["Q"]["B"]["A"]
        x = A["X"]["x"]
        L = range(K)
        pk = [x["st"] == "wb" and l == x["cur"] and bool(ext.get("park", False)) for l in L]
        ar = [S.arms_a(A, l, bool(ext.get("ret", True)), bool(ext.get("is_arm", False))) for l in L]
        a = list(out["arm2"])
        for l in L:
            if mut == "park_keeps" and pk[l]:
                a[l] = Q2["arm2"][l]
            elif mut == "arm_ignores" and ar[l] and not pk[l]:
                a[l] = Q2["arm2"][l]
        return {"Q": out["Q"], "arm2": a}
    return f


def run(cases, step):
    outdir = tempfile.mkdtemp(prefix="diff_step_bq2_")
    src = HEADER + "".join(lean_case(i, *c) for i, c in enumerate(cases))
    path = os.path.join(outdir, "DiffBQ2.lean")
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(src)
    r = subprocess.run(["lake", "env", "lean", path], cwd=os.path.join(WT, "lean", "JLane"),
                       capture_output=True, text=True, encoding="utf-8")
    got = {}
    for line in r.stdout.splitlines():
        if line.startswith("CASE "):
            _, i, rest = line.split(" ", 2)
            got[int(i)] = rest
    if r.returncode != 0 or len(got) != len(cases):
        print("LEAN FAILED (rc %d, %d/%d cases): %s" % (r.returncode, len(got), len(cases),
                                                        (r.stdout + r.stderr)[-1500:]))
        return None
    bad = 0
    for i, (Q2, P, ext) in enumerate(cases):
        py = render(step(P, Q2, ext))
        if py != got[i]:
            bad += 1
            if bad <= 3:
                pf, lf = py.split("|"), got[i].split("|")
                fields = [j for j in range(min(len(pf), len(lf))) if pf[j] != lf[j]]
                print("MISMATCH case %d fields %s: py %s / lean %s"
                      % (i, fields, [pf[j] for j in fields], [lf[j] for j in fields]))
    return bad


def fixed_case(kind):
    """lane 0 at its writeback this cycle (st wb, cur 0, retiring): kind "arm" -- the word is an
    ARM with mod[0] = 1 and lane 0's latch 0 (the ARM must set it); kind "park" -- a clocked park
    with lane 0's latch 1 (the park must clear it)"""
    Q2, P, ext = rand_case(random.Random(3))
    x = Q2["Q"]["B"]["A"]["X"]["x"]
    x["st"], x["cur"] = "wb", 0
    ext["ret"] = True
    Q2["arm2"] = list(Q2["arm2"])
    if kind == "arm":
        ext.update(is_arm=True, park=False, arm2_w=True)
        Q2["arm2"][0] = False
    else:
        ext.update(is_arm=False, park=True, arm2_w=False)
        Q2["arm2"][0] = True
    return Q2, P, ext


def main_fixed():
    ok = True
    for kind, mut in (("arm", "arm_ignores"), ("park", "park_keeps")):
        case = fixed_case(kind)
        clean = run([copy.deepcopy(case)], planted(None))
        bad = run([copy.deepcopy(case)], planted(mut))
        good = clean == 0 and bad == 1
        ok = ok and good
        print("l_arm2 fixed case %-4s: clean %s mismatch(es), planted %-11s %s -> %s"
              % (kind, clean, mut, bad, "CAUGHT" if good else "FAILED"))
    return 0 if ok else 1


def main():
    if "--fixed" in sys.argv:
        return main_fixed()
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    mut = sys.argv[3] if len(sys.argv) > 3 else None
    rng = random.Random(seed)
    cases = [rand_case(rng) for _ in range(n)]
    bad = run(cases, planted(mut))
    if bad is None:
        return 2
    narm = sum(1 for Q2, P, ext in cases if any(
        S.arms_a(Q2["Q"]["B"]["A"], l, bool(ext.get("ret", True)), bool(ext.get("is_arm")))
        for l in range(K)))
    npark = sum(1 for Q2, P, ext in cases if Q2["Q"]["B"]["A"]["X"]["x"]["st"] == "wb"
                and ext.get("park"))
    print("differential step_bq2 vs Lean stepBQ2%s: %d cases, %d mismatches (%d arming, %d parks)"
          % (" [planted %s]" % mut if mut else "", n, bad, narm, npark))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
