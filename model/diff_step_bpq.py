"""Differential sign-off: model/step_b.py's step_bpq against Lean ArmQ.stepBPQ via #eval.

QUAL (11-24, Wilson's park ruling 11-23): the latch l_armqual -- an ARM's writeback sets it from
count[1] (ext["qual_w"]), the clocked park clears it, otherwise it holds -- on top of step_bpr.
Built on diff_step_bpr (its random state, header and renderer); each case adds a random QUAL
latch and the ARM's count[1].
Signed off 11-24: 1000 cases (seed 7), 0 mismatches (106 parks, 51 of them on a lane latched
QUAL; 105 arming). Planted, each caught: park_keeps (51/1000), arm_ignores (38), arm_clears (39).
Usage: python model/diff_step_bpq.py [N] [SEED] [MUT]   (defaults 1000, 7, none); rc 0 = no
mismatch. MUT plants a fault in the Python side and must produce mismatches:
  park_keeps  the park leaves QUAL as it was
  arm_ignores an ARM does not latch count[1]
  arm_clears  an ARM clears QUAL whatever count[1]
Needs the Lean library built (lake build).
"""
import os, random, subprocess, sys, tempfile

WT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(WT, "model"))
import step_b as S  # noqa: E402
import diff_step_bpr as DP  # noqa: E402
import diff_step_btr as D  # noqa: E402

K = S.K


def render(Q):
    head, usb = DP.render(Q["B"]).rsplit("|", 1)   # the Lean line ends with the usb flag
    return "|".join([head, ",".join(D.b(Q["qual"][l]) for l in range(K)), usb])


def rand_case(rng):
    B, P, ext = DP.rand_case(rng)
    Q = {"B": B, "qual": [rng.random() < 0.5 for _ in range(K)]}
    ext["qual_w"] = rng.random() < 0.5
    return Q, P, ext


def lean_case(i, Q, P, ext):
    line = DP.lean_case(i, Q["B"], P, ext)

    def rep1(s, a, b):
        assert s.count(a) == 1, (i, a[:60])
        return s.replace(a, b)
    # stepBPQ takes qualW after hdW, before wd nw k, and an EngBQ for the EngBP
    wnk = " (tb1 %s) (tb1 %s) %s (tn1 %s) (" % (D.lb(ext["wd"]), D.lb(ext["nw"]),
                                                   "true" if ext.get("pet") else "false",
                                                   D.ln(ext["k"]))
    line = rep1(line, "renderB (stepBPR ", "renderQ (stepBPQ ")
    line = rep1(line, wnk, " (fun _ => %s)%s{ B := (" % ("true" if ext["qual_w"] else "false",
                                                        wnk))
    line = rep1(line, " : EngBP)) ++ ", " : EngBP), qual := tb1 %s } : EngBQ)) ++ "
                % D.lb(Q["qual"]))
    return line


HEADER = DP.HEADER + r'''def renderQ (Q : EngBQ) : String :=
  renderB Q.B ++ "|" ++ csv (lanes.map fun l => rb (Q.qual l))

'''


def planted(mut):
    if mut is None:
        return S.step_bpq
    def f(P, Q, ext):
        out = S.step_bpq(P, Q, ext)
        x = Q["B"]["A"]["X"]["x"]
        L = range(K)
        pk = [x["st"] == "wb" and l == x["cur"] and bool(ext.get("park", False)) for l in L]
        ar = [S.arms_a(Q["B"]["A"], l, bool(ext.get("ret", True)), bool(ext.get("is_arm", False)))
              for l in L]
        q = list(out["qual"])
        for l in L:
            if mut == "park_keeps" and pk[l]:
                q[l] = Q["qual"][l]
            elif mut == "arm_ignores" and ar[l] and not pk[l]:
                q[l] = Q["qual"][l]
            elif mut == "arm_clears" and ar[l] and not pk[l]:
                q[l] = False
        return {"B": out["B"], "qual": q}
    return f


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    mut = sys.argv[3] if len(sys.argv) > 3 else None
    step = planted(mut)
    outdir = tempfile.mkdtemp(prefix="diff_step_bpq_")
    rng = random.Random(seed)
    cases = [rand_case(rng) for _ in range(n)]
    src = HEADER + "".join(lean_case(i, *c) for i, c in enumerate(cases))
    path = os.path.join(outdir, "DiffBPQ.lean")
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(src)
    r = subprocess.run(["lake", "env", "lean", path], cwd=os.path.join(WT, "lean", "JLane"),
                       capture_output=True, text=True, encoding="utf-8")
    got = {}
    for line in r.stdout.splitlines():
        if line.startswith("CASE "):
            _, i, rest = line.split(" ", 2)
            got[int(i)] = rest
    if r.returncode != 0 or len(got) != n:
        print("LEAN FAILED (rc %d, %d/%d cases): %s" % (r.returncode, len(got), n,
                                                        (r.stdout + r.stderr)[-1500:]))
        return 2
    bad = 0
    npark = narm = nflip = 0
    for i, (Q, P, ext) in enumerate(cases):
        x = Q["B"]["A"]["X"]["x"]
        if x["st"] == "wb" and ext.get("park"):
            npark += 1
            if Q["qual"][x["cur"]]:
                nflip += 1
        if any(S.arms_a(Q["B"]["A"], l, bool(ext.get("ret", True)), bool(ext.get("is_arm")))
               for l in range(K)):
            narm += 1
        py = render(step(P, Q, ext))
        if py != got[i]:
            bad += 1
            if bad <= 3:
                pf, lf = py.split("|"), got[i].split("|")
                fields = [j for j in range(min(len(pf), len(lf))) if pf[j] != lf[j]]
                print("MISMATCH case %d fields %s: py %s / lean %s"
                      % (i, fields, [pf[j] for j in fields], [lf[j] for j in fields]))
    print("differential step_bpq vs Lean stepBPQ%s: %d cases, %d mismatches (%d parks, %d on a "
          "QUAL lane; %d arming)" % (" [planted %s]" % mut if mut else "", n, bad, npark, nflip,
                                     narm))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
