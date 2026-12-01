"""Must-fires for ft_k6 on the model (agent 1 / Wilson 11-24): the differential step_bpr vs Lean
stepBPR (which renders EngBK.ftk6 per lane of the stepped state) must catch a no-swap decision that
ignores ft_k6.

ft_k6 (pe_engine.v): at an FT ARM's writeback the select does not flip unless ft_spt -- the spare
holds an UNTAGGED word, or a non-edge first fetch is in flight into it. In the model the no-swap
input nw is premised equal to EngBK.ftk6 at the writeback (ArmA.lemma_a_tag's hnwk, checked by the
replay); the per-slot tag sedge says which spare words are edge words. Planted on the Python side
(step_b.FTK6_MUT):
  tags    the spare's tag ignored: a spare holding the EDGE word forces the swap
  always  ft_k6 always true: a spare holding an UNTAGGED word gets the no-swap
Each on one hand-built state (deterministic): clean 0 mismatches, planted caught. Also reported:
sedge / ftk6 coverage in model/diff_step_bpr.py's 1000 random cases (seed 7).
Usage: python model/mf_ftk6.py   rc 0 = both caught, clean runs clean. Needs lake build.
"""
import copy, os, random, sys

WT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(WT, "model"))
import step_b as S  # noqa: E402
import diff_step_bpr as DP  # noqa: E402
import mf_rule1 as R1  # noqa: E402

K = S.K


def case_edge_in_spare():
    """mf_rule1's tagged capture into lane 0's empty slots: rule 1 files it into the SPARE, tagged
    -- after the step ft_k6(0) holds (no swap)"""
    return R1.case_cap()


def case_untagged_spare():
    """lane 0 holding an untagged word in its spare, untouched this cycle: ft_k6(0) fails (swap)"""
    B, P, ext = DP.rand_case(random.Random(2))
    R1.quiet(B, P, ext)
    X = B["A"]["X"]
    x = X["x"]
    x["st"], x["pst"] = "idle", "scan"
    X["pkill"] = False
    x["actv"] = [list(r) for r in x["actv"]]
    x["actv"][0] = [True, True]
    X["sedge"] = [list(r) for r in X.get("sedge", [[False, False]] * K)]
    X["sedge"][0] = [False, False]
    x["buf"] = list(x["buf"])
    x["buf"][0] = False
    ext["sreq"] = None
    return B, P, ext


def run_one(case, mut):
    orig_case, argv = DP.rand_case, sys.argv
    DP.rand_case = lambda _rng: copy.deepcopy(case)
    sys.argv = [argv[0], "1", "0"]
    S.FTK6_MUT = mut
    try:
        return DP.main()
    finally:
        S.FTK6_MUT = None
        DP.rand_case, sys.argv = orig_case, argv


def coverage(n=1000, seed=7):
    rng = random.Random(seed)
    c = {"stepped states with a tagged slot": 0, "lanes ftk6 true": 0, "lanes ftk6 false": 0,
         "spare tagged + valid (no swap)": 0}
    for _ in range(n):
        B, P, ext = DP.rand_case(rng)
        out = S.step_bpr(P, B, ext)["A"]["X"]
        sg = out.get("sedge", [[False, False]] * K)
        c["stepped states with a tagged slot"] += any(a or b for a, b in sg)
        for l in range(K):
            f = S.ftk6(out, l)
            c["lanes ftk6 true" if f else "lanes ftk6 false"] += 1
            sp = int(not out["x"]["sel"][l])
            c["spare tagged + valid (no swap)"] += bool(out["x"]["actv"][l][sp] and sg[l][sp])
    return c


def main():
    res = {}
    for name, mk, mut in (("edge word in spare", case_edge_in_spare, "tags"),
                          ("untagged spare", case_untagged_spare, "always")):
        case = mk()
        res[name] = (run_one(case, None), run_one(case, mut), mut)
    ok = all(c == 0 and p == 1 for c, p, _m in res.values())
    for name, (c, p, m) in res.items():
        print("ft_k6 fixed case %-18s: clean rc %d, planted %-6s rc %d" % (name, c, m, p))
    print("ft_k6 coverage in diff_step_bpr's 1000 cases (seed 7): %s" % coverage())
    print("ft_k6 must-fires: %s" % ("CAUGHT (clean runs 0 mismatches)" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
