"""Must-fires for RTL rule 1 on the model (Wilson / agent 1 11-24): the differential step_bpr vs
Lean stepBPR must catch a flush step that files an FT ARM's edge word into the head.

Rule 1 (pe_engine.v: cix = pedge ? six; cap_tobuf = pb & cap_sv & (cap_hv | pedge)): the tagged
fetch (EngBK.pedge, set from the run input `pet` at its issue) is never captured into the head --
the spare if empty, else the buffer -- and a tagged buffered word (bedge) never loads into it.
Lean SwapRenK.rule1 / stepBKKR; Python step_b.rule1 / step_bkkr. Planted on the Python side
(step_b.RULE1_MUT):
  cap   the tagged capture files into the empty head anyway (BufEng's capSlot / pslot)
  load  the tagged buffered word loads into the empty head anyway (BufEng's loadToR)
Each is run on ONE hand-built state that triggers it (deterministic, like mf_v2e1 --fixed): the
clean run must give 0 mismatches and the planted one a mismatch. Also reported: how often rule 1's
branches fire in model/diff_step_bpr.py's 1000 random cases (seed 7).
Usage: python model/mf_rule1.py   rc 0 = both caught, clean runs clean. Needs lake build.
"""
import copy, os, random, sys

WT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(WT, "model"))
import step_b as S  # noqa: E402
import diff_step_bpr as DP  # noqa: E402

K = S.K


def quiet(B, P, ext):
    """lane 0 out of the arming / halt / park / watchdog business; no other lane flushes"""
    A = B["A"]
    A["armed"] = [False] * K
    B["halt"] = [False] * K
    ext.update(park=False, wd=[False] * K, is_arm=False, win=None)
    P["live"] = list(P["live"])
    P["live"][0] = True


def case_cap():
    """a tagged second-fetch capture for lane 0 with its head and spare empty: BufEng files it
    into the head, rule 1 into the spare (tcS)"""
    B, P, ext = DP.rand_case(random.Random(0))
    quiet(B, P, ext)
    X = B["A"]["X"]
    x = X["x"]
    x["st"], x["pst"], x["pl"], x["pb"], x["psq"] = "idle", "cap", 0, True, 5
    X["pkill"], X["pedge"] = False, True
    x["actv"] = [list(r) for r in x["actv"]]
    x["actv"][0] = [False, False]
    x["buf"] = list(x["buf"])
    x["buf"][0] = False
    return B, P, ext


def case_load():
    """a tagged buffered word on lane 0 with its head and spare empty and no capture: BufEng loads
    it into the head, rule 1 into the spare (tlS)"""
    B, P, ext = DP.rand_case(random.Random(1))
    quiet(B, P, ext)
    X = B["A"]["X"]
    x = X["x"]
    x["st"], x["pst"] = "idle", "scan"
    X["pkill"] = False
    x["actv"] = [list(r) for r in x["actv"]]
    x["actv"][0] = [False, False]
    x["buf"], x["bsq"] = list(x["buf"]), list(x["bsq"])
    x["buf"][0], x["bsq"][0] = True, 6
    X["bedge"] = list(X.get("bedge", [False] * K))
    X["bedge"][0] = True
    ext["sreq"] = None
    return B, P, ext


def run_one(case, mut):
    orig_case, argv = DP.rand_case, sys.argv
    DP.rand_case = lambda _rng: copy.deepcopy(case)
    sys.argv = [argv[0], "1", "0"]
    S.RULE1_MUT = mut
    try:
        return DP.main()
    finally:
        S.RULE1_MUT = None
        DP.rand_case, sys.argv = orig_case, argv


def branch_counts(n=1000, seed=7):
    rng = random.Random(seed)
    c = {"tcS": 0, "tcB": 0, "tlS": 0, "tlH": 0, "tagged issue": 0}
    for _ in range(n):
        B, P, ext = DP.rand_case(rng)
        X = B["A"]["X"]
        tcS, tcB, tlS, tlH = S.r1_flags(X)
        c["tcS"] += tcS
        c["tcB"] += tcB
        c["tlS"] += any(tlS)
        c["tlH"] += any(tlH)
        c["tagged issue"] += bool(X["x"]["pst"] == "scan" and ext.get("pet"))
    return c


def main():
    res = {}
    for name, mk, mut in (("cap", case_cap, "cap"), ("load", case_load, "load")):
        case = mk()
        tcS, tcB, tlS, tlH = S.r1_flags(case[0]["A"]["X"])
        clean = run_one(case, None)
        planted = run_one(case, mut)
        res[name] = (clean, planted, (tcS, tcB, tlS[0], tlH[0]))
    ok = all(c == 0 and p == 1 for c, p, _f in res.values())
    for name, (c, p, f) in res.items():
        print("rule 1 fixed case %-4s (tcS %s tcB %s tlS %s tlH %s): clean rc %d, planted rc %d"
              % (name, f[0], f[1], f[2], f[3], c, p))
    print("rule 1 branches in diff_step_bpr's 1000 cases (seed 7): %s" % branch_counts())
    print("rule 1 must-fires: %s" % ("CAUGHT (clean runs 0 mismatches)" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
