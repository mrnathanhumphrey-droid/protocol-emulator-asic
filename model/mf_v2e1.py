"""Must-fire for V2E1 on the model (11-24): the differential step_bpr vs Lean stepBPR must catch
a flush step in which the buffer's same-cycle load beats the K6 drop.

V2E1 (agent 1, docs/V2_DEFECTS.md, fix 07a1150 on work/v2-final): at a FALLTHROUGH timeout the RTL
drop read the slot tags as they stood at the start of the cycle, so a PC+2 word the buffer loaded
into the emptied spare that same cycle survived, untagged. The model's flush (Lean stepBKKR,
Python step_bkkr) rebuilds a flushed lane's slots and buffer from the start-of-cycle state, so
its drop always wins (FtDrop.ft_tmo_one_word, ft_tmo_buf_empty). This plants the RTL's bug in the
Python side -- for a flushed lane whose buffer was valid, a slot the cycle's load filled stays
valid -- and runs model/diff_step_bpr.py's cases: rc 0 here means the mutant WAS caught.
Run 11-24 (1000 cases, seed 7): 42 planted survivals, 42 mismatches -> CAUGHT.
--fixed (Wilson 11-24: a must-fire that does not depend on a random draw): one hand-built state
in agent 1's witness shape (fixed_case); clean 0 mismatches, planted 1 survival -> caught.
Usage: python model/mf_v2e1.py [N] [SEED]   (defaults 1000, 7). Needs lake build.
"""
import os, sys

WT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(WT, "model"))
import step_b as S  # noqa: E402
import diff_step_bpr as DP  # noqa: E402

_orig = S.step_bkkr
HITS = [0]


def step_bkkr_v2e1(P, X, ext, fl, k, tm=None):
    out = _orig(P, X, ext, fl, k, tm)
    b = S.base_k(X)
    y = S.step_br(P, b, ext)
    for l in range(S.K):
        if fl[l] and b["buf"][l]:
            for s in (0, 1):
                if y["actv"][l][s] and not b["actv"][l][s] and not out["x"]["actv"][l][s]:
                    out["x"]["actv"][l][s] = True       # the load's word survives the drop
                    HITS[0] += 1
    return out


def fixed_case():
    """THE DETERMINISTIC V2E1 CASE (Wilson 11-24: a must-fire that does not depend on a random
    draw): agent 1's witness shape (run_ftflush.dw_image(1, 2, 8), timeout 2) on lane 0 -- an FT
    timeout this cycle (armed, FALLTHROUGH, timed, not halted, the deadline reached, the
    dispatcher idle, the scheduler naming it, no edge, no fetch in flight), the head holding PC+1
    (the kept index k), the spare EMPTY and the buffer holding PC+2 (index k + 1): the buffer's
    load into the spare (SwapRen.loadToR) and the drop fall in the same cycle. The other lanes'
    fields come from diff_step_bpr's generator at seed 0, then lane 0 is set by hand."""
    import random
    B, P, ext = DP.rand_case(random.Random(0))
    A = B["A"]
    x = A["X"]["x"]
    l, kk = 0, 7
    x["st"], x["pst"] = "idle", "scan"
    x["ts"] = list(x["ts"])
    x["ts"][l] = x["now"]
    A["X"]["pkill"] = False
    A["armed"] = list(A["armed"])
    A["armed"][l] = True
    A["armE"] = list(A["armE"])
    A["armE"][l] = x["now"] + 3
    for f, v in (("ft", True), ("nt", False), ("halt", False)):
        B[f] = list(B[f])
        B[f][l] = v
    h = int(bool(x["sel"][l]))
    x["actv"] = [list(r) for r in x["actv"]]
    x["actv"][l][h], x["actv"][l][1 - h] = True, False
    x["sq"] = [list(r) for r in x["sq"]]
    x["sq"][l][h] = kk
    x["buf"], x["bsq"] = list(x["buf"]), list(x["bsq"])
    x["buf"][l], x["bsq"][l] = True, kk + 1
    P["live"] = list(P["live"])
    P["live"][l] = True
    ext.update(win=l, wd=[False] * S.K, park=False, is_arm=False)
    ext["k"] = list(ext["k"])
    ext["k"][l] = kk
    return B, P, ext


def main_fixed():
    """the fixed case, clean (0 mismatches) and planted (caught, with the planted survival)"""
    import copy
    case = fixed_case()
    orig_case, argv = DP.rand_case, sys.argv
    DP.rand_case = lambda _rng: copy.deepcopy(case)
    sys.argv = [argv[0], "1", "0"]
    try:
        clean = DP.main()
        HITS[0] = 0
        S.step_bkkr = step_bkkr_v2e1
        try:
            rc = DP.main()
        finally:
            S.step_bkkr = _orig
    finally:
        DP.rand_case, sys.argv = orig_case, argv
    ok = clean == 0 and rc == 1 and HITS[0] >= 1
    print("V2E1 fixed case: clean rc %d; planted %d survival(s), rc %d -> %s"
          % (clean, HITS[0], rc, "CAUGHT" if ok else "FAILED"))
    return 0 if ok else 1


def main():
    if "--fixed" in sys.argv:
        sys.argv.remove("--fixed")
        return main_fixed()
    S.step_bkkr = step_bkkr_v2e1
    try:
        rc = DP.main()
    finally:
        S.step_bkkr = _orig
    print("V2E1 mutant: %d planted survivals; differential rc %d -> %s"
          % (HITS[0], rc, "CAUGHT" if rc == 1 and HITS[0] else
             "NOT CAUGHT" if rc == 0 else "INCONCLUSIVE"))
    return 0 if rc == 1 and HITS[0] else 1


if __name__ == "__main__":
    sys.exit(main())
