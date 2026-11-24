"""Must-fires for K5 per path on the model (Wilson 11-24): the differential step_bpr vs Lean
stepBPR must catch a flush step that kills at a timeout the way it kills at an edge.

K5 per path (agent 1's reading of 07a1150): at an FT edge a fetch of the lane in P_REQ / P_WAIT
is killed whatever word it carries; at an FT timeout only the edge word's (PC+2) is -- an
in-flight PC+1 refill (the kept index, psq == k) survives. Lean SwapRenK.stepBKKR / FtDrop
(ft_tmo_kill, ft_tmo_spare, ft_edge_kill); Python step_b.step_bkkr. Planted in the Python side:
  overkill   the timeout kills the PC+1 refill too (the old uniform rule)
  underkill  the timeout kills nothing (PC+2 allowed to file)
Cases: model/diff_step_bpr.py's, half of them steered deterministically (from the seed) into an FT
timeout of the lane whose fetch is in P_REQ / P_WAIT, alternately with the kept word in flight
(k = psq) and the edge word (k = psq + 1), so both timeout branches are met. rc 0 = every mutant
caught and the unmutated run clean.
Run 11-24 (1000 cases, seed 7; 483 steered timeouts, 241 with PC+1 in flight, 242 with the
edge word): clean 0 mismatches; overkill 181 mismatches, underkill 172 -> both CAUGHT.
Usage: python model/mf_k5.py [N] [SEED]   (defaults 1000, 7). Needs lake build.
"""
import os, random, sys

WT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(WT, "model"))
import step_b as S  # noqa: E402
import diff_step_bpr as DP  # noqa: E402

_orig_step = S.step_bkkr
_orig_case = DP.rand_case
MODE = [None]
HITS = {"spare": 0, "kill": 0}


def rand_case(rng):
    """diff_step_bpr's case; half of them steered DETERMINISTICALLY (from the seed) into an FT
    timeout of the lane whose fetch is in P_REQ / P_WAIT: armed, FALLTHROUGH, timed, not halted,
    the deadline reached, the dispatcher idle, the scheduler naming it, no edge -- and the
    in-flight fetch the kept word (k = psq) or not (k = psq + 1), alternately"""
    B, P, ext = _orig_case(rng)
    A = B["A"]
    x = A["X"]["x"]
    if rng.random() < 0.5:
        l = x["pl"]
        x["pst"] = rng.choice(("req", "wait"))
        x["st"] = "idle"
        x["ts"] = list(x["ts"])
        x["ts"][l] = min(x["ts"][l], x["now"])
        A["armed"] = list(A["armed"])
        A["armed"][l] = True
        A["armE"] = list(A["armE"])
        A["armE"][l] = x["now"] + 1 + rng.randint(0, 5)
        for f, v in (("ft", True), ("nt", False), ("halt", False)):
            B[f] = list(B[f])
            B[f][l] = v
        ext["win"] = l
        ext["wd"] = [False] * S.K
        ext["k"] = list(ext["k"])
        STEER[0] += 1
        ext["k"][l] = x["psq"] if STEER[0] % 2 else x["psq"] + 1
    return B, P, ext


STEER = [0]


def step_bkkr(P, X, ext, fl, k, tm=None):
    tm = tm or [False] * S.K
    xx = X["x"]
    live = xx["pst"] in ("req", "wait") and fl[xx["pl"]] and tm[xx["pl"]]
    if live:
        HITS["spare" if xx["psq"] == k[xx["pl"]] else "kill"] += 1
    if MODE[0] == "overkill":
        return _orig_step(P, X, ext, fl, k, None)          # the edge's rule at the timeout too
    out = _orig_step(P, X, ext, fl, k, tm)
    if MODE[0] == "underkill" and live and not X["pkill"]:
        out = dict(out)
        out["pkill"] = False
    return out


def main():
    S.step_bkkr = step_bkkr
    DP.rand_case = rand_case
    res = {}
    try:
        for mode in (None, "overkill", "underkill"):
            MODE[0] = mode
            STEER[0] = 0                    # the same cases in every mode
            for h in HITS:
                HITS[h] = 0
            res[mode] = (DP.main(), dict(HITS))
    finally:
        S.step_bkkr = _orig_step
        DP.rand_case = _orig_case
    ok = res[None][0] == 0 and res["overkill"][0] == 1 and res["underkill"][0] == 1
    for mode, (rc, h) in res.items():
        print("K5 mode %-9s: differential rc %d; timeout with its fetch in flight: %d PC+1 (kept), "
              "%d other" % (mode or "clean", rc, h["spare"], h["kill"]))
    print("K5 per path must-fires: %s" % ("CAUGHT (clean run 0 mismatches)" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
