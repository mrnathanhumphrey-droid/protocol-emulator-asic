"""Must-fire for LATER-26 on the model: the deadline is inclusive for a plain ARM (V2E5, Wilson
12-02 option 1, RTL 6eec010 -- the ST_IDLE halt nested under `!arm_hit[winner]`).

An edge on the timeout pick's own cycle wins: no halt, the arming ends, a plain ARM rebases `ts`
to the edge (+ off). Lean: ArmT.EngBA.tmo carries `!A.hit l` (hit_tmo_excl); ArmP.ph_hit /
stepBPR_tie_edge state it on the RTL-side step. Python: step_b.tmo_a's `not hit_a`. Planted on the
Python side (step_b.TIE_MUT, the pre-6eec010 rule: the timeout ignores the edge, the lane halts).

One hand-built state, the T1b arm of test/run_arm2.py in one step: lane 0 armed on a plain timed
ARM, its deadline reached, the dispatcher idle, the scheduler naming lane 0, and its edge this
cycle. The differential step_bpr vs Lean stepBPR must give 0 mismatches clean and a mismatch
planted. The clean step is also checked directly: lane 0 not halted, disarmed, ts = now + off.
Also reported: how many of diff_step_bpr's 1000 random cases (seed 7) are a tie.
Usage: python model/mf_tie.py   rc 0 = caught, clean run clean. Needs lake build.
"""
import copy, os, random, sys

WT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(WT, "model"))
import step_b as S  # noqa: E402
import diff_step_bpr as DP  # noqa: E402
import mf_rule1 as R1  # noqa: E402

K = S.K


def case_tie(off=3):
    """lane 0: plain timed ARM (ft, nt off), not halted, deadline reached (ts <= now), idle,
    picked (win = 0), and its edge this cycle (armE = now); no watchdog, no arming, no park"""
    B, P, ext = DP.rand_case(random.Random(26))
    R1.quiet(B, P, ext)
    A = B["A"]
    x = A["X"]["x"]
    x["st"] = "idle"
    x["ts"] = list(x["ts"])
    x["ts"][0] = x["now"]
    A["armed"] = list(A["armed"])
    A["armed"][0] = True
    A["armE"] = list(A["armE"])
    A["armE"][0] = x["now"]
    B["ft"], B["nt"], B["off"] = list(B["ft"]), list(B["nt"]), list(B["off"])
    B["ft"][0], B["nt"][0], B["off"][0] = False, False, off
    ext["win"] = 0
    return B, P, ext


def is_tie(B, ext):
    A = B["A"]
    x = A["X"]["x"]
    return [A["armed"][l] and S.hit_a(A, l) and x["ts"][l] <= x["now"] and x["st"] == "idle"
            and ext.get("win") == l for l in range(K)]


def run_one(case, mut):
    orig_case, argv = DP.rand_case, sys.argv
    DP.rand_case = lambda _rng: copy.deepcopy(case)
    sys.argv = [argv[0], "1", "0"]
    S.TIE_MUT = mut
    try:
        return DP.main()
    finally:
        S.TIE_MUT = False
        DP.rand_case, sys.argv = orig_case, argv


def tie_count(n=1000, seed=7):
    rng = random.Random(seed)
    n_tie = 0
    for _ in range(n):
        B, _P, ext = DP.rand_case(rng)
        n_tie += any(is_tie(B, ext))
    return n_tie


def main():
    B, P, ext = case_tie()
    assert is_tie(B, ext)[0], "the hand-built state is not a tie"
    now = B["A"]["X"]["x"]["now"]
    y = S.step_bpr(P, copy.deepcopy(B), dict(ext))
    direct = (not y["halt"][0]) and (not y["A"]["armed"][0]) and y["A"]["X"]["x"]["ts"][0] == now + 3
    S.TIE_MUT = True
    try:
        ym = S.step_bpr(P, copy.deepcopy(B), dict(ext))
    finally:
        S.TIE_MUT = False
    clean = run_one((B, P, ext), False)
    planted = run_one((B, P, ext), True)
    ok = direct and ym["halt"][0] and clean == 0 and planted == 1
    print("tie case (lane 0 plain timed ARM, edge on its pick): clean step halt %s armed %s ts %s "
          "(now + 3 = %d); planted step halt %s"
          % (y["halt"][0], y["A"]["armed"][0], y["A"]["X"]["x"]["ts"][0], now + 3, ym["halt"][0]))
    print("differential vs Lean stepBPR: clean rc %d, planted rc %d" % (clean, planted))
    print("ties in diff_step_bpr's 1000 cases (seed 7): %d" % tie_count())
    print("LATER-26 tie must-fire: %s" % ("CAUGHT (clean run 0 mismatches)" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
