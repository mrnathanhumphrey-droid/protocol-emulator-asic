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


def main():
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
