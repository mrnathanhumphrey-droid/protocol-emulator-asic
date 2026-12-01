"""Differential sign-off: model/step_b.py's step_bt6 against Lean K6Spec.stepBT6 via #eval (A4,
slot buffer piece 5: the replay target, Wilson 12-01 ruling 1).

As diff_step_btr (its rendering, random states and Lean header are reused): each random case is
written as Lean definitions, stepBT6 is evaluated by Lean (`lake env lean`, a temp file outside
the library) and compared field by field -- ghosts included -- with the Python step_bt6.
stepBT6's inputs differ from stepBTR's in one place: the FT writebacks `ftw` (the no-swap is
computed on the state, nwK = ftw && ftk6) replace the free `nw`. A quarter of the cases are
biased to K5's survive (a timeout of the in-flight lane whose fetch carries the kept index, with
psq != nr so the relabel shows) -- a random state meets it rarely.
Must-fires: the same cases with K6_MUT = "nw_raw" (no-swap read raw) and "no_relabel" (survive
leaves psq) must each mismatch Lean.
Usage: python model/diff_step_bt6.py [N] [SEED]   (defaults 1000, 11); rc 0 = clean 0 mismatches
and both must-fires caught. Needs the Lean library built (lake build). ~1.7 GB at N = 1000.
"""
import os
import random
import subprocess
import sys
import tempfile

WT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(WT, "model"))
import step_b as S  # noqa: E402
import diff_step_btr as D  # noqa: E402

K = S.K


def rand_case(rng):
    A, P, ext = D.rand_case(rng)
    ext = dict(ext)
    del ext["nw"]
    ext["ftw"] = [rng.random() < 0.3 for _ in range(K)]
    if rng.random() < 0.25:
        # K5's survive: the in-flight lane `pl` armed, its deadline reached, the dispatcher idle,
        # the unmasked scheduler naming it, no edge this cycle, its fetch (req / wait) carrying
        # the kept index -- with psq != nr so the relabel is visible
        x = A["X"]["x"]
        pl = x["pl"]
        x["pst"] = rng.choice(["req", "wait"])
        A["armed"][pl] = True
        x["ts"][pl] = rng.randint(0, x["now"])
        x["st"] = "idle"
        ext["win"] = pl
        A["armE"][pl] = x["now"] + 1 + rng.randint(0, 20)
        x["nr"][pl] = rng.randint(0, 9)
        x["psq"] = (x["nr"][pl] + 1 + rng.randint(0, 5)) % 15
        ext["k"] = list(ext["k"])
        ext["k"][pl] = x["psq"]
    return A, P, ext


def lean_case(i, A, P, ext):
    x = A["X"]["x"]
    src = D.lean_case(i, A, P, dict(ext, nw=ext["ftw"]))
    # D.lean_case calls stepBTR with nw; stepBT6 takes ftw in the same position
    assert src.count("stepBTR (") == 1
    return src.replace("stepBTR (", "stepBT6 (", 1)


def surv(A, ext):
    win = ext["win"]
    fl = [S.ends_a(A, l, win) for l in range(K)]
    tm = [S.tmo_a(A, l, win) for l in range(K)]
    return S.surv_k(A["X"], fl, tm, ext["k"])


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 11
    outdir = tempfile.mkdtemp(prefix="diff_step_bt6_")
    rng = random.Random(seed)
    cases = [rand_case(rng) for _ in range(n)]
    src = D.HEADER + "".join(lean_case(i, *c) for i, c in enumerate(cases))
    path = os.path.join(outdir, "DiffBT6.lean")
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

    def count(mut):
        S.K6_MUT = mut
        try:
            bad = 0
            for i, (A, P, ext) in enumerate(cases):
                py = D.render(S.step_bt6(P, A, ext))
                if py != got[i]:
                    bad += 1
                    if mut is None and bad <= 3:
                        pf, lf = py.split("|"), got[i].split("|")
                        fields = [j for j in range(min(len(pf), len(lf))) if pf[j] != lf[j]]
                        print("MISMATCH case %d fields %s: py %s / lean %s"
                              % (i, fields, [pf[j] for j in fields], [lf[j] for j in fields]))
            return bad
        finally:
            S.K6_MUT = None
    clean = count(None)
    nraw = count("nw_raw")
    nrel = count("no_relabel")
    sv = sum(surv(A, ext) for A, _P, ext in cases)
    nwk = sum(1 for A, _P, ext in cases for l in range(K) if S.nw_k(ext["ftw"], A["X"], l))
    nwoff = sum(1 for A, _P, ext in cases for l in range(K)
                if ext["ftw"][l] and not S.nw_k(ext["ftw"], A["X"], l))
    ok = clean == 0 and nraw > 0 and nrel > 0 and sv > 0
    print("differential step_bt6 vs Lean stepBT6: %d cases, %d mismatches (%d survives, ftw with "
          "the no-swap %d / without %d); must-fires vs Lean: nw_raw %d mismatches, no_relabel %d "
          "-> %s" % (n, clean, sv, nwk, nwoff, nraw, nrel,
                     "CAUGHT" if ok else "NOT SIGNED OFF"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
