"""THE MANIFEST STEP: stage the box's upload set in one work dir (default formal/build/eqsplit/, gitignored).
  jobs/eq  : <base>:src/* (gold) vs the worktree's src/* (gate)                        -- the proof
  jobs/mf  : the same with model/rtl_equiv.py's PLANT applied to project.v (gate)      -- its MUST-FIRE (must end red)
  manifest.json : sha256 of every staged source + rtl_equiv.py (runbox_eq.py's preflight refuses any mismatch)
  + rtl_equiv.py (its YS is the recipe), the eqsplit runner files, toy.tgz (the toy must-fire)
Line endings are normalised to LF on both sides. The yosys bundle (ybin.tgz) is built separately by make_bundle.sh.
  --gate-param NAME=VALUE (repeatable; VER-7, 12-07): the GATE side's top-level `parameter integer NAME = <n>` in
  project.v rewritten to VALUE in both jobs -- e.g. EN_CRC=0 proves the chip with the CRC unit off equals <base>.
  Exactly one declaration must match, or nothing is staged; the manifest records the overrides.
  --gold-sub SPEC.json (VER-7, 12-07): exact substitutions on the GOLD side only, both jobs -- {"why": ..., "subs":
  [{"file", "old", "new"}]}; each "old" must occur exactly once (after LF normalisation) or nothing is staged. For a
  claim of the form "the gate is gold PLUS a stated change": the change is planted into gold, recorded in the
  manifest (spec sha + why), and the proof then shows nothing else differs.
  python model/eqsplit/prep_jobs.py --base <rev> [--work DIR] [--gate-param NAME=VALUE ...] [--gold-sub SPEC.json]"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tarfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "model"))
import rtl_equiv as R

RUNNER = ["eqsplit.py", "eqjob.py", "toy_test.py", "runbox_eq.py", "setup_eq.sh", "wd.py"]


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", required=True)
    ap.add_argument("--work", default=os.path.join(ROOT, "formal", "build", "eqsplit"))
    ap.add_argument("--gate-param", action="append", default=[], metavar="NAME=VALUE")
    ap.add_argument("--gold-sub", default=None, metavar="SPEC.json")
    a = ap.parse_args()
    gsubs, gspec = [], None
    if a.gold_sub:
        gspec = json.load(open(a.gold_sub, encoding="utf-8"))
        gsubs = gspec["subs"]
        if not gsubs or not all(set(s) == {"file", "old", "new"} for s in gsubs):
            raise SystemExit("--gold-sub %s: want subs = [{file, old, new}, ...]" % a.gold_sub)
    gparams = []
    for s in a.gate_param:
        m = re.fullmatch(r"([A-Za-z_]\w*)=(\d+)", s)
        if not m:
            raise SystemExit("--gate-param %r: want NAME=<non-negative integer>" % s)
        gparams.append((m.group(1), m.group(2)))
    W = a.work; J = os.path.join(W, "jobs")
    shutil.rmtree(J, ignore_errors=True)
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    base = subprocess.run(["git", "rev-parse", a.base], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    if not base:
        raise SystemExit("cannot resolve --base %s" % a.base)
    dirty = subprocess.run(["git", "status", "--porcelain", "--", "src"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    man = dict(base=base, head=head, src_dirty=bool(dirty), files={})
    if gparams:
        man["gate_params"] = dict(gparams)
    if gspec is not None:
        man["gold_sub"] = dict(spec=os.path.basename(a.gold_sub), sha256=sha(a.gold_sub), why=gspec.get("why", ""),
                               n=len(gsubs))
    for job in ("eq", "mf"):
        for side in ("gold", "gate"):
            os.makedirs(os.path.join(J, job, side))
        for f in R.FILES:
            g = subprocess.run(["git", "show", "%s:src/%s" % (base, f)], cwd=ROOT, capture_output=True,
                               text=True, encoding="utf-8").stdout
            if not g:
                raise SystemExit("cannot read %s:src/%s" % (base, f))
            g = g.replace("\r\n", "\n")
            for s in gsubs:
                if s["file"] == f:
                    n = g.count(s["old"])
                    if n != 1:
                        raise SystemExit("--gold-sub: %d matches in gold %s, want 1" % (n, f))
                    g = g.replace(s["old"], s["new"], 1)
            cur = open(os.path.join(ROOT, "src", f), encoding="utf-8", newline="").read()
            if f == "project.v":
                for name, val in gparams:
                    cur, n = re.subn(r"(\bparameter\s+integer\s+%s\s*=\s*)\d+" % re.escape(name),
                                     lambda mm: mm.group(1) + val, cur)
                    if n != 1:
                        raise SystemExit("--gate-param %s: %d declarations in src/project.v, want 1" % (name, n))
            if job == "mf" and f == "project.v":
                if R.PLANT[0] not in cur:
                    raise SystemExit("must-fire plant site not found in src/project.v")
                cur = cur.replace(R.PLANT[0], R.PLANT[1], 1)
            for side, txt in (("gold", g), ("gate", cur)):
                p = os.path.join(J, job, side, f)
                with open(p, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(txt.replace("\r\n", "\n"))
                man["files"]["%s/%s/%s" % (job, side, f)] = sha(p)
    shutil.copy(os.path.join(ROOT, "model", "rtl_equiv.py"), os.path.join(W, "rtl_equiv.py"))
    man["files"]["rtl_equiv.py"] = sha(os.path.join(W, "rtl_equiv.py"))
    for f in RUNNER:
        shutil.copy(os.path.join(HERE, f), os.path.join(W, f))
    with open(os.path.join(W, "manifest.json"), "w") as fh:
        json.dump(man, fh, indent=1)
    with tarfile.open(os.path.join(W, "jobs.tgz"), "w:gz") as t:
        t.add(J, arcname="jobs")
    with tarfile.open(os.path.join(W, "toy.tgz"), "w:gz") as t:
        t.add(os.path.join(HERE, "toy"), arcname="toy")
    print(json.dumps({k: v[:12] for k, v in man["files"].items()}, indent=0))
    print("base %s head %s src_dirty %s -> %s" % (base[:7], head[:7], man["src_dirty"], W))
    print("eq gold==gate per file:", {f: man["files"]["eq/gold/" + f] == man["files"]["eq/gate/" + f] for f in R.FILES})


if __name__ == "__main__":
    main()
