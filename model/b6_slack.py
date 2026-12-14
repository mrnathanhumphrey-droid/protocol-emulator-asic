"""B6 SLACK -- select-copies re-based on b6's MEASURED slack (Wilson 11-15 select-copies ruling,
option (b); confirmed 11-16).

⛔⛔ WHY. gate_select_copies used to pass on "merged = 0": the per-group select copies of the s12
swap step surviving LibreLane's synthesis. That expectation was established on SYNTH_STRATEGY
"DELAY 4"; under the configuration of record ("AREA 0", 9c0df0c) CI measures merged = 2. The
copies existed to protect b6's slow-corner path, so the ruling judges the thing itself: b6's
slack, measured in the post-route STA of the configuration of record, must be at least
THRESHOLD_NS on every run of the spread that reached STA. The merged count stays a REPORTED
number (gate_select_copies printed it; retired 12-02), not the pass condition.

The record (model/b6_slack.json) is GENERATED from the runs' own reports:

    python3 model/b6_slack.py --write <run dir> [<run dir> ...]     (in WSL, beside /opt/c1)

Each run dir is a LibreLane run root (<dir>/runs/wokwi/...); the scan reads its slow-corner
max.rpt and, for each b6 net, the worst slack of a reported path through it. A net absent from
the report's top paths is recorded as a LOWER BOUND (the report's last slack), marked "ge".

The record is TIED to the configuration it was measured on (model/config_tie.py, da001d8): every
key of src/config.json at the harden commit, except comments and the spread variable
PL_WIRE_LENGTH_COEF. Any key that moves, disappears or is added reads STALE -- red, never a pass --
until the runs are re-measured on the new configuration and the record regenerated.

⛔ THE RTL TIE (Wilson 11-29). The configuration tie cannot see an RTL change: the PIT acc split
(46e7a52) rewrote the logic b6's path starts from while every config key stayed put. The record
therefore also carries a hash of each module b6's path runs through (B6_MODULES), taken from the
harden commit's src/project.v. A module whose text differs from its recorded hash reads STALE --
red, never a pass -- until b6 is re-measured on that RTL. As ruled, post-route slack is measured
once, on the finished RTL; until then this record is STALE by design, and the gate says so.

    problems(record=None, config=None, rtl=None) -> [problem]   (empty: b6 holds on the record's
                                                                  configuration and RTL)

Must-fires (self_test): a run below the threshold is red; a net with no slack is red; an empty
record is red; a moved key is STALE; an added key is STALE; a changed b6 module is STALE; a record
with no RTL tie is STALE; a b6 module missing from the tree is red; the module reader finds both
modules with LF or CRLF and refuses a prefix name; the record as measured passes.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RECORD = os.path.join(HERE, "b6_slack.json")
sys.path.insert(0, HERE)

#: Wilson 11-15 (select-copies ruling): b6's slack must clear this at every coefficient and margin
THRESHOLD_NS = 1.5
#: b6's two nets in the s12 swap step (the path the select copies protected)
NETS = ("u_s0.u_s12.op_anz", "u_s0.u_s12.p_lt_s0")
#: the spread variable: each run sets it; it is not part of the configuration of record
SPREAD_KEY = "PL_WIRE_LENGTH_COEF"
#: the modules b6's path runs through: the s12 swap step. (pe_s3_opsel, the per-group select copies,
#: was removed by the stage-3 store build, 12-02; a record still naming it reads STALE, not red --
#: the record is re-baselined at the harden of record, Wilson 12-02.)
B6_MODULES = (("src/project.v", "pe_pit_s12"),)
#: the post-route STA step's slow-corner report, found BY NAME: its number is the flow's step count (58 in
#: the single-job flow; 04 in harden.yml's J4, which starts at OpenROAD.FillInsertion -- 12-12), so a run
#: dir must hold exactly one `*-openroad-stapostpnr` step
MAX_RPT_GLOB = os.path.join("runs", "wokwi", "*-openroad-stapostpnr", "nom_slow_1p08V_125C", "max.rpt")


def max_rpt(run_dir):
    import glob
    hits = sorted(glob.glob(os.path.join(run_dir, MAX_RPT_GLOB)))
    if len(hits) != 1:
        raise SystemExit("b6_slack: %s holds %d post-route STA slow-corner reports, want exactly 1: %s"
                         % (run_dir, len(hits), hits))
    return hits[0]


def scan(rpt_text):
    """{net: (slack, bound)} -- bound "eq" for the worst reported path through the net, "ge" (the
    report's last slack) when no reported path crosses it; None if the report has no paths."""
    blocks = re.split(r"\n(?=Startpoint: )", rpt_text)
    via, last = {n: None for n in NETS}, None
    for b in blocks:
        m = re.search(r"(-?\d+\.\d+)\s+slack \((?:MET|VIOLATED)\)", b)
        if not m:
            continue
        s = float(m.group(1))
        last = s
        for k in NETS:
            if (k + " (net)") in b and (via[k] is None or s < via[k]):
                via[k] = s
    if last is None:
        return None
    return {k: ([via[k], "eq"] if via[k] is not None else [last, "ge"]) for k in NETS}


def module_text(text, name):
    """the text of `module <name>` through its `endmodule`, CR stripped; None unless found once"""
    lines = text.replace("\r\n", "\n").split("\n")
    starts = [i for i, l in enumerate(lines) if re.match(r"module\s+%s\b" % re.escape(name), l)]
    if len(starts) != 1:
        return None
    for j in range(starts[0], len(lines)):
        if lines[j].startswith("endmodule"):
            return "\n".join(lines[starts[0]:j + 1]) + "\n"
    return None


def rtl_tie(read=None):
    """{"file:module": sha256 of its text} for B6_MODULES; a module not found once maps to None"""
    import hashlib
    if read is None:
        def read(f):
            with open(os.path.join(ROOT, f), encoding="utf-8", errors="replace", newline="") as fh:
                return fh.read()
    out, cache = {}, {}
    for f, m in B6_MODULES:
        if f not in cache:
            cache[f] = read(f)
        body = module_text(cache[f], m)
        out["%s:%s" % (f, m)] = hashlib.sha256(body.encode("utf-8")).hexdigest() if body else None
    return out


def tie_of(config):
    return {k: v for k, v in config.items() if not k.startswith("//") and k != SPREAD_KEY}


def write(run_dirs, commit):
    # PE_B6_CONFIG: the harden commit's src/config.json, exported beforehand (`git show
    # <commit>:src/config.json`) -- WSL's git cannot open a worktree whose .git names a Windows path
    if os.environ.get("PE_B6_CONFIG"):
        with open(os.environ["PE_B6_CONFIG"], encoding="utf-8") as fh:
            cfg = json.load(fh)
    else:
        cfg = json.loads(subprocess.run(["git", "-C", ROOT, "show", "%s:src/config.json" % commit],
                                        capture_output=True, text=True, check=True).stdout)
    # PE_B6_PROJECT_V: the harden commit's src/project.v, exported the same way
    if os.environ.get("PE_B6_PROJECT_V"):
        with open(os.environ["PE_B6_PROJECT_V"], encoding="utf-8", errors="replace", newline="") as fh:
            pv = fh.read()
    else:
        pv = subprocess.run(["git", "-C", ROOT, "show", "%s:src/project.v" % commit],
                            capture_output=True, text=True, check=True, encoding="utf-8",
                            errors="replace").stdout
    runs = {}
    for d in run_dirs:
        name = os.path.basename(os.path.normpath(d))
        with open(max_rpt(d), errors="replace") as fh:
            sl = scan(fh.read())
        with open(os.path.join(d, "runs", "wokwi", "resolved.json")) as fh:
            coef = json.load(fh).get(SPREAD_KEY)
        runs[name] = {"coef": coef, "slack_ns": sl}
    rec = {"what": "b6 slow-corner slack per run of the spread (model/b6_slack.py)",
           "commit": commit, "threshold_ns": THRESHOLD_NS, "nets": list(NETS),
           "runs": runs, "config": tie_of(cfg), "rtl": rtl_tie(lambda f: pv)}
    with open(RECORD, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rec, fh, indent=1, sort_keys=True)
        fh.write("\n")
    return rec


def load():
    with open(RECORD, encoding="utf-8") as fh:
        return json.load(fh)


def problems(record=None, config=None, rtl=None):
    import config_tie as CT
    rec = load() if record is None else record
    cfg = CT.config_of_record() if config is None else config
    cur = rtl_tie() if rtl is None else rtl
    out = []
    tied = rec.get("rtl") or {}
    if not tied:
        out.append("STALE: the record carries no RTL tie -- re-measure b6 and regenerate the record")
    for key in sorted(set(tied) | set(cur)):
        if key not in cur:
            out.append("STALE: %s was removed from the RTL after b6 was measured at %s -- the record is "
                       "re-baselined at the harden of record (Wilson 12-02)" % (key, rec.get("commit")))
        elif cur.get(key) is None:
            out.append("%s: not found exactly once in the tree -- the RTL tie cannot be checked" % key)
        elif tied and tied.get(key) != cur[key]:
            out.append("STALE: %s changed after b6 was measured at %s -- re-measure b6 on this RTL "
                       "(ruled: once, on the finished RTL) and regenerate the record"
                       % (key, rec.get("commit")))
    runs = rec.get("runs") or {}
    if not runs:
        out.append("b6 slack record has NO runs: nothing measured")
    for name, r in sorted(runs.items()):
        sl = r.get("slack_ns")
        if not sl:
            out.append("%s: no slack read from its report" % name)
            continue
        for net in NETS:
            v = sl.get(net)
            if not v or v[0] is None:
                out.append("%s: no slack for %s" % (name, net))
            elif v[0] < THRESHOLD_NS:
                out.append("%s: b6 slack through %s %+.3f ns is below %.1f ns"
                           % (name, net.split(".")[-1], v[0], THRESHOLD_NS))
    tie = rec.get("config") or {}
    out += CT.tie_problems(tie, cfg)
    for k in sorted(tie_of(cfg)):
        if k not in tie:
            out.append("STALE: the configuration of record gained %s = %r after b6 was measured "
                       "-- re-measure on it and regenerate the record" % (k, cfg[k]))
    return out


def self_test():
    good = {"runs": {"r": {"coef": 0.025, "slack_ns": {n: [THRESHOLD_NS + 1.0, "eq"] for n in NETS}}},
            "config": {"SYNTH_STRATEGY": "AREA 0"}, "rtl": {"src/project.v:pe_pit_s12": "h"}}
    cfg = {"SYNTH_STRATEGY": "AREA 0", SPREAD_KEY: 0.026, "// note": "x"}
    rt = {"src/project.v:pe_pit_s12": "h"}
    low = json.loads(json.dumps(good))
    low["runs"]["r"]["slack_ns"][NETS[0]] = [THRESHOLD_NS - 0.001, "eq"]
    nonet = json.loads(json.dumps(good))
    del nonet["runs"]["r"]["slack_ns"][NETS[1]]
    norec = json.loads(json.dumps(good))
    del norec["rtl"]
    pv = "\n".join(["x", "module pe_pit_s12 #(parameter integer AW = 9) (", "  input clk);",
                    "endmodule", "module pe_s3_opsel (", ");", "endmodule", ""])
    reads = all(module_text(pv.replace("\n", nl), m) for nl in ("\n", "\r\n")
                for m in ("pe_pit_s12", "pe_s3_opsel"))
    return [
        ("a run below the threshold is red", bool(problems(low, cfg, rt))),
        ("a net with no slack is red", bool(problems(nonet, cfg, rt))),
        ("an empty record is red", bool(problems(dict(good, runs={}), cfg, rt))),
        ("a moved key is STALE", bool(problems(good, dict(cfg, SYNTH_STRATEGY="DELAY 4"), rt))),
        ("an added key is STALE", bool(problems(good, dict(cfg, GRT_LAYER_ADJUSTMENTS=[0, 0.5]), rt))),
        ("a changed b6 module is STALE", bool(problems(good, cfg, {"src/project.v:pe_pit_s12": "h2"}))),
        ("a record with no RTL tie is STALE", bool(problems(norec, cfg, rt))),
        ("a record key for a module no longer tracked is STALE (declared), never silent",
         (lambda ps: bool(ps) and all(x.startswith("STALE:") for x in ps))(
             problems(dict(good, rtl={"src/project.v:pe_pit_s12": "h", "src/project.v:gone": "g"}), cfg, rt))),
        ("a b6 module missing from the tree is red",
         bool(problems(good, cfg, {"src/project.v:pe_pit_s12": None}))),
        ("the module reader: LF, CRLF, no prefix match",
         reads and module_text(pv, "pe_pit_s1") is None),
        ("the record as measured passes", not problems(good, cfg, rt)),
    ]


def declared_stale(probs, argv=None):
    """The declared-debt verdict text when EVERY problem is a STALE line and b6 is DECLARED stale
    (model/stale_records.py, Wilson 12-01) and this is not the lock tag; else None. Shared by
    this gate (and gate_select_copies, which read the same record until it was retired 12-02)."""
    argv = sys.argv if argv is None else argv
    if not probs or not all(p.startswith("STALE:") for p in probs):
        return None
    sys.path.insert(0, HERE)
    import stale_records as SR
    g = "model/b6_slack.py"
    if SR.tag_on(argv) and SR.blocks_at_tag(g):
        return None
    if g not in SR.DECLARED:
        return None
    owner, by = SR.DEBT.get(g, ("NO OWNER", "-"))
    return "%s [owner: %s; green by: %s]" % (SR.DECLARED[g], owner, by)


def main(argv=None):
    argv = sys.argv if argv is None else argv
    if "--write" in argv:
        i = argv.index("--write")
        commit = os.environ.get("PE_B6_COMMIT", "9c0df0c")
        rec = write(argv[i + 1:], commit)
        for n, r in sorted(rec["runs"].items()):
            print("%-22s coef %s  %s" % (n, r["coef"], r["slack_ns"]))
        return 0
    print("GATE b6_slack: b6's measured slow-corner slack on the configuration of record")
    ok = True
    for label, v in self_test():
        print("  must-fire %-36s %s" % (label, "ok" if v else "*** MISSED"))
        ok &= v
    probs = problems()
    for p in probs:
        print("  *** %s" % p)
    # Wilson 12-01: a record that is ONLY stale (every problem a STALE line) is the declared debt
    # (model/stale_records.py) -- non-blocking until the tag, where it blocks; anything else is red
    why = declared_stale(probs, argv) if ok else None
    if why:
        print()
        print("  GATE b6_slack: STALE (declared: %s)" % why)
        return 0
    ok = ok and not probs
    print()
    print("  GATE b6_slack: %s" % ("PASSED" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
