"""THE SCHEDULER'S CONTRACTS, PROVED ON THE ENGINE'S VERILOG, EVERY PUSH.

WHY. The Lean timing theorems are about a model of the engine; what they need from the RTL is the
list in model/rtl_contracts.py, and each of those is a simulation monitor with a planted fault. This
gate proves the scheduler's part of that list on src/pe_engine.v itself, for every program, every
pin waveform and every run length (k-induction, yosys-smtbmc + yices). Text: formal/engine_props.sv;
how one property becomes one goal: formal/make_engine_props.py.

  CONTRACTS maps each contract to its goals. `whole`: the goals are the contract as
  rtl_contracts words it. `part`: the scheduler's half, and the rest is named.

ARMS
  scope    S1..S3 of engine_props.sv hold on every CERTIFIED image (scope_problems): S1 from the
           certificate (2^14 + lateness + response under 24,576), S2 / S3 on every word a lane can
           reach; an uncertified image outside S2 / S3 is listed by name
  base     every property from reset, BASE_DEPTH cycles
  goals    each property, per lane: `Temporal induction successful`, from fewer cycles than the base
  vacuity  a lane is dispatched, two compete, a flush, an edge, a window, a capped WAIT: each claim
           that it never happens MUST be refuted under the same assumptions
  plants   PLANTS: a faulty engine for each contract; its own goal MUST be refuted

A PLANT'S REFUTATION IS OF THE INDUCTION STEP: a legal-looking state from which the faulty engine
breaks the contract. That the fault shows from reset is what the contract's own simulation
must-fire shows (rtl_contracts `must_fire`); this gate does not claim it.
A PASS is read from the log, never from the exit code alone; a FAIL must name the goal's own
assertion; a timeout, a dead solver or a missing tool is red.
MUST-FIRES (no solver): J1 a PASS log without the induction line; J2 a refutation of another
assertion; J3 a log cut off; J4 a plant that proves; G1 an untagged assert; G2 pe_engine's
instantiation gone from project.v; S1..S3 one image word (or lane) outside each scope line.
POSITIVE TOKEN: `GATE engine-proof: PASSED`.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "test"), os.path.join(ROOT, "formal")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import gate_formal_miters as FM          # noqa: E402  (the suite resolver)
import gen_branch_budget as GB           # noqa: E402  (the certificates' image list)
import lane_cert as LC                   # noqa: E402
import make_engine_props as M            # noqa: E402
import pe_isa as I                       # noqa: E402
import proof_constants as PC             # noqa: E402
import rtl_contracts                     # noqa: E402
import run_contracts                     # noqa: E402  (the scratch plants' edits, SUBS)

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

K = 3                    # the longest induction tried (cycles before the last)
BASE_DEPTH = 8
#: proved lane by lane: arithmetic on the stamps, slow with the lane left free
SPLIT = ("REL", "KEY", "DLIVE", "DEDF", "ANCH", "LATE")
GOAL_TIMEOUT = 120       # seconds; the slowest measured is a few
LATE_MAX = (1 << 14) + (1 << 13)
WAIT_CAP = 1 << 14
REC_MIN_D = 16

#: contract -> (goals, "whole" | what is not proved here)
CONTRACTS = {
    "disp_released_only": (("DLIVE",), "whole"),
    "sched_bprime": (("DHEAD",), "whole"),
    "sched_names_ready": (("DNAME", "REL"), "whole"),
    "edf_order": (("DEDF", "KEY"), "whole"),
    "untimed_unreleased": (("REL", "DARM"), "whole"),
    "K8": (("K8",), "whole"),
    "K10": (("K10",), "whole"),
    "slot_req_live": (("SQL",), "whole"),
    "K11": (("REL", "DARM"), "that a timed ARM's writeback sets the stamp to its deadline"),
    "flag_gate": (("DFLAG",), "how a POST and a WAIT move the count"),
}
#: (plant, the goal it must break): an `ifdef` of pe_engine.v, or run_contracts' scratch edit
PLANTS = (
    ("S_HALT_NAMED", "DLIVE"), ("M_GLOBAL_STALL", "DHEAD"), ("M_SCHED_SKIP", "DNAME"),
    ("S_EDF_LATER", "DEDF"), ("M_TF1_LATE", "KEY"), ("M_NOTMO_WRAP", "REL"),
    ("M_FT_REFLUSH", "K8"), ("M_K10_EARLY", "K10"), ("S_SQ_HALTED", "SQL"),
    ("M_FLAG_NOGATE", "DFLAG"),
)
OKLINE, BADLINE = "Temporal induction successful.", "Temporal induction failed!"
FAILED_AT = re.compile(r"Assert failed in [^\n]*?\.sv:(\d+)")


def judge(expect, log, rc, lines, tag):
    """[problem] for one solver run. expect: PASS | BASE | FAIL."""
    if "Status: PASSED" not in log and "Status: FAILED" not in log:
        return ["no verdict (rc=%s): %s" % (rc, (log.strip().splitlines() or ["empty log"])[-1])]
    if expect == "FAIL":
        if rc != 1 or "Status: FAILED" not in log or BADLINE not in log:
            return ["PROVED, or failed without a counterexample; it must be refuted"]
        hit = [lines[int(n) - 1] for n in FAILED_AT.findall(log) if 0 < int(n) <= len(lines)]
        if not hit or not all(h.rstrip().endswith("// @" + tag) for h in hit):
            return ["refuted, but not at @%s: %s" % (tag, [h.strip()[-40:] for h in hit])]
        return []
    if rc != 0 or "Status: PASSED" not in log:
        where = [lines[int(n) - 1].split("// ")[-1] for n in FAILED_AT.findall(log)
                 if 0 < int(n) <= len(lines)]
        return ["NOT PROVED: %s" % (", ".join(sorted(set(where))) or "see the log")]
    need = OKLINE if expect == "PASS" else "Checking assertions in step %d.." % (BASE_DEPTH - 1)
    return [] if need in log else ["PASSED without `%s`" % need]


def word_scope(images):
    """{image: ["S2 ..." | "S3 ..."]}: every reachable word outside S2 / S3."""
    out = {}
    for name, img in sorted(images.items()):
        for ln in range(I.N_LANES):
            for w, x in PC.lane_words(img, ln, I):
                if LC.arm_win(x, I) and x["mod"] & I.ARM_MOD_LEVEL2:
                    out.setdefault(name, []).append("S2 lane %d word %d: a windowed two-pin ARM" % (ln, w))
                if LC.is_rec_rx(x, I) and x["delay"] < REC_MIN_D:
                    out.setdefault(name, []).append("S3 lane %d word %d: a %d-cycle recovered bit"
                                                    % (ln, w, x["delay"]))
    return out


def scope_problems(images, record):
    """[problem]: a certified image outside S1..S3 of engine_props.sv, or with no bytes to check."""
    out, words = [], word_scope(images)
    for name, r in sorted(record.items()):
        if r["cert"].get("status") != "certified":
            continue
        if name not in images:
            out.append("%s: certified, but not in the image list" % name)
        for ln, v in sorted(r["lanes"].items()):
            worst = WAIT_CAP + (v.get("max_late") or 0) + (v.get("R") or 0)
            if worst >= LATE_MAX:
                out.append("%s: S1 lane %s: up to %d cycles late" % (name, ln, worst))
        out += ["%s: %s" % (name, q) for q in words.get(name, ())]
    return out


class Solver:
    """One bash script per batch, so a batch costs one process start (WSL's is the slow one)."""

    def __init__(self, how, sby, tmp):
        self.how, self.tmp = how, tmp
        self.bin = sby.rsplit("/", 1)[0] if how == "wsl" else os.path.dirname(sby)

    def bash(self, script):
        path = os.path.join(self.tmp, "run.sh")
        with open(path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write('export PATH="%s:/usr/bin:/bin"\n%s\n' % (self.bin, script))
        argv = (["wsl.exe", "--cd", FM.wslpath(self.tmp), "--", "bash", "run.sh"]
                if self.how == "wsl" else ["bash", "run.sh"])
        subprocess.run(argv, cwd=self.tmp, capture_output=True, text=True, encoding="utf-8",
                       errors="replace")

    def model(self, name, text, define=None):
        """yosys: <name>.sv -> <name>.smt2; '' or the error."""
        with open(os.path.join(self.tmp, name + ".sv"), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)
        par = " ".join("-set %s %d" % kv for kv in sorted(M.chip_params().items()))
        self.bash('yosys -q -p "read_verilog -sv -formal -DSYNTHESIS %s %s.sv; chparam %s pe_engine; '
                  'prep -flatten -top pe_engine; memory_map; async2sync; opt -full; chformal -lower; '
                  'dffunmap; opt_clean; write_smt2 -wires %s.smt2" > %s.log 2>&1; echo $? > %s.rc'
                  % ("-D" + define if define else "", name, par, name, name, name))
        rc, log = self.result(name)
        ok = rc == 0 and os.path.exists(os.path.join(self.tmp, name + ".smt2"))
        return "" if ok else "yosys rc=%s: %s" % (rc, " ".join(log.split())[-300:])

    def result(self, name):
        def rd(ext):
            try:
                return M.read(os.path.join(self.tmp, name + ext))
            except FileNotFoundError:
                return ""
        rc = rd(".rc").strip()
        return (int(rc) if rc else None), rd(".log")

    def prove(self, model, jobs):
        """jobs: [(id, goal index, lane or None = every lane at once, tag)]; <id>.log, <id>.rc."""
        s = []
        for jid, n, lane, tag in jobs:
            pins = ["(= [f_sel] (_ bv%d 6))" % n,
                    "(= [f_lay] %s)" % ("false" if tag in M.EARLY else "true")]
            if lane is not None:
                pins.append("(= [f_lane] (_ bv%d 3))" % lane)
            with open(os.path.join(self.tmp, jid + ".smtc"), "w", newline="\n") as fh:
                fh.write("".join("always\nassume %s\n" % p for p in pins))
            s.append("timeout %d yosys-smtbmc -s yices --presat --unroll --noprogress -i -t %d "
                     "--smtc %s.smtc %s.smt2 > %s.log 2>&1; echo $? > %s.rc"
                     % (GOAL_TIMEOUT, K, jid, model, jid, jid))
        self.bash("\n".join(s))


def mustfires(real_images):
    bad = 0

    def say(ok, what):
        nonlocal bad
        print("  %s must-fire %s" % ("red ok" if ok else "*** NOT RED:", what))
        bad += 0 if ok else 1

    lines = ["assert (a); // @K8", "assert (b); // @K10"]
    ref = BADLINE + "\nAssert failed in e: e.sv:%d.1-1.9 (x)\nStatus: FAILED\n"
    say(judge("PASS", "Status: PASSED\n", 0, lines, "K8"), "J1 PASS without the induction line -> red")
    say(judge("FAIL", ref % 2, 1, lines, "K8") and not judge("FAIL", ref % 1, 1, lines, "K8"),
        "J2 a refutation of another assertion -> red")
    say(judge("PASS", OKLINE + "\n", 0, lines, "K8") and judge("FAIL", BADLINE, 124, lines, "K8"),
        "J3 a log cut off before its status -> red")
    say(judge("FAIL", OKLINE + "\nStatus: PASSED\n", 0, lines, "K8"), "J4 a plant that proves -> red")

    def refused(fn):
        try:
            fn()
        except M.Refused:
            return True
        return False
    p = M.read(M.PROPS)
    say(refused(lambda: M.build(props=p.replace(" // @K8", "", 1))), "G1 an untagged assert -> refused")
    say(refused(lambda: M.chip_params(M.read(M.TOP).replace("pe_engine #(", "pe_engine2 #(", 1))),
        "G2 project.v's pe_engine instance gone -> refused")
    def cert(names, late=0):
        return {n: {"cert": {"status": "certified"}, "lanes": {"0": {"max_late": late, "R": 0}}} for n in names}
    say(any(" S1 " in q for q in scope_problems({"x": b""}, cert(["x"], LATE_MAX - WAIT_CAP))), "S1 a certified lane 24,576 cycles late -> red")

    def planted(pick, **over):
        """the first real image word `pick` accepts, rewritten in a copy of its image"""
        for name, img in sorted(real_images.items()):
            for ln in range(I.N_LANES):
                for w, x in PC.lane_words(img, ln, I):
                    if pick(x):
                        y = {f: x[f] for f in x}
                        y.update({k: v(x) for k, v in over.items()})
                        a = I.ACT_BASE + w * I.ACT_BYTES
                        b = bytearray(img)
                        b[a:a + I.ACT_BYTES] = I._pack(I.ACT_FIELDS, tuple(y[f[0]] for f in I.ACT_FIELDS), I.ACT_BYTES)
                        return {name: bytes(b)}
        return {}
    p2 = planted(lambda x: LC.arm_win(x, I), mod=lambda x: x["mod"] | I.ARM_MOD_LEVEL2)
    say(any(" S2 " in q for q in scope_problems(p2, cert(p2))), "S2 a windowed ARM made two-pin -> red")
    p3 = planted(lambda x: LC.is_rec_rx(x, I) and x["delay"] >= REC_MIN_D, delay=lambda x: REC_MIN_D - 1)
    say(any(" S3 " in q for q in scope_problems(p3, cert(p3))), "S3 a recovered bit of 15 cycles -> red")
    return bad


def main() -> int:
    print("GATE engine-proof: the scheduler contracts, proved on src/pe_engine.v")
    images = dict(GB.corpus())
    bad = mustfires(images)
    unknown = [c for c in CONTRACTS if c not in rtl_contracts.RTL_CONTRACTS]
    if unknown:
        print("  *** not in model/rtl_contracts.py: %s" % ", ".join(unknown))
        bad += 1
    with open(os.path.join(HERE, "branch_budget.json"), encoding="utf-8") as fh:
        record = json.load(fh)["images"]
    sp = scope_problems(images, record)
    cert = sum(r["cert"].get("status") == "certified" for r in record.values())
    print("  %s scope S1..S3: %d certified images of %d" % ("ok " if not sp else "***", cert, len(images)))
    for q in sp:
        print("      | " + q)
    bad += len(sp)
    for n, qs in word_scope(images).items():
        if record.get(n, {}).get("cert", {}).get("status") != "certified":
            print("      not certified, and outside the proof's scope: %s (%s)" % (n, "; ".join(qs)))
    try:
        how, sby = FM.resolve()
    except FM.CouldNotRun as e:
        print("  *** COULD NOT RUN: %s -- no proof ran, so none passed" % e)
        print("GATE engine-proof: COULD NOT RUN")
        return 1
    FM.banner(how, sby)
    tmp = tempfile.mkdtemp(prefix="pe_engproof_")
    try:
        bad += proofs(Solver(how, sby, tmp))
    except M.Refused as e:
        print("  *** generator refused: %s" % e)
        bad += 1
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    for c, (goals, how_much) in CONTRACTS.items():
        print("  contract %-20s %-10s %s" % (c, "+".join(goals), "whole" if how_much == "whole"
                                              else "part; not here: " + how_much))
    if bad:
        print("GATE engine-proof: FAILED (%d)" % bad)
        return 1
    print("GATE engine-proof: PASSED")
    return 0


def proofs(sv):
    bad, t0 = 0, time.time()

    def report(label, probs):
        nonlocal bad
        if probs:
            bad += 1
            print("  *** %-28s %s" % (label, "; ".join(probs)))
        return not probs

    print("  chip parameters: %s" % " ".join("%s=%d" % kv for kv in sorted(M.chip_params().items())))
    text, _ = M.build(base=True)
    err = sv.model("base", text)
    if err:
        report("base", [err])
    else:
        sv.bash("timeout %d yosys-smtbmc -s yices --presat --unroll --noprogress -t %d base.smt2 "
                "> base.log 2>&1; echo $? > base.rc" % (GOAL_TIMEOUT, BASE_DEPTH))
        rc, log = sv.result("base")
        if report("base", judge("BASE", log, rc, text.split("\n"), None)):
            print("  ok  base: every property, %d cycles from reset" % BASE_DEPTH)

    text, goals = M.build()
    lines = text.split("\n")
    index = {n: i for i, (n, _l) in enumerate(goals)}
    for _c, (gs, _h) in CONTRACTS.items():
        missing = [g for g in gs if g not in index]
        if missing:
            report("contracts", ["no such goal: %s" % missing])
    err = sv.model("eng", text)
    if err:
        report("engine", [err])
        return bad
    jobs, vac = [], []
    for n, (tag, per_lane) in enumerate(goals):
        if tag.startswith("V_"):
            vac.append((tag, n, 1, tag))
        else:
            jobs += ([("%s_%d" % (tag, ln), n, ln, tag) for ln in range(I.N_LANES)]
                     if per_lane and tag in SPLIT else [(tag, n, None, tag)])
    sv.prove("eng", jobs + vac)
    good = 0
    for jid, _n, _ln, tag in jobs:
        rc, log = sv.result(jid)
        good += report(jid, judge("PASS", log, rc, lines, tag))
    print("  %s goals: %d of %d proved by induction (%d properties)"
          % ("ok " if good == len(jobs) else "***", good, len(jobs), len(goals) - len(vac)))
    for jid, _n, _ln, tag in vac:
        rc, log = sv.result(jid)
        if report(jid, judge("FAIL", log, rc, lines, tag)):
            print("  ok  not vacuous: %s" % tag[2:].lower())

    for plant, tag in PLANTS:
        sub = run_contracts.SUBS.get(plant)
        if sub is None and "`ifdef %s\n" % plant not in M.read(M.RTL):
            report(plant, ["neither an `ifdef` of pe_engine.v nor a scratch plant"])
            continue
        text, _ = M.build(edits=sub or ())
        err = sv.model(plant, text, None if sub else plant)
        if not err:
            lane = 1
            sv.prove(plant, [(plant + "_p", index[tag], lane, tag)])
            rc, log = sv.result(plant + "_p")
        if report(plant, [err] if err else judge("FAIL", log, rc, text.split("\n"), tag)):
            print("  ok  plant %-16s refuted at %s" % (plant, tag))
    print("  proof time %.0f s" % (time.time() - t0))
    return bad


if __name__ == "__main__":
    sys.exit(main())
