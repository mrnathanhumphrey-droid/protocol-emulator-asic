"""claims -- THE CLAIMS LEDGER: one source for every number the entry publishes.

    python model/claims.py write     # recompute docs/claims.json, then fill every marked number
    python model/claims.py check     # exit 1 on any drift (what model/gate_claims.py runs)
    python model/claims.py show      # the ledger as a table
    python model/claims.py scan F..  # read-only: a paper or page file against the ledger

WHY (the 12-26 cold-judge audit). The README, VERIFICATION, the TT datasheet (info.md), the
validation plan, the records index, the paper and the product page disagreed in 24 places:
240 vs 241 planted defects, 164 vs 165 gates, 151 vs 177 Lean files, "12 of 29" vs "42 of 42"
contracts, an A2 record bound to the wrong commit, RP2350B vs RP2040, a stale hand-kept table.
Most pairs were both true -- at different commits. So every entry here says WHEN it is true:

    at = TAG           counted at the lock tag, TAG below (the submitted design; the owner's ruling is that
                       the headline numbers are reported at the tag)
    at = "HEAD"        counted on the commit under test (the branch after the tag)
    at = <record>      read from a committed record (a bench run, the harden, the A2 suite)

and every entry is COMPUTED from its source in the repo, except the few marked kind "manual",
which name where the number came from (a GitHub run page, the Tiny Tapeout docs).

HOW DOCUMENTS READ IT. A published number is written between markers, the way
docs/HOST_FIRMWARE.md's `gen:` values are:  <!--claim:mutants.tag.killed-->233<!--/claim-->.
`write` fills every marker from the ledger; `check` is red when
  1. docs/claims.json differs from what the sources compute now (a source moved: run `write`);
  2. a marked number differs from the ledger, or names an id the ledger does not have;
  3. a document listed for a claim no longer carries its marker;
  4. a STALE phrase (a known-wrong form found by the audit) is back in a published document;
  5. the records index's hand-kept table says "not yet run" for a program that has a PASS record.
The paper and the page live outside the repo: `scan` reads them (read-only) and lists every
number that differs from the ledger, for their editors.
"""
from __future__ import annotations

import ast
import glob
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:                                   # noqa: BLE001
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "test"), os.path.join(ROOT, "fpga", "host")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

LEDGER = os.path.join("docs", "claims.json")
TAG = "v2.2-lock"
REC = "fpga/bench/switchboard/records/"

#: the published documents (repo-relative) the markers and the stale phrases are checked in
DOCS = ("README.md", "docs/VERIFICATION.md", "docs/info.md", "docs/HW_VALIDATION_PLAN.md",
        "docs/ARCHITECTURE.md", "docs/HOST_FIRMWARE.md", "docs/HW_BENCH.md", "docs/README.md",
        "docs/HOST_INTERFACE.md", "fpga/bench/switchboard/records/INDEX.md", "lean/JLane/README.md")

MARK = re.compile(r"<!--claim:(?P<id>[A-Za-z0-9_.\-]+)-->(?P<v>.*?)<!--/claim-->", re.S)


# ---------------------------------------------------------------------------------------------
# reading the tree at HEAD (the working tree) and at the tag (git)
# ---------------------------------------------------------------------------------------------
def _git(*args, root=None):
    r = subprocess.run(["git", "-C", root or ROOT] + list(args), capture_output=True,
                       text=True, encoding="utf-8", errors="replace")
    return r.stdout if r.returncode == 0 else None


def tag_commit(root=None):
    out = _git("rev-parse", "--verify", "-q", TAG + "^{commit}", root=root)
    return out.strip() if out else None


def read(rel, ref=None, root=None):
    """A file's text: the working tree when ref is None, else `git show ref:rel`."""
    if ref is None:
        p = os.path.join(root or ROOT, rel.replace("/", os.sep))
        if not os.path.isfile(p):
            return None
        with open(p, encoding="utf-8", errors="replace") as fh:
            return fh.read()
    return _git("show", "%s:%s" % (ref, rel), root=root)


def ls(ref, path, root=None):
    """Repo-relative file names under `path` at `ref` (non-recursive)."""
    out = _git("ls-tree", "--name-only", "%s:%s" % (ref, path), root=root) or ""
    return [path.rstrip("/") + "/" + x for x in out.split()]


def gates_of(run_gates_text):
    """ci/run_gates.sh's GATES=( ... ), the same parse as gate_meta.gate_list()."""
    body = run_gates_text[run_gates_text.index("GATES=("):]
    body = body[:body.index("\n)")]
    return sorted(set(re.findall(r"^\s+([a-z][\w/.-]*\.(?:py|sh))", body, re.M)))


def prepush_of(text):
    return [ln.split()[1] for ln in text.splitlines() if ln.startswith("prepush ")]


def shards_of(text):
    return sorted({ln.split()[0] for ln in text.splitlines()
                   if ln.strip() and not ln.lstrip().startswith("#")})


def _dict_keys(text, name):
    """Keys of a module-level dict literal `name = {...}` (values may be names)."""
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.Dict) \
                and any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
            return {k.value for k in node.value.keys if isinstance(k, ast.Constant)}
    raise ValueError("no module-level dict %s" % name)


def _tuple_literal(text, name):
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign) \
                and any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
            return ast.literal_eval(node.value)
    raise ValueError("no module-level %s" % name)


_MUT = re.compile(r"`(?:ifn?def|elsif)\s+(M_[A-Z0-9_]+)")


def mutants(ref=None, root=None):
    """(planted, killed, survivors) as gate_mutant_kills counts them: every `ifdef/ifndef/elsif
    M_*` in src/*.v, test/*.v, test/*.vh (probe_* excluded), split by KILLERS / SURVIVORS."""
    if ref is None:
        import gate_mutant_kills as mk
        found = mk.discover()
        kill, surv = set(mk.KILLERS), set(mk.SURVIVORS)
    else:
        files = [f for d in ("src", "test") for f in ls(ref, d, root)
                 if (f.startswith("src/") and f.endswith(".v"))
                 or (f.startswith("test/") and (f.endswith(".v") or f.endswith(".vh")))]
        found = set()
        for f in files:
            if os.path.basename(f).startswith("probe_"):
                continue
            found |= set(_MUT.findall(read(f, ref, root) or ""))
        mkt = read("model/gate_mutant_kills.py", ref, root)
        kill, surv = _dict_keys(mkt, "KILLERS"), _dict_keys(mkt, "SURVIVORS")
    return len(found), len(found & kill), len(found & surv)


def lean_counts(ref=None, root=None):
    """(Lean files in lean/JLane/JLane/, published theorems = gate_lean_build.KEY)."""
    if ref is None:
        files = glob.glob(os.path.join(root or ROOT, "lean", "JLane", "JLane", "*.lean"))
    else:
        files = [f for f in ls(ref, "lean/JLane/JLane", root) if f.endswith(".lean")]
    key = _tuple_literal(read("model/gate_lean_build.py", ref, root), "KEY")
    return len(files), len(key)


def _load_pair(ref, root):
    """gate_lean_build and rtl_contracts as they are at `ref` (imported from a temp copy)."""
    with tempfile.TemporaryDirectory(prefix="claims_") as tmp:
        return _load_pair_in(ref, root, tmp)


def _load_pair_in(ref, root, tmp):
    mods = {}
    for name in ("rtl_contracts", "gate_lean_build"):
        path = os.path.join(tmp, name + ".py")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(read("model/%s.py" % name, ref, root))
        spec = importlib.util.spec_from_file_location("_claims_%s_%s" % (name, ref.replace(".", "_")
                                                                           .replace("-", "_")), path)
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        mods[name] = m
    return mods["gate_lean_build"], mods["rtl_contracts"]


def contracts(ref=None, root=None):
    """(RTL contracts with a present must-fire, RTL contracts) -- rtl_contracts.summary."""
    if ref is None:
        import gate_lean_build as glb
        import rtl_contracts as rc
    else:
        glb, rc = _load_pair(ref, root)
    s = rc.summary(glb.PREMISES)
    return s[2], s[1]


def premises(thm):
    """Distinct premise binders the registry lists for a published theorem (HEAD)."""
    import gate_lean_build as glb
    p = glb.PREMISES[thm]
    b = set(p.get("shape", ()))
    for sec in ("applies", "contract"):
        for v in p[sec].values():
            b |= set(v)
    return len(b)


def record(rel, root=None):
    with open(os.path.join(root or ROOT, rel.replace("/", os.sep)), encoding="utf-8") as fh:
        return json.load(fh)


def pass_records(root=None):
    """{program: [(record path, record)]} of PASS records (records_index's reader)."""
    import records_index as ri
    out = {}
    for prog, recs in ri.records().items():
        out[prog] = [(p, d) for p, d in recs if d.get("verdict") == "PASS"]
    return out


# ---------------------------------------------------------------------------------------------
# THE LEDGER
# ---------------------------------------------------------------------------------------------
def _n(v):
    """A count as the documents print it: thousands with a comma."""
    return "{:,}".format(v)


def _entry(cid, value, text, at, source, sentence, kind="computed", docs=()):
    """One claim. A standalone N in the sentence is replaced by the printed value."""
    if text is not None:
        sentence = re.sub(r"\bN\b", text, sentence)
    return {"id": cid, "value": value, "text": text, "at": at, "source": source,
            "sentence": sentence, "kind": kind, "docs": list(docs)}


def compute(root=None, tag_ok=None):
    """[entry] -- every claim, computed now. Tag entries need the tag; without it (a shallow
    clone) they are None and `check` keeps the ledger's tag values (a tag cannot move)."""
    root = root or ROOT
    if tag_ok is None:
        tag_ok = tag_commit(root) is not None
    E = []
    V, R, I, P, A = ("docs/VERIFICATION.md", "README.md", "docs/info.md",
                     "docs/HW_VALIDATION_PLAN.md", "docs/ARCHITECTURE.md")

    # ---- the lock --------------------------------------------------------------------------
    tc = tag_commit(root) if tag_ok else None
    E.append(_entry("lock.tag_commit", tc and tc[:8], tc and tc[:8], TAG,
                    "git rev-parse %s^{commit}" % TAG,
                    "The design of record is the tag %s; after it, src/ changes only by the V2E7 and "
                    "V2E8 fixes in pe_engine.v and one layout step in config.json." % TAG))

    # ---- the gate suite --------------------------------------------------------------------
    g_head = len(gates_of(read("ci/run_gates.sh", None, root)))
    E.append(_entry("gates.head", g_head, _n(g_head), "HEAD",
                    "ci/run_gates.sh GATES (gate_meta.gate_list)",
                    "The gate suite (ci/run_gates.sh) has N gates on the branch head.", docs=(V,)))
    if tag_ok:
        g_tag = len(gates_of(read("ci/run_gates.sh", TAG, root)))
        E.append(_entry("gates.tag", g_tag, _n(g_tag), TAG,
                        "ci/run_gates.sh GATES at the tag",
                        "At %s the gate suite had N gates (the GitHub run of record is on "
                        "the tagged commit)." % TAG, docs=(V,)))
    else:
        E.append(None)
    pp = len(prepush_of(read("ci/prepush.txt", None, root)))
    E.append(_entry("gates.prepush.head", pp, _n(pp), "HEAD", "ci/prepush.txt `prepush` rows",
                    "N of the gates also run before every push (.githooks/pre-push).", docs=(V,)))
    sh = len(shards_of(read("ci/shards.txt", None, root)))
    E.append(_entry("gates.shards.head", sh, _n(sh), "HEAD", "ci/shards.txt shard names",
                    "The suite runs in N CI shards.", docs=(V,)))

    # ---- planted defects (mutants) ---------------------------------------------------------
    names = ("planted", "killed", "survivors")
    if tag_ok:
        for k, v in zip(names, mutants(TAG, root)):
            E.append(_entry("mutants.tag." + k, v, _n(v), TAG,
                            "gate_mutant_kills.discover / KILLERS / SURVIVORS at the tag",
                            "At %s, N %s" % (TAG, {
                                "planted": "defects are planted in the RTL or the benches (the "
                                           "headline, reported at the tag).",
                                "killed": "of the planted defects have a named gate that kills "
                                          "them.",
                                "survivors": "planted defects are declared survivors, each with "
                                             "its reason."}[k]),
                            docs=(V,)))
    else:
        E.extend([None] * 3)
    for k, v in zip(names, mutants(None, root)):
        E.append(_entry("mutants.head." + k, v, _n(v), "HEAD",
                        "gate_mutant_kills.discover / KILLERS / SURVIVORS",
                        "On the branch head (after the tag; the RTL changed by the V2E7 and V2E8 fixes only), N defects %s."
                        % {"planted": "are planted", "killed": "have a named killer",
                           "survivors": "are declared survivors"}[k], docs=(V,)))

    # ---- Lean ------------------------------------------------------------------------------
    if tag_ok:
        f, t = lean_counts(TAG, root)
        E.append(_entry("lean.files.tag", f, _n(f), TAG, "lean/JLane/JLane/*.lean at the tag",
                        "At %s the Lean library had N files." % TAG, docs=(V,)))
        E.append(_entry("lean.theorems.tag", t, _n(t), TAG, "gate_lean_build.KEY at the tag",
                        "At %s N published theorems were checked by gate_lean_build "
                        "(axioms, premises)." % TAG, docs=(V, "lean/JLane/README.md")))
    else:
        E.extend([None] * 2)
    f, t = lean_counts(None, root)
    E.append(_entry("lean.files.head", f, _n(f), "HEAD", "lean/JLane/JLane/*.lean",
                    "On the branch head the Lean library has N files.", docs=(V,)))
    E.append(_entry("lean.theorems.head", t, _n(t), "HEAD", "gate_lean_build.KEY",
                    "On the branch head N published theorems are checked by gate_lean_build.",
                    docs=(V, "lean/JLane/README.md")))
    for thm, cid in (("closeA_joint_rel_t_PSH", "lean.premises.psh"),
                     ("closeA_joint_rel_t_PSHFO", "lean.premises.pshfo")):
        v = premises(thm)
        E.append(_entry(cid, v, _n(v), "HEAD", "gate_lean_build.PREMISES[%s] binders" % thm,
                        "%s has N premises, each classed in gate_lean_build (HEAD; the theorem "
                        "was proved after v2.2-lock)." % thm, docs=(V,)))

    # ---- RTL contracts ---------------------------------------------------------------------
    if tag_ok:
        pres, tot = contracts(TAG, root)
        E.append(_entry("contracts.tag.present", pres, _n(pres), TAG,
                        "rtl_contracts.summary at the tag", "At %s, N RTL contracts had a "
                        "planted-fault must-fire present (the rest owed)." % TAG, docs=(V,)))
        E.append(_entry("contracts.tag.total", tot, _n(tot), TAG, "rtl_contracts.summary at the tag",
                        "At %s the contract list had N RTL contracts." % TAG, docs=(V,)))
    else:
        E.extend([None] * 2)
    pres, tot = contracts(None, root)
    E.append(_entry("contracts.head.present", pres, _n(pres), "HEAD", "rtl_contracts.summary",
                    "On the branch head, N RTL contracts have a monitor and a planted fault.",
                    docs=(V,)))
    E.append(_entry("contracts.head.total", tot, _n(tot), "HEAD", "rtl_contracts.summary",
                    "On the branch head the contract list has N RTL contracts.", docs=(V,)))

    # ---- the A2 (response-time) suite of record --------------------------------------------
    a2 = record("model/a2_of_record.json", root)
    E.append(_entry("a2.commit", a2["sha"][:8], a2["sha"][:8], "model/a2_of_record.json",
                    "model/a2_of_record.json sha", "The analysis suite of record is bound to this "
                    "commit (gate_a2_record re-hashes its inputs on every run).", docs=(V,)))
    for k in ("passed", "total"):
        v = int(a2["result"][k])
        E.append(_entry("a2." + k, v, _n(v), "model/a2_of_record.json",
                        "model/a2_of_record.json result.%s" % k,
                        "The analysis suite: passed of total gates green at 60 MHz.", docs=(V,)))

    # ---- the harden of record --------------------------------------------------------------
    h = record("model/harden_of_record.json", root)
    t = record("model/timing_of_record.json", root)
    E.append(_entry("harden.run", h["run"], h["run"], "model/harden_of_record.json",
                    "model/harden_of_record.json run", "The harden of record is GitHub harden.yml "
                    "run N.", docs=(V,)))
    E.append(_entry("harden.commit", h["sha"][:7], h["sha"][:7], "model/harden_of_record.json",
                    "model/harden_of_record.json sha", "The harden of record ran on this commit "
                    "(%s plus the V2E7 and V2E8 fixes and the Metal2 notch fill)." % TAG, docs=(V,)))
    E.append(_entry("harden.target_density_pct", t["ship_density_pct"], str(t["ship_density_pct"]),
                    "model/timing_of_record.json", "timing_of_record.ship_density_pct "
                    "(= src/config.json PL_TARGET_DENSITY_PCT)",
                    "The placer's TARGET density is N % (a flow setting, not the utilisation)."))
    corners = ("slow", "typical", "fast")
    for row, c in zip(t["timing"], corners):
        s = "%.2f" % row["slow_setup_ns"]
        E.append(_entry("timing.setup_ns." + c, float(s), "+" + s, "model/timing_of_record.json",
                        "timing_of_record.timing[%s].slow_setup_ns" % c,
                        "Worst setup slack at the %s corner, ns, at 60 MHz." % c, docs=(V,)))
    for row, c in zip(t["timing"], corners):
        s = "%.3f" % row["worst_hold_ns"]
        E.append(_entry("timing.hold_ns." + c, float(s), "+" + s, "model/timing_of_record.json",
                        "timing_of_record.timing[%s].worst_hold_ns" % c,
                        "Worst hold slack at the %s corner, ns." % c, docs=(V,)))
    hs = "%.2f" % t["timing"][0]["slow_setup_ns"]
    hh = "%.2f" % min(r["worst_hold_ns"] for r in t["timing"])
    E.append(_entry("timing.setup_ns.headline", float(hs), "+" + hs, "model/timing_of_record.json",
                    "timing_of_record slow-corner setup", "Signoff setup slack (slow corner).",
                    docs=(R,)))
    E.append(_entry("timing.hold_ns.headline", float(hh), "+" + hh, "model/timing_of_record.json",
                    "timing_of_record worst hold over the corners",
                    "Signoff hold slack (worst corner).", docs=(R,)))

    # ---- bench records ---------------------------------------------------------------------
    u = record(REC + "usb_live_2026-12-26_hwsb6_run7.json", root)
    cap = u["capture"]["summary"]
    usb = (("usb.address", u["address"], "address Windows assigned"),
           ("usb.note_chars", len(u["text"]), "characters typed (the note)"),
           ("usb.reports_taken", u["reports_taken"],
            "key reports the host took over the whole run, a press and a release per character "
            "(the responder's count)"),
           ("usb.capture_reports", cap["key_reports_acked"],
            "key reports ACKed in the 20 s capture"),
           ("usb.capture_chars", cap["characters_on_wire"], "characters in the 20 s capture"),
           ("usb.capture_crc_errors", cap["crc_errors"], "CRC errors decoded off the wire"))
    for cid, v, what in usb:
        docs = (V,) if cid in ("usb.address", "usb.capture_crc_errors") else (V, P)
        E.append(_entry(cid, v, _n(v), REC + "usb_live_2026-12-26_hwsb6_run7.json",
                        "the record of the filmed run (run 7)",
                        "USB live run 7 (HW-SB6): %s." % what, kind="record", docs=docs))
    b = record(REC + "b3b_2026-12-24_hwsb5.json", root)
    bb = b["capture"]["bursts"][0]
    five = (("five.uart_rx_paired", b["part"]["b3b_rx"]["paired"],
             "UART frames received by the chip and paired, of"),
            ("five.uart_rx_frames", b["part"]["b3b_rx"]["uart_frames"], "UART frames sent to it"),
            ("five.uart_tx_frames", bb["tx"]["frames"], "UART frames transmitted, judged off the pins"),
            ("five.spi_master_frames", bb["master"]["frames"], "SPI master frames on the capture"),
            ("five.spi_target_frames", bb["target"]["frames"], "SPI target frames on the capture"))
    for cid, v, what in five:
        E.append(_entry(cid, v, _n(v), REC + "b3b_2026-12-24_hwsb5.json",
                        "part.b3b_rx / capture.bursts[0]",
                        "Five lanes at once (B3b, HW-SB5): %s." % what, kind="record", docs=(V,)))
    am = sorted(glob.glob(os.path.join(root, REC.replace("/", os.sep), "am[0-9][0-9]_*_take1.json")))
    amv = [json.load(open(p, encoding="utf-8")) for p in am]
    ok = sum(1 for d in amv if d.get("capture_verdict") == "PASS")
    E.append(_entry("i2s_dmx.capture_pass", ok, _n(ok), REC + "am*_take1.json",
                    "capture_verdict of the A-minor take-1 records",
                    "I2S + DMX512, A-minor sequence: steps whose capture judged PASS.",
                    kind="record", docs=(V,)))
    E.append(_entry("i2s_dmx.steps", len(amv), _n(len(amv)), REC + "am*_take1.json",
                    "count of A-minor take-1 records", "I2S + DMX512, A-minor sequence: steps.",
                    kind="record", docs=(V,)))

    # ---- the assembler's certificates over the tracked images ----------------------------
    bb_ = record("model/branch_budget.json", root)["images"]
    st = [((v.get("cert") or {}).get("status")) for v in bb_.values()]
    E.append(_entry("certs.images", len(st), _n(len(st)), "HEAD", "model/branch_budget.json images",
                    "The certificate record covers N tracked images (every image the gates load)."))
    E.append(_entry("certs.certified", st.count("certified"), _n(st.count("certified")), "HEAD",
                    "model/branch_budget.json images[*].cert.status == certified",
                    "N of them are certified by the assembler (J = 1 under the lane certificate); "
                    "the rest are refused by name. Not the same count as gate_lane_cert's "
                    "window-certified images."))

    # ---- bitstreams the PASS records ran on ------------------------------------------------
    pr = pass_records(root)
    shas = sorted({d["bitstream_sha256"][:8] for recs in pr.values() for _p, d in recs
                   if d.get("bitstream_sha256")})
    E.append(_entry("bench.bitstreams", len(shas), _n(len(shas)), "records/*.json",
                    "distinct bitstream_sha256 over PASS records (records_index)",
                    "PASS records ran on N distinct switchboard bitstreams: " + ", ".join(shas),
                    kind="record"))
    nob = sorted(p for recs in pr.values() for p, d in recs if not d.get("bitstream_sha256"))
    E.append(_entry("bench.pass_without_bitstream", len(nob), _n(len(nob)), "records/*.json",
                    "PASS records with no bitstream_sha256", "PASS records that carry no "
                    "bitstream hash (run from a worktree without the .bit): " + ", ".join(nob),
                    kind="record"))

    # ---- manual: no machine source in the repo ---------------------------------------------
    E.extend(manual())
    return E


def manual():
    """Numbers with no machine source in the repo; each names where it came from."""
    V, R, I, A = "docs/VERIFICATION.md", "README.md", "docs/info.md", "docs/ARCHITECTURE.md"
    return [
        _entry("harden.utilisation_pct", 61.39, "61.39", "harden run 52680396610",
               "manual: the sign-off utilisation in run 52680396610's reports (no record field)",
               "61.39 % utilisation at sign-off (the target density is 60 %).", kind="manual",
               docs=(V, A)),
        _entry("ci.run_of_record", "49933070951", "49933070951", TAG,
               "manual: GitHub Actions run page (12 of 12 jobs) on the tagged commit",
               "A complete GitHub run of the suite is green on the tagged commit of %s." % TAG,
               kind="manual", docs=(V,)),
        _entry("host.demo_mcu", "RP2350B", "RP2350B", "Tiny Tapeout demo board v3",
               "manual: Tiny Tapeout's own SDK, tt-micropython-firmware src/ttboard/pins/"
               "gpio_map_dbv3.py (GPIOMapTTDBv3): the project's outputs sit on GPIO 33..40, which only "
               "the RP2350B has (an RP2040 has GPIO 0..29). Earlier demo boards carried an RP2040.",
               "The Tiny Tapeout demo board (v3) carries an RP2350B as the host microcontroller; "
               "earlier demo boards carried an RP2040.", kind="manual",
               docs=(I, A, "docs/HOST_FIRMWARE.md")),
        _entry("i2c.fast_khz.formula", 397, "397", "VERIFICATION timing table",
               "manual: the lane's design rate (SCL period formula); gate_stored_numbers RD1 owns "
               "the timing table", "I2C fast mode: 397 kHz by formula, 393.7 kHz in simulation, "
               "370.4 kHz on the board (~3.2 kOhm pull-ups). Not 400 kHz.", kind="manual"),
        _entry("i2c.fast_khz.simulated", 393.7, "393.7", "VERIFICATION section 1", "manual: run_i2c sim",
               "I2C fast mode measured in simulation.", kind="manual", docs=(V,)),
        _entry("i2c.fast_khz.board", 370.4, "370.4", "VERIFICATION section 1",
               "manual: the bench capture", "I2C fast mode on the board.", kind="manual",
               docs=(V,)),
    ]


def ledger_doc(entries):
    return {"_doc": "THE CLAIMS LEDGER -- generated by `python model/claims.py write`; do not edit. "
                    "Each entry: value, the text the documents print, when it is true (at), its "
                    "source, the sentence it supports, kind (computed / record / manual) and the "
                    "documents that must carry it. Checked by model/gate_claims.py.",
            "tag": TAG, "claims": entries}


def load(root=None):
    p = os.path.join(root or ROOT, LEDGER)
    if not os.path.isfile(p):
        return None
    with open(p, encoding="utf-8") as fh:
        return json.load(fh)


def merged(computed, old):
    """The computed entries, tag entries kept from the old ledger where the tag is unreachable."""
    have = {e["id"]: e for e in computed if e}
    if old:
        for e in old.get("claims", []):
            if e["id"] not in have and e["at"] == TAG:
                have[e["id"]] = e
    order = [e["id"] for e in (old or {}).get("claims", [])]
    out = [have[i] for i in order if i in have]
    out += [e for i, e in have.items() if i not in order]
    return out


# ---------------------------------------------------------------------------------------------
# THE CHECKS (each pure over its inputs, so gate_claims can plant into them)
# ---------------------------------------------------------------------------------------------
def ledger_problems(stored, computed):
    """[problem]: the ledger file against the sources now. `computed` may hold None for tag
    entries that could not be computed (no tag in this clone) -- those are not compared."""
    probs = []
    st = {e["id"]: e for e in (stored or {}).get("claims", [])}
    for e in computed:
        if e is None:
            continue
        s = st.get(e["id"])
        if s is None:
            probs.append("ledger: %s is computed (%s) but not in docs/claims.json -- run "
                         "`python model/claims.py write`" % (e["id"], e["text"]))
            continue
        for k in ("value", "text", "at", "docs"):
            if s.get(k) != e[k]:
                probs.append("ledger: %s %s is %r in docs/claims.json, the source (%s) says %r -- "
                             "run `python model/claims.py write`" % (e["id"], k, s.get(k),
                                                                     e["source"], e[k]))
    ids = {e["id"] for e in computed if e}
    for i, s in st.items():
        if i not in ids and s.get("at") != TAG:
            probs.append("ledger: %s is in docs/claims.json but no source computes it -- stale" % i)
    return probs


def stale_phrases():
    """(regex, documents, why): known-wrong forms from the 12-26 audit. Red wherever they return."""
    host = ("README.md", "docs/info.md", "docs/ARCHITECTURE.md", "docs/HOST_FIRMWARE.md",
            "docs/HOST_INTERFACE.md", "docs/README.md")
    return [
        (r"demo board'?s? RP2040|RP2040 (?:on|of) the demo board|\(the RP2040\)", host,
         "the Tiny Tapeout demo board (v3)'s host MCU is an RP2350B (ttboard gpio_map_dbv3: GPIO 33..40)"),
        (r"checked in simulation", ("docs/info.md",),
         "pre-bench wording: every listed protocol has also run on the FPGA bench"),
        (r"bound to commit (?!<!--claim:a2\.commit-->)|recorded against\s+commit (?!<!--claim)",
         ("docs/VERIFICATION.md",), "the A2 record's commit must be the ledger's (a2.commit)"),
        (r"FPGA prototype running the chip's RTL\s*\(`fpga/rtl/pe_fpga_core\.v`\)",
         ("docs/HW_BENCH.md",), "the switchboard results run on fpga/rtl/pe_bench_core.v; "
                                "pe_fpga_core.v is the v1 witnesses' glue"),
        (r"into one bitstream", ("docs/VERIFICATION.md",),
         "the switchboard has had several bitstreams (HW-SB to HW-SB6)"),
        (r"(?i)\b392 / 392\b", ("docs/HW_VALIDATION_PLAN.md", "docs/VERIFICATION.md"),
         "392 is the chip's report count over the run; the capture ACK count is 229 / 229"),
        (r"formally synthesi[sz]ed", DOCS, "no document says the envelope is synthesised"),
    ]


def doc_problems(texts, ledger):
    """[problem] over {doc: text}: every marker's number equals the ledger's text, every id is
    known, every document a claim lists carries its marker, no stale phrase is back."""
    probs = []
    by = {e["id"]: e for e in (ledger or {}).get("claims", [])}
    seen = {}
    for doc, text in sorted(texts.items()):
        if text is None:
            continue
        for m in MARK.finditer(text):
            line = text.count("\n", 0, m.start()) + 1
            e = by.get(m.group("id"))
            seen.setdefault(m.group("id"), set()).add(doc)
            if e is None:
                probs.append("%s:%d marks %r, which the ledger does not have" % (doc, line,
                                                                                m.group("id")))
            elif m.group("v") != e["text"]:
                probs.append("%s:%d says %s = %r; the ledger (%s, at %s) says %r -- run "
                             "`python model/claims.py write`" % (doc, line, m.group("id"),
                                                                 m.group("v"), e["source"],
                                                                 e["at"], e["text"]))
    for i, e in sorted(by.items()):
        for doc in e.get("docs", []):
            if doc in texts and doc not in seen.get(i, set()):
                probs.append("%s no longer carries %s (%s) -- the ledger lists it there"
                             % (doc, i, e["sentence"][:70]))
    for pat, docs, why in stale_phrases():
        for doc in docs:
            text = texts.get(doc)
            if not text:
                continue
            for m in re.finditer(pat, text):
                line = text.count("\n", 0, m.start()) + 1
                probs.append("%s:%d stale phrase %r: %s" % (doc, line, m.group(0), why))
    return probs


_HAND = re.compile(r"^\| (?P<test>[^|]+) \| (?P<progs>[^|]+) \|(?P<rest>.*)$", re.M)


def index_problems(index_text, passes):
    """[problem]: a row of INDEX.md's hand-kept table (between the RUN-NOTES markers) whose
    verdict cell says 'not yet run' (with no 'since' pointer) for a program that has a PASS record,
    and a PASS record whose bitstream the index's bitstream table does not list."""
    probs = []
    if not index_text or "<!-- RUN-NOTES BEGIN" not in index_text:
        return ["INDEX.md: no RUN-NOTES block"]
    listed = set(re.findall(r"^\| `([0-9a-f]{8})` \|", index_text[:index_text.index("## By program")]
                            if "## By program" in index_text else "", re.M))
    used = {d["bitstream_sha256"][:8] for recs in passes.values() for _p, d in recs
            if d.get("bitstream_sha256")}
    for b in sorted(used - listed):
        probs.append("INDEX.md: PASS records ran on bitstream %s, which the bitstream table does not "
                     "list (fpga/host/records_index.py HEAD)" % b)
    notes = index_text[index_text.index("<!-- RUN-NOTES BEGIN"):]
    for m in _HAND.finditer(notes):
        cells = [c.strip() for c in m.group("rest").split("|")]
        # cells after the program column: record(s), capture(s), bitstream, VERDICT, other
        if len(cells) < 4 or not cells[3].startswith("not yet run") or "since" in cells[3]:
            continue
        for prog in re.findall(r"`([^`]+)`", m.group("progs")):
            if passes.get(prog):
                probs.append("INDEX.md hand-kept table: %s `%s` says %r, but %d PASS record(s) "
                             "exist (e.g. %s); say which" % (m.group("test").strip(), prog, cells[3][:30],
                                                    len(passes[prog]),
                                                    sorted(p for p, _d in passes[prog])[-1]))
    return probs


def texts_now(root=None):
    return {d: read(d, None, root) for d in DOCS}


# ---------------------------------------------------------------------------------------------
# write / check / scan
# ---------------------------------------------------------------------------------------------
def fill(text, by):
    return MARK.sub(lambda m: "<!--claim:%s-->%s<!--/claim-->"
                    % (m.group("id"), by[m.group("id")]["text"] if m.group("id") in by
                       else m.group("v")), text)


def write(root=None):
    root = root or ROOT
    led = ledger_doc(merged(compute(root), load(root)))
    with open(os.path.join(root, LEDGER), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(led, fh, indent=1, ensure_ascii=False)
        fh.write("\n")
    by = {e["id"]: e for e in led["claims"]}
    for d in DOCS:
        t = read(d, None, root)
        if t is None:
            continue
        n = fill(t, by)
        if n != t:
            with open(os.path.join(root, d.replace("/", os.sep)), "w", encoding="utf-8",
                      newline="\n") as fh:
                fh.write(n)
            print("filled %s" % d)
    print("wrote %s (%d claims)" % (LEDGER, len(led["claims"])))


def check(root=None):
    """(problems, notes)."""
    root = root or ROOT
    notes = []
    tag_ok = tag_commit(root) is not None
    if not tag_ok:
        notes.append("the tag %s is not in this clone: tag entries are taken from the ledger "
                     "(a tag cannot move)" % TAG)
    stored = load(root)
    if stored is None:
        return ["docs/claims.json is missing -- run `python model/claims.py write`"], notes
    comp = compute(root, tag_ok)
    probs = ledger_problems(stored, comp)
    probs += doc_problems(texts_now(root), stored)
    probs += index_problems(read(REC + "INDEX.md", None, root), pass_records(root))
    return probs, notes


#: number-shaped phrasings to look for in an outside file (paper / page): (claim id, regex)
def scan_patterns():
    return [
        ("mutants.tag.planted", r"(\d[\d,]*) (?:defects|mutants) (?:are |were )?planted"),
        ("mutants.tag.killed", r"(\d[\d,]*) of \d[\d,]* (?:planted )?(?:defects|mutants)"),
        ("gates.tag", r"(\d[\d,]*) gates"),
        ("lean.files.tag", r"(\d[\d,]*) (?:Lean )?files"),
        ("contracts.tag.present", r"(\d+) of \d+ (?:RTL )?contracts"),
        ("usb.capture_reports", r"(\d+)\s*/\s*\d+ (?:key )?reports"),
        ("harden.utilisation_pct", r"(\d+(?:\.\d+)?)\s*\\?% utili[sz]ation"),
        ("i2c.fast_khz.formula", r"(\d+(?:\.\d+)?)\s*kHz"),
    ]


def scan(paths, root=None):
    led = load(root) or {"claims": []}
    by = {e["id"]: e for e in led["claims"]}
    for path in paths:
        with open(path, encoding="utf-8", errors="replace") as fh:
            text = fh.read()
        print("== %s" % path)
        for cid, pat in scan_patterns():
            e = by.get(cid)
            for m in re.finditer(pat, text):
                line = text.count("\n", 0, m.start()) + 1
                print("  %5d  %-26s %-14s ledger %s (at %s)" % (line, cid, m.group(1),
                                                               e["text"] if e else "-",
                                                               e["at"] if e else "-"))


def show(root=None):
    led = load(root) or {"claims": []}
    for e in led["claims"]:
        print("%-30s %-14s %-12s %-8s %s" % (e["id"], e["text"], e["at"][:12], e["kind"],
                                            e["source"]))


def main(argv):
    cmd = argv[0] if argv else "check"
    if cmd == "write":
        write()
        return 0
    if cmd == "show":
        show()
        return 0
    if cmd == "scan":
        scan(argv[1:])
        return 0
    probs, notes = check()
    for n in notes:
        print("note: %s" % n)
    for p in probs:
        print("*** %s" % p)
    print("claims: %s (%d problem(s))" % ("current" if not probs else "DRIFT", len(probs)))
    return 1 if probs else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
