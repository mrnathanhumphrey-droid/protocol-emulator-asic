"""GATE claims -- every published number is the claims ledger's, and the ledger is its sources'.

    python model/gate_claims.py

WHY (the 12-26 cold-judge audit): 24 places where README, VERIFICATION, the TT datasheet, the
validation plan and the records index disagreed with each other, the paper and the page -- most
of them two numbers each true at a different commit (the v2.2-lock tag vs the branch head). The
ledger (docs/claims.json, written by `python model/claims.py write`) holds each number with its
source, WHEN it is true and the sentence it supports; the documents carry it between
<!--claim:ID-->...<!--/claim--> markers. This gate is red when (model/claims.py):

  L  the ledger differs from what its sources compute now   (claims.ledger_problems)
  D  a marked number differs from the ledger, a listed document lost its marker, an unknown id
     is marked, or a stale phrase from the audit is back      (claims.doc_problems)
  X  the records index's hand-kept table says "not yet run" for a program with a PASS record, or
     a PASS record's bitstream is missing from the index's table (claims.index_problems)

MUST-FIRES (planted into copies, through the same three functions): a drifted marked number
(233 -> 234), a document that lost a claim's marker, an unknown claim id, the RP2040 demo-board
phrase back in info.md, a ledger value moved (240 -> 241 planted), a hand-table "not yet run"
for a program with a PASS record, and a PASS record on an unlisted bitstream. Each must go red.
"""
from __future__ import annotations

import copy
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import claims                                                    # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:                                               # noqa: BLE001
    pass


def must_fires(texts, stored, computed, index_text, passes):
    """[(label, fired)] -- each plant through the real check function."""
    out = []
    by = {e["id"]: e for e in stored["claims"]}
    v = "docs/VERIFICATION.md"

    # D1: a drifted marked number
    k = by["mutants.tag.killed"]
    good = "<!--claim:mutants.tag.killed-->%s<!--/claim-->" % k["text"]
    t = dict(texts)
    t[v] = texts[v].replace(good, "<!--claim:mutants.tag.killed-->%d<!--/claim-->"
                            % (int(k["value"]) + 1), 1)
    out.append(("D1 a marked number drifted (mutants.tag.killed + 1)",
                any("mutants.tag.killed" in p for p in claims.doc_problems(t, stored))))
    # D2: a listed document lost its marker
    t = dict(texts)
    t[v] = claims.MARK.sub(lambda m: m.group("v") if m.group("id") == "gates.tag" else m.group(0),
                           texts[v])
    out.append(("D2 VERIFICATION lost the gates.tag marker",
                any("no longer carries gates.tag" in p for p in claims.doc_problems(t, stored))))
    # D3: an unknown id
    t = dict(texts)
    t["README.md"] = texts["README.md"] + "\n<!--claim:no.such.claim-->7<!--/claim-->\n"
    out.append(("D3 an unknown claim id marked",
                any("no.such.claim" in p for p in claims.doc_problems(t, stored))))
    # D4: a stale phrase is back
    t = dict(texts)
    t["docs/info.md"] = texts["docs/info.md"] + "\nA host (the demo board's RP2040).\n"
    out.append(("D4 the demo board's RP2040 back in info.md",
                any("stale phrase" in p and "info.md" in p
                    for p in claims.doc_problems(t, stored))))
    # L1: the ledger moved away from its source
    s = copy.deepcopy(stored)
    for e in s["claims"]:
        if e["id"] == "mutants.head.planted":
            e["value"] += 1
            e["text"] = claims._n(e["value"])
    out.append(("L1 docs/claims.json mutants.head.planted + 1",
                any("mutants.head.planted" in p for p in claims.ledger_problems(s, computed))))
    # X1: a hand-table row says "not yet run" for a program with a PASS record
    prog = sorted(p for p, r in passes.items() if r)[0]
    row = "\n| Bx planted | `%s` | - | - | - | not yet run | planted |\n" % prog
    i = index_text.index("<!-- RUN-NOTES END")
    planted = index_text[:i] + row + index_text[i:]
    out.append(("X1 hand table: 'not yet run' for `%s`, which has PASS records" % prog,
                any("Bx planted" in p for p in claims.index_problems(planted, passes))))
    # X2: a PASS record on a bitstream the index does not list
    pp = dict(passes)
    pp["planted_prog"] = [("planted.json", {"verdict": "PASS",
                                            "bitstream_sha256": "deadbeef" + "0" * 56})]
    out.append(("X2 a PASS record on unlisted bitstream deadbeef",
                any("deadbeef" in p for p in claims.index_problems(index_text, pp))))
    return out


def main() -> int:
    print()
    print("=" * 78)
    print("  CLAIMS -- every published number is the ledger's; the ledger is its sources'")
    print("=" * 78)
    rc = 0
    tag_ok = claims.tag_commit() is not None
    if not tag_ok:
        print("  note: the tag %s is not in this clone; tag entries are read from the ledger"
              % claims.TAG)
    stored = claims.load()
    if stored is None:
        print("  *** docs/claims.json is missing -- run `python model/claims.py write`")
        print("  GATE claims: FAILED")
        return 1
    computed = claims.compute(None, tag_ok)
    texts = claims.texts_now()
    index_text = claims.read(claims.REC + "INDEX.md")
    passes = claims.pass_records()
    kinds = {}
    for e in stored["claims"]:
        kinds[e["kind"]] = kinds.get(e["kind"], 0) + 1
    marks = sum(len(claims.MARK.findall(t or "")) for t in texts.values())
    print("  ledger: %d claims (%s); %d markers in %d documents"
          % (len(stored["claims"]), ", ".join("%d %s" % (n, k) for k, n in sorted(kinds.items())),
             marks, sum(1 for t in texts.values() if t and claims.MARK.search(t))))
    for label, probs in (("L ledger vs sources", claims.ledger_problems(stored, computed)),
                         ("D documents vs ledger", claims.doc_problems(texts, stored)),
                         ("X records index", claims.index_problems(index_text, passes))):
        print("  --- %s: %s" % (label, "ok" if not probs else "%d problem(s)" % len(probs)))
        for p in probs:
            print("    *** %s" % p)
            rc = 1
    print("  --- must-fire ---")
    for label, fired in must_fires(texts, stored, computed, index_text, passes):
        print("    %-66s %s" % (label, "ok" if fired else "*** MISSED"))
        if not fired:
            rc = 1
    print()
    print("=" * 78)
    print("  GATE claims: %s" % ("PASSED" if rc == 0 else "FAILED"))
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
