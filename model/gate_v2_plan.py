"""V2 PLAN GATE -- the plan file's to-do tables are well formed.

THE ONE CLAIM: docs/V2_PLAN.md is the single to-do list for v2 (Wilson 12-01:
one numbering, one to-do file, items referred to by ID), and its tables say
nothing a reader cannot check.

## Four checks, on every table whose header starts with `ID`

  1. NO ID TWICE. Reports name items by ID; an ID that appears twice names two
     things, across all tables (to-do and open decisions alike).
  2. A `done` ROW CARRIES ITS COMMIT. Its Evidence cell holds a commit hash
     (7-40 hex). "Done" with no hash is a claim nobody can look up.
  3. A `blocked` ROW NAMES ITS BLOCKER. An empty "Blocked by" ("", "-") on a
     blocked row is a stall with no owner.
  4. THE STATE IS ONE OF FOUR: not started / in progress / blocked / done.

Plus: the file must yield at least one to-do row -- a format drift that hides
every table would otherwise pass all four checks on nothing.

Each check is priced on a planted bad table (must-fire), and a clean planted
table must pass (control). Plain python3, no dependencies.

Usage: python3 model/gate_v2_plan.py [path]   (default docs/V2_PLAN.md,
relative to the repo root = the parent of model/)
"""

from __future__ import annotations

import os
import re
import sys

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT = os.path.join("docs", "V2_PLAN.md")

STATES = ("not started", "in progress", "blocked", "done")
HASH = re.compile(r"\b[0-9a-f]{7,40}\b")
EMPTY = ("", "-", "—", "–")


def _cells(line):
    """The cells of one markdown table row, outer pipes dropped."""
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|"):
        s = s[:-1]
    return [c.strip() for c in s.split("|")]


def _is_rule(line):
    return bool(re.match(r"^\s*\|?\s*:?-{3,}", line))


def parse(text):
    """[(lineno, {header: cell})] for every row of every table whose first
    header cell is `ID`. Rows keep every column their table has."""
    rows = []
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.lstrip().startswith("|") and i + 1 < len(lines) \
                and _is_rule(lines[i + 1]):
            head = _cells(line)
            j = i + 2
            while j < len(lines) and lines[j].lstrip().startswith("|"):
                if head and head[0] == "ID":
                    c = _cells(lines[j])
                    c += [""] * (len(head) - len(c))
                    rows.append((j + 1, dict(zip(head, c))))
                j += 1
            i = j
        else:
            i += 1
    return rows


def problems(rows):
    """[problem] over the parsed rows; empty = clean."""
    out = []
    seen = {}
    todo = 0
    for ln, r in rows:
        rid = r.get("ID", "")
        if not rid:
            out.append("line %d: a row with no ID" % ln)
        elif rid in seen:
            out.append("line %d: ID %s appears twice (first at line %d)"
                       % (ln, rid, seen[rid]))
        else:
            seen[rid] = ln
        if "State" not in r:
            continue
        todo += 1
        st = r["State"]
        if st not in STATES:
            out.append("line %d: %s has State %r, not one of %s"
                       % (ln, rid, st, " / ".join(STATES)))
        if st == "done" and not HASH.search(r.get("Evidence", "")):
            out.append("line %d: %s is done with no commit hash in Evidence"
                       % (ln, rid))
        if st == "blocked" and r.get("Blocked by", "") in EMPTY:
            out.append("line %d: %s is blocked with an empty Blocked by"
                       % (ln, rid))
    if todo == 0:
        out.append("no to-do rows found (a table headed `ID ... | State | ...`)")
    return out


_HEAD = ("| ID | Item | Owner | State | Blocked by | Evidence |\n"
         "|---|---|---|---|---|---|\n")
GOOD = _HEAD + ("| X-1 | a | a1 | done | - | 0a5df49 |\n"
                "| X-2 | b | a2 | blocked | X-1 | - |\n"
                "| X-3 | c | a1 | in progress | - | - |\n"
                "| X-4 | d | Nathan | not started | - | - |\n")
PLANTED = {
    "dup_id":        (GOOD + "| X-2 | again | a1 | not started | - | - |\n",
                      "appears twice"),
    "done_no_hash":  (_HEAD + "| X-1 | a | a1 | done | - | landed |\n",
                      "no commit hash"),
    "blocked_empty": (_HEAD + "| X-1 | a | a1 | blocked | - | - |\n",
                      "empty Blocked by"),
    "bad_state":     (_HEAD + "| X-1 | a | a1 | finished | - | - |\n",
                      "not one of"),
    "no_rows":       ("| Id | Item |\n|---|---|\n| X-1 | a |\n",
                      "no to-do rows"),
}


def must_fires():
    rc = 0
    print("  --- must-fire: planted bad tables, each must be red ---")
    for name, (text, needle) in PLANTED.items():
        got = problems(parse(text))
        ok = any(needle in p for p in got)
        print("  must-fire %s  %s" % (name, "red  ok" if ok
                                         else "*** DID NOT FIRE"))
        if not ok:
            rc = 1
    got = problems(parse(GOOD))
    print("  control   %-14s %s" % ("clean_table", "green  ok" if not got
                                    else "*** RED: %s" % got))
    if got:
        rc = 1
    return rc


def main(argv=None):
    argv = sys.argv if argv is None else argv
    path = argv[1] if len(argv) > 1 else DEFAULT
    if not os.path.isabs(path):
        path = os.path.join(ROOT, path)
    print("GATE v2_plan -- %s" % os.path.relpath(path, ROOT).replace(os.sep, "/")
          if path.startswith(ROOT) else "GATE v2_plan -- %s" % path)
    rc = 0
    try:
        with open(path, encoding="utf-8") as fh:
            text = fh.read()
    except OSError as e:
        print("  *** cannot read the plan: %s" % e)
        text, rc = "", 1
    rows = parse(text)
    todo = [r for _, r in rows if "State" in r]
    print("  %d ID rows, %d to-do rows" % (len(rows), len(todo)))
    for st in STATES:
        print("    %-12s %d" % (st, sum(1 for r in todo if r["State"] == st)))
    found = problems(rows)
    for p in found:
        print("  *** %s" % p)
    if found:
        rc = 1
    print()
    rc |= must_fires()
    print()
    print("=" * 78)
    print("GATE v2_plan: %s" % ("PASSED" if rc == 0 else "*** FAILED"))
    return rc


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
