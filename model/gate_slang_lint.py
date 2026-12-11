"""SLANG LINT GATE -- a STRICT front end over src/ (Wilson's portability ruling).

⛔⛔ WHY. iverilog, Verilator and yosys all accepted eight identifiers used
before their declaration in pe_engine.v (`LW` in the port list, `ck_parked`,
`now_inc`, `gi`, `a_q`, `primed`, `winner_q`, `winner_v_q`) -- and Vivado
REFUSED one of them (`genvar gi`), so the FPGA bring-up could not build the
chip at all. Every tool in CI let the class through; this gate is the one that
does not. slang enforces declare-before-use and needs no vendor tool.

CHECKS
  1. ZERO slang errors on src/ (pe_store.v, pe_engine.v, project.v together).
  2. WARNINGS PINNED (Wilson): at most PINNED[class] of each known class, and
     no other class at all. The four that exist are classified, line by line,
     in docs/RESUME_CLOCKED_ARC.md ("slang warnings") -- explained, not just
     recorded.
  3. THE LW ANCHOR: `LW` is a body localparam, so the two ports that need its
     value (`host_lane`, `rx_lane`) INLINE its expression. Each inlined
     expression must equal LW's definition TEXTUALLY (whitespace ignored), so
     the duplicated constant cannot drift.

MUST-FIRES (each on a modified in-memory copy; each must go red)
  a. a planted use-before-declare            -> check 1 red
  b. LW's definition changed, ports untouched -> check 3 red
  c. one more sign-conversion warning        -> check 2 red
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILES = ["src/pe_store.v", "src/pe_engine.v", "src/project.v"]
PINNED = {"ArithOpMismatch": 0, "SignConversion": 0}   # DEF-7 (12-01): the four pinned lines sized explicitly; 0 outside pe_pit_s12
# 12-10 (v2.1, 5ecd779): ONE SignCompare, src/project.v's PIT prescaler mask
# `for (pi = 0; pi < PCW; pi = pi + 1) if (pi < pre_cfg) pmask[pi] = 1'b1;` -- the loop's `integer`
# against the 4-bit unsigned pre_cfg. Benign: pi runs 0..PCW-1, never negative, so Verilog's
# unsigned compare is the signed one. Pinned, not fixed, because the line is in the hardened v2.1
# RTL that the running EN_PITW = 0 equivalence (package B) is bound to; size it explicitly
# (`pi[3:0] < pre_cfg` or a 4-bit loop index) at the next v2.1 RTL edit and return this pin to 0.
PINNED["SignCompare"] = 1
LW_PORTS = ("host_lane", "rx_lane")

try:
    import pyslang
except ImportError:
    print("SLANG LINT GATE: *** pyslang is not installed -- RED, not skipped "
          "(pip install pyslang)")
    sys.exit(1)


def sources():
    out = {}
    for f in FILES:
        with open(os.path.join(ROOT, f), encoding="utf-8") as fh:
            out[f] = fh.read()
    return out


def diagnose(srcs):
    """[(is_error, code_name, file, line, message-ish)] for the sources."""
    comp = pyslang.ast.Compilation()
    for name, text in srcs.items():
        comp.addSyntaxTree(pyslang.syntax.SyntaxTree.fromText(text, name))
    sm = comp.sourceManager
    out = []
    for d in comp.getAllDiagnostics():
        code = str(d.code)
        m = re.match(r"DiagCode\((\w+)\)", code)
        out.append((d.isError(), m.group(1) if m else code,
                    sm.getFileName(d.location), sm.getLineNumber(d.location)))
    return out


def _norm(s):
    return re.sub(r"\s+", "", s)


def lw_anchor(engine_text):
    """Problems with the LW inlining, [] when every port matches LW's text."""
    m = re.search(r"localparam\s+integer\s+LW\s*=\s*(.*?);", engine_text, re.S)
    if not m:
        return ["LW's localparam definition not found in pe_engine.v"]
    want = _norm(m.group(1))
    probs = []
    for port in LW_PORTS:
        p = re.search(r"\[\((.*?)\)-1:0\]\s*" + port + r"\b", engine_text)
        if not p:
            probs.append("port %s: no inlined [(...)-1:0] width found" % port)
        elif _norm(p.group(1)) != want:
            probs.append("port %s width (%s) != LW (%s)"
                         % (port, _norm(p.group(1)), want))
    return probs


def judge(srcs):
    """(problems, summary) for one set of sources."""
    d = diagnose(srcs)
    probs = []
    errs = [x for x in d if x[0]]
    for e in errs:
        probs.append("ERROR %s at %s:%d" % (e[1], e[2], e[3]))
    counts = {}
    for x in d:
        if not x[0]:
            counts[x[1]] = counts.get(x[1], 0) + 1
    for cls, n in sorted(counts.items()):
        if cls not in PINNED:
            probs.append("NEW warning class %s (x%d) -- classify it or fix it"
                         % (cls, n))
        elif n > PINNED[cls]:
            probs.append("warning %s x%d, pinned at %d" % (cls, n, PINNED[cls]))
    probs += ["LW ANCHOR: " + s for s in lw_anchor(srcs["src/pe_engine.v"])]
    return probs, (len(errs), counts)


#: W1 (Wilson 11-13): the warnings pe_pit_s12 brought are a DECLARED debt
#: (model/stale_records.py) until the RTL fix with its equivalence proof.
#: Excused ONLY inside this module's lines in project.v; anywhere else is red.
STALE_MODULE = ("src/project.v", "pe_pit_s12")


def module_span(text, name):
    """(first, last) 1-based lines of `module name` .. its endmodule, or None."""
    lines = text.splitlines()
    for i, ln in enumerate(lines):
        if re.match(r"\s*module\s+%s\b" % re.escape(name), ln):
            for j in range(i + 1, len(lines)):
                if re.match(r"\s*endmodule\b", lines[j]):
                    return i + 1, j + 1
    return None


def excess_outside(srcs, diags):
    """[(class, file, line)] of the over-pin / unpinned warnings that are NOT
    inside STALE_MODULE. Over a pin, every warning of that class counts."""
    f, mod = STALE_MODULE
    span = module_span(srcs[f], mod)
    counts = {}
    for x in diags:
        if not x[0]:
            counts[x[1]] = counts.get(x[1], 0) + 1
    bad_cls = {c for c, n in counts.items() if c not in PINNED or n > PINNED[c]}
    out = []
    for x in diags:
        if x[0] or x[1] not in bad_cls:
            continue
        inside = span and x[2] == f and span[0] <= x[3] <= span[1]
        if not inside:
            out.append((x[1], x[2], x[3]))
    # a pinned class over its pin: the pinned allowance covers that many outside
    for c in [c for c in bad_cls if c in PINNED]:
        outs = [o for o in out if o[0] == c]
        if len(outs) <= PINNED[c]:
            out = [o for o in out if o[0] != c]
    return out


def stale_ok(srcs, probs):
    """True when every problem is a warning count AND every excess warning sits
    inside STALE_MODULE: the declared W1 debt, nothing else."""
    if any(not (p.startswith("NEW warning class") or p.startswith("warning "))
           for p in probs):
        return False
    return not excess_outside(srcs, diagnose(srcs))


def main():
    print("=" * 78)
    print("SLANG LINT GATE -- declare-before-use and a strict front end over src/")
    print("=" * 78)
    print("  pyslang %s" % getattr(pyslang, "__version__", "?"))
    srcs = sources()
    probs, (ne, counts) = judge(srcs)
    print("  errors   : %d" % ne)
    for cls, n in sorted(counts.items()):
        print("  warnings : %-18s x%d (pinned %s)" % (cls, n, PINNED.get(cls, "-")))
    for s in probs:
        print("  *** " + s)
    stale = bool(probs) and stale_ok(srcs, probs)
    if stale:
        print("  all excess warnings are inside %s (%s): the DECLARED W1 debt"
              % (STALE_MODULE[1], STALE_MODULE[0]))
    ok = not probs or stale

    # ---- must-fires ------------------------------------------------------
    print("  --- must-fires: each must go RED ---")
    eng = srcs["src/pe_engine.v"]
    anchor = "  reg [TS_W-1:0] now;\n"
    lw_def = re.search(r"localparam\s+integer\s+LW\s*=.*?;", eng, re.S).group(0)
    plants = {
        "use before declare": eng.replace(
            anchor, anchor + "  wire mf_ubd = winner_v_q;   // PLANTED\n", 1),
        "LW changed, ports untouched": eng.replace(
            lw_def, lw_def.replace("? 3 : 4", "? 3 : 5"), 1),
        # the retired warning's OWN pattern (genvar x SPL into 4 bits: hix/six before DEF-7),
        # planted once more inside the same generate: a constant would not warn
        "one more sign conversion": eng.replace(
            "      assign hix[gs] = GS0",
            "      wire [3:0] mf_sc = gs * SPL + (l_sel[gs] ? 1 : 0);   // PLANTED\n"
            "      assign hix[gs] = GS0", 1),
    }
    for name, text in plants.items():
        if text == eng:
            print("  *** must-fire %-28s PLANT FAILED (anchor not found)" % name)
            ok = False
            continue
        s1 = dict(srcs, **{"src/pe_engine.v": text})
        p, _ = judge(s1)
        # red = a problem the W1 STALE scope does NOT excuse (while the real
        # tree is over its pins, a bare `p` would be red for the tree's reason)
        red = bool(p) and not stale_ok(s1, p)
        new = [x for x in p if x not in probs] or p
        print("  must-fire %-28s %s" % (name, ("red  ok -- " + new[0][:70]) if red
                                         else "*** STAYED GREEN"))
        ok = ok and red

    # W1 scope: a warning planted OUTSIDE pe_pit_s12 is never excused
    plant = eng.replace(anchor, anchor + "  wire [1:0] mf_wt = 8'd200;   // PLANTED\n", 1)
    s2 = dict(srcs, **{"src/pe_engine.v": plant})
    p2, _ = judge(s2)
    st2 = bool(p2) and stale_ok(s2, p2)
    print("  must-fire %-28s %s" % ("truncation outside pe_pit_s12",
                                    "red  ok -- not excused" if p2 and not st2
                                    else "*** EXCUSED (the STALE scope leaks)"))
    ok = ok and bool(p2) and not st2

    # ---- the BOUND store (Wilson 11-03): PE_IHP_CELLS + the PDK's models --
    # The tapeout config builds pe_store on IHP stock cells; this compiles
    # THAT version against the PDK's own cell models. Zero errors in OUR
    # files is the bar; the models' own diagnostics are reported, not judged.
    print("  --- the bound store: PE_IHP_CELLS on the PDK's cell models ---")
    sys.path.insert(0, os.path.join(ROOT, "test"))
    import gate_store_latch as GSL
    models = GSL.pdk_models()
    if models is None:
        print("  *** COULD NOT RUN: no PDK stdcell models (PE_PDK_STDCELL_VERILOG / PDK_ROOT)")
        ok = False
    else:
        b = dict(srcs)
        with open(os.path.join(ROOT, GSL.CELLS), encoding="utf-8") as fh:
            b[GSL.CELLS] = fh.read()
        for f in ("src/pe_store.v", GSL.CELLS):
            b[f] = "`define PE_IHP_CELLS\n" + b[f]
        # the PDK models carry `timescale 1ns/10ps and our RTL none, which slang
        # calls MissingTimeScale once the two are mixed; our files get the
        # benches' `timescale for THIS compile only (it changes no logic)
        for f in [f for f in b if f.startswith("src/")]:
            b[f] = "`timescale 1ns / 1ps\n" + b[f]
        for m in models:
            with open(m, encoding="utf-8", errors="replace") as fh:
                b[os.path.basename(m)] = fh.read()
        ours = set(FILES) | {GSL.CELLS}
        diags = diagnose(b)
        mine = [d for d in diags if d[2] in ours]
        errs = [d for d in mine if d[0]]
        cls = sorted({d[1] for d in mine if not d[0]})
        print("  bound    : errors in our files %d; warning classes %s; PDK-model "
              "diagnostics %d (not judged)" % (len(errs), cls or "-", len(diags) - len(mine)))
        for e in errs[:5]:
            print("  *** bound: %s at %s:%s" % (e[1], e[2], e[3]))
        ok = ok and not errs
    print()
    if ok and stale:
        import importlib.util
        sp = importlib.util.spec_from_file_location("stale_records", os.path.join(ROOT, "model", "stale_records.py"))
        SR = importlib.util.module_from_spec(sp); sp.loader.exec_module(SR)
        g = "model/gate_slang_lint.py"
        if g not in SR.DECLARED:
            print("  *** excess warnings and %s is not DECLARED stale" % g)
            ok = False
        elif SR.tag_on() and SR.blocks_at_tag(g):
            print("  *** STALE blocks at the tag (PE_TAG=1)")
            ok = False
        else:
            owner, by = SR.DEBT.get(g, ("NO OWNER", "-"))
            print()
            print("  SLANG LINT GATE: STALE (declared: %s [owner: %s; green by: %s])"
                  % (SR.DECLARED[g], owner, by))
            return 0
    print("  SLANG LINT GATE: %s" % ("PASSED" if ok else "*** FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
