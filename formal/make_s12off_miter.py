"""V21-7 STEP C: v2.1's pe_pit_s12 WITH THE WIDTH CLASS OFF (PW = 0) == v2's, BY REGISTER CORRESPONDENCE.

WHAT IS PROVED (formal/s12off_equiv.sby, k-induction): from power-up on, every cycle,
  * every flip-flop the two modules share holds the same value in both (`g_fx == t_fx`),
  * v2.1's own width-class registers stay 0 (`t_pw == 0`) -- V21-7 step A's invariant, carried here,
  * and so every output agrees (one assertion per output port).
The modules are lifted VERBATIM from the shipped text: v2's from the v2-lock commit (GOLD_SHA,
read with `git show`), v2.1's from src/project.v. Only the module name changes, plus a FORMAL-only
observation port (fx_st, fx_pw) that reads registers and drives nothing.

THE REGISTER LIST IS DERIVED, NOT TYPED: yosys elaborates each copy (PW = 0) and every flip-flop bit
is mapped to the register names that carry it. A name is compared when it is a whole flip-flop
vector in BOTH copies. The generator REFUSES when any flip-flop bit is left uncompared, except
v2.1's width-class registers (PW_FF): a register v2.1 adds later is a design change this proof
has not reviewed, and it says so instead of passing on a smaller claim.

WHY NOT THE CHIP-WIDE eqsplit: it leaves 661 points unproven in u_s0.u_s12 (the width class
adds registers the structural match cannot pair), and PDR on this miter ran 4 h without a
verdict in either direction (12-11). Register correspondence proves it in about two minutes.

ARMS (model/gate_formal_miters.py):
  clean            -> PASS by k-induction
  --mutate-pw      a width-class register reset to 1        -> FAIL by counterexample on `t_pw == 0`
  --mutate-reg     a shared register's reset value moved     -> FAIL by counterexample on `g_fx == t_fx`
Deeper plants (the width class forced on; the divider's p16 load changed) are refused by the proof
in its induction step but sit past what a one-hour bounded search reaches (35 cycles, 12-12), so
they are not arms: an arm's FAIL must be a counterexample.

Run: python formal/make_s12off_miter.py [--mutate-pw | --mutate-reg] && sby -f formal/s12off_equiv[_mut].sby
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RTL = os.path.join(ROOT, "src", "project.v")
OUT = os.path.join(HERE, "build", "s12off_miter.sv")
MODULE = "pe_pit_s12"
#: v2-lock's commit (the tag never moves; the SHA is what is read, so a moved tag cannot move the proof)
GOLD_SHA = "ff9fb2ff42d15b598129607adcfd6d3a9c41ed22"
#: v2.1's width-class registers: all seven held at 0 (step A); the five that elaborate to flip-flops at
#: PW = 0 are the only flip-flops allowed outside the correspondence
PW_REGS = ("pw_try", "pw_rec", "pw_l", "pw_2nd", "pw_bok", "pw_v1", "pw_v2")
PW_FF = frozenset(("pw_l", "pw_2nd", "pw_bok", "pw_v1", "pw_v2"))
MUTATIONS = {
    "--mutate-pw": ("pw_bok <= 1'b0; pw_v1 <= 1'b0; pw_v2 <= 1'b0;",
                    "pw_bok <= 1'b1; pw_v1 <= 1'b0; pw_v2 <= 1'b0;"),
    "--mutate-reg": ("a_idle <= 1'b0; L <= 4'd7; a_L <= 4'd0;",
                     "a_idle <= 1'b0; L <= 4'd6; a_L <= 4'd0;"),
}
#: set by model/gate_formal_miters.py: ('native' | 'wsl', path to the suite's sby); its yosys elaborates
SBY = None
PORT = re.compile(r"^\s*(input|output)\s+(?:wire|reg)\s*(\[[^\]]+\])?\s*(\w+)")


class Refused(Exception):
    pass


def rel(path):
    """path relative to the repo, or as given (a must-fire's scratch copy can sit on another drive)"""
    try:
        return os.path.relpath(path, ROOT)
    except ValueError:
        return path


def extract(text, where):
    lines = text.replace("\r\n", "\n").split("\n")
    starts = [i for i, ln in enumerate(lines) if re.match(r"module\s+%s\b" % MODULE, ln)]
    if len(starts) != 1:
        raise Refused("%s has %d `module %s` lines, want 1" % (where, len(starts), MODULE))
    i = starts[0]
    j = next((k for k in range(i, len(lines)) if lines[k].startswith("endmodule")), None)
    h = next((k for k in range(i, j or i) if lines[k] == ");"), None)
    if j is None or h is None:
        raise Refused("%s: %s has no `);` header end or no `endmodule`" % (where, MODULE))
    return lines[i:j + 1], h - i


def ports(mod, hend):
    out = []
    for ln in mod[1:hend]:
        m = PORT.match(ln.split("//")[0])
        if m:
            rng = (m.group(2) or "").replace("AW-1", "8")
            out.append((m.group(1), rng, m.group(3)))
    declared = sum(1 for ln in mod[1:hend] if re.match(r"\s*(input|output)\b", ln))
    if len(out) != declared:
        raise Refused("read %d of the %d declared ports -- a port the miter would not compare"
                      % (len(out), declared))
    return out


def tool():
    """argv prefix that runs the suite's yosys, and a path mapper for its file arguments."""
    global SBY
    if SBY is None:
        sys.path.insert(0, os.path.join(ROOT, "model"))
        import gate_formal_miters as g
        SBY = g.resolve()
    how, sby = SBY
    if how == "wsl":
        def mp(p):
            d, rest = os.path.splitdrive(os.path.abspath(p))
            return "/mnt/%s%s" % (d[0].lower(), rest.replace("\\", "/"))
        return ["wsl.exe", "--", sby.rsplit("/", 1)[0] + "/yosys"], mp
    return [os.path.join(os.path.dirname(sby), "yosys")], os.path.abspath


def flipflops(vfile, top, pw):
    """{register name: set of its bits that are flip-flops}, plus every flip-flop bit's names."""
    argv, mp = tool()
    js = vfile + ".json"
    par = "chparam -set PW 0 %s; " % top if pw else ""
    r = subprocess.run(argv + ["-q", "-p", "read_verilog -formal -DSYNTHESIS %s; %sprep -top %s; write_json %s"
                               % (mp(vfile), par, top, mp(js))], capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    if r.returncode != 0 or not os.path.exists(js):
        raise Refused("yosys could not elaborate %s: %s" % (os.path.basename(vfile),
                                                            (r.stderr or r.stdout)[-300:]))
    with open(js, encoding="utf-8") as fh:
        m = json.load(fh)["modules"][top]
    os.remove(js)
    names, width = {}, {}
    for n, v in m["netnames"].items():
        if n.startswith("$") or "$func$" in n:
            continue
        width[n] = len(v["bits"])
        for i, b in enumerate(v["bits"]):
            if isinstance(b, int):
                names.setdefault(b, []).append((n, i))
    ff = [b for c in m["cells"].values() if c["type"] in ("$adff", "$dff", "$adffe", "$dffe",
                                                           "$sdff", "$sdffe", "$sdffce", "$aldff")
          for b in c["connections"]["Q"]]
    regs = {}
    for b in ff:
        for n, i in names.get(b, []):
            regs.setdefault(n, set()).add(i)
    full = {n for n, s in regs.items() if len(s) == width[n]}
    return full, ff, names, width


def build(flag):
    gold_txt = subprocess.run(["git", "-C", ROOT, "show", "%s:src/project.v" % GOLD_SHA],
                              capture_output=True).stdout.decode("utf-8", "replace")
    if not gold_txt:
        raise Refused("git cannot read src/project.v at v2-lock (%s): a shallow checkout?" % GOLD_SHA[:7])
    with open(RTL, encoding="utf-8") as fh:
        gate_txt = fh.read()
    gold, gh = extract(gold_txt, "v2-lock's project.v")
    gate, th = extract(gate_txt, rel(RTL))
    if flag:
        a, b = MUTATIONS[flag]
        body = "\n".join(gate)
        if body.count(a) != 1:
            raise Refused("mutation %s: its anchor appears %d times, want 1" % (flag, body.count(a)))
        gate = body.replace(a, b).split("\n")
    for r in PW_REGS:
        if not re.search(r"\b%s\b" % r, "\n".join(gate)):
            raise Refused("width-class register %s is not in v2.1's %s" % (r, MODULE))
    pg, pt = ports(gold, gh), ports(gate, th)
    if pg != pt:
        raise Refused("the two modules' ports differ: %s" % sorted(set(pg) ^ set(pt)))
    build_dir = os.path.dirname(OUT)
    os.makedirs(build_dir, exist_ok=True)
    sfx = "_mut" if flag else ""
    paths = {"gold": os.path.join(build_dir, "s12off_gold%s.v" % sfx),
             "gate": os.path.join(build_dir, "s12off_gate%s.v" % sfx)}
    plain = {"gold": ["module gold_s12" + gold[0][len("module " + MODULE):]] + gold[1:],
             "gate": ["module gate_s12" + gate[0][len("module " + MODULE):]] + gate[1:]}
    for k in plain:
        with open(paths[k], "w", encoding="utf-8", newline="\n") as fh:
            fh.write("\n".join(plain[k]) + "\n")
    fg, ffg, ng, wg = flipflops(paths["gold"], "gold_s12", False)
    ft, fft, nt, wt = flipflops(paths["gate"], "gate_s12", True)
    common = sorted((fg & ft) - set(PW_REGS))
    bad = [n for n in common if wg[n] != wt[n]]
    if bad:
        raise Refused("registers whose width differs between v2 and v2.1: %s" % bad)

    def left(ff, names):
        return sorted({n for b in ff if not any(x in common for x, _i in names.get(b, []))
                       for n, _i in (names.get(b) or [("<unnamed>", 0)])})
    lg, lt = left(ffg, ng), set(left(fft, nt))
    if lg or lt - PW_FF:
        raise Refused("flip-flops outside the correspondence -- v2: %s, v2.1: %s (only %s may be)"
                      % (lg, sorted(lt - PW_FF), sorted(PW_FF)))
    width = sum(wg[n] for n in common)
    cat = "{" + ", ".join(common) + "}"
    for k, extra in (("gold", ""), ("gate", "\n  assign fx_pw = {%s};" % ", ".join(PW_REGS))):
        L = plain[k]
        h = gh if k == "gold" else th
        port = "    , output wire [%d:0] fx_st   // FORMAL-only observation: the shared flip-flops" % (width - 1)
        if k == "gate":
            port += "\n    , output wire [6:0] fx_pw    // FORMAL-only observation: the width class"
        L = L[:h] + [port] + L[h:]
        e = max(i for i, x in enumerate(L) if x.startswith("endmodule"))
        L = L[:e] + ["  assign fx_st = %s;%s" % (cat, extra)] + L[e:]
        with open(paths[k], "w", encoding="utf-8", newline="\n") as fh:
            fh.write("\n".join(L) + "\n")
    ins = [p for p in pg if p[0] == "input"]
    outs = [p for p in pg if p[0] == "output"]
    hdr = ",\n".join("  input wire %s%s" % (r + " " if r else "", n) for _d, r, n in ins)
    wires = "\n".join("  wire %s%s_%s;" % (r + " " if r else "", c, n) for c in "gt" for _d, r, n in outs)
    conn = lambda c: ", ".join(".%s(%s)" % (n, "rr" if n == "rst_n" else n) for _d, _r, n in ins) + ", " + \
        ", ".join(".%s(%s_%s)" % (n, c, n) for _d, _r, n in outs)
    asserts = "\n".join("    assert (g_%s == t_%s);" % (n, n) for _d, _r, n in outs)
    miter = """// GENERATED by formal/make_s12off_miter.py%s -- do not edit. V21-7 step C.
module s12off_miter(
%s);
  reg init = 1'b1;
  always @(posedge clk) init <= 1'b0;
  wire rr = rst_n & ~init;
  wire [%d:0] g_fx, t_fx;
  wire [6:0] t_pw;
%s
  gold_s12 u_g (.fx_st(g_fx), %s);
  gate_s12 #(.PW(0)) u_t (.fx_st(t_fx), .fx_pw(t_pw), %s);
  always @(*) if (!init) begin
%s
    assert (g_fx == t_fx);
    assert (t_pw == 7'd0);
  end
endmodule
""" % (" " + flag if flag else "", hdr, width - 1, wires, conn("g"), conn("t"), asserts)
    out = OUT.replace(".sv", "_mut.sv") if flag else OUT
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(miter)
    return out, len(common), width


def main() -> int:
    flag = next((a for a in sys.argv[1:] if a in MUTATIONS), None)
    out = OUT.replace(".sv", "_mut.sv") if flag else OUT
    if os.path.exists(out):
        os.remove(out)
    try:
        out, n, w = build(flag)
    except Refused as e:
        print("FAIL s12off: %s" % e)
        if os.path.exists(out):
            os.remove(out)
        return 1
    print("s12off%s: %d shared registers (%d flip-flop bits) + the width class -> %s"
          % (" " + flag if flag else "", n, w, rel(out)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
