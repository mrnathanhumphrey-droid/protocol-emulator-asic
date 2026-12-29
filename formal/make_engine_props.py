"""Build the engine-with-properties text that model/gate_engine_proof.py proves.

THE PROOF RUNS ON THE SHIPPED TEXT: `pe_engine` is src/pe_engine.v byte for byte, with
formal/engine_props.sv inserted before its `endmodule`; its parameters are the values
src/project.v instantiates it with, read from there and never typed here.

ONE GOAL PER PROPERTY. All the properties at once is one induction query that did not finish in 8
minutes; one at a time each takes seconds. So each `assert (P); // @TAG` becomes a goal chosen by
two free constants, `f_sel` (which property) and `f_lane` (which lane), which the gate pins per run:
  * on every cycle but the last (`f_last` = 0) EVERY property is assumed: the induction hypothesis;
  * on the last cycle only the chosen property is asserted, and the others are not assumed.
`f_last` can be 1 only after 15 cycles of 0 in a row, so in the 2 to 4 cycles of an induction query it is
1 on the last cycle alone. Proving every goal is then the induction step of their conjunction;
its base case is the separate BASE build, every property asserted from reset.
LAYERS: a goal outside EARLY may also use the EARLY properties on the last cycle (`f_lay`). An
EARLY goal never may (the gate pins `f_lay` = 0 for it), so there is no circle.
"""

import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RTL = os.path.join(ROOT, "src", "pe_engine.v")
TOP = os.path.join(ROOT, "src", "project.v")
PROPS = os.path.join(HERE, "engine_props.sv")
EARLY = ("REL", "KEY", "DLIVE", "CLS", "RNGW", "NOARM", "BUSY", "LATE")

SELECT = """  // ---- the goal selector (formal/make_engine_props.py)
  (* keep, anyseq *)   wire       f_last;
  (* keep, anyconst *) wire [6:0] f_sel;
  (* keep, anyconst *) wire [2:0] f_lane;
  (* keep, anyconst *) wire       f_lay;
  reg [3:0] f_cnt;
  always @(posedge clk) f_cnt <= f_last ? 4'd0 : (&f_cnt) ? f_cnt : f_cnt + 4'd1;
  always @* assume (!f_last || (&f_cnt));
"""


class Refused(Exception):
    pass


def read(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def _module(text, name):
    m = re.findall(r"^module %s\b.*?^endmodule\b" % name, text, re.S | re.M)
    if len(m) != 1:
        raise Refused("module %s found %d times" % (name, len(m)))
    return m[0]


def chip_params(top=None):
    """{parameter: int}: what project.v passes to its one pe_engine instance."""
    s = re.sub(r"//[^\n]*", "", top if top is not None else read(TOP))
    if len(re.findall(r"\bpe_engine\s*#\(", s)) != 1:
        raise Refused("project.v does not instantiate pe_engine exactly once")
    i = s.index("pe_engine #(")
    head = s[s.index("module tt_um_protocol_emulator"):i]
    env = {}
    for m in re.finditer(r"\b(?:parameter|localparam)\s+(?:integer\s+|\[[^\]]*\]\s*)?(\w+)\s*=\s*"
                         r"([^;]*?)(?=\s*[,;]|\s*\)\s*\()", head):
        env.setdefault(m[1], m[2].strip())

    def value(expr, depth=0):
        if depth > 8:
            raise Refused("parameter `%s` does not resolve" % expr)
        e = " ".join(re.sub(r"\d+'d(\d+)", r"\1", expr).split())
        e = re.sub(r"\b[A-Za-z_]\w*\b",
                   lambda m: str(value(env[m[0]], depth + 1)) if m[0] in env else m[0], e)
        if not re.fullmatch(r"[\d\s()+*/-]+", e):
            raise Refused("parameter `%s` does not resolve (`%s`)" % (expr, e))
        return int(eval(e.replace("/", "//"), {"__builtins__": {}}))       # digits and + - * / ( )

    inst = s[i:s.index(") u_eng", i)]
    out = {}
    for m in re.finditer(r"\.(\w+)\s*\(\s*(\w+)\s*\)", inst):
        out[m[1]] = value(m[2])
    if out.get("N_LANES") != 5 or len(out) != inst.count("."):
        raise Refused("pe_engine's parameter list did not read whole: %s" % out)
    return out


def tags(props=None):
    return re.findall(r"// @([A-Z0-9]+)$", props if props is not None else read(PROPS), re.M)


def vacuity(props=None):
    return re.findall(r"^\s*//  (\w+)\s+(\(.*\))$", props if props is not None else read(PROPS), re.M)


def build(edits=(), base=False, props=None):
    """(sv text, goals): goals = [(name, per lane?)], the index is the goal's `f_sel`."""
    rtl = read(RTL)
    for old, new in edits:
        if rtl.count(old) != 1:
            raise Refused("a plant's text is in pe_engine.v %d times: %r" % (rtl.count(old), old[:60]))
        rtl = rtl.replace(old, new)
    eng = _module(rtl, "pe_engine")
    props = props if props is not None else read(PROPS)
    if len(tags(props)) != len(set(tags(props))) or len(re.findall(r"^\s*assert\b", props, re.M)) != len(tags(props)):
        raise Refused("every assert in engine_props.sv needs one unique tag")
    goals, out = [], []
    lane = False
    at = -1                                    # where this line starts
    for line in props.split("\n"):
        at = props.index(line, at + 1) if line.strip() == "//@VACUITY" else at
        if re.search(r"\bgenerate for \(gi\b", line):
            lane = True
        elif "end endgenerate" in line:
            lane = False
        m = re.match(r"(\s*)assert \((.*)\); // @([A-Z0-9]+)$", line)
        if m and base:
            out.append(line)
        elif m:
            n = len(goals)
            goals.append((m[3], lane))
            out.append("%sif (!f_last%s) assume (%s); else if (f_sel == %d%s) assert (%s); // @%s" % (
                m[1], " || f_lay" if m[3] in EARLY else "", m[2], n,
                " && f_lane == gi" if lane else "", m[2], m[3]))
        elif line.strip() == "//@VACUITY" and not base:
            for name, claim in vacuity(props[props.index(line, at):].split("//@VACUITY", 2)[1]):
                out.append("    always @* if (f_ok && f_last && f_sel == %d && f_lane == gi) assert %s; // @V_%s"
                           % (len(goals), claim, name.upper()))
                goals.append(("V_" + name.upper(), True))
        elif line.strip() == "//@GOALS":
            out.append("" if base else SELECT)
        else:
            out.append(line)
    if len(goals) > 128:
        raise Refused("f_sel is 7 bits, %d goals" % len(goals))
    k = eng.rindex("endmodule")
    text = rtl.replace(eng, eng[:k] + "\n".join(out) + "\n" + eng[k:])
    return text + "\n" + _module(read(TOP), "pe_dup_ffe") + "\n", goals
