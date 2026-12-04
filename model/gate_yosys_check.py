"""YOSYS CHECK: the hardening flow's pre-synthesis `check`, run before any harden (harden 46847969781 J1).

⛔⛔ WHY. Harden 46847969781 died in J1 at LibreLane's Yosys.Synthesis CHECK
(`Checker.YosysSynthChecks`: "1 Yosys check errors found"):
    Warning: Drivers conflicting with a constant 1'1 driver:
        port Q[0..31] of cell $procdff ($adff)       module tt_um_protocol_emulator
`integer wn_k` in src/project.v was the loop variable of BOTH the combinational
wn_sel pick and the clocked (async-reset) wn_pend / wn_early latch, so proc made
a 32-bit adff for it that the combinational block also drives (fixed 0d982ed:
the clocked block got `wn_j`). Every simulator ran it correctly -- a loop
index -- so no sim gate could see it; only synthesis's `check` does. A harden
is the expensive place to learn that.

THE VIEW (LibreLane's synthesize.py, read from the J1 log + its pyosys script):
  sources  info.yaml's source_files            (gate_macro_inputs.build_spec)
  defines  src/config.json's VERILOG_DEFINES   (the same reader) + the flow's
           own: PDK_ihp_sg13cmos5l SCL_sg13cmos5l_stdcell __librelane__ __pnr__
           PAD_sg13cmos5l_io
  read     `read_verilog -defer -sv` (the log: "Parsing SystemVerilog input",
           `$abstract\\...` modules)
  then     hierarchy -check -top <top> -nokeep_prints -nokeep_asserts; proc;
           check -assert   (the flow: hierarchy -check, proc_* in proc's order,
           `tee check` -> pre_synth_chk.rpt, which the checker step counts)
⚠ NOT MATCHED: the flow's yosys is 0.69 (the LibreLane nix image); this runs
the repo's resolved yosys (ruling V: PE_YOSYS / PATH, WSL here; 0.52 on the
dev box, apt's on CI). The PDK liberty files are not read (the flow reads them
`-lib` as black boxes): the macro is a `(* blackbox *)` in
src/pe_sram_macro_ihp.v, and the IHP latch cells in src/pe_cells_ihp.v are
outside the PE_SRAM_MACRO hierarchy, so `hierarchy -check` never reaches them
(a change that does reach them is red here as a missing module -- louder, not
quieter). The flow's later `check` passes (post-flatten chk.rpt) are not run.

VERDICT: yosys exit 0 AND "Found and reported 0 problems." in the log AND the
CHECK pass ran. Anything else is FAILED; no yosys is COULD NOT RUN (red).
MUST-FIRES (scratch copies under formal/build/, never the tree), each must be
FAILED with the conflicting-driver warning:
  WN  the exact 12-01 defect: the clocked block's `wn_j` renamed back to `wn_k`
      (the warning must name tt_um_protocol_emulator)
  SYN a synthetic module (the warning must name pe_ychk_plant), one `integer` the loop variable of a combinational
      and an async-reset clocked block, instantiated in the top
plus judge must-fires on planted logs (rc 0 without the 0-problems line; a
log that never reached CHECK).
POSITIVE TOKEN: `GATE yosys-check: PASSED`.
"""
from __future__ import annotations

import os
import re
import shutil
import sys
import time

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import rtl_equiv as RE                    # noqa: E402  (ruling V: run_yosys, the WSL resolver)
from gate_macro_inputs import build_spec  # noqa: E402  (info.yaml + config.json, read never typed)
import gate_formal_miters as FM          # noqa: E402  (the pinned-suite resolver)


def pin_suite_yosys():
    """DEF-22 follow-up (12-03): run the PINNED suite's yosys, not whatever `yosys` PATH holds. CI's
    PATH yosys is 0.33 (apt), which has no `hierarchy -nokeep_prints / -nokeep_asserts` (LibreLane's
    view), so every arm died at rc 1 in 0.1 s (CI 47092978014, chunk 4). Natively (CI) PE_YOSYS is
    set to the yosys beside the resolved sby -- the same suite gate_macro_inputs uses; in WSL (this
    box) ci/tools.sh already resolves the pinned suite. -> the yosys path used, or None."""
    if os.name == "nt" or os.environ.get("PE_YOSYS"):
        return os.environ.get("PE_YOSYS")
    try:
        how, sby = FM.resolve()
    except FM.CouldNotRun:
        return None
    y = os.path.join(os.path.dirname(sby), "yosys")
    if how == "native" and os.path.isfile(y):
        os.environ["PE_YOSYS"] = y
        return y
    return None

# LibreLane adds these to VERILOG_DEFINES (synthesize.py: PDK_/SCL_/__librelane__/__pnr__/PAD_)
FLOW_DEFINES = ["PDK_ihp_sg13cmos5l", "SCL_sg13cmos5l_stdcell", "__librelane__", "__pnr__",
                "PAD_sg13cmos5l_io"]
OUT = os.path.join(ROOT, "formal", "build", "ychk")
CONFLICT = "Drivers conflicting with"
ZERO = "Found and reported 0 problems."

# WN: the 12-01 defect, re-planted
WN_DECL = "integer            wn_k, wn_j;"
WN_MIN = 6

# SYN: one integer shared by a comb and an async-reset clocked block
SYN_MOD = """
module pe_ychk_plant (
    input  wire       clk,
    input  wire       rst_n,
    input  wire [3:0] d,
    output reg  [1:0] pick,
    output reg  [3:0] q
);
  integer k;
  always @* begin
    pick = 2'd0;
    for (k = 0; k < 4; k = k + 1)
      if (d[k]) pick = k[1:0];
  end
  always @(posedge clk or negedge rst_n)
    if (!rst_n) q <= 4'd0;
    else for (k = 0; k < 4; k = k + 1) q[k] <= d[k];
endmodule
"""
SYN_INST = "  pe_ychk_plant u_ychk_plant (.clk(clk), .rst_n(rst_n), .d(ui_in[3:0]), .pick(), .q());\n"

YS = """\
read_verilog -defer -sv {defs} {srcs}
hierarchy -check -top {top} -nokeep_prints -nokeep_asserts
proc
check -assert
"""


class Refused(Exception):
    pass


def plant_wn(text):
    i = text.find(WN_DECL)
    if i < 0:
        raise Refused("WN plant site not found (`%s`)" % WN_DECL)
    j = i + len(WN_DECL)
    rest, n = re.subn(r"\bwn_j\b", "wn_k", text[j:])
    if n < WN_MIN:
        raise Refused("WN plant: %d uses of wn_j after the declaration (< %d)" % (n, WN_MIN))
    return text[:j] + rest


def plant_syn(text, top):
    m = re.search(r"^module\s+%s\b" % re.escape(top), text, re.M)
    if not m:
        raise Refused("SYN plant: module %s not found" % top)
    e = re.search(r"^endmodule\b", text[m.end():], re.M)
    if not e:
        raise Refused("SYN plant: no endmodule after %s" % top)
    k = m.end() + e.start()
    return text[:k] + SYN_INST + text[k:] + SYN_MOD


def judge(rc, log):
    """(verdict, why): PASS / FAIL / NORUN."""
    if not re.search(r"Yosys \d+\.\d+", log) or rc == 127:
        return "NORUN", "yosys did not run (rc %d)" % rc
    if "Executing CHECK pass" not in log:
        return "FAIL", "the CHECK pass never ran (rc %d)" % rc
    if rc == 0 and ZERO in log:
        return "PASS", ZERO
    m = re.findall(r"Found (?:and reported )?(\d+) problems", log)
    n = m[-1] if m else "?"
    hit = ["%s: %s" % (mod, w) for mod, w in check_warnings(log)]
    return "FAIL", "rc %d, %s problem(s): %s" % (rc, n, " | ".join(hit[:3]) or "no check warning")


def check_warnings(log):
    """[(module, warning line)] for each warning the CHECK pass printed."""
    out, mod, on = [], None, False
    for l in log.splitlines():
        if "Executing CHECK pass" in l:
            on = True
        elif on and l.startswith("Checking module "):
            mod = l[len("Checking module "):].rstrip(".")
        elif on and l.startswith("Warning:"):
            out.append((mod, l.strip()))
        elif on and re.match(r"\d+\. Executing ", l):
            on = False
    return out


def run_arm(name, top, files, defines, edit=None):
    d = os.path.join(OUT, name)
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    for f in files:
        with open(os.path.join(ROOT, "src", f), encoding="utf-8") as fh:
            t = fh.read()
        if edit and f == "project.v":
            t = edit(t)
        with open(os.path.join(d, f), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(t)
    path = RE.wsl_path if os.name == "nt" else (lambda p: p)
    ys = os.path.join(d, "check.ys")
    with open(ys, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(YS.format(defs=" ".join("-D%s" % x for x in defines),
                           srcs=" ".join(path(os.path.join(d, f)) for f in files), top=top))
    log = os.path.join(d, "check.log")
    t0 = time.time()
    pin_suite_yosys()
    rc = RE.run_yosys(ys, log)
    dt = time.time() - t0
    text = open(log, encoding="utf-8", errors="replace").read() if os.path.isfile(log) else ""
    v, why = judge(rc, text)
    return v, why, text, dt


def judge_mustfires():
    bad = 0
    cases = [("rc 0 without the 0-problems line", 0,
              "Yosys 0.52\nExecuting CHECK pass\nFound and reported 1 problems.\n", "FAIL"),
             ("a log that never reached CHECK", 0,
              "Yosys 0.52\nExecuting PROC pass\n" + ZERO + "\n", "FAIL"),
             ("no yosys at all", 127, "bash: yosys: command not found\n", "NORUN")]
    for what, rc, log, want in cases:
        v, _ = judge(rc, log)
        ok = v == want
        bad += not ok
        print("  %s judge must-fire: %s -> %s" % ("red ok" if ok else "*** NOT RED:", what, v))
    return bad


def main():
    print("GATE yosys-check: LibreLane's pre-synthesis `check` on the hardened view")
    t_all = time.time()
    bad = judge_mustfires()
    try:
        top, files, defines = build_spec()
    except ValueError as e:
        print("  *** %s" % e)
        print("GATE yosys-check: FAILED")
        return 1
    missing = [f for f in RE.FILES if f not in files]
    if missing:
        print("  *** info.yaml source_files lacks %s (rtl_equiv.FILES)" % missing)
        bad += 1
    defines = defines + FLOW_DEFINES
    print("  view: top %s, sources %s, defines %s" % (top, " ".join(files), " ".join(defines)))
    # (arm, edit, verdict, module the conflicting-driver warning must name)
    arms = [("clean", None, "PASS", None),
            ("wn_shared", plant_wn, "FAIL", top),
            ("syn_shared", lambda t: plant_syn(t, top), "FAIL", "pe_ychk_plant")]
    for name, edit, want, where in arms:
        try:
            v, why, text, dt = run_arm(name, top, files, defines, edit)
        except Refused as e:
            print("  *** %s: plant refused: %s" % (name, e))
            bad += 1
            continue
        if v == "NORUN":
            print("  *** %s: COULD NOT RUN: %s" % (name, why))
            print("GATE yosys-check: COULD NOT RUN")
            return 1
        ok = v == want and (want == "PASS" or any(
            mod == where and CONFLICT in w for mod, w in check_warnings(text)))
        bad += not ok
        tag = ("ok" if ok else "***") if want == "PASS" else ("red ok" if ok else "*** NOT RED:")
        print("  %s %s arm -> %s in %.1f s: %s" % (tag, name, v, dt, why[:300]))
    print("  total %.1f s" % (time.time() - t_all))
    if bad:
        print("GATE yosys-check: FAILED (%d)" % bad)
        return 1
    print("GATE yosys-check: PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
