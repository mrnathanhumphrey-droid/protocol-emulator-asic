#!/usr/bin/env python3
"""run_within_mf -- the `within` / `else` SIMULATION must-fires (Wilson 11-15, agent 2).

The poset compiler lowers `pattern Fall(uio3) -> Fall(uio5) within (2000 ns, 10000 ns) else X
source datasheet "X"` onto the SPI slice (host/poset/run_poset_compile.WIN); test/tb_within.v
runs it on one chip with a PEER that pulls B low DLY cycles after each CS fall it sees.

  W1 abort,    B inside the window: no timeout, the lane live, every frame's first SCK edge
               after its CS fall comes AFTER B (the program waited for B)
  W2 abort,    B late (past hi): lane 0's timeout sticky rises, the lane halts (live = 0,
               no SCK edge after the timeout), the host's ovr is set
  W3 continue, B inside the window: as W1 (the edge path, PC+2)
  W4 continue, B late: the lane stays live; every frame's first SCK edge comes after the
               deadline and BEFORE B (the timeout path, PC+1 -> PC+2)
Each case also reports the measured gaps against the lowering's own numbers (pre, T).

THE WIN FORM (POS-1, 12-10): the same statement with NO peer premise (`observed 3`), so lo is the
chip's to catch -- WIN, A's LEVEL, the windowed ARM (host/poset/run_poset_compile.WIN_LO). B is
placed against the window CERTIFICATE's own bounds (lane_cert.win_problems, the compile result's
`bounds`: certain hits, certain EARLY, certain LATE), never against numbers typed here:
  W5  abort,    B one cycle inside lo         a HIT: no timeout, no notice, SCK after B
  W6  abort,    B one cycle inside hi         a HIT
  W7  abort,    B at the last certain EARLY   EARLY: timeout, notice early bit 1, lane halted
  W8  abort,    B before the ARM is armed     EARLY at the arming (the blind interval's snapshot)
  W9  abort,    B past the first certain LATE LATE: timeout, notice early bit 0, lane halted
  W10 continue, B inside                      the edge path: live, SCK after B, no notice
  W11 continue, B early                       the timeout path: live, a notice (early bit 1)
                                              per frame

iverilog on Windows (never WSL). Every run under a psutil watchdog: killed above CAP_MB or
CAP_S. POSITIVE TOKEN: `GATE within_mf: PASSED`.
"""
from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model"), os.path.join(ROOT, "host", "poset")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import psutil  # noqa: E402
from toolchain import banner  # noqa: E402  ruling V2

CAP_MB, CAP_S = 4096, 900
BENCH, TOP = "test/tb_within.v", "tb_within"
NCYC = 20000
PEAK = []


def run(cmd):
    t0 = time.time()
    p = psutil.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                     encoding="utf-8", errors="replace")
    peak, why = 0, None
    while p.poll() is None:
        try:
            peak = max(peak, sum(q.memory_info().rss for q in [p] + p.children(recursive=True)))
        except psutil.Error:
            pass
        why = ("RAM cap %d MB" % CAP_MB if peak > CAP_MB * 2 ** 20 else
               "time cap %d s" % CAP_S if time.time() - t0 > CAP_S else None)
        if why:
            for q in [p] + p.children(recursive=True):
                try:
                    q.kill()
                except psutil.Error:
                    pass
            break
        time.sleep(0.05)
    out, err = p.communicate()
    PEAK.append((os.path.basename(str(cmd[0])), peak / 2 ** 20, time.time() - t0, why))
    if why:
        raise RuntimeError("killed: %s" % why)
    return p.returncode, out + err


def build(tmp):
    import run_pit_capture as RP
    from toolchain import tool
    vvp = os.path.join(tmp, "tb_within.vvp")
    rc, out = run([tool("iverilog"), "-g2012", "-I", ROOT, "-o", vvp, "-s", TOP, BENCH] + RP.RTL)
    if rc != 0:
        raise RuntimeError("iverilog: %s" % out[-600:])
    return vvp


def sim(vvp, tmp, tag, img, cs, sck, b, dly):
    import pe_isa as I
    from toolchain import tool
    ip = os.path.join(tmp, "%s.hex" % tag)
    I.write_image(ip, img)
    import sim_run
    sim_run.scratch_image("run_within_mf", ip)
    fp = os.path.join(tmp, "%s.feed" % tag)
    with open(fp, "w", encoding="ascii", newline="\n") as fh:
        fh.write("5a\n" * 256)
    op = os.path.join(tmp, "%s.log" % tag)
    import sim_run      # gate_sim_runs: no raw vvp outside the helper (agent 1, 11-15)
    rc, out = run(sim_run.vvp(["-n", vvp, "+IMG=%s" % ip, "+NBYTES=%d" % I.STORE_BYTES,
                               "+OUT=%s" % op, "+FEED=%s" % fp, "+CS=%d" % cs, "+SCK=%d" % sck,
                               "+B=%d" % b, "+DLY=%d" % dly, "+NCYC=%d" % NCYC], images=[ip]))
    if not os.path.isfile(op):
        raise RuntimeError("tb_within wrote no log: %s" % out[-600:])
    ev = {"A": [], "B": [], "K": [], "T": [], "N": []}
    st = {}
    with open(op, encoding="ascii") as fh:
        for ln in fh:
            t = ln.split()
            if t and t[0] == "N":
                ev["N"].append((int(t[1]), int(t[2])))     # (cycle, {early, 0000, lane})
            elif t and t[0] in ev:
                ev[t[0]].append(int(t[1]))
            elif t and t[0] == "S":
                st = {k: int(v) for k, v in (kv.split("=") for kv in t[1:])}
    return ev, st


def frames(ev):
    """[(A, B or None, first SCK edge after A or None)] for each CS fall"""
    out = []
    for n, a in enumerate(ev["A"]):
        nxt = ev["A"][n + 1] if n + 1 < len(ev["A"]) else 10 ** 12
        b = next((x for x in ev["B"] if a <= x < nxt), None)
        k = next((x for x in ev["K"] if a < x < nxt), None)
        out.append((a, b, k))
    return out


def main() -> int:
    banner("iverilog", "vvp")   # ruling V2: the log names the binary that ran
    import compile as C
    import run_poset_compile as RPC
    hz = C.clock.hz()
    lo, hi = 2000 * hz // 10 ** 9, -(-10000 * hz // 10 ** 9)
    probs, rows = [], []
    with tempfile.TemporaryDirectory(prefix="pe_within_mf_") as tmp:
        vvp = build(tmp)
        for kind in ("abort", "continue"):
            r = C.compile_spec(RPC.body(RPC.WIN % kind), seed=7)
            cs = C._route_pin(r["route"], 3) - C.I.UO0
            sck = C._route_pin(r["route"], 1) - C.I.UO0
            b = C._route_pin(r["route"], 5)
            w = r["windows"][0]
            deadline = w["pre"] + w["T"]                 # cycles after A's release
            for when, dly in (("inside", (lo + hi) // 2), ("late", hi + 150)):
                tag = "%s_%s" % (kind, when)
                ev, st = sim(vvp, tmp, tag, r["image"], cs, sck, b, dly)
                fr = frames(ev)
                done = [f for f in fr if f[2] is not None]
                gaps = [(f[2] - f[0], (f[2] - f[1]) if f[1] is not None else None) for f in done]
                rows.append("  %-9s B %-6s DLY %4d: %d CS falls, %d with SCK, timeout %s, live %s, "
                            "ovr %s; first SCK after A (after B): %s"
                            % (kind, when, dly, len(fr), len(done), ev["T"][:1] or "-",
                               st.get("live0"), st.get("ovr"), gaps[:4]))
                name = {("abort", "inside"): "W1", ("abort", "late"): "W2",
                        ("continue", "inside"): "W3", ("continue", "late"): "W4"}[(kind, when)]
                if not st:
                    probs.append("%s: no final status line" % name)
                    continue
                if when == "inside" or kind == "continue":
                    if ev["T"] and kind == "abort":
                        probs.append("%s: lane 0 timed out at %s" % (name, ev["T"]))
                    if st["live0"] != 1:
                        probs.append("%s: lane 0 not live at the end" % name)
                    if len(done) < 3:
                        probs.append("%s: only %d frames ran" % (name, len(done)))
                if when == "inside":
                    bad = [f for f in done if f[1] is None or f[2] <= f[1]]
                    if bad:
                        probs.append("%s: SCK before B in %d frame(s): %s" % (name, len(bad), bad[:3]))
                if kind == "abort" and when == "late":
                    if not ev["T"]:
                        probs.append("W2: no timeout")
                    else:
                        after = [k for k in ev["K"] if k > ev["T"][0]]
                        if after or st["live0"] != 0 or st["ovr"] != 1:
                            probs.append("W2: after the timeout: %d SCK edges, live %s, ovr %s"
                                         % (len(after), st["live0"], st["ovr"]))
                        if fr and not fr[0][0] + deadline - 40 <= ev["T"][0] <= fr[0][0] + deadline + 40:
                            probs.append("W2: timeout at %d, A at %d + deadline %d"
                                         % (ev["T"][0], fr[0][0], deadline))
                if kind == "continue" and when == "late":
                    bad = [f for f in done if not (f[0] + deadline - 40 <= f[2]
                                                   and (f[1] is None or f[2] < f[1]))]
                    if bad:
                        probs.append("W4: frames not on the timeout path: %s" % bad[:3])
        rows2, probs2 = win_form(vvp, tmp)
        rows += rows2
        probs += probs2
    print("within must-fires (tb_within, iverilog; lo %d, hi %d cycles)" % (lo, hi))
    for ln in rows:
        print(ln)
    for name, mb, s, why in PEAK:
        print("  run %-14s peak RSS %6.0f MB  wall %6.1f s %s" % (name, mb, s, why or ""))
    for p in probs:
        print("  ***", p)
    print("GATE within_mf: %s" % ("PASSED" if not probs else "FAILED (%d)" % len(probs)))
    return 1 if probs else 0


def win_form(vvp, tmp):
    """W5..W11: the WIN form (POS-1) on the RTL, B placed against the window certificate"""
    import compile as C
    import run_poset_compile as RPC
    rows, probs = [], []
    for kind, cases in (("abort", ("W5", "W6", "W7", "W8", "W9")), ("continue", ("W10", "W11"))):
        r = C.compile_spec(RPC.body(RPC.WIN_LO % kind), seed=7)
        w = r["windows"][0]
        if w.get("form") != "win" or not w.get("bounds"):
            probs.append("%s: the compile is not the WIN form (%s)" % (cases[0], w.get("form")))
            continue
        bd = w["bounds"]
        cs = C._route_pin(r["route"], 3) - C.I.UO0
        sck = C._route_pin(r["route"], 1) - C.I.UO0
        b = C._route_pin(r["route"], 5)
        a0, a1 = bd["accept"]
        place = {"W5": ("hit", a0 + 1), "W6": ("hit", a1 - 1), "W7": ("early", bd["early"][1]),
                 "W8": ("early", max(1, bd["blind"][0] // 2)), "W9": ("late", bd["late"] + 2),
                 "W10": ("hit", (a0 + a1) // 2), "W11": ("early", bd["early"][1] // 2)}
        for name in cases:
            want, dly = place[name]
            ev, st = sim(vvp, tmp, "wf_%s" % name, r["image"], cs, sck, b, dly)
            fr = frames(ev)
            done = [f for f in fr if f[2] is not None]
            notes = [n for n in ev["N"]]
            rows.append("  %-4s %-8s B %-5s DLY %4d: %d CS falls, %d with SCK, timeout %s, live %s, "
                        "ovr %s, notices %s" % (name, kind, want, dly, len(fr), len(done),
                                                ev["T"][:1] or "-", st.get("live0"), st.get("ovr"),
                                                [(c, "E" if v & 0x80 else "L") for c, v in notes[:3]]))
            if not st:
                probs.append("%s: no final status line" % name)
                continue
            if want == "hit":
                if ev["T"] or notes:
                    probs.append("%s: a legal B fired the window (timeout %s, notices %s)"
                                 % (name, ev["T"][:1], notes[:2]))
                if st["live0"] != 1 or len(done) < 3:
                    probs.append("%s: lane live %s, %d frames ran" % (name, st["live0"], len(done)))
                bad = [f for f in done if f[1] is None or f[2] <= f[1]]
                if bad:
                    probs.append("%s: SCK before B: %s" % (name, bad[:3]))
                continue
            if not notes:
                probs.append("%s: no window notice for an %s B" % (name, want.upper()))
                continue
            early_bit = bool(notes[0][1] & 0x80)
            if early_bit != (want == "early"):
                probs.append("%s: the notice says %s for an %s B" % (name, "EARLY" if early_bit
                                                                      else "LATE", want.upper()))
            if (notes[0][1] & 7) != 0:
                probs.append("%s: the notice names lane %d" % (name, notes[0][1] & 7))
            if kind == "abort":
                after = [k for k in ev["K"] if ev["T"] and k > ev["T"][0]]
                if not ev["T"] or after or st["live0"] != 0 or st["ovr"] != 1:
                    probs.append("%s: abort: timeout %s, %d SCK edges after it, live %s, ovr %s"
                                 % (name, ev["T"][:1], len(after), st["live0"], st["ovr"]))
            else:
                # the timeout path (PC+1 -> PC+2): the lane goes on, one notice per frame
                if st["live0"] != 1 or len(done) < 3 or len(notes) < len(done):
                    probs.append("%s: continue: live %s, %d frames, %d notices"
                                 % (name, st["live0"], len(done), len(notes)))
    return rows, probs


if __name__ == "__main__":
    sys.exit(main())
