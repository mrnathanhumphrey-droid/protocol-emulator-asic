#!/usr/bin/env python3
"""V21-9 ON THE LOCKED v2.1 CHIP -- WS2812, SENT, DShot150 / 300 (and DShot600 for reference)
through the PIT's RTL: which rule claims each wire, and what width / value the chip reports.
Written 12-14 by agent 2's build subagent (agent 2 took V21-9 over from agent 1).

THE CLAIMS (fpga/host/tier1.py traces(), real frames at nominal timing and at the tolerance edges):
  1. RTL == GOLDEN: for every trace, the 80 record bytes tb_pit's pe_pit_s12 writes equal the golden's
     (model/pit_golden classify_bus + model/pit_pw_golden, via test/run_pit_s12.expect) on the capture
     as stored -- bit for bit, as gate pit-s12 judges its own cases.
  2. THE CLAIM: the golden's claim on the trace is the one tier1.traces() states (MANCHESTER /
     NRZ_ASYNC = v2's rules take the wire first; BIN / VAL = the width class has it). A trace with
     None is recorded, not asserted.
  3. MUST-FIRES (src/project.v's own mutant defines, no src edit): each must change the record of the
     named traces (red). M_S12_PW_FIRST is the TIER-1 PLACEMENT itself (the width class tried on every
     class): its records are printed -- what a chip with tier 1 would report on the same wires.
Usage: python fpga/sim/run_pit_tier1.py [--cases a,b] [--no-mf]   (PE_SIM: iverilog unless set)
                                                    token: RUN pit-tier1: PASSED
"""
from __future__ import annotations

import os
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _p in (os.path.join(ROOT, "test"), os.path.join(ROOT, "model"), os.path.join(ROOT, "fpga", "host")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
os.environ.setdefault("PE_SIM", "iverilog")      # no Verilator on the bench PC; CI's engine is Verilator

import run_pit_capture as RP                     # noqa: E402
import run_pit_s0 as R0                          # noqa: E402
import run_pit_s12 as R12                        # noqa: E402
import pit_s0_golden as S0                       # noqa: E402
import tier1 as T1                               # noqa: E402

REC_AT, REC_BYTES = 40, 10
#: (define, what, traces that must turn red)
MUTANTS = [
    ("M_S12_PW_FIRST", "TIER 1: the width class tried on every class",
     ["t1_ws2812_s0", "t1_dshot300_s0", "t1_dshot150_s0", "t1_sent_s0"]),
    ("M_S12_PW_NO_V2", "PW_VAL's V2 (the other level fixed) off", ["t1_sent_s6"]),
    ("M_S12_PW_POOL", "the PW fold takes both levels", ["t1_dshot300_s2"]),
    # (12-15) V21-9 removed M_S12_PW_NO_SEP (its 1.5x test is gone; src/project.v has no such define,
    # so it built the plain RTL and could not go red). Its replacement: the gap tests off -> the PWM
    # fade's one spread of highs is cut into a false BIN
    ("M_S12_PW_NO_GAP", "BIN's gap tests off", ["t1_pwmfade_s0"]),
]
CLS_NAME = {0: "NONE", 1: "CLOCK", 2: "MANCHESTER", 3: "NRZ_ASYNC", 4: "NRZI_STUFFED", 5: "LEVEL_CODE",
            6: "UNKNOWN", 7: "ROLE"}


def claim_of_record(r):
    """wire 0's 10-byte record -> its claim (BIN / VAL / the v2 class name)"""
    cls, why, kind = r[0] >> 5, (r[0] >> 2) & 7, r[0] & 1
    if cls == 6 and why == 0:
        return ("BIN", "VAL")[kind]
    return CLS_NAME[cls] + ("%d" % why if cls == 6 else "")


def width_of_record(r, s):
    """a readable width / value from a width record (ticks and cycles)"""
    cls, why, kind = r[0] >> 5, (r[0] >> 2) & 7, r[0] & 1
    if not (cls == 6 and why == 0):
        return ""
    if kind == 0:
        lo = ((r[8] >> 5) & 7) << 16 | r[4] << 8 | r[5]
        hi = ((r[8] >> 2) & 7) << 16 | r[6] << 8 | r[7]
        return "L %d, mu %.2f / %.2f ticks = %.1f / %.1f cycles, misses %d" % (
            r[1] >> 7, lo / 16, hi / 16, lo / 16 * (1 << s), hi / 16 * (1 << s), r[9])
    wmin, wmax, tmin = r[4] << 8 | r[5], r[6] << 8 | r[7], ((r[1] >> 1) & 1) << 16 | r[8] << 8 | r[9]
    return "L %d V2 %d, Wmin %d Wmax %d Tmin %d ticks = %d / %d / %d cycles" % (
        r[1] >> 7, (r[1] >> 3) & 1, wmin, wmax, tmin, wmin << s, wmax << s, tmin << s)


def case_of(name, segs, s):
    waves = {0: segs}
    t_end = sum(c for _l, c in segs)
    return (name, waves, 0x00, R0.budget_for(t_end + R0.T0 + 200), None, s)


def run_case(vvp, tmp, case, tag):
    name, waves, mask, b, _nc, s = case
    stim = RP.waves_to_stim(waves)
    img = RP.sniff_image(mask, b, s)
    log, mem, lv0, st = R12.sim(vvp, tmp, tag, img, stim, R0.NCYC_MAX * 40)
    cap = S0.stored_capture(log, lv0, RP.PG.budget_cycles(b), R0.NCYC_MAX, s)
    got = bytes((mem.get(REC_AT + i, -1) & 0xFF) for i in range(8 * REC_BYTES))
    if cap is None:
        return log, st, None, got, None, {}
    want, res = R12.expect(cap)
    return log, st, cap, got, want, res


def main() -> int:
    only = None
    if "--cases" in sys.argv:
        only = set(sys.argv[sys.argv.index("--cases") + 1].split(","))
    do_mf = "--no-mf" not in sys.argv
    print("=" * 78)
    print("V21-9 TIER 1 ON THE LOCKED CHIP -- protocol traces through pe_pit_s12 (%s)" % RP.SIM)
    print("=" * 78)
    S0.frozen_model()
    tmp = tempfile.mkdtemp(prefix="pe_t1_")
    vvp = os.path.join(tmp, "t1.vvp")
    t0 = time.time()
    RP.build(vvp)
    print("  built %s (%.1f s)" % (os.path.basename(vvp), time.time() - t0))
    TR = T1.traces()
    cases = {n: case_of(n, segs, s) for n, (segs, s, _w, _what) in TR.items() if not only or n in only}
    probs, base = [], {}
    for name, case in cases.items():
        segs, s, want_claim, what = TR[name]
        t1 = time.time()
        log, st, cap, got, want, res = run_case(vvp, tmp, case, name)
        r0 = got[0:REC_BYTES]
        cl = claim_of_record(r0)
        base[name] = got
        ok = want is not None and got == want and (st or {}).get("s12done") == "1"
        line = "  %-18s s=%d b=%2d edges %3d %5.1fs  %-11s %s" % (
            name, s, case[3], len(log), time.time() - t1, cl, width_of_record(r0, s))
        print(line, flush=True)
        print("  %-18s   %s" % ("", what), flush=True)
        if want is None:
            probs.append("%s: the capture never stopped" % name)
        elif got != want:
            probs.append("%s: RTL %s != golden %s" % (name, got[:10].hex(), want[:10].hex()))
        elif (st or {}).get("s12done") != "1":
            probs.append("%s: stages 1-2 never finished" % name)
        if want_claim is not None and cl != want_claim:
            probs.append("%s: claim %s, the trace states %s" % (name, cl, want_claim))
        if ok:
            print("  %-18s   RTL == golden (80 bytes), wire 0 %s" % ("", r0.hex()), flush=True)
    if do_mf:
        print()
        print("  must-fires (src/project.v's mutant defines; the locked src is not edited)")
        for define, what, targets in MUTANTS:
            targets = [n for n in targets if n in cases]
            if not targets:
                continue
            mv = os.path.join(tmp, "t1_%s.vvp" % define.lower())
            RP.build(mv, [define])
            red = []
            for n in targets:
                _l, _st, _c, got, _w, _r = run_case(mv, tmp, cases[n], "%s_%s" % (n, define))
                s = cases[n][5]
                if got != base[n]:
                    red.append(n)
                print("    %-16s %-18s %s -> %s %s" % (define, n, claim_of_record(base[n][:10]),
                                                       claim_of_record(got[:10]), width_of_record(got[:10], s)),
                      flush=True)
            ok = len(red) == len(targets)
            print("    %-16s %-44s %s" % (define, what, ("RED on %s" % red) if ok
                                           else "*** NOT KILLED on %s" % sorted(set(targets) - set(red))), flush=True)
            if not ok:
                probs.append("%s (%s) not killed" % (define, what))
    for p in probs:
        print("  *** " + p)
    print("  wall %.1f min" % ((time.time() - t0) / 60))
    print("  RUN pit-tier1: %s" % ("FAILED" if probs else "PASSED"))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
