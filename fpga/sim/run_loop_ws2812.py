#!/usr/bin/env python3
"""B26 THE FULL LOOP, IN SIMULATION (docs/HW_VALIDATION_PLAN.md B26; fpga/host/loop_ws2812.py).

The chain the bench runs, every link the real one: the switchboard (fpga/sim/tb_bench_core.v with
fpga/rtl/pe_bench_core.v, the chip's src/ unchanged), PEER 23 = the Pico's pulse_sweep `b26` step on
J11 B20 (its PIO counts, looped from time 0: the Pico runs on its own).
  STAGE sniff  the SNIFF config pitw_t1_pico_b26_s1 (bench_feed.derive, as `bench.py export`): load,
               route, feed, the once-run, 'B' -> the store. Judged as every PIT arm of run_bench_core
               (pitw_judge_for: records 40..119 bit-exact vs the golden on the capture the chip SAW, and
               the host judge pitw.judge). The store goes to <state>/sniff.json, shaped as a `bench.py run`
               record ("pitw": store / results / judge), so the next stage reads it as the bench's.
  STAGE speak  loop_ws2812.spec_from_store(that store) -> program_from_spec -> loop_ws2812.export (the
               `bench.py export` code: the push schedule recorded on tb_t0) -> the switchboard runs THE
               EXPORTED image.hex / feed.hex / table (the files the bench loads), PEER 23 still playing on
               J11 B20 -> the dump's board pins 0 (the Pico) and 1 (the chip, J11 A20) -> loop_ws2812's
               speak judge (the one `capture` runs on the DSLogic's capture): the chip's frame == the
               Pico's bit for bit, every chip pulse inside the program's table(s), the latch; and the
               bench's own verdict (status, trailer, readback).
  STAGE mf     MUST-FIRES, each must be RED:
               mf_table  the sniff store with its width record's T0H moved to 0.10 us: the generator
                         refuses (outside EVERY table: WS2812B-V5, WS2812B, SK6812) -- no program is built
               mf_flip   the spec with bit 5 flipped: generated, exported and spoken in the switchboard
                         like the real one; the speak judge (against the Pico's wire) must be red for
                         the flipped bit ("did NOT speak the bits the Pico sent")
Usage (cwd = the worktree; one stage a process, each well under the lock's 15 min):
  python fpga/sim/run_loop_ws2812.py sniff --state DIR [--phase-us X] [--mark CYCLES]
  python fpga/sim/run_loop_ws2812.py speak --state DIR
  python fpga/sim/run_loop_ws2812.py mf --state DIR
  python fpga/sim/run_loop_ws2812.py ref --state DIR      the reference program for the B26 sheet:
        copies <state>/sniff.json -> progs/loop_ws2812/sim_sniff.json and exports from it into progs/
  tokens: SIM-LOOP sniff: PASSED / SIM-LOOP speak: PASSED / SIM-LOOP mf: PASSED (both RED)
SIZE, MEASURED 12-15 (iverilog, 1 core, 0.05 GB): the switchboard runs ~8,300-8,900 cycles/s with the PIT
busy. The config's mark (8.37 M cycles: pitw's 2^16 + 300 k + 25 k x 320 edges) would take ~17 min -- run 1
was killed by the lock at 15 min. The chip's work ends at PITDONE: measured 3,166,410 PIT cycles (204
records, stages 1-3 3.10 M cycles after the budget: 15.2 k an edge), so the sniff stage runs a SIM-ONLY mark
(SIM_MARK = 3.8 M, 1.2 x that; a mark before PITDONE is PITHELD, red, never silent; the bench keeps the
config's): ~7.5 min. speak / mf: a tb_t0 recording + the switchboard, ~1-2 min each.
THE STAND-IN'S PHASE (measured 12-15): from time 0, PEER 23 is 19.6 us into its pattern at the PIT start --
inside the frame (bit 16): the capture held pieces of 56 + 44 bits and NO whole frame, and the spec refused
("sniff again"; the ~40 % case of the desk study). The bench's Pico phase is free and the loop sniffs again;
the simulation instead starts the stand-in PHASE_US (220 us) into its pattern, so the PIT starts 240 us in:
inside the reset, the 77 % case (the opening proof). Desk-checked on the golden encoder first.
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _d in (os.path.join(ROOT, "test"), os.path.join(ROOT, "model"), HERE, os.path.join(ROOT, "fpga", "host")):
    if _d not in sys.path:
        sys.path.insert(0, _d)
os.environ.setdefault("PE_SIM", "iverilog")

import bench_feed as BF                          # noqa: E402
import run_bench_core as RBC                     # noqa: E402  build / sim / run_args / the PIT arm's judge
import pitw as PW                                # noqa: E402
import loop_ws2812 as LW                         # noqa: E402
import bench as B                                # noqa: E402

SR = PW.BOARD_HZ
#: the sniff stage's sim-only mark and the stand-in's phase (see SIZE / THE STAND-IN'S PHASE above)
SIM_MARK = 3_800_000
PHASE_US = 220.0


def _segfile(tmp, phase_us=0.0):
    """PEER 23's segments (the b26 step's PIO counts), started phase_us into the pattern"""
    t = PW.TESTS[LW.SNIFF]
    path = BF.pitw_segfile(tmp, t)
    if phase_us:
        segs = list(t["segs"])
        skip = phase_us * PW.PIO_HZ / 1e6
        k = 0
        while skip >= segs[k][1]:
            skip -= segs[k][1]
            k += 1
        # a ROTATION of the loop: the split segment's two parts at the two ends (12-15 run 3 dropped the
        # tail part: the looped reset shrank to 170 us -- caught by the spec's reset, fixed, rerun)
        rot = [(segs[k][0], segs[k][1] - skip)] + segs[k + 1:] + segs[:k] + ([(segs[k][0], skip)] if skip else [])
        assert abs(sum(n for _l, n in rot) - sum(n for _l, n in segs)) < 1e-6
        with open(path, "w", encoding="ascii", newline="\n") as fh:
            fh.write("".join("%d %.3f\n" % (l, n * 1e12 / PW.PIO_HZ) for l, n in rot))
    return path


def stage_sniff(state, phase_us, mark=None):
    tmp = tempfile.mkdtemp(prefix="pe_loopws_sniff_")
    t0 = time.time()
    d = BF.derive(LW.SNIFF, tmp)
    if mark:
        # A SIM-ONLY EARLIER MARK (12-15: the config's 8.37 M-cycle mark -- pitw's budget for 320 edges at 25 k --
        # ran past the lock's 15 min). The chip's work ends at PITDONE; a mark before it is PITHELD: red, never
        # silent (pitw_judge_for). The bench keeps the config's mark.
        d["entries"] = [(mark, 0, 0, 1)]
        d["ncyc"] = mark
    seg = _segfile(tmp, phase_us)
    d["bench_plus"] = [x for x in d["bench_plus"] if not x.startswith("+PWSEG=")] + ["+PWSEG=%s" % seg]
    feed = BF.write_hex(os.path.join(tmp, "sniff_feed.hex"), d["entries"])
    print("  sniff: %s, mark %d cycles, table %s, PEER 23 from %.1f us into the b26 pattern"
          % (LW.SNIFF, d["ncyc"], B.table_str(d["table"]), phase_us), flush=True)
    vvp = RBC.build(tmp, 0)
    t1 = time.time()
    print("  built in %.1f s; simulating %d cycles of run + the UART load" % (t1 - t0, d["ncyc"]), flush=True)
    dump = os.path.join(tmp, "sniff.bin")             # (not written: the PIT judge reads the log, not pins)
    res = RBC.sim(vvp, d["img"], RBC.run_args(d, feed, len(d["entries"])), RBC.est_cycles(d["ncyc"], 1))
    print("    %s" % (res["status"] or "no STATUS line"))
    print("  simulated in %.1f min (%.0f cycles/s over the run + load)"
          % ((time.time() - t1) / 60, (d["ncyc"] + RBC.est_cycles(0, 1) - 100000) / max(1.0, time.time() - t1)), flush=True)
    p = RBC.bench_problems(res) + RBC.pitw_judge_for(LW.SNIFF)(res, d, dump, tmp)
    r = RBC.pitw_parse(res["out"])
    rec = dict(program=LW.SNIFF, verdict="PASS" if not p else "FAIL", problems=p,
               provenance="the switchboard SIMULATION (fpga/sim/run_loop_ws2812.py sniff: tb_bench_core + "
                          "pe_bench_core + src/, PEER 23 = pulse_sweep's b26 step from %.1f us into its pattern)"
                          % phase_us, image_sha256=LW._sha(B.read_hex_bytes(d["img"])), when=time.strftime("%Y-%m-%dT%H:%M:%S"))
    if r["store"] is not None:
        _jp, det = PW.judge(r["store"], PW.TESTS[LW.SNIFF])
        rec["pitw"] = dict(store=r["store"].hex(), results=PW.parse(r["store"]), judge=det, sim_record=None,
                           pit_done=r["done"], pit_edges=len(r["log"]))
    os.makedirs(state, exist_ok=True)
    with open(os.path.join(state, "sniff.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rec, fh, indent=2)
        fh.write("\n")
    if r["store"] is not None:
        spec, sp = LW.spec_from_store(r["store"])
        if spec:
            print("    SPEC: %d pixels %s, T0H %.0f T1H %.0f T0L %.0f T1L %.0f ns, bit %.0f ns, reset %.1f us, tables %s"
                  % (spec["pixels"], spec["grb"], *(spec["widths_ns"][k] for k in ("T0H", "T1H", "T0L", "T1L")),
                     spec["period_ns"], spec["reset_us"], spec["tables"]))
            print("    opening: %s" % spec["capture"]["opening"]["why"])
        else:
            p.append("the spec refused: %s" % "; ".join(sp))
    for x in p:
        print("    *** " + x)
    print("  wall %.1f min" % ((time.time() - t0) / 60))
    shutil.rmtree(tmp, ignore_errors=True)
    print("  SIM-LOOP sniff: %s" % ("PASSED" if not p else "FAILED"))
    return 1 if p else 0


def _spec(state):
    with open(os.path.join(state, "sniff.json"), encoding="utf-8") as fh:
        rec = json.load(fh)
    if rec.get("verdict") != "PASS":
        raise SystemExit("the sniff stage did not pass: %s" % rec.get("problems"))
    store = bytes.fromhex(rec["pitw"]["store"])
    spec, sp = LW.spec_from_store(store)
    if spec is None:
        raise SystemExit("the spec refused: %s" % sp)
    return rec, store, spec


def flipped(spec, k):
    """the spec with bit k flipped (the must-fire): its bits, GRB words and colours recomputed"""
    bits = list(spec["bits"])
    bits[k] = "1" if bits[k] == "0" else "0"
    s = dict(spec, bits="".join(bits))
    words = [int(s["bits"][24 * i:24 * i + 24], 2) for i in range(spec["pixels"])]
    s["grb"] = ["%06X" % w for w in words]
    s["colours"] = [dict(r=(w >> 8) & 0xFF, g=(w >> 16) & 0xFF, b=w & 0xFF) for w in words]
    return s


def speak(state, spec, tag, sniff_bits, source):
    """export the spec's program, run THE EXPORTED FILES through the switchboard with PEER 23 still on
    J11 B20, judge both wires -> (problems of the bench, speak-judge problems, details)"""
    tmp = tempfile.mkdtemp(prefix="pe_loopws_%s_" % tag)
    prog, pp = LW.program_from_spec(spec)
    if prog is None:
        return ["program: %s" % "; ".join(pp)], [], {}
    out = os.path.join(state, tag)
    shutil.rmtree(out, ignore_errors=True)
    cfgp, shas = LW.export(spec, prog, out, source)
    cfg, img, feed, table = B.load_config(cfgp)
    base = os.path.dirname(cfgp)
    d = dict(table=table, ncyc=cfg["run_cycles"],
             bench_plus=["+PEER=23", "+PWPIN=%d" % LW.PICO_BOARD_PIN, "+PWSEG=%s" % _segfile(tmp)])
    print("  %s: slots %s, image %s..., feed %d entries, table %s" % (tag, prog["slots"], shas["image_sha256"][:12],
                                                                      len(feed) // 5, B.table_str(table)), flush=True)
    # the EXPORTED image's bytes, written through the registered writer (sim_run refuses an image with no
    # provenance from this run, and image.hex is a copy): the same 512 bytes, checked
    import t0_common as T
    simg = T.write("run_bench_core", tmp, "bench_%s.hex" % LW.PROG, img)
    if B.read_hex_bytes(simg) != B.read_hex_bytes(os.path.join(base, "image.hex")):
        return ["the simulated image is not the exported image.hex"], [], {}
    vvp = RBC.build(tmp, 0)
    dump = os.path.join(tmp, "%s.bin" % tag)
    res = RBC.sim(vvp, simg,
                  RBC.run_args(d, os.path.join(base, "feed.hex"), len(feed) // 5, ["+DUMP=%s" % dump]),
                  RBC.est_cycles(d["ncyc"], 1))
    print("    %s" % (res["status"] or "no STATUS line"))
    bp = RBC.bench_problems(res)
    jp, det = LW.speak_judge(LW.dump_runs(dump, LW.PICO_BOARD_PIN), LW.dump_runs(dump, LW.SPEAK_BOARD_PIN), SR,
                             prog["tables"], sniff_bits)
    det.update(image_sha256=shas["image_sha256"], slots=prog["slots"], program_widths_ns=prog["widths_ns"])
    print("    speak judge: %s" % {k: v for k, v in det.items() if k not in ("tables",)})
    shutil.rmtree(tmp, ignore_errors=True)
    return bp, jp, det


def stage_speak(state):
    t0 = time.time()
    rec, _store, spec = _spec(state)
    src = dict(sniff_record="<state>/sniff.json (the switchboard simulation)", sniff_provenance=rec["provenance"])
    bp, jp, det = speak(state, spec, "speak", spec["bits"], src)
    p = bp + jp
    for x in p:
        print("    *** " + x)
    print("  wall %.1f min" % ((time.time() - t0) / 60))
    print("  SIM-LOOP speak: %s" % ("PASSED" if not p else "FAILED"))
    return 1 if p else 0


def stage_mf(state):
    t0 = time.time()
    rec, store, spec = _spec(state)
    p = []
    # mf_table: the width record's T0H -> 0.10 us (3 ticks at s 1; 12-15: 0.20 us is inside SK6812's
    # 150..450 ns): the generator must refuse
    bad = bytearray(store)
    r = PW.REC_AT + PW.REC_BYTES * PW.WIRE
    bad[r + 4:r + 6] = bytes([0, 16 * 3])
    s2, sp = LW.spec_from_store(bytes(bad))
    red = s2 is None and any("outside EVERY" in x for x in sp)
    print("  mf_table (T0H 0.10 us in the width record): %s" % ("RED: %s" % sp[0][:110] if red else
                                                                "*** SURVIVED (%s)" % (sp or s2["grb"])))
    if not red:
        p.append("mf_table survived: the generator did not refuse a T0H of 0.10 us")
    # mf_flip: bit 5 flipped in the spec, generated + spoken: the judge must be red FOR THAT BIT
    sf = flipped(spec, 5)
    bp, jp, _det = speak(state, sf, "mf_flip", spec["bits"], dict(must_fire="bit 5 flipped"))
    red = any("bit 5 is" in x and "did NOT speak" in x for x in jp)
    print("  mf_flip (bit 5 flipped in the spec): %s" % ("RED: %s" % [x for x in jp if "did NOT speak" in x][0][:110]
                                                         if red else "*** SURVIVED (%s)" % jp))
    if bp:
        p.append("mf_flip: the bench run itself failed (%s): red for the wrong reason" % bp)
    if not red:
        p.append("mf_flip survived: a chip frame with bit 5 flipped passed the speak judge")
    for x in p:
        print("    *** " + x)
    print("  wall %.1f min" % ((time.time() - t0) / 60))
    print("  SIM-LOOP mf: %s" % ("PASSED (both RED)" if not p else "FAILED"))
    return 1 if p else 0


def stage_ref(state):
    """the reference program in progs/loop_ws2812/ (the B26 sheet's config; --dry-run's sniff record)"""
    rec, _store, spec = _spec(state)
    os.makedirs(LW.REF_DIR, exist_ok=True)
    shutil.copyfile(os.path.join(state, "sniff.json"), LW.REF_SNIFF)
    prog, pp = LW.program_from_spec(spec)
    if prog is None:
        print("*** %s" % pp)
        return 1
    cfgp, shas = LW.export(spec, prog, os.path.dirname(LW.REF_DIR),
                           dict(sniff_record=LW.rel(LW.REF_SNIFF), sniff_sha256=LW.file_sha(LW.REF_SNIFF),
                                note="THE REFERENCE: generated from the switchboard SIMULATION's sniff (fpga/sim/"
                                     "run_loop_ws2812.py); the bench generates its own into the run's record folder"))
    print("  reference: %s image %s..." % (LW.rel(cfgp), shas["image_sha256"][:16]))
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("stage", choices=("sniff", "speak", "mf", "ref"))
    ap.add_argument("--state", required=True, help="the directory the stages share")
    ap.add_argument("--phase-us", type=float, default=PHASE_US, help="sniff: PEER 23 starts this far into its pattern")
    ap.add_argument("--mark", type=int, default=SIM_MARK, help="sniff: a sim-only earlier mark (cycles); PITHELD if "
                                                               "too early; 0 = the config's")
    a = ap.parse_args()
    print("=" * 78)
    print("B26 THE FULL LOOP in simulation -- stage %s (%s)" % (a.stage, os.environ.get("PE_SIM")))
    print("=" * 78, flush=True)
    st = os.path.abspath(a.state)
    return {"sniff": lambda: stage_sniff(st, a.phase_us, a.mark), "speak": lambda: stage_speak(st),
            "mf": lambda: stage_mf(st), "ref": lambda: stage_ref(st)}[a.stage]()


if __name__ == "__main__":
    sys.exit(main())
