"""dance_ws2812.py -- B26 PART 2 (Nathan 12-16): THE STICK DANCES WITH WHAT THE CHIP HEARD.

The full loop (fpga/host/loop_ws2812.py) sniffs the Pico's WS2812 frame and speaks it back once. The
dance takes that run's spec (the sniffed pixels, e.g. 1 RED, 2 GREEN, 3 BLUE) and its generated program
(the sniffed timing, slots [a d c]) and makes a CHASE: 8 frames, frame f = the sniffed pixels moved f
LEDs along the 8-LED stick (wrapping), one frame every DANCE_GAP_MS. The colours and the timing all come
from the sniff; nothing is hand-set but the chase order and its speed.

THE PROGRAM (one lane, the speak program's own words): the pre-frame low, SYMDEF, 24 SERs (8 pixels, GRB,
MSB first), the latch -- then a WAIT of the gap (run_10baset.wait_words: LOOP blocks, ~40 words for
100 ms) and OP_REARM level 1 -> back to the start: one frame a pass, forever. The FEED holds the 8 frames'
192 bytes; the glue's LOOP mode replays it (a loop point), so pass p takes frame p mod 8.

THE FEED SCHEDULE without simulating 0.8 s of chip time (~90 min): the schedule is RECORDED (tb_t0, as
every bench program) on two SHORT-GAP twins of the program (gaps DANCE_SIM_GAPS cycles, ~2 min each),
then MOVED to the real gap: a push in pass j moves by j x (gap_real - gap_short) (pushes only happen
around pops, never inside a gap). CHECKED: both twins, moved, give the SAME schedule entry for entry --
the pass structure is gap-independent -- else refused.

THE CHECKS (no board): `sim` runs the short-gap twin's exported files through the switchboard (LOOP, two
glue periods) and judges the chip's wire: every frame whole, inside the sniff's table(s), and the frames
in chase order. The real image differs from the twin ONLY in the gap's wait words (checked: the words
before the wait are identical).
THE BENCH: `run` = bench.py run --loop --seconds S (the Pico still on J11 B20); `capture` judges a
DSView capture: the Pico's wire == the spec's frame (what was sniffed), and the chip's frames in chase
order, each inside the sniff's table(s).

USAGE (cwd = the worktree):
  python fpga/host/dance_ws2812.py build <loop.json> [--gap-ms 100]     -> <loop folder>/dance/
  python fpga/host/dance_ws2812.py sim <loop folder>/dance
  python fpga/host/dance_ws2812.py run COM6 <loop folder>/dance --prog-log L --build-log B [--seconds 20]
  python fpga/host/dance_ws2812.py capture <loop folder>/dance <capture.dsl>
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path[:0] = [HERE, os.path.join(ROOT, "fpga", "sim"), os.path.join(ROOT, "test"), os.path.join(ROOT, "model")]

import loop_ws2812 as LW                      # noqa: E402  spec / program / tables / the wire judge
import bench_progs as BP                      # noqa: E402

PROG = "loop_ws2812_dance"
PIXELS = 8
DANCE_GAP_MS = 100.0
DANCE_SIM_GAPS = (3000, 7000)                 # cycles: the two short-gap twins
import clock                                  # noqa: E402
HZ = clock.target_hz("fpga")                  # the board clock, from model/clock.py (60 MHz)
SIM_PERIODS = 2                               # glue periods the switchboard check runs past the first


def frames_of(spec):
    """the 8 chase frames [[r, g, b] x 8]: the sniffed pixels on LEDs 1.., the rest off, moved f along"""
    base = [[c["r"], c["g"], c["b"]] for c in spec["colours"]][:PIXELS]
    base += [[0, 0, 0]] * (PIXELS - len(base))
    return [[base[(i - f) % PIXELS] for i in range(PIXELS)] for f in range(PIXELS)]


def grb_words(frame):
    return ["%02X%02X%02X" % (g, r, b) for r, g, b in frame]


def dance_class(prog, frames, gap):
    """the dance program: Ws2812's variant with the sniffed slots / latch, one frame a pass, a gap, REARM 1"""
    import run_10baset as E
    I = BP.I
    W = BP.Ws2812.variant("LoopWs2812Dance", prog["slots"], frames[0], prog["latch_cycles"], "bench_%s.hex" % PROG)

    class Dance(W):
        FRAMES = [[tuple(px) for px in f] for f in frames]
        GAP = int(gap)

        @classmethod
        def feed(cls):
            out = []
            for fr in cls.FRAMES:
                for r, g, b in fr:
                    out += [g, r, b]
            return out

        @classmethod
        def head(cls):
            return W.program()                    # one 8-pixel frame (COLOURS = frame 0's length) + the latch

        @classmethod
        def program(cls):
            p = cls.head()
            import run_10baset as E2
            p += E2.wait_words(cls.GAP, len(p))
            p.append(I.act(I.OP_REARM, 0, 1, 20))  # level 1: back to the lane's base -- the next pass
            return p

        @classmethod
        def pass_estimate(cls):
            return 3 * PIXELS * cls.BYTE + 2 * cls.latch_cycles() + cls.GAP + 400

    return Dance


def _entry(D, passes):
    import bench_feed as BF
    e = BF.ws2812_entry(D)
    e["ncyc"] = passes * D.pass_estimate()
    e["loop"] = dict(n=len(D.feed()), period=None)
    return e


def record(prog, frames, gap):
    """derive (tb_t0) the short-gap twin -> its derive dict; LOOP over enough passes for two glue periods"""
    import bench_feed as BF
    D = dance_class(prog, frames, gap)
    BF.register(PROG, _entry(D, passes=2 * PIXELS + 3))
    tmp = tempfile.mkdtemp(prefix="pe_dance_rec_")
    d = BF.derive(PROG, tmp)
    d["_tmp"], d["_class"] = tmp, D
    return d


def move(d, gap_from, gap_to, latch_cycles):
    """the twin's entries moved to another gap: a push in pass j by j x (gap_to - gap_from); the mark by
    the loop's own passes. -> (entries, loop point, loop period)"""
    dg = gap_to - gap_from
    ents = d["entries"]
    body = [e for e in ents if not e[3]]
    marks = [e for e in ents if e[3]]
    out, j, prev = [], 0, None
    for k, t, b, m in body:
        # a GAP between passes: the frame's latch + the gap + the next pass's pre-frame low (>= 2 latches);
        # the first pass's pre-frame low alone (one latch, after the prefill) is not a gap
        if prev is not None and k - prev > 1.5 * latch_cycles:
            j += 1
        out.append((k + j * dg, t, b, m))
        prev = k
    L = d["loop_point"]
    per = d["loop_period"] + PIXELS * dg
    mark = out[L][0] + per
    return out + [(mark, 0, 0, 1) for _ in marks[:1]], L, per


def cmd_build(a):
    import bench as B
    import t0_common as T
    import bench_feed as BF
    lp = a.loop if os.path.isabs(a.loop) else os.path.join(ROOT, a.loop)
    L = json.load(open(lp, encoding="utf-8"))
    cfg_speak = json.load(open(os.path.join(ROOT, L["program"]["config"]), encoding="utf-8"))
    spec, prog = cfg_speak["b26"]["spec"], cfg_speak["b26"]["program"]
    frames = frames_of(spec)
    gap = int(round(a.gap_ms * 1e-3 * HZ))
    out = os.path.join(os.path.dirname(lp), "dance")
    shutil.rmtree(out, ignore_errors=True)
    os.makedirs(out)
    LW.banner("DANCE BUILD  from %s" % LW.rel(lp),
              "slots %s (the sniffed timing), %d frames, gap %.1f ms (%d cycles)" % (prog["slots"], PIXELS, a.gap_ms, gap))
    for f, fr in enumerate(frames):
        print("  frame %d: %s" % (f, " ".join(grb_words(fr))))
    recs = []
    for g in DANCE_SIM_GAPS:
        print("  recording the short-gap twin (gap %d cycles) on tb_t0 ..." % g, flush=True)
        d = record(prog, frames, g)
        print("    %d entries, loop point %s, loop period %s, problems %s"
              % (len(d["entries"]), d.get("loop_point"), d.get("loop_period"), d["problems"] or "none"))
        if d["problems"] or d.get("loop_point") is None:
            print("*** the twin's schedule: %s" % (d["problems"] or "no loop point"))
            return 1
        recs.append((g, d))
    D = recs[0][1]["_class"]
    moved = [move(d, g, gap, D.latch_cycles()) for g, d in recs]
    if moved[0] != moved[1]:
        diff = next(i for i, (x, y) in enumerate(zip(moved[0][0], moved[1][0])) if x != y)
        print("*** the two twins, moved to the real gap, differ (entry %d: %s vs %s): the pass structure is not "
              "gap-independent -- refused" % (diff, moved[0][0][diff], moved[1][0][diff]))
        return 1
    entries, lpt, per = moved[0]
    print("  the twins agree once moved: %d entries, loop point %d, glue period %d cycles (%.1f ms, %d passes)"
          % (len(entries), lpt, per, per / HZ * 1e3, PIXELS))
    # THE GLUE'S 24-BIT OFFSETS (12-16, the board refused a 100 ms gap: offsets past 2^24 wrapped and
    # fell out of order): every offset, and the mark (loop point + period), must fit in 24 bits
    offs = [e[0] for e in entries]
    top = max(offs + [entries[lpt][0] + per])
    if top > BF.OFF_MAX or any(x > y for x, y in zip(offs, offs[1:])):
        print("*** the feed does not fit the glue's 24-bit offsets: top %d > %d cycles (%.1f ms) -- a lap of %d "
              "steps must fit; shorten --gap-ms" % (top, BF.OFF_MAX, BF.OFF_MAX / HZ * 1e3, PIXELS))
        return 1
    print("  24-bit offsets: top %d of %d cycles -- fits" % (top, BF.OFF_MAX))
    # the real image: the twin's words up to the wait are identical (checked), then the real gap's words
    R = dance_class(prog, frames, gap)
    head = R.head()
    if head != D.head():
        print("*** the real program's frame words differ from the twin's")
        return 1
    tmp = tempfile.mkdtemp(prefix="pe_dance_img_")
    img = T.write(R.GEN, tmp, R.NAME, R.image())
    imgb = B.read_hex_bytes(img)
    with open(os.path.join(out, "image.hex"), "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%02x\n" % x for x in imgb))
    BF.write_hex(os.path.join(out, "feed.hex"), entries, lpt)
    d0 = recs[0][1]
    cfg = dict(program=PROG, image="image.hex", feed="feed.hex",
               table=[[B.MODE_NAMES[(b >> 4) & 3], b & 0xF] for b in d0["table"]],
               run_cycles=entries[-1][0], pushes=len(entries) - 1, expect_pc=None, part_judge=None,
               data_slots=None, data_len=None, data_mask=None, sim_pc=None,
               loop=True, loop_point=lpt, loop_period_cycles=per,
               note="B26 PART 2, THE DANCE: generated by fpga/host/dance_ws2812.py from the loop run's spec + "
                    "program (%s); the schedule recorded on two short-gap twins and moved to the real gap "
                    "(checked equal)" % LW.rel(lp),
               dance=dict(loop=LW.rel(lp), spec=spec, program=prog, tables=spec["tables"],
                          frames=[grb_words(f) for f in frames], gap_cycles=gap, gap_ms=a.gap_ms,
                          twins=[dict(gap_cycles=g, loop_period=d["loop_period"], entries=len(d["entries"]))
                                 for g, d in recs],
                          speak_board_pin=LW.SPEAK_BOARD_PIN, pico_board_pin=LW.PICO_BOARD_PIN,
                          probes="capture: probe 0 = J11 B20 (the Pico), probe 1 = J11 A20 (the chip)"))
    with open(os.path.join(out, "config.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(cfg, fh, indent=2)
        fh.write("\n")
    # the short-gap twin, exported the same way, for the switchboard check
    tw = os.path.join(out, "sim_twin")
    os.makedirs(tw)
    timg = T.write(D.GEN, tempfile.mkdtemp(prefix="pe_dance_twin_"), D.NAME, D.image())
    with open(os.path.join(tw, "image.hex"), "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%02x\n" % x for x in B.read_hex_bytes(timg)))
    BF.write_hex(os.path.join(tw, "feed.hex"), d0["entries"], d0["loop_point"])
    tcfg = dict(cfg, run_cycles=d0["entries"][-1][0], pushes=len(d0["entries"]) - 1, loop_point=d0["loop_point"],
                loop_period_cycles=d0["loop_period"],
                note="the short-gap twin (gap %d cycles) of ../config.json: the switchboard check runs this"
                     % DANCE_SIM_GAPS[0])
    tcfg["dance"] = dict(cfg["dance"], gap_cycles=DANCE_SIM_GAPS[0])
    with open(os.path.join(tw, "config.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(tcfg, fh, indent=2)
        fh.write("\n")
    for _g, d in recs:
        shutil.rmtree(d["_tmp"], ignore_errors=True)
    shutil.rmtree(tmp, ignore_errors=True)
    print("  -> %s (image %d bytes, feed %d entries); twin -> %s" % (LW.rel(out), len(imgb), len(entries), LW.rel(tw)))
    return 0


def dance_judge(pico_runs, chip_runs, sr, tables, frames, spec_bits=None, min_frames=9):
    """THE DANCE JUDGE: the chip's whole frames, each inside `tables` (the sniff's), each one of the chase's
    8 frames and each the NEXT after the one before (mod 8), at least `min_frames` of them; (with a Pico
    wire) the Pico's frame == the spec's bits. -> (problems, details)"""
    p = []
    want = [grb_words(f) for f in frames]
    cf = LW.wire_frames(chip_runs, sr, tables)
    if cf and len(cf[0]["bits"]) == 1 and cf[0]["bits"][0] is None and cf[0]["closed"]:
        cf = cf[1:]                                   # the pins' idle-high after the load
    cw = [f for f in cf if f["closed"] and f["opened"]]
    seq = []
    for f in cw:
        g = LW._grb(f["bits"])
        if f["bad"]:
            p.append("the chip's frame at %.1f us: %s" % (f["t_us"], "; ".join(f["bad"][:2])))
        if g not in want:
            p.append("the chip's frame at %.1f us is %s: not one of the chase's frames" % (f["t_us"], g))
            seq.append(None)
        else:
            seq.append(want.index(g))
    steps = [(x, y) for x, y in zip(seq, seq[1:]) if x is not None and y is not None]
    out_of_order = [(x, y) for x, y in steps if y != (x + 1) % len(want)]
    if out_of_order:
        p.append("%d frame steps out of chase order, e.g. %s" % (len(out_of_order), out_of_order[:3]))
    if len(cw) < min_frames:
        p.append("%d whole chip frames, want >= %d" % (len(cw), min_frames))
    det = dict(tables=tables, chip_frames=len(cw), frame_order=seq[:24], steps_in_order=len(steps) - len(out_of_order))
    if cw:
        f = cw[0]
        mean = lambda x: round(sum(x) / len(x), 1) if x else None
        det["chip_widths_ns"] = dict(T0H=mean([h for b, h in zip(f["bits"], f["highs_ns"]) if b == 0]),
                                     T1H=mean([h for b, h in zip(f["bits"], f["highs_ns"]) if b == 1]))
        det["chip_frame_period_ms"] = round((cw[-1]["t_us"] - cw[0]["t_us"]) / max(1, len(cw) - 1) / 1e3, 2)
    if pico_runs is not None:
        pf = [f for f in LW.wire_frames(pico_runs, sr, tables) if f["opened"] and f["closed"]]
        det["pico_whole"] = len(pf)
        if not pf:
            p.append("the Pico's wire holds no whole frame")
        elif spec_bits is not None:
            sb = [int(c) for c in spec_bits]
            bad = [f for f in pf if f["bits"] != sb]
            det["pico_grb"] = LW._grb(pf[0]["bits"])
            if bad:
                p.append("%d of the Pico's %d frames != the spec's bits (what the chip sniffed)" % (len(bad), len(pf)))
    return p, det


def cmd_sim(a):
    import bench as B
    import run_bench_core as RBC
    import t0_common as T
    dd = a.dance if os.path.isabs(a.dance) else os.path.join(ROOT, a.dance)
    tw = os.path.join(dd, "sim_twin", "config.json")
    cfg, img, feed, table = B.load_config(tw)
    dn = cfg["dance"]
    tmp = tempfile.mkdtemp(prefix="pe_dance_sim_")
    simg = T.write("run_bench_core", tmp, "bench_%s.hex" % PROG, img)
    d = dict(table=table, bench_plus=["+LOOP=1"],
             ncyc=cfg["run_cycles"] + SIM_PERIODS * cfg["loop_period_cycles"])
    vvp = RBC.build(tmp, 0)
    dump = os.path.join(tmp, "dance.bin")
    LW.banner("DANCE SIM  the short-gap twin through the switchboard (LOOP, %d cycles)" % d["ncyc"])
    res = RBC.sim(vvp, simg, RBC.run_args(d, os.path.join(os.path.dirname(tw), "feed.hex"), len(feed) // 5,
                                          ["+DUMP=%s" % dump]), RBC.est_cycles(d["ncyc"], 1))
    print("    %s" % (res["status"] or "no STATUS line"))
    bp = RBC.bench_problems(res)
    frames = [[[int(w[2:4], 16), int(w[0:2], 16), int(w[4:6], 16)] for w in f] for f in dn["frames"]]
    jp, det = dance_judge(None, LW.dump_runs(dump, LW.SPEAK_BOARD_PIN), HZ, dn["tables"], frames,
                          min_frames=PIXELS + 2)
    print("    dance judge: %s" % det)
    # must-fire: the same wire judged against a chase in the OTHER direction must be red
    rev = [frames[0]] + frames[:0:-1]
    jr, _ = dance_judge(None, LW.dump_runs(dump, LW.SPEAK_BOARD_PIN), HZ, dn["tables"], rev, min_frames=PIXELS + 2)
    print("    must-fire (the chase reversed): %s" % ("RED" if jr else "GREEN -- the judge cannot see the order"))
    shutil.rmtree(tmp, ignore_errors=True)
    p = bp + jp + ([] if jr else ["must-fire survived: a reversed chase passed"])
    for x in p:
        print("  *** " + x)
    print("  SIM-DANCE: %s" % ("PASSED" if not p else "FAILED"))
    return 0 if not p else 1


def cmd_run(a):
    import bench as B
    dd = a.dance if os.path.isabs(a.dance) else os.path.join(ROOT, a.dance)
    ns = argparse.Namespace(port=a.port, config=os.path.join(dd, "config.json"), loop=True, seconds=a.seconds,
                            bit=B.DEFAULT_BIT, record=a.record or os.path.join(dd, "dance_run.json"), prog_log=a.prog_log, data=None,
                            build_log=a.build_log, fault=None, peer={"step": "b26"}, dry_run=False)
    LW.banner("DANCE  the chip chases the sniffed colours along the stick for %.0f s" % a.seconds)
    return B.cmd_run(ns)


#: THE CROSSTALK RULE (12-16, Nathan's go): the dance capture's one Pico-frame miss was a single 10 ns
#: sample inside a low, at the exact sample of an edge on the chip's probe -- the chip's edge coupling
#: into the neighbouring probe lead. Forgiven ONLY: a pulse exactly ONE sample long, on one probe, whose
#: start or end lies within ONE sample of an edge on the OTHER probe. A 2-sample pulse, or a 1-sample
#: pulse with no edge beside it on the other probe, stays in the wire and is judged (must-fires in
#: `selftest`). Every forgiven sample is listed in the record with its time.
XTALK_SAMPLES = 1


def crosstalk_filter(edges, other):
    """edges, other: ascending sample indices of two probes -> (edges with the forgiven single-sample
    pulses removed, [the forgiven pulses' start samples]). Removing a pulse removes its two edges, so
    the level parity of everything after is unchanged."""
    import bisect
    e = [int(x) for x in edges]
    o = [int(x) for x in other]

    def near(s):
        k = bisect.bisect_left(o, s - XTALK_SAMPLES)
        return k < len(o) and o[k] <= s + XTALK_SAMPLES

    out, gone, i = [], [], 0
    while i < len(e):
        if i + 1 < len(e) and e[i + 1] - e[i] == XTALK_SAMPLES and (near(e[i]) or near(e[i + 1])):
            gone.append(e[i])
            i += 2
            continue
        out.append(e[i])
        i += 1
    return out, gone


def cmd_selftest(a):
    """the crosstalk rule's must-fires: an aligned 1-sample pulse is forgiven; an unaligned 1-sample
    pulse and an aligned 2-sample pulse are NOT"""
    bad = []
    wire = [100, 200, 300, 400]                       # a clean wire: two pulses
    f, g = crosstalk_filter(wire[:2] + [250, 251] + wire[2:], [250])
    if f != wire or g != [250]:
        bad.append("aligned 1-sample pulse not forgiven: %s %s" % (f, g))
    f, g = crosstalk_filter(wire[:2] + [250, 251] + wire[2:], [240, 260])
    if g:
        bad.append("MUST-FIRE: a 1-sample pulse with no edge beside it on the other probe was forgiven")
    f, g = crosstalk_filter(wire[:2] + [250, 252] + wire[2:], [250])
    if g:
        bad.append("MUST-FIRE: a 2-sample (20 ns) pulse on an edge was forgiven")
    f, g = crosstalk_filter(wire[:2] + [250, 251] + wire[2:], [252])
    if g != [250]:
        bad.append("1-sample pulse ending one sample before the other probe's edge not forgiven")
    for x in bad:
        print("  *** " + x)
    print("DANCE SELFTEST: %s (4 cases: 1 forgive, 2 must-fires, 1 boundary)" % ("OK" if not bad else "FAILED"))
    return 0 if not bad else 1


def cmd_capture(a):
    import capture_judge as CJ
    dd = a.dance if os.path.isabs(a.dance) else os.path.join(ROOT, a.dance)
    cfg = json.load(open(os.path.join(dd, "config.json"), encoding="utf-8"))
    dn = cfg["dance"]
    cap = os.path.abspath(a.capture)
    sr, ed, n = CJ.read_dsl(cap, [0, 1])
    e0, x0 = crosstalk_filter(ed[0][0], ed[1][0])
    e1, x1 = crosstalk_filter(ed[1][0], ed[0][0])
    xtalk = dict(rule="a pulse of exactly %d sample(s) on one probe within %d sample(s) of an edge on the other "
                      "probe is crosstalk, removed before judging" % (XTALK_SAMPLES, XTALK_SAMPLES),
                 probe0_pico=[dict(sample=s, t_s=round(s / sr, 9)) for s in x0],
                 probe1_chip=[dict(sample=s, t_s=round(s / sr, 9)) for s in x1])
    print("  crosstalk forgiven: probe 0 (Pico) %d, probe 1 (chip) %d" % (len(x0), len(x1)))
    ed = {0: (e0, ed[0][1]), 1: (e1, ed[1][1])}
    runs = {pin: LW.runs_of(ed[pr][0], ed[pr][1], 0, n) for pr, pin in ((0, LW.PICO_BOARD_PIN), (1, LW.SPEAK_BOARD_PIN))}
    frames = [[[int(w[2:4], 16), int(w[0:2], 16), int(w[4:6], 16)] for w in f] for f in dn["frames"]]
    p, det = dance_judge(runs[LW.PICO_BOARD_PIN], runs[LW.SPEAK_BOARD_PIN], sr, dn["tables"], frames,
                         dn["spec"]["bits"])
    rp = os.path.join(dd, "dance_run.json")
    rec = json.load(open(rp, encoding="utf-8")) if os.path.exists(rp) else {}
    if "capture" in rec:                              # earlier verdicts stay in the record's history
        rec.setdefault("capture_history", []).append(rec["capture"])
    rec["capture"] = dict(file=LW.rel(cap), sha256=LW.file_sha(cap), samplerate_hz=sr, problems=p, **det,
                          crosstalk=xtalk,
                          verdict="PASS" if not p else "FAIL", judge=CJ.judge_identity(
                              CJ.JUDGE_FILES + ("fpga/host/dance_ws2812.py", "fpga/host/loop_ws2812.py")))
    rec["dance_verdict"] = "PASS" if (not p and rec.get("verdict") == "PASS") else "FAIL"
    with open(rp, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rec, fh, indent=2)
        fh.write("\n")
    LW.banner("DANCE CAPTURE: %s" % ("PASS" if not p else "FAIL"), str(det))
    for x in p:
        print("  *** " + x)
    print("  record: %s (dance_verdict %s)" % (LW.rel(rp), rec["dance_verdict"]))
    return 0 if not p else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build")
    b.add_argument("loop")
    b.add_argument("--gap-ms", type=float, default=DANCE_GAP_MS)
    s = sub.add_parser("sim")
    s.add_argument("dance")
    r = sub.add_parser("run")
    r.add_argument("port")
    r.add_argument("dance")
    r.add_argument("--prog-log", required=True)
    r.add_argument("--build-log")
    r.add_argument("--seconds", type=float, default=20.0)
    r.add_argument("--record", help="the run record (default: <dance>/dance_run.json, the proof record; a demo run names its own)")
    sub.add_parser("selftest")
    c = sub.add_parser("capture")
    c.add_argument("dance")
    c.add_argument("capture")
    a = ap.parse_args()
    return {"build": cmd_build, "sim": cmd_sim, "run": cmd_run, "capture": cmd_capture,
            "selftest": cmd_selftest}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
