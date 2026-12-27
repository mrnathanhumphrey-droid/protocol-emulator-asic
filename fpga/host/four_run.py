"""four_run -- FOUR PROTOCOLS AT ONCE ON THE BENCH (12-27; on the bench 12-27, PASS: records/four_2026-12-27_NOTES.md). The program and who decides what: four.py.

  python fpga/host/four_run.py run [--n 10] --prog-log <log>     n runs of 13 frames (0.26 s each), fresh random bytes every
        frame, a random letter every frame. The PC checks what it got back: the flash's identity and the memory's bytes
  python fpga/host/four_run.py show [--seconds 20] ...           the same, one letter a run, R and L in turn: the servo swings
  python fpga/host/four_run.py capture ...                       one run, for the analyser on all eight lines
  python fpga/host/four_run.py judge <capture.dsl> <record>      that capture against the bytes that were sent (four_judge)
  python fpga/host/four_run.py fault --want noflash | nomemory   one run with a wire pulled: it must fail the right way

The PC's bytes say nothing about the servo or the serial line: only a capture judges those.
"""
from __future__ import annotations

import argparse
import contextlib
import io
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import bench as BE                               # noqa: E402
import four as F                                 # noqa: E402
import four_judge as J                           # noqa: E402
import bench_feed as BF                          # noqa: E402

OUT = os.path.join(ROOT, "fpga", "bench", "switchboard", "records")
N = 13                                           # the feeder's clock holds 0.28 s: 13 frames
GLITCH = 50e-9                                   # capture_judge's: the setup's ringing, not a frame's edge


def go(L, sent):
    """one run -> (the bytes the PC got, problems)"""
    import pe_isa as I
    img, (ent, _least) = bytes(I.full_store(F.image())), F.feed(sent)
    feed = BF.wire(ent)
    with contextlib.redirect_stdout(io.StringIO()):
        p = BE.load_route_feed(L, img, F.TBYTES, feed)
    p += BE.check_readback(L.readback(), img, F.TBYTES, feed, False)
    if p:
        raise RuntimeError("; ".join(p))
    L.send("G", BE.frame_g(False))
    if L.read(1) != b"K":
        raise RuntimeError("G refused")
    got = L.drain(first_s=ent[-1][0] / 60e6 + 2.0)
    if len(got) < 2 or got[-2:-1] != b"S":
        return got, ["the run did not end with its status: %r" % got[-8:]]
    return got[:-2], BE.check_readback(L.readback(), img, F.TBYTES, feed, True)


def fault(got, p, want, n):
    """what the PC must see with the flash's or the memory's data wire pulled"""
    if want == "noflash":                        # one read of nothing, then the program stops itself
        return [] if len(got) == 3 and got != bytes(F.FLASH_ID) else ["the PC got %d bytes: %s" % (len(got), got[:12].hex())]
    k = len(got) // n if len(got) % n == 0 else 0
    if k != 6 + 11 + F.NDATA:
        return ["the PC got %d bytes" % len(got)]
    q = [] if not p else list(p)
    for i in range(n):
        g = got[k * i:k * i + k]
        if g[:6] != bytes(F.FLASH_ID) * 2 or not all(x & 1 for x in g[6:17]) or g[17:] != b"\xff" * F.NDATA:
            q.append("frame %d: %s" % (i, g.hex()))
    return q


def crop(hz, ed, sent):
    """an analyser's edges -> the run alone, as four_judge reads it. The pads are off before and after it"""
    import capture_judge as CJ
    k, dropped, wires = hz / 60e6, 0, []
    e = {}
    for b in range(8):
        e[b], d = CJ.deglitch(ed[b][0], GLITCH * hz)
        dropped += d
    sv = J.Wire(e[7], ed[7][1])
    if not len(sv.rise):
        return None, dropped
    lead = 4060 + F.FIRST - 120                  # from just after the chip starts to the first pulse
    a = int(sv.rise[0] - lead * k)
    b_ = int(sv.rise[0] + (F.feed(sent)[0][-1][0] - 4060 - F.FIRST - 200) * k)
    import numpy as np
    for b in range(8):
        i, j = np.searchsorted(e[b], a, "right"), np.searchsorted(e[b], b_, "right")
        wires.append(J.Wire(e[b][i:j] - a, (ed[b][1] + i) & 1))
    return wires, dropped


def judge(hz, ed, sent):
    w, dropped = crop(hz, ed, sent)
    if w is None:
        return ["no servo pulse in the capture"], [], dropped
    p, rows = J.judge(w, hz, sent)
    return p, rows, dropped


def write(rec):
    os.makedirs(OUT, exist_ok=True)
    p = os.path.join(OUT, "four_%s_%s.json" % (rec["mode"], time.strftime("%Y-%m-%d_%H%M%S")))
    with open(p, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rec, fh, indent=1)
        fh.write("\n")
    print("  record: %s" % os.path.relpath(p, ROOT).replace("\\", "/"))


def letters(sent):
    return "".join(chr(c) for _d, c in sent)


def cmd_board(a, prov):
    L, runs, bad, t0, k = BE.Link(a.board), [], [], time.time(), 0
    try:
        while (time.time() - t0 < a.seconds) if a.mode == "show" else k < (a.n if a.mode == "run" else 1):
            if a.mode == "show":
                sent = [(d, F.RIGHT if k & 1 else F.LEFT) for d, _c in F.new_frames(N)]
            else:
                sent = F.new_frames(N, half=1) if a.mode == "fault" else [
                    (d, (F.LEFT, F.RIGHT)[x & 1]) for (d, _c), x in zip(F.new_frames(N), os.urandom(N))]
            got, p = go(L, sent)
            p = fault(got, p, a.want, N) if a.mode == "fault" else p + J.pc_bytes(got, sent)
            bad += ["run %d: %s" % (k, x) for x in p]
            runs.append(dict(sent=[[d.hex(), chr(c)] for d, c in sent], pc=got.hex(), problems=p))
            print("  run %d: %s, %d bytes back: %s" % (k, letters(sent), len(got), "; ".join(p)[:300] or "right"), flush=True)
            k += 1
    finally:
        L.close()
        if k == 0:
            bad.append("no run finished")
        write(dict(mode=a.mode, want=a.want, when=time.strftime("%Y-%m-%dT%H:%M:%S"), provenance=prov, runs=runs, problems=bad))
    print("FOUR %s: %s" % (a.mode, "FAIL: " + "; ".join(bad)[:400] if bad else "PASS, %d run%s, %d frames%s" % (
        k, "s" * (k != 1), k * N, "" if a.mode == "fault" else ". The servo and the serial line: only a capture judges them")))
    return bool(bad)


def cmd_judge(a, prov):
    import hashlib
    import capture_judge as CJ
    with open(a.record, encoding="utf-8") as fh:
        rec = json.load(fh)
    sent = [(bytes.fromhex(d), ord(c)) for d, c in rec["runs"][0]["sent"]]
    hz, ed, _n = CJ.read_dsl(a.capture, range(8))
    p, rows, dropped = judge(hz, ed, sent)
    for r in rows:
        print("  %s" % r)
    with open(a.capture, "rb") as fh:
        sha = hashlib.sha256(fh.read()).hexdigest()
    write(dict(mode="wires", when=time.strftime("%Y-%m-%dT%H:%M:%S"), provenance=prov, record=os.path.basename(a.record),
               capture_sha256=sha, samples_a_second=hz, glitches_dropped=dropped, frames=rows, problems=p))
    print("FOUR wires: %s" % ("FAIL: " + "; ".join(p)[:600] if p else "PASS, %d frames, all four protocols on the pins" % len(rows)))
    return bool(p)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="mode", required=True)
    for c in ("run", "show", "capture", "fault"):
        s = sub.add_parser(c)
        s.add_argument("--prog-log", required=True)
        s.add_argument("--bit", default=BE.DEFAULT_BIT)
        s.add_argument("--board", default="COM9")
        s.add_argument("--n", type=int, default=10)
        s.add_argument("--seconds", type=float, default=20)
        s.add_argument("--want", choices=("noflash", "nomemory"), required=c == "fault")
    s = sub.add_parser("judge")
    s.add_argument("capture")
    s.add_argument("record")
    a = ap.parse_args()
    if a.mode == "judge":
        return cmd_judge(a, dict(bench=BE.provenance()))
    plog, pp = BE.prog_log_check(a.prog_log, a.bit)
    if pp:
        print("*** " + "; ".join(pp))
        return 2
    return cmd_board(a, dict(bench=BE.provenance(), program_log=plog, bitstream_sha256=BE.sha256(a.bit)))


if __name__ == "__main__":
    sys.exit(main())
