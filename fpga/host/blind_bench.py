"""blind_bench -- THE BLIND TEST ON THE BENCH: the Pico and the board, one script (12-26; NOT YET RUN).

  python fpga/host/blind_bench.py sim <seed> <kind> ...        no hardware: the model listens, the program runs on
        the RTL (test/tb_blind.v) for a whole bench run, the judge reads the three playback lines
  python fpga/host/blind_bench.py glue <seed> <kind>           no hardware, slow: the first 24,000 cycles through the
        switchboard's own simulation (tb_bench_core): its pads against tb_blind's pins, cycle by cycle
  python fpga/host/blind_bench.py selfcheck <seed> <kind>      tb_blind's pushes and edges == tb_t0 + pushlog_mon's
  python fpga/host/blind_bench.py memtest                      the Pico alone, NO PIN TOUCHED: every kind's largest
        signal and the recorder's buffer fit in its memory
  python fpga/host/blind_bench.py check --prog-log <log>       THE FIRST BENCH RUN: one known SPI signal, played,
        named and played back once, with the DSLogic on all six lines
  python fpga/host/blind_bench.py check-judge <record.json> <capture.dsl>    the Pico's timing and its recorder,
        both against the DSLogic. No trial counts before this passes
  python fpga/host/blind_bench.py practice <seed> <kind> ... --prog-log <log>     known signals (never counted)
  python fpga/host/blind_bench.py trial --n <count> --prog-log <log>              BLIND ones

ONE BLIND TRIAL, in this order:
  1 the Pico draws a signal from its hardware random source, plays it, and prints only the sha256 of its answer
  2 the PC runs the chip's SNIFF at each prescale and reads the results back ('B'); blind.identify names the signal
  3 the CLAIM and the playback program built from it are WRITTEN TO THE RECORD, with the time
  4 the Pico stops playing (a stalled pattern: the trial is void, and stays in the record)
  5 the chip plays the program on three OTHER lines; the Pico records them (75 MHz, 8 ms)
  6 the Pico reveals its answer; it must hash to step 1's sha256. Only now: the score and the playback's judge
Every trial started leaves a record, whatever happens.

THE WIRES (all stay in place for every trial; `LISTEN` / `PLAY` below are the board pins):
  the Pico's signal   GP13 / GP14 / GP15 -> 330 ohm -> sniffer DAT0 / DAT1 / DAT2 -> the chip's uio[0..2]
  the chip's playback J11 pin 3 / J11 pin 4 / sniffer CLK -> 330 ohm -> GP16 / GP17 / GP18 (P1, P2, P3)
  P2 and P3 carry I2C (open drain): 1 kohm each to J11 3V3. 1 k, not 4.7 k: every pad has a pull-down as strong
  as 10 k, and 4.7 k against it gives 2.24 V, on the edge of the Pico's 2.0 V input threshold; 1 k gives 3.0 V
  P1 rests low: 1 kohm to GND. An RP2350 input can hold itself at ~2 V against a weak pull-down (its erratum E9)
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _d in (os.path.join(ROOT, "fpga", "sim"), os.path.join(ROOT, "fpga", "bench", "pico"), HERE):
    sys.path.insert(0, _d)
import bench as BE                               # noqa: E402
import blind as H                                # noqa: E402
import blind_play as P                           # noqa: E402
import blind_src as B                            # noqa: E402
os.environ.setdefault("PE_SIM", "verilator")
import run_pit_capture as RP                     # noqa: E402

RP.VL_FLAGS = [x if x != "16" else "1" for x in RP.VL_FLAGS]     # the simulator's build on one core
if os.environ.get("PE_BLIND_CORE") and RP.WSL:
    RP.WSL = list(RP.WSL) + ["taskset", "-c", os.environ["PE_BLIND_CORE"]]

LISTEN = {0: 4, 1: 5, 2: 6}                      # source wire (= the chip's uio) -> board pin: DAT0, DAT1, DAT2
PLAY = (0, 1, 2)                                 # P1, P2, P3 -> board pins J11 B20, J11 A20, sniffer CLK
REST = 0b110                                     # P1 rests low (1 kohm to GND), P2 / P3 high (1 kohm to 3V3)
SNIFF_END = 12_000_000                           # cycles: two whole budgets of 2^22 and the analysis (200 ms)
PLAY_CYC = 500_000                               # 8.3 ms, longer than the Pico's 8 ms record
MAX_PUSH = 1000                                  # the glue's feed holds 1,024 entries
TAIL = 8000                                      # the record's last cycles are not judged: the pads let go there
REC_HZ, REC_LATE = 75e6, 5.5                     # blind_rec.py; its first sample comes 4..7 samples after the edge
CHECK_SEED, CHECK_KIND = 9103, "spi"
OUT = os.path.join(ROOT, "fpga", "bench", "switchboard", "records")


# ---- the playback on the board pins ---------------------------------------------------------------------
def lines_of(cl):
    """-> {source wire: playback line 0..2}. The chip select on P1: its rise at the run's start is the DSLogic's
    trigger; I2C on P2 / P3, the lines with the pull-ups"""
    if cl["kind"] == "spi":
        return {cl["cs"]: 0, cl["clock"]: 1, cl["wire"]: 2}
    if cl["kind"] == "i2c":
        return {cl["clock"]: 1, cl["wire"]: 2}
    return {cl["wire"]: 0}


def record_pushes(img, feed, ncyc, tmp):
    """the program on test/tb_blind.v (Verilator) -> ([(k, tag, byte)], [(m, uo_out, uio lines)], problems)"""
    import pe_isa as I
    import sim_run
    vtb = os.path.join(tmp, "tb_blind.vtb")
    if not os.path.isfile(vtb):
        RP.vl_build(vtb, (), bench="test/tb_blind.v", top="tb_blind")
    ip, fp, op = (os.path.join(tmp, x) for x in ("rt_blind_emu.hex", "blind.feed", "blind.out"))
    I.write_image(ip, img)
    sim_run.scratch_image("run_pit_rt", ip)
    with open(fp, "w", encoding="ascii", newline="\n") as fh:
        fh.write("".join("%02x\n" % b for b in feed))
    cmd = RP.simcmd([vtb, "+IMG=" + ip, "+OUT=" + op, "+FEED=" + fp, "+NCYC=%d" % ncyc], images=[ip])
    r = RP.run([x if not (isinstance(x, str) and x.startswith("+FEED=")) else "+FEED=" + RP.wsl_path(fp) for x in cmd])
    if not os.path.isfile(op):
        raise RuntimeError("tb_blind wrote no log: %s" % (r.stdout + r.stderr)[-400:])
    push, pins, bad = [], [], ["the recording never finished"]
    with open(op, encoding="ascii") as fh:
        for t in (ln.split() for ln in fh):
            if t[0] == "PUSH":
                push.append((int(t[1]), int(t[2]), int(t[3], 16)))
            elif t[0] == "PINS":
                pins.append((int(t[1]), int(t[2], 16), int(t[3], 16)))
            elif t[0] == "DONE":
                bad = [] if t[1:] == ["underrun=00000", "full=0", "loadbad=0"] else ["the recording: " + " ".join(t[1:])]
    os.remove(op)
    return push, pins, bad


def falls_of(pins, n):
    """uio line n's falls in the recording"""
    return [m for (_a, _b, x), (m, _c, y) in zip(pins, pins[1:]) if x >> n & 1 and not y >> n & 1]


def playback(cl, seed, tmp, cyc=None):
    """the claim -> dict(img, table, feed (wire bytes), entries, lines, ncyc): the push schedule is recorded on
    the program's own simulation, then made entries by bench_feed as every switchboard program's"""
    import pe_isa as I
    import bench_feed as BF
    q, lines, cyc = P.program(cl, seed), lines_of(cl), cyc or PLAY_CYC
    feed = q["feed"][:len(q["feed"]) // q["round"] * q["round"]]
    table, scl = [0] * 8, None
    for w, ln in lines.items():
        c = q["route"] >> (8 * w) & 0xFF
        od = c >> 4 == 2
        table[PLAY[ln]] = BF.tbyte(BF.OD if od else BF.PP, c & 0xF if od else 8 + (c & 0xF))
        if od and w == cl["clock"]:
            scl = dict(board_pin=PLAY[ln], chip_pin=c & 0xF)
    pushes, pins, bad = record_pushes(q["img"], feed, cyc, tmp)
    if len(pushes) > MAX_PUSH:                   # a fast one: a shorter run
        cyc = pushes[MAX_PUSH - 1][0]
        pushes = pushes[:MAX_PUSH - 1]
    if scl:                                      # an open-drain clock: the feed follows the clock's own falls
        falls = [x for x in falls_of(pins, scl["chip_pin"]) if x < cyc]
        # a push due after the last recorded fall would be keyed to it with falls still coming: always late
        pushes = [p for p in pushes if p[0] + BF.LAG_I2C < falls[-1]]
        entries, ep = BF.edge_paced(pushes, falls, BF.LAG_I2C, cyc)
        bad += ep
        table = BF.pace_table(table, scl)
    else:
        entries = BF.with_mark(pushes, cyc)
    bad += BF.problems(entries) if not scl else []
    if bad:
        raise P.NoProgram("the feed schedule: " + "; ".join(bad[:2]))
    return dict(img=bytes(I.full_store(q["img"])), table=table, feed=BF.wire(entries), entries=entries,
                lines=lines, ncyc=cyc, pushes=pushes, pins=pins, scl=scl, raw_feed=feed)


def log_of(samples, lines, per, ncyc, late=0.0):
    """samples (a byte each: bit k = line Pk+1) at `per` chip cycles each -> (log, lv0) in SOURCE wires, for
    blind_play.judge. The lines' rest levels stand 20 cycles in front, too short to be read as a gap: at the
    release a push-pull output is high for ~120 cycles, until the program's first word; that blip comes before the
    program's own opening idle and is no frame."""
    import numpy as np
    s = np.asarray(samples, np.uint8)
    pre = 20
    inv = {ln: w for w, ln in lines.items()}

    def m(x):
        return sum((int(x) >> ln & 1) << w for ln, w in inv.items())
    ix = np.nonzero(np.diff(s))[0] + 1
    lv0, lv, log = m(REST), m(REST), []
    for t, v in [(0.0, s[0])] + [((i + late) * per, s[i]) for i in ix.tolist()]:
        if t > ncyc - TAIL:
            break
        v = m(v)
        if v != lv:
            log.append((pre + t, v ^ lv))
            lv = v
    return log, lv0


# ---- the board --------------------------------------------------------------------------------------------
class Board:
    def __init__(self, port):
        self.L, self.stores, self.n = BE.Link(port), [], 0
        self.table, self.said = [0] * 8, b""
        for w, bp in LISTEN.items():
            self.table[bp] = BE.tbyte(BE.MODES["IN"], w)

    def run(self, img, table, feed, seconds):
        p = BE.load_route_feed(self.L, img, table, feed)
        if p:
            raise RuntimeError("; ".join(p))
        rb = self.L.readback()
        p = BE.check_readback(rb, img, table, feed, False)
        if p:
            raise RuntimeError("; ".join(p))
        self.L.send("G", BE.frame_g(False))
        if self.L.read(1) != b"K":
            raise RuntimeError("G refused")
        # a sniff run is silent; a playback program may send the PC bytes of its own before the trailer (I2C: what
        # it read at each acknowledge, on a bus where nobody answers)
        got = self.L.read(2, seconds + 2.0) if table is self.table else self.L.drain(first_s=seconds + 2.0)
        self.said, got = got[:-2], got[-2:]
        if len(got) != 2 or got[:1] != b"S":
            raise RuntimeError("the run did not end with its status: %r" % got)
        return BE.check_readback(self.L.readback(), img, table, feed, True)

    def sniff(self, mask, s):
        import bench_feed as BF
        import contextlib
        import io
        t0 = time.time()
        with contextlib.redirect_stdout(io.StringIO()):
            p = self.run(RP.sniff_image(mask, H.BUDGET_B, s), self.table, BF.wire([(SNIFF_END, 0, 0, 1)]),
                         SNIFF_END / H.HZ)
        if p:
            raise RuntimeError("a sniff run: " + "; ".join(p))
        self.L.send("B", b"B")
        st = BE.parse_store(self.L.read(514, 3.0))
        self.stores.append(dict(mask=mask, s=s, store=st.hex()))
        self.n += 1
        print("  listen %2d: prescale %d%s, %d edges, %.1f s" % (
            self.n, s, "" if not mask else " wires %02x" % mask, (st[28] & 0x3F) << 8 | st[29], time.time() - t0), flush=True)
        return st


# ---- the Pico ----------------------------------------------------------------------------------------------
class Pico:
    """one raw-REPL session, soft-reset first; both files are sent from this checkout, nothing is left on it"""

    def __init__(self, port, rec=True):
        from mpremote.transport_serial import SerialTransport
        self.t = SerialTransport(port, 115200)
        self.t.enter_raw_repl(soft_reset=True)
        for f in ("blind_src.py",) + (("blind_rec.py",) if rec else ()):
            with open(os.path.join(ROOT, "fpga", "bench", "pico", f), encoding="utf-8") as fh:
                # the comments stay on the PC: the source is compiled in the Pico's memory
                self.do("\n".join(x for x in fh.read().split("\n") if not x.lstrip().startswith("#")))
        if rec:
            self.do("rec = Recorder()\nsrc = Source()")

    def do(self, code):
        return self.t.exec(code).decode()

    def say(self, code, want):
        """the answer line that starts with `want`, without it"""
        out = self.do(code)
        for ln in out.splitlines():
            if ln.startswith(want):
                return ln[len(want):].strip()
        raise RuntimeError("the Pico answered %r, want %r" % (out[-200:], want))

    def bulk(self, code):
        """exec whose long output is read in whole blocks. mpremote reads a byte at a time: too slow, and the Pico
        then DROPS output (12-26: 240 KB arrived 0.6 % short, with no error)"""
        self.t.exec_raw_no_follow(code)
        ser, got, t0 = self.t.serial, bytearray(), time.time()
        while got.count(b"\x04") < 2 or not got.endswith(b">"):
            x = ser.read(max(1, ser.in_waiting))
            got += x
            if time.time() - t0 > 20:
                raise RuntimeError("the Pico's record did not arrive (%d bytes)" % len(got))
        ser.write(b"\x01")                       # the raw prompt again: mpremote waits for it before its next command
        out, err = bytes(got).split(b"\x04")[:2]
        if err:
            raise RuntimeError("the Pico: %s" % err.decode()[-200:])
        return out.decode()

    def record(self):
        import numpy as np
        want = self.say("rec.sha()", "REC sha")
        raw = base64.b64decode("".join(self.bulk("rec.dump()").split()))
        if sha(raw) != want:
            raise RuntimeError("the record was damaged on its way from the Pico (%d bytes)" % len(raw))
        w = np.frombuffer(raw, "<u4")
        return np.stack([(w >> (2 + 3 * i) & 7).astype(np.uint8) for i in range(10)], 1).reshape(-1)

    def close(self):
        try:
            self.t.exit_raw_repl()
        finally:
            self.t.close()


# ---- a trial ------------------------------------------------------------------------------------------------
def sha(x):
    return hashlib.sha256(x).hexdigest()


def write(path, rec):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rec, fh, indent=1, default=lambda x: x.item() if hasattr(x, "item") else str(x))
        fh.write("\n")


def one(pico, port, seed, kind, path, tmp, prov, mode, hold=False):
    """-> the record, written to `path` after every step"""
    rec = dict(mode=mode, when=time.strftime("%Y-%m-%dT%H:%M:%S"), provenance=prov, void=None, verdict="STARTED")
    blind = seed is None
    write(path, rec)
    board = Board(port)
    playing = False
    try:
        rec["commitment"] = pico.say("src.start(%s)" % ("" if blind else "%d, %r" % (seed, kind)), "BLIND playing")
        playing = True
        cl = H.identify(board.sniff)
        rec.update(captures=board.stores, claim=cl, claim_when=time.strftime("%Y-%m-%dT%H:%M:%S"))
        print("  CLAIM: %s (%s)%s" % (cl["kind"], cl["why"], ", " + str(cl["protocol"]) if cl.get("protocol") else ""))
        pb = None
        try:
            pb = playback(cl, int(rec["commitment"][:7], 16), tmp)
            rec["playback"] = dict(image=pb["img"].hex(), feed=pb["feed"].hex(), table=pb["table"], ncyc=pb["ncyc"],
                                   lines={str(k): v for k, v in pb["lines"].items()})
        except P.NoProgram as e:
            rec["no_program"] = str(e)
            print("  no playback: %s" % str(e)[:120])
        rec["verdict"] = "CLAIMED"
        write(path, rec)                         # the claim is on disk before the answer is asked for

        def stop():
            if pico.say("src.stop()", "BLIND stopped stall") != "0":
                rec["void"] = "the Pico's pattern stalled"
        if not hold:
            stop()
            playing = False
        samples = None
        if pb:
            rest = int(pico.say("rec.arm()", "REC armed"))
            if rest != REST:
                raise RuntimeError("the playback lines rest at %s (P3 P2 P1), want %s: a wire or a pull-up"
                                   % (format(rest, "03b"), format(REST, "03b")))
            rec["play_status"] = board.run(pb["img"], pb["table"], pb["feed"], pb["ncyc"] / H.HZ)
            rec["play_said"] = board.said.hex()             # the program's own bytes to the PC
            rec["recorder"] = pico.say("rec.finish(200)", "REC")
            if rec["recorder"] != "full lost 0":
                raise RuntimeError("the recorder: %s" % rec["recorder"])
            samples = pico.record()
            import numpy as np
            ix = np.nonzero(np.diff(samples))[0] + 1
            rec["record"] = dict(hz=REC_HZ, first=int(samples[0]), edges=[[int(i), int(samples[i])] for i in ix])
        if hold:
            stop()
            playing = False
        text = pico.say("src.reveal()", "BLIND answer")
        ans = json.loads(text.split(" ", 1)[1])
        rec.update(answer=ans, answer_text=text, answer_matches_commitment=sha(text.encode()) == rec["commitment"])
        judge_record(rec, samples, pb, cl, ans)
    except Exception as e:                       # noqa: BLE001 -- the record keeps it; the caller stops
        rec.update(verdict="VOID", void="%s: %s" % (type(e).__name__, e))
        raise
    finally:
        board.L.close()
        if playing:
            try:
                pico.do("src.stop()")
            except Exception:                    # noqa: BLE001
                pass
        write(path, rec)
    return rec


def judge_record(rec, samples, pb, cl, ans):
    sc = H.score(cl, ans)
    rec["score"] = sc
    bad = []
    if not rec["answer_matches_commitment"]:
        bad.append("the answer is not the one committed to")
    if pb:
        log, lv0 = log_of(samples, pb["lines"], H.HZ / REC_HZ, pb["ncyc"], REC_LATE)
        jp, what = (["the wrong kind: not judged"], "") if not sc["kind_ok"] else P.judge(log, lv0, ans, cl)
        rec["play_judge"] = dict(problems=jp + rec["play_status"], seen=what)
        bad += rec["play_judge"]["problems"]
    named = sc["kind_ok"] and not sc["wrong"]
    if rec["void"]:
        v = "VOID"
    elif ans["kind"] in B.DECOYS:
        v = "DECOY REFUSED" if named else "FAIL"
    elif sc["wrong"] or bad:
        v = "FAIL"
    elif not named:
        v = "NOT NAMED"
    else:
        v = "NAMED AND PLAYED BACK" if pb else "NAMED, NO PLAYBACK"
    rec["verdict"] = v
    print("  ANSWER: %s   score %s" % (ans["kind"], sc))
    if pb:
        print("  PLAYBACK: %s %s" % ("PASS" if not rec["play_judge"]["problems"] else rec["play_judge"]["problems"][:3],
                                     rec["play_judge"]["seen"]))
    print("  %s" % v, flush=True)


def cmd_bench(a, mode):
    prov = BE.provenance()
    plog, pp = BE.prog_log_check(a.prog_log, a.bit)
    if pp:
        print("*** " + "; ".join(pp))
        return 2
    if mode == "blind" and prov["uncommitted"]:
        print("*** blind trials run from committed files only: %s" % prov["uncommitted"][:3])
        return 2
    prov = dict(bench=prov, program_log=plog, bitstream_sha256=BE.sha256(a.bit))
    if mode == "blind":
        runs = [(None, None)] * a.n
    elif mode == "check":
        runs = [(CHECK_SEED, CHECK_KIND)]
    else:
        runs = [(int(a.pairs[i]), a.pairs[i + 1]) for i in range(0, len(a.pairs), 2)]
    d = os.path.join(OUT, "blind_%s_%s" % (mode, time.strftime("%Y-%m-%d_%H%M%S")))
    pico, tally, rc = Pico(a.pico), {}, 0
    try:
        with tempfile.TemporaryDirectory(prefix="pe_blind_bench_") as tmp:
            for i, (seed, kind) in enumerate(runs):
                print("%s %d of %d%s" % (mode.upper(), i + 1, len(runs), "" if seed is None else ": %s seed %d" % (kind, seed)))
                r = one(pico, a.board, seed, kind, os.path.join(d, "%s_%02d.json" % (mode, i + 1)), tmp, prov, mode,
                        hold=mode == "check")
                tally[r["verdict"]] = tally.get(r["verdict"], 0) + 1
                rc |= r["verdict"] in ("FAIL", "VOID")
    finally:
        pico.close()
        print("BLIND-BENCH %s: %s\n  records: %s" % (mode, tally, os.path.relpath(d, ROOT).replace("\\", "/")))
    return rc


# ---- the first bench run's judge: the Pico against the DSLogic --------------------------------------------
def cmd_check_judge(a):
    import numpy as np
    import capture_judge as CJ
    with open(a.record, encoding="utf-8") as fh:
        rec = json.load(fh)
    sr, ed, total = CJ.read_dsl(a.dsl, range(6), max_edges=2_000_000)
    print("  capture: %.0f MHz, %.1f ms; edges on probes 0-5: %s" % (sr / 1e6, total / sr * 1e3, [len(ed[k][0]) for k in range(6)]))
    ns, bad = 1e9 / sr, []
    # 1 the source: each wire's intervals, in the order the pattern makes them, at x + OVERHEAD + e cycles a segment
    segs, _ans = B.trial(CHECK_SEED, CHECK_KIND)
    fits = {}
    for e in range(-3, 5):
        worst = 0.0
        for w in range(3):
            t, pos, last = 0.0, [], segs[-1][0] >> w & 1
            for lv, n in segs:
                if (lv >> w & 1) != last:
                    pos.append(t)
                last = lv >> w & 1
                t += (n + e) / 0.15              # ns: 6.667 a PIO cycle
            got = np.diff(ed[w][0]) * ns
            if len(pos) < 2 or len(got) < 8:
                worst = 1e9
                break
            want = np.diff(np.array(pos + [pos[0] + t]))
            k = min(len(got), len(want))
            tile = np.concatenate([want, want])
            worst = max(worst, min(np.abs(tile[r:r + k] - got[:k]).max() for r in range(len(want))))
        fits[e] = worst
    e = min(fits, key=fits.get)
    print("  the Pico's segments: %+d cycles from nominal fits best, worst interval %.1f ns off (nominal: %.1f ns)"
          % (e, fits[e], fits[0]))
    if e != 0 or fits[0] > 3 * ns:
        bad.append("the Pico's timing: OVERHEAD in blind_src.py is %+d cycle(s) out" % e if e else "the source's intervals are off")
    # 2 the recorder: each playback line's edges against probes 3..5, one straight line (two clocks) through them
    r = rec["record"]
    lv = [r["first"]] + [x[1] for x in r["edges"]]
    first = min((ed[3 + k][0][0] for k in range(3) if len(ed[3 + k][0])), default=0)
    for k in range(3):
        mine = np.array([r["edges"][i][0] for i in range(len(r["edges"])) if (lv[i] ^ lv[i + 1]) >> k & 1]) / REC_HZ * 1e9
        theirs = (ed[3 + k][0] - first) * ns
        # the recorder opens a few samples after the first change of all: match from the end of that
        theirs = theirs[theirs > 200]
        mine = mine[mine > 200 - REC_LATE / REC_HZ * 1e9]
        n = min(len(mine), len(theirs))
        if n < 20:
            bad.append("P%d: %d edges to compare" % (k + 1, n))
            continue
        c = np.polyfit(mine[:n], theirs[:n], 1)
        off = np.abs(np.polyval(c, mine[:n]) - theirs[:n]).max()
        print("  P%d: %d edges, recorder against DSLogic worst %.1f ns, clocks %.0f ppm apart" % (k + 1, n, off, (c[0] - 1) * 1e6))
        if off > 40 or abs(c[0] - 1) > 300e-6:
            bad.append("P%d: the recorder disagrees with the DSLogic by %.0f ns" % (k + 1, off))
    if rec["verdict"] != "NAMED AND PLAYED BACK":
        bad.append("the run itself: %s" % rec["verdict"])
    for x in bad:
        print("  *** " + x)
    print("BLIND-CHECK: %s" % ("FAIL" if bad else "PASS"))
    return 1 if bad else 0


def cmd_memtest(a):
    pico = Pico(a.pico, rec=False)
    try:
        print("  free after the code: %s" % pico.do("import gc; gc.collect(); print(gc.mem_free())").strip())
        pico.do("buf = bytearray(240000)")
        for k in B.KINDS:
            seed = max(range(300), key=lambda s: len(B.trial(s, k)[0]))
            code = ("import json, time\ngc.threshold(60000)\nfor q in range(3):\n    trial(q, %r)\ngc.collect()\n"
                    "t = time.ticks_ms()\nsegs, ans = trial(%d, %r)\ntext = json.dumps(ans)\nn = len(segs)\nx = 0\n"
                    "for i in range(n):\n    x += segs.a[i] - (OVERHEAD << 3)\n"
                    "print(n, x & 0xFFFFFFFF, time.ticks_diff(time.ticks_ms(), t), gc.mem_free())\n"
                    "segs = ans = text = None" % (k, seed, k))
            n, tot, ms, free = (int(x) for x in pico.do(code).split())
            w = B.words(B.trial(seed, k)[0])
            print("  %-8s seed %3d: %4d segments, %4d ms, %6d bytes free, %s" % (
                k, seed, n, ms, free, "== the PC's" if (n, tot) == (len(w), sum(w) & 0xFFFFFFFF) else "*** NOT the PC's"))
    finally:
        pico.close()
    return 0


def lines_at(pb, ncyc):
    """tb_blind's pins as the three playback lines, one byte a cycle"""
    import numpy as np
    out = np.zeros(ncyc, np.uint8)
    pins = pb["pins"]
    for (m, uo, uio), nxt in zip(pins, pins[1:] + [(ncyc, 0, 0)]):
        v = REST
        for ln in range(3):
            t = pb["table"][ln]
            if t >> 4 & 3:
                b = uio >> (t & 7) & 1 if t & 0xF < 8 else uo >> (t & 7) & 1
                v = v & ~(1 << ln) | b << ln
        out[m:nxt[0]] = v
    out[:pins[0][0]] = out[pins[0][0]]
    return out


def cmd_sim(a):
    rc = 0
    with tempfile.TemporaryDirectory(prefix="pe_blind_sim_") as tmp:
        for i in range(0, len(a.pairs), 2):
            t0, seed, kind = time.time(), int(a.pairs[i]), a.pairs[i + 1]
            segs, ans = B.trial(seed, kind)
            cl = H.identify(H.Model(segs, seed).sniff)
            try:
                pb = playback(cl, seed, tmp)
            except P.NoProgram as e:
                print("  %-8s seed %d: no program (%s)" % (kind, seed, str(e)[:100]))
                rc |= kind not in B.DECOYS and H.score(cl, ans)["missing"] == []
                continue
            log, lv0 = log_of(lines_at(pb, pb["ncyc"]), pb["lines"], 1.0, pb["ncyc"])
            bad, what = P.judge(log, lv0, ans, cl)
            rc |= bool(bad)
            print("  %-8s seed %d: %s  %s, %d pushes, %.1f ms, %.1fs" % (
                kind, seed, "PASS" if not bad else "*** " + "; ".join(bad)[:300], what, len(pb["entries"]) - 1,
                pb["ncyc"] / H.HZ * 1e3, time.time() - t0), flush=True)
    print("BLIND-BENCH-SIM: %s" % ("FAILED" if rc else "PASSED"))
    return rc


def cmd_slow(a):
    """`glue` / `selfcheck`: one signal against the older, slower simulations"""
    import numpy as np
    import bench_feed as BF
    import run_bench_core as RB
    segs, ans = B.trial(a.seed, a.kind)
    cl, cyc = H.identify(H.Model(segs, a.seed).sniff), 24000 if a.cmd == "glue" else 60000
    with tempfile.TemporaryDirectory(prefix="pe_blind_slow_") as tmp:
        pb = playback(cl, a.seed, tmp, cyc)
        ip = os.path.join(tmp, "rt_blind_emu.hex")
        if a.cmd == "selfcheck":
            v = os.path.join(tmp, "t0.vvp")
            BF.build_logger(v)
            feed = pb["raw_feed"][:256]          # tb_t0 repeats at most 256 bytes
            push, pins, _b = record_pushes(pb["img"], feed, cyc, tmp)
            plus = ["+PEER=8", "+FN=%d" % len(feed), "+FEEDHEX=%s" % BF._hexfeed(tmp, "blind_feed.hex", feed)]
            old, out, _rx = BF.record(v, ip, cyc, plus + (["+EDGEPIN=%d" % pb["scl"]["chip_pin"]] if pb["scl"] else []))
            n = min(len(old), len(push))
            ok = n > 20 and abs(len(old) - len(push)) <= 1 and old[:n] == push[:n]
            print("  pushes: %d and %d, %s" % (len(old), len(push), "equal" if ok else "*** DIFFER"))
            if pb["scl"]:
                f, g = [x for x in BF.edges_of(out, 0) if x < cyc - 4], [x for x in falls_of(pins, pb["scl"]["chip_pin"]) if x < cyc - 4]
                ok = ok and f == g and len(f) > 20
                print("  clock falls: %d and %d, %s" % (len(f), len(g), "equal" if f == g else "*** DIFFER"))
        else:
            core = RB.build(tmp, 0)
            plus = ["+PULLUP=06"] + (["+RISENS=100"] if pb["scl"] else [])
            d = dict(img=ip, table=pb["table"], ncyc=pb["ncyc"], bench_plus=plus)
            fh, dump = BF.write_hex(os.path.join(tmp, "f.hex"), pb["entries"]), os.path.join(tmp, "pads.bin")
            r = RB.sim(core, ip, RB.run_args(d, fh, len(pb["entries"]), ["+DUMP=%s" % dump]), RB.est_cycles(cyc, 1))
            bad = RB.bench_problems(r)
            print("  %s" % (r["status"] or r["out"][-300:]))
            got = np.fromfile(dump, np.uint8) & 7
            want = lines_at(pb, pb["ncyc"])
            if pb["scl"]:                        # the pull-up's rise moves the clock: the bytes, not the cycles
                lg, l0 = log_of(got, pb["lines"], 1.0, len(got) + TAIL)
                jp, what = P.judge(lg, l0, ans, cl)
                ok = not [x for x in jp if "whole frames" not in x]
                print("  the pads: %s %s" % (what, jp))
            else:
                off = min(range(-3, 4), key=lambda o: (np.roll(want, o)[50:-50] != got[50:-50]).sum())
                nd = int((np.roll(want, off)[50:-50] != got[50:-50]).sum())
                ok = nd == 0 and (np.diff(got[50:-50]) != 0).sum() > 20
                print("  the pads: %d cycles, %d changes, %d differ from tb_blind (shift %d)" % (
                    len(got), (np.diff(got) != 0).sum(), nd, off))
            for x in bad:
                print("  *** " + x)
            ok = ok and not bad
    print("BLIND-%s %s %d: %s" % (a.cmd.upper(), a.kind, a.seed, "PASS" if ok else "FAIL"))
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for c in ("check", "practice", "trial"):
        s = sub.add_parser(c)
        if c == "practice":
            s.add_argument("pairs", nargs="+")
        if c == "trial":
            s.add_argument("--n", type=int, required=True)
        s.add_argument("--prog-log", required=True)
        s.add_argument("--bit", default=BE.DEFAULT_BIT)
        s.add_argument("--board", default="COM9")
        s.add_argument("--pico", default="COM4")
    s = sub.add_parser("check-judge")
    s.add_argument("record")
    s.add_argument("dsl")
    sub.add_parser("sim").add_argument("pairs", nargs="+")
    for c in ("glue", "selfcheck"):
        s = sub.add_parser(c)
        s.add_argument("seed", type=int)
        s.add_argument("kind")
    sub.add_parser("memtest").add_argument("--pico", default="COM4")
    a = ap.parse_args()
    if a.cmd in ("check", "practice", "trial"):
        return cmd_bench(a, "blind" if a.cmd == "trial" else a.cmd)
    return {"sim": cmd_sim, "memtest": cmd_memtest, "check-judge": cmd_check_judge, "glue": cmd_slow,
            "selfcheck": cmd_slow}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
