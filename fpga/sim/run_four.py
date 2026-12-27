"""run_four -- four.py's program through the switchboard's own RTL, with a flash and an I2C memory on its pins (12-27).

  python fpga/sim/run_four.py pops 0 | 700    when each lane takes its bytes, at a pull-up's rise in ns == four.POPS / SLOW
  python fpga/sim/run_four.py good | slow [seed]   three frames, judged on the pads by four_judge and on the PC's bytes
  python fpga/sim/run_four.py good 1 1        two frames with the real image (20 ms): about ten minutes
  python fpga/sim/run_four.py noflash | nomemory | deafservo | nowait   the must-fires
  python fpga/sim/run_four.py wires <that run's four.bin> [MHz] the capture judge on it, as an analyser would have stored it
The other runs use four.QUICK: the same words with the idle waits shortened.
"""
from __future__ import annotations

import os
import random
import re
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _d in (HERE, os.path.join(ROOT, "fpga", "host"), os.path.join(ROOT, "test")):
    sys.path.insert(0, _d)
import numpy as np                               # noqa: E402
import bench_feed as BF                          # noqa: E402
import four as F                                 # noqa: E402
import four_judge as J                           # noqa: E402
import pe_isa as I                               # noqa: E402
import run_bench_core as RC                      # noqa: E402
import t0_common as T                            # noqa: E402

RISE = 700                                       # ns: a slow pull-up (10k on a breadboard: 617 ns, run_bench_core)


class Sim:
    def __init__(self):
        self.tmp = tempfile.mkdtemp(prefix="pe_four_")
        self.core = RC.build(self.tmp, 0)

    def run(self, img, entries, cyc, extra=(), dump=None):
        d = dict(table=F.TBYTES, ncyc=cyc, bench_plus=["+PEER=31", "+PULLUP=28"])
        h = T.write(F.GEN, self.tmp, F.NAME, bytes(I.full_store(img)))
        t0 = time.time()
        r = RC.sim(self.core, h, RC.run_args(d, BF.write_hex(os.path.join(self.tmp, "four.hex"), entries), len(entries),
                   list(extra) + (["+DUMP=" + dump] if dump else [])), RC.est_cycles(cyc, 1))
        r["seconds"] = time.time() - t0
        return r


def record(sim, rise, frames=2, **kw):
    """every queue kept full (a byte a queue every 70 cycles), every pop logged -> [{queue: [pop, from the frame's
    first SPI pop]}, ...], [the frames' first SPI pops]"""
    ent = [(3 + 14 * k, q, 0x9F if q == 0 else 0x52, 0) for k, q in enumerate((0, 1, 2))] + [(70, 0, 0, 1)]
    kw = kw or F.QUICK
    period = kw["period"]
    r = sim.run(F.image(**kw), ent, frames * period - 60000, ["+POPLOG=1", "+LOOP=1"] + (["+RISENS=%d" % rise] if rise else []))
    pops = {}
    for q, t in re.findall(r"^POP (\d) (\d+)$", r["out"], re.M):
        pops.setdefault(int(q), []).append(int(t))
    print("  %.0f s, end %s, pops %s, fails %s" % (r["seconds"], r["end"], {q: len(v) for q, v in pops.items()}, sorted(set(r["fails"]))))
    n = {0: 2, 1: 15, 2: 15}
    base = pops[0][::2]
    return [{q: [t - base[k] for t in pops[q][k * n[q]:(k + 1) * n[q]]] for q in n} for k in range(frames)], base


def pops(rise):
    s = Sim()
    fr, base = record(s, rise)
    print(rise, base)
    for f in fr:
        print("   ", f)


def frames(seed, n, cmds=None):
    r = random.Random(seed)
    c = cmds or [r.choice("RL") for _ in range(n)]
    return [(bytes(r.randrange(256) for _ in range(3)), ord(x)) for x in c]


#: name -> (what is wrong, the image's change, extra simulator arguments, what the judge must find; None = pass)
CASES = {
    "good": ("nothing", {}, [], None),
    "slow": ("a slow pull-up, 700 ns", {}, ["+RISENS=%d" % RISE], None),
    "noflash": ("no flash on the board", {}, ["+NOFLASH=1"], "0 servo pulses"),
    "nomemory": ("no memory at its address", {}, ["+I2CA=51"], "pulse stays short"),
    "deafservo": ("the I2C lane looks for another letter", dict(cmp_byte=ord("X")), [], "the pulse is 60000.0 cycles, want 108000"),
    "nowait": ("the serial lane does not wait", dict(uart_waits=False), [], "serial"),
}


def case(name, seed=1, full=0):
    """one case, three frames (R, L, R: the pulses short, long, short), or two with the real 20 ms"""
    say, change, extra, want = CASES[name]
    s, kw = Sim(), {} if full else F.QUICK
    period = kw.get("period", F.PERIOD)
    sent = frames(seed, 3, "RLR"[:2 if full else 3])
    img = F.image(**kw, **change)
    pr = F.problems(img)
    ent, least = F.feed(sent, period)
    dump = os.path.join(s.tmp, "four.bin")
    r = s.run(img, ent, ent[-1][0], extra, dump)
    w = J.wires(np.fromfile(dump, np.uint8))
    p, rows = J.judge(w, 60e6, sent, period)
    b = RC.bench_problems(r)
    n = len(sent)
    pc = J.pc_bytes(bytes(r["pcrx"]), sent)
    print("  %s (%s): %.0f s, a byte always at least %d cycles from too early or too late" % (name, say, r["seconds"], least))
    for x in rows:
        print("    %s" % x)
    if want is None:
        bad = pr + p + b + pc
    elif name == "noflash":                      # everything downstream of the flash must stay silent
        bad = [] if (not len(w[7].e) and not len(w[6].fall) and not len(w[5].e) and len(J.spi(w)) == 1) else ["something ran: %s" % p]
    elif name == "nomemory":                     # the PC asks for a long pulse; the memory never says so
        f = w[7].fall
        wd = [int(y - x) for x, y in zip(w[7].rise, f)]
        bad = [] if len(wd) == n and set(wd) == {F.SHORT} and pc else ["pulses %s" % wd]
    elif name == "nowait":                       # no lane waits for the go: the compiler refuses it, and the wires show it
        bad = [] if any("flag 2" in x for x in pr) and p else ["not caught: %s %s" % (pr, p)]
    else:
        bad = [] if any(want in x for x in p) else ["not caught: %s" % p]
    if want:
        print("    seen: %s" % "; ".join((pr + p + pc)[:3])[:300])
    print("FOUR %s: %s" % (name, "FAILED " + "; ".join(bad)[:600] if bad else "PASSED" if want is None else "CAUGHT, as it must be"))
    return bool(bad)


def wires(dump, mhz=50, seed=3):
    """the real-length run's pads as an analyser at `mhz` MHz would store them, with ringing and the pads off before and
    after: four_run's own judge must pass it, and must refuse it with one thing wrong"""
    import four_run as R
    hz = int(mhz)
    x = np.fromfile(dump, np.uint8)
    sent, r = frames(int(seed), 2, "RL"), np.random.default_rng(1)
    off = np.full(300_000, 1 << 3 | 1 << 5, np.uint8)      # the pads off: only the two I2C lines have a pull-up
    y = np.concatenate([off, x[(np.arange(len(x) * hz // 60) * 60) // hz], off])
    ed = {}
    for b in range(8):
        v = y >> b & 1
        e = np.nonzero(np.diff(v))[0] + 1
        e = np.maximum.accumulate(e + r.integers(0, 2, len(e)))
        k = [t for t, u in zip(e[:-1], e[1:]) if u - t > hz // 4][::7] if hz >= 50 else []     # a spike of one sample after some edges
        ed[b] = (np.sort(np.concatenate([e, np.array(k, int) + 4, np.array(k, int) + 5])), int(v[0]))
    p, rows, dropped = R.judge(hz * 1e6, ed, sent)
    bad = list(p)
    print("  as sent: %s, %d spikes dropped" % (p or "right", dropped))
    for q in rows:
        print("    %s" % q)
    d0, d1 = sent
    for say, s2, e2 in (("another byte sent", [(bytes([d0[0][0] ^ 1]) + d0[0][1:], d0[1]), d1], ed),
                        ("another letter sent", [(d0[0], F.LEFT), d1], ed),
                        ("the clock line not connected", sent, {**ed, 5: (np.zeros(0, int), 1)}),
                        ("flash data and select swapped", sent, {**ed, 2: ed[4], 4: ed[2]}),
                        ("no servo line", sent, {**ed, 7: (np.zeros(0, int), 0)})):
        q = R.judge(hz * 1e6, e2, s2)[0]
        print("  %s: %s" % (say, "refused: " + q[0][:110] if q else "*** NOT refused"))
        bad += [] if q else [say]
    print("FOUR wires: %s" % ("FAILED " + str(bad) if bad else "PASSED"))
    return bool(bad)


if __name__ == "__main__":
    a = sys.argv[1:]
    sys.exit(pops(int(a[1])) if a[0] == "pops" else wires(*a[1:]) if a[0] == "wires" else case(a[0], *map(int, a[1:])))
