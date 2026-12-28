"""run_blind -- the blind test's signals through the chip's RTL (test/tb_pit.v), 12-26.

  python fpga/sim/run_blind.py listen <seed> <kind> <s>[,<s>...] ...   one capture each, results bytes
        0..135 (and the kept capture) compared BYTE FOR BYTE with fpga/host/blind.golden on the RTL's own edges
  python fpga/sim/run_blind.py trial <seed> [<kind>]                   the whole identify + score on the RTL
  python fpga/sim/run_blind.py play <seed> <kind> ...                  identify (the model), then the PLAYBACK
        program on the RTL (test/tb_rt.v), judged on its pins against the answer
  python fpga/sim/run_blind.py sweep <first seed> <n> [<kind>,...]     identify + score on the chip's MODEL, n
        signals of each kind (no simulator; about 0.3 s a signal)
  python fpga/sim/run_blind.py broken [<n>]                            SPI with a lost clock edge, an unrelated
        select or random data at the edge reader: any claim is a failure

Verilator, one core (PE_BLIND_CORE pins the WSL side)."""
from __future__ import annotations

import os
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _d in ("test", "model", os.path.join("fpga", "host"), os.path.join("fpga", "bench", "pico")):
    sys.path.insert(0, os.path.join(ROOT, _d))
os.environ.setdefault("PE_SIM", "verilator")
import run_pit_capture as RP                     # noqa: E402
import run_pit_clk as RC                         # noqa: E402
import pe_isa as I                               # noqa: E402
import blind as H                                # noqa: E402
import blind_src as B                            # noqa: E402

RP.VL_FLAGS = [x if x != "16" else "1" for x in RP.VL_FLAGS]     # the build on one core too
if os.environ.get("PE_BLIND_CORE") and RP.WSL:
    RP.WSL = list(RP.WSL) + ["taskset", "-c", os.environ["PE_BLIND_CORE"]]
#: how long the wire keeps moving after the first capture ends: the analysis before a clocked bus's second
#: capture, then that capture
AFTER = 2_600_000


class Rtl(H.Model):
    """sniff(mask, s) on the RTL: the Model's waveform, played into tb_pit"""

    def __init__(self, segs, seed=1, tmp=None):
        H.Model.__init__(self, segs, seed)
        self.tmp = tmp or tempfile.mkdtemp(prefix="pe_blind_")
        self.vtb = os.path.join(self.tmp, "tb_pit.vtb")
        self.k, self.bad, self.cyc = 0, [], 0
        RP.build(self.vtb)

    def sniff(self, mask, s):
        mk, n = mask or 0xFF, 1 << H.BUDGET_B
        log, lv0 = self.edges(n + AFTER, limit=60000)
        mlog = [(t, m & mk) for t, m in log if m & mk]
        g = H.golden(mlog, (lv0 | 0xF8) & mk, s, n, lambda: (mlog, (lv0 | 0xF8) & mk))
        _raw, nr, _o, why = H.PG.encode(mlog, n, n, s)
        end = n if why == "budget" else mlog[min(nr + 2, len(mlog) - 1)][0]
        end += AFTER if g[3] else 2000
        stim, lv = [(-1, lv0 | 0xF8)], lv0 | 0xF8
        for t, m in log:
            if t > end:
                break
            lv ^= m
            stim.append((t, lv))
        self.k += 1
        lg, mem, _pre, l0, st, arm = RC.sim(self.vtb, self.tmp, "b%d" % self.k,
                                            RP.sniff_image(mask, H.BUDGET_B, s), stim, 1 << 24)
        pc = int((st or {}).get("pc", 0))
        self.cyc += pc
        got = bytes(mem.get(i, 0) & 0xFF for i in range(I.STORE_BYTES))
        tag = "mask %02x s %d" % (mask, s)
        if (st or {}).get("s12done") != "1":
            self.bad.append("%s: the analysis never finished (cycle %d)" % (tag, pc))
            return got

        def second():
            lv2, l2 = l0, []
            for t, m in lg:
                if t <= arm:
                    lv2 ^= m
                else:
                    l2.append((t - arm, m))
            return l2, lv2
        want = H.golden(lg, l0, s, n, second)
        look = [i for i in range(136) if i not in (0, 1, 30, 31)]
        if arm is None and not want[120] & 8:    # no stage 3 decode: the capture is still there
            look += list(range(136, 512))
        d = [i for i in look if got[i] != want[i]]
        if d:
            self.bad.append("%s: %d bytes differ from the model, first at %d (RTL %02x, model %02x); records RTL %s"
                            % (tag, len(d), d[0], got[d[0]], want[d[0]], got[40:70].hex()))
        return got


def play(pairs):
    import blind_play as P
    tmp, n = tempfile.mkdtemp(prefix="pe_blindp_"), dict(PASS=0, FAIL=0, NONE=0)
    vtb = os.path.join(tmp, "tb_rt.vtb")
    P.RT.build(vtb)
    for i, (seed, kind) in enumerate(pairs):
        t1 = time.time()
        segs, ans = B.trial(seed, kind)
        cl = H.identify(H.Model(segs, seed).sniff)
        sc = H.score(cl, ans)
        try:
            q = P.program(cl, seed)
        except P.NoProgram as e:
            n["NONE"] += 1
            print("  %-8s seed %d: no program (%s); claim %s" % (kind, seed, e, sc["missing"] or sc["wrong"] or cl["kind"]))
            continue
        # the second chip only records: a budget of 2^20 cycles and prescale 0 (tb_rt logs every edge)
        _m, st, h = P.RT.sim(vtb, tmp, "p%d" % i, RP.sniff_image(0, 20, 0), q["img"], q["feed"], q["route"],
                             1 << 20, q["warm"], q["ack"])
        bad, what = P.judge(h["log"], h["lv0"], ans, cl)
        if h["loadbad"]:
            bad.append("the image did not load")
        if h["full"] != "0" or int(h["underrun"], 2):
            bad.append("queue full %s underrun %s" % (h["full"], h["underrun"]))
        n["FAIL" if bad else "PASS"] += 1
        print("  %-8s seed %d: %s  %s  %.1fs" % (kind, seed, "PASS" if not bad else "*** FAIL " + "; ".join(bad),
                                                what, time.time() - t1), flush=True)
    print("BLIND-PLAY: %s  %s" % ("FAILED" if n["FAIL"] else "PASSED", n))
    return 1 if n["FAIL"] else 0


def sweep(a, n, kinds):
    rc = 0
    for k in kinds:
        t1, c, bad = time.time(), dict(right=0, partial=0, miss=0, wrong=0), []
        for seed in range(a, a + n):
            segs, ans = B.trial(seed, k)
            sc = H.score(H.identify(H.Model(segs, seed).sniff), ans)
            r = "wrong" if sc["wrong"] else "miss" if not sc["kind_ok"] else "partial" if sc["missing"] else "right"
            c[r] += 1
            if r != "right":
                bad.append((seed, sc["wrong"] or sc["missing"]))
        rc |= bool(c["wrong"])
        print("  %-8s %s  %.0fs %s" % (k, c, time.time() - t1, bad[:8] or ""), flush=True)
    print("BLIND-SWEEP: %s" % ("FAILED (a wrong claim)" if rc else "PASSED (no wrong claim)"))
    return rc


def broken(n):
    """must be refused: `edge_spi` given the right wires of an SPI signal that is not SPI any more"""
    import random

    def lost(segs, ck, d, cs, r):                # one clock edge in every select lost, the next one early
        out, k, was = [], 0, segs[0][0]
        for lv, ln in segs:
            k = 0 if (lv ^ was) >> cs & 1 else k + ((lv ^ was) >> ck & 1)
            was = lv
            out.append((lv ^ (1 << ck if k == 5 and not lv >> cs & 1 else 0), ln))
        return out

    def select(segs, ck, d, cs, r):              # a select of random lengths
        out, v, left = [], 1, 0
        for lv, ln in segs:
            while ln:
                if left <= 0:
                    v, left = 1 - v, r.randint(3000, 20000)
                k = min(ln, left)
                k = ln if k < 6 or 0 < ln - k < 6 else k
                out.append((lv & ~(1 << cs) | v << cs, k))
                ln, left = ln - k, left - k
        return out

    def data(segs, ck, d, cs, r):                # data that changes at random times
        out, v = [], 0
        for lv, ln in segs:
            lv &= ~(1 << d)
            k = r.randint(6, ln - 6) if ln >= 20 and r.random() < 0.4 else 0
            if k:
                out.append((lv | v << d, k))
                v ^= 1
            out.append((lv | v << d, ln - k))
        return out

    def joined(segs):
        out = []
        for lv, ln in segs:
            if out and out[-1][0] == lv:
                out[-1] = (lv, out[-1][1] + ln)
            else:
                out.append((lv, ln))
        return out
    rc = 0
    for f in (lost, select, data):
        got = 0
        for seed in range(8000, 8000 + n):
            segs, ans = B.trial(seed, "spi")
            ck, d, cs = ans["wires"]
            m = H.Model(joined(f(segs, ck, d, cs, random.Random(seed))), seed)
            got += H.edge_spi(H.Listen(m.sniff), d, ck, cs) is not None
        rc |= bool(got)
        print("  %-7s %d of %d claimed" % (f.__name__, got, n), flush=True)
    print("BLIND-BROKEN: %s" % ("FAILED" if rc else "PASSED (all refused)"))
    return rc


def main(a):
    t0 = time.time()
    if a[0] == "sweep":
        return sweep(int(a[1]), int(a[2]), a[3].split(",") if len(a) > 3 else B.KINDS)
    if a[0] == "broken":
        return broken(int(a[1]) if len(a) > 1 else 15)
    if a[0] == "play":
        return play([(int(a[i]), a[i + 1]) for i in range(1, len(a), 2)])
    if a[0] == "listen":
        rc = 0
        for i in range(1, len(a), 3):
            seed, kind = int(a[i]), a[i + 1]
            segs, _ans = B.trial(seed, kind)
            r = Rtl(segs, seed)
            for s in a[i + 2].split(","):
                t1, nb = time.time(), len(r.bad)
                st = r.sniff(0, int(s))
                print("  %-8s seed %d s %s: %s  vote %s  %.1fs" % (
                    kind, seed, s, "== model" if len(r.bad) == nb else "*** " + r.bad[-1],
                    H.vote(H.E.claims(st, H.HZ)), time.time() - t1), flush=True)
            rc |= bool(r.bad)
        print("BLIND-LISTEN: %s  %.0fs" % ("FAILED" if rc else "PASSED", time.time() - t0))
        return rc
    seed, kind = int(a[1]), a[2] if len(a) > 2 else None
    segs, ans = B.trial(seed, kind)
    r = Rtl(segs, seed)
    cl = H.identify(r.sniff)
    sc = H.score(cl, ans)
    print("  claim:  %s" % {k: v for k, v in cl.items() if k != "frames"})
    print("  answer: %s" % {k: v for k, v in ans.items() if k != "data"})
    print("  score:  %s; RTL against the model: %s; %d runs, %.1f M cycles, %.0fs" % (
        sc, r.bad or "every byte", r.k, r.cyc / 1e6, time.time() - t0))
    ok = sc["kind_ok"] and not sc["wrong"] and not r.bad
    print("BLIND-TRIAL: %s" % ("PASSED" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
