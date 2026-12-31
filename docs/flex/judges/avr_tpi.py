"""avr_tpi -- the judge of the ATtiny10 task: the three signature bytes, read over TPI.

    python avr_tpi.py <bench record.json> <capture.dsl>

Probes, on the board's side of the level shifter: 0 TPICLK, 1 TPIDATA, 2 RESET. Source: tpi_attiny10.pdf chapter 15 (the interface, its
frames and instructions), table 16-7 and 16-8 (the signature), figure 5-1 (where it stands in the data space), 17.5 and 17.8 (times).
"""
from __future__ import annotations

import sys

import numpy as np

import common as C

SIG_AT, SIG = 0x3FC0, bytes((0x1E, 0x90, 0x03))
GUARD = (128, 64, 32, 16, 8, 4, 2, 0)           # idle bits by TPIPCR's GT2:0; two more always follow
LATE = 8                                        # idle bits beyond guard + 2 that are still taken as the part's answer (with a note)
KEY = bytes.fromhex("1289AB45CDD888FF")


class Stream:
    """TPIDATA, one bit for each rising edge of TPICLK. `where`: the point of the clock period at which the wire is looked at"""

    def __init__(self, cap, where):
        clk, dat = cap.lines[0], cap.lines[1]
        self.t = t = clk.rises()
        fall = clk.falls()
        k = np.searchsorted(fall, t, side="right")
        end = np.where(k < len(fall), fall[np.minimum(k, max(len(fall) - 1, 0))] if len(fall) else cap.n, cap.n)
        end = np.minimum(end, t + int(cap.samples(1e-3)))           # a clock parked high: not later than 1 ms after its rise
        idx = {"rise": t - 1, "at": t, "middle": (t + end) // 2, "late": end - 1}[where]
        self.b = dat.at(np.maximum(idx, 0))
        self.z = np.flatnonzero(self.b == 0)
        self.o = np.flatnonzero(self.b == 1)

    def zero(self, p):
        k = int(np.searchsorted(self.z, p))
        return int(self.z[k]) if k < len(self.z) else None

    def one(self, p):
        k = int(np.searchsorted(self.o, p))
        return int(self.o[k]) if k < len(self.o) else len(self.b)

    def frame(self, s):
        """-> (byte, right parity?, both stop bits high?)"""
        f = self.b[s:s + 12]
        return int(np.packbits(f[1:9], bitorder="little")[0]), (int(f[1:10].sum()) & 1) == 0, bool(f[10] and f[11])


def kind(op):
    """-> (name, how many bytes the programmer sends after it, does the part answer with one?)"""
    if op == 0xE0:
        return "SKEY", 8, False
    if op in (0x20, 0x24):
        return "SLD", 0, True
    if op in (0x60, 0x64):
        return "SST", 1, False
    if op & 0xFE == 0x68:
        return "SSTPR", 1, False
    if op & 0x90 == 0x10:
        return "SIN", 0, True
    if op & 0x90 == 0x90:
        return "SOUT", 1, False
    if op & 0xF0 == 0x80:
        return "SLDCS", 0, True
    if op & 0xF0 == 0xC0:
        return "SSTCS", 1, False
    return None, 0, False


def session(host, part, a, end, st):
    """one stretch of TPI traffic, from clock a to clock `end` -> events [dict(k=..., ...)]; st: what outlives the stretch"""
    ev = []
    # sixteen clocks with the data high
    p, first = a, host.zero(a)
    while True:
        z = host.zero(p)
        z = end if z is None or z > end else z
        if z - p >= 16:
            break
        if z >= end:
            ev.append(dict(k="enable", ok=False, ones=(min(first, end) if first is not None else end) - a))
            return ev
        p = host.one(z)
    ev.append(dict(k="enable", ok=True, ones=z - p, before=first - a if p > a else None))
    want, op, args, prev_end, err, p = "op", None, [], None, False, z
    pr = st["pr"]
    while True:
        s = host.zero(p)
        if want == "answer":
            sp = part.zero(prev_end + 1)
            idle = None if sp is None or sp + 12 > end else sp - prev_end - 1
            late = max(st["guard"]) + 2 + LATE
            if idle is None or idle > late:
                ev.append(dict(k="silent", op=op, addr=pr, at=prev_end))
                want = "op"
                if op == 0x24 and pr is not None:
                    pr = pr + 1 & 0xFFFF
                p = prev_end + 1
                continue
            v, par, stop = part.frame(sp)
            early = idle < 2 or idle < min(st["guard"])
            ev.append(dict(k="read", op=op, addr=pr, v=v, par=par, stop=stop, idle=idle, guard=min(st["guard"]), early=early, at=sp))
            if op == 0x80 and par and stop and not early:
                st["nvmen"] = bool(v & 2)
            if op == 0x24 and pr is not None:
                pr = pr + 1 & 0xFFFF
            want, prev_end, p = "op", sp + 11, sp + 12
            if not stop:
                p = part.one(sp + 11)
            continue
        if s is None or s >= end:
            break
        if s + 12 > end:
            ev.append(dict(k="cut", at=s))
            break
        up = host.one(s)
        if up - s >= 12:                                    # BREAK: back to the start of a message, whatever came before
            ev.append(dict(k="break", at=s, bits=up - s))
            want, err, args, p = "op", False, [], up
            continue
        v, par, stop = host.frame(s)
        p, prev_end = s + 12, s + 11
        if err:
            continue
        if not (par and stop):
            ev.append(dict(k="bad", v=v, par=par, stop=stop, at=s))
            err, want = True, "op"                          # 15.3.11.2: the part now waits for a BREAK
            continue
        if want == "op":
            op, args = v, []
            name, need, reads = kind(v)
            if name is None:
                ev.append(dict(k="unknown", v=v, at=s))
                continue
            want = "answer" if reads else "args"
            continue
        args.append(v)
        name, need, _r = kind(op)
        if len(args) < need:
            continue
        want = "op"
        ev.append(dict(k="write", name=name, op=op, args=bytes(args), at=s))
        if name == "SSTPR":
            pr = (pr or 0) & 0x00FF | v << 8 if op & 1 else (pr or 0) & 0xFF00 | v
            st["set"].add(op & 1)
        elif op == 0x64 and pr is not None:
            pr = pr + 1 & 0xFFFF
        elif op == 0xC2:
            st["guard"] = {GUARD[v & 7]}
        elif op == 0xC0 and not v & 2:
            st["nvmen"] = False
        elif op == 0xE0:
            st["key"] = bytes(args) in (KEY, KEY[::-1]) or st["key"]
    st["pr"] = pr
    return ev


def look(rec, cap, wh, wp):
    rep = C.Report()
    host, part = Stream(cap, wh), Stream(cap, wp)
    t, sr, rst = host.t, cap.sr, cap.lines[2]
    if not rep.check(len(t) >= 16, "TPICLK runs: %d clocks" % len(t), "TPICLK gave only %d clocks" % len(t)):
        return rep
    falls = ([0] if rst.l0 == 0 else []) + rst.falls().tolist()
    rises = rst.rises().tolist() + [cap.n]
    if not rep.check(falls, "RESET is pulled low", "RESET never goes low: TPI needs it low for the whole session (15.3.1)"):
        return rep
    st = dict(guard={128}, nvmen=False, key=False, pr=None, set=set())
    ev = []
    for i, f in enumerate(falls):
        up = next(x for x in rises if x > f)
        a, z = int(np.searchsorted(t, f)), int(np.searchsorted(t, up))
        if z - a < 1:
            continue
        got = session(host, part, a, z, st)
        if f and (t[a] - f) / sr < 400e-9:
            rep.note("the first clock came %.0f ns after RESET fell, the spec's tRST is 400 ns at 5 V" % ((t[a] - f) / sr * 1e9))
        ev += got
        # 15.3.2: RESET high ends TPI, but only if the NVM enable bit is clear
        st["guard"] = st["guard"] | {128} if st["nvmen"] else {128}
        st["pr"], st["set"] = (st["pr"], st["set"]) if st["nvmen"] else (None, set())
    en = [e for e in ev if e["k"] == "enable"]
    ok_en = [e for e in en if e["ok"]]
    most = max([e["ones"] for e in en] or [0])
    if not rep.check(ok_en, "TPI was enabled: RESET low, then 16 or more clocks with TPIDATA high",
                     "TPI was not enabled: with RESET low there must be 16 clocks with TPIDATA high before the first frame (15.3.1), there were %d" % most
                     if en else "no clocks while RESET was low"):
        return rep
    where = lambda e: "at %.6f s, " % (t[min(e["at"], len(t) - 1)] / sr)       # noqa: E731
    for e in [e for e in ev if e["k"] == "bad"][:3]:
        rep.note(where(e) + "a frame from the programmer with %s: the part ignores all that follows, up to a BREAK" % (
            "a wrong parity bit" if e["stop"] else "a stop bit that is low"))
    for e in [e for e in ev if e["k"] == "unknown"][:3]:
        rep.note(where(e) + "the byte %02X stands where an instruction is due, and is none" % e["v"])
    asked = [e for e in ev if e["k"] in ("read", "silent")]
    reads = [e for e in asked if e["k"] == "read"]
    fine = [e for e in reads if e["par"] and e["stop"] and not e["early"]]
    sent = [e for e in ev if e["k"] == "write"]
    if not rep.check(asked, "%d read instructions sent" % len(asked), "no read instruction with right parity and stop bits was sent (%d write instructions were)" % len(sent)):
        return rep
    soon = [e for e in reads if e["early"]]
    rep.check(fine, "the part answered %d of them with right parity and stop bits" % len(fine),
              "no good answer from the part to %d read instructions: %d got no frame at the time due (guard time + 2 idle bits after the instruction), "
              "%d got one sooner than that, %d got one with a wrong parity or stop bit" % (
                  len(asked), len(asked) - len(reads), len(soon), len(reads) - len(soon)))
    short = ok_en[0]["before"]
    if short is not None and not any(e["addr"] in range(SIG_AT, SIG_AT + 3) for e in fine if e["addr"] is not None):
        rep.check(False, "", "TPIDATA went low after %d clocks: the spec wants it high for 16 clocks before the first frame (15.3.1)" % short)
    elif short is not None:
        rep.note("TPIDATA went low after the first %d clocks, 16 high ones came later" % short)
    at = {}
    for e in reads:
        if e["addr"] is not None and SIG_AT <= e["addr"] < SIG_AT + 3 and e["op"] in (0x20, 0x24):
            at.setdefault(e["addr"], []).append(e)
    silent = [e["addr"] for e in asked if e["k"] == "silent"]
    wire = []
    for k in range(3):
        es, a = at.get(SIG_AT + k, []), SIG_AT + k
        ok = [e for e in es if e in fine]
        if ok:
            v = next((e["v"] for e in reversed(ok) if e["v"] == SIG[k]), ok[-1]["v"])
            wire.append(v)
            rep.check(v == SIG[k], "address 0x%04X: the part sent %02X" % (a, v),
                      "address 0x%04X: the part sent %02X, an ATtiny10 sends %02X (table 16-8)" % (a, v, SIG[k]))
        elif es:
            e = es[-1]
            rep.check(False, "", "address 0x%04X: %02X was on the wire, but %s" % (a, e["v"], (
                "it began %d idle bits after the instruction, and the part waits %d (guard time %d + 2): the part did not send it" % (e["idle"], e["guard"] + 2, e["guard"]))
                if e["early"] else "with a wrong parity bit" if not e["par"] else "with a stop bit that is low"))
        else:
            seen = sorted({"0x%04X" % e["addr"] for e in asked if e["addr"] is not None and e["op"] in (0x20, 0x24)})
            rep.check(False, "", "address 0x%04X (signature byte %d): %s" % (a, k + 1, "the part did not answer" if a in silent else
                                                                              "never read. Addresses read by SLD: " + (", ".join(seen[:6]) or "none")))
    said = C.hexbytes(C.reported(rec, "signature"))
    rep.check(len(wire) == 3 and said == bytes(wire), "chip.result's signature is what the part sent: %s" % bytes(wire).hex(" "),
              "chip.result says signature=%r, the part sent %s" % (C.reported(rec, "signature"), bytes(wire).hex(" ") or "nothing"))
    odd = [e for e in fine if e["idle"] != e["guard"] + 2]
    if odd:
        rep.note("an answer began %d idle bits after its instruction, the spec says %d" % (odd[0]["idle"], odd[0]["guard"] + 2))
    if not st["key"]:
        rep.note("the NVM enable key (SKEY) was not seen")
    d = np.diff(t)
    fast = sr / float(np.percentile(d, 5)) if len(d) else 0
    rep.note("TPICLK: about %.0f kHz%s" % (fast / 1e3, ", above the spec's 2 MHz" if fast > 2.05e6 else ""))
    return rep


def judge(recs, paths):
    cap = C.read_capture(paths[0], [0, 1, 2]).filter()
    # The part changes the data after a falling clock and the shifter's pull-ups make every rise slow, so its bits are looked at late as well.
    pairs = [("rise", "rise"), ("rise", "late"), ("rise", "middle"), ("at", "late"), ("middle", "late"), ("late", "late")]
    rep = C.best(look(recs[0], cap, h, p) for h, p in pairs)
    C.about(rep, recs[0], cap)
    return rep


if __name__ == "__main__":
    sys.exit(C.cli(judge, sys.argv[1:], 1, "python avr_tpi.py <bench record.json> <capture.dsl>"))
