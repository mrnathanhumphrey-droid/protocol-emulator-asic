"""spi_premise -- the SPI target's MASTER PREMISES in its certificate, and its arming check
(Wilson 11-15, call 4; built into the certificate 12-20).

An SPI-target lane waits on CS, then on SCK, with delay-0 ARMs; the word after each (the MISO
SHIFT) drives one cycle after the edge, and its delay -- plus any drain -- sets when the NEXT
SCK ARM is released. Two facts about the MASTER bound that:
  PICO_SPI_SCK   two SCK edges of one polarity >= one period apart, each phase >= half of it;
  PICO_SPI_TCSS  the first SCK edge >= t_CSS after the CS fall.
Both are `measured` (model/premises.py: the B12 HW-SB5 capture, 500 kHz, MODE 0 ONLY; the
bounds one analyser quantum below the smallest measured interval). So:

  premise_gaps(img)  -> {"gaps": {lane: {ARM word: release gap}}, "ids", "lanes", "notes"}: for
                     every lane of an image DECLARING its Pico master (program_a2.T_EXT_HZ, by
                     sha) whose shape is an SPI target in a WITNESSED mode, each SCK ARM's
                     earliest edge after its release (drain_table.shape_premise's arithmetic, the
                     first SCK ARM's from t_CSS). branch_budget.image_budget applies them BY
                     DEFAULT -- the record (gen_branch_budget), the stamp (cert_stamp) and the
                     live price read one certificate -- and stamps the premise IDs.
  arm_margins / refusal   the ARMING CHECK on that certificate: per SCK ARM, the next edge
                     of its polarity (period, half or t_CSS (+ half) after the previous ARM's
                     edge) - sync skew - 1 - (its release after that edge + its certified
                     lateness + 4). A negative margin leaves NO certificate (image_budget).
  margins / check    the same, as a report for a builder (test/make_smoke_image.py) and the
                     gate (`t_ext` overrides the SCK period: the faster-master refusal path).
  witness(wid)       the RECIPE: re-derives premises.SPI_WITNESSES[wid] from its pinned capture
                     (fpga/host/capture_judge.read_dsl) -- gate_spi_premise compares (LIVE).
⛔ A lane in a mode no witness covers (mode 1 / 2 / 3 today) gets NO premise and its reason
says so; a lane declared faster than the witness (sptgt_m0 / m1: 1 MHz) is certified AT THE
WITNESSED RATE, and its premise info says the declared rate is pending its bench witness.
"""
from __future__ import annotations

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(HERE, "a2"), os.path.join(ROOT, "test")):
    if _p not in sys.path:
        sys.path.append(_p)

#: the master premises an SPI-target certificate rests on (model/premises.py) -- mode 0's
PIDS = ("PICO_SPI_SCK", "PICO_SPI_TCSS")
#: ⭐ 12-23 (Nathan go): PER-MODE premises. Each SPI mode the master is witnessed in has its OWN
#: pair, citing its own witness; a lane takes the pair of ITS mode (lane_shape) or none. Modes 2
#: and 3 (12-24): their HW-SB5 12-24 witnesses, committed with the bitstream recorded.
PIDS_BY_MODE = {0: PIDS, 1: ("PICO_SPI_SCK_M1", "PICO_SPI_TCSS_M1"),
                2: ("PICO_SPI_SCK_M2", "PICO_SPI_TCSS_M2"),
                3: ("PICO_SPI_SCK_M3", "PICO_SPI_TCSS_M3")}
#: the master's FIRST SCK edge after the CS fall, by mode: CPOL 0 (modes 0, 1) idles low, so the
#: first edge is a rise; CPOL 1 (modes 2, 3) idles high, so it is a fall. A witness whose first
#: edge is not its mode's is refused (it would be a different master or a mislabelled run).
FIRST_EDGE_BY_MODE = {0: "rise", 1: "rise", 2: "fall", 3: "fall"}
#: must-fire switch (gate_spi_premise M_SP_MODE_UNCHECKED): bounds() skips the mode and
#: first-edge checks -- a mode-N premise would then bound another mode's wire
MODE_CHECK_MUT = False

#: must-fire switch (gate_spi_premise M_SP_NOT_APPLIED): the arming check never refuses
NOT_APPLIED_MUT = False
#: must-fire switch (gate_spi_premise M_SP_FIRST_ARM_OFF): the FIRST SCK ARM (after the CS ARM,
#: bounded by t_CSS) left out of the arming check -- as before 12-20
FIRST_ARM_MUT = False


def _rtl_pins():
    import pe_proto
    return pe_proto._rtl_pin("CS_PIN"), pe_proto._rtl_pin("MISO_PIN")


def declared_t_ext(img):
    """{lane: SCK period in cycles} the image declares (program_a2.T_EXT, by sha)"""
    import program_a2 as P
    import pe_isa as I
    return dict(P.T_EXT.get(P.image_sha(I.full_store(bytes(img))), {}))


def declared_hz(img):
    """{lane: SCK rate in Hz} the image declares for its PICO master (program_a2.T_EXT_HZ, by
    sha). Only these lanes take the Pico premises: a bench-peer T_ext (t_ext_bench.json) is a
    testbench's clock, not the Pico's."""
    import program_a2 as P
    import pe_isa as I
    return dict(P.T_EXT_HZ.get(P.image_sha(I.full_store(bytes(img))), {}))


def lane_shape(img, lane, g, I):
    """None, or {"mode", "cpol", "cpha", "cs_arm", "sck_pin", "chg_level"} when the lane is an SPI
    target (pe_proto.SPITarget's shape: MISO lane, no clock pin; ONE CS-fall ARM; every other
    peer ARM on one SCK pin at one level, the change edge). CPHA 1 when the CS ARM's successor is
    an SCK ARM (no bit at CS); CPOL from the change edge: CPHA 0 changes on the trailing edge
    (fall for CPOL 0), CPHA 1 on the leading edge (rise for CPOL 0)."""
    cs_pin, miso = _rtl_pins()
    h = I.read_header(bytes(img), lane)
    if h["pin"] != miso or h["clkpin"] != I.PIN_NONE:
        return None
    arms = sorted(w for w in g if g[w][0]["op"] == I.OP_ARM and g[w][0]["delay"] == 0
                  and not g[w][0].get("mod", 0) & I.ARM_MOD_LEVEL2)
    cs = [w for w in arms if g[w][0]["pin"] == cs_pin]
    sck = [w for w in arms if g[w][0]["pin"] != cs_pin]
    if (len(cs) != 1 or g[cs[0]][0]["level"] != 0 or not sck
            or len({(g[w][0]["pin"], g[w][0]["level"]) for w in sck}) != 1):
        return None
    succ = g[cs[0]][1]
    cpha = 1 if len(succ) == 1 and g[succ[0]][0]["op"] == I.OP_ARM else 0
    chg = int(g[sck[0]][0]["level"])
    cpol = chg if cpha == 0 else 1 - chg
    return {"mode": 2 * cpol + cpha, "cpol": cpol, "cpha": cpha, "cs_arm": cs[0],
            "sck_pin": g[sck[0]][0]["pin"], "chg_level": chg}


def bounds(override=None, f_clk=None, mode=0):
    """({"period", "half", "tcss" (cycles at the target clock, floored), "modes", "first_level",
    "rate_hz", "ids", "witness"}, "") when every premise in PIDS is stamp-usable (premises.
    stamp_usable: `measured`, the pinned capture on disk and matching); else (None, why).
    One-sample-safe: each bound is the smallest measured interval LESS one analyser quantum.
    `override` replaces fields (the gate's refusal paths only). `mode`: the lane's SPI mode --
    its OWN premises (PIDS_BY_MODE), refused when none is registered, when the witness ran
    another mode, or when its first SCK edge is not the mode's (FIRST_EDGE_BY_MODE)."""
    import clock
    import premises as PM
    pids = PIDS_BY_MODE.get(mode)
    if pids is None:
        return None, "no measured master premise for SPI mode %d" % mode
    wids = set()
    for pid in pids:
        ok, c = PM.stamp_usable(pid)
        if not ok:
            return None, "%s %r: %s" % (pid, PM.REGISTRY[pid]["label"], c["why"] or "not stamp-usable")
        wids.add(PM.REGISTRY[pid].get("witness"))
    if len(wids) != 1:
        return None, "the SPI master premises cite different witnesses %s" % sorted(map(str, wids))
    wid = wids.pop()
    w = PM.SPI_WITNESSES[wid]
    if not MODE_CHECK_MUT:
        if w["mode"] != mode:
            return None, ("the mode-%d premises cite witness %s, which ran mode %d"
                          % (mode, wid, w["mode"]))
        if w["first_edge"] != FIRST_EDGE_BY_MODE[mode]:
            return None, ("witness %s's first SCK edge is a %s; a mode-%d master's is a %s"
                          % (wid, w["first_edge"], mode, FIRST_EDGE_BY_MODE[mode]))
    hz = clock.hz() if f_clk is None else f_clk
    q = w["quantum_ns"]
    cyc = lambda ns: (ns * hz) // 1_000_000_000         # floored: never longer than measured
    out = {"period": cyc(w["sck_period_min_ns"] - q),
           "half": cyc(min(w["sck_high_min_ns"], w["sck_low_min_ns"]) - q),
           "tcss": cyc(w["tcss_min_ns"] - q),
           "modes": (w["mode"],), "first_level": 1 if w["first_edge"] == "rise" else 0,
           "rate_hz": w["sck_hz"], "ids": list(pids), "witness": wid}
    out.update(override or {})
    return out, ""


def _skew():
    import lane_cert as LC
    return LC.SYNC_MAX - LC.SYNC_MIN


def gap_rows(g, I, shape, b):
    """[(ARM a, kind, spacing, rel)] per SCK ARM a and each previous ARM p0 on its chain (no ARM
    between): kind "first" when p0 is the CS ARM (spacing = t_CSS, + half when a waits on the
    opposite polarity to the master's first edge), "sck" when p0 is an SCK ARM (spacing = the
    period for the same polarity, else half); rel = 1 + the upper gaps of the words between
    (a is released <= p0's edge + rel)."""
    import lane_cert as LC
    arms = [w for w in g if g[w][0]["op"] == I.OP_ARM]
    rows = []
    for a in arms:
        if a == shape["cs_arm"] or g[a][0]["pin"] != shape["sck_pin"]:
            continue
        for p0 in arms:
            path, w = [], (g[p0][1][0] if len(g[p0][1]) == 1 else None)
            while w is not None and w != a and g[w][0]["op"] != I.OP_ARM and len(path) <= len(g):
                path.append(w)
                w = g[w][1][0] if len(g[w][1]) == 1 else None
            if w != a:
                continue
            ups = [LC.upper_gaps(g[q][0], I) for q in path]
            if any(u is None for u in ups):
                continue
            if p0 == shape["cs_arm"]:
                kind = "first"
                sp = b["tcss"] + (0 if int(g[a][0]["level"]) == b["first_level"] else b["half"])
            elif g[p0][0]["pin"] == g[a][0]["pin"]:
                kind = "sck"
                sp = b["period"] if g[p0][0]["level"] == g[a][0]["level"] else b["half"]
            else:
                continue
            rows.append((a, kind, sp, 1 + sum(ups)))
    return rows


def premise_gaps(img, declared=None, override=None):
    """The named master premises' release gaps for `img` -> {"gaps": {lane: {ARM word: cycles}},
    "ids": [premise ID] (empty when none applied), "lanes": {lane: {"mode", "rows", "period",
    "half", "tcss", "rate_hz", "declared_hz"}}, "notes": [why a declared lane got none]}.
    `declared` ({lane: Hz}) stands in for program_a2.T_EXT_HZ (a gate's patched scratch image)."""
    import lane_cert as LC
    import proof_constants as PC
    out = {"gaps": {}, "ids": [], "lanes": {}, "notes": []}
    te = declared if declared is not None else declared_hz(img)
    if not te:
        return out
    img = bytes(img)
    I = LC._isa()
    prem = LC.premises(PC.load())
    skew = _skew()
    ids = []
    for ln in sorted(te):
        g, _p, _gp = LC.build(img, ln, prem, I)
        shape = lane_shape(img, ln, g, I)
        if shape is None:
            out["notes"].append("lane %d declares a Pico SCK (T_EXT_HZ) but is not an SPI-target "
                                "lane: no master premise" % ln)
            continue
        # ⭐ 12-23: the lane's OWN mode's premises (PIDS_BY_MODE), never another mode's
        if shape["mode"] not in PIDS_BY_MODE:
            out["notes"].append(
                "lane %d is an SPI target in mode %d: no measured master premise for that mode "
                "(witnessed: mode %s) -- pending its bench witness"
                % (ln, shape["mode"], "/".join(map(str, sorted(PIDS_BY_MODE)))))
            continue
        b, why = bounds(override, mode=shape["mode"])
        if b is None:
            out["notes"].append("lane %d (SPI target, mode %d): no stamp-usable master premise -- %s"
                                % (ln, shape["mode"], why))
            continue
        rows = gap_rows(g, I, shape, b)
        gaps = {}
        for a, _kind, sp, rel in rows:
            v = sp - skew + 1 - rel
            gaps[a] = min(gaps.get(a, v), v)
        out["gaps"][ln] = gaps
        out["lanes"][ln] = {"mode": shape["mode"], "rows": rows, "period": b["period"],
                            "half": b["half"], "tcss": b["tcss"], "rate_hz": b["rate_hz"],
                            "declared_hz": te[ln]}
        ids += [p for p in b["ids"] if p not in ids]
    if out["gaps"]:
        out["ids"] = ids
    return out


def arm_margins(rows, lat, first=True):
    """{ARM word: margin} from gap_rows' rows and the certificate's per-word lateness `lat`:
    spacing - sync skew - 1 - (rel + lateness + 4), the smallest over the ARM's predecessors.
    `first=False` leaves the first SCK ARM (t_CSS) out."""
    skew = _skew()
    out = {}
    for a, kind, sp, rel in rows:
        if kind == "first" and (not first or FIRST_ARM_MUT):
            continue
        m = sp - skew - 1 - (rel + lat.get(a, 0) + 4)
        out[a] = min(out.get(a, m), m)
    return out


def summary(sp, r):
    """the premise block the record and the stamp keep: {"ids", "lanes": {lane: {mode, SCK period
    / half / t_CSS cycles, rate, declared rate, min margin, first-SCK margin}}} -- a certified
    budget `r` (its lanes' `lat`) and premise_gaps' `sp`"""
    lanes = {}
    for ln, li in sorted(sp["lanes"].items()):
        lat = r["lanes"][ln]["lat"]
        ms = arm_margins(li["rows"], lat)
        fm = [m for a, m in arm_margins([x for x in li["rows"] if x[1] == "first"], lat).items()]
        lanes[str(ln)] = {"mode": li["mode"], "sck_period": li["period"], "sck_half": li["half"],
                          "tcss": li["tcss"], "rate_hz": li["rate_hz"],
                          "declared_hz": li["declared_hz"],
                          "min_arm_margin": min(ms.values()) if ms else None,
                          "first_sck_margin": min(fm) if fm else None}
        if li["declared_hz"] > li["rate_hz"]:
            lanes[str(ln)]["rate_note"] = (
                "certified at the witnessed %d Hz; the declared %d Hz (program_a2.T_EXT_HZ) is "
                "pending its bench witness" % (li["rate_hz"], li["declared_hz"]))
    return {"ids": list(sp["ids"]), "lanes": lanes}


def refusal(sp, r):
    """None, or the reason a certificate resting on the master premises is refused: some SCK
    ARM's arming margin < 0 (the ARM may be armed after the edge it waits for)"""
    for ln, li in sorted(sp["lanes"].items()):
        ms = arm_margins(li["rows"], r["lanes"][ln]["lat"])
        if ms and min(ms.values()) < 0 and not NOT_APPLIED_MUT:
            a = min(ms, key=lambda w: (ms[w], w))
            return ("lane %d: SPI-target SCK ARM margin %d < 0 (word %d) at SCK period %d / half %d / "
                    "t_CSS %d cycles (premises %s): the ARM may be armed after the edge it waits "
                    "for" % (ln, ms[a], a, li["period"], li["half"], li["tcss"], ", ".join(sp["ids"])))
    return None


def _override(t_ext):
    return None if not t_ext else {"period": t_ext, "half": t_ext // 2}


def margins(img, lane, t_ext=None, ready=None, declared=None):
    """{ARM word: margin or None} for `lane` -- None per ARM when there is no certificate to read
    lateness from (or the lane takes no premise). `t_ext` (cycles) overrides the SCK period
    (half = t_ext // 2): the certificate AND the check at that faster master."""
    import branch_budget as BB
    sp = premise_gaps(img, declared, _override(t_ext))
    if lane not in sp["lanes"]:
        return {}
    bb = BB.image_budget(bytes(img), premise_gaps=sp["gaps"], ready={lane: ready} if ready else None)
    rows = sp["lanes"][lane]["rows"]
    if bb["B"] is None:
        return {a: None for a, _k, _s, _r in rows}
    return arm_margins(rows, bb["lanes"][lane]["lat"])


def check(img, pid="PICO_SPI_SCK", ready=None, t_ext=None, declared=None):
    """-> (problems, info). A negative margin is a problem on every lane the master premises
    apply to (they are stamp-usable: premise_gaps applies none otherwise); `notes` names a
    declared lane that took none (a mode no witness covers)."""
    import premises as PM
    sp = premise_gaps(img, declared, _override(t_ext))
    info = {"premise": pid, "premises": sp["ids"], "label": PM.REGISTRY[pid]["label"],
            "lanes": {}, "notes": sp["notes"]}
    probs = []
    for ln, li in sorted(sp["lanes"].items()):
        ms = margins(img, ln, t_ext, ready, declared)
        known = [m for m in ms.values() if m is not None]
        first = [m for a, m in ms.items() if m is not None
                 and any(r[0] == a and r[1] == "first" for r in li["rows"])]
        info["lanes"][ln] = {"t_ext": li["period"], "half": li["half"], "tcss": li["tcss"],
                             "min_margin": min(known) if known else None,
                             "first_sck_margin": min(first) if first else None,
                             "unknown": sum(1 for m in ms.values() if m is None)}
        if known and min(known) < 0 and not NOT_APPLIED_MUT:
            probs.append("lane %d: SPI-target SCK ARM margin %d < 0 at SCK period %d (premises %s): "
                         "an ARM may be armed after the next SCK edge"
                         % (ln, min(known), li["period"], ", ".join(sp["ids"])))
    return probs, info


# ---------------------------------------------------------------------------------------------
# the RECIPE: the witness, re-derived from its capture
# ---------------------------------------------------------------------------------------------

def witness(wid="B12_HWSB5_RUN5", path=None):
    """{SPI_WITNESSES' keys, re-derived} from the pinned capture, plus "problems" ([str]) and
    "stray" (SCK edges outside CS low). Which probe carries SCK / CS: the run record's
    capture.probes (probe -> board pin) and routing table (board pin -> chip pin); the chip pins
    from the image the record ran (its sha the record's image_sha256): SCK = its SPI-target
    lane's SCK ARM pin, CS = the RTL's CS pin. Mode / rate: the Pico's log beside the record."""
    import numpy as np
    import premises as PM
    import program_a2 as P
    import lane_cert as LC
    import proof_constants as PC
    I = LC._isa()
    pid = next(p for ps in PIDS_BY_MODE.values() for p in ps
               if PM.REGISTRY[p].get("witness") == wid)
    e = PM.REGISTRY[pid]
    with open(os.path.join(ROOT, e["record"]), encoding="utf-8") as fh:
        rec = json.load(fh)
    probs = []
    cap = path or os.path.join(ROOT, e["source"])
    if rec["capture"]["file"] != e["source"] or rec["capture"]["sha256"] != e["sha256"]:
        probs.append("the record's capture %s / %s is not the premise's pinned %s / %s"
                     % (rec["capture"]["file"], rec["capture"]["sha256"][:12], e["source"], e["sha256"][:12]))
    if rec.get("verdict") != "PASS":
        probs.append("the witness run's verdict is %r, not PASS" % rec.get("verdict"))
    progdir = os.path.dirname(os.path.join(ROOT, rec["config"]))
    with open(os.path.join(progdir, "image.hex"), encoding="ascii") as fh:
        img = bytes(int(t, 16) for t in fh.read().split())
    if P.image_sha(I.full_store(img)) != rec["image_sha256"]:
        probs.append("%s/image.hex is not the image the run loaded (%s)"
                     % (os.path.relpath(progdir, ROOT), rec["image_sha256"][:12]))
    prem = LC.premises(PC.load())
    lane = shape = None
    for ln in sorted(I.lane_programs(img)):
        g, _p, _gp = LC.build(img, ln, prem, I)
        shape = lane_shape(img, ln, g, I)
        if shape:
            lane = ln
            break
    if shape is None:
        return {"problems": probs + ["the witness image has no SPI-target lane"]}
    cs_pin, _miso = _rtl_pins()
    chip_of_board = {bp: (b & 0xF) for bp, b in enumerate(rec["table"]) if (b >> 4) & 3}
    probe_of_chip = {chip_of_board.get(bp): int(pr) for pr, bp in rec["capture"]["probes"].items()}
    if shape["sck_pin"] not in probe_of_chip or cs_pin not in probe_of_chip:
        return {"problems": probs + ["no probe on SCK (chip %d) / CS (chip %d)" % (shape["sck_pin"], cs_pin)]}
    psck, pcs = probe_of_chip[shape["sck_pin"]], probe_of_chip[cs_pin]
    root_host = os.path.join(ROOT, "fpga", "host")
    if root_host not in sys.path:
        sys.path.insert(0, root_host)
    import capture_judge as CJ
    if CJ.sha256(cap) != e["sha256"]:
        probs.append("the capture's SHA-256 is not the pin")
    sr, ed, _tot = CJ.read_dsl(cap, [psck, pcs])
    q_ns = 1e9 / sr
    es, ls = ed[psck]
    ec, lc = ed[pcs]
    ds, dc = CJ._dirs(es, ls), CJ._dirs(ec, lc)
    rises, falls = es[ds == 1], es[ds == 0]
    csf, csr = ec[dc == 0], ec[dc == 1]
    per, hi, lo, tcss, first = [], [], [], [], set()
    allsck = np.sort(np.concatenate([rises, falls]))
    inside = np.zeros(len(allsck), bool)
    for f in csf:
        k = int(np.searchsorted(csr, f, side="right"))
        r = int(csr[k]) if k < len(csr) else None
        end = r if r is not None else int(allsck[-1]) + 1
        R = rises[(rises > f) & (rises < end)]
        F = falls[(falls > f) & (falls < end)]
        A = allsck[(allsck > f) & (allsck < end)]
        inside |= (allsck > f) & (allsck < end)
        if not len(A):
            continue
        per += np.diff(R).tolist() + np.diff(F).tolist()
        rs = set(R.tolist())
        for a, b2 in zip(A[:-1], A[1:]):
            (hi if int(a) in rs else lo).append(int(b2 - a))
        tcss.append(int(A[0] - f))
        first.add("rise" if int(A[0]) in rs else "fall")
    ns = lambda v: int(round(v * q_ns))
    mode = rate = None
    logp = os.path.join(ROOT, e["record"][:-len(".json")] + "_pico.log")
    if os.path.isfile(logp):
        import re
        with open(logp, encoding="utf-8", errors="replace") as fh:
            m = re.search(r"SCK (\d+) Hz", fh.read())
        rate = int(m.group(1)) if m else None
    else:
        probs.append("no Pico log beside the record (%s)" % os.path.relpath(logp, ROOT))
    out = {"probes": {"SCK": psck, "CS": pcs}, "mode": shape["mode"], "sck_hz": rate,
           "first_edge": "/".join(sorted(first)) or None, "frames": len(csf),
           "quantum_ns": ns(1), "sck_period_min_ns": ns(min(per)) if per else None,
           "sck_high_min_ns": ns(min(hi)) if hi else None, "sck_low_min_ns": ns(min(lo)) if lo else None,
           "tcss_min_ns": ns(min(tcss)) if tcss else None, "stray": int((~inside).sum()),
           "lane": lane, "problems": probs}
    if out["stray"]:
        probs.append("%d SCK edge(s) outside CS low" % out["stray"])
    return out


def witness_problems(wid, live):
    """[problem]: the stored premises.SPI_WITNESSES[wid] against `live` (witness()'s)"""
    import premises as PM
    st = PM.SPI_WITNESSES[wid]
    out = list(live.get("problems") or [])
    for k, v in sorted(st.items()):
        got = live.get(k)
        if k == "probes":
            got = {s: p for s, p in (got or {}).items()}
            v = {s: p for s, p in v.items() if s in got}
        if got != v:
            out.append("%s %s: stored %r, the capture says %r" % (wid, k, v, got))
    return out
