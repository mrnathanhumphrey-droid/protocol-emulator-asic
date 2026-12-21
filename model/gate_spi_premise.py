"""gate_spi_premise -- the SPI target's master premises and its arming check (Wilson 11-15, call 4;
the premises MEASURED and in the certificate 12-20, Nate's go).

  P1 THE WITNESS, LIVE: premises.PICO_SPI_SCK and PICO_SPI_TCSS are `measured` and stamp-usable
     (their capture on disk, its SHA-256 the pin); spi_premise.witness() re-derives every number
     of premises.SPI_WITNESSES from that capture (SCK period / high / low, t_CSS, the first
     edge, frames, the quantum; mode and rate from the image and the Pico's log), and the run
     record it cites names the same capture, PASSED, and ran the image the bench T_EXT names.
  P2 THE CERTIFICATES: every image declaring its Pico master (program_a2.T_EXT_HZ) -- the
     corpus and the bench image -- takes the premises on exactly its witnessed-mode SPI-target
     lanes (`CERTIFIED_WITH_PREMISES` is the regression pin of who certifies on them); the
     arming check passes (spi_premise.check: no negative margin, the first SCK ARM's included);
     a certified stamp names the premise IDs; the record (model/branch_budget.json) carries the
     same premise block the live certificate gives.
  P3 THE REFUSAL PATHS: (a) a master faster than the certificate allows (SCK period P3_T, half
     P3_T / 2) -- sptgt_m0's SCK ARM margin goes negative and the arming check refuses it by
     name; (b) a master whose first SCK edge comes at the CS fall (t_CSS 0, half P3B_HALF) --
     the FIRST SCK ARM's margin is negative and the refusal names that word.
Must-fires: M_SP_NOT_APPLIED (the check never refuses -> P3 red), M_SP_FIRST_ARM_OFF (the first
SCK ARM left out -> P3b red), M_SP_TCSS_WRONG / M_SP_SCK_WRONG (a stored witness number the
capture does not give -- t_CSS 9000 ns, the SCK period 1000 ns, i.e. a 1 MHz claim -> P1 red),
M_SP_PREMISE_OFF (image_budget without the premises -> P2 red: the record is not the live
certificate and the pinned images lose their certificates).
POSITIVE TOKEN: `GATE spi_premise: PASSED`.
"""
from __future__ import annotations

import copy
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(HERE, "a2"), os.path.join(ROOT, "test"),
           os.path.join(ROOT, "host", "poset")):
    if _p not in sys.path:
        sys.path.append(_p)
import spi_premise as SP  # noqa: E402

WID = "B12_HWSB5_RUN5"
BENCH_IMAGE = "fpga/bench/switchboard/progs/spitgt/image.hex"
#: the images certified ON the measured master premises (regression pin: a premise change that
#: adds or drops one goes red here, by name)
CERTIFIED_WITH_PREMISES = ("sptgt_m0_image.hex", "sptgt_mosi_image.hex", BENCH_IMAGE)
#: P3a: the faster master (SCK period in cycles); P3b: t_CSS 0 with this half-period
P3_T, P3B_HALF = 40, 20


def _bench_img():
    with open(os.path.join(ROOT, BENCH_IMAGE), encoding="ascii") as fh:
        return bytes(int(t, 16) for t in fh.read().split())


def _refusal(img, override):
    import branch_budget as BB
    sp = SP.premise_gaps(img, override=override)
    r = BB.image_budget(img, premise_gaps=sp["gaps"])
    return (SP.refusal(sp, r) if r["B"] is not None else None), r


def judge(live=None):
    """-> (problems, rows, info). `live`: witness()'s result (read once; the must-fires reuse it)."""
    import branch_budget as BB
    import cert_stamp as CS
    import gen_branch_budget as GB
    import premises as PM
    probs, rows = [], []
    # P1
    live = live if live is not None else SP.witness(WID)
    for pid in SP.PIDS:
        ok, c = PM.stamp_usable(pid)
        if not ok:
            probs.append("P1 %s is not stamp-usable: %s (%s)" % (pid, PM.REGISTRY[pid]["label"], c["why"]))
        if PM.REGISTRY[pid].get("witness") != WID:
            probs.append("P1 %s cites witness %r, not %s" % (pid, PM.REGISTRY[pid].get("witness"), WID))
    probs += ["P1 " + p for p in SP.witness_problems(WID, live)]
    b, why = SP.bounds()
    rows.append("P1 witness %s (re-derived from the capture): %s" % (
        WID, {k: v for k, v in live.items() if k not in ("problems",)}))
    rows.append("   bounds (one-sample-safe, cycles): %s" % (b or why))
    import program_a2 as P
    if PM.SPI_WITNESSES[WID]["sck_hz"] != P.T_EXT_HZ.get(_bench_sha(), {}).get(0):
        probs.append("P1 the bench image's T_EXT_HZ is not the witnessed %d Hz"
                     % PM.SPI_WITNESSES[WID]["sck_hz"])
    # P2
    rec = GB.load()["images"]
    corpus = list(GB.corpus()) + [(BENCH_IMAGE, _bench_img())]
    got = []
    for name, img in corpus:
        if not SP.declared_hz(img):
            continue
        p, info = SP.check(img)
        probs += ["P2 %s refused by the arming check: %s" % (name, x) for x in p]
        r = BB.image_budget(img)
        st = CS.stamp(img, budget=r)
        pm = r.get("premises")
        if r["B"] is not None and pm:
            got.append(name)
            if st.get("premises") != pm["ids"]:
                probs.append("P2 %s certified on %s but its stamp names %s" % (name, pm["ids"], st.get("premises")))
        if name in rec and rec[name].get("premises") != pm:
            probs.append("P2 %s: the record's premise block %s is not the live certificate's %s "
                         "(regenerate: python model/gen_branch_budget.py)"
                         % (name, rec[name].get("premises"), pm))
        rows.append("  %-40s B %-4s %s %s" % (name, r["B"], pm["lanes"] if pm else "-",
                                              ("notes: %s" % info["notes"]) if info["notes"] else ""))
    if sorted(got) != sorted(CERTIFIED_WITH_PREMISES):
        probs.append("P2 certified on the measured premises: %s, pinned %s" % (sorted(got), sorted(CERTIFIED_WITH_PREMISES)))
    # P3
    m0 = dict(corpus)["sptgt_m0_image.hex"]
    p_fast, i_fast = SP.check(m0, t_ext=P3_T)
    why_a, ra = _refusal(m0, {"period": P3_T, "half": P3_T // 2})
    if not p_fast or "SCK ARM margin" not in p_fast[0] or not why_a:
        probs.append("P3a a master at SCK period %d not refused: check %s, certificate B %s / %s"
                     % (P3_T, i_fast["lanes"], ra["B"], why_a))
    why_b, rb = _refusal(m0, {"tcss": 0, "half": P3B_HALF})
    sh = SP.premise_gaps(m0)["lanes"][0]["rows"]
    first = [a for a, k, _s, _r in sh if k == "first"]
    if not why_b or not first or "(word %d)" % first[0] not in why_b:
        probs.append("P3b a first SCK edge at the CS fall (t_CSS 0, half %d) not refused at the "
                     "first SCK ARM %s: B %s / %s" % (P3B_HALF, first, rb["B"], why_b))
    rows.append("P3a SCK period %d: %s" % (P3_T, (p_fast or ["NOT REFUSED"])[0]))
    rows.append("P3b t_CSS 0, half %d: %s" % (P3B_HALF, why_b or "NOT REFUSED"))
    return probs, rows, live


def _bench_sha():
    import pe_isa as I
    import program_a2 as P
    return P.image_sha(I.full_store(_bench_img()))


def main():
    import branch_budget as BB
    import premises as PM
    probs, rows, live = judge()
    for pid in SP.PIDS:
        print("premise %s: %r" % (pid, PM.REGISTRY[pid]["label"]))
        print("   OWED (hw): %s" % PM.REGISTRY[pid]["owed"])
    for r in rows:
        print(r)
    for p in probs:
        print("  ***", p)
    kills = []
    # M_SP_NOT_APPLIED: the arming check never refuses
    SP.NOT_APPLIED_MUT = True
    try:
        mp, _r, _l = judge(live)
    finally:
        SP.NOT_APPLIED_MUT = False
    kills.append(("M_SP_NOT_APPLIED", any(m.startswith("P3a") for m in mp)))
    # M_SP_FIRST_ARM_OFF: the first SCK ARM (t_CSS) out of the check
    SP.FIRST_ARM_MUT = True
    try:
        mp, _r, _l = judge(live)
    finally:
        SP.FIRST_ARM_MUT = False
    kills.append(("M_SP_FIRST_ARM_OFF", any(m.startswith("P3b") for m in mp)))
    # M_SP_TCSS_WRONG / M_SP_SCK_WRONG: a stored witness number the capture does not give
    for mname, key, val in (("M_SP_TCSS_WRONG", "tcss_min_ns", 9000),
                            ("M_SP_SCK_WRONG", "sck_period_min_ns", 1000)):
        saved = copy.deepcopy(PM.SPI_WITNESSES[WID])
        PM.SPI_WITNESSES[WID][key] = val
        try:
            mp, _r, _l = judge(live)
        finally:
            PM.SPI_WITNESSES[WID] = saved
        kills.append((mname, any(m.startswith("P1") and key in m for m in mp)))
    # M_SP_PREMISE_OFF: the certificate without the premises
    BB.SPI_PREMISE_MUT = True
    try:
        mp, _r, _l = judge(live)
    finally:
        BB.SPI_PREMISE_MUT = False
    kills.append(("M_SP_PREMISE_OFF", any(m.startswith("P2") for m in mp)))
    for name, red in kills:
        print("  must-fire %s %s" % (name, "RED (killed)" if red else "*** SURVIVED"))
        if not red:
            probs.append("mutant %s survived" % name)
    print("GATE spi_premise: %s" % ("PASSED" if not probs else "FAILED (%d)" % len(probs)))
    return 1 if probs else 0


if __name__ == "__main__":
    raise SystemExit(main())
