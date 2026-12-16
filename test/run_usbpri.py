"""run_usbpri -- usb_priority_k6, the USB lane's priority on the RTL (12-15, Lean premise hpri).

THE CONTRACT (model/rtl_contracts.py usb_priority_k6): in an idle dispatcher cycle where the
USB (priority) lane is released (release <= now) with a valid head, the scheduler names it --
unarmed (it is decided) or armed past its deadline (its timeout pick). K6Prio.prio_winA /
prio_tmoA / prio_joint_K6 and K6Usb.prio_pickA / closeA_joint_usb take it as premise `hpri`.

THE MONITOR is test/usbpri_mon.v, a second iverilog top beside each bench (the
usb_startup_probe precedent): it reads the engine hierarchically, prints
`*** ASSERT pe_engine USBPRI:` on a violation (sim_run's judge reads it on every run) and one
`USBPRI pre= armed= fttmo= contested= gated= viol=` line per run. No src/ file and no bench
changes. The signal map is in the monitor's header.

THE ARMS, every one with the USB lane live:
  usbdev  tb_usbdev, the device program -- usbdev_dev.hex (written as run_usbaddr writes it,
          certified) and fpga/images/usbdev_fpga.hex (the board's tracked copy) -- under every
          run_usbaddr scenario and every short run_usbrst scenario on the device image (the
          multi-millisecond idle ones are skipped: a quiet bus, no decision to watch). Its FT
          windows are the timeout picks of an ARMED USB lane
  usbrx   tb_usbrx, run_usbrx's main image and its busy image (four lanes toggling every 20
          cycles: the dispatcher as loaded as it gets), on two of its cases
  pair    tb_pair, run_slotbuf's slotbuf_usb (a USB receive on lane 0 among four contending lanes)
VACUITY: over the arms, precondition cycles > 0, armed-USB timeout picks > 0, contested cycles
(another lane ready too, where EDF had a choice) > 0; and every arm's summary line present.

MUST-FIRE (test side): M_USB_PRI_PASSOVER -- the monitor's own `ifdef` forces the engine's
`ready` to lose lane 0 at every contested precondition cycle, so the scheduler passes over the
released, head-valid USB lane for another ready lane. Built per bench, run on the contention
arms; RED (USBPRI) on each, declared in test/monitor_mustfire.py.

POSITIVE TOKEN: `GATE usbpri: PASSED`.
Sequential: one simulation at a time.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
from toolchain import banner, tool      # noqa: E402
import pe_isa as I                      # noqa: E402
import sim_run                          # noqa: E402
import usbdev as V                      # noqa: E402
import run_usbaddr as UA                # noqa: E402
import run_usbrst as UR                 # noqa: E402
import run_usbrx as UX                  # noqa: E402
import run_slotbuf as SB                # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

MON = "test/usbpri_mon.v"
RTL = ["src/pe_engine.v", "src/pe_store.v", "src/project.v"]
PLANT = "M_USB_PRI_PASSOVER"
#: bench key -> (top, bench file)
BENCHES = {"usbdev": ("tb_usbdev", "test/tb_usbdev.v"),
           "usbrx": ("tb_usbrx", "test/tb_usbrx.v"),
           "pair": ("tb_pair", "test/tb_pair.v")}
FPGA_IMG = "fpga/images/usbdev_fpga.hex"
#: run_usbrx's cases these arms take: the first (no drift, no lateness) and the stuff error
USBRX_CASES = (0, -1)
FIELDS = ("pre", "armed", "fttmo", "contested", "gated", "viol")
SUM_RE = re.compile(r"^USBPRI " + " ".join(r"%s=(\d+)" % f for f in FIELDS) + r"\s*$", re.M)
ASSERT_RE = re.compile(r"^\s*\*\*\* ASSERT pe_engine USBPRI:.*$", re.M)
ANY_ASSERT_RE = re.compile(r"^\s*\*\*\* ASSERT .*$", re.M)


def run(cmd):
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")


def build(out, bench, defines=()):
    top, src = BENCHES[bench]
    r = run([tool("iverilog"), "-g2012", "-I", ROOT, "-o", out, "-s", top, "-s", "usbpri_mon",
             "-DUSBPRI_ENG=%s.dut.u_eng" % top] + ["-D%s" % d for d in defines]
            + [src, MON] + RTL)
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (out, (r.stdout + r.stderr)[-600:]))


def arms(tmp):
    """[(label, bench, image, plusargs)] -- every arm this gate runs"""
    out = []
    dev = UA.write_img(tmp, "dev", V.image())
    scen = [(n, h, l, nc, (0, 0)) for n, (h, l, _e, nc) in UA.SCEN.items()]
    scen += [(n, h, l, nc, win or (0, 0)) for n, (h, l, _e, nc, win, lng) in UR.SCEN.items()
             if not lng and UR.IMAGE_OF.get(n, "dev") == "dev"]
    for ik, img in (("dev", dev), ("fpga", os.path.join(ROOT, FPGA_IMG))):
        for n, host, loads, ncyc, (w0, w1) in scen:
            tag = "%s_%s" % (ik, re.sub(r"\W+", "_", n.split()[0]))
            hf, lf = V.write_scripts(tmp, tag, host, loads)
            out.append(("usbdev %s %s" % (ik, n), "usbdev", img,
                        ["+HOST=%s" % hf, "+LOAD=%s" % lf, "+NCYC=%d" % ncyc,
                         "+W0=%d" % w0, "+W1=%d" % w1]))
    cases = UX.cases()
    for ik, im in (("main", UX.image()), ("busy", UX.image(busy=(30, 30 + I.usb_deadline_margin())))):
        img = os.path.join(tmp, UX.IMAGE_FILES[ik])
        I.write_image(img, im)
        sim_run.scratch_image(UX.GEN, img)
        for ci in USBRX_CASES:
            name, packets, e, E, seed, _x = cases[ci]
            tr, t_end = UX.line(packets, e, E, seed)
            wv = os.path.join(tmp, "wave_%s_%d.txt" % (ik, ci % len(cases)))
            UX.write_wave(wv, tr)
            out.append(("usbrx %s %s" % (ik, name), "usbrx", img,
                        ["+WAVE=%s" % wv, "+NCYC=%d" % (t_end + 400)]))
    img = os.path.join(tmp, "slotbuf_usb.hex")
    I.write_image(img, SB.image("usb"))
    sim_run.scratch_image(SB.GEN, img)
    out.append(("pair slotbuf_usb", "pair", img, ["+NCYC=%d" % SB.NCYC]))
    return out


def sim(vvp, img, plusargs):
    """(counts dict or None, [USBPRI assert lines], [other assert lines], ended)"""
    # (a must-fire arm is matched by its build name in test/monitor_mustfire.py, as run_slotbuf's)
    r = run(sim_run.vvp([vvp, "+IMG=%s" % img] + plusargs, images=[img]))
    out = r.stdout + r.stderr
    m = SUM_RE.search(out)
    cnt = dict(zip(FIELDS, (int(x) for x in m.groups()))) if m else None
    mine = ASSERT_RE.findall(out)
    other = [x for x in ANY_ASSERT_RE.findall(out) if not ASSERT_RE.match(x)]
    return cnt, mine, other, ("END" in out)


def main(argv) -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("USBPRI -- usb_priority_k6: an idle cycle with the USB lane released and head-valid")
    print("names it (Lean premise hpri, K6Prio / K6Usb)")
    print("=" * 78)
    only = argv[argv.index("--only") + 1] if "--only" in argv else None
    probs = []
    tmp = tempfile.mkdtemp(prefix="pe_usbpri_")
    all_arms = arms(tmp)
    if only is not None:
        all_arms = [a for a in all_arms if only in a[0]]
        print("  --only %r: %d arm(s) (a sizing run, not the gate)" % (only, len(all_arms)))
    vvps = {}
    for b in sorted({a[1] for a in all_arms}):
        vvps[b] = os.path.join(tmp, "usbpri_%s.vvp" % b)
        build(vvps[b], b)
    print("\n  clean build: no USBPRI violation; per-arm counts (%s)" % " ".join(FIELDS))
    tot = dict.fromkeys(FIELDS, 0)
    per = {}
    t0 = time.time()
    for label, b, img, pa in all_arms:
        t1 = time.time()
        cnt, mine, other, ended = sim(vvps[b], img, pa)
        print("    %-34s %s  %.1fs%s" % (label, " ".join("%d" % cnt[f] for f in FIELDS) if cnt
                                         else "*** no USBPRI line", time.time() - t1,
                                         "" if ended else "  *** no END"), flush=True)
        if cnt is None or not ended:
            probs.append("%s: %s" % (label, "no USBPRI summary line" if cnt is None else "no END"))
            continue
        per[label] = cnt
        for f in FIELDS:
            tot[f] += cnt[f]
        for x in mine[:3]:
            print("      %s" % x.strip()[:220])
        if mine:
            probs.append("%s: the clean build violates the contract %d time(s): %s"
                         % (label, len(mine), mine[0].strip()[:200]))
        if other:
            print("      (other engine asserts: %d, first: %s)" % (len(other), other[0].strip()[:160]))
    print("  total over %d arm(s): %s  (%.0fs)" % (len(per), " ".join("%s=%d" % (f, tot[f]) for f in FIELDS),
                                                   time.time() - t0))
    if only is not None:
        print("  (sizing run: no verdict)")
        return 0
    for f, why in (("pre", "no idle cycle had the USB lane released with a valid head"),
                   ("armed", "no timeout pick of an armed USB lane was watched"),
                   ("contested", "no precondition cycle had another lane ready: EDF never chose")):
        if tot[f] <= 0:
            probs.append("VACUOUS: %s (%s = 0)" % (why, f))
    for b in BENCHES:
        if sum(c["pre"] for lb, c in per.items() if lb.startswith(b + " ")) <= 0:
            probs.append("VACUOUS on %s: no precondition cycle" % b)
    # the must-fire: on each bench, the contended arms (the clean run had a contested cycle)
    print("\n  must-fire %s: the scheduler passes over the released, head-valid USB lane" % PLANT)
    for b in BENCHES:
        cand = [a for a in all_arms if a[1] == b and per.get(a[0], {}).get("contested", 0) > 0]
        if not cand:
            probs.append("%s: no contested arm on %s to plant in" % (PLANT, b))
            print("    %-8s *** no contested arm" % b)
            continue
        label, _b, img, pa = max(cand, key=lambda a: per[a[0]]["contested"])
        mv = os.path.join(tmp, "usbpri_%s_%s.vvp" % (b, PLANT))
        build(mv, b, [PLANT])
        cnt, mine, other, ended = sim(mv, img, pa)
        red = bool(mine)
        print("    %-8s %-34s %s" % (b, label, ("RED: %d USBPRI line(s) over %d contested cycle(s)"
                                                % (len(mine), per[label]["contested"])) if red
                                     else "*** SURVIVED (%s)" % (cnt,)))
        if red:
            print("      %s" % mine[0].strip()[:220])
        else:
            probs.append("%s survived on %s (%s)" % (PLANT, label, cnt))
        if other:
            print("      (other engine asserts under the plant: %d, first: %s)"
                  % (len(other), other[0].strip()[:160]))
    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE usbpri: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
