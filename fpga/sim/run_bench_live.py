#!/usr/bin/env python3
"""THE SWITCHBOARD'S LIVE RUN (12-25, USB enumeration on the bench): fpga/rtl/pe_bench_core.v's 'G' bit 1
and 'P' command, in simulation on tb_bench_core (+LIVE=1), with the real chip (src/, unchanged) running
the USB device program (test/usbdev.py) on the B17 routing (D+ = J11 B20 = board 0 -> uio[3], D- = J11
A20 = board 1 -> uio[2], the attach pull-up's HI on AB18 = board 4; +PULLUP=02 idles D- high).

CLAIMS (tb_bench_core's +LIVE flow judges each; a failure is *** BENCH-FAIL LIVE<x>):
  * 'G' 03 (LIVE + loop) refused; 'G' 02 answered a plain 'K' (an empty feed);
  * a bus reset on the pads (SE0 on board 0 + 1) reaches the PC as the escape FE 01 (RX kind 5, which a
    normal run never forwards) and raises the chip's fence;
  * 'P' 1 (02 01), the reset acknowledgement (HOST_FIRMWARE FW-4), is answered FE 'K', pushed once,
    and drops the fence -- the tag and the byte arrived;
  * 'P' with a ZLP DATA1 buffer load (tag 3, test/usbdev.load) is answered FE 'K', pushed byte for byte,
    and sets READY;
  * a 'P' with a bad checksum is answered FE 'E' and pushes nothing;
  * a BREAK ends the LIVE run.
MUST-FIRES (core MF, each red for its own tag):
  M_BENCH_LIVE_NOTICE  MF=5: the notice is not forwarded              -> LIVENOTE
  M_BENCH_LIVE_TAG     MF=6: every LIVE push on tag 0 (the tag lost)  -> LIVEFENCE
POSITIVE TOKEN: `GATE bench-live: PASSED`.
"""
from __future__ import annotations

import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "test"))
sys.path.insert(0, HERE)
import run_bench_core as RBC             # noqa: E402
import sim_run                           # noqa: E402
import usbdev as V                       # noqa: E402
import pe_isa as I                       # noqa: E402
from toolchain import banner             # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

GEN = "run_bench_live"
#: the B17 routing (fpga/bench/switchboard/progs/usb/config.json "table"): {mode[1:0], pin[3:0]}
TABLE = [0x23, 0x22, 0x00, 0x00, 0x2C, 0x00, 0x00, 0x00]
MUSTFIRE = {5: ("M_BENCH_LIVE_NOTICE", "LIVENOTE"), 6: ("M_BENCH_LIVE_TAG", "LIVEFENCE")}
CYCLES = 4 * 515 * 10 * RBC.SIM_UART_DIV + 512 * 7 + 400000
STEPS = ("LIVE packet sent, the lane live 1", "LIVE notice FE 01", "LIVE reset ack pushed, fence down",
         "LIVE buffer load of", "LIVE bad-checksum P refused")


def plus(load, pktfile):
    return (["+LIVE=1", "+LIVEPKT=%s" % pktfile, "+PULLUP=02", "+LIVERST=3000", "+FEEDN=0", "+RUNCYC=0",
             "+LIVELOAD=%s" % bytes(load).hex(), "+LIVELOADN=%d" % len(load)]
            + ["+T%d=%02x" % (i, b) for i, b in enumerate(TABLE)])


def main():
    banner("iverilog", "vvp")
    probs = []
    load = [b for b, _tag in V.load(V.ZLP_LINE)]
    assert len(load) <= 16, len(load)
    with tempfile.TemporaryDirectory() as tmp:
        img = os.path.join(tmp, "benchlive_usbdev.hex")
        import cert_stamp as CS
        CS.write(img, V.image(), require_cert=True)
        sim_run.scratch_image(GEN, img)
        # one IN to address 0 first (the device NAKs it): the lane goes live, so the reset counts
        tr, _eop = V.pkt(V.token(V.PID_IN, 0))
        pktfile = os.path.join(tmp, "livepkt.txt")
        with open(pktfile, "w") as fh:
            fh.write("".join("%d %d %d\n" % x for x in tr))
        for mf in (0, 5, 6):
            vvp = RBC.build(tmp, mf)
            res = RBC.sim(vvp, img, plus(load, pktfile), CYCLES)
            if mf == 0:
                p = RBC.bench_problems(res)
                for st in STEPS:
                    if not any(l.startswith(st) for l in res["out"].splitlines()):
                        p.append("clean: step not reached: %s" % st)
                print("  clean LIVE run: %s" % ("ok" if not p else "; ".join(p[:3])))
                for l in res["out"].splitlines():
                    if l.startswith("LIVE "):
                        print("    " + l)
                probs += p
            else:
                name, tag = MUSTFIRE[mf]
                red = tag in res["fails"]
                print("  must-fire %-20s MF=%d  %s  (tags %s)"
                      % (name, mf, "RED (killed)" if red else "*** SURVIVED", sorted(set(res["fails"]))))
                if not red:
                    probs.append("must-fire %s did not turn %s red" % (name, tag))
    print("GATE bench-live: %s" % ("PASSED" if not probs else "FAILED"))
    return 1 if probs else 0


if __name__ == "__main__":
    sys.exit(main())
