"""Pricing for the v2 batch (clock recovery + CAN ACK), from the 11-26 design draft + ruling.
Every engine constant from proof_constants.json / lane_cert; premises marked [premise]."""
import json, math
from fractions import Fraction as Fr

import os
K = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean",
                       "JLane", "proof_constants.json")))
F = 60_000_000
SYNC_MIN, SYNC_MAX = 1, 2          # lane_cert: pin sync spread
GUARD = 2                          # rean_cap: edge dropped if the next release is <= now+1
DSTAR = K["n_lanes"] * K["l_refill"]   # 20
R_BASE, R_USB = K["R_base"], K["usb_other_R"]   # certified lateness bounds 14 / 24
REAN = lambda d: K["rean_pipe"] + d // K["rean_halving"]

def half_window(d, asym_cyc):
    """usable half bit around the sample: d/2 less the guard, the sync spread, the d/2 floor
    (odd d) and the edge-polarity asymmetry"""
    return Fr(d, 2) - GUARD - (SYNC_MAX - SYNC_MIN) - Fr(d % 2, 2) - asym_cyc

def eps_nrz(d, N, asym_cyc):
    # every edge re-anchors; at most N bits between edges; error after N bits = N*d*eps
    return half_window(d, asym_cyc) / (N * d)

def eps_can(d, sjw):
    # r->d edges only (no polarity asymmetry), <= 10 bits apart under stuffing (5 dom + 5 rec);
    # the clamp absorbs the whole phase error iff 10*d*eps <= SJW; before the edge it must fit
    # the half window
    return min(Fr(sjw), half_window(d, 0)) / (10 * d)

def ack(d, eps, L, sp, len_m, t_loop_ns=255, prop_ns_m=5, out_reg=1):
    """ACK window: LEVEL released at our slot-start estimate + e (never early), drives the pin by
    writeback <= release + L, + output register; the transmitter samples at sp*T after its slot
    start; round trip = 2*t_loop + 2*prop. Phase error at the slot: the slot starts <= 11 bits
    after the last r->d resync (10 in the CRC tail + the delimiter)."""
    T = d
    e = (SYNC_MAX - SYNC_MIN) + 11 * d * eps
    rt = math.ceil(Fr(2 * t_loop_ns + 2 * prop_ns_m * len_m, 1) * F / 10**9)
    need = 2 * e + L + out_reg + rt
    have = sp * T
    return float(e), rt, float(need), float(have), float(have - need)

print("engine: D* %d, R_base %d, R_usb %d, reanFloor(d) = %d + d//%d" %
      (DSTAR, R_BASE, R_USB, K["rean_pipe"], K["rean_halving"]))
print()
print("== recovered receive, NRZ every edge (eps_max, %), asym premise 25 ns = 1.5 cycles")
rates = [125_000, 250_000, 500_000, 1_000_000]
for br in rates:
    d = F // br
    row = ["%7d bit/s d=%3d floor=%3d" % (br, d, REAN(d))]
    for N in (5, 6, 7, 10):
        row.append("N=%2d %.2f" % (N, 100 * float(eps_nrz(d, N, Fr(3, 2)))))
    print("  " + "  ".join(row))
print()
print("== CAN mode, r->d resync + SJW clamp (eps_max, %)")
for br in rates:
    d = F // br
    row = ["%7d bit/s d=%3d" % (br, d)]
    for name, sjw in (("SJW=d/8", d // 8), ("SJW=d/4", d // 4), ("SJW=d/2-3", d // 2 - 3)):
        row.append("%s(%d) %.2f" % (name, sjw, 100 * float(eps_can(d, sjw))))
    print("  " + "  ".join(row))
print("  must-fire claim (+-1.5 %% offset at 500k, d=120): needs SJW >= %d cycles"
      % math.ceil(10 * 120 * Fr(15, 1000)))
print()
print("== ACK reflex: longest bus (m) each form allows; t_loop 255 ns/node, 5 ns/m, out_reg 1")
print("   A (never early anywhere): 2e + L + out + rt <= sp*T")
print("   B (centred in the tx window delim-SP .. ack-SP): 4e + (L-2) + out + rt <= T")
def maxlen(budget_cyc, t_loop_ns=255):
    ns = Fr(budget_cyc) * 10**9 / F - 2 * t_loop_ns
    return max(-1, math.floor(ns / 10))
for br in rates:
    d = F // br
    for eps in (Fr(5, 1000), Fr(15, 1000)):
        e = (SYNC_MAX - SYNC_MIN) + 11 * d * eps
        cells = []
        for L, Ln in ((R_BASE, "L14"), (R_USB, "L24")):
            for sp in (Fr(3, 4), Fr(7, 8)):
                ba = sp * d - 2 * e - L - 1
                cells.append("%s sp%.3f A %4dm" % (Ln, float(sp), maxlen(ba)))
            bb = d - 4 * e - (L - 2) - 1
            cells.append("%s B %4dm" % (Ln, maxlen(bb)))
        print("  %7d bit/s eps %.1f%% e=%5.1f | %s" % (br, 100 * float(eps), float(e), " | ".join(cells)))
print("  (-1 = no bus length works)")
print()
print("== reflex chain spacing: last CRC sample -> slot start = 1.5 T; BRANCH_BIT + LEVEL need 2*D* = %d"
      % (2 * DSTAR))
for br in rates:
    d = F // br
    print("  %7d bit/s: 1.5T = %d  (%s); delimiter sampled between: 0.5T = %d after it for BRANCH+LEVEL? %s"
          % (br, 3 * d // 2, "fits" if 3 * d // 2 >= 2 * DSTAR else "NO",
             d // 2, "fits" if d // 2 >= 2 * DSTAR else "NO -> branch before the delimiter"))
print()
print("== re-anchor floor vs D* (a recovered lane's spacing never below D* iff floor >= D*):")
for br in rates + [2_000_000, 3_000_000]:
    d = F // br
    print("  d=%3d floor %3d %s" % (d, REAN(d), ">= D*" if REAN(d) >= DSTAR else "< D*: R re-certify"))
print("  floor >= D* iff d >= %d" % (2 * (DSTAR - K["rean_pipe"])))
