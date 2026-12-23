"""THE CLOCK -- the one place a clock frequency is read (Wilson 11-03).

⛔⛔ EVERY CONVERSION BETWEEN TIME AND CYCLES GOES THROUGH HERE. The chip moved
from 50 to 60 MHz and the RTL, five benches, the assembler's I2C mode floors
and every shipped program still assumed 20 ns a cycle: the SDA hold became
15 x 16.667 = 250 ns against a 300 ns minimum, and the 400 kHz I2C program
became 472 kHz. Each copy of "50 MHz" was correct where it was written and
wrong the day the clock moved. `model/gate_clock_literals.py` refuses a new
copy anywhere but here and the board configs.

⭐ RETARGETABLE, NOT RE-PINNED. Programs describe REAL TIME (rates, minimum
nanoseconds); a TARGET says what clock they run on, and the cycles are derived
for it. The chip and the FPGA board are both targets of one toolchain:

    chip   info.yaml          project.clock_hz   (Tiny Tapeout)
    fpga   fpga/board.yaml    clock_hz           (PA100T, MMCM output)

The target is `PE_TARGET` (default `chip`), or `at(hz)` for code that has to
hold two clocks in one process (the cross-clock gate).

⛔⛔ THE GUARD BAND (Wilson 11-03, addition 1). A minimum met exactly is met
with no margin for a fast clock source or a user who overclocks, so every
real-time MINIMUM is converted as ceil(min x BAND / period). The rule it
rests on: running SLOWER than the design clock is always safe for minima and
running faster is not, so sizing for the target plus the band keeps the
design correct at any slower clock -- a 60 MHz build on a 50 MHz board too.
Nominal values (a baud rate's bit period) are rounded, not banded: they are
targets, not floors.
"""

from __future__ import annotations

import contextlib
import os
import re
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

#: the guard band on every real-time minimum: +5 % (21/20). It landed OFF in
#: clock commit (a), a pure refactor, and was switched on WITH the real-time
#: programs and the 60 MHz move, so every cycle-typed edge was re-derived once.
BAND = Fraction(21, 20)

#: target -> (file, the line that carries its clock in Hz). A board config is
#: the ONLY other place a frequency is written down.
TARGETS = {
    "chip": ("info.yaml", re.compile(r"^\s*clock_hz:\s*(\d+)", re.M)),
    "fpga": (os.path.join("fpga", "board.yaml"),
             re.compile(r"^\s*clock_hz:\s*(\d+)", re.M)),
}

_override: list = []


class ClockError(Exception):
    pass


def target():
    t = os.environ.get("PE_TARGET", "chip")
    if t not in TARGETS:
        raise ClockError("PE_TARGET=%r names no target (%s)"
                         % (t, ", ".join(sorted(TARGETS))))
    return t


def target_hz(name):
    """The clock a target's board config declares, in Hz. A missing or zero
    value is an error, never a default: a default IS the hard-coded copy."""
    rel, rx = TARGETS[name]
    path = os.path.join(ROOT, rel)
    try:
        with open(path, encoding="utf-8") as fh:
            m = rx.search(fh.read())
    except OSError as exc:
        raise ClockError("target %s: cannot read %s (%s)" % (name, rel, exc))
    if not m or int(m.group(1)) <= 0:
        raise ClockError("target %s: %s declares no positive clock_hz"
                         % (name, rel))
    return int(m.group(1))


#: ⛔⛔ THE A2 ANALYSIS LAYER IS A RECORD AT THIS TARGET (Wilson 11-03). The
#: shipped lane table (model/a2/bursty.py) and every analysis on it -- the
#: Imitator band, the TChecker / pyRTA / recurrence records, the measured
#: bands -- were derived at 50 MHz, the FPGA board's clock THEN, and are
#: RE-CERTIFIED at 60 MHz (recert-60, below). A2 code converts at THIS target.
A2_TARGET = "fpga"

#: ⭐ RE-CERTIFIED AT 60 MHz (recert-60, 12-22). The comment above went false on
#: 11-10 (283605e4), when the board moved to 60 MHz and `a2_hz()` with it while
#: the lane table kept its 50 MHz cycle counts. Step 1 froze those files at a
#: record clock (A2_RECORD_HZ, 50 MHz) so they stopped mixing clocks; step 2
#: re-derived the table and every analysis on it at THIS target's clock, and
#: A2_RECORD_HZ is retired. The 50 MHz values survive only as labelled history
#: (lane_digest's ledger, the v1 sweep records); the clock-literal gate keeps
#: their 50 MHz fingerprints to catch one coming back.


def a2_hz():
    """The A2 layer's clock: the A2_TARGET board's (60 MHz since 11-10; the
    A2 analysis is re-certified at it, recert-60)."""
    return target_hz(A2_TARGET)


def hz():
    """The clock in force: `at(hz)` if inside one, else the target's."""
    return _override[-1] if _override else target_hz(target())


@contextlib.contextmanager
def at(f):
    """Hold a clock for the duration -- for code that must compare two."""
    _override.append(int(f))
    try:
        yield
    finally:
        _override.pop()


def period_ps(f=None):
    """The period in WHOLE picoseconds, rounded DOWN. The RTL can only carry an
    integer; a shorter period derives MORE cycles for a minimum, which is the
    safe side (16666 at 60 MHz, never 16667)."""
    f = hz() if f is None else int(f)
    return 10 ** 12 // f


def cycles_min(ns, f=None, band=BAND):
    """Whole cycles that MEET a real-time minimum of `ns`, with the band:
    ceil(ns x band x f / 1e9). Rounding down would not meet it."""
    f = hz() if f is None else int(f)
    x = Fraction(ns) * band * f / 10 ** 9
    return -(-x.numerator // x.denominator)


def cycles_nominal(ns, f=None):
    """Nearest whole cycles to a NOMINAL duration (a target, not a floor)."""
    f = hz() if f is None else int(f)
    return round(Fraction(ns) * f / 10 ** 9)


def per_rate(rate_hz, f=None):
    """Nearest whole cycles per period of a nominal rate (a baud, a PWM)."""
    f = hz() if f is None else int(f)
    return round(Fraction(f, int(rate_hz)))


def ns(n_cycles, f=None):
    """Cycles -> ns at the clock in force."""
    f = hz() if f is None else int(f)
    return float(Fraction(int(n_cycles) * 10 ** 9, f))


def us(n_cycles, f=None):
    return ns(n_cycles, f) / 1000.0


def phases(f=None):
    """Whole 1 ns phases in one period -- the bins a phase walk can cover:
    20 at 50 MHz, 17 at 60 (16.666 ns: bins 0..16)."""
    return -(-period_ps(f) // 1000)


def mhz(f=None):
    f = hz() if f is None else int(f)
    return f / 1e6


def rtl_hold_cycles(min_ns, ps, num=BAND.numerator, den=BAND.denominator):
    """The RTL's own integer formula, mirrored: ceil(min_ns x 1000 x num /
    (den x ps)). `gate_clock_consistency` holds the two to agree."""
    return (min_ns * 1000 * num + den * ps - 1) // (den * ps)


# ---------------------------------------------------------------------------
# ⭐ THE I2C CLOCK-STRETCH FAULT BOUND -- ONE SOURCE (Wilson 11-12). project.v
# derives CK_STRETCH_TO from these two numbers and CLK_PERIOD_PS; every Python
# reader imports them from here. `run_ckack` regexed a literal out of
# pe_engine.v, which became an expression at 18bb252 ("clock (a)") and crashed
# it silently for weeks; `gate_clock_consistency` had a second hand copy.
# The gate now holds the RTL's ELABORATED value to ck_stretch_to() per target.
# ---------------------------------------------------------------------------
#: SMBus t_TIMEOUT (35 ms): project.v CK_STRETCH_NS
CK_STRETCH_NS = 35_000_000
#: the shipped watchdog prescaler, cycles per tick: project.v CK_TICK_SHIPPED
CK_TICK_SHIPPED = 16384


def ck_stretch_to(f=None, ns=CK_STRETCH_NS, tick=CK_TICK_SHIPPED):
    """Ticks before a bus fault -- project.v's CK_STRETCH_TO, the same integer
    formula: ceil(ns / tick_ns) with tick_ns = floor(tick x period_ps / 1000)."""
    tick_ns = (tick * period_ps(f)) // 1000
    return (ns + tick_ns - 1) // tick_ns


def ck_stretch_cycles(f=None):
    """The stretch timeout in cycles: CK_STRETCH_PRE (= the shipped tick) x
    CK_STRETCH_TO."""
    return CK_TICK_SHIPPED * ck_stretch_to(f)


# ---------------------------------------------------------------------------
# ⭐ USB LOW SPEED (step 7a §1 / §5, Wilson 11-09 Q1 + Q7). Every figure is the
# USB 2.0 spec's (usb.org usb_20_20240604, usb_20.pdf), cited where it is used.
# The copy cited: D:\ProtocolEmulator_internal\refs\usb_20.pdf (internal, not
# in this repo), SHA-256
# d39698a33486c399124af92bd02e4f978fd9a836b5cf4e52e6e4633eb1d89f61 (Wilson 11-13).
# ---------------------------------------------------------------------------
#: the bus-reset threshold the RTL derives N_RST from (pe_engine.v T_RST_NS)
USB_T_RST_NS = 4000
#: TDETRST, Table 7-14 / §7.1.7.5: a device MAY treat SE0 > 2.5 us as reset and
#: must have detected one within 10 ms (TDRST: the hub drives >= 10 ms)
USB_TDETRST_MIN_NS, USB_TDRST_MIN_NS = 2500, 10_000_000
#: TLEOPT, Table 7-10: the longest legal low-speed EOP SE0 a source sends
USB_TLEOPT_MAX_NS = 1500
#: the LS bit (TLDRATE nominal 1.5 Mb/s, Table 7-10) and the source jitter
#: TUDJ1 / TUDJ2 (Table 7-10, "including frequency tolerance") over the
#: longest runs the Table 7-5 budget charges them to (7 and 14 bits)
USB_LS_RATE = 1_500_000
USB_TUDJ1_NS, USB_TUDJ2_NS = 95, 150
#: the engine's dispatch jitter on a device edge (measured, bundle 5): J <= 2
USB_J_CYCLES = 2
#: TIPD, §7.1.18.1 (PDF page 196, printed p. 168): "The host must provide at
#: least two bit times of J after the SE0 of an EOP and the start of a new
#: packet (TIPD)." In LS bit times (USB_LS_RATE); convert with usb_bit_cycles().
#: (The device's own rule, just above it: at least two bit times too; its
#: response delay max is TRSPIPD1 = 6.5 bit times, detachable cable.)
USB_TIPD_BITS = 2
#: TLST and TLEOPR, Table 7-10 (continued), "Low-speed Source Electrical
#: Characteristics" (PDF page 210, printed p. 182): the width of an SE0 interval
#: during a differential transition is at most TLST = 210 ns (§7.1.4), and a
#: receiver must accept an SE0 of at least TLEOPR = 670 ns as an EOP (Note 13,
#: §7.1.13.2, Figure 7-50). The arm_j SE0 qualifier (Wilson 11-13, item 3)
#: sits between them: a run longer than any transition SE0, no longer than the
#: shortest EOP a receiver must honour.
USB_TLST_MAX_NS = 210
USB_TLEOPR_MIN_NS = 670
#: THE RESPONSE WINDOW (Wilson 11-14, correction A), §7.1.18.1 and §7.1.19.1
#: (PDF page 196, printed p. 168): a responding function's inter-packet delay is
#: at most TRSPIPD1 = 6.5 bit times (detachable cable) and less than TRSPIPD2 =
#: 7.5 (captive), "referenced to the data rate of the packet"; the host "will
#: wait at least 18 bit times for a response to start before it will start a new
#: transaction". The LS data rate's tolerance is +-1.5 % (TLDRATE, Table 7-10).
USB_TRSPIPD1_BITS, USB_TRSPIPD2_BITS = Fraction(13, 2), Fraction(15, 2)
USB_HOST_RESP_WAIT_BITS = 18
USB_LS_RATE_TOL = Fraction(15, 1000)

#: ⭐ THE CLOCK SOURCE'S ACCURACY, DECLARED PER TARGET (Wilson 11-09 Q7): the
#: rate requirement is TWO-SIDED, which BAND (a one-sided guard on minima)
#: never expressed. ⛔ BOTH VALUES ARE PROVISIONAL and each is a LOCK ITEM in
#: V2_MASTER_LIST: the TT demo board's project clock comes from its RP2040
#: (whether it lands on exactly 60.000 MHz, and to what ppm, comes from the TT
#: board docs); the PA100T's from its board oscillator's datasheet.
SOURCE_PPM = {"chip": 100, "fpga": 100}


def usb_n_rst(f=None, t_rst_ns=USB_T_RST_NS):
    """The RTL's N_RST at clock `f`: its own banded integer formula."""
    f = hz() if f is None else int(f)
    return rtl_hold_cycles(t_rst_ns, period_ps(f))


def usb_se0q_bounds(f=None):
    """(lo, hi): the SE0-qualifier run length N must satisfy lo <= N <= hi at
    clock `f`, across the band. N cycles must EXCEED TLST at the band's FAST
    edge (f x BAND: the most cycles a transition SE0 can span) and must NOT
    EXCEED TLEOPR at its SLOW edge (f / BAND: the fewest cycles the shortest
    honoured EOP spans)."""
    f = hz() if f is None else int(f)
    fast, slow = Fraction(f) * BAND, Fraction(f) / BAND
    lo = int(USB_TLST_MAX_NS * fast // 10 ** 9) + 1
    hi = int(USB_TLEOPR_MIN_NS * slow // 10 ** 9)
    return lo, hi


def usb_se0q_interval():
    """The interval that holds at EVERY target: (max lo, min hi)."""
    b = [usb_se0q_bounds(target_hz(t)) for t in sorted(TARGETS)]
    return max(x[0] for x in b), min(x[1] for x in b)


def usb_se0q_n():
    """N, the arm_j SE0 qualifier's run length (Wilson 11-13): the rounded
    midpoint of the robust interval -- GENERATED, never typed."""
    lo, hi = usb_se0q_interval()
    if lo > hi:
        raise ClockError("no SE0-qualifier N holds at every target: [%d, %d]" % (lo, hi))
    return (lo + hi + 1) // 2


def usb_resp_window_cycles(f=None):
    """window_end: the LATEST a legal responder's SOP can start after the
    SE0->J that ends our token -- TRSPIPD2 (the larger) at the SLOWEST legal
    responder rate, in cycles at clock `f`, rounded UP (a FALLTHROUGH ARM that
    must still be armed then)."""
    f = hz() if f is None else int(f)
    c = USB_TRSPIPD2_BITS * Fraction(f, USB_LS_RATE) * (1 + USB_LS_RATE_TOL)
    return -((-c.numerator) // c.denominator)


def usb_host_next_min_cycles(f=None):
    """The EARLIEST the host may start its next token after a transaction no
    one answered: 18 bit times after the SE0->J, at the FASTEST legal host
    rate, in cycles at `f`, rounded DOWN."""
    f = hz() if f is None else int(f)
    c = USB_HOST_RESP_WAIT_BITS * Fraction(f, USB_LS_RATE) / (1 + USB_LS_RATE_TOL)
    return c.numerator // c.denominator


def usb_bit_cycles(f=None):
    """Whole cycles per LS bit: the device's TX bit (nominal, rounded)."""
    return per_rate(USB_LS_RATE, f)


def usb_quant_err(f=None):
    """|rate error| from the whole-cycle bit alone: |C x 1.5 MHz / f - 1|."""
    f = hz() if f is None else int(f)
    return abs(Fraction(usb_bit_cycles(f) * USB_LS_RATE, f) - 1)


def usb_ls_tol(f=None):
    """USB_LS_TOL: the TOTAL rate error a device may have at clock `f` and
    still meet TUDJ1/TUDJ2 with its dispatch jitter J x T charged as the
    driver term (Table 7-5's split; §7.1.11 lets driver jitter be traded
    against clock accuracy): min((95 - JT) / (7 Tb), (150 - JT) / (14 Tb))."""
    f = hz() if f is None else int(f)
    tb = Fraction(10 ** 9, USB_LS_RATE)
    jt = Fraction(USB_J_CYCLES * 10 ** 9, f)
    return min((USB_TUDJ1_NS - jt) / (7 * tb), (USB_TUDJ2_NS - jt) / (14 * tb))


def usb_osc_allowed(f=None):
    """What the clock SOURCE may be off by: USB_LS_TOL minus quantisation."""
    return usb_ls_tol(f) - usb_quant_err(f)


# ---------------------------------------------------------------------------
# ⭐ THE HOST'S PUSH TIMING (Wilson 11-10, CDC bundle). Every push holds the
# nibble / tag pins (ui_in[4:0]) from FW_SETUP_CYCLES before `wr` rises until
# FW_HOLD_CYCLES after it, in CHIP cycles. Derived from the RTL by
# gate_clock_consistency check 9 (`wr` passes WR_SYNC_FLOPS flops; the data is
# captured on edge WR_SYNC_FLOPS after the pad edge, or one later if the first
# flop resolves late): hold = that late edge + 1 cycle of margin (capture-flop
# hold, nibble-to-WR pin skew -- TT's FAQ puts the I/O round trip near 10 ns).
# Setup: the earliest capture is >= 2 cycles after the pad edge, so a nibble
# stable when `wr` rises is already safe; the 1 cycle is skew margin, the same
# margin the hold carries.
# ---------------------------------------------------------------------------
FW_HOLD_CYCLES = 5
FW_SETUP_CYCLES = 1

# ---------------------------------------------------------------------------
# ⭐ DRIVE_SAMPLE'S SAMPLE AGE (Wilson 11-20: a named constant, protocol timing
# depends on it). READ from the RTL: the sample is `pin_in[pinb]` = project.v
# `uio_q1`, read at the action's writeback, the cycle after the DRIVE cycle whose
# closing edge E loads `pin_out`. `uio_q1` then holds what `uio_q0` latched at
# edge E - 1. A `uio` pin's output is `pin_out` itself (no further flop), so the
# drive reaches the pad at E:
#     the sampled bit = the pad of `pinb` as latched at edge E - DS_SAMPLE_AGE,
#     where E is the edge this action's drive reaches the pad.
# A far-end change landing on the pad before edge E - DS_SAMPLE_AGE is in the
# sample, one after it is not (a change inside that edge's setup window may
# resolve either way: lane_cert.SYNC_MIN / SYNC_MAX). This action's own drive is
# never in its sample. A `uo_out` drive pin goes through `uo_q`, one flop more,
# so its pad changes one edge later: DS_SAMPLE_AGE_UO. MEASURED by
# test/run_drive_sample.py (a per-cycle pseudo-random line on pinb, the offset
# found by search, must equal this; held there, red on a mismatch).
# ---------------------------------------------------------------------------
DS_SAMPLE_AGE = 1
DS_SAMPLE_AGE_UO = DS_SAMPLE_AGE + 1


def slow_edge_hz(f=None):
    """The slowest clock the band covers: f / BAND (57.142857 MHz at 60)."""
    f = hz() if f is None else int(f)
    return Fraction(f) / BAND


def fw_ns(cycles, f=None):
    """A host-side time for `cycles` chip cycles, at the SLOW edge of the band
    (Wilson 11-10): the firmware must cover the longest cycle it may meet."""
    return Fraction(cycles * 10 ** 9) / slow_edge_hz(f)


def main():
    for t in sorted(TARGETS):
        f = target_hz(t)
        print("  %-5s %s  %d Hz  period %d ps"
              % (t, TARGETS[t][0], f, period_ps(f)))
    print("  band  x%s on every real-time minimum" % BAND)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
