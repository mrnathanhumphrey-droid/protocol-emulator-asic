"""Build a tiny program image and emit it as a Verilog memory file.

⛔⛔ THIS EXISTS BECAUSE "IT ELABORATES" IS NOT EVIDENCE. This project has
already recorded a gate-level sim passing for weeks on a stub with ZERO
flip-flops -- the flow was broken the whole time and nothing noticed, because
the artefact was too simple to reach the broken path. So the engine gets a
program that makes it DO something, and the test asserts on PIN MOVEMENT.

⭐ The image layout here is the SPEC, hand-assembled, so if the RTL's unpacking
disagrees with the documented layout the simulation says so rather than both
sides drifting together. ⛔ A second implementation by the same author is not an
independent witness -- but a hand-assembled image against a generated unpacker
CAN diverge, which is what makes the check worth running.

HEADER, 47 bits in 6 bytes, MSB-aligned, 1 spare bit at the bottom:
    [47:44] pin        [43:40] clkpin     [39]    mode (1 = push-pull)
    [38:29] t          [28:25] C_i        [24:17] D_sched
    [16:9]  D_tol      [8:1]   base       [0]     spare

⚠ THE `mode` BIT WAS MISSING FROM THIS TABLE, which put every field below it
one bit adrift. A bench that decoded `t` from the prose rather than from
`pe_isa.HDR_FIELDS` echoed the d=12 arm as "518". The authority is
`HDR_FIELDS`; this table is a reading of it and has now been corrected
against it.
ACTION, 3 bytes, MSB-aligned in 24 bits:
    [23:21] opcode     [20:17] pin        [16] level
    [15:6]  delay      [5:2]   count      [1:0] TX queue

⚠ `[1:0]` was spare padding and this docstring still said so after the queue
field took it. A layout comment that disagrees with `pe_isa` is the two-copies
defect in prose form, so it is corrected here: an image written before the
field existed is bit-identical to one written with `q = 0`.
"""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
# ⭐ THE SDA HOLD BOUNDARY COMES FROM THE RTL (ruling D4). `build_ckhold`
# builds images AT the boundary and one cycle either side of it, and a literal
# 15 here would be a second statement of a number `src/pe_engine.v` derives --
# so the images would keep testing 15 after the hold moved. See
# `model/hold_bound.py`.
sys.path.insert(0, os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "model"))
import hold_bound                                              # noqa: E402
import clock                                                   # noqa: E402  Wilson 11-03
sys.path.insert(0, os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "model", "a2"))
import gate_um10204 as _um                                     # noqa: E402

#: ⛔⛔ THE SHIPPED I2C DELAYS ARE REAL TIME PLUS SCHEDULING JITTER (Wilson
#: 11-03). Each is the mode's UM10204 t_LOW minimum converted for the TARGET's
#: clock with the guard band (`gate_um10204.cycles`, through model/clock.py),
#: PLUS the measured EDF service jitter of the program's own lane set -- a
#: CYCLE count by nature (dispatches are cycles), which is why it stays one.
#: They were typed 33 / 70 / 240 at 50 MHz; at 60 MHz those ran Fm at 472 kHz.
#: The jitters are the margins those 50 MHz numbers carried over their floors
#: (33 - 25, 70 - 65, 240 - 235), and `pe_asm.check_mode_floor` re-derives
#: each program's own lag at its clock and refuses one that falls short.
FMP_JITTER = 8
FM_JITTER = 5
SM_JITTER = 5


def i2c_delay(mode_t_low_ns, jitter):
    """A shippable clocked I2C delay: t_LOW(min) at the target clock + jitter."""
    return _um.cycles(mode_t_low_ns) + jitter

# ⛔⛔ THE ENCODER IS IMPORTED, NOT DEFINED HERE. Field widths, `hdr`, `act`
# and the host push sequence all live in `pe_isa`, because this file used to own
# them and `tb_smoke` kept a private slice of the same layout that broke the
# moment a field used the padding. R1/R2's host model and `pe_asm` need the
# identical encoding, and three copies of a bit-packer is this project's most
# reliable bug.
from pe_isa import (                      # noqa: F401,E402
    ACT_BASE, ACT_BYTES, ACT_W, AW, BQW, CW, DLY_W, D_W, HDR_BITS, HDR_BYTES,
    N_LANES, SELF_CLOCKED, act_shift_clocked, d_fields,
    act_shiftin_clocked, OP_ARM, OP_LEVEL, OP_READBIT, OP_REARM, OP_SHIFT, OP_SHIFTIN,
    ORDER_LSB, ORDER_MSB, FLAG_HALF_HIGH, FLAG_CLK_INV,
    OP_START, OP_STOP, PINW, PIN_NONE, UO0, UO1, UO2, UO3, act, hdr,
    I2C_ORDER,
    write_image, join_image,
)

def build():
    """Lane 0 toggles uo_out[0]; lane 1 toggles uo_out[1] at a different rate.

    ⭐ TWO LIVE LANES ON PURPOSE. `M-PREFETCH-STALE` is VACUOUS with one live
    lane -- the previous winner IS the current winner, so a stale prefetch word
    is coincidentally correct. Two lanes at different rates make the scheduler
    actually alternate, which is the only condition under which a stale
    prefetch produces a wrong pin.
    """
    prog = []
    # lane 0: drive uo_out[0] low, then high, then re-arm. delay in cycles.
    l0 = ACT_BASE
    prog.append(act(OP_LEVEL, UO0, 0, 20))
    prog.append(act(OP_LEVEL, UO0, 1, 20))
    prog.append(act(OP_REARM, 0, 1, 20))        # level=1 => loop to base
    # lane 1: a different period, so the EDF winner changes hands
    l1 = l0 + 3 * ACT_BYTES
    prog.append(act(OP_LEVEL, UO1, 0, 31))
    prog.append(act(OP_LEVEL, UO1, 1, 31))
    prog.append(act(OP_REARM, 0, 1, 31))
    # lanes 2..4 parked on a NON-looping re-arm: live, but never move a pin
    l2 = l1 + 3 * ACT_BYTES
    prog.append(act(OP_REARM, 0, 0, 500))

    headers = [
        hdr(UO0, UO0, 1, 20, 0, 40, 60, l0),       # lane 0
        hdr(UO1, UO1, 1, 31, 0, 60, 90, l1),       # lane 1
        hdr(0, 0, 0, 500, 0, 200, 240, l2),
        hdr(1, 1, 0, 500, 0, 200, 240, l2),
        hdr(2, 2, 0, 500, 0, 200, 240, l2),
    ]
    img = join_image(headers, prog)
    assert len(headers[0]) == HDR_BYTES
    return img


def build_stress(d0: int, d1: int):
    """A program whose inter-action delays are SHORT ENOUGH TO STRESS THE
    REFILL PATH. This exists because the default program cannot measure J.

    ⛔⛔ THE DEFAULT PROGRAM MEASURES NOTHING ABOUT JITTER, AND THAT WAS FOUND
    THE HARD WAY. Its delays are 20 and 31 cycles against a refill latency of
    about 4, so the prefetcher always wins the race -- with ONE buffer or TWO.
    Measured steady-state stall is 0 either way; the `J = 5` the bench has been
    reporting all along is entirely a COLD START, and the `M_BUF_SWAP` mutant
    (which removes the double buffer's swap) SURVIVED against it. A bench that
    cannot distinguish the design from the mutant cannot evidence the design.

    ⭐ WHERE THE DOUBLE BUFFER CAN SHOW UP, derived rather than guessed. With a
    single buffer the slot frees at writeback and the refill must finish before
    the NEXT DISPATCH, a window of `d`. With two buffers the head is already
    valid at the swap, and the refill of the freed slot has until the dispatch
    AFTER next -- about `2d`. So for a refill latency `L`:

        single buffer stalls when   d < L
        double buffer stalls when  2d < L

    The design is therefore distinguishable from its mutant only for
    `L/2 <= d < L`, which for L ~ 6 is `d` in [3, 6). At d = 20 both are clean
    and at d = 1 both stall -- in neither case does the measurement say
    anything about the buffering.
    """
    prog = []
    l0 = ACT_BASE
    prog.append(act(OP_LEVEL, UO0, 0, d0))
    prog.append(act(OP_LEVEL, UO0, 1, d0))
    prog.append(act(OP_REARM, 0, 1, d0))
    l1 = l0 + 3 * ACT_BYTES
    prog.append(act(OP_LEVEL, UO1, 0, d1))
    prog.append(act(OP_LEVEL, UO1, 1, d1))
    prog.append(act(OP_REARM, 0, 1, d1))
    l2 = l1 + 3 * ACT_BYTES
    prog.append(act(OP_REARM, 0, 0, 500))
    # ⛔ D_sched/D_tol are scaled with the delay: leaving them at the default
    # 40/60 against a 5-cycle period would make every lane permanently late and
    # the run would be measuring an OVERLOADED system, not a jitter mechanism.
    headers = [
        hdr(UO0, UO0, 1, d0, 0, *d_fields(d0), l0),
        hdr(UO1, UO1, 1, d1, 0, 2 * d1, 3 * d1, l1),
        hdr(0, 0, 0, 500, 0, 200, 240, l2),
        hdr(1, 1, 0, 500, 0, 200, 240, l2),
        hdr(2, 2, 0, 500, 0, 200, 240, l2),
    ]
    return join_image(headers, prog)


# ⛔⛔ ONE RECIPE PER FILENAME. The clean-room check found `five_image.hex`
# reproducing with DIFFERENT CONTENT: `--all` generated it from the shipped
# periods while `run_mutants` regenerated it from a tight stress set, so the
# same filename meant two different programs depending on who ran last. Only
# run_mutants consumes it, so ITS delays are the recipe -- defined here, in the
# generator, and imported by the consumer.
FIVE_STRESS = (12, 13, 14, 15, 16)


def build_five(delays):
    """SCHEDULER STRESS IMAGE -- five active lanes at the shipped inter-action
    delays. Representative of the real design's REFILL DEMAND.

    ⚠ NOT A PIN-MAP-LEGAL PROGRAM, and the distinction matters. It declares
    push-pull on `uio` pins 0..4, which is PHYSICALLY FINE -- a `uio` pin is
    capable of either drive class -- but it is not the ruled PLACEMENT, which
    puts push-pull protocol outputs on `uo_out` (4 of them) and keeps `uio` for
    pins that must be able to stop driving. So this image needs five push-pull
    pins where the ruled placement provides four.
    ⭐ THAT IS WHY THE 1.5 MASK IS RUNTIME AND NOT BUILD-TIME: a compile-time
    mask of the ruled placement would freeze this program dead, and it measures
    something real. It is a scheduler stress program, not a configuration the
    chip would be wired into.
    ⛔ AND IT IS WHY THE DRIVE CLASS CANNOT BE CHECKED AT LOAD TIME FOR `uio`:
    there is no build-time class to check a header against. Only `uo_out` has
    one (output-only, hence push-pull only), which is exactly 1.6s.

    ⛔ THE TWO-LANE PROGRAMS UNDERSTATE REFILL CONTENTION BY A FACTOR OF ~2.5.
    One shared fetch port serves every lane, so the question "does a dispatch
    ever wait on a refill" depends on TOTAL refill demand, and measuring it with
    2 of 5 lanes active answers a different question. The shipped inner action
    spacings are about 25 (SPI 1 MHz at 50 MHz), 45 (I2C 400 kHz), 434
    (UART 115200), 414 (UART-rx inner) and 25 (SPI-target inner).
    """
    prog, headers, base = [], [], []
    off = ACT_BASE
    for n, d in enumerate(delays):
        base.append(off)
        prog.append(act(OP_LEVEL, n, 0, d))
        prog.append(act(OP_LEVEL, n, 1, d))
        prog.append(act(OP_REARM, 0, 1, d))
        off += 3 * ACT_BYTES
    for n, d in enumerate(delays):
        # D_tol capped at the 8-bit field; the shipped lanes' real keys are
        # derived in the A2 model, not here -- this program exists to load the
        # REFILL PORT, and its deadlines only have to keep the set schedulable.
        headers.append(hdr(n, n, 1, min(d, 1023), 0,
                           min(2 * d, 255), min(3 * d, 255), base[n]))
    return join_image(headers, prog)


def build_five_dl(delays, dsched, dtol=None):
    """`build_five` with each lane's EDF relative deadline `dsched` given (a2/dstar, 12-24).

    The D* sweep's tight point is uniform `d = 20` on all five lanes (port load exactly 1).
    Every lane's timestamp starts at 0 on reset and a looping REARM returns to the lane's
    base, so the ISA has no per-lane phase knob short of a branch (which D* excludes): the
    only thing that reorders the five lanes' dispatches, and so the refills behind them, is
    the EDF order. These variants vary it. `dtol` defaults to `build_five`'s `3d` (capped at
    the 8-bit field), raised to `dsched` where that is larger.
    The program words are `build_five`'s, byte for byte; only the headers' deadlines move."""
    if len(delays) != 5 or len(dsched) != 5:
        raise ValueError("build_five_dl: five delays and five deadlines")
    for s in dsched:
        if not 1 <= int(s) <= 255:
            raise ValueError("build_five_dl: dsched %r outside the 8-bit field" % (s,))
    prog, headers, base = [], [], []
    off = ACT_BASE
    for n, d in enumerate(delays):
        base.append(off)
        prog.append(act(OP_LEVEL, n, 0, d))
        prog.append(act(OP_LEVEL, n, 1, d))
        prog.append(act(OP_REARM, 0, 1, d))
        off += 3 * ACT_BYTES
    for n, d in enumerate(delays):
        dt = int(dtol[n]) if dtol is not None else max(min(3 * d, 255), int(dsched[n]))
        headers.append(hdr(n, n, 1, min(d, 1023), 0, int(dsched[n]), dt, base[n]))
    return join_image(headers, prog)


def build_ckfive(delays):
    """`build_five`, BUT SELF-CLOCKED -- the saturation base for re-measuring `C`.

    ⛔⛔ WHY A NEW IMAGE. `C` had to be re-measured because a clocked action
    RE-DISPATCHES without a store read, and a shortened writeback would move
    the inter-dispatch spacing every published margin rests on. `five_image`
    is the saturation base, but it runs only `OP_LEVEL` and `OP_REARM` -- so it
    cannot say anything about the clocked opcodes at all.

    ⛔ EACH LANE NEEDS A **DISTINCT** CLOCK PIN. `build_five` declares
    `clkpin == pin`, which is legal there only because its lanes never SHIFT
    (1.6x is scoped to shifting lanes). A clocked SHIFT with the two aliased is
    REFUSED and would halt the engine, so this uses ten pins as five
    (data, clock) pairs.

    ⭐ PUSH-PULL, AND THAT IS LOAD-BEARING HERE: the post-HIGH park is
    OPEN-DRAIN ONLY, because stretching is a peer pulling a RELEASED line low
    and no peer can hold a push-pull clock. A push-pull clocked lane therefore
    never parks, so this image runs in a bench with NO bus model -- which
    `tb_csat` is. An open-drain version would park on a clock nothing drives
    back and measure a hang instead of a service time.

    ⚠ LIKE `build_five`, A SCHEDULER STRESS IMAGE AND NOT A PIN-MAP-LEGAL
    PROGRAM: it declares push-pull on `uio` pins, which is physically fine but
    is not the ruled placement. See `build_five`'s docstring.
    """
    prog, headers = [], []
    off, base = ACT_BASE, {}
    for n, d in enumerate(delays):
        base[n] = off
        # one whole byte per action, then the loop re-arm.
        # ⭐ THE LAST LANE RECEIVES, so the clocked SHIFTIN's occupancy is
        # MEASURED rather than argued to be identical to the transmit's.
        # ⚠ Without a bus model its captures never land, so the
        # clock-stretch sticky sets -- which is correct reporting and not
        # what this image measures: occupancy is service time and is
        # independent of whether the peer answered.
        if n == len(delays) - 1:
            prog.append(act(OP_SHIFTIN, 2 * n, SELF_CLOCKED, d, count=8))
        else:
            prog.append(act(OP_SHIFT, 2 * n, SELF_CLOCKED, d,
                            count=7, q=n % 4))
        prog.append(act(OP_REARM, 0, 1, d))
        off += 2 * ACT_BYTES
    for n, d in enumerate(delays):
        headers.append(hdr(2 * n, 2 * n + 1, 1, min(d, 1023), 0,
                           min(2 * d, 255), min(3 * d, 255), base[n]))
    return join_image(headers, prog)

# ⚠ LIKE `build_five`, A SCHEDULER STRESS IMAGE AND NOT A PIN-MAP-LEGAL
# PROGRAM: it declares push-pull on `uio` pins, which is physically fine but is
# not the ruled placement. See `build_five`'s docstring.
#: the delay span the clocked high-phase measurement runs over. ⭐ A SPAN AND
#: NOT A POINT, because the defect it exists to catch was a high phase that did
#: not move with `d` at all: measuring at one delay cannot tell "t_HIGH = d"
#: from "t_HIGH happens to equal d here".
#:
#: ⛔⛔ THE LOW END WAS 9 AND IS NOW 25, AND THE REASON IS DERIVED RATHER THAN
#: CONVENIENT. The SDA data hold (ruling H) gives a data-driving clocked lane a
#: MINIMUM legal delay: the hold has to fit inside the low phase and still
#: leave `t_SU;DAT` before the rise, so `d > SDA_HOLD + t_SU;DAT(min)` -- 18
#: cycles at Fm+, 20 at Fm, 28 at Sm. At `d = 9` with `SDA_HOLD = 15` the held
#: value lands AFTER the next rise, which is data changing while SCL is high:
#: MEASURED at 613 such transitions out of 1718 clock periods. That is a harder
#: violation than the one the hold fixes -- to any receiver it is a START or a
#: STOP.
#: ⚠ SO `d = 9` IS NOT A LEGAL DELAY FOR THIS IMAGE ANY MORE, and removing it
#: is not tuning a test to pass: 9 cycles is a 2.7 MHz clock, above every I2C
#: mode, and it was only ever here to widen the span. 33..240 is 7.3x, which
#: distinguishes "t_HIGH tracks d" from "t_HIGH is flat at 6" exactly as well.
#:
#: ⭐⭐ AND THE LOW END IS 33, NOT THE BARE t_LOW MINIMUM OF 25, BECAUSE
#: THE MEASUREMENT SAID SO. At `d = 25` the observed t_LOW came out 23 -- EDF
#: service jitter eats into the low phase, which is the C2 finding -- so a
#: 25-cycle delay does not actually claim Fm+ and the mode-dependent checks
#: had to skip it. 33 is the SHIPPABLE Fm+ delay derived in
#: `gate_clocked_lane_a2.py` (the margin-bar fixed point), so every lane in
#: this image is now a configuration that could really ship.
#: ⛔ THE MODE t_LOW FLOORS (25 / 65 / 235) ALL CLEAR THE HOLD MINIMUM, so no
#: mode-legal program is affected -- but a program CAN still ask for a delay
#: below it. ⭐ THAT IS NOW RULED AND IN SILICON (D1): a clocked open-drain
#: action with `d <= SDA_HOLD` sets `config_err` and halts the engine, so the
#: silent-corruption case this comment flagged as owed can no longer RUN. The
#: boundary itself lives in `src/pe_engine.v` and is read by
#: `model/hold_bound.py`; nothing below restates it.
#
#: ⭐⭐ THE SHIPPABLE Fm+ DELAY, NAMED ONCE. Derived in
#: `gate_clocked_lane_a2.py` as the margin-bar fixed point and confirmed by
#: measurement on three programs (`ckod`, `corpus_i2c`, `corpus_all5`): at
#: `d = 33` the observed t_LOW floor is 31 cycles = 620 ns against Fm+'s 500,
#: t_HIGH 37 = 740 against 260, and t_SU;DAT 16 = 320 against 50.
#: ⛔ `test/corpus.py` IMPORTS IT rather than carrying a second 33, because D5
#: raised both clocked corpus programs to this delay and two copies of a
#: shippable floor is how a mode claim drifts from the program that earns it.
D_FMPLUS_SHIPPABLE = i2c_delay(500, FMP_JITTER)      # 35 at 50 MHz, 40 at 60

#: ⭐⭐ THE SHIPPABLE **Fm** DELAY, for a lane that claims 400 kHz. `ckod` is an
#: Fm+ instrument, but the corpus I2C lane is named "I2C 400 kHz" in
#: `test/corpus.py`'s pin map -- it is the SHIPPED lane set's I2C row -- so its
#: legal delay is Fm's, not Fm+'s, and a program running at 694 kHz under a
#: 400 kHz label is the mislabel class this project refuses elsewhere.
#: ⛔ DERIVED, THEN MEASURED, AND THE MEASUREMENT MOVED IT. Fm needs
#: t_LOW >= 1300 ns = 65 cycles, so 65 is the arithmetic floor -- and at d = 65
#: the OBSERVED t_LOW floor came out 63 on `corpus_i2c` and 64 on
#: `corpus_all5`, two cycles short, because EDF service jitter eats into the
#: low phase (the C2 finding again, in a second place). At d = 70 the observed
#: floor is 68 = 1360 ns on both, t_HIGH 74 = 1480 against 600, t_SU;DAT 53
#: against 5, and the bit period is 146 cycles = 342 kHz, inside the 400 kHz
#: ceiling. ⇒ 70, and the 5 cycles over the arithmetic floor are MEASURED
#: jitter rather than padding.
D_FM_SHIPPABLE = i2c_delay(1300, FM_JITTER)          # 74 at 50 MHz, 87 at 60

#: ⭐ THE 1 MHz SPI MASTER's half period, a NOMINAL rate (our design point,
#: well under the MB85RS64V's 20 MHz), so rounded rather than banded:
#: 500 ns = 25 cycles at 50 MHz, 30 at 60.
SPI_1MHZ_D = clock.cycles_nominal(500)

def half_fm_delay(f=None, band=None):
    """RULING CE1: the smallest HALF_HIGH delay whose bit period does not
    exceed Fm's 400 kHz ceiling -- d + d//2 + L_SYNC >= the shortest legal
    period (2500 ns, banded) -- and is not below the symmetric scheme's
    shippable Fm floor, at clock `f` (default: the target's). `band=1`
    rebuilds a record derived without the band (the FPGA's witnessed
    program). `test/run_ckack.d_half_fm` is this."""
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(
        os.path.abspath(__file__))), "model", "a2"))
    from bursty import L_SYNC
    band = clock.BAND if band is None else band
    with clock.at(f or clock.hz()):
        need = clock.cycles_min(2500, band=band)
        d = _um.cycles(1300, band=band) + FM_JITTER
    while d + (d >> 1) + L_SYNC < need:
        d += 1
    return d


#: the Sm lane of the `ckod` span, the same way (4700 ns t_LOW)
D_SM_SHIPPABLE = i2c_delay(4700, SM_JITTER)          # 252 at 50 MHz, 302 at 60

#: the span, in real time: Fm+ shippable, 1.2 us and 2.4 us (two Fm+-to-Fm
#: delays, 60 / 120 cycles at 50 MHz), Sm shippable. ⭐ It must still span
#: about 7x so "t_HIGH tracks d" is distinguishable from flat.
CKOD_DELAYS = [D_FMPLUS_SHIPPABLE, clock.cycles_nominal(1200),
               clock.cycles_nominal(2400), D_SM_SHIPPABLE]

#: ⭐⭐ RULING S's MUST-FIRE SUBJECT: the `ckod` layout at a DENSE span. It is a
#: FEASIBLE program (U = 0.566, J = 1, d_min = D*) whose clocked lanes MEASURE
#: 10 cycles of post-rise lateness -- under their own derived A2 budgets and
#: OVER the lighter `corpus_i2c` budget of 8. That is the pair the ruling
#: asked for: a lighter lane set's bound applied to a heavier program goes red,
#: while the heavier program's own bound holds.
#: ⛔⛔ RE-SPANNED BY RULING W, FROM [22, 23, 24, 25]. W1 makes a lane whose
#: hold is pending ineligible, so it stops contending for the engine at the
#: very moments it used to; at the old span the widest post-HIGH lateness fell
#: from 10 to 8 (4 / 7 / 8 / 4) -- EQUAL to the light budget, so the must-fire
#: stopped firing. Probed, not guessed: [20, 21, 22, 23] measures 6 / 7 / 10 / 5,
#: [20, 20, 21, 21], [20, 21, 21, 22], [21, 22, 23, 24] and [20, 22, 24, 26]
#: all stay at or under 8.
#: ⛔ WHY IT HAD TO BE BUILT: no shipped image produced it. `ckod` measures 7 and
#: `corpus_i2c` 4, so a lighter bound of 8 never fails on either -- the shared
#: constant was unsound for three of `ckod`'s lanes and nothing could show it.
#: The only image over 8 was `corpus_all5` (131), which is OVERLOADED and has no
#: bound at all, so it cannot stand in for "heavier but feasible".
#: ⚠ A SCHEDULING STRESS IMAGE, NOT A MODE-LEGAL I2C PROGRAM: at d = 22 the low
#: phase is ~440 ns, under Fm+'s 500. Like `build_five`, it exists to load the
#: scheduler, and `gate_um10204` does not measure it. It also inherits `ckod`'s
#: consecutive pin pairs, so lane 3 sits on pins 6/7 and is declared in
#: `corpus.PAD_COLLISION`.
CKDENSE_DELAYS = [20, 21, 22, 23]


def build_cemodes():
    """RULINGS CE1 + CE2: both lane mode bits in one admissible program.

      L0  open-drain, SDA 2 / SCL 1, HALF_HIGH, d = 82: a clocked byte + ACK
      L1  push-pull, data uo 10 / clock uo 9, HALF_HIGH | CLK_INV, d = 60
      L2  push-pull, clock uo 11, CLK_INV, d = 40: a clocked receive on uio 4
      L3  push-pull, no clock: toggles uio 4 -- the data L2 receives
      L4  parked
    Every d/2 on a HALF_HIGH lane is >= D* = 20, and CLK_INV is only on
    push-pull lanes with a `uo_out` clock -- `pe_isa.flag_problems` passes."""
    from pe_isa import full_store
    lanes = {
        0: (2, 1, 0, 82, FLAG_HALF_HIGH,
            [act_shift_clocked(2, 82, nbits=8, q=0),
             act_shiftin_clocked(2, 82, nbits=1), act(OP_REARM, 0, 1, 82)]),
        1: (UO2, UO1, 1, 60, FLAG_HALF_HIGH | FLAG_CLK_INV,
            [act_shift_clocked(UO2, 60, nbits=8, q=1),
             act(OP_REARM, 0, 1, 60)]),
        2: (UO0, UO3, 1, 40, FLAG_CLK_INV,
            [act_shiftin_clocked(4, 40, nbits=8), act(OP_REARM, 0, 1, 40)]),
        3: (4, PIN_NONE, 1, 23, 0,
            [act(OP_LEVEL, 4, 1, 23), act(OP_LEVEL, 4, 0, 29),
             act(OP_REARM, 0, 1, 23)]),
    }
    base, prog, hs = ACT_BASE, [], []
    for ln in range(4):
        pin, ck, mode, d, flags, acts = lanes[ln]
        hs.append(hdr(pin, ck, mode, d, flags, *d_fields(d), base,
                      order=ORDER_MSB))
        prog += acts
        base += len(acts) * ACT_BYTES
    park = base
    prog.append(act(OP_REARM, 0, 0, 500))
    # parked PUSH-PULL on PIN_NONE, as the corpus parks: an open-drain header
    # off the `uio` bank is a load-time CONFIG_ERR (1.6s)
    hs.append(hdr(PIN_NONE, PIN_NONE, 1, 500, 0, 200, 240, park))
    return full_store(join_image(hs, prog))


#: RULING CE1's phase-measurement delays (`--ckhalf`). One constant, because
#: model/v3_table.py registers the image through the SAME call (S1g, 10-22:
#: the image was unregistered, V3-ID stopped both half arms at 34 us, and the
#: CE1 check passed on zero lanes from 10-13 to 10-22).
#: ⛔⛔ R2 (10-23): THE Sm LANE IS FIRST, NOT LAST. `build_ckod` puts lane k on
#: pins 2k / 2k+1, so lane 3 lands on 6/7 -- CS_PIN / MISO_PIN, whose pad the
#: SPI target owns (corpus.PAD_COLLISION). Until 10-23 that lane was d = 470,
#: the Sm point, and its 10-09 "Sm met" reading was taken off that foreign pad.
#: The span point 240, which no mode claim rests on, takes the colliding pair.
#: ⭐ IN REAL TIME (Wilson 11-03; it was (470, 82, 120, 240) at 50 MHz): the
#: Sm point is TWICE Sm's t_LOW floor (its HALF_HIGH high phase d/2 must clear
#: Sm's t_HIGH -- 470 = 2 x 235), the Fm point is `half_fm_delay()` (82 at
#: 50 MHz), and the two span points are 2.4 / 4.8 us.
CKHALF_DELAYS = (2 * _um.cycles(4700), half_fm_delay(),
                 clock.cycles_nominal(2400), clock.cycles_nominal(4800))


def ckhalf_store():
    """The full 256-byte store `--ckhalf` loads -- THE one builder, used by
    model/v3_table.py (its V3 row) and test/corpus.py (its pad-collision
    audit, which scans the image universe and so never saw this scratch image:
    R2, 10-23, why its pins-6/7 lane went undeclared from 10-09)."""
    import pe_isa
    return bytes(pe_isa.full_store(bytes(build_ckod(
        list(CKHALF_DELAYS), flags=FLAG_HALF_HIGH))))


def build_ckod(delays=None, flags=0):
    """OPEN-DRAIN self-clocked lanes at a SPAN of delays -- the F1 instrument.

    ⛔⛔ WHY THIS IMAGE EXISTS, AND IT IS A MEASURED COMPLIANCE FAILURE RATHER
    THAN A HYPOTHETICAL. The post-HIGH park arms on `ck_act & ck_is_high &
    ck_park_en & ~l_mode`, and `ck_act` covers SHIFT as well as SHIFTIN -- so
    EVERY open-drain clocked high phase parks. While the park released the next
    dispatch AT the observed rise, the SCL high phase was the synchroniser
    latency and nothing else: MEASURED FLAT AT 6 CYCLES while the programmed
    delay spanned 13x (9/25/60/120) and t_LOW tracked `d` exactly. UM10204 wants
    t_HIGH >= 13 cycles (Fm+), 30 (Fm), 200 (Sm) at 50 MHz, so the clocked
    scheme met no I2C mode, and no choice of `d` could fix it because the high
    phase was not programmable.

    ⭐ THE FIX (F1) IS UM10204's OWN CLOCK-SYNCHRONISATION RULE: a master counts
    its HIGH period from the moment it SEES SCL high, so the release is
    `rise + d`. With it, t_HIGH tracks `d` (measured d + 4, never below) and is
    stretch-independent.

    ⭐ `build_ckfive` IS THE CONTROL ARM AND IS DELIBERATELY PUSH-PULL: it never
    parks, so its high phase is the programmed delay by a different route. Two
    images in the same bench, differing in ONE header bit, is what makes the
    measurement a comparison rather than a reading.

    ⚠ LIKE `build_five` AND `build_ckfive`, A STRESS IMAGE AND NOT A
    PIN-MAP-LEGAL PROGRAM: it declares four open-drain (data, clock) pairs
    across uio 0..7. Four lanes, not five, because open-drain needs `uio` pins
    and there are eight of them.
    """
    delays = list(CKOD_DELAYS if delays is None else delays)
    prog, headers = [], []
    off, base = ACT_BASE, {}
    for n, d in enumerate(delays):
        base[n] = off
        prog.append(act(OP_SHIFT, 2 * n, SELF_CLOCKED, d, count=7, q=n % 4))
        prog.append(act(OP_REARM, 0, 1, d))
        off += 2 * ACT_BYTES
    idle = off
    prog.append(act(OP_REARM, 0, 0, 500))
    for n, d in enumerate(delays):
        # ⛔ MODE 0 = OPEN-DRAIN, the ONLY difference from `build_ckfive`, and
        # the whole experiment. Open-drain is what arms the park.
        headers.append(hdr(2 * n, 2 * n + 1, 0, min(d, 1023), flags,
                           min(2 * d, 255), min(3 * d, 255), base[n]))
    # the inert fifth lane: `clkpin == pin` makes `clk_real` false, so nothing
    # it runs can be clocked, and a long re-arm keeps it out of the way.
    headers.append(hdr(4, 4, 0, 500, 0, 200, 240, idle))
    return join_image(headers, prog)


#: ⭐⭐ RULING DT-C: Ruling S's must-fire subject, ADMISSIBLE this time.
#: Three self-clocked open-drain lanes on uio 0/1, 2/3, 4/5 (not 6/7, which is
#: the pad override's CS/MISO pair that made ckdense PINMAP) beside two busy
#: push-pull `OP_LEVEL` lanes on uo_out 8/9 with tight EDF keys. The contention
#: comes from the push-pull neighbours, not from W1 binding dense clocked lanes,
#: so the program clears 1.6a (r 22/23/18 against t 30/31/32), d_min = D* and
#: U = 0.583. MEASURED: widest post-HIGH lateness 10/11/13 under its own
#: budgets (17/17/18) and over the light 8 on ALL THREE clocked lanes.
#: Searched, not guessed: of 24 shapes probed, every clocked span below 30/31/32
#: or 26/28/30 broke 1.6a.
CKHEAVY_CLOCKED = [30, 31, 32]
CKHEAVY_PP = [20, 21]
CKHEAVY_PP_DSCHED = 4


def build_ckheavy(ck=None, pp=None, pp_dsched=CKHEAVY_PP_DSCHED):
    """Ruling S's admissible must-fire subject (DT-C); see CKHEAVY_CLOCKED."""
    ck = list(CKHEAVY_CLOCKED if ck is None else ck)
    pp = list(CKHEAVY_PP if pp is None else pp)
    prog, headers, off, base = [], [], ACT_BASE, {}
    for n, d in enumerate(ck):
        base[n] = off
        prog.append(act(OP_SHIFT, 2 * n, SELF_CLOCKED, d, count=7, q=n % 4))
        prog.append(act(OP_REARM, 0, 1, d))
        off += 2 * ACT_BYTES
    for m, d in enumerate(pp):
        base[len(ck) + m] = off
        prog.append(act(OP_LEVEL, UO0 + m, 0, d))
        prog.append(act(OP_LEVEL, UO0 + m, 1, d))
        prog.append(act(OP_REARM, 0, 1, d))
        off += 3 * ACT_BYTES
    for n, d in enumerate(ck):
        headers.append(hdr(2 * n, 2 * n + 1, 0, d, 0, min(2 * d, 255),
                           min(3 * d, 255), base[n]))
    for m, d in enumerate(pp):
        headers.append(hdr(UO0 + m, UO0 + m, 1, d, 0, pp_dsched,
                           pp_dsched + 8, base[len(ck) + m]))
    return join_image(headers, prog)


def build_ckread(d: int = D_FM_SHIPPABLE, sda: int = 2, scl: int = 1):
    """A CLOCKED I2C READ on one open-drain lane -- ruling K's class-8 subject.

    ⛔⛔ WHY IT EXISTS. Ruling K's table (K2) requires every chip-driven SDA
    transition CLASS to be exercised, and every program in the tree was a
    WRITE: none had the master drive an ACK or NACK (a 1-bit clocked SHIFT,
    class 8), and so none had the release that FOLLOWS a master ACK (the next
    byte's clocked SHIFTIN taking SDA back). An empty cell would have been a
    class the hold check never saw -- the same blindness `ckod` (SHIFT-only)
    had to the SHIFTIN release.
    ⇒ address byte (SHIFT 8), the slave's ACK slot (SHIFTIN 1), a data byte in
      (SHIFTIN 8), the master's ACK (SHIFT 1), a second byte in -- whose first
      LOW releases SDA after that ACK -- and the master's NACK (SHIFT 1), then
      STOP. The ACK/NACK bit VALUES come from the host feed, so both a drive
      and a release occur across iterations.
    ⚠ A TIMING SUBJECT, NOT A FRAM TRANSACTION: no peer is addressed, so the
    receives read the pull-up. Layer H measures the CHIP's drives, which do not
    depend on what the peer says.
    """
    prog = []
    base = ACT_BASE
    prog.append(act(OP_START, sda, 0, d))
    prog.append(act_shift_clocked(sda, d, nbits=8))        # address | R
    prog.append(act_shiftin_clocked(sda, d, nbits=1))      # slave ACK slot
    prog.append(act_shiftin_clocked(sda, d, nbits=8))      # data byte in
    prog.append(act_shift_clocked(sda, d, nbits=1))        # master ACK
    prog.append(act_shiftin_clocked(sda, d, nbits=8))      # next byte in
    prog.append(act_shift_clocked(sda, d, nbits=1))        # master NACK
    # ⛔ RULING RC1 / TX8: the NACK is a clocked SHIFT, which leaves SCL
    # HIGH with SDA high (a NACK is a 1), so pulling SDA low now would be a
    # START. SCL low first, then SDA low, SCL high, STOP -- four actions. The
    # bare OP_STOP this had released an already-high SDA: no STOP on the wire.
    prog.append(act(OP_LEVEL, scl, 0, d))
    prog.append(act(OP_LEVEL, sda, 0, d))
    prog.append(act(OP_LEVEL, scl, 1, d))
    prog.append(act(OP_STOP, sda, 1, d))
    prog.append(act(OP_REARM, 0, 1, d))
    park = base + len(prog) * ACT_BYTES
    prog.append(act(OP_REARM, 0, 0, 500))
    # ⛔ RULING RC4: I2C is MSB-first. This took `hdr()`'s LSB default, so
    # every byte this program sent went out bit-reversed.
    headers = [hdr(sda, scl, 0, d, 0, *d_fields(d), base, order=I2C_ORDER)]
    # parked lanes OFF the pad-override pins (CS/MISO), so N1's PINMAP
    # condition has nothing to report
    headers += [hdr(p, p, 0, 500, 0, 200, 240, park) for p in (0, 3, 4, 5)]
    return join_image(headers, prog)


def build_chain(d_tog: int, d_park: int):
    """Two toggling lanes plus THREE lanes parked on CHAINING re-arms at a
    short delay, so the chaining path is exercised often.

    ⛔ WHY A THIRD PROGRAM. `M_BUF_CHAINFLIP` -- swapping on a chaining re-arm,
    whose PC does not advance -- SURVIVED both other images. It is not a
    correctness defect: the flip makes an unfilled slot the head, the refill
    then loads `l_pc` into it, and `l_pc` still points at the SAME action, so
    the buffer-swap invariant is satisfied and the pin behaviour is right. What
    it costs is a needless refill on every park dispatch, which steals shared
    fetch bandwidth from the lanes that are timing-critical.
    ⭐ So it is a JITTER mutant, not a correctness one, and it can only be
    killed DIFFERENTIALLY on a program where parks are frequent enough to
    compete for the port. A park at delay 500 (the default program) dispatches
    8 times in 4,000 cycles and steals nothing.
    """
    # ⭐ THREE toggling lanes, not two: the port has to be busy enough that the
    # bandwidth the mutant wastes is bandwidth something else needed. With two
    # toggling lanes the steady-state stall is 0 for the design AND the mutant,
    # and a differential test between two zeroes measures nothing.
    prog, headers, base = [], [], []
    off = ACT_BASE
    n_tog = 3
    for n in range(n_tog):
        base.append(off)
        prog.append(act(OP_LEVEL, n, 0, d_tog + n))
        prog.append(act(OP_LEVEL, n, 1, d_tog + n))
        prog.append(act(OP_REARM, 0, 1, d_tog + n))
        off += 3 * ACT_BYTES
    # the parked lanes: a CHAINING re-arm (level 0) at a SHORT delay, so they
    # dispatch often and the needless refill actually competes
    lp = off
    prog.append(act(OP_REARM, 0, 0, d_park))
    for n in range(n_tog):
        headers.append(hdr(n, n, 1, d_tog + n, 0,
                           min(2 * (d_tog + n), 255),
                           min(3 * (d_tog + n), 255), base[n]))
    for n in range(n_tog, N_LANES):
        headers.append(hdr(n, n, 0, d_park, 0, min(2 * d_park, 255),
                           min(3 * d_park, 255), lp))
    return join_image(headers, prog)


def build_cfgerr(d: int = 20):
    """1.6s MUST-FIRE: an OPEN-DRAIN lane assigned a `uo_out` pin.

    `uo_out` has no output enable, so an open-drain lane there can never
    release -- it drives low once and sticks. The chip must REFUSE to run this,
    not emulate it, and must say why in the status stream (CONFIG_ERR).
    """
    prog = [act(OP_LEVEL, UO0, 0, d), act(OP_LEVEL, UO0, 1, d),
            act(OP_REARM, 0, 1, d)]
    l0 = ACT_BASE
    lp = l0 + 3 * ACT_BYTES
    prog.append(act(OP_REARM, 0, 0, 500))
    headers = [hdr(UO0, UO0, 0, d, 0, *d_fields(d), l0)]   # mode 0 on uo_out!
    for n in range(1, N_LANES):
        headers.append(hdr(n, n, 0, 500, 0, 200, 240, lp))
    return join_image(headers, prog)


def build_armnone(d: int = 20):
    """A lane that ARMS on the RESERVED INDEX -- the third out-of-range read.

    ⛔⛔ A DELIBERATE REFUSAL IMAGE, STATICALLY (Wilson 11-14, PIN_NONE ruling
    (a)): ARM has no defined meaning on PIN_NONE, so pe_isa REFUSES this image
    (`pin_none_problems`, the table model/gen_op_reads.py generates). Its
    expected outcome moved from the runtime guard to that static refusal; the
    `--armnone` writer asserts it. The silicon guard (`arm_real`) stays, and
    `tb_pinrange +MODE=2` remains its backstop for a store that reaches the
    engine anyway.

    ⛔⛔ THE DEFECT THIS IS FOR. `l_armpin[cur] <= a_pin` is written straight
    from the action's 4-bit pin field with nothing refusing it, and
    `pin_rise[l_armpin[gi]]` / `pin_fall[...]` index a `[N_PINS-1:0]` = [11:0]
    vector. An `OP_ARM` naming 12..15 therefore reads OUT OF RANGE.
    MEASURED before the guard existed: `arm_hit` was X for ALL 198 armed cycles
    of this program, against 0 for the same program arming on a real pin.
    ⚠ `ready` did NOT go X -- the terms it is ANDed with masked it -- so the X
    was never shown to reach the scheduler. The guard went in anyway.

    ⭐ MODE IS PUSH-PULL, and the first draft of this program got it wrong in a
    way worth recording: at mode 0 the 1.6s loader check refuses a clock pin at
    or above `N_UIO`, and PIN_NONE is 15 -- so BOTH the test and its control
    were refused at load with `config_err` and zero dispatches. The control
    failing identically is what showed the probe was wrong rather than the
    design.
    """
    prog, headers = [], []
    off = ACT_BASE
    l0 = off
    seq = [
        act(OP_ARM, PIN_NONE, 0, 200),     # arm on a FALL of a pin that is not
        act(OP_LEVEL, 0, 1, d),            # then move a real pin
        act(OP_LEVEL, 0, 0, d),
        act(OP_REARM, 0, 1, d),
    ]
    prog += seq
    off += len(seq) * ACT_BYTES
    lp = off
    prog.append(act(OP_REARM, 0, 0, 500))
    headers.append(hdr(0, PIN_NONE, 1, d, 0, *d_fields(d), l0))
    for n in range(1, N_LANES):
        headers.append(hdr(n, n, 0, 500, 0, 200, 240, lp))
    return join_image(headers, prog)


def build_pinnone(d: int = 20):
    """A LANE ON THE RESERVED NON-DRIVING INDEX, shifting (ruling (a) item 1).

    ⛔⛔ WHY IT IS A SEPARATE IMAGE FROM `cfgerr_image`. `PINW = 4` addresses
    0..15 while `N_PINS = 12`, so `PIN_NONE = 15` is a legal header value that
    names NO PIN -- and the engine must handle it in three places the coverage
    sweep found at zero:

        pe_engine.v:1158  the header's `pin < N_PINS` guard on the `pin_pp`
                          write. An unguarded write here is the out-of-range
                          `pin_out[12]` class this project has paid for once.
        pe_engine.v:1352  `OP_SHIFT: if (pin_real)` -- the shift must move no
                          pin, and its CLOCK write is the half that was once
                          unguarded.
        pe_engine.v:1446  `OP_SHIFTIN, OP_READBIT: if (pin_real)`.

    ⚠ `build_noop` already puts `PIN_NONE` on an ACTION, which is why the
    `OP_LEVEL/START/STOP` arm at 1339 is covered and these three are not: no
    image had ever put it on a SHIFT, a SHIFTIN, or in a HEADER.

    ⭐ MODE IS PUSH-PULL ON PURPOSE. At `mode = 0` the 1.6s check fires first
    (`pin >= N_UIO`, since 15 >= 8) and `config_err` halts every lane, so the
    dispatch arms would never be reached -- the refusal would mask the very
    paths this image exists to execute. That is a real ordering property of the
    loader, not a quirk of the test.
    """
    prog, headers = [], []
    off = ACT_BASE
    l0 = off
    for _i in range(4):
        prog.append(act(OP_SHIFT, PIN_NONE, 0, d, count=7, q=0))
        off += ACT_BYTES
    prog.append(act(OP_SHIFTIN, PIN_NONE, 0, d, count=8))
    off += ACT_BYTES
    prog.append(act(OP_READBIT, PIN_NONE, 0, d))
    off += ACT_BYTES
    prog.append(act(OP_REARM, 0, 1, d))
    off += ACT_BYTES
    lp = off
    prog.append(act(OP_REARM, 0, 0, 500))
    # the violating lane: header pin AND clock pin both on the reserved index
    headers.append(hdr(PIN_NONE, PIN_NONE, 1, d, 0, *d_fields(d), l0))
    for n in range(1, N_LANES):
        headers.append(hdr(n, n, 0, 500, 0, 200, 240, lp))
    return join_image(headers, prog)


def build_ckdegen(d: int = 20, route: int = 0):
    """A CLOCKED ACTION WITH A ZERO BIT COUNT -- the degenerate refusal.

    ⛔⛔ WHY THIS IMAGE EXISTS. A clocked SHIFTIN with `count = 0` reached
    the engine by accident, from a store corrupted by pushing host bytes while
    PROG was still high, and `clocked_conform` reported "no model entry for
    op=2 cnt=0". Writing the guard turned up a SECOND route: a clocked SHIFT
    with `count = 15`, where `a_cnt + 1` wraps to 0 in the 4-bit field.
    ⛔ A STATIC REFUSAL ONLY COVERS PROGRAMS WE ASSEMBLE. A corrupted store
    reaches the engine anyway, so the silicon answer is defined: the lane
    HALTS and the existing `config_err` sticky is set -- no new status bit,
    and an illegal state is an ERROR rather than silent success.
    ⭐ THIS IMAGE IS THAT BEHAVIOUR'S MUST-FIRE, and it is DELIBERATELY
    DEGENERATE: `model/gate_degenerate_fields.py` lists it by name, because a
    gate that failed on it would be refusing the test that proves the refusal.
    ⛔⛔ ONE ROUTE PER IMAGE, AND THE FIRST VERSION GOT THIS WRONG. It put
    both routes on two lanes of one program, and only the FIRST was ever
    reached: `config_err` gates dispatch for the WHOLE ENGINE
    (`ST_IDLE: if (primed && !config_err && winner_v)`), so the moment lane 0
    was refused nothing dispatched again -- measured as ONE writeback in the
    entire run, with lane 1 still live because it never ran at all.
    ⭐ THAT IS ALSO A CORRECTION TO HOW THE REFUSAL WAS DESCRIBED: the halt
    is ENGINE-WIDE through the `config_err` dispatch gate, and clearing
    `l_live` for the offending lane is belt-and-braces on top of it.
    ⇒ `route = 0` is the clocked SHIFTIN at count 0; `route = 1` is the
      clocked SHIFT at count 15 whose `count + 1` wraps. Two images, two arms.
    """
    prog, headers = [], []
    off = ACT_BASE
    l0 = off
    if route == 0:
        prog.append(act(OP_SHIFTIN, 2, SELF_CLOCKED, d, count=0))
    else:
        prog.append(act(OP_SHIFT, 2, SELF_CLOCKED, d, count=15, q=0))
    off += ACT_BYTES
    prog.append(act(OP_REARM, 0, 1, d))
    off += ACT_BYTES
    lp = off
    prog.append(act(OP_REARM, 0, 0, 500))
    # the offending lane needs a REAL clock pin DISTINCT from its data pin, or
    # the action is not clocked at all and the degeneracy never arises
    headers.append(hdr(2, 1, 0, d, 0, *d_fields(d), l0))
    for n in range(1, N_LANES):
        headers.append(hdr(n + 2, n + 2, 0, 500, 0, 200, 240, lp))
    return join_image(headers, prog)


#: ⛔⛔ THE THREE D4 POINTS, AND THE BOUNDARY IS STATED ONCE. `hold_bound.bound()`
#: reads `SDA_HOLD` out of `src/pe_engine.v`; these offsets are the only numbers
#: written here, so moving the hold moves the images with it.
#: ⇒ `at` and `under` must be REFUSED, `over` must RUN. A one-sided must-fire
#:   would pass against a guard written `d < SDA_HOLD`, which lets the data land
#:   on the same cycle the next phase dispatches -- the hold fits and `t_SU;DAT`
#:   is zero, which is why the RTL compares `<=`.
CKHOLD_POINTS = {"at": 0, "under": -1, "over": 1}


def build_ckhold(offset: int = 0):
    """A clocked OPEN-DRAIN byte at `SDA_HOLD + offset` -- D1's must-fire.

    ⛔⛔ LEGAL IN EVERY OTHER FIELD, WHICH IS THE WHOLE POINT (ruling D6). The
    lane names a real clock pin DISTINCT from its data pin (so 1.6x cannot
    fire), both pins are inside `uio` (so 1.6s cannot fire), the count is 7 for
    a full byte (so `ck_degen` cannot fire) and the receive lanes are absent
    (so `pin_real` cannot fire). The ONLY thing that can refuse this program is
    the delay -- so when the bench sees `config_err`, the delay is what caused
    it. `model/gate_degenerate_fields.py` enforces that mechanically rather
    than trusting this docstring.
    ⚠ THE PARKED LANES ARE PUSH-PULL ON `PIN_NONE` HERE, unlike
    `build_ckdegen`'s. They run `OP_REARM` only, so their pin and mode are
    don't-cares -- and that is exactly why they are pinned to the RESERVED
    non-driving index instead of to consecutive real pins. ⛔ THE FIRST VERSION
    USED `n + 2`, which put the last filler lane on pin 6 (CS_PIN) and made
    `corpus.audit_pad_collisions` report all three images; the lane drives
    nothing, so the collision was a don't-care -- but a must-fire image should
    not rest on a don't-care STAYING one, and PIN_NONE says "drives nothing" in
    the field rather than in a comment.
    """
    d = hold_bound.bound() + offset
    if d < 1:
        raise ValueError("SDA_HOLD + %d is %d; an image needs a delay >= 1"
                         % (offset, d))
    prog, headers = [], []
    off = ACT_BASE
    l0 = off
    # a whole byte, self-clocked, on the open-drain pair
    prog.append(act(OP_SHIFT, 2, SELF_CLOCKED, d, count=7, q=0))
    off += ACT_BYTES
    prog.append(act(OP_REARM, 0, 1, d))
    off += ACT_BYTES
    lp = off
    prog.append(act(OP_REARM, 0, 0, 500))
    headers.append(hdr(2, 1, 0, d, 0, min(2 * d, 255), min(3 * d, 255), l0))
    for _n in range(1, N_LANES):
        headers.append(hdr(PIN_NONE, PIN_NONE, 1, 500, 0, 200, 240, lp))
    return join_image(headers, prog)


def build_census(d: int = 25):
    """A program that executes ALL EIGHT opcodes on the RTL.

    ⛔⛔ WHY THIS IS NOT THE SAME AS THE GOLDEN MODEL'S COVERAGE.
    `model/gate_reverse_trace.py` runs the S1 census on an executable ISA
    semantics and exercises all 8 opcodes -- which settles "is any opcode
    unneeded by the required protocols". It settles NOTHING about the RTL:
    `gate_cj_bounds` derives C_max for all 8 action types and measures it on
    TWO, because the default smoke program only uses LEVEL and re-arm. A model
    exercising an opcode is not the silicon exercising it.
    ⇒ This image makes the RTL execute every opcode, so the per-opcode C
    measurement covers 8 of 8 instead of 2 of 8.

    ⚠ IT IS A COVERAGE PROGRAM, NOT A PROTOCOL. The opcodes run in an order
    chosen to reach them all, not to speak UART or I2C -- so its pin waveform
    means nothing and only the per-opcode service times should be read from it.
    Claiming otherwise would be the "exact answer to the wrong question" shape.
    """
    prog, headers, base = [], [], []
    off = ACT_BASE
    # lane 0 walks the OUTPUT-side opcodes; lane 1 the INPUT-side ones. Two
    # lanes because a single live lane makes the scheduler degenerate and the
    # dispatch path is part of what C measures.
    seq0 = [(OP_LEVEL, UO0, 0), (OP_LEVEL, UO0, 1), (OP_SHIFT, UO0, 0),
            (OP_START, UO0, 1), (OP_STOP, UO0, 0), (OP_REARM, 0, 1)]
    seq1 = [(OP_SHIFTIN, UO1, 0), (OP_READBIT, UO1, 0), (OP_ARM, UO1, 0),
            (OP_REARM, 0, 1)]
    for seq in (seq0, seq1):
        base.append(off)
        for op, pin, lvl in seq:
            # count 8 only where the op reads a bit count (Wilson 11-14: zero in
            # every field the op does not read -- test/op_reads.json)
            prog.append(act(op, pin, lvl, d,
                            count=8 if op in (OP_SHIFT, OP_SHIFTIN) else 0))
            off += ACT_BYTES
    lp = off
    prog.append(act(OP_REARM, 0, 0, 500))
    # ⛔⛔ LANE 0's CLOCK PIN IS NOT ITS DATA PIN, AND IT USED TO BE. This
    # image runs OP_SHIFT on lane 0, and OP_SHIFT writes the data pin and then
    # the CLOCK pin, clock second -- so with `clkpin == pin` the clock write
    # overwrites the data bit with `a_lvl` and every 1 bit is lost. The engine
    # now REFUSES that combination (1.6x: sticky CONFIG_ERR, lane halted), so
    # this image would not run at all.
    # ⚠ IT WAS HARMLESS UNTIL TWO THINGS CHANGED TOGETHER: nothing had ever
    # fed the host channel, so the shift register was always all-zero and
    # losing the 1 bits changed nothing; and nothing refused the program. The
    # per-opcode C measurement this image exists for was taken in that state.
    # ⭐ LANE 1 KEEPS `clkpin == pin` DELIBERATELY: it runs SHIFTIN, READBIT
    # and ARM, none of which touch the clock pin, so the alias is a don't-care
    # there -- and leaving it is what keeps the 1.6x refusal SCOPED rather than
    # a blanket rule. `build_five` relies on the same scope.
    headers.append(hdr(UO0, UO2, 1, d, 0, *d_fields(d), base[0]))
    headers.append(hdr(UO1, UO1, 1, d + 1, 0, *d_fields(d), base[1]))
    for n in range(2, N_LANES):
        headers.append(hdr(n, n, 0, 500, 0, 200, 240, lp))
    return join_image(headers, prog)


def build_half(d: int = 24):
    """RULING 1's MUST-FIRES: two HALF-DUPLEX lanes, TX and RX on one lane.

    ⛔⛔ THE PROGRAM SHAPE IS THE POINT, AND IT IS NOT THE OBVIOUS ONE.
    `OP_SHIFT` drives the data pin AND the clock pin in one dispatch, and it
    ADVANCES THE TX POINTER. So a bit period built from two SHIFTs -- one per
    clock edge, which is what `corpus.py` does -- consumes TWO payload bits per
    protocol bit, and the byte on the wire is not the byte that was pushed.
    ⭐ THE CLOCK CAN BE DECOUPLED FROM THE SHIFT with the opcodes that already
    exist: `OP_LEVEL` reaches `l_clkpin` NOWHERE -- the clock pin is written in
    the `OP_SHIFT` arm and in no other -- so pointing an `OP_LEVEL` at the
    clock pin as its own `a_pin` moves the clock WITHOUT shifting. One bit is
    then:
        SHIFT(data, level=0)   data bit out, clock LOW   -- advances TX
        LEVEL(clkpin, 1)       clock HIGH                -- no shift
    which is one shift per bit, data changing while the clock is low. That is
    the correct framing for both I2C and SPI mode 0.
    ⚠ IT COSTS TWO ACTIONS PER BIT, so a bit period is 2*d cycles. At d >= D*
    = 20 that is <= 1.25 MHz for SPI and comfortably inside 400 kHz for I2C.
    A THREE-action bit (adding a separate receive sample) needs d = 17 for
    1 MHz, which is BELOW D* and therefore inadmissible -- see the round's
    record for what that closes.

    lane 0 -- I2C-SHAPED WRITE THEN ACK READ (open-drain SDA/SCL on uio):
        8 x [ SHIFT(SDA, lvl=0, clk=SCL, q=0, cnt=7), LEVEL(SCL, 1) ]
        LEVEL(SCL, 0), SHIFTIN(SDA, cnt=8), LEVEL(SCL, 1)   -- release + sample
        REARM
    lane 1 -- SPI-MASTER-SHAPED WRITE THEN READ (push-pull on uo_out):
        8 x [ SHIFT(MOSI, lvl=0, clk=SCLK, q=1, cnt=7), LEVEL(SCLK, 1) ]
        8 x [ LEVEL(SCLK, 0), SHIFTIN(MISO, cnt=8), LEVEL(SCLK, 1) ]
        REARM

    ⭐ THE TWO LANES NAME DIFFERENT QUEUES (0 and 1), so `pe_asm`'s
    queue-ownership rule is satisfied and the two TX streams are separable at
    the pins.
    ⚠ PROTOCOL-SHAPED, NOT A CERTIFIED PROTOCOL. There is no START/STOP
    condition and no addressing: the claims this image supports are about the
    PLUMBING -- that a pushed byte reaches the wire, that a sampled byte
    reaches the host, and that neither direction corrupts the other.
    """
    prog, headers, base = [], [], []
    off = ACT_BASE
    # ---- lane 0: I2C-shaped, SDA = uio[2], SCL = uio[1] ----------------
    base.append(off)
    seq0 = []
    for _b in range(8):
        seq0.append(act(OP_SHIFT, 2, 0, d, count=7, q=0))
        seq0.append(act(OP_LEVEL, 1, 1, d))
    seq0.append(act(OP_LEVEL, 1, 0, d))
    seq0.append(act(OP_SHIFTIN, 2, 0, d, count=8))
    seq0.append(act(OP_LEVEL, 1, 1, d))
    seq0.append(act(OP_REARM, 0, 1, d))
    prog += seq0
    off += len(seq0) * ACT_BYTES
    # ---- lane 1: SPI-master-shaped, MOSI = uo_out[2], SCLK = uo_out[1],
    #      MISO = uio[0] ------------------------------------------------
    base.append(off)
    seq1 = []
    for _b in range(8):
        seq1.append(act(OP_SHIFT, 10, 0, d, count=7, q=1))
        seq1.append(act(OP_LEVEL, 9, 1, d))
    for _b in range(8):
        seq1.append(act(OP_LEVEL, 9, 0, d))
        seq1.append(act(OP_SHIFTIN, 0, 0, d, count=8))
        seq1.append(act(OP_LEVEL, 9, 1, d))
    seq1.append(act(OP_REARM, 0, 1, d))
    prog += seq1
    off += len(seq1) * ACT_BYTES
    lp = off
    prog.append(act(OP_REARM, 0, 0, 500))
    # lane 0 open-drain on uio (a releasable bank, as the pin map requires);
    # lane 1 push-pull on uo_out. Both name a clock pin DISTINCT from the data
    # pin, which 1.6x requires of any shifting lane.
    headers.append(hdr(2, 1, 0, d, 0, *d_fields(d), base[0]))
    headers.append(hdr(10, 9, 1, d, 0, *d_fields(d), base[1]))
    for n in range(2, N_LANES):
        headers.append(hdr(4, 4, 0, 500, 0, 200, 240, lp))
    return join_image(headers, prog)


def build_i2cframe(d: int = 62, sda: int = 2, scl: int = 1, nbytes: int = 2):
    """A FULL I2C WRITE TRANSACTION, for a foreign decoder to adjudicate.

        S | 1010 000 0 | A | data | A | P

    ⛔⛔ WHY A FOREIGN DECODER AND NOT ANOTHER ASSERTION. Every I2C claim this
    project has made is same-hand: our engine against our own peer model
    (`fram_i2c.v` says so in its own header) and our own benches. `sigrok`'s
    `i2c` protocol decoder is code written from the standard by people who have
    never seen this design, so it can disagree in ways nothing here can.

    THE FRAMING, built from the opcodes that exist:
      START   `OP_START(SDA, 0)` pulls SDA low while SCL is still released
              high -- which IS a start condition -- then SCL goes low.
      a bit   `OP_SHIFT(SDA, lvl=0, clk=SCL)` puts the data bit on SDA and
              takes SCL LOW in one dispatch, then `OP_LEVEL(SCL, 1)` releases
              SCL high. Data changes only while SCL is low, as I2C requires.
              ⭐ TWO ACTIONS PER BIT AND ONE SHIFT PER BIT -- the clock is
              decoupled from the shift because `l_clkpin` is written in the
              `OP_SHIFT` arm and nowhere else, so an `OP_LEVEL` aimed at SCL
              moves the clock without consuming a payload bit.
      ACK     SCL low, `OP_SHIFTIN(SDA)` RELEASES SDA so the peer can pull it,
              SCL high (the acknowledge is now on the wire), SCL low.
      STOP    SDA low, SCL high, then `OP_STOP(SDA, 1)` releases SDA so it
              RISES while SCL is high.

    ⭐ EVERY TRANSACTION, THE FIRST INCLUDED, CARRIES THE HOST'S BYTES
    (silicon fix #8). The first transaction used to carry address 0x00 -- the
    lane's reset byte went out first, a General Call -- and the host pattern
    was arranged [data, addr, data, addr] so that later transactions were
    valid. That workaround is removed: the bench pushes [addr, data, ...] in
    wire order (`tb_i2c`), and `tb_tx` asserts the first byte is the host's.

    ⚠ OPEN-DRAIN IS WHAT MAKES THIS LEGAL AT ALL. Both pins are on `uio`,
    declared `MODE_OD`, so a 1 is a RELEASE and the peer may pull low at the
    same time -- which is what an ACK is. A push-pull lane here would fight the
    peer on every acknowledge.
    """
    prog, headers = [], []
    off = ACT_BASE
    base = off
    seq = []
    seq.append(act(OP_START, sda, 0, d))        # SDA low, SCL still high = S
    seq.append(act(OP_LEVEL, scl, 0, d))        # SCL low
    # ⭐ `nbytes` IS THE TRANSACTION LENGTH, and it is a parameter because the
    # MB85RC256V needs FOUR bytes for a real write -- `S | dev | A | addrhi |
    # A | addrlo | A | data | A | P`. At `nbytes = 2` this is the original
    # certified frame (dev + one byte), which the sigrok gate and
    # `docs/SPEC_V4_I2C_CERTIFIED.md` both pin; at 4 it is the full write
    # that finally reaches the peer's `P_ALO` and `P_WDATA` phases.
    for _byte in range(nbytes):                 # dev, [addrhi, addrlo,] data
        for _b in range(8):
            seq.append(act(OP_SHIFT, sda, 0, d, count=7, q=0))
            seq.append(act(OP_LEVEL, scl, 1, d))
        seq.append(act(OP_LEVEL, scl, 0, d))    # SCL low before releasing SDA
        seq.append(act(OP_SHIFTIN, sda, 0, d, count=8))   # release + sample
        seq.append(act(OP_LEVEL, scl, 1, d))    # SCL high: the ACK is on air
        seq.append(act(OP_LEVEL, scl, 0, d))    # SCL low
    seq.append(act(OP_LEVEL, sda, 0, d))        # SDA low with SCL low
    seq.append(act(OP_LEVEL, scl, 1, d))        # SCL high
    seq.append(act(OP_STOP, sda, 1, d))         # SDA released = P
    seq.append(act(OP_REARM, 0, 1, d))
    prog += seq
    off += len(seq) * ACT_BYTES
    lp = off
    prog.append(act(OP_REARM, 0, 0, 500))
    # ⭐ ORDER_MSB (ruling 1): I2C is MSB-first, and the lane now SAYS so in
    # its header rather than relying on the host to pre-reverse every byte.
    # The engine reverses at the load into `l_tx`, so the host pushes the
    # device address 0xA0 AS ITSELF and the wire carries 0xA0 MSB-first.
    # ⚠ BEFORE THIS BIT EXISTED the program had to push 0x05 -- the reversal --
    # and sigrok read the 7-bit address as 0x50 either way, which is exactly
    # how the engine's LSB-first order stayed invisible.
    headers.append(hdr(sda, scl, 0, d, 0, *d_fields(d), base,
                       order=ORDER_MSB))
    for n in range(1, N_LANES):
        headers.append(hdr(4, 4, 0, 500, 0, 200, 240, lp))
    img = join_image(headers, prog)
    return img


def build_rxfast(d: int = 24):
    """THE RX-DROP MUST-FIRE: complete a received byte faster than the serial
    link can carry one away.

    ⛔ THE LINK'S PAYLOAD SLOT IS 48 CYCLES: the serialiser shifts one bit per
    TWO cycles, a frame is 12 bits, and `status_turn` forces a status frame
    after every payload frame. `rx_pend` is ONE DEEP, so a second `rx_push`
    inside that window sets `rx_drop_sticky` and the byte is GONE.
    ⭐ `count = 1` MAKES THE RATE ARBITRARY: the RX byte-complete fires at
    `rx_bitp == a_cnt - 1`, so at `a_cnt = 1` it fires on EVERY sample and a
    "byte" completes once per SHIFTIN dispatch -- once per `d` cycles. At
    `d = 24` that is one completion per 24 cycles against a 48-cycle slot, so
    roughly half of them must be lost, and the flag must say so.
    ⚠ THE BYTES ARE NONSENSE BY CONSTRUCTION -- one sample is not a byte. That
    is deliberate and declared: this program exists to exercise the PENDING
    REGISTER's overflow behaviour, not to receive data. What is asserted is
    that the loss is REPORTED and that the surviving payload is intact.
    """
    prog, headers, base = [], [], []
    off = ACT_BASE
    base.append(off)
    seq = []
    for _b in range(8):
        seq.append(act(OP_SHIFTIN, 0, 0, d, count=1))
    seq.append(act(OP_REARM, 0, 1, d))
    prog += seq
    off += len(seq) * ACT_BYTES
    lp = off
    prog.append(act(OP_REARM, 0, 0, 500))
    # MISO = uio[0] as an input; the lane needs a clock pin distinct from its
    # data pin only if it SHIFTS (1.6x), and this lane only shifts IN.
    headers.append(hdr(0, 1, 1, d, 0, *d_fields(d), base[0]))
    for n in range(1, N_LANES):
        headers.append(hdr(4, 4, 0, 500, 0, 200, 240, lp))
    return join_image(headers, prog)


def build_tx_badclk(d: int = 12):
    """1.6x's MUST-FIRE: a SHIFT lane whose clock pin IS its data pin.

    ⛔ The program the engine must refuse. One lane, eight SHIFTs drawing from
    queue 0, with `clkpin == pin` -- so the clock write would overwrite every
    data bit with `a_lvl`. The chip sets sticky CONFIG_ERR and halts the lane
    instead of transmitting corrupted bytes.
    ⚠ A GUARD THAT HAS ONLY EVER BEEN SEEN TO PASS HAS UNKNOWN STRENGTH, which
    is why this image exists rather than a comment: `tb_tx +BADCLK=1` runs it
    and requires the refusal, and `M_SHIFT_CLK_ALIAS` removes the refusal and
    must make that run fail.
    """
    prog, headers, base = [], [], []
    off = ACT_BASE
    base.append(off)
    for _i in range(8):
        prog.append(act(OP_SHIFT, UO0, 0, d, count=7, q=0))
        off += ACT_BYTES
    prog.append(act(OP_REARM, 0, 1, d))
    off += ACT_BYTES
    lp = off
    prog.append(act(OP_REARM, 0, 0, 500))
    headers.append(hdr(UO0, UO0, 1, d, 0, *d_fields(d), base[0]))
    for n in range(1, N_LANES):
        headers.append(hdr(n, n, 0, 500, 0, 200, 240, lp))
    return join_image(headers, prog)


def build_tx(d0: int = 12, d1: int = 13, cnt: int = 7):
    """T5.1 -- TWO TX LANES DRAWING FROM DIFFERENT HOST QUEUES.

    ⛔⛔ THE HOST DATA CHANNEL HAS NEVER BEEN DRIVEN BY ANY BENCH. `pe_isa`
    has carried `host_pushes` since the channel was built, and nothing in
    `test/` calls it -- so every `OP_SHIFT` the suite has ever executed found
    `host_valid = 0` and took the UNDERRUN branch. The census image runs SHIFT,
    which is how `gate_cj_bounds` measures C on 8 of 8 opcodes; it has never
    run SHIFT with a BYTE IN THE QUEUE. The path from a queue to a wire was
    built, encoded in the ISA, and unexercised.
    ⇒ This program is the first one that can carry payload, and the claim it
      exists to test is the ORDERING one: with two TX-consuming lanes active,
      consumption order is the EDF dispatch interleave, so a host cannot
      predict which lane takes the next byte. Per-lane queues are what make
      that safe, and `tb_tx.v` is what shows it.

    THE SHAPE. Each lane loops eight SHIFTs then re-arms, and names its OWN
    queue:
        lane 0:  8 x SHIFT(pin=UO0, count=cnt, q=0), REARM(d0)   clk = UO2
        lane 1:  8 x SHIFT(pin=UO1, count=cnt, q=1), REARM(d1)   clk = UO3

    ⛔⛔ THE CLOCK PIN MUST DIFFER FROM THE DATA PIN, AND THE FIRST VERSION OF
    THIS PROGRAM GOT IT WRONG IN A WAY NOTHING WOULD HAVE FLAGGED. `OP_SHIFT`
    drives BOTH pins in one ST_DRIVE -- `pin_out[a_pin] <= l_data[cur][0]` and
    then `pin_out[l_clkpin[cur]] <= a_lvl` -- and the clock write comes SECOND.
    With `clkpin == pin` (which `build_census` and `build_five` both declare,
    harmlessly, because they only use OP_LEVEL) the clock assignment OVERWRITES
    the data bit with `a_lvl`. At `a_lvl = 0` every 1 bit becomes a 0: exactly
    8 lost bits per lane here, which is exactly the number of 1s in each
    queue's payload.
    ⚠ NOTHING REFUSES SUCH A PROGRAM. The wire carries a well-formed frame of
    the wrong data, which is the silent-corruption class -- and it had never
    been reachable before, because until T5.1 nothing in the suite had ever
    shifted a real byte. ⇒ Reported as a candidate load-time condition; NOT
    fixed here, because adding an admissibility rule is a ruling.

    ⭐ `count = 7`, NOT 8, AND THE OFF-BY-ONE IS THE POINT. The byte load fires
    at `l_bitp[cur] == a_cnt` and resets `l_bitp` to 0, so with `cnt = 7` the
    pointer walks 0..7 -- EIGHT drives -- and the load lands on the eighth. At
    `cnt = 8` it would walk 0..8 and emit a ninth, padding bit per byte, which
    would show up as a byte-alignment failure that looked like a tag bug.

    ⚠ THE FIRST BYTE OUT OF EACH LANE IS ZERO, by construction and not by
    accident: `l_data` resets to 0 and the first load happens at the END of the
    first eight drives. So the stream is `00` then the pushed bytes in order,
    and a bench that expected the pushed bytes immediately would fail for a
    reason that has nothing to do with queues.

    ⚠ `d0 != d1` SO THE LANES INTERLEAVE RATHER THAN RACE. Equal delays would
    keep them phase-locked and dispatching in a fixed index order every time,
    which is the easy case; one cycle of difference makes the interleave drift
    and exercises the ordering claim at many phases in one run.
    """
    prog, headers, base = [], [], []
    off = ACT_BASE
    lanes = ((UO0, UO2, d0, 0), (UO1, UO3, d1, 1))
    for n, (pin, _clk, d, q) in enumerate(lanes):
        base.append(off)
        for _i in range(8):
            prog.append(act(OP_SHIFT, pin, 0, d, count=cnt, q=q))
            off += ACT_BYTES
        prog.append(act(OP_REARM, 0, 1, d))
        off += ACT_BYTES
    lp = off
    prog.append(act(OP_REARM, 0, 0, 500))
    # mode = 1 (push-pull): `uo_out` has no enable, so open-drain there is the
    # 1.6s violation. UO0..UO3 are `uo_out` pins, so push-pull is the only legal
    # class and this program is pin-map legal -- unlike `build_five`.
    # ⭐ DATA AND CLOCK ON DIFFERENT PINS, which is also how a real SPI lane is
    # configured (MOSI + SCK). See the docstring for what happens otherwise.
    for n, (pin, clk, d, q) in enumerate(lanes):
        headers.append(hdr(pin, clk, 1, d, 0, *d_fields(d), base[n]))
    for n in range(2, N_LANES):
        headers.append(hdr(n, n, 0, 500, 0, 200, 240, lp))
    return join_image(headers, prog)


def build_edge(timeout: int, d1: int = 12, arm_pin: int = 0,
               arm_edge: int = 0):
    """A REACTIVE lane: arm on a peer edge, then move a pin.

    lane 0:  ARM(arm_pin, edge=arm_edge, dly=timeout)
             LEVEL(UO0, 1, d1)        <- dispatches AT the edge (see note)
             LEVEL(UO0, 0, d1)        <- at edge + d1
             REARM(level=1, d1)       <- loop, re-arms for the next frame
    lanes 1-4: parked on a chaining re-arm.

    `timeout = 0` encodes NO TIMEOUT (wait indefinitely), which is how UART-rx
    idles between frames.

    ⛔⛔ A SPEC GAP THIS EXPOSES, FLAGGED NOT PAPERED OVER. The rebase sets
    `l_timestamp := now` at the edge, so the FIRST action after ARM dispatches
    AT the edge. UART-rx needs its first sample at `edge + half`, and there is
    nowhere to put that offset: ARM's delay field is the TIMEOUT, and a delay
    only takes effect at an action's WRITEBACK, so it delays the NEXT action
    rather than its own. The ISA has no pure-delay opcode -- the census's
    p_uart_rx lists only (ARM, SHIFTIN, READBIT) and assumed "centred by the
    lane's phase" was free. It is not. Needs a ruling: a pure-delay opcode, a
    no-op LEVEL as the idiom, or a rebase of `now + offset`.
    ⭐ The must-fire below does NOT depend on resolving it: varying the edge's
    phase and requiring `t_out - t_edge` to be CONSTANT proves the anchor is the
    edge, whatever the offset turns out to be.
    """
    prog, headers = [], []
    l0 = ACT_BASE
    prog.append(act(OP_ARM, arm_pin, arm_edge, timeout))
    prog.append(act(OP_LEVEL, UO0, 1, d1))
    prog.append(act(OP_LEVEL, UO0, 0, d1))
    prog.append(act(OP_REARM, 0, 1, d1))
    lp = l0 + 4 * ACT_BYTES
    prog.append(act(OP_REARM, 0, 0, 500))
    headers.append(hdr(UO0, UO0, 1, d1, 0, 2 * d1, 3 * d1, l0))
    for n in range(1, N_LANES):
        headers.append(hdr(n, n, 0, 500, 0, 200, 240, lp))
    return join_image(headers, prog)




def build_noop(timeout: int, half: int, d1: int = 12, arm_pin: int = 0,
               noop_pin: int = PIN_NONE):
    """The HALF-BIT OFFSET IDIOM: ARM -> no-op(delay=half) -> first sample.

    ⭐ WHY IT IS EXACT. The edge rebase sets `l_timestamp := now`, so the first
    action after ARM dispatches AT the edge -- but a UART receiver needs its
    first sample at `edge + half`. ARM's delay field is the TIMEOUT, and a delay
    only takes effect at an action's WRITEBACK (so it delays the NEXT action,
    not its own). Hence a no-op carrying `half`.
    ⭐⭐ And Ruling 2 is what makes the landing exact: writeback adds to the
    STORED timestamp, so the sample lands at `t_edge + half` HOWEVER LATE the
    no-op itself is serviced. The no-op's own service jitter never reaches the
    grid.

    `noop_pin` exists to build the BAD program: a no-op that names the lane's
    ARM pin -- a real INPUT -- instead of the reserved index. That one drives
    against the peer and must show up as X on the resolved bus, which is the
    contention class 1.6r closed on MISO.
    """
    prog, headers = [], []
    l0 = ACT_BASE
    prog.append(act(OP_ARM, arm_pin, 0, timeout))        # arm on FALL
    prog.append(act(OP_LEVEL, noop_pin, 0, half))        # the NO-OP: half a bit
    prog.append(act(OP_LEVEL, UO0, 0, d1))               # "first sample"
    prog.append(act(OP_LEVEL, UO0, 1, d1))
    prog.append(act(OP_REARM, 0, 1, d1))
    lp = l0 + 5 * ACT_BYTES
    prog.append(act(OP_REARM, 0, 0, 500))
    headers.append(hdr(UO0, UO0, 1, d1, 0, 2 * d1, 3 * d1, l0))
    for n in range(1, N_LANES):
        headers.append(hdr(n, n, 0, 500, 0, 200, 240, lp))
    return join_image(headers, prog)


def _spi_premise_gate(img, label):
    """⭐ WILSON 11-15 CALL 4 (agent 2's model/spi_premise, ac9547d): an image with an
    SPI-target lane is checked against its master's SCK premise (PICO_SPI_SCK). While the
    premise is `assumed` the margins are REPORTED and nothing is refused; once the Pico's
    capture makes it measured, a negative margin is a problem and the image is not written.
    Returns True when the image may be written."""
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                    "..", "model"))
    import spi_premise
    probs, info = spi_premise.check(img, pid="PICO_SPI_SCK")
    for ln, v in sorted((info.get("lanes") or {}).items()):
        print("  spi_premise %s lane %s: %s" % (label, ln, v))
    for pr in probs:
        print("*** spi_premise %s: %s" % (label, pr))
    return not probs


def build_b3b(arm: str):
    """B3b, THE CONTENTION ARM -- the SPI target beside the shipped lanes.

    Every lane is its SHIPPED builder, unmodified except for the TX queue its
    SHIFTs name (one queue per shifting lane, `pe_asm` ruling 1):
      0 SPI target, mode 0, queue 0, T_ext 50 (1 MHz) declared at build
      1 SPI master 1 MHz (d 25, MSB, one 2-out/1-in frame), queue 1
      2 I2C write (`i2c_fram_write`), queue 2 -- arm "a": the shipped d 70
        and header; arm "b": d 45 with D_sched = D_tol = 15, the deadline the
        A2 envelope table gives I2C, which ranks it ABOVE the SPI target
      3 UART-tx 115200 (T = uart_tx.T_NOMINAL: 434 at 50 MHz, 521 at 60), queue 3
      4 UART-rx 115200 (T = uart_rx.T_NOMINAL)
    Arm "bnoi2c" is arm "b" with lane 2 removed: the interferer must-fire.
    Arm "a3" is arm "a" with the SPI target in mode 3 (the other CPHA).
    ⭐ The A2 numbers these arms are scored against (r 6 on "a", 9 on "b",
    6 on "bnoi2c") are DERIVED by the runner from the image, never typed.
    """
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                    "..", "model"))
    import pe_proto
    import uart_tx
    import uart_rx
    from corpus import (P_M_SCLK, P_M_MOSI, P_M_CS, P_M_MISO, P_SCL, P_SDA)

    def on_queue(acts, q):
        return [tuple(a[:4]) + (q,) + tuple(a[5:]) if a[0] == OP_SHIFT
                else tuple(a) for a in acts]

    if arm not in ("a", "a3", "b", "bnoi2c"):
        raise SystemExit("--b3b takes a, a3, b or bnoi2c; got %r" % arm)
    shipped = arm in ("a", "a3")
    tg = pe_proto.SPITarget(mode=3 if arm == "a3" else 0, sck=4, mosi_pin=5)
    spi = pe_proto.SPI(P_M_MOSI, P_M_SCLK, P_M_CS, P_M_MISO, d=SPI_1MHZ_D,
                       order=pe_proto.ORDER_MSB)
    # arm "b"'s 45 / 15 is the A2 RECORD's I2C row (50 MHz, clock.A2_TARGET):
    # a scheduling stress shaped by that table, a cycle count on purpose
    i2d = D_FM_SHIPPABLE if shipped else 45
    i2l, i2h, _ = pe_proto.i2c_fram_write(d=i2d, sda=P_SDA, scl=P_SCL)
    i2hdr = list(i2h[0])
    if not shipped:
        i2hdr[4], i2hdr[5] = 15, 15
    # ⭐ THE TARGET'S 115200 (Wilson 11-03): a typed 434 here outlived the
    # 60 MHz move, and the bench's peer (at uart_rx.T_NOMINAL) then read every
    # frame one push late -- the b3b arms' UART-rx red, 11-03
    txl, txh = uart_tx.lanes_headers(T=uart_tx.T_NOMINAL)
    rxl, rxh = uart_rx.lanes_headers(T=uart_rx.T_NOMINAL)
    lanes = {0: on_queue(tg.program(), 0),
             1: on_queue(spi.transactions([(2, 1)]), 1),
             2: on_queue(i2l[0], 2),
             3: on_queue(txl[0], 3),
             4: rxl[0]}
    hdrs = {0: tg.header(), 1: spi.header(), 2: tuple(i2hdr), 3: txh[0],
            4: rxh[0]}
    if arm == "bnoi2c":
        del lanes[2], hdrs[2]
    return pe_proto.image(lanes, hdrs, t_ext=tg.t_ext())


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    if "--all" in sys.argv:
        # ⛔⛔ EVERY IMAGE THE SUITE LOADS, WITH ITS ARGUMENTS RECORDED HERE.
        # `tb_edge` reads `noop_image_h19.hex` and NO COMMAND IN THE REPO
        # PRODUCED IT -- it was made by hand and then gitignored, so the suite
        # depended on an artefact with no recipe. Regenerating the images after
        # an encoder change duly broke must-fire 5b, because the half values are
        # a DIFFERENTIAL (19 - 7 = 12) and nothing said so.
        # ⇒ One target rebuilds all of them, and the arguments are the record.
        specs = [
            ([], "default smoke", "smoke_image.hex"),
            (["--census"], "all 8 opcodes", "census_image.hex"),
            (["--cfgerr"], "1.6s violation", "cfgerr_image.hex"),
            # ⭐ the reserved non-driving index, on a SHIFT and in a HEADER --
            # three arms the coverage sweep found at zero. `build_noop` only
            # ever put PIN_NONE on an OP_LEVEL action.
            (["--pinnone"], "lane on the reserved index, shifting",
             "pinnone_image.hex"),
            # ⭐ the THIRD out-of-range read: an OP_ARM on the reserved index,
            # which put X into `arm_hit` for every armed cycle.
            (["--armnone"], "OP_ARM on the reserved index",
             "armnone_image.hex"),
            # ⭐ the DEGENERATE CLOCKED COUNT, both routes to it: a clocked
            # SHIFTIN at count 0, and a clocked SHIFT at count 15 where
            # count + 1 wraps to 0 in the 4-bit field.
            (["--ckdegen"], "clocked zero bit count (both routes)",
             "ckdegen_image.hex"),
            (["--ckdegen"], "... the wrapping SHIFT route",
             "ckdegen2_image.hex"),
            # ⭐ the saturation base for the clocked `C` re-measurement
            (["--ckfive"], "five SELF-CLOCKED lanes at the shipped delays",
             "ckfive_image.hex"),
            # ⭐ F1: open-drain clocked lanes at a SPAN of delays, so the high
            # phase can be shown to TRACK `d` rather than to equal it once.
            (["--ckod"], "open-drain self-clocked lanes, delay span",
             "ckod_image.hex"),
            # ⭐ RULING K: the clocked READ -- master ACK/NACK (class 8) and the
            # release that follows it, which no write program exercises.
            (["--ckread"], "clocked I2C read: master ACK/NACK + release",
             "ckread_image.hex"),
            # ⭐⭐ D4: THE SDA-HOLD BOUNDARY, THREE POINTS, ONE PER IMAGE.
            # `at` and `under` must be REFUSED and `over` must RUN, so the
            # bench sees the boundary from both sides rather than only from
            # the side that happens to pass.
            # ckdense: the A2 STRESS image since DT-B (fails 1.6a under W1);
            # no longer ruling S's subject.
            (["--ckdense"], "open-drain clocked lanes, DENSE span (stress)",
             "ckdense_image.hex"),
            # ⭐ ruling S's must-fire subject since DT-C: ADMISSIBLE, and
            # heavier than `corpus_i2c`, so the lighter bound fails on it.
            (["--ckheavy"], "clocked OD lanes beside busy PP lanes (S, DT-C)",
             "ckheavy_image.hex"),
            (["--ckhold"], "clocked open-drain at d = SDA_HOLD (refused)",
             "ckhold_at_image.hex"),
            (["--ckhold"], "... at d = SDA_HOLD - 1 (refused)",
             "ckhold_under_image.hex"),
            (["--ckhold"], "... at d = SDA_HOLD + 1 (runs)",
             "ckhold_over_image.hex"),
            # ⭐ the FULL MB85RC256V write -- four bytes, so the peer reaches
            # P_ALO and P_WDATA and a byte actually lands in its memory. The
            # certified 2-byte frame stays exactly as it was.
            # ⭐ dev + BOTH address bytes, which reaches the peer's P_ALO.
            # ⛔ A fourth byte (a COMPLETE write, landing in P_WDATA) would be
            # 291 bytes against a 256-byte store -- see the --i2caddr block.
            (["--i2caddr"], "I2C dev+addrhi+addrlo (reaches P_ALO)",
             "i2caddr_image.hex"),
            (["--five"] + [str(x) for x in FIVE_STRESS],
             "5-lane refill load (the run_mutants stress set)",
             "five_image.hex"),
            (["--chain", "12", "40"], "chaining re-arm", "chain_image.hex"),
            (["--stress", "25", "31"], "single-buffer stress", "stress_image.hex"),
            # ⭐ v2 primitive 1: THE BRANCH SWEEP ARMS (Wilson 10-27, the pattern
            # every primitive follows) -- branch_corpus's braw33_contend4, and the
            # same image with W = BR_W_MIN - 1 packed past the encoder (the
            # dispatch refusal: config_err, the lane halted).
            (["--branch", "ok"], "BRANCH_BIT, W = 33, 4 branchers",
             "branch_image.hex"),
            (["--branch", "wbad"], "BRANCH_BIT with W = 31 (refused at dispatch)",
             "branch_wbad_image.hex"),
            # v2 primitive 2: CMP_BRANCH, both corpus images (bit order; mask/inv)
            (["--branch", "cmp_order"], "CMP_BRANCH, LSB + MSB lanes, same byte",
             "branch_cmp_order_image.hex"),
            (["--branch", "cmp_mask"], "CMP_BRANCH, high-nibble/inv + ignore-bit-0",
             "branch_cmp_mask_image.hex"),
            (["--branch", "cmp_lo"], "CMP_BRANCH, the low-nibble mode",
             "branch_cmp_lo_image.hex"),
            # v2 primitive 2 bundle 2: LOOP, five contending lanes, n = 1 2 3 7 255
            (["--branch", "loop"], "LOOP, five lanes, n = 1 / 2 / 3 / 7 / 255",
             "branch_loop_image.hex"),
            # v2 PIT chunk 1: the SNIFF images (wire mask 0x00 / 0x03) and the
            # stimuli tb_pit plays, from test/run_pit_capture.py's own CASES
            (["--pit", "image", "00"], "PIT SNIFF image, mask 0x00 (all wires)",
             "pit_mask00_image.hex"),
            (["--pit", "image", "03"], "PIT SNIFF image, mask 0x03",
             "pit_mask03_image.hex"),
            (["--pit", "stim", "spi0"], "PIT stimulus: SPI mode 0 (stops FULL)",
             "pit_spi0.stim"),
            (["--pit", "stim", "fast_overrun"], "PIT stimulus: 2 wires, 1 edge/cycle (stops OVERRUN)",
             "pit_fast_overrun.stim"),
            (['--pit', 'stim', 'long_gap'], "PIT stimulus: an idle line, two gaps past 0xFFFF (saturates)",
             "pit_long_gap.stim"),
            # Wilson 10-29: the budget stop -- a quiet bus that must END on 2^12 cycles
            (["--pit", "image", "00", "12"], "PIT SNIFF image, mask 0x00, budget 2^12 cycles",
             "pit_mask00_b12_image.hex"),
            (["--pit", "stim", "quiet_budget"], "PIT stimulus: a quiet bus (three edges, then nothing)",
             "pit_quiet_budget.stim"),
            # v2 PIT chunk 2: stage 0's branches -- the I2C bus, the ambiguity pass
            # (two chip selects), the floor's median refusal, the failing signature
            (["--pit", "stim", "i2c"], "PIT stimulus: I2C (stage 0's I2C branch)", "pit_i2c.stim"),
            (["--pit", "stim", "twin2cs"], "PIT stimulus: CPOL-1 SPI, two chip selects (AMBIGUOUS)",
             "pit_twin2cs.stim"),
            (["--pit", "stim", "floor_edge"], "PIT stimulus: one wire on the rate floor", "pit_floor_edge.stim"),
            (["--pit", "stim", "mosi_cs_offpin"], "PIT stimulus: MOSI + CS, SCK off the pins",
             "pit_mosi_cs_offpin.stim"),
            (["--pit", "image", "00", "14"], "PIT SNIFF image, mask 0x00, budget 2^14 cycles",
             "pit_mask00_b14_image.hex"),
            (["--pit", "image", "00", "11"], "PIT SNIFF image, mask 0x00, budget 2^11 cycles",
             "pit_mask00_b11_image.hex"),
            # coverage arms (10-29): the second FRAME pass, k = 0, the empty walk
            (["--pit", "stim", "frame2"], "PIT stimulus: CPOL-0 SPI, a 2-edge CS, a stray wire",
             "pit_frame2.stim"),
            (["--pit", "stim", "k0"], "PIT stimulus: one wire 3, 3, 3, 2 cycles apart (k = 0)", "pit_k0.stim"),
            (["--pit", "stim", "empty"], "PIT stimulus: a silent bus (the budget ends it empty)",
             "pit_empty.stim"),
            (["--pit", "image", "00", "9"], "PIT SNIFF image, mask 0x00, budget 2^9 cycles",
             "pit_mask00_b9_image.hex"),
            (["--pit", "image", "00", "10"], "PIT SNIFF image, mask 0x00, budget 2^10 cycles",
             "pit_mask00_b10_image.hex"),
            # Nate 10-29: plugging into a bus ALREADY mid-transfer
            (["--pit", "stim", "midstream"], "PIT stimulus: SPI joined mid-byte (CS low, SCK high)",
             "pit_midstream.stim"),
            (["--pit", "image", "00", "13"], "PIT SNIFF image, mask 0x00, budget 2^13 cycles",
             "pit_mask00_b13_image.hex"),
            # Wilson 11-04: budget bit 5 set (b = 33), the spi0 stimulus, stops FULL
            (["--pit", "image", "00", "33"], "PIT SNIFF image, mask 0x00, budget 2^33 cycles",
             "pit_mask00_b33_image.hex"),
            (["--edge", "200", "0", "edge_image"], "timeout 200, FALL", "edge_image.hex"),
            (["--edge", "0", "0", "edge_image_noto"], "no timeout, FALL", "edge_image_noto.hex"),
            (["--edge", "0", "1", "edge_image_rise"], "no timeout, RISE", "edge_image_rise.hex"),
            (["--noop", "0", "7", "noop_image"], "half = 7", "noop_image.hex"),
            (["--noop", "0", "19", "noop_image_h19"],
             "half = 19 (5b pairs with 7: difference 12)",
             "noop_image_h19.hex"),
            (["--noop", "0", "7", "bad"], "no-op on a real input pin", "noop_image_bad.hex"),
            # ⭐ T5.1: the first image in the suite that can carry HOST PAYLOAD.
            (["--tx", "12", "13"], "two TX lanes on queues 0 and 1",
             "tx_image.hex"),
            (["--txbadclk"], "1.6x violation: SHIFT with clkpin == pin",
             "tx_badclk_image.hex"),
            (["--half", "24"], "two half-duplex lanes: TX then RX on one lane",
             "half_image.hex"),
            (["--rxfast", "24"], "RX faster than the payload slot",
             "rxfast_image.hex"),
            (["--i2cframe", "62"], "a full I2C write: S | addr | A | data | A | P",
             "i2cframe_image.hex"),
            # ⭐ THE SPI-TARGET WITNESS (Wilson 10-18): all four modes at
            # 1 MHz, MISO out; and the MOSI-capture variant (mode 0, 500 kHz).
            (["--sptgt", "0"], "SPI target, mode 0 (MISO, T_ext 50)",
             "sptgt_m0_image.hex"),
            (["--sptgt", "1"], "SPI target, mode 1 (MISO, T_ext 50)",
             "sptgt_m1_image.hex"),
            (["--sptgt", "2"], "SPI target, mode 2 (MISO, T_ext 50)",
             "sptgt_m2_image.hex"),
            (["--sptgt", "3"], "SPI target, mode 3 (MISO, T_ext 50)",
             "sptgt_m3_image.hex"),
            (["--sptgt", "0", "mosi"], "SPI target, mode 0 + MOSI capture (T_ext 100)",
             "sptgt_mosi_image.hex"),
            # ⭐ B3b, THE CONTENTION ARM (Wilson 10-20): the SPI target beside
            # the four other shipped lanes. A = shipped rates (the claim arm);
            # B = I2C at the ENVELOPE's deadline (d 45, D_sched/D_tol 15), the
            # worst case A2 certifies; B without I2C = the interferer must-fire.
            (["--b3b", "a"], "B3b arm A: five lanes at shipped rates",
             "b3b_a_image.hex"),
            (["--b3b", "a3"], "B3b arm A, SPI target in mode 3",
             "b3b_a3_image.hex"),
            (["--b3b", "b"], "B3b arm B: I2C at the envelope deadline",
             "b3b_b_image.hex"),
            (["--b3b", "bnoi2c"], "B3b arm B with the I2C lane removed",
             "b3b_bnoi2c_image.hex"),
        ]
        import hashlib
        import subprocess
        rc = 0
        manifest = []
        for args, why, _out in specs:
            r = subprocess.run([sys.executable, __file__] + args,
                               capture_output=True, text=True,
                               encoding="utf-8", errors="replace")
            ok = r.returncode == 0
            rc |= 0 if ok else 1
            print("  %-46s %-44s %s"
                  % (" ".join(args) or "(default)", why,
                     "ok" if ok else "*** FAILED"))
        # ⛔⛔ THE CORPUS IS REGENERATED HERE, BEFORE IT IS HASHED. The manifest
        # pins `corpus_*.hex` too, but they come from `corpus.py`; run in the
        # other order (this, then corpus.py) the manifest hashed the PREVIOUS
        # corpus bytes. That is exactly what shipped in 9ebcaeb -- all five
        # corpus hashes stale after the store filler changed -- and nothing in
        # CI compares the manifest, so it read as pinned. One command now
        # writes every artefact it pins.
        r = subprocess.run([sys.executable, os.path.join(here, "corpus.py")],
                           capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
        rc |= 0 if r.returncode == 0 else 1
        print("  %-46s %-44s %s" % ("corpus.py", "the trace corpus (hashed "
                                    "below)", "ok" if r.returncode == 0
                                    else "*** FAILED"))
        # ⛔⛔ THE TRACKED IMAGES OTHER GENERATORS OWN (Wilson 11-03). Four of
        # these went stale at the 60 MHz move BECAUSE they were outside this
        # manifest; test/gate_tracked_images.py now holds every tracked image
        # to "pinned here or exempt with a reason". Made here, by their own
        # recipe, and hashed below with that recipe named.
        external = [
            (["onewire.py", "tt", "onewire_image.hex"], "onewire_image.hex"),
            (["onewire.py", "fpga", "onewire_fpga_image.hex"],
             "onewire_fpga_image.hex"),
            (["uart_rx.py", "uart_rx_image.hex"], "uart_rx_image.hex"),
            (["uart_tx.py", "uart_tx_image.hex"], "uart_tx_image.hex"),
            (["uart_tx.py", "uart_tx_busy_image.hex", "busy"],
             "uart_tx_busy_image.hex"),
            # 12-20: UART-tx beside four lanes doing real protocol work
            # (variant tx2s, the generator's default), run by run_uarttx
            (["uart_tx_real.py", "uart_tx_real_image.hex"],
             "uart_tx_real_image.hex"),
            (["run_wirefeed_mf.py", "--write"], "ws2812_sub3_rearm21.hex"),
            # F1.5 (Wilson 11-09): the FPGA board's UART images, native v2,
            # T from the board's clock -- no longer exempt as "v1, no recipe"
            (["uart_rx.py", "../fpga/images/uart_rx_board.hex", "board"],
             "../fpga/images/uart_rx_board.hex"),
            (["uart_rx.py", "../fpga/images/uart_rx_board_nostop.hex", "board", "-",
              "nostop"], "../fpga/images/uart_rx_board_nostop.hex"),
            # 11-15: the USB device board image of record (agent 2, 53b37db/57e96cf),
            # written --require-cert with its stamp sidecar. Its two manifest lines were
            # added by hand, so CI's regeneration dropped them (gate_tracked_images red on
            # f90b4b7); the recipe now lives here, and both outputs are pinned.
            (["../fpga/sim/gen_usbdev_fpga.py", "../fpga/images/usbdev_fpga.hex"],
             "../fpga/images/usbdev_fpga.hex"),
            (["../fpga/sim/gen_usbdev_fpga.py", "../fpga/images/usbdev_fpga.hex"],
             "../fpga/images/usbdev_fpga.hex.cert.json"),
        ]
        for argv, _outfn in external:
            a = list(argv)
            # outputs are named relative to test/
            a = [a[0]] + [os.path.join(here, x) if x.endswith(".hex") else x
                          for x in a[1:]]
            r = subprocess.run([sys.executable, os.path.join(here, a[0])] + a[1:],
                               capture_output=True, text=True, cwd=os.path.dirname(here),
                               encoding="utf-8", errors="replace")
            rc |= 0 if r.returncode == 0 else 1
            print("  %-46s %-44s %s" % (" ".join(argv), "tracked, its own recipe",
                                        "ok" if r.returncode == 0 else "*** FAILED"))
        # ⭐⭐ THE MANIFEST. Each reserved artefact is pinned by hash NEXT TO THE
        # RECIPE THAT MAKES IT, and the file is TRACKED -- so a recipe change
        # shows up as a diff in review, and an artefact that comes out
        # differently on another machine or tool version is visible too.
        # ⛔ WHY IT REPLACES COMPARING AGAINST THE OLD COPY ON DISK: the clean
        # room first compared regenerated content with the file it had just
        # quarantined, and "found" a difference that was the OLD copy's fault --
        # the stale file was only a valid reference if it was authoritative,
        # which is exactly what was in question. A tracked hash has provenance;
        # a file sitting in the tree does not.
        # ⛔ BUILT FROM THE SPEC LIST, NOT A DIRECTORY SCAN. A scan has to
        # GUESS which recipe made which file, and guessed wrong for most of
        # them -- eleven of seventeen lines read "# ?", which is the half of
        # the manifest that matters. Each spec already knows its output.
        def _sha(fn):
            with open(os.path.join(here, fn), "rb") as fh:
                return hashlib.sha256(fh.read()).hexdigest()

        for args, _why, outfn in specs:
            if os.path.isfile(os.path.join(here, outfn)):
                manifest.append("%s  %s  # make_smoke_image.py %s"
                                % (_sha(outfn), outfn,
                                   " ".join(args) or "(default)"))
        # the corpus images have their own generator, named as theirs
        for fn in sorted(os.listdir(here)):
            if fn.startswith("corpus_") and fn.endswith(".hex"):
                manifest.append("%s  %s  # corpus.py" % (_sha(fn), fn))
        for argv, outfn in external:
            manifest.append("%s  %s  # %s" % (_sha(outfn), outfn, " ".join(argv)))
        # ⭐⭐ THE TOOLCHAIN HEADER. A hash that disagrees on another machine
        # is either a recipe change (the finding) or a different tool building
        # the same recipe (not one), and the hashes alone cannot tell those
        # apart -- which makes "re-pin the hash" the cheap way out of a red
        # gate, and launders a real recipe change through a toolchain excuse.
        # Recording the versions next to the hashes is what separates them;
        # `clean_room.py` prints stored vs live on any mismatch.
        import toolchain
        tc = toolchain.header_lines()
        mpath = os.path.join(here, "artefacts.sha256")
        with open(mpath, "w", encoding="ascii", newline=chr(10)) as fh:
            fh.write("# GENERATED by make_smoke_image.py --all. Tracked on"
                     + chr(10))
            fh.write("# purpose: a recipe change must show as a diff here, in"
                     + chr(10))
            fh.write("# the same commit. sha256  artefact  # recipe" + chr(10))
            fh.write("# the toolchain that built these hashes:" + chr(10))
            for ln in tc:
                fh.write(ln + chr(10))
            for ln in manifest:
                fh.write(ln + chr(10))
        print()
        print("  manifest: %d artefacts pinned -> %s" % (len(manifest), mpath))
        for ln in tc:
            print("    %s" % ln)
        if any(ln.endswith(toolchain.MISSING) for ln in tc):
            print("    ⚠ a tool probed as MISSING -- the header records that"
                  " reading rather than omitting the line, so a manifest")
            print("      written without the full toolchain cannot read as"
                  " though it had one.")
        return rc
    if "--noop" in sys.argv:
        # --noop <timeout> <half> [bad] -- `bad` points the no-op at the arm pin
        k = sys.argv.index("--noop")
        to, half = int(sys.argv[k + 1]), int(sys.argv[k + 2])
        arg4 = sys.argv[k + 3] if len(sys.argv) > k + 3 else ""
        bad = arg4 == "bad"
        img = build_noop(to, half, noop_pin=(0 if bad else PIN_NONE))
        # ⭐ an explicit BASENAME, so `noop_image_h19.hex` has a command
        name = ("noop_image_bad" if bad
                else (arg4 if arg4 else "noop_image"))
        out = os.path.join(here, name + ".hex")
        write_image(out, img)
        print("%s (timeout=%d half=%d noop_pin=%d), %d bytes -> %s"
              % (name, to, half, 0 if bad else PIN_NONE, len(img), out))
        return 0
    if "--edge" in sys.argv:
        # --edge <timeout> [edge_polarity] [basename]
        # ⭐ THREE VARIANTS, because the four must-fires need different stimuli:
        #   edge_image       timeout=200, arm on FALL  -> rebase + timeout
        #   edge_image_noto  timeout=0,   arm on FALL  -> no edge, no release
        #   edge_image_rise  timeout=0,   arm on RISE  -> I2C clock stretch
        k = sys.argv.index("--edge")
        to = int(sys.argv[k + 1])
        pol = int(sys.argv[k + 2]) if len(sys.argv) > k + 2 else 0
        name = sys.argv[k + 3] if len(sys.argv) > k + 3 else "edge_image"
        img = build_edge(to, arm_edge=pol)
        out = os.path.join(here, name + ".hex")
        write_image(out, img)
        print("edge image (timeout=%d), %d bytes -> %s" % (to, len(img), out))
        return 0
    if "--i2caddr" in sys.argv:
        # ⛔⛔ THREE BYTES, NOT FOUR, AND THE REASON IS THE STORE DEPTH. A
        # complete MB85RC256V write is `S | dev | A | addrhi | A | addrlo | A |
        # data | A | P` -- FOUR bytes -- and this framing costs exactly
        # `51 + 60n` bytes: 30 of header plus 3 x (20n + 7) action bytes, at 20
        # actions per byte (8 bits x 2 actions, plus 4 for the acknowledge).
        #   n = 2 -> 171   the certified frame
        #   n = 3 -> 231   dev + both address bytes; reaches P_ALO
        #   n = 4 -> 291   A COMPLETE WRITE, AND IT DOES NOT FIT: the store is
        #                  256 bytes (AW = 8, and AW = 9 was rejected on area)
        # ⇒ So `P_WDATA` -- a byte actually landing in the peer's memory --
        # is OUT OF REACH with this idiom, and that is a ruling, not a bug.
        img = build_i2cframe(nbytes=3)
        out = os.path.join(here, "i2caddr_image.hex")
        write_image(out, img)
        print("i2c dev+addrhi+addrlo image (reaches P_ALO; a 4th byte would be "
              "291 bytes > 256), %d bytes -> %s" % (len(img), out))
        return 0
    if "--ckfive" in sys.argv:
        img = build_ckfive([25, 45, 120, 434, 60])
        out = os.path.join(here, "ckfive_image.hex")
        write_image(out, img)
        print("ckfive image (five self-clocked lanes), %d bytes -> %s"
              % (len(img), out))
        return 0
    if "--ckhold" in sys.argv:
        for _nm, _off in sorted(CKHOLD_POINTS.items()):
            _i = build_ckhold(_off)
            _o = os.path.join(here, "ckhold_%s_image.hex" % _nm)
            write_image(_o, _i)
            print("ckhold %-6s d = SDA_HOLD%+d = %d, %d bytes -> %s"
                  % (_nm, _off, hold_bound.bound() + _off, len(_i), _o))
        return 0
    if "--ckdense" in sys.argv:
        _i = build_ckod(CKDENSE_DELAYS)
        _o = os.path.join(here, "ckdense_image.hex")
        write_image(_o, _i)
        print("ckdense image (A2 stress image, delays %s), %d bytes -> %s"
              % (CKDENSE_DELAYS, len(_i), _o))
        return 0
    if "--ckheavy" in sys.argv:
        _i = build_ckheavy()
        _o = os.path.join(here, "ckheavy_image.hex")
        write_image(_o, _i)
        print("ckheavy image (S must-fire subject, clocked %s beside PP %s), "
              "%d bytes -> %s" % (CKHEAVY_CLOCKED, CKHEAVY_PP, len(_i), _o))
        return 0
    if "--ckread" in sys.argv:
        img = build_ckread()
        out = os.path.join(here, "ckread_image.hex")
        write_image(out, img)
        print("ckread image (a clocked I2C read: master ACK/NACK, ruling K), "
              "%d bytes -> %s" % (len(img), out))
        return 0
    if "--cemodes" in sys.argv:
        # ⭐ RULINGS CE1 + CE2, FOR THE COVERAGE SWEEP (`benchset` tb_cktx):
        # both lane mode bits in one program, so the swept bench reaches the
        # HALF_HIGH and CLK_INV logic. ⛔ A `probe_` BASE ONLY.
        k = sys.argv.index("--cemodes")
        base = sys.argv[k + 1] if len(sys.argv) > k + 1 else ""
        if not base.startswith("probe_"):
            print("--cemodes needs a probe_ base name, got %r" % base)
            return 1
        img = build_cemodes()
        out = os.path.join(here, base + ".hex")
        write_image(out, img)
        print("cemodes image (HALF_HIGH + CLK_INV lanes), %d bytes -> %s"
              % (len(img), out))
        return 0
    if "--ckhalf" in sys.argv:
        # ⭐ RULING CE1: the F1 instrument with every lane HALF_HIGH, for the
        # phase measurement (`phases_run.sh`, judged by `gate_um10204`). 82 is
        # the Fm point (run_ckack's derived d); 470 an Sm point (d/2 + sync
        # clears Sm's 200-cycle t_HIGH). Every d/2 >= D* = 20.
        # ⛔ A `probe_` BASE ONLY: a generated measurement input, never tracked.
        k = sys.argv.index("--ckhalf")
        base = sys.argv[k + 1] if len(sys.argv) > k + 1 else ""
        if not base.startswith("probe_"):
            print("--ckhalf needs a probe_ base name, got %r" % base)
            return 1
        delays = list(CKHALF_DELAYS)
        img = build_ckod(delays, flags=FLAG_HALF_HIGH)
        out = os.path.join(here, base + ".hex")
        write_image(out, img)
        # a CLOCKED scratch image: its provenance for test/sim_run.py
        import sim_run
        sim_run.scratch_image("make_smoke_image --ckhalf", out)
        print("ckhalf image (open-drain self-clocked, HALF_HIGH, delays %s), "
              "%d bytes -> %s" % (delays, len(img), out))
        return 0
    if "--ckod" in sys.argv:
        img = build_ckod()
        out = os.path.join(here, "ckod_image.hex")
        write_image(out, img)
        print("ckod image (open-drain self-clocked, delays %s), %d bytes -> %s"
              % (CKOD_DELAYS, len(img), out))
        return 0
    if "--ckdegen" in sys.argv:
        for _r, _nm in ((0, "ckdegen_image.hex"), (1, "ckdegen2_image.hex")):
            _i = build_ckdegen(route=_r)
            write_image(os.path.join(here, _nm), _i)
            print("ckdegen route %d -> %s (%d bytes)" % (_r, _nm, len(_i)))
        return 0
    if "--ckdegen-unused" in sys.argv:
        img = build_ckdegen()
        out = os.path.join(here, "ckdegen_image.hex")
        write_image(out, img)
        print("ckdegen image (clocked action with a zero bit count), "
              "%d bytes -> %s" % (len(img), out))
        return 0
    if "--armnone" in sys.argv:
        img = build_armnone()
        # ⛔ Wilson 11-14: a STATIC refusal image -- pe_isa must refuse it, by
        # the PIN_NONE table and by nothing else (one image, one refusal)
        import pe_isa as _I
        why = _I.branch_problems(img)
        if why != _I.pin_none_problems(img) or not why:
            print("*** armnone: expected exactly pe_isa's PIN_NONE refusal, got %s" % why)
            return 1
        print("armnone: statically refused by pe_isa -- %s" % why[0])
        out = os.path.join(here, "armnone_image.hex")
        write_image(out, img)
        print("armnone image (OP_ARM on the reserved index), %d bytes -> %s"
              % (len(img), out))
        return 0
    if "--pinnone" in sys.argv:
        img = build_pinnone()
        # ⛔ Wilson 11-14: SHIFT / SHIFTIN / READBIT have no defined meaning on
        # PIN_NONE, so this too is a STATIC pe_isa refusal image now
        import pe_isa as _I
        if not _I.pin_none_problems(img):
            print("*** pinnone: pe_isa's PIN_NONE table no longer refuses it")
            return 1
        out = os.path.join(here, "pinnone_image.hex")
        write_image(out, img)
        print("pinnone image (lane on the reserved index, shifting), "
              "%d bytes -> %s" % (len(img), out))
        return 0
    if "--sptgt" in sys.argv:
        # ⭐ THE SPI-TARGET WITNESS IMAGES (Wilson 10-18; build plan B3/B4):
        # pe_proto.SPITarget -- MISO out, one bit per SCK change-edge --
        # assembled with its T_ext DECLARED (the master's claimed clock: 50
        # cycles at 1 MHz; 100 for the MOSI-capture variant, witnessed at
        # 500 kHz). Pins: SCK uio[4], MOSI uio[5]; CS and MISO are the
        # silicon's own (project.v CS_PIN / MISO_PIN).
        k = sys.argv.index("--sptgt")
        mode = int(sys.argv[k + 1])
        mosi = len(sys.argv) > k + 2 and sys.argv[k + 2] == "mosi"
        sys.path.insert(0, os.path.join(os.path.dirname(here), "model"))
        import pe_proto
        tg = pe_proto.SPITarget(mode=mode, sck=4, mosi_pin=5, mosi=mosi)
        img = pe_proto.image({0: tg.program()}, {0: tg.header()},
                             t_ext=tg.t_ext(500_000 if mosi else 1_000_000))
        name = ("sptgt_mosi_image.hex" if mosi
                else "sptgt_m%d_image.hex" % mode)
        if not _spi_premise_gate(img, name):
            return 1
        out = os.path.join(here, name)
        write_image(out, img)
        print("SPI-target image, mode %d%s, %d bytes -> %s"
              % (mode, " + MOSI" if mosi else "", len(img), out))
        return 0
    if "--b3b" in sys.argv:
        arm = sys.argv[sys.argv.index("--b3b") + 1]
        img = build_b3b(arm)
        # ⭐ WILSON 11-15 CALL 1: the UART pre-ARM spacing, generated (agent 2's
        # uart_spacing). ready=None until item 1b exists: b3b does not certify under any
        # spacing today, so the plan applies 0 (bytes unchanged). Once 1b lands, pass
        # ready = {0: the SPI ARMs' successors} (agent 2, 11-15).
        import uart_spacing
        img, _plan = uart_spacing.space(img, ready=None)
        if not _spi_premise_gate(img, "b3b_%s" % arm):
            return 1
        out = os.path.join(here, "b3b_%s_image.hex" % arm)
        write_image(out, img)
        print("B3b image, arm %s, %d bytes -> %s" % (arm, len(img), out))
        return 0
    if "--cfgerr" in sys.argv:
        img = build_cfgerr()
        out = os.path.join(here, "cfgerr_image.hex")
        write_image(out, img)
        print("cfgerr image (1.6s violation), %d bytes -> %s" % (len(img), out))
        return 0
    if "--census" in sys.argv:
        img = build_census()
        out = os.path.join(here, "census_image.hex")
        write_image(out, img)
        print("census image (all 8 opcodes), %d bytes -> %s" % (len(img), out))
        return 0
    if "--chain" in sys.argv:
        k = sys.argv.index("--chain")
        img = build_chain(int(sys.argv[k + 1]), int(sys.argv[k + 2]))
        out = os.path.join(here, "chain_image.hex")
        write_image(out, img)
        print("chain image, %d bytes -> %s" % (len(img), out))
        return 0
    if "--five-dl" in sys.argv:
        # a2/dstar: `--five-dl d0..d4 s0..s4 [base]` -- build_five with the EDF deadlines given
        k = sys.argv.index("--five-dl")
        delays = [int(x) for x in sys.argv[k + 1:k + 6]]
        dsched = [int(x) for x in sys.argv[k + 6:k + 11]]
        img = build_five_dl(delays, dsched)
        base = (sys.argv[k + 11] if len(sys.argv) > k + 11
                and not sys.argv[k + 11].startswith("-") else "probe_five_dl")
        out = os.path.join(here, base + ".hex")
        write_image(out, img)
        print("five-lane image %s, deadlines %s, %d bytes -> %s" % (delays, dsched, len(img), out))
        return 0
    if "--five" in sys.argv:
        k = sys.argv.index("--five")
        delays = [int(x) for x in sys.argv[k + 1:k + 6]]
        img = build_five(delays)
        # ⛔⛔ AN OPTIONAL BASENAME, SO PROBES CANNOT WRITE A RESERVED NAME.
        # The J investigation swept dozens of delay sets through this flag and
        # every one landed on `five_image.hex` -- the name the suite's own
        # recipe owns -- so the tree was left holding arm C's program under the
        # stress image's name, and the clean room caught it only afterwards.
        # Same root as the earlier `cj_measured.txt` clobber.
        # ⭐ Experiments pass `probe_*`, which `.gitignore` covers; reserved
        # names belong to generators and the manifest.
        base = (sys.argv[k + 6] if len(sys.argv) > k + 6
                and not sys.argv[k + 6].startswith("-") else "five_image")
        out = os.path.join(here, base + ".hex")
        write_image(out, img)
        print("five-lane image %s, %d bytes -> %s" % (delays, len(img), out))
        return 0
    if "--i2cframe" in sys.argv:
        k = sys.argv.index("--i2cframe")
        dd = int(sys.argv[k + 1]) if len(sys.argv) > k + 1 else 62
        img = build_i2cframe(dd)
        out = os.path.join(here, "i2cframe_image.hex")
        write_image(out, img)
        print("i2c frame image d=%d, %d bytes -> %s"
              % (dd, len(img), out))
        return 0
    if "--pindiv" in sys.argv:
        # ⭐ RULING PN4 / CI4 -- `run_cktx`'s pin-diversity program, written
        # for the coverage sweep (`benchset` tb_cktx `gen`). Its lane 1 is the
        # ONLY push-pull clocked receive with a `uio` clock, i.e. the only
        # stimulus for the K = 1 arm of silicon fix #3b's capture slot.
        # ⛔ A `probe_` BASE ONLY: this is a generated image, never tracked.
        k = sys.argv.index("--pindiv")
        base = sys.argv[k + 1] if len(sys.argv) > k + 1 else ""
        if not base.startswith("probe_"):
            print("--pindiv needs a probe_ base name, got %r" % base)
            return 1
        import run_cktx
        out = os.path.join(here, base + ".hex")
        run_cktx.pindiv_image(out)
        print("pindiv image -> %s" % out)
        return 0
    if "--rxfast" in sys.argv:
        k = sys.argv.index("--rxfast")
        dd = int(sys.argv[k + 1]) if len(sys.argv) > k + 1 else 24
        # ⛔⛔ A BASE NAME, BECAUSE A SWEEP MUST NOT WRITE A TRACKED IMAGE.
        # `run_rxbw.py` rebuilds this image once per swept `d` and the path
        # was CONSTANT, so the tracked `rxfast_image.hex` was left holding
        # the LAST sweep point -- d = 64 -- under a manifest entry that says
        # `--rxfast 24`. It was committed that way: the clean room had run
        # BEFORE the sweep and validated the d = 24 file, and the sweep
        # clobbered it afterwards.
        # ⭐ The standing rule is that probes write only to `probe_*` names;
        # giving the sweep a base makes that possible rather than hoped for.
        base = (sys.argv[k + 2] if len(sys.argv) > k + 2
                and not sys.argv[k + 2].startswith("-") else "rxfast_image")
        img = build_rxfast(dd)
        out = os.path.join(here, base + ".hex")
        write_image(out, img)
        print("rxfast image d=%d, %d bytes -> %s" % (dd, len(img), out))
        return 0
    if "--half" in sys.argv:
        k = sys.argv.index("--half")
        dd = int(sys.argv[k + 1]) if len(sys.argv) > k + 1 else 24
        img = build_half(dd)
        out = os.path.join(here, "half_image.hex")
        write_image(out, img)
        print("half-duplex image d=%d, %d bytes -> %s"
              % (dd, len(img), out))
        return 0
    if "--txbadclk" in sys.argv:
        img = build_tx_badclk()
        out = os.path.join(here, "tx_badclk_image.hex")
        write_image(out, img)
        print("tx badclk image, %d bytes -> %s" % (len(img), out))
        return 0
    if "--tx" in sys.argv:
        k = sys.argv.index("--tx")
        d0 = int(sys.argv[k + 1]) if len(sys.argv) > k + 1 else 12
        d1 = int(sys.argv[k + 2]) if len(sys.argv) > k + 2 else 13
        img = build_tx(d0, d1)
        out = os.path.join(here, "tx_image.hex")
        write_image(out, img)
        print("tx image d0=%d d1=%d, %d bytes -> %s" % (d0, d1, len(img), out))
        return 0
    if "--pit" in sys.argv:
        # --pit image <mask hex> | --pit stim <case>: the ONE recipe for the PIT
        # sweep arms' inputs -- run_pit_capture's own sniff_image / CASES /
        # waves_to_stim, so the arm plays exactly what the gate checks
        k = sys.argv.index("--pit")
        what, arg = sys.argv[k + 1], sys.argv[k + 2]
        import run_pit_capture as RP
        if what == "image":
            # --pit image <mask> [b]: b = the budget exponent (image byte 1)
            b = int(sys.argv[k + 3]) if len(sys.argv) > k + 3 and sys.argv[k + 3].isdigit() else 0
            out = os.path.join(here, "pit_mask%s%s_image.hex" % (arg, "_b%d" % b if b else ""))
            write_image(out, RP.sniff_image(int(arg, 16), b))
        elif what == "stim":
            # the capture gate's cases, then stage 0's own (chunk 2)
            waves, opts = {n: w for n, w, _m in RP.CASES}.get(arg), {}
            if waves is None:
                import run_pit_s0 as RS0
                waves, opts = {c[0]: c[1] for c in RS0.cases()}[arg], RS0.STIM_OPTS.get(arg, {})
            out = os.path.join(here, "pit_%s.stim" % arg)
            with open(out, "w", encoding="ascii", newline="\n") as fh:
                for t, v in RP.waves_to_stim(waves, **opts):
                    fh.write("%d %02x\n" % (t, v))
        else:
            raise SystemExit("--pit image <mask> | --pit stim <case>, not %r" % what)
        print("pit %s (%s) -> %s" % (what, arg, out))
        return 0
    if "--branch" in sys.argv:
        mode = sys.argv[sys.argv.index("--branch") + 1]
        import branch_corpus as BC
        import pe_isa as _I
        img = BC.build(4, 1, "braw33")
        if mode in ("cmp_order", "cmp_mask", "cmp_lo"):
            img = BC.build_cmp("ok", kind=mode[4:])
        elif mode == "loop":
            img = BC.build_loop("mix")
        elif mode == "wbad":
            # ⛔ W = 31 (0001_1111), NOT BR_W_MIN - 1 (Wilson 10-28). Any W < W_MIN
            # is refused, and the floor case W_MIN - 1 is run_branch_check's
            # refusal; this SWEEP image is the only one that sets W's bits 1-4
            # (pinb = word bits 2-5, count bit 0 = word bit 8). At W_MIN 33 the
            # old recipe gave W = 32 (0010_0000) and 37 toggle points went dark.
            img = BC.patch_branches(img, wait=31)
            assert 31 < _I.BR_W_MIN, "the refused image must stay under W_MIN"
        elif mode != "ok":
            raise SystemExit("--branch ok|wbad|cmp_order|cmp_mask|cmp_lo|loop, not %r" % mode)
        out = os.path.join(here, {"ok": "branch_image.hex", "wbad": "branch_wbad_image.hex",
                                  "cmp_order": "branch_cmp_order_image.hex",
                                  "cmp_mask": "branch_cmp_mask_image.hex",
                                  "cmp_lo": "branch_cmp_lo_image.hex",
                                  "loop": "branch_loop_image.hex"}[mode])
        write_image(out, img)
        print("branch image (%s), %d bytes -> %s" % (mode, len(img), out))
        return 0
    if "--stress" in sys.argv:
        k = sys.argv.index("--stress")
        d0 = int(sys.argv[k + 1])
        d1 = int(sys.argv[k + 2])
        img = build_stress(d0, d1)
        out = os.path.join(here, "stress_image.hex")
        write_image(out, img)
        print("stress image d0=%d d1=%d, %d bytes -> %s"
              % (d0, d1, len(img), out))
        return 0
    img = build()
    out = os.path.join(here, "smoke_image.hex")
    write_image(out, img)
    print("HDR_BITS=%d HDR_BYTES=%d ACT_W=%d ACT_BYTES=%d ACT_BASE=%d"
          % (HDR_BITS, HDR_BYTES, ACT_W, ACT_BYTES, ACT_BASE))
    print("image is %d bytes -> %s" % (len(img), out))
    if len(img) > (1 << AW):
        print("*** image does not fit 2**AW = %d" % (1 << AW))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
