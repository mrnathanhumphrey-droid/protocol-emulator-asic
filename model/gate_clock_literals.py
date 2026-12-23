"""GATE clock-literals -- no typed clock outside the clock source (Wilson 11-03).

⛔⛔ WHY. The 50 -> 60 MHz move found 50 MHz typed into the RTL, five
benches, the assembler's I2C floors, about fifteen golden models and every
shipped program -- each copy correct where it was written and wrong the day
the clock moved. `model/clock.py` is now the one reader and the board configs
(info.yaml, fpga/board.yaml) the only places a frequency is written. This gate
is what stops a new copy coming back: it scans every tracked code file for the
shapes those copies took.

⭐ A DELIBERATE NUMBER SAYS SO ON ITS LINE: `clock-ok: <reason>` (a record of
a past run at 50 MHz, a must-fire's mismatched clock, a cycle count that is a
cycle count). An empty reason is red.

⚠ NOT A PARSER, a textual scan for the shapes that occurred. It cannot see a
clock spelled some new way; it can stop the old ways returning.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import clock                                                       # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

#: the clock source and the board configs: the only files allowed a frequency
#: ... and the two GENERATED bench headers, whose one number
#: `gate_clock_consistency` holds to the board config (as it does the RTL
#: `CLK_PERIOD_PS` defaults, which none of the shapes below match).
EXEMPT = {"model/clock.py", "info.yaml", "src/config.json", "fpga/board.yaml",
          "model/gate_clock_literals.py", "test/pe_clock.vh",
          "fpga/sim/fpga_clock.vh"}

CODE = re.compile(r"\.(py|v|vh|sv|sh|tcl)$")

#: (name, regex) -- the shapes the copies took
SHAPES = [
    ("a typed 50 MHz", re.compile(r"(?<![\w.])(50_000_000|50000000|50e6|5e7)(?![\w.])")),
    ("a typed clock constant", re.compile(
        r"\b(F_CLK|FCLK|CLK_HZ|HZ|f_clk|f_mhz|NS_PER_CYCLE|CY_PER_US|CLK_NS|"
        r"CLK_PERIOD_NS|PERIOD_NS|SLOW_PERIOD_NS)\s*=\s*[1-9]")),
    ("a typed bench clock", re.compile(r"always\s*#\s*\d+(\.\d+)?\s*clk\b")),
    ("cycles -> us at 50 MHz", re.compile(r"/\s*50\.0(?![\d])")),
    ("a typed 20 ns period in a bench", re.compile(r"(?<![\w.])20\.0\s*\*|/\s*20\.0(?![\d])")),
    # recert-60 step 1: the A2 layer's `l.t * 20e-9` (cycles -> s at 50 MHz)
    ("a typed 20 ns period (float s)", re.compile(r"(?<![\w.])20e-9(?![\w.])")),
]
OK_MARK = re.compile(r"clock-ok:\s*(\S.*)?$")


# ---------------------------------------------------------------------------
# ⭐ THE A2 50 MHz FINGERPRINT SCAN (recert-60 step 1, 12-22). The shapes above
# catch a typed CLOCK; the A2 layer's copies were typed CYCLE COUNTS derived at
# 50 MHz -- `HALF_SPI = 25`, `D_MIN_SHIPPED = 25`, `T_LOW_MIN = 65`, `D = 216`
# -- which no clock shape can see, and which stayed silently 50 MHz numbers
# when the board (and so `clock.a2_hz()`) moved to 60 on 11-10. On the
# pre-fix tree it is red at all nine (frontier, gate_i2c_sda_read x5,
# gate_admissibility_1_6, gate_j_program, gate_jitter_sigrok). This scan
# derives, per protocol figure, the cycle count at the frozen A2 RECORD clock
# (A2_V1_HZ below, 50 MHz) and at the live A2 clock; where they differ, the record
# value is a FINGERPRINT, and an ALL-CAPS assignment (any indent) in model/a2/
# of a bare integer equal to one is RED unless its line says
# `clock-ok: ... RECORD ...` (a deliberate 50 MHz record keeps its number and
# says so). Values are computed, never typed, so the scan moves with the clock.
# ⚠ Textual, like the rest of this gate: a 50 MHz count spelled as an
# expression, or inside a call (BLane(...) rows), is not seen -- the lane
# table is labelled a record in bulk (bursty.py) instead.
# ---------------------------------------------------------------------------
A2_PREFIX = "model/a2/"
#: the clock the A2 layer was FIRST derived at (v1, the FPGA board until 11-10).
#: A HISTORY constant, here and nowhere else: its counts are the fingerprints
#: (this file is exempt from its own scan). clock.A2_RECORD_HZ, its step-1
#: home, is retired with the recert-60 re-certification.
A2_V1_HZ = 50_000_000
A2_ASSIGN = re.compile(r"^\s*([A-Z][A-Z0-9_]*(?:\s*,\s*[A-Z][A-Z0-9_]*)*)\s*=\s*"
                       r"(\d[\d_]*(?:\s*,\s*\d[\d_]*)*)\s*(?:#|$)")
A2_RECORD_OK = re.compile(r"clock-ok:.*\bRECORD\b")


def a2_figures():
    """(figure, cycles at f) pairs: the protocol figures A2's 50 MHz copies
    were cycle counts of. In a function, not a module table: they are
    conversions, and no number in them is stored."""
    um = lambda ns: (lambda f: clock.cycles_min(ns, f, band=1))
    return [
        ("UART 115200 bit", lambda f: clock.per_rate(115200, f)),
        ("UART 115200 D = min(T//2, T-T//2-1)",
         lambda f: min(clock.per_rate(115200, f) // 2,
                       clock.per_rate(115200, f) - clock.per_rate(115200, f) // 2 - 1)),
        ("SPI 1 MHz half-bit", lambda f: clock.per_rate(2 * 1_000_000, f)),
        ("SPI 1 MHz bit", lambda f: clock.per_rate(1_000_000, f)),
        ("I2C 400 kHz period", lambda f: clock.per_rate(400_000, f)),
        ("I2C 400 kHz half (floor)", lambda f: clock.per_rate(400_000, f) // 2),
        ("UM10204 Fm t_LOW 1300 ns", um(1300)),
        ("UM10204 Fm t_HIGH 600 ns", um(600)),
        ("UM10204 Fm+ t_LOW 500 ns", um(500)),
        ("UM10204 Sm t_LOW 4700 ns", um(4700)),
        ("MB85RC256V T_AA 900 ns", um(900)),
        ("10 ms", lambda f: clock.cycles_nominal(10_000_000, f)),
    ]


def a2_fingerprints(live=None, record=None):
    """{50 MHz-record count: [figure]} for every figure whose count differs
    between the record clock and the live A2 clock. Empty when they agree --
    then a record count IS the live count and there is nothing to catch."""
    live = clock.a2_hz() if live is None else live
    record = A2_V1_HZ if record is None else record
    out = {}
    for what, fn in a2_figures():
        r, l = fn(record), fn(live)
        if r != l:
            out.setdefault(r, []).append("%s (%d at %g MHz, %d at %g MHz)"
                                         % (what, r, record / 1e6, l, live / 1e6))
    return out


def scan_a2(files, fps=None):
    """{path: text} -> [(path, line_no, why, line)]: A2 assignments of a bare
    integer that is a 50 MHz-record fingerprint, unexcused."""
    fps = a2_fingerprints() if fps is None else fps
    hits = []
    for p, text in files.items():
        if not p.startswith(A2_PREFIX):
            continue
        for i, line in enumerate(text.split("\n"), 1):
            m = A2_ASSIGN.match(line)
            if not m or A2_RECORD_OK.search(line):
                continue
            for v in re.split(r"\s*,\s*", m.group(2)):
                n = int(v.replace("_", ""))
                if n in fps:
                    hits.append((p, i, "a 50 MHz-derived cycle count %d = %s"
                                 % (n, "; ".join(fps[n])), line.strip()))
                    break
    return hits


def tracked():
    out = subprocess.run(["git", "ls-files"], cwd=ROOT, capture_output=True,
                         text=True, check=True).stdout.split()
    return [p for p in out if CODE.search(p) and p not in EXEMPT]


def scan(files):
    """{path: text} -> [(path, line_no, shape, line)] of unexcused hits."""
    hits = []
    for p, text in files.items():
        for i, line in enumerate(text.split("\n"), 1):
            for name, rx in SHAPES:
                if not rx.search(line):
                    continue
                m = OK_MARK.search(line)
                if m and m.group(1):
                    continue
                hits.append((p, i, name if not m else name + " (clock-ok with NO reason)",
                             line.strip()))
                break
    return hits


def main():
    files = {}
    for p in tracked():
        try:
            with open(os.path.join(ROOT, p), encoding="utf-8", errors="replace") as fh:
                files[p] = fh.read()
        except OSError:
            continue
    hits = scan(files) + scan_a2(files)
    fps = a2_fingerprints()
    print("  scanned %d tracked code files (exempt: %s)" % (len(files), ", ".join(sorted(EXEMPT))))
    print("  A2 fingerprints: %d 50 MHz-record counts (record %g MHz vs live A2 %g MHz)%s"
          % (len(fps), clock.mhz(A2_V1_HZ), clock.mhz(clock.a2_hz()),
             "" if fps else " -- the clocks agree: nothing to catch, scan vacuous"))
    for p, i, name, line in hits:
        print("    *** %s:%d  %s  | %s" % (p, i, name, line[:110]))
    rc = 1 if hits else 0
    print("  --- must-fires: a planted literal goes red ---")
    for what, text in (("F_CLK = 50_000_000", "F_CLK = 50_000_000\n"),
                       ("always #10 clk = ~clk;", "  always #10 clk = ~clk;\n"),
                       ("cycles / 50.0 as us", "print(n / 50.0)\n"),
                       ("clock-ok with no reason", "HZ = 50e6   # clock-ok:\n")):
        red = bool(scan({"planted.py": text}))
        print("    must-fire: %-28s %s" % (what, "red  ok" if red else "*** MISSED"))
        rc |= 0 if red else 1
    ok = not scan({"ok.py": "F_CLK = 50_000_000   # clock-ok: a record of the v1 run\n"})
    print("    accepted : %-28s %s" % ("clock-ok with a reason", "ok" if ok else "*** WRONGLY RED"))
    rc |= 0 if ok else 1
    red = bool(scan({"planted.py": "rate = bpe / (l.t * 20e-9)\n"}))
    print("    must-fire: %-28s %s" % ("l.t * 20e-9", "red  ok" if red else "*** MISSED"))
    rc |= 0 if red else 1
    # ⭐ the A2 fingerprint arms, planted at the SAME clocks the scan ran at.
    # The plants are written from the derived values, so they move with them.
    if fps:
        half_rec = clock.per_rate(2 * 1_000_000, A2_V1_HZ)
        # the live plant is the UART bit: a live count that happens to EQUAL
        # another figure's record count (live SPI half 30 == record Fm t_HIGH
        # 30) is red too, and must say why on its line -- a known ambiguity
        bit_live = clock.per_rate(115200, clock.a2_hz())
        tlow_rec = clock.cycles_min(1300, A2_V1_HZ, band=1)
        a2 = A2_PREFIX + "planted.py"
        for what, text, want_red in (
                ("A2: HALF_SPI = <50 MHz half-bit>", "HALF_SPI = %d\n" % half_rec, True),
                ("A2: N_LOW, T_LOW_MIN = 80, <50 MHz>", "N_LOW, T_LOW_MIN = 80, %d   # Fm\n" % tlow_rec, True),
                ("A2: indented D = <50 MHz UART D>", "    D = %d\n" % min(
                    clock.per_rate(115200, A2_V1_HZ) // 2,
                    clock.per_rate(115200, A2_V1_HZ)
                    - clock.per_rate(115200, A2_V1_HZ) // 2 - 1), True),
                ("A2: clock-ok WITHOUT 'RECORD'", "HALF_SPI = %d  # clock-ok: fine\n" % half_rec, True),
                ("A2: a live count (UART bit)", "T_UART = %d\n" % bit_live, False),
                ("A2: a labelled 50 MHz RECORD", "HALF_SPI = %d  # clock-ok: 50 MHz RECORD\n" % half_rec, False),
                ("outside model/a2/", None, False)):
            if text is None:
                got = bool(scan_a2({"model/other.py": "HALF_SPI = %d\n" % half_rec}, fps))
            else:
                got = bool(scan_a2({a2: text}, fps))
            good = got == want_red
            print("    %s: %-36s %s" % ("must-fire" if want_red else "accepted ", what,
                  ("red  ok" if got else "ok") if good else
                  ("*** MISSED" if want_red else "*** WRONGLY RED")))
            rc |= 0 if good else 1
    else:
        print("    A2 fingerprint arms: SKIPPED -- record and live A2 clocks agree")
    print()
    print("  GATE clock-literals: %s" % ("PASSED" if rc == 0 else "FAILED (%d unexcused)" % len(hits)))
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
