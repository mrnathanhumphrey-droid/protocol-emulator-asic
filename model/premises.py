"""premises -- NAMED peer premises a certificate may rest on (Wilson 11-15, call 1).

A certificate is a function of the image ALONE unless it names its premises. Wilson's
conditions for a spec / peer premise in a certificate:
  * named and cited: an ID, the source, the source's SHA-256, and a label (read / assumed);
  * the stamp records the premise IDs (no premise: the image-only certificate, as before);
  * the premise is also checked on the chip (a `within` bound is a WINDOW predicate for the
    validator), so a peer that breaks its datasheet is detected at run time.

Two kinds of source:
  document  an external copy pinned by its SHA-256 (usb_20.pdf, as clock.py pins it). It is
            usable only when the file is on disk AND its SHA-256 matches the pin.
  repo      a symbol in a repo file; the citation carries the file's SHA-256 computed when
            cited (the file is under git, so the citation names the exact text read).
STAMP-USABLE: label "read" or "measured", the source present, a document's pin matching. A
"measured" premise is a recorded hardware witness (Wilson 11-15): its document is the pinned
capture and its numbers are in SPI_WITNESSES, re-derived from the capture by a gate. An
"assumed" premise is reported in the counterfactual table (host/poset/drain_table.py) and never
stamped.

DATASHEETS maps a part name, as a spec writes it (`source datasheet "<part>"`), to the
premise ID of that part's datasheet. EMPTY TODAY: no peer datasheet is on disk, so a
`within` naming a part is compiled with the image-only certificate and says so.
"""
from __future__ import annotations

import hashlib
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

REGISTRY = {
    "USB20": {
        "kind": "document",
        "what": "USB 2.0 low-speed timing (TIPD, TLEOPR, TRSPIPD1, TLDRATE): lane_cert.premises",
        "source": r"D:\ProtocolEmulator_internal\refs\usb_20.pdf",
        # the pin model/clock.py carries for the same copy (Wilson 11-13)
        "sha256": "d39698a33486c399124af92bd02e4f978fd9a836b5cf4e52e6e4633eb1d89f61",
        "label": "read",
    },
    "UART_PEER_BAND": {
        "kind": "repo",
        "what": "a UART peer's bit is within T * (1 +- max|ERRS| / 1000) -- the band the receiver "
                "is verified to decode back to back; the frame is 8N1",
        "source": "test/run_uartrx.py", "symbol": "ERRS",
        "label": "read (the band) + assumed (8N1 framing)",
    },
    # Wilson 11-15 (call 4): the bench SPI master is the Pico. The RP2040 / RP2350 datasheet
    # bounds its SPI clock only from ABOVE (clk_peri / 2); the SCK the SPI-target arming check
    # needs is what OUR FIRMWARE programs -- a firmware premise. It was `assumed` (out of every
    # certificate) until a hardware witness made it `measured`.
    # ⭐ 12-20 (Nate's go, "build the real things"): MEASURED, AT THE WITNESSED SETTING ONLY. The
    # witness is the B12 bench run on HW-SB5 (2026-12-15, run 5: chip PASS + capture PASS), the
    # Pico 2 (RP2350; fpga/bench/pico/spi_master.py main('ok'): PIO at 4 x 500 kHz, MODE 0) --
    # its DSLogic capture pinned by SHA-256 below, the numbers in `SPI_WITNESSES` re-derived from
    # the capture by spi_premise.witness() in gate_spi_premise (LIVE). The bound a certificate
    # uses is ONE-SAMPLE-SAFE: the smallest measured interval less one analyser quantum (the
    # true interval of an N-sample span exceeds (N - 1) quanta). ⛔ NOTHING ABOVE 500 kHz IS
    # MEASURED: the declared 1 MHz of sptgt_m0 / m1 (program_a2.T_EXT_HZ) is pending its own
    # bench witness. Each mode has its OWN premise pair and witness (mode 0 here; modes 1-3
    # below, 12-23 / 12-24); a lane of a mode with none gets no premise (premise_gaps names it).
    "PICO_SPI_SCK": {
        "kind": "document",
        "what": "the bench SPI master (the Pico 2, spi_master.py main('ok'), mode 0) drives SCK at "
                "its 500 kHz setting: two SCK edges of one polarity at least the witnessed period "
                "apart, and every SCK high / low phase at least the witnessed half-period, each "
                "less one analyser quantum (one-sample-safe)",
        "source": "fpga/bench/switchboard/captures/spitgt_2026-12-15_hwsb5_ok_run5.dsl",
        "sha256": "098ae723aabeb941421eda364866d8a3e6cff4833faeb8c382eab1d29351c440",
        "record": "fpga/bench/switchboard/records/spitgt_2026-12-15_hwsb5_ok_run5.json",
        "witness": "B12_HWSB5_RUN5",
        "label": "measured (HW-SB5 B12 run 5, 2026-12-15: 500 kHz, mode 0 only)",
        "owed": "hw: the 1 MHz mode-0 and 500 kHz mode-1 witnesses (a 100 MHz capture each) -- "
                "until then only 500 kHz mode 0 is measured",
        "part": "RP2350 (the Pico 2: spi_master.py, MicroPython 1.29)",
    },
    # ⭐ 12-20: t_CSS, CS fall -> the FIRST SCK edge (a rise in mode 0). The SPI-target lane's
    # first SCK ARM is released after the CS ARM's edge; without this premise its release gap
    # was the ARM floor and the arming check had no bound for it (the scope's exp4: margin -2).
    # The PIO's `wait(0, gpio, 17)` + `nop [7]` sets it in SM cycles, so it SCALES WITH THE
    # SETTING: measured at 500 kHz only.
    "PICO_SPI_TCSS": {
        "kind": "document",
        "what": "the bench SPI master (as PICO_SPI_SCK) puts its first SCK edge -- a rise, mode "
                "0 -- at least the witnessed t_CSS after the CS fall, less one analyser quantum "
                "(one-sample-safe)",
        "source": "fpga/bench/switchboard/captures/spitgt_2026-12-15_hwsb5_ok_run5.dsl",
        "sha256": "098ae723aabeb941421eda364866d8a3e6cff4833faeb8c382eab1d29351c440",
        "record": "fpga/bench/switchboard/records/spitgt_2026-12-15_hwsb5_ok_run5.json",
        "witness": "B12_HWSB5_RUN5",
        "label": "measured (HW-SB5 B12 run 5, 2026-12-15: 500 kHz, mode 0 only)",
        "owed": "hw: as PICO_SPI_SCK (t_CSS is set in PIO cycles: it scales with the SCK setting)",
        "part": "RP2350 (the Pico 2: spi_master.py, MicroPython 1.29)",
    },
    # ⭐ 12-23 (Nathan go, per-mode premises): MODE 1 (CPOL 0, CPHA 1), its OWN witness -- the
    # HW-SB5 mode-1 rerun (2026-12-21, chip PASS + capture PASS, bitstream 3ad4e4df), the Pico 2
    # at 500 kHz in mode 1. The same two quantities as mode 0's, re-derived from this capture by
    # spi_premise.witness() in gate_spi_premise. Modes 2 / 3 take theirs when their witnesses
    # are committed with the bitstream recorded.
    "PICO_SPI_SCK_M1": {
        "kind": "document",
        "what": "the bench SPI master (the Pico 2, spi_master.py, MODE 1) drives SCK at its "
                "500 kHz setting: two SCK edges of one polarity at least the witnessed period "
                "apart, and every SCK high / low phase at least the witnessed half-period, each "
                "less one analyser quantum (one-sample-safe)",
        "source": "fpga/bench/switchboard/captures/spitgt_m1_2026-12-21_hwsb5_ok_rerun.dsl",
        "sha256": "71f252677c575023ed11aa142f8e3e74a0ca6c3b66357824272c261a45778de6",
        "record": "fpga/bench/switchboard/records/spitgt_m1_2026-12-21_hwsb5_ok_rerun.json",
        "witness": "M1_HWSB5_RERUN",
        "label": "measured (HW-SB5 mode-1 rerun, 2026-12-21: 500 kHz, mode 1 only)",
        "owed": "hw: a 1 MHz mode-1 witness -- until then only 500 kHz mode 1 is measured",
        "part": "RP2350 (the Pico 2: spi_master.py, MicroPython 1.29)",
    },
    "PICO_SPI_TCSS_M1": {
        "kind": "document",
        "what": "the bench SPI master (as PICO_SPI_SCK_M1) puts its first SCK edge -- a rise, "
                "mode 1 (CPOL 0) -- at least the witnessed t_CSS after the CS fall, less one "
                "analyser quantum (one-sample-safe)",
        "source": "fpga/bench/switchboard/captures/spitgt_m1_2026-12-21_hwsb5_ok_rerun.dsl",
        "sha256": "71f252677c575023ed11aa142f8e3e74a0ca6c3b66357824272c261a45778de6",
        "record": "fpga/bench/switchboard/records/spitgt_m1_2026-12-21_hwsb5_ok_rerun.json",
        "witness": "M1_HWSB5_RERUN",
        "label": "measured (HW-SB5 mode-1 rerun, 2026-12-21: 500 kHz, mode 1 only)",
        "owed": "hw: as PICO_SPI_SCK_M1 (t_CSS is set in PIO cycles: it scales with the SCK setting)",
        "part": "RP2350 (the Pico 2: spi_master.py, MicroPython 1.29)",
    },
    # ⭐ 12-24 (Nathan go, per-mode premises): MODES 2 AND 3 (CPOL 1: SCK idles high, so the
    # master's first SCK edge after the CS fall is a FALL), each its OWN witness -- the HW-SB5
    # 12-24 runs (chip PASS + capture PASS, bitstream 3ad4e4df; capture_judge: SCK = 1 at all
    # six CS falls, mode 2 samples on the fall / mode 3 on the rise), the Pico 2 at 500 kHz.
    # The same two quantities as modes 0 / 1, re-derived from each capture by
    # spi_premise.witness() in gate_spi_premise.
    "PICO_SPI_SCK_M2": {
        "kind": "document",
        "what": "the bench SPI master (the Pico 2, spi_master.py, MODE 2) drives SCK at its "
                "500 kHz setting: two SCK edges of one polarity at least the witnessed period "
                "apart, and every SCK high / low phase at least the witnessed half-period, each "
                "less one analyser quantum (one-sample-safe)",
        "source": "fpga/bench/switchboard/captures/spitgt_m2_2026-12-24_hwsb5_ok.dsl",
        "sha256": "8ea6d9708898b879eac66ac9ca7543cd62202c1420dae78c3e31137128768eb6",
        "record": "fpga/bench/switchboard/records/spitgt_m2_2026-12-24_hwsb5_ok.json",
        "witness": "M2_HWSB5_1224",
        "label": "measured (HW-SB5 mode-2 run, 2026-12-24: 500 kHz, mode 2 only)",
        "owed": "hw: a 1 MHz mode-2 witness -- until then only 500 kHz mode 2 is measured",
        "part": "RP2350 (the Pico 2: spi_master.py, MicroPython 1.29)",
    },
    "PICO_SPI_TCSS_M2": {
        "kind": "document",
        "what": "the bench SPI master (as PICO_SPI_SCK_M2) puts its first SCK edge -- a fall, "
                "mode 2 (CPOL 1) -- at least the witnessed t_CSS after the CS fall, less one "
                "analyser quantum (one-sample-safe)",
        "source": "fpga/bench/switchboard/captures/spitgt_m2_2026-12-24_hwsb5_ok.dsl",
        "sha256": "8ea6d9708898b879eac66ac9ca7543cd62202c1420dae78c3e31137128768eb6",
        "record": "fpga/bench/switchboard/records/spitgt_m2_2026-12-24_hwsb5_ok.json",
        "witness": "M2_HWSB5_1224",
        "label": "measured (HW-SB5 mode-2 run, 2026-12-24: 500 kHz, mode 2 only)",
        "owed": "hw: as PICO_SPI_SCK_M2 (t_CSS is set in PIO cycles: it scales with the SCK setting)",
        "part": "RP2350 (the Pico 2: spi_master.py, MicroPython 1.29)",
    },
    "PICO_SPI_SCK_M3": {
        "kind": "document",
        "what": "the bench SPI master (the Pico 2, spi_master.py, MODE 3) drives SCK at its "
                "500 kHz setting: two SCK edges of one polarity at least the witnessed period "
                "apart, and every SCK high / low phase at least the witnessed half-period, each "
                "less one analyser quantum (one-sample-safe)",
        "source": "fpga/bench/switchboard/captures/spitgt_m3_2026-12-24_hwsb5_ok.dsl",
        "sha256": "0bfb6bbee754367f022f23a1d183be36eb35f7efad113aff104545fb596fa1b1",
        "record": "fpga/bench/switchboard/records/spitgt_m3_2026-12-24_hwsb5_ok.json",
        "witness": "M3_HWSB5_1224",
        "label": "measured (HW-SB5 mode-3 run, 2026-12-24: 500 kHz, mode 3 only)",
        "owed": "hw: a 1 MHz mode-3 witness -- until then only 500 kHz mode 3 is measured",
        "part": "RP2350 (the Pico 2: spi_master.py, MicroPython 1.29)",
    },
    "PICO_SPI_TCSS_M3": {
        "kind": "document",
        "what": "the bench SPI master (as PICO_SPI_SCK_M3) puts its first SCK edge -- a fall, "
                "mode 3 (CPOL 1) -- at least the witnessed t_CSS after the CS fall, less one "
                "analyser quantum (one-sample-safe)",
        "source": "fpga/bench/switchboard/captures/spitgt_m3_2026-12-24_hwsb5_ok.dsl",
        "sha256": "0bfb6bbee754367f022f23a1d183be36eb35f7efad113aff104545fb596fa1b1",
        "record": "fpga/bench/switchboard/records/spitgt_m3_2026-12-24_hwsb5_ok.json",
        "witness": "M3_HWSB5_1224",
        "label": "measured (HW-SB5 mode-3 run, 2026-12-24: 500 kHz, mode 3 only)",
        "owed": "hw: as PICO_SPI_SCK_M3 (t_CSS is set in PIO cycles: it scales with the SCK setting)",
        "part": "RP2350 (the Pico 2: spi_master.py, MicroPython 1.29)",
    },
}

#: ⭐ THE HARDWARE WITNESSES a `measured` premise rests on (12-20). Numbers read off the pinned
#: capture (the source above), in ns at the capture's own quantum; spi_premise.witness() re-derives
#: every one from the capture and gate_spi_premise compares (LIVE: a drift goes red). `probes`:
#: the analyser probe of each signal (the record's capture.probes -> board pin -> chip pin, via
#: the record's routing table). `mode` / `sck_hz` are the setting the Pico ran (its log).
SPI_WITNESSES = {
    "B12_HWSB5_RUN5": {
        "probes": {"SCK": 0, "MOSI": 1, "CS": 2, "MISO": 3, "READY": 4},
        "mode": 0,
        "sck_hz": 500_000,
        "first_edge": "rise",
        "frames": 6,
        "quantum_ns": 100,
        "sck_period_min_ns": 2000,
        "sck_high_min_ns": 1000,
        "sck_low_min_ns": 1000,
        "tcss_min_ns": 4600,
    },
    # 12-23: the mode-1 witness (PICO_SPI_SCK_M1 / PICO_SPI_TCSS_M1), at a 100 MHz capture
    "M1_HWSB5_RERUN": {
        "probes": {"SCK": 0, "MOSI": 1, "CS": 2, "MISO": 3, "READY": 4},
        "mode": 1,
        "sck_hz": 500_000,
        "first_edge": "rise",
        "frames": 6,
        "quantum_ns": 10,
        "sck_period_min_ns": 1990,
        "sck_high_min_ns": 1000,
        "sck_low_min_ns": 990,
        "tcss_min_ns": 4620,
    },
    # 12-24: the mode-2 witness (PICO_SPI_SCK_M2 / PICO_SPI_TCSS_M2), at a 100 MHz capture
    "M2_HWSB5_1224": {
        "probes": {"SCK": 0, "MOSI": 1, "CS": 2, "MISO": 3, "READY": 4},
        "mode": 2,
        "sck_hz": 500_000,
        "first_edge": "fall",
        "frames": 6,
        "quantum_ns": 10,
        "sck_period_min_ns": 1990,
        "sck_high_min_ns": 1000,
        "sck_low_min_ns": 990,
        "tcss_min_ns": 4560,
    },
    # 12-24: the mode-3 witness (PICO_SPI_SCK_M3 / PICO_SPI_TCSS_M3), at a 100 MHz capture
    "M3_HWSB5_1224": {
        "probes": {"SCK": 0, "MOSI": 1, "CS": 2, "MISO": 3, "READY": 4},
        "mode": 3,
        "sck_hz": 500_000,
        "first_edge": "fall",
        "frames": 6,
        "quantum_ns": 10,
        "sck_period_min_ns": 1990,
        "sck_high_min_ns": 1000,
        "sck_low_min_ns": 990,
        "tcss_min_ns": 4520,
    },
}

#: part name (a spec's `source datasheet "<part>"`) -> premise ID. Empty: no peer datasheet
#: is on disk (see the module doc).
DATASHEETS = {}


_SHA_CACHE = {}


def _sha(path):
    """SHA-256 of `path`, cached by (path, size, mtime): the certificate cites a premise on every
    image_budget of an SPI-target image, and the capture is 1.2 MB"""
    st = os.stat(path)
    key = (os.path.abspath(path), st.st_size, st.st_mtime_ns)
    if key not in _SHA_CACHE:
        _SHA_CACHE[key] = _sha_read(path)
    return _SHA_CACHE[key]


def _sha_read(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for blk in iter(lambda: fh.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def cite(pid):
    """{id, source, sha256 (computed), label, ok, why}: the citation a stamp or table carries"""
    e = REGISTRY[pid]
    path = e["source"] if os.path.isabs(e["source"]) else os.path.join(ROOT, e["source"])
    out = {"id": pid, "source": e["source"], "label": e["label"], "sha256": None, "ok": False}
    if not os.path.isfile(path):
        return dict(out, why="source not on disk")
    out["sha256"] = _sha(path)
    if e["kind"] == "document" and out["sha256"] != e["sha256"]:
        return dict(out, why="SHA-256 differs from the pin")
    return dict(out, ok=True, why="")


def stamp_usable(pid):
    """a premise may enter a certificate when its source checks out and it is `read` (a
    datasheet) or `measured` (a recorded hardware witness, Wilson 11-15)"""
    c = cite(pid)
    return c["ok"] and REGISTRY[pid]["label"].split(" ")[0] in ("read", "measured"), c


def datasheet_part(part):
    """the premise ID a spec's `source datasheet "<part>"` resolves to, or None"""
    return DATASHEETS.get(part)


def problems():
    """[problem] for the gate: every entry well formed; every document's pin a SHA-256"""
    out = []
    for pid, e in REGISTRY.items():
        for f in ("kind", "what", "source", "label"):
            if not e.get(f):
                out.append("%s: no %s" % (pid, f))
        if e.get("kind") == "document" and len(e.get("sha256") or "") != 64:
            out.append("%s: a document premise needs a SHA-256 pin" % pid)
        if e.get("kind") == "repo" and not e.get("symbol"):
            out.append("%s: a repo premise names its symbol" % pid)
        if e.get("label", "").startswith("measured") and e.get("witness") not in SPI_WITNESSES:
            out.append("%s: a measured premise names its witness (SPI_WITNESSES)" % pid)
    for part, pid in DATASHEETS.items():
        if pid not in REGISTRY:
            out.append("datasheet %r -> %s: not registered" % (part, pid))
    return out
