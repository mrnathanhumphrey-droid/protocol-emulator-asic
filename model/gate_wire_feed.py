"""WF1 -- every ACCEPTED bench image names its wire == feed witness, by name.

⛔⛔ WHY (Wilson, delay-0 REARM ruling, step 4). pe_asm ACCEPTED two programs
whose wire stream was not their feed -- the WS2812 3-sub-bit lane and the
shipped UART-rx build, each beside four d = 20 lanes -- and nothing in the bench
set noticed, because no check compared what reached the wire with what was fed
for those images. "Every program pe_asm accepts runs correctly" is the claim the
assembler and the flexibility story rest on; this gate makes every image's
standing against it VISIBLE, by name, on day one (WF1). WF2 (a pin-level
decoder, V2 tightened) and WF3 (each gap closed) turn OWED entries into
witnesses; the lock checklist requires OWED = 0 at the `sub-v1` SHA.

THE UNIVERSE: `model/image_universe.py`, shared by every image-enumerating
writer and gate -- `test/*.hex` on disk minus `probe_*`, every `+IMG=` a
`test/benchset.py` arm names (its `gen` images built by the sweep's own
builder), and `fpga/images/*.hex`. (This said "N1's" universe; N1 scanned
test/ only until the unify, so the claim was false.)
EXEMPT, by declaration elsewhere: N1's NON_ADMISSIBLE and the DELIBERATE refusal
images (wire != feed is allowed there). PINMAP images are NOT exempt (Wilson Q1:
real programs, refused only over a measurement pin).

THE FEED, DERIVED FROM THE IMAGE (never declared): a lane with OP_SHIFT carries
a TX feed (host bytes -> wire), one with OP_SHIFTIN / OP_READBIT an RX feed
(wire -> host bytes). An image with neither has no feed and needs no entry.

EVERY ACCEPTED IMAGE WITH A FEED HAS EXACTLY ONE ENTRY:
    WITNESS    an EXACT check (every byte, count exact, against the PEER /
               the feed, not the chip's own sampling), run by a CI gate: the
               runner must be in `ci/run_gates.sh`, carry a positive token in
               `ci/gate_tokens.txt`, and name the image -- or the image must be
               byte-identical to one that has such a witness (`same_as`).
    OWED       no exact witness yet; the gap and the step that closes it.
    INTERNAL   not a published claim, checked ANOTHER way (Wilson): names the
               CI check that already runs it (`checked_by`, in CI with a
               token) and what that check proves. Not a witness, and no
               further work is owed.
    MECHANISM  wire != feed BY DESIGN, with the reason -- AND a `check`: the
               CI runner that checks EXACTLY what the image is for, held to the
               witness rules (Wilson: MECHANISM must not become a third way for
               an absent result to pass).
RED: an accepted image with a feed and no entry; an entry for an image that is
exempt, absent, or has no feed (stale); a witness whose runner is not in CI,
has no token, or does not name its image; a `same_as` that is not identical.
"""

from __future__ import annotations

import glob
import os
import re
import sys

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(HERE, "a2"), os.path.join(ROOT, "test")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import gate_degenerate_fields as dgf                              # noqa: E402
import nonadmissible as NA                                        # noqa: E402
import pe_isa as I                                                # noqa: E402

# ⛔⛔ TWO WITNESS LABELS, NEVER ONE FOR THE OTHER (Wilson 11-14): a row is
# WITNESS (sim) -- wire == feed against a SIMULATED peer -- or WITNESS (hw) -- a
# RECORDED bench / FPGA hardware capture, re-checked in CI. There is no bare
# "WITNESS": a simulation is never shown as hardware, nor hardware as a
# simulation. The label is held MECHANICALLY to its runner (`basis_problems`).
WITNESS_SIM, WITNESS_HW = "WITNESS (sim)", "WITNESS (hw)"
WITNESSES = (WITNESS_SIM, WITNESS_HW)
OWED, MECHANISM = "OWED", "MECHANISM"
INTERNAL = "INTERNAL"
#: a WITNESS (sim) row may also carry an OWED hardware witness: `owed_hw` =
#: {"owner": ...}; its label is then "WITNESS (sim) + OWED (hw)"
OWED_HW = "OWED (hw)"

#: ⛔ THE MECHANICAL CRITERION. A runner RUNS A SIMULATION when its text names
#: a simulator or a test bench (iverilog, vvp, verilator, test/sim_run, a
#: tb_*.v); it READS A HARDWARE RECORD when it names a recorded capture under
#: fpga/witness/. WITNESS (hw): reads a record AND runs no simulation.
#: WITNESS (sim): runs a simulation.
SIM_MARK = re.compile(r"\b(iverilog|vvp|verilator|sim_run)\b|\btb_\w+\.v\b")
HW_RECORD = re.compile(r"fpga/witness/\w+\.json|[\"']fpga[\"'],\s*[\"']witness[\"']")


def basis_problems(n, kind, runner, body):
    """[problem] when a WITNESS row's label is not its runner's basis."""
    sim = SIM_MARK.search(body)
    hw = HW_RECORD.search(body)
    out = []
    if kind == WITNESS_HW:
        if sim:
            out.append("%s is labelled WITNESS (hw) but its runner %s runs a "
                       "SIMULATION (names %r) -- a simulation never stands for "
                       "hardware" % (n, runner, sim.group(0)))
        if not hw:
            out.append("%s is labelled WITNESS (hw) but its runner %s reads no "
                       "recorded hardware witness (fpga/witness/*.json)"
                       % (n, runner))
    elif kind == WITNESS_SIM and not sim:
        out.append("%s is labelled WITNESS (sim) but its runner %s runs no "
                   "simulation%s" % (n, runner, " (it reads a hardware record: "
                                     "label it WITNESS (hw))" if hw else ""))
    return out


#: ⭐ a WITNESS (sim) row whose runner ALSO decodes the chip's wire with an
#: INDEPENDENT decoder (Wilson 11-14, row 3): `decoder` names it, the label
#: shows it, and the runner's text must name that decoder's tool
DECODER_TOOL = {"sigrok usb_packet": re.compile(r"\bsigrok_(usb|cross)\b")}


def label_of(kind, d):
    """the row's displayed label (the V3 table and every report)"""
    base = kind
    if d.get("decoder") and kind == WITNESS_SIM:
        base = "WITNESS (sim, independent decoder: %s)" % d["decoder"]
    return base + (" + " + OWED_HW if d.get("owed_hw") else "")


def decoder_problems(n, kind, d, runner, body):
    """[problem] when a row claims an independent decoder its runner does not run"""
    dec = d.get("decoder")
    if not dec:
        return []
    if kind != WITNESS_SIM:
        return ["%s: an independent decoder is claimed on a %s row" % (n, kind)]
    pat = DECODER_TOOL.get(dec)
    if pat is None:
        return ["%s: decoder %r is not a known independent decoder" % (n, dec)]
    if not pat.search(body):
        return ["%s claims the independent decoder %r but its runner %s does not "
                "run it" % (n, dec, runner)]
    return []


def label(name, registry=None):
    """the registry label of an image, or '' if it has no row"""
    ent = (REGISTRY if registry is None else registry).get(name)
    return label_of(*ent) if ent else ""

#: ⛔⛔ THE REGISTRY. One entry per accepted image with a feed.
REGISTRY = {
    # ---- witnessed ---------------------------------------------------------
    "uart_rx_image.hex": (WITNESS_SIM, {
        "runner": "test/run_uartrx.py",
        "how": "tb_uartrx compares every push with what the PEER sent "
               "(`sent[]`), count exact, at T = 521 and T_MIN, +-3 %"}),
    "uart_tx_image.hex": (WITNESS_SIM, {
        "runner": "test/run_uarttx.py",
        "how": "tb_uarttx's peer on its own clock at 115200: every frame "
               "from the first the host's byte in order, stop "
               "bits 1, middle-80 % timing window; V3 exact; V3-T in bound"}),
    "uart_tx_busy_image.hex": (WITNESS_SIM, {
        "runner": "test/run_uarttx.py",
        "how": "the same, beside four push-pull lanes at d = D*"}),
    # 12-20 (Nate): UART-tx beside four lanes doing REAL protocol work
    "uart_tx_real_image.hex": (WITNESS_SIM, {
        "runner": "test/run_uarttx.py",
        "how": "the same peer and checks, beside SPI master 1 MHz, I2C Fm "
               "FRAM write, a second UART-tx (uio[4]) and UART-rx, queues "
               "1-3 fed (+FEED=1); V1/V2 on the clocked lanes, V3 exact and "
               "V3-T in bound on lanes 0 and 3"}),
    "ws2812_sub3_rearm21.hex": (WITNESS_SIM, {
        "runner": "test/run_wirefeed_mf.py",
        "how": "the WS2812 3-sub-bit control (REARM d = 21) beside four "
               "d = 20 lanes: V3 content exact on the bus, count exact, and "
               "V3-T worst response within its pyRTA bound"}),
    # ⛔ Wilson 11-04 (option b): the board ran 50 MHz, the bench 60 (F2: both 60 now), so the
    # board image is held to the bench program REBUILT AT THE BOARD'S TARGET
    # (PE_TARGET=fpga) -- which also tests that retargeting reproduces the
    # board program exactly. A mismatch is a toolchain finding, never STALE.
    "uart_rx_board.hex": (WITNESS_SIM, {
        "same_as": "uart_rx_image.hex", "same_as_target": "fpga",
        "how": "the board's BRAM image is byte-identical to the bench "
               "program rebuilt at the board's own target (fpga/board.yaml)"}),
    # ⚠ SIMULATION: the hardware witness is the FPGA with the real MB85RS64V
    "corpus_spim25.hex": (WITNESS_SIM, {
        "runner": "test/run_spim_witness.py",
        "how": "SIMULATION, tb_trace + fram_spi model: every CS frame's MOSI "
               "decoded at the pins is the feed's frame in order (count "
               "exact), every READ's MISO is the peer's 5B C4, the chip's "
               "serial-host bytes equal the wire's; SCK at 1 MHz, phases >= "
               "the image's own A2 floor; one must-fire per check"}),
    # ⭐ THE SPI TARGET (Wilson 10-18 ruling; build plan B3/B4). SIMULATION:
    # tb_spitgt, an SPI master on its own clock; the hardware witness (Pico 2
    # as controller, microSD-slot pins) is later.
    "sptgt_m0_image.hex": (WITNESS_SIM, {
        "runner": "test/run_spitgt.py",
        "how": "SIMULATION, tb_spitgt: an SPI master (mode 0, 1 MHz, own "
               "clock) reads MISO at its sampling edges -- every byte is the "
               "host's next pushed byte, count exact; every sample sees MISO "
               "driven; edge -> MISO <= D_tol 17; V3 agrees; seven must-fires "
               "each red for its own reason, recovery by host reload"}),
    "sptgt_m1_image.hex": (WITNESS_SIM, {
        "runner": "test/run_spitgt.py",
        "how": "as sptgt_m0, SPI mode 1 (change on SCK rise, CPOL 0)"}),
    "sptgt_m2_image.hex": (WITNESS_SIM, {
        "runner": "test/run_spitgt.py",
        "how": "as sptgt_m0, SPI mode 2 (change on SCK rise, CPOL 1)"}),
    "sptgt_m3_image.hex": (WITNESS_SIM, {
        "runner": "test/run_spitgt.py",
        "how": "as sptgt_m0, SPI mode 3 (change on SCK fall, CPOL 1)"}),
    "sptgt_mosi_image.hex": (WITNESS_SIM, {
        "runner": "test/run_spitgt.py",
        "how": "as sptgt_m0 at 500 kHz, plus MOSI captured: the chip's "
               "received bytes == the master's, count exact"}),
    # ⭐ B3b, five-lane contention (Wilson 10-20): the SPI target beside the
    # four other shipped lanes, every lane busy and checked on its own wire
    "b3b_a_image.hex": (WITNESS_SIM, {
        "runner": "test/run_spitgt.py",
        "how": "SIMULATION, tb_spitgt +FIVE: the SPI target (mode 0, master "
               "detuned to 500.3 ns, 200 transactions, every clock phase) "
               "beside SPI master, I2C, UART-tx and UART-rx at shipped rates; "
               "MISO == feed, edge -> pad <= A2's r + 4 derived from the image; "
               "each other lane's wire == its own reference; V3 agrees"}),
    "b3b_a3_image.hex": (WITNESS_SIM, {
        "runner": "test/run_spitgt.py",
        "how": "as b3b_a, the SPI target in mode 3"}),
    "b3b_b_image.hex": (WITNESS_SIM, {
        "runner": "test/run_spitgt.py",
        "how": "as b3b_a with I2C at the A2 envelope deadline (d 45, D 15): "
               "the worst case A2 certifies"}),
    "b3b_bnoi2c_image.hex": (WITNESS_SIM, {
        "runner": "test/run_spitgt.py",
        "how": "as b3b_b without the I2C lane: the interferer must-fire (the "
               "measured worst bit must DROP, as A2 predicts)"}),
    # ⭐ HARDWARE, RECORDED: a bench witness re-checked in CI (Wilson 10-17) --
    # not a hardware run in CI. The board ran it; the record is checked here.
    "i2c_fram_fpga.hex": (WITNESS_HW, {
        "runner": "model/gate_i2c_hw_witness.py",
        "how": "RECORDED BENCH WITNESS (PA100T-EDU, MB85RC256V, ~3.2 kOhm "
               "pull-ups, breadboard; DSLogic captures): sigrok's decoded "
               "events == the feed's transaction exactly in both captured "
               "runs, the FRAM's bytes == each run's old / new, persistence "
               "across a power-off, Fm timings in spec (fSCL 370.4 kHz "
               "measured); the record's image / feed SHA-256 must equal the "
               "repository's"}),
    # ---- mechanism images: wire != feed by design ---------------------------
    # ⭐ THE v2 USB AND PAIR BENCHES (Wilson 11-14: approved as WITNESS (sim)).
    # Each runner writes its image under this name, in its coverage arms and
    # its gate path alike (IMAGE_FILES), and judges the wire against its peer.
    # ⭐ 12-02 (Nathan, Q2): the clock-recovery and CAN images the coverage sweep's tb_recv arms
    # load (run_recv / run_can coverage_arms), the same programs their gates judge
    "crecv_lane1.hex": (WITNESS_SIM, {
        "runner": "test/run_recv.py",
        "how": "SIMULATION, tb_recv: lane 1's recovered receive of one long NRZ frame (an edge "
               "at least every 5 bits) at ERR 0 / +-30 / +-50 per mille, in real time; every "
               "pushed byte == the frame's, bit-exact, count exact"}),
    "ccan_f1.hex": (WITNESS_SIM, {
        "runner": "test/run_can.py",
        "how": "SIMULATION, tb_recv: CAN mode on CAN_LANE, a stuffed frame with its CRC15 at "
               "ERR 0 / +-15 per mille and the glitch; the pushed bytes == the DESTUFFED frame "
               "bit-exact, CRC15_OK / STUFF_ERR exact (a flipped bit, six equal bits)"}),
    "usbrx_main.hex": (WITNESS_SIM, {
        "runner": "test/run_usbrx.py",
        "how": "SIMULATION, tb_usbrx: a host line (NRZI, stuffing, CRC16 from "
               "USB 2.0 §7.1 / §8.3.5) at drift and edge jitter; every pushed "
               "byte == the packet's, count exact, CRC / PID verdicts exact"}),
    "usbrx_busy.hex": (WITNESS_SIM, {
        "runner": "test/run_usbrx.py",
        "how": "as usbrx_main, four lanes busy at the deadline rule's margin "
               "(U5 obeyed): every byte exact beside the busy lanes"}),
    "usbbuf_usb.hex": (WITNESS_SIM, {
        "runner": "test/run_usbbuf.py",
        "how": "SIMULATION, tb_usbbuf: the response buffer's packet on the "
               "wire bit-exact against the loaded line bits (NRZI, stuffing), "
               "EOP and turnaround in the spec window, READY / TX-full exact"}),
    "usbbuf_queue.hex": (WITNESS_SIM, {
        "runner": "test/run_usbbuf.py",
        "how": "as usbbuf_usb, B5's queue image: the queue's loaded bytes on "
               "the wire in order, count exact"}),
    "pair_tx.hex": (WITNESS_SIM, {
        "runner": "test/run_pair.py",
        "how": "SIMULATION, tb_pair: the complementary pair (pinb) sends the "
               "feed's bytes, both pins sampled mid-bit == the golden, count "
               "exact, edge jitter within bound"}),
    "pair_rx.hex": (WITNESS_SIM, {
        "runner": "test/run_pair.py",
        "how": "as pair_tx, receive: the pair's captured bytes == the peer's"}),
    "pair_busy.hex": (WITNESS_SIM, {
        "runner": "test/run_pair.py",
        "how": "as pair_tx beside busy lanes"}),
    # ⭐ Wilson 11-14, row 3: WITNESS (sim) now, PLUS an OWED hardware witness.
    "usbdev_dev.hex": (WITNESS_SIM, {
        "runner": "test/run_usbaddr.py",
        "how": "SIMULATION, tb_usbdev: run_usbaddr's 13 + run_usbrst's "
               "scenarios; every device packet bit-exact against test/usbdev.py's "
               "golden, SOP in the turnaround window, ADDR / READY / fence / "
               "reset notice exact; AND the chip's D- / D+ drive in every "
               "scenario (+ S1, worst-case stuffing) decoded by sigrok "
               "(usb_signalling -> usb_packet) and compared packet by packet "
               "(PID, payload) with what each reply must carry",
        # ⭐ Wilson 11-14: the independent decoder (run_usbaddr.sigrok_cross)
        "decoder": "sigrok usb_packet",
        # ⛔ the row-3 independence read (11-14): the shared encoder, now
        # COVERED by the sigrok cross-check (kept as the record of why)
        "covered_limit": "COVERED by the sigrok cross-check (run_usbaddr "
                       "sigrok_cross: a flipped stuffed bit and a planted "
                       "DATA byte each turn it red). The limit it closes: "
                       "the device's ACK / NAK line bits are packed INTO the "
                       "program (usbdev.device_program: B.pack(NAK_LINE / "
                       "ACK_LINE)) and the DATA / ZLP responses are loaded "
                       "from the same LINES, while the golden (usbdev."
                       "expect_bits / classify) reads those same LINES -- one "
                       "encoder, run_usbbuf.line_bits (run_usbrx.stuff / "
                       "bits_lsb, run_usbbuf.nrzi; §7.1.8-9), serves both, so "
                       "an encoding error there is invisible to this witness. "
                       "The host packets (usbdev.token / data: CRC5 §8.3.5.1, "
                       "checked against the spec's 2D 00 10 and the 01100 "
                       "residual; run_usbrx.crc16) do not touch "
                       "device_program; the PID constants (Table 8-1) are "
                       "shared by both sides.",
        "owed_hw": {"owner": "FPGA USB bring-up: enumeration on a real host, "
                             "captured on the DSLogic"}}),
    # the FPGA build's image of record (fpga/sim/gen_usbdev_fpga.py, written --require-cert):
    # the SAME PROGRAM, byte for byte -- the board's wiring delta (53b37db) lives in the board
    # top, not the image. It borrows usbdev_dev's simulation witness; the hardware witness
    # stays OWED on usbdev_dev (FPGA USB bring-up).
    "usbdev_fpga.hex": (WITNESS_SIM, {
        "same_as": "usbdev_dev.hex",
        "how": "byte-identical to usbdev_dev.hex, the program run_usbaddr / run_usbrst "
               "witness in simulation"}),
    # ⛔⛔ MECHANISM IS NOT "UNCHECKED" (Wilson): each names the CI runner that
    # checks EXACTLY what the image is for, held to the witness rules (in CI,
    # positive token, names the image).
    "uart_rx_board_nostop.hex": (MECHANISM, {
        "why": "the PC loader's count-back demonstrator and run_uartrx's "
               "`nostop` must-fire: the stop sample is dropped ON PURPOSE, so "
               "the framing check is gone and the host stream is one byte per "
               "frame, not the program's two",
        "runner": "test/run_uartrx.py",
        "check": "tracked == pe_asm nostop build, byte exact; +PPF=1 at "
                 "-3..+3 %, two seeds: ONE push per frame, each the peer's "
                 "byte, count exact"}),
    "rxfast_image.hex": (MECHANISM, {
        "why": "tb_rxbw's link-capacity probe: a receiving lane completes a "
               "byte every 24 cycles against the 50-cycle payload slot, so "
               "the one-deep `rx_pend` DROPS bytes by design",
        "runner": "test/run_rxfast.py",
        "check": "tb_rxbw +SATURATED=1: every slot used, payload = capacity, "
                 "drops = completions - capacity - in flight, exactly; "
                 "must-fire: d = 60 (unsaturated) is red"}),
    # ---- internal: not published claims, checked another way (Wilson) -------
    # ⛔ INTERNAL IS NOT WITNESSED. Each names the CI check that already runs
    # it; that check proves what it proves (a digest proves which image ran
    # and that its streams match a record, not that its wire matched its
    # feed). The label stays true; no further work is owed on these.
    # v2 primitive 2: the CMP_BRANCH sweep images. Their READBIT lanes receive a
    # sender lane's byte to COMPARE it, not to feed the host.
    # All three came back once certified: _order and _mask 11-15 (RespEdf, 9180440),
    # _lo 11-16 (A2's 1.6a with the lateness in J, 5c65b11: EDF B 0). Each had been
    # retired while declared QUEUE (Wilson 11-15, UART ruling item 3).
    "branch_cmp_order_image.hex": (INTERNAL, {
        "checked_by": "test/run_branch_check.py",
        "how": "branch_check.vh recomputes every CMP's decision from the received "
               "byte (wire order) and the word; next PC and head exact, 0 stalls"}),
    "branch_cmp_mask_image.hex": (INTERNAL, {
        "checked_by": "test/run_branch_check.py",
        "how": "as branch_cmp_order: the mask/inv pair, decision recomputed per CMP"}),
    "branch_cmp_lo_image.hex": (INTERNAL, {
        "checked_by": "test/run_branch_check.py",
        "how": "as branch_cmp_order: the low-byte compare, decision recomputed per CMP"}),
    # ⭐ admissible since the 60 MHz move (model/nonadmissible: r 16 <= t 20),
    # so it needs a class here; it was exempt as NON_ADMISSIBLE before
    "ckhold_over_image.hex": (INTERNAL, {
        "checked_by": "model/gate_sda_hold.py",
        "how": "D4's must-RUN point one cycle above the SDA hold: W4 (no data "
               "move with SCL released) and its W5 counts, measured each run"}),
    "census_image.hex": (INTERNAL, {
        "checked_by": "test/run_lockstep.py",
        "how": "dispatch and pin streams byte-identical to the recorded "
               "digests (TF4); also the two-simulator corpus trace"}),
    "ckheavy_image.hex": (INTERNAL, {
        "checked_by": "test/run_lockstep.py",
        "how": "lockstep digests; its A2 bound by gate_a2_program"}),
    "half_image.hex": (INTERNAL, {
        "checked_by": "test/run_lockstep.py",
        "how": "lockstep digests; tb_half's own 4-byte-per-lane and rx_e2e "
               "checks in the bench sweep"}),
    "i2cframe_image.hex": (INTERNAL, {
        "checked_by": "model/gate_sda_hold.py",
        "how": "every chip-driven SDA move holds across the fall (Layer H); "
               "the peer ACKs"}),
    "i2caddr_image.hex": (INTERNAL, {
        "checked_by": "test/run_lockstep.py",
        "how": "lockstep digests; the peer's address register end state"}),
    "onewire_image.hex": (INTERNAL, {
        "checked_by": "test/run_onewire.py",
        "how": "CE5: ROM and scratchpad exact against the model with CRC-8, "
               "every slot inside the DS18B20 windows, five must-fires"}),
    # ⭐ HARDWARE, RECORDED (Wilson lock order, the I2C pattern): capture 182359
    # of the OW = 1 build, re-checked in CI -- not a hardware run in CI.
    "onewire_fpga_image.hex": (WITNESS_HW, {
        "runner": "model/gate_onewire_hw_witness.py",
        "how": "RECORDED BENCH WITNESS (PA100T-EDU, DS18B20 probe, 4.7 kOhm, "
               "breadboard; DSLogic capture 182359): sigrok's decoded events "
               "== DS18B20_TXN exactly, the probe's ROM and both CRC-8s, wire "
               "== the PC's run, every DQ low accounted for, DS18B20 windows "
               "met; the record's image / feed / params SHA-256 must equal the "
               "repository's. CE5's FPGA-timing arm (test/run_onewire.py) "
               "still runs it in simulation"}),
    "corpus_i2c.hex": (INTERNAL, {
        "checked_by": "test/gate_corpus_trace.py",
        "how": "the two-simulator pin trace; V2 + rx_e2e bit-exact on "
               "clocked bits; UM10204 phases (gate_um10204)"}),
    "ckread_image.hex": (INTERNAL, {
        "checked_by": "model/gate_sda_hold.py",
        "how": "Layer H on its SDA moves; V2 + rx_e2e; lockstep digests"}),
    "ckfive_image.hex": (INTERNAL, {
        "checked_by": "test/run_lockstep.py",
        "how": "lockstep digests; V2 on its clocked bits"}),
    "ckod_image.hex": (INTERNAL, {
        "checked_by": "model/gate_sda_hold.py",
        "how": "Layer H; V2 on its clocked bits; port demand measured"}),
    "probe_cov_pindiv.hex": (INTERNAL, {
        "checked_by": "test/gate_coverage.py",
        "how": "the coverage sweep's pin-diversity arm; V2 on its clocked "
               "SHIFTs"}),
    "probe_cov_cemodes.hex": (INTERNAL, {
        "checked_by": "test/gate_coverage.py",
        "how": "the coverage sweep's CE-modes arm; V2 on its clocked bits"}),
    # the slot-buffer coverage sweep (Wilson 11-24): run_ftflush's `parkpp`, PARKARM's
    # must-fire stage (the ftflush arms' other images are N1-declared, so exempt here)
    "ftf_parkpp.hex": (INTERNAL, {
        "checked_by": "test/run_ftflush.py",
        "how": "a push-pull clocked write then a plain ARM: pe_engine's FT/park assertions "
               "clean on the clean build, M_PARKARM_MARK red on it (PARKARM)"}),
}

# the CRC unit (opcode 15, Nathan 12-06): run_crc's coverage-arm images (probe_cov_crc), the same
# programs its gate judges on tb_crc. TX (crc_t_*): every data byte on the wire == the feed, in
# order, count exact, then the unit's CRC bytes == test/crc_model.py's; RX (crc_r_*): every pushed
# byte == the peer's data, count exact, and CRC_OK == the model's verdict (true / corrupted CRC).
for _n in ("t_crc32", "t_smbus", "t_ccitt", "t_x25", "t_maxim", "t_bzip2", "t_arc_m"):
    REGISTRY["crc_%s.hex" % _n] = (WITNESS_SIM, {
        "runner": "test/run_crc.py",
        "how": "SIMULATION, tb_crc: a self-timed SHIFT frame decoded at mid-bit -- every data byte "
               "== the feed, count exact, then the CRC the unit appends == crc_model's, byte "
               "for byte; the unit's fold / emit events == the model's"})
for _n in ("r_crc32_ok", "r_crc32_bad", "r_smbus_ok", "r_smbus_bad", "r_ccitt_ok", "r_r16x_ok",
           "r_r16x_bad", "r_bzip2_ok"):
    REGISTRY["crc_%s.hex" % _n] = (WITNESS_SIM, {
        "runner": "test/run_crc.py",
        "how": "SIMULATION, tb_crc: a peer frame on uio[2] into self-timed SHIFTINs -- every "
               "pushed byte == the peer's data, count exact; CRC_OK (VPIN 13 through "
               "BRANCH_BIT) == crc_model's verdict on the true or corrupted CRC"})
# the unit's state after use (12-07): a PAUSE / RESUME frame, re-STARTs, and a reset onto a new
# owner lane (tb_crc's +IMG2 phase; the _p2 images run after the reset)
REGISTRY["crc_t_pause.hex"] = (WITNESS_SIM, {
    "runner": "test/run_crc.py",
    "how": "SIMULATION, tb_crc: a self-timed SHIFT frame with a PAUSE / RESUME around one byte -- "
           "every data byte == the feed on the wire, the paused one not folded, the CRC == "
           "crc_model's over the others; fold / emit events == the model's"})
REGISTRY["crc_q_reconf.hex"] = (WITNESS_SIM, {
    "runner": "test/run_crc.py",
    "how": "SIMULATION, tb_crc: owner lane 3 re-STARTs the unit four times (CRC-32C, CRC-32K, "
           "CRC-16/CCITT, CRC-8/SMBUS) -- every data byte == the feed, each frame's CRC == "
           "crc_model's, byte for byte"})
REGISTRY["crc_q_bad.hex"] = (WITNESS_SIM, {
    "runner": "test/run_crc.py",
    "how": "SIMULATION, tb_crc: owner lane 4 CHECKs a CRC-32K frame with one CRC bit flipped -- "
           "every pushed byte == the peer's, CRC_OK (VPIN 13 through BRANCH_BIT) == 0"})
for _n in ("q_reconf_p2", "q_bad_p2"):
    REGISTRY["crc_%s.hex" % _n] = (WITNESS_SIM, {
        "runner": "test/run_crc.py",
        "how": "SIMULATION, tb_crc, after a reset: a new owner lane CHECKs a true-CRC frame -- "
               "every pushed byte == the peer's, CRC_OK (VPIN 13 through BRANCH_BIT) == 1"})
for _n in ("vcrc", "vserr"):
    REGISTRY["ccan_%s.hex" % _n] = (WITNESS_SIM, {
        "runner": "test/run_can.py",
        "how": "SIMULATION, tb_recv: ccan_f1's CAN frame, then CAN_LANE BRANCHes on VPIN %d and "
               "drives the verdict on uio[0] -- the pin == the engine's %s on a good frame and "
               "on a %s" % ((13, "CRC15_OK", "flipped bit") if _n == "vcrc"
                            else (14, "STUFF_ERR", "six-equal-bit frame"))})
del _n


#: ⛔⛔ THE FIVE PUBLISHED LANES (Wilson, WF2 ruling 2): each needs an ACCEPTED
#: image, at or inside its published rating, that a CI check witnesses EXACT
#: (wire == feed, count exact). Found on the way: only UART-rx has one. Each
#: OWED line here counts toward OWED, which must be 0 at the sub-v1 SHA.
#: ⭐ Wilson (WF2 round 2): the RATED SPEED is a NUMBER for every lane
#: (`rate_hz`, the bit or clock rate the claim is made at, 50 MHz design
#: clock), and each witness runs AT that rate with V2/V3 tightened.
#: ⭐⭐ THE KEY IS THE DISPLAY LABEL; `ledger_id` IS THE TIMING LEDGER'S
#: STABLE INTERNAL NAME (Wilson: IDs are not claims). The README's lane table
#: shows these labels, and RD1 (`gate_stored_numbers`) matches each README row
#: to its ledger lane through `ledger_id` -- so a rating change is an edit
#: here, never ledger churn.
PUBLISHED = {
    "UART-rx 115200": (WITNESS_SIM, {"image": "uart_rx_image.hex",
                                 "rate_hz": 115200,
                                 "ledger_id": "UART-rx 115200"}),
    "UART-tx 115200": (WITNESS_SIM, {"image": "uart_tx_image.hex",
                                 "rate_hz": 115200,
                                 "ledger_id": "UART-tx 115200"}),
    # ⭐ CLOSED (was OWED: corpus_spim.hex is NON_ADMISSIBLE at d = 7 and the
    # d = 25 transaction existed only as run_spifram's local-only variants).
    # In SIMULATION; the hardware witness is the FPGA bring-up's.
    "SPI-master 1 MHz": (WITNESS_SIM, {"image": "corpus_spim25.hex",
                                   "rate_hz": 1000000,
                                   "ledger_id": "SPI-tx 1 MHz"}),
    # ⭐ Wilson: the ACHIEVED rate (CE1 HALF_HIGH), not the mode's nominal
    # 400 kHz -- so the rated number and the witnessed number are one number.
    # ⭐⭐ CLOSED ON HARDWARE (Wilson 10-17): BOTH numbers are published, each
    # with its conditions -- 397 kHz nominal (simulation, ideal edges) and
    # 370.4 kHz MEASURED (PA100T, ~3.2 kOhm pull-ups, breadboard; 365.0-374.5).
    # The rate depends on the bus by design: the chip waits for each real
    # rise. The rise-matched simulation reproduces the measured rate.
    # ⭐ (10-22, documented-numbers audit item 4): THREE numbers now -- the
    # formula's 397 kHz (126 cycles), the simulation's MEASURED 393.7 kHz (127
    # cycles, run_ckack + sigrok; the formula is a cycle short), and the
    # board's 370.4 kHz. rate_hz stays the formula rate the program is built
    # for; the label names all three.
    "I²C Fast-mode 397 kHz formula, 393.7 kHz sim, 370.4 kHz board": (WITNESS_HW, {
        "image": "i2c_fram_fpga.hex",
        "rate_hz": 397000,
        "measured_hz": 370400,
        "ledger_id": "I2C 400 kHz"}),
    # ⭐⭐ CLOSED (was OWED: "NO functional SPI-target program exists"). The
    # label is the ruled scope, exactly (Wilson 10-18): MISO out witnessed at
    # 1 MHz in all four modes; MOSI capture witnessed at 500 kHz.
    "SPI-target: MISO 1 MHz; MOSI capture 500 kHz": (WITNESS_SIM, {
        "image": "sptgt_m0_image.hex",
        "rate_hz": 1000000,
        "ledger_id": "SPI-target 1 MHz"}),
}


def published_problems(registry, published):
    """A published lane claimed WITNESS must point at a WITNESSED image."""
    probs = []
    for lane, (kind, d) in sorted(published.items()):
        if not isinstance(d.get("rate_hz"), int) or d["rate_hz"] <= 0:
            probs.append("published lane %s has no numeric rated speed "
                         "(rate_hz)" % lane)
        if kind in WITNESSES:
            img = d.get("image")
            have = registry.get(img, ("",))[0]
            if have not in WITNESSES:
                probs.append("published lane %s claims %s via %s, which "
                             "is not WITNESSED in the registry" % (lane, kind, img))
            elif have != kind:
                probs.append("published lane %s claims %s via %s, which the "
                             "registry labels %s -- one never stands for the "
                             "other" % (lane, kind, img, have))
        elif kind != OWED:
            probs.append("published lane %s: unknown kind %r" % (lane, kind))
    return probs


def feed_of(img):
    """{'TX', 'RX'} the image's lanes carry, from its opcodes."""
    out = set()
    for _ln, _h, a in dgf.walk(img):
        if a["op"] == I.OP_SHIFT:
            out.add("TX")
        elif a["op"] in (I.OP_SHIFTIN, I.OP_READBIT):
            out.add("RX")
    return out


def universe():
    """{name: image}, problems -- THE SHARED UNIVERSE (`model/image_universe.py`,
    Wilson 10-18). This gate's own enumeration was the widest of eight and is
    now the one every writer and gate uses."""
    import image_universe
    u = image_universe.default()
    return ({n: dgf.load(p) for n, p in u.items()}, list(u.probs))




def ci_runners():
    with open(os.path.join(ROOT, "ci", "run_gates.sh"), encoding="utf-8") as fh:
        listed = {ln.strip() for ln in fh if ln.strip()
                  and not ln.strip().startswith("#")}
    with open(os.path.join(ROOT, "ci", "gate_tokens.txt"),
              encoding="utf-8") as fh:
        tok = {ln.split()[0] for ln in fh
               if ln.strip() and not ln.startswith("#")}
    return listed, tok


#: bench image -> its recipe, for a `same_as_target` rebuild (Wilson 11-04)
TARGET_RECIPES = {"uart_rx_image.hex": ["test/uart_rx.py"]}


def target_builds(registry):
    """{"<bench>@<target>": bytes}: each `same_as_target` bench image rebuilt
    by its own recipe with PE_TARGET=<target>, in a scratch file."""
    import subprocess
    import tempfile
    out = {}
    for _n, (_k, d) in sorted(registry.items()):
        src, tgt = d.get("same_as"), d.get("same_as_target")
        if not tgt or "%s@%s" % (src, tgt) in out:
            continue
        rec = TARGET_RECIPES.get(src)
        if rec is None:
            continue  # audit names it: no recipe, no rebuilt image
        tmp = tempfile.mkdtemp(prefix="pe_wf_target_")
        path = os.path.join(tmp, src)
        env = dict(os.environ, PE_TARGET=tgt)
        r = subprocess.run([sys.executable] + rec + [path], cwd=ROOT, env=env,
                           capture_output=True, text=True)
        if r.returncode == 0 and os.path.isfile(path):
            out["%s@%s" % (src, tgt)] = bytes(dgf.load(path))
    return out


def audit(imgs, registry, exempt, listed, tokens, built=None):
    """Problems + rows. Pure, so the must-fires can price it. `built` holds the
    `same_as_target` rebuilds (target_builds)."""
    built = built or {}
    probs, rows = [], []
    for n, img in sorted(imgs.items()):
        fd = feed_of(img)
        if n in exempt:
            rows.append((n, fd, "exempt", exempt[n]))
            if n in registry:
                probs.append("%s is exempt (%s) but has a wire-feed entry -- "
                             "stale" % (n, exempt[n]))
            continue
        ent = registry.get(n)
        if not fd:
            rows.append((n, fd, "no feed", ""))
            if ent:
                probs.append("%s has no SHIFT/SHIFTIN/READBIT, so no feed, but "
                             "has a %s entry -- stale" % (n, ent[0]))
            continue
        if ent is None:
            probs.append("%s carries a %s feed and has NO wire-feed entry "
                         "(WITNESS (sim) / (hw), OWED, INTERNAL or MECHANISM)" % (n, "+".join(sorted(fd))))
            rows.append((n, fd, "UNDECLARED", ""))
            continue
        kind, d = ent
        rows.append((n, fd, label_of(kind, d), d.get("gap") or d.get("why")
                     or (("by %s: " % d["checked_by"]) if "checked_by" in d else "")
                     + d.get("how", "")))
        if kind == MECHANISM and not d.get("check"):
            probs.append("%s is MECHANISM with no `check`: a mechanism image "
                         "is still checked exactly for what it is for" % n)
        if d.get("owed_hw") is not None and (
                kind != WITNESS_SIM or not str(d["owed_hw"].get("owner", "")).strip()):
            probs.append("%s: an OWED (hw) part needs a WITNESS (sim) row and a "
                         "named owner" % n)
        if kind in WITNESSES + (MECHANISM,):
            if "same_as" in d:
                src = d["same_as"]
                if d.get("same_as_target"):
                    key = "%s@%s" % (src, d["same_as_target"])
                    if key not in built:
                        probs.append("%s: %s could not be rebuilt at target %s "
                                     "(no recipe, or the recipe failed)"
                                     % (n, src, d["same_as_target"]))
                    elif built[key] != img:
                        probs.append("%s claims same_as %s rebuilt at target %s "
                                     "but the bytes differ -- a TOOLCHAIN "
                                     "finding: retargeting does not reproduce "
                                     "the board program" % (n, src,
                                                             d["same_as_target"]))
                    else:
                        probs += same_as_label(n, kind, src, registry)
                    continue
                if src not in imgs or imgs[src] != img:
                    probs.append("%s claims same_as %s but the bytes differ (or "
                                 "%s is absent)" % (n, src, src))
                else:
                    probs += same_as_label(n, kind, src, registry)
                continue
            r = d.get("runner", "")
            if r not in listed:
                probs.append("%s: witness runner %s is not in ci/run_gates.sh"
                             % (n, r))
            if r not in tokens:
                probs.append("%s: witness runner %s has no positive token in "
                             "ci/gate_tokens.txt" % (n, r))
            p = os.path.join(ROOT, r)
            body = open(p, encoding="utf-8").read() if os.path.isfile(p) else ""
            if n not in body:
                probs.append("%s: witness runner %s does not name the image"
                             % (n, r))
            probs += basis_problems(n, kind, r, body)
            probs += decoder_problems(n, kind, d, r, body)
        elif kind == INTERNAL:
            r = d.get("checked_by", "")
            if r not in listed:
                probs.append("%s is INTERNAL but its check %s is not in "
                             "ci/run_gates.sh" % (n, r))
            if r not in tokens:
                probs.append("%s is INTERNAL but its check %s has no positive "
                             "token" % (n, r))
        elif kind != OWED:
            probs.append("%s: unknown entry kind %r" % (n, kind))
    for n in sorted(set(registry) - set(imgs)):
        probs.append("%s has a wire-feed entry but no such image exists -- "
                     "stale" % n)
    return probs, rows


def same_as_label(n, kind, src, registry):
    """a same_as row borrows its source's witness, so it borrows its LABEL"""
    have = registry.get(src, ("",))[0]
    if have not in WITNESSES:
        return ["%s is same_as %s, which is not itself WITNESSED" % (n, src)]
    if kind in WITNESSES and have != kind:
        return ["%s is labelled %s but is same_as %s, labelled %s -- one never "
                "stands for the other" % (n, kind, src, have)]
    return []


def exempt_set():
    out = {n: "NON_ADMISSIBLE" for n in NA.NON_ADMISSIBLE}
    out.update({n: "DELIBERATE" for n in dgf.DELIBERATE})
    return out


def v3_table_currency(path, want):
    """None if the table at `path` is the generated text `want`, else 'absent'
    or 'STALE'. THE ONE check: the gate and its must-fire both call it (10-22
    must-fire audit: the must-fire compared its own edited string)."""
    try:
        with open(path, encoding="utf-8") as fh:
            have = fh.read().replace("\r\n", "\n")
    except OSError:
        return "absent"
    return None if have == want else "STALE"


def _include_closure(bench, root=ROOT):
    """Every file `bench` pulls in through `include, transitively."""
    seen, todo = set(), [bench]
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        try:
            with open(os.path.join(root, f), encoding="utf-8",
                      errors="replace") as fh:
                src = fh.read()
        except OSError:
            continue
        todo += re.findall(r'^\s*`include\s+"([^"]+)"', src, re.M)
    return seen


def scratch_v3_problems(gens, generated_names, closure=_include_closure):
    """S1g (10-22): every CLOCKED scratch generator in sim_run's registry must
    name its v3_table rows, or a bench with no V3 layer. STATIC, so a missing
    row is red before anything runs -- at run time V3-ID stops the bench FATAL,
    and that stop was swallowed for nine days. The gate and its must-fire both
    call this."""
    probs = []
    for g, e in sorted(gens.items()):
        if not e.get("clocked"):
            continue
        v = e.get("v3")
        if isinstance(v, list) and v:
            for n in v:
                if n not in generated_names:
                    probs.append("%s names v3_table row %r, which "
                                 "model/v3_table.py does not register" % (g, n))
        elif isinstance(v, dict) and v.get("no_v3_layer"):
            b = v["no_v3_layer"]
            cl = closure(b)
            if b not in cl or not os.path.isfile(os.path.join(ROOT, b)):
                probs.append("%s: bench %s does not exist" % (g, b))
            elif any(f.endswith("clocked_conform.vh") for f in cl):
                probs.append("%s claims %s has no V3 layer, but it includes "
                             "clocked_conform.vh" % (g, b))
        else:
            probs.append("%s is a CLOCKED scratch generator with no `v3` "
                         "declaration (rows, or a bench with no V3 layer)" % g)
    return probs


def main() -> int:
    print()
    print("=" * 78)
    print("  WF1 -- EVERY ACCEPTED IMAGE NAMES ITS WIRE == FEED WITNESS")
    print("=" * 78)
    imgs, probs = universe()
    # F1.5 (Wilson 11-09): the board images are native v2 -- read as they are
    listed, tokens = ci_runners()
    exempt = exempt_set()
    built = target_builds(REGISTRY)
    for k in sorted(built):
        print("  rebuilt %s (%d bytes) for a same_as_target check" % (k, len(built[k])))
    p2, rows = audit(imgs, REGISTRY, exempt, listed, tokens, built)
    probs += p2
    counts = {}
    print("  %-28s %-6s %-25s %s" % ("image", "feed", "status", "detail"))
    for n, fd, st, det in rows:
        counts[st] = counts.get(st, 0) + 1
        print("  %-28s %-6s %-25s %s" % (n, "+".join(sorted(fd)) or "-", st,
                                         det[:50]))
    print()
    print("  %d image(s): %s" % (len(rows), ", ".join(
        "%d %s" % (v, k) for k, v in sorted(counts.items()))))
    for n, (k, d) in sorted(REGISTRY.items()):
        if d.get("owed_hw"):
            print("  %s: %s -- owner: %s" % (n, OWED_HW, d["owed_hw"]["owner"]))
        if d.get("known_limit"):
            print("  %s: KNOWN LIMIT -- %s" % (n, d["known_limit"]))
        if d.get("covered_limit"):
            print("  %s: %s" % (n, d["covered_limit"]))
    rc = 0
    for p in probs:
        print("  *** %s" % p)
        rc = 1

    # ---- must-fire ----------------------------------------------------------
    # ⛔ PRICED ON THE REAL UNIVERSE: an entry removed, a stale entry, a
    # witness whose runner left CI, and a same_as whose bytes moved.
    print()
    print("  --- must-fire ---")
    def fires(label, reg, ims=imgs, lst=listed, tok=tokens, needle="", blt=built):
        got = audit(ims, reg, exempt, lst, tok, blt)[0]
        hit = any(needle in g for g in got)
        print("    %-52s %s" % (label, "red  ok" if hit else "*** MISSED"))
        return hit
    ok = True
    r1 = dict(REGISTRY)
    r1.pop("census_image.hex")
    ok &= fires("census_image's entry removed -> undeclared", r1,
                needle="census_image.hex carries")
    r2 = dict(REGISTRY)
    r2["smoke_image.hex"] = (OWED, {"gap": "x", "closes": "x"})
    ok &= fires("an entry on a no-feed image (smoke) -> stale", r2,
                needle="smoke_image.hex has no SHIFT")
    ok &= fires("the UART-rx witness's runner dropped from CI", REGISTRY,
                lst=listed - {"test/run_uartrx.py"},
                needle="not in ci/run_gates.sh")
    ims = dict(imgs)
    b = bytearray(ims["uart_rx_board.hex"])
    b[-1] ^= 1
    ims["uart_rx_board.hex"] = bytes(b)
    ok &= fires("the board image no longer the bench image", REGISTRY,
                ims=ims, needle="bytes differ")
    bl = dict(built)
    for k in bl:
        bb = bytearray(bl[k])
        bb[-1] ^= 1
        bl[k] = bytes(bb)
    ok &= fires("the board-target rebuild no longer the board image", REGISTRY,
                blt=bl, needle="TOOLCHAIN finding")
    ok &= fires("the board-target rebuild missing", REGISTRY,
                blt={}, needle="could not be rebuilt")
    r4 = dict(REGISTRY)
    r4["rxfast_image.hex"] = (MECHANISM, {"why": "drops by design"})
    ok &= fires("a MECHANISM with no check (rxfast, 'why' only)", r4,
                needle="MECHANISM with no `check`")
    ok &= fires("the rxfast mechanism check's runner dropped from CI",
                REGISTRY, lst=listed - {"test/run_rxfast.py"},
                needle="rxfast_image.hex: witness runner")
    ok &= fires("an INTERNAL image's check dropped from CI (onewire)",
                REGISTRY, lst=listed - {"test/run_onewire.py"},
                needle="onewire_image.hex is INTERNAL but its check")
    r3 = dict(REGISTRY)
    r3["corpus_all5.hex"] = (OWED, {"gap": "x", "closes": "x"})
    ok &= fires("an entry on an exempt (NON_ADMISSIBLE) image", r3,
                needle="corpus_all5.hex is exempt")
    # ⛔ Wilson 11-14: a row labelled hw whose runner is a simulation goes red
    r5 = dict(REGISTRY)
    r5["usbrx_main.hex"] = (WITNESS_HW, dict(REGISTRY["usbrx_main.hex"][1]))
    ok &= fires("WITNESS (hw) on a simulation runner (usbrx_main)", r5,
                needle="usbrx_main.hex is labelled WITNESS (hw) but its runner")
    r6 = dict(REGISTRY)
    r6["i2c_fram_fpga.hex"] = (WITNESS_HW, dict(REGISTRY["i2c_fram_fpga.hex"][1],
                                                runner="test/run_uartrx.py"))
    ok &= fires("WITNESS (hw) pointed at a simulation (i2c_fram_fpga)", r6,
                needle="i2c_fram_fpga.hex is labelled WITNESS (hw) but its "
                       "runner test/run_uartrx.py runs a SIMULATION")
    r7 = dict(REGISTRY)
    r7["onewire_fpga_image.hex"] = (WITNESS_SIM, REGISTRY["onewire_fpga_image.hex"][1])
    ok &= fires("WITNESS (sim) on a hardware record (onewire_fpga)", r7,
                needle="onewire_fpga_image.hex is labelled WITNESS (sim)")
    r8 = dict(REGISTRY)
    r8["uart_rx_board.hex"] = (WITNESS_HW, REGISTRY["uart_rx_board.hex"][1])
    ok &= fires("a same_as row relabelled hw (uart_rx_board)", r8,
                needle="uart_rx_board.hex is labelled WITNESS (hw) but is same_as")
    r9 = dict(REGISTRY)
    d9 = dict(REGISTRY["usbdev_dev.hex"][1])
    d9["owed_hw"] = {"owner": ""}
    r9["usbdev_dev.hex"] = (WITNESS_SIM, d9)
    ok &= fires("usbdev_dev's OWED (hw) part with no owner", r9,
                needle="usbdev_dev.hex: an OWED (hw) part")
    # the independent-decoder claim held to its runner: moved onto a runner
    # that never runs sigrok (usbbuf_usb's run_usbbuf), it must turn red
    r10 = dict(REGISTRY)
    k10, d10 = REGISTRY["usbbuf_usb.hex"] if "usbbuf_usb.hex" in REGISTRY else (None, None)
    if d10 is not None:
        d10 = dict(d10, decoder="sigrok usb_packet")
        r10["usbbuf_usb.hex"] = (k10, d10)
        ok &= fires("a sigrok decoder claimed on a runner without it", r10,
                    needle="usbbuf_usb.hex claims the independent decoder")
    else:
        print("    *** must-fire: usbbuf_usb.hex has no row to plant the decoder claim on")
        ok = False
    rc |= 0 if ok else 1

    # ---- V3's per-image table is current (WF2) ------------------------------
    # ⛔ The bench takes exempt / r_i / D_tol from `test/v3_table.vh` by its
    # loaded bytes; a stale table would judge a program by another's facts.
    import v3_table
    print()
    print("  --- test/v3_table.vh matches the registry, the bounds and the images ---")
    want = v3_table.text()
    cur = v3_table_currency(v3_table.OUT, want)
    if cur:
        print("  *** test/v3_table.vh is %s -- run `python model/v3_table.py`"
              % cur)
        rc = 1
    else:
        print("    current -- %d image(s), keyed by their bytes"
              % want.count("endcase  //"))
    # must-fire: an edited table, and a moved image byte, are both seen
    edited = want.replace("v3_tab = 16;", "v3_tab = 17;", 1)
    moved = bytearray(imgs["half_image.hex"])
    moved[200] ^= 1
    import tempfile
    fd, epath = tempfile.mkstemp(suffix="_v3_table.vh")
    with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(edited)
    try:
        seen_edit = v3_table_currency(epath, want) == "STALE" and edited != want
    finally:
        os.remove(epath)
    # ⛔ THE MOVED BYTE GOES THROUGH THE TABLE, not through fnv() alone (10-22
    # must-fire audit: this compared two hashes, which proves fnv differs and
    # nothing about the gate). The table is regenerated from a universe with
    # one half_image byte moved, and the TRACKED table must then read STALE.
    # (v3_table imports this file as the module `gate_wire_feed`, which is not
    # `__main__` when the gate runs as a script: patch THAT module)
    import gate_wire_feed as wfmod
    real_universe = wfmod.universe
    try:
        def moved_universe():
            u, p = real_universe()
            u["half_image.hex"] = bytes(moved)
            return u, p
        wfmod.universe = moved_universe
        moved_text = v3_table.text()
    finally:
        wfmod.universe = real_universe
    seen_move = v3_table_currency(v3_table.OUT, moved_text) == "STALE"
    print("    must-fire: a hand-edited bound is not the generated text  %s"
          % ("red  ok" if seen_edit else "*** MISSED"))
    print("    must-fire: one image byte moved makes the table STALE     %s"
          % ("red  ok" if seen_move else "*** MISSED"))
    rc |= 0 if (seen_edit and seen_move) else 1

    # ---- S1g: every clocked scratch generator names its V3 rows (static) ---
    print()
    print("  --- every clocked scratch generator is registered in v3_table ---")
    sys.path.insert(0, os.path.join(ROOT, "test"))
    import copy
    import sim_run
    gnames = {n for n, *_r in v3_table.GENERATED + v3_table.GENERATED_RXBW}
    gens = sim_run.SCRATCH_GENERATORS
    sp = scratch_v3_problems(gens, gnames)
    for p in sp:
        print("    *** %s" % p)
    if sp:
        rc = 1
    else:
        print("    %d clocked generator(s), each with its rows or a bench "
              "with no V3 layer" % sum(1 for e in gens.values()
                                       if e.get("clocked")))
    g1 = copy.deepcopy(gens)
    g1["make_smoke_image --ckhalf"].pop("v3", None)
    g2 = copy.deepcopy(gens)
    g2["make_smoke_image --ckhalf"]["v3"] = ["phases_run: no_such.hex"]
    g3 = copy.deepcopy(gens)
    g3["run_reload"]["v3"] = {"no_v3_layer": "test/tb_trace.v"}
    for what, g in (("the S1g state: --ckhalf with no `v3`", g1),
                    ("a row v3_table does not register", g2),
                    ("'no V3 layer' on a bench that has one", g3)):
        red = bool(scratch_v3_problems(g, gnames))
        print("    must-fire: %-44s %s" % (what, "red  ok" if red
                                            else "*** MISSED"))
        if not red:
            rc = 1

    # ---- the five published lanes ------------------------------------------
    print()
    print("  --- the published lanes: an exact witness at the published rate ---")
    for lane, (kind, d) in sorted(PUBLISHED.items()):
        print("    %-18s %9s Hz %-8s %s" % (lane, d.get("rate_hz"), kind,
                                            d.get("image")
                                            or d.get("gap", "")[:80]))
    pp = published_problems(REGISTRY, PUBLISHED)
    for p in pp:
        print("  *** %s" % p)
        rc = 1
    bent = dict(PUBLISHED)
    bent["UART-tx 115200"] = (WITNESS_SIM, {"image": "census_image.hex",
                                            "rate_hz": 115200})
    hit = bool(published_problems(REGISTRY, bent))
    print("    must-fire: a lane claiming an OWED image as witness   %s"
          % ("red  ok" if hit else "*** MISSED"))
    rc |= 0 if hit else 1
    swap = dict(PUBLISHED)
    i2c = next(k for k in swap if k.startswith("I²C"))
    swap[i2c] = (WITNESS_SIM, swap[i2c][1])
    hit = any("one never stands" in p for p in published_problems(REGISTRY, swap))
    print("    must-fire: the I²C lane's hardware witness shown as sim %s"
          % ("red  ok" if hit else "*** MISSED"))
    rc |= 0 if hit else 1
    norate = dict(PUBLISHED)
    k, (kind0, d0) = next(iter(sorted(norate.items())))
    norate[k] = (kind0, {x: v for x, v in d0.items() if x != "rate_hz"})
    hit = any("rated speed" in p for p in published_problems(REGISTRY, norate))
    print("    must-fire: a lane with no numeric rated speed        %s"
          % ("red  ok" if hit else "*** MISSED"))
    rc |= 0 if hit else 1

    owed_lanes = sum(1 for k, _d in PUBLISHED.values() if k == OWED)
    print()
    # ⭐ THE LOCK RULE (Wilson): zero OWED PUBLISHED lanes -- the claims made
    # to the outside world. INTERNAL images are not published claims.
    print("  OWED published lanes: %d -- the lock requires 0 at the sub-v1 SHA. "
          "INTERNAL images (%d) are checked another way and are not published "
          "claims." % (owed_lanes, counts.get(INTERNAL, 0)))
    print("  GATE wire-feed: %s" % ("PASSED" if rc == 0 else "*** FAILED"))
    return rc


if __name__ == "__main__":
    sys.exit(main())
