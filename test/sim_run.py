"""sim_run -- THE ONE PATH A SIMULATION RUN TAKES (Wilson 10-19, option 2).

⛔⛔ WHY. The bench lookup that refuses a clocked image with no A2 bound
(`benchset.a2_slack_arg`, fail-closed since 23daef3) was called by 4 of the
35 scripts that load an image into a bench that reads the bound; the other 29
ran their images with nobody asking. Detecting the 29 was not enough (Wilson):
skipping the lookup must be IMPOSSIBLE BY CONSTRUCTION. So every simulation
RUN -- `vvp`, a Verilator-built binary, cocotb's image load -- takes its
command from this module, and `model/gate_sim_runs.py` is red on any run that
does not. Building (iverilog / verilator compile) is not a run: it loads no
program image.

THE CONTRACT:
  vvp(args, images) -> [vvp] + args, after the lookup (the only place a vvp
  command is built); argv(cmd, images) -> cmd, UNCHANGED, after the lookup,
  for any other run. `images` is REQUIRED:
  a list of image paths (repo-relative or absolute); [] = "this run loads no
  program image". Per image, at run time, from the shared classification:
    * no clocked open-drain lane -> passes ("bound not required")
    * clocked, with a bound in test/clocked_a2_bounds.json -> passes
    * clocked, NO bound, not in benchset.A2_UNBOUNDED_EXEMPT -> REFUSED:
      `SimRefused`, naming the image, before anything runs
  The caller keeps its own subprocess call, so a run's output cannot change;
  the Python form adds ONE stamp line on the CALLER's stdout per run (never
  in the simulation's captured output). The shell form is silent on a pass.

⭐ AND IT ENFORCES (queue 3b, Wilson: "bound exists but isn't enforced is half
a guarantee"). When exactly one image of a run has a bound record, its
`+A2SLACK` is APPENDED to the run unless the command already carries one (the
sweep's arms, a2_run.sh's deliberately light arm). Two different bounded
images in one run are refused as ambiguous. The rewire commit only checked,
because point 5 forbade changing outputs there; this one changes them on
purpose, arm by arm, against a stamped prediction
(probe_reports/a2slack_injection_prediction.txt).

SHELL: `python test/sim_run.py check [--bench TOP] [+PLUSARG ...] [image ...]`
(exit 3 naming the image on a refusal; no argument = loads no image).
`ci/tools.sh` wraps it as `sim_exec "<images>" <command...>`.
"""
from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if HERE not in sys.path:
    sys.path.insert(0, HERE)


class SimRefused(RuntimeError):
    """A clocked image with no A2 bound: the run is refused."""


def _rel(p):
    a = p if os.path.isabs(p) else os.path.join(ROOT, p)
    try:
        return os.path.relpath(a, ROOT).replace(os.sep, "/")
    except ValueError:
        return a


# ---------------------------------------------------------------------------
# IMAGES OUTSIDE THE UNIVERSE (Wilson 10-19): resolved by CONTENT and by
# PROVENANCE, never by name.
#   * a byte-identical copy of a universe image (clean_room / check_reset_shift
#     temp copies, a renamed file) takes THAT image's bound, whatever its name;
#   * any other image is a SCRATCH image. Not clocked -> passes. Clocked ->
#     passes only if a REGISTERED generator created it THIS RUN, under scratch
#     (`scratch_image` below writes the provenance); else refused, naming it.
# ⛔ The basename record lookup alone was a naming loophole: a scratch file
#   called like a universe image would have borrowed that image's bound.
# ---------------------------------------------------------------------------
import fnmatch as _fn
import hashlib as _hl
import json as _js
import tempfile as _tf
import time as _time

#: ⛔⛔ THE SCRATCH-IMAGE REGISTRY, per GENERATOR (Wilson 10-19). Only a
#: generator listed here may produce a CLOCKED image that runs without an A2
#: bound, and only under scratch, this run. Measured, not guessed: the entries
#: come from the record-mode pass (probe_reports/launch_helper_prediction.txt).
#:   id -> {"script": the generating script, "pattern": output basename glob,
#:          "clocked": True, "why": the reason it runs without a bound}
SCRATCH_GENERATORS: dict = {
    "run_fpga_loader": {
        "script": "fpga/sim/run_fpga_loader.py", "pattern": "ldmf_*.hex",
        "clocked": True,
        "why": "F1.5 (Wilson 11-09): the board's UART image with its v2 MAGIC "
               "corrupted, booted by the FPGA glue -- judged by the CHIP's "
               "refusal (bad_magic, CONFIG_ERR, no frames back), not by the "
               "A2 gap; it never runs",
        "v3": {"no_v3_layer": "fpga/sim/tb_fpga_loader.v"}},
    "gate_clock_cross": {
        "script": "model/gate_clock_cross.py", "pattern": "probe_xclk_*.hex",
        "clocked": True,
        "why": "the shipped programs assembled at BOTH targets' clocks (Wilson "
               "11-03), run on tb_xclock with no peer and judged in "
               "nanoseconds against each other -- not the A2 gap",
        "v3": {"no_v3_layer": "test/tb_xclock.v"}},
    "make_smoke_image --ckhalf": {
        "script": "test/make_smoke_image.py", "pattern": "probe_*.hex",
        "clocked": True,
        "why": "the F1 phase instrument with every lane HALF_HIGH, for "
               "phases_run.sh / gate_um10204: it measures t_HIGH / t_LOW / "
               "t_SU;DAT / t_HD;DAT against UM10204, not the A2 gap",
        "v3": ["phases_run: probe_ckhalf.hex"]},
    "run_ckack": {
        "script": "test/run_ckack.py", "pattern": "ckack*.hex",
        "clocked": True,
        "why": "the clocked I2C random read against a stretching peer "
               "(ruling ACK): judged by chip bytes == sigrok bytes at every "
               "stretch, and by its v3_table row",
        "v3": ["run_ckack: ckack.hex", "run_ckack: ckack_half.hex"]},
    # Track 0 (12-06): the Standard-mode I2C read on tb_t0, which has no V3 layer (no
    # clocked_conform.vh); judged by tb_t0's target, sigrok's i2c and UM10204's table
    "run_smbus": {
        "script": "test/run_smbus.py", "pattern": "smb_*.hex",
        "clocked": True,
        "why": "the SMBus / PMBus PEC transactions (PEC generated and checked by the CRC unit) "
               "against tb_t0's SMBus device: judged by the device, sigrok's i2c, an independent "
               "CRC-8 and the chip's verdict pin, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_t0.v"}},
    "run_i2cread": {
        "script": "test/run_i2cread.py", "pattern": "i2cread_*.hex",
        "clocked": True,
        "why": "the 100 kHz I2C read (pointer write, Sr, two bytes, NACK) against tb_t0's "
               "UM10204 target: judged by chip bytes == target == sigrok and by the "
               "Standard-mode timing table measured off the bus, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_t0.v"}},
    "run_cktx": {
        "script": "test/run_cktx.py", "pattern": "cktx.hex",
        "clocked": True,
        "why": "TX4's clocked widths 1..8 image: judged by Layer V2/V3 "
               "against its v3_table row",
        "v3": ["run_cktx: cktx.hex"]},
    "run_reload": {
        "script": "test/run_reload.py", "pattern": "i2c_write.hex",
        "clocked": True,
        "why": "tb_reload's I2C write program: judged by the FRAM bytes "
               "written across a reload, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_reload.v"}},
    "gate_v2_equiv": {
        "script": "model/gate_v2_equiv.py", "pattern": "v2eq_*.hex",
        "clocked": True,
        "why": "v2 step 2's equivalence gate: translate(v1 image) variants --"
               " falloff, the cleared-magic refusal, the encoding must-fires --"
               " judged by v1 == v2 on tb_equiv's decoded dispatch + pin"
               " stream, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_equiv.v"}},
    # ⛔ Wilson 11-21 (provenance for every image outside the universe): the v1 side of the
    # same gate -- simulated on the v1-lock engine, unregistered until then (its unclocked
    # images were never asked for provenance). `pin_rev`: the record names the commit the
    # tag resolved to when the file was written, and its source; provenance() resolves the
    # tag AGAIN and refuses on any difference, so a moved pin shows.
    "gate_v2_equiv_v1": {
        "script": "model/gate_v2_equiv.py", "pattern": "v1_*.hex",
        "clocked": True, "pin_rev": "v1-lock",
        "why": "v2 step 2's equivalence gate, v1 side: the v1-lock images as committed"
               " at the pinned commit (git show v1-lock:test/<n>) and falloff as"
               " v1's own store_probe / pe_isa build it, run on the v1-lock engine --"
               " judged by v1 == v2 on tb_equiv, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_equiv.v"}},
    "run_branch_check": {
        "script": "test/run_branch_check.py", "pattern": "brchk_*.hex",
        "clocked": True,
        "why": "v2 primitive 1's branch corpus (test/branch_corpus.py) and its"
               " packed-past-the-encoder refusal arms: judged by"
               " branch_check.vh's PC / head / stall counters on tb_equiv,"
               " not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_equiv.v"}},
    "run_arm2": {
        "script": "test/run_arm2.py", "pattern": "arm2_*.hex",
        "clocked": True,
        "why": "v2 primitive 3 bundle 1: the two-pin level ARM's scenario"
               " images, judged cycle for cycle against run_arm2's golden"
               " (fire = max(armed, last drive + 2), out = fire + the edge"
               " ARM's K) on tb_arm2, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_arm2.v"}},
    "run_pair": {
        "script": "test/run_pair.py", "pattern": "pair_*.hex",
        "clocked": True,
        "why": "v2 primitive 3 bundle 2: the pin pair / SHIFTI / self-timed byte"
               " images, judged cycle for cycle against run_pair's golden"
               " waveform on tb_pair, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_pair.v"}},
    "run_flags": {
        "script": "test/run_flags.py", "pattern": "flags_*.hex",
        "clocked": True,
        "why": "the inter-lane event flags (Wilson 11-19): POST / WAIT images,"
               " judged by the waiter's edges against the poster's on tb_pair,"
               " not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_pair.v"}},
    "run_slotbuf": {
        "script": "test/run_slotbuf.py", "pattern": "slotbuf_*.hex",
        "clocked": True,
        "why": "the slot buffer, piece 2 (Wilson 11-21): contention images for the"
               " slot requester's contracts on tb_pair, judged by pe_engine's SLOT"
               " assertions and their must-fires, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_pair.v"}},
    "run_ftflush": {
        "script": "test/run_ftflush.py", "pattern": "ftflush_*.hex",
        "clocked": True,
        "why": "the slot buffer, piece 3 (Wilson 11-22): FALLTHROUGH ARM images with"
               " the edge swept cycle by cycle on tb_arm2, judged by pe_engine's FT"
               " flush assertions (K1-K6) and their must-fires, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_arm2.v"}},
    "gate_replay_k6": {
        "script": "model/gate_replay_k6.py", "pattern": "replayk6_*.hex",
        "clocked": True,
        "why": "item 7 (12-07): run_ftflush's FALLTHROUGH images and gate_lane_cert check 26's"
               " hnpf image traced on tb_arm2 (+K6COLS), judged by the K6 model replay"
               " (replay_k6: every field, TagProv) and pe_engine's assertions, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_arm2.v"}},
    "run_drive_sample": {
        "script": "test/run_drive_sample.py", "pattern": "ds_*.hex",
        "clocked": True,
        "why": "DRIVE_SAMPLE (Wilson 11-20): the full-duplex round trip vs tb_ds's"
               " SPI target, the sample-age measurement and the refusals, judged"
               " on tb_ds, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_ds.v"}},
    "run_symgen": {
        "script": "test/run_symgen.py", "pattern": "symgen_*.hex",
        "clocked": True,
        "why": "the symbol generator (Wilson 11-17): its config / SER images,"
               " judged cycle for cycle against test/symgen_model.py on tb_pair,"
               " not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_pair.v"}},
    "run_usbbuf": {
        "script": "test/run_usbbuf.py", "pattern": "usbbuf_*.hex",
        "clocked": True,
        "why": "v2 primitive 3 bundle 5: the response buffer / READY / IN-DATA-ACK"
               " images, judged by the device's packets bit for bit against"
               " run_usbbuf's golden on tb_usbbuf, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_usbbuf.v"}},
    "run_usbaddr": {
        # ⭐ Wilson 11-14: the device image is written as usbdev_dev.hex (the
        # wire-feed row's name), in the gate path and the coverage arms alike
        "script": "test/run_usbaddr.py", "pattern": ("usbaddr_*.hex", "usbdev_dev.hex"),
        "clocked": True,
        "why": "v2 primitive 3 bundle 6: the USB device program (address, token"
               " check, decisions after the packet), judged by the device's"
               " packets bit for bit and its address/READY changes against"
               " usbdev's golden on tb_usbdev, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_usbdev.v"}},
    # 12-25: the switchboard's LIVE run (fpga/sim/run_bench_live.py): the same device image
    "run_bench_live": {
        "script": "fpga/sim/run_bench_live.py", "pattern": ("benchlive_*.hex",),
        "clocked": True,
        "why": "the USB device program behind the bench glue's LIVE run ('P' pushes, the escaped"
               " stream), judged by tb_bench_core's LIVE steps (the notice, the fence, READY), not"
               " by the A2 gap",
        "v3": {"no_v3_layer": "fpga/sim/tb_bench_core.v"}},
    # 12-25: USB enumeration end to end (Windows-shaped host, the host-MCU responder of
    # fpga/host/usb_responder.py): the same device image, written under its own name
    "run_usbenum": {
        "script": "test/run_usbenum.py", "pattern": ("usbenum_dev.hex",),
        "clocked": True,
        "why": "the USB device program enumerated as a HID keyboard and typing, judged by every"
               " device packet bit for bit against the chip model's prediction and by the host's"
               " view (descriptors, address, toggles, key reports) and sigrok, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_usbdev.v"}},
    "run_usbrst": {
        "script": "test/run_usbrst.py", "pattern": ("usbrst_*.hex", "usbdev_dev.hex"),
        "clocked": True,
        "why": "v2 primitive 3 bundle 6: the bus reset / fence / reset notice"
               " images, judged against usbdev's golden on tb_usbdev, not by"
               " the A2 gap",
        "v3": {"no_v3_layer": "test/tb_usbdev.v"}},
    "run_usbcrc": {
        "script": "test/run_usbcrc.py", "pattern": "usbcrc_*.hex",
        "clocked": True,
        "why": "v2 primitive 3 bundle 4: the USB RX CRC16 + virtual-pin flags image,"
               " judged by its ACK/NAK decisions and branch flags against"
               " run_usbcrc's golden on tb_usbrx, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_usbrx.v"}},
    "run_usbrx": {
        "script": "test/run_usbrx.py", "pattern": "usbrx_*.hex",
        "clocked": True,
        "why": "v2 primitive 3 bundle 3: the USB receive images (NRZI, unstuffing,"
               " re-anchoring), judged byte for byte against run_usbrx's golden"
               " decode of the host line it drives on tb_usbrx, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_usbrx.v"}},
    "gate_usb_sweep": {
        "script": "model/gate_usb_sweep.py", "pattern": "usbsweep_*.hex",
        "clocked": True,
        "why": "Wilson 11-13 condition 4: usb_nostall / usb_j2_nb / usb_br1_window measured"
               " on the admissible sweep (bytes, J <= 2, no stall, the 31-cycle window bound),"
               " judged by run_usbrx's golden on tb_usbrx, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_usbrx.v"}},
    "run_pit_capture": {
        "script": "test/run_pit_capture.py", "pattern": "pitcap_*.hex",
        "clocked": True,
        "why": "v2 PIT chunk 1: SNIFF images (the SN magic, a wire mask, an empty"
               " store) whose capture is judged byte for byte against"
               " model/pit_capture_golden.py, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_pit.v"}},
    "run_pit_rt": {
        "script": "test/run_pit_rt.py", "pattern": "rt_*_emu.hex",
        "clocked": True,
        "why": "v2 PIT item 2, the round trip (Wilson 11-06): the EMULATOR"
               " image pe_asm assembles from an emitted spec (SPI / I2C"
               " master), run on tb_rt beside a sniffing chip and judged by"
               " the sniffer's regenerated record against the original's"
               " claims, not by the A2 gap",
        "v3": {"no_v3_layer": "test/tb_rt.v"}},
}

#: ruling M3's sentinel (test/store_run.sh): the shipped images padded with the store filler
#: and the falloff must-fire (unclocked, outside the universe) -- registered 11-21 when the
#: provenance rule reached unclocked images and refused falloff.hex (a ci-only gate)
SCRATCH_GENERATORS["store_probe"] = {
    "script": "test/store_probe.py", "pattern": ("falloff.hex", "pad_*.hex"),
    "clocked": False,
    "why": "ruling M3's store sentinel: shipped images written whole with the store filler "
           "(Layer M must stay quiet) and the falloff must-fire (a lane with no terminating "
           "REARM, named at the first filler address) -- judged by Layer M, not the A2 gap"}

#: the ci-only runners whose UNCLOCKED scratch images the provenance rule reached (11-21):
#: each was refused on its first simulated image until registered here
for _g, _s, _p, _w in (
        ("run_onewire", "test/run_onewire.py", "ow_*.hex",
         "the 1-Wire master's images (onewire.build), judged against the 1-Wire model"),
        ("run_v2window", "test/run_v2window.py", "v2win.hex",
         "the v2 window image, judged by its UART windows on the bench"),
        ("run_w_sweep", "test/run_w_sweep.py", "w_*.hex",
         "W1's five-lane families (make_smoke_image.build_five), judged by the sweep's kill audit"),
        ("run_dstar_check", "test/run_dstar_check.py", ("probe_ds*.hex", "probe_dsmix_*.hex"),
         "the D* sweep's five-lane cells (make_smoke_image.build_five / build_five_dl; a2/dstar "
         "12-24: written under scratch, they were refused from the committed tree), judged by "
         "tb_jlane's released-with-an-empty-head counts"),
        ("run_within_mf", "test/run_within_mf.py",
         ("abort_inside.hex", "abort_late.hex", "continue_inside.hex", "continue_late.hex",
          "wf_*.hex"),
         "the poset compiler's WITHIN arms (wf_*: the WIN form, POS-1), judged by their frames, "
         "notices and the lane's final status"),
        ("run_window", "test/run_window.py", "win_*.hex",
         "the window counter's arms (WIN + windowed ARM, every prescale), judged by run_window"),
        ("run_window_top", "test/run_window_top.py", "win_*.hex",
         "the window counter at the top of its range (hi 1023 at x4096), judged by run_window"),
        ("run_crc", "test/run_crc.py", "crc_*.hex",
         "the CRC unit's arms (TX append on SHIFT / SER, RX check), judged by run_crc against crc_model"),
        ("run_can", "test/run_can.py", "can_*.hex",
         "CAN-shaped frames into CAN mode (destuff, CRC15, verdicts), judged by run_can"),
        ("run_recv", "test/run_recv.py", "recv_*.hex",
         "the recovered receive (clock recovery) against an off-nominal peer, judged by run_recv"),
        # Track 0 (12-06): protocol images against tb_t0's independent peers
        ("run_jtag", "test/run_jtag.py", "jtag_*.hex",
         "JTAG IDCODE reads against tb_t0's TAP peer, judged by run_jtag and sigrok's jtag"),
        ("run_mdio", "test/run_mdio.py", "mdio_*.hex",
         "MDIO clause-22 frames against tb_t0's PHY peer, judged by run_mdio and sigrok's mdio"),
        ("run_spiflash", "test/run_spiflash.py", "spiflash_*.hex",
         "READ JEDEC ID against tb_t0's SPI flash peer, judged by run_spiflash and sigrok's spiflash"),
        ("run_10baset", "test/run_10baset.py", "eth_*.hex",
         "10BASE-T NLPs + a frame with its on-chip CRC-32 observed on tb_t0, judged by an "
         "independent Manchester decoder and zlib.crc32"),
        ("run_manch", "test/run_manch.py", "manch_*.hex",
         "Manchester frames from the symbol generator observed on tb_t0, judged by run_manch's "
         "edge-interval decoder and sigrok's ook, not by the generator's golden model"),
        ("run_nec", "test/run_nec.py", "nec_*.hex",
         "NEC IR frames (the unit engine and the 38 kHz carrier) observed on tb_t0, judged by "
         "sigrok's ir_nec and run_nec's carrier / envelope reader"),
        ("run_i2s", "test/run_i2s.py", "i2s_*.hex",
         "I2S frames (symbol-generator BCLK + SD, LEVEL WS) observed on tb_t0, judged by "
         "run_i2s's receiver and sigrok's i2s"),
        ("run_dmx", "test/run_dmx.py", "dmx_*.hex",
         "DMX512 frames (BREAK, MAB, 513 slots) observed on tb_t0, judged by run_dmx's wire "
         "reader, E1.11 timing and sigrok's dmx512"),
        ("run_irig", "test/run_irig.py", "irig_*.hex",
         "the IRIG-B + 1PPS unit engine locked to tb_t0's reference PPS, judged by run_irig's "
         "frame reader, sigrok's pwm and the realtime unit spacing"),
        ("run_spimodes", "test/run_spimodes.py", "spimodes_*.hex",
         "the READ JEDEC ID transaction in SPI modes 0-3 against tb_t0's flash peer, judged by "
         "run_spimodes and sigrok's spi + spiflash per mode"),
        ("run_ps2", "test/run_ps2.py", "ps2_*.hex",
         "PS/2 frames from tb_t0's device peer, judged by run_ps2 and sigrok's ps2"),
        ("run_swd", "test/run_swd.py", "swd_*.hex",
         "SWD DPIDR reads against tb_t0's SW-DP peer, judged by run_swd and sigrok's swd"),
        ("run_v2e2_backstop", "test/run_v2e2_backstop.py", "v2e2_*.hex",
         "raw images past pe_isa (FT ARM at an FT ARM's PC+1 / PC+2), judged by the V2E2 backstop gate"),
        ("gate_sda_hold", "model/gate_sda_hold.py", "i2cframe_d*.hex",
         "build_i2cframe(d) at each SDA-hold delay, judged by the hold gate"),
        # ⭐ 11-30 (Wilson: register them -- one provenance rule, each generator named): four more
        # writers the 11-21 rule reached, refused in CI's meta-slow seams and the ln1 job since
        ("gate_corpus_trace", "test/gate_corpus_trace.py", "spim_d4.hex",
         "corpus.build_spi_master(d=4) written whole, judged by EX1's pinned census"),
        ("run_uartrx", "test/run_uartrx.py", "uart_*_*.hex",
         "uart_rx.build(T, variant) at T and T_MIN, judged by the runner's frames and its refusals"),
        ("run_wirefeed_mf", "test/run_wirefeed_mf.py",
         ("ws2812_sub3_rearm0.hex", "ws2812_sub3_rearm21_altered.hex"),
         "the delay-0 and altered wire-feed images, judged by the refusal they must draw"),
        ("ln1_replay", "ci/ln1_replay.py",
         ("u[0-9]*.hex", "m[0-9]*.hex", "mb[0-9]*.hex", "mc[0-9]*.hex", "adv[0-9]*.hex",
          "advk[0-9]*.hex", "drift[0-9]*.hex", "driftk[0-9]*.hex",
          "stress_image.hex", "census_image.hex"),
         "LN1's five-lane families and the two gitignored lockstep images, judged by the Lean "
         "replay of JLane.step"),
        # ⭐ 12-01: the other four the same rule refused, in the push shards (uart / rxbw /
        # sim1): each gate stopped at its FIRST refused image, so every image each one
        # simulates is listed, not only the one CI named
        ("run_uarttx", "test/run_uarttx.py", "uart_tx_msb.hex",
         "uart_tx.build at T_NOMINAL with the MSB-first variant, judged by the runner's frames"),
        ("run_reload_unclocked", "test/run_reload.py", ("spim_mode0.hex", "ow_img.hex"),
         "tb_reload's SPI mode-0 and 1-Wire images (its I2C image is the clocked run_reload "
         "entry), judged by the bytes across a reload"),
        ("run_rxfast", "test/run_rxfast.py", "probe_wf_rxfast*.hex",
         "make_smoke_image --rxfast d (24, 60), built by the runner's child and recorded by "
         "the runner, judged by the drop count and the d = 60 must-fire"),
        ("run_rxbw", "test/run_rxbw.py", "probe_rxfast.hex",
         "make_smoke_image --rxfast d per sweep point, built by the runner's child and "
         "recorded by the runner each time, judged by the bandwidth reading"),
        # ⭐ 12-23 (recert-60): refused on its first simulated image (the mode-0 arm's
        # scratch build) until registered here, the same way as the 11-21 batch
        ("run_spifram", "test/run_spifram.py", "corpus_spim_*.hex",
         "corpus.build_spi_master in SPI mode 0 / with SCK inverted, judged by run_spifram's "
         "own MB85RS64V check (chip RX == sigrok MISO == the written bytes)")):
    SCRATCH_GENERATORS[_g] = {"script": _s, "pattern": _p, "clocked": False,
                              "why": _w + " -- not by the A2 gap"}
del _g, _s, _p, _w

#: THE BENCH SWITCHBOARD'S OWN PROGRAMS (12-11, docs/HW_VALIDATION_PLAN.md A6): the images the
#: switchboard simulation (fpga/sim/run_bench_core.py, via fpga/sim/bench_feed.py) writes for
#: programs adapted to the real bench parts (fpga/sim/bench_progs.py) that belong to no Track 0
#: runner's family. (The others keep their family's generator id and pattern.)
SCRATCH_GENERATORS["run_bench_core"] = {
    "script": "fpga/sim/run_bench_core.py", "pattern": "bench_*.hex", "clocked": True,
    "why": "a bench program (fpga/sim/bench_progs.py) through the switchboard glue against a model "
           "of the real part, judged by the part judge (fpga/host/part_judges.py) and the "
           "protocol's own judge -- not by the A2 gap",
    "v3": {"no_v3_layer": "fpga/sim/tb_bench_core.v"}}
#: (12-27) the melody's chip arm (fpga/sim/run_glue_song.py): a byte-for-byte scratch copy of the
#: exported program progs/av_melody/image.hex, run through the same switchboard glue
SCRATCH_GENERATORS["run_glue_song"] = {
    "script": "fpga/sim/run_glue_song.py", "pattern": "glue_song_*.hex", "clocked": True,
    "why": "the melody's exported program (bench_progs.AvMelody) through the switchboard glue, judged "
           "by run_glue_song's own I2S / DMX model comparison -- not by the A2 gap",
    "v3": {"no_v3_layer": "fpga/sim/tb_bench_core.v"}}

#: ⛔⛔ THE GENERATED SWEEP-ARM IMAGES (Wilson 11-21): each `coverage_arms` writer records
#: provenance on the probe_cov file it writes, so a stale file from an earlier run cannot
#: pass as current. One entry per writer, LOCKED TO ITS DIRECTORY (`dir`): any image name
#: in it, no other directory. module -> (its probe_cov dir, the bench that runs its arms)
COV_WRITERS = {
    "run_arm2": ("probe_cov_arm2", "test/tb_arm2.v"),
    "run_symgen": ("probe_cov_symgen", "test/tb_pair.v"),
    "run_drive_sample": ("probe_cov_ds", "test/tb_ds.v"),
    "run_pair": ("probe_cov_pair", "test/tb_pair.v"),
    "run_flags": ("probe_cov_flags", "test/tb_pair.v"),
    "run_usbbuf": ("probe_cov_usbbuf", "test/tb_usbbuf.v"),
    "run_usbaddr": ("probe_cov_usbdev", "test/tb_usbdev.v"),
    "run_usbrx": ("probe_cov_usbrx", "test/tb_usbrx.v"),
    "run_pit_s12": ("probe_cov_s12", "test/tb_pit.v"),
    "run_pit_clk": ("probe_cov_clk", "test/tb_pit.v"),
    # the slot buffer's points (Wilson 11-24): reach only, each runner judges
    "run_ftflush": ("probe_cov_ftflush", "test/tb_arm2.v"),
    "run_slotbuf": ("probe_cov_slotbuf", "test/tb_pair.v"),
    # the window counter, the V2E2 backstop, clock recovery and CAN receive (Nathan 12-02, Q2):
    # their gates' own arms on tb_within / tb_recv, which the sweep now runs -- reach only
    "run_window": ("probe_cov_window", "test/tb_within.v"),
    "run_v2e2_backstop": ("probe_cov_v2e2", "test/tb_within.v"),
    "run_recv": ("probe_cov_recv", "test/tb_recv.v"),
    "run_can": ("probe_cov_can", "test/tb_recv.v"),
    # the CRC unit (opcode 15, Nathan 12-06): run_crc's clean arms and its non-owner refusal on
    # tb_crc -- reach only, run_crc judges
    "run_crc": ("probe_cov_crc", "test/tb_crc.v"),
}
COV_SUFFIX = ".coverage_arms"
for _m, (_d, _b) in COV_WRITERS.items():
    SCRATCH_GENERATORS[_m + COV_SUFFIX] = {
        "script": "test/%s.py" % _m, "pattern": "*.hex", "dir": _d, "clocked": True,
        "why": "the coverage sweep's generated arm images (benchset pygen), written by "
               "%s.coverage_arms under %s -- the sweep measures reach; the runner "
               "judges" % (_m, _d),
        "v3": {"no_v3_layer": _b}}
del _m, _d, _b


def cov_image(module, path):
    """A `coverage_arms` writer's provenance on the probe_cov image it just wrote."""
    return scratch_image(module + COV_SUFFIX, path)


def _dir_ok(path, g):
    """a generator with a `dir` writes only there (its probe_cov directory)"""
    return not g.get("dir") or os.path.basename(os.path.dirname(os.path.abspath(path))) == g["dir"]
# ⛔⛔ `v3` IS REQUIRED ON EVERY CLOCKED ENTRY (S1g, 10-22): the GENERATED
# names in model/v3_table.py that register this generator's images, or the
# bench that loads them and has no V3 layer (its include closure carries no
# clocked_conform.vh -- gate_wire_feed verifies that). `--ckhalf` had no row,
# V3-ID stopped both CE1 arms FATAL, and nothing static said so.

TOKEN_ENV = "SIM_RUN_TOKEN"
MANIFEST = ".sim_run_scratch.json"


def run_token():
    """This run's token. Set once and EXPORTED to the environment, so every
    process this run starts (generators, shell scripts, their checks) shares
    it; ci/tools.sh sets it for shell scripts sourced first."""
    t = os.environ.get(TOKEN_ENV)
    if not t:
        t = "%d-%s" % (os.getpid(), _hl.sha256(os.urandom(16)).hexdigest()[:12])
        os.environ[TOKEN_ENV] = t
    return t


#: path-component prefixes that are scratch by .gitignore: `probe_*` (the
#: project's scratch rule) and `test/sim_build*` (the runners' build dirs)
SCRATCH_PREFIXES = ("probe_", "sim_build")


_GIT = []


def _git(*args):
    """Run git in ROOT -> CompletedProcess or None. `git`, then `git.exe`: WSL's
    own git cannot read a Windows worktree's .git file, the Windows one can."""
    import subprocess
    for exe in ([_GIT[0]] if _GIT else ["git", "git.exe"]):
        root = ROOT
        if exe == "git.exe" and ROOT.startswith("/"):
            # Windows git needs the Windows form of a /mnt/<drive> path
            try:
                w = subprocess.run(["wslpath", "-w", ROOT], capture_output=True,
                                   text=True)
            except OSError:
                continue
            if w.returncode:
                continue
            root = w.stdout.strip()
        try:
            r = subprocess.run([exe, "-C", root] + list(args),
                               capture_output=True, text=True)
        except OSError:
            continue
        if r.returncode in (0, 1) and "not a git repository" not in r.stderr:
            if not _GIT:
                _GIT.append(exe)
            return r
    return None


_TRACKED = []


def _tracked():
    """The set of tracked paths (repo-relative, '/'), or None if git cannot
    answer."""
    if not _TRACKED:
        r = _git("ls-files", "-z")
        _TRACKED.append(None if r is None or r.returncode
                        else set(p for p in r.stdout.split("\0") if p))
    return _TRACKED[0]


def is_scratch(path, tracked=None):
    """Under the system temp dir; or under the repo on a scratch path
    component (SCRATCH_PREFIXES) that git confirms is IGNORED and NOT TRACKED
    (Wilson 10-19). Anything else in the repo is the committed tree and gets no
    scratch pass -- and so does everything in it if git cannot answer (fail
    closed). `tracked` is for the must-fires."""
    a = os.path.normcase(os.path.abspath(path))
    tmp = os.path.normcase(os.path.abspath(_tf.gettempdir()))
    if a.startswith(tmp + os.sep):
        return True
    root = os.path.normcase(os.path.abspath(ROOT))
    if not a.startswith(root + os.sep):
        return False
    rel = os.path.relpath(os.path.abspath(path), os.path.abspath(ROOT))
    if not any(c.startswith(SCRATCH_PREFIXES) for c in rel.split(os.sep)):
        return False
    tr = _tracked() if tracked is None else tracked
    if tr is None or rel.replace(os.sep, "/") in tr:
        return False
    r = _git("check-ignore", "-q", "--", rel.replace(os.sep, "/"))
    return r is not None and r.returncode == 0


def _content(path):
    try:
        with open(path, encoding="ascii") as fh:
            return bytes(int(t, 16) for t in fh.read().split())
    except (OSError, ValueError, UnicodeDecodeError):
        return None


def _sha(path):
    b = _content(path)
    return None if b is None else _hl.sha256(b).hexdigest()


_UIDX = []


def _universe_index():
    """({abs path: name}, {content sha: abs path}) of the shared universe,
    built WITHOUT running its generators (an absent generated arm is simply
    not indexed)."""
    if not _UIDX:
        sys.path.insert(0, os.path.join(ROOT, "model"))
        import image_universe as U
        u = U.scan(generate=False)
        by_path, by_sha = {}, {}
        for n, p in u.items():
            by_path[os.path.normcase(os.path.abspath(p))] = n
            s = _sha(p)
            if s:
                by_sha.setdefault(s, os.path.abspath(p))
        _UIDX.append((by_path, by_sha))
        _SIDX.update(os.path.normcase(os.path.abspath(p)) for p in u.sniff.values())
    return _UIDX[0]


#: ⛔ THE SNIFF IMAGES (11-24): the scan's own held-out set (image_universe: bytes 30-31 are
#: the SNIFF magic -- not programs, LISTED by its report), by path. tb_pit's coverage arms
#: load them; the 11-21 provenance rule refused all 42 of those runs (14 arms x 3 modes)
#: because the index held programs only. Accepted by PATH in the scan, never by content or
#: name: a copy elsewhere still needs its generator's provenance (gate_sim_runs S2/S3).
_SIDX = set()


def _sniff_index():
    """{abs path} of the universe scan's SNIFF images."""
    _universe_index()
    return _SIDX


def is_cov_path(path):
    """True if `path` is in a coverage writer's probe_cov directory (COV_WRITERS)."""
    d = os.path.basename(os.path.dirname(os.path.abspath(path)))
    return d in {v[0] for v in COV_WRITERS.values()}


def index_problems(universe_items, static_paths=None):
    """⛔⛔ THE INDEX COUNTS WHAT IS THERE (Wilson 11-21). `universe_items`: [(name, path)] of
    the BUILT universe (image_universe.default()). Every one must be in sim_run's index:
    the static scan (by path), or a generated image with provenance from this run by its
    coverage_arms writer. -> (n static, n generated, [problem]). `static_paths` is for the
    must-fire (default: the real static index)."""
    if static_paths is None:
        static_paths = set(_universe_index()[0])
    ns = ng = 0
    probs = []
    for n, p in universe_items:
        a = os.path.normcase(os.path.abspath(p))
        if a in static_paths:
            ns += 1
            continue
        pe = provenance_entry(p)
        if pe is not None and pe["generator"].endswith(COV_SUFFIX):
            ng += 1
            continue
        probs.append("universe image %s [%s] is not in sim_run's index: not in the static "
                     "scan, and no provenance from this run by a coverage_arms writer"
                     % (n, _rel(p)))
    return ns, ng, probs


def _pattern_ok(name, g):
    """a generator's `pattern` is one basename glob, or a tuple of them"""
    pats = g["pattern"] if isinstance(g["pattern"], tuple) else (g["pattern"],)
    return any(_fn.fnmatch(name, p) for p in pats)


def pin_commit(rev):
    """The commit `rev` resolves to now, or None if git cannot say."""
    r = _git("rev-parse", "--verify", "%s^{commit}" % rev)
    return None if r is None or r.returncode else r.stdout.strip()


def scratch_image(generator, path, meta=None):
    """Record that registered `generator` created scratch image `path` THIS
    RUN. Called by the generator right after it writes the file. Raises if the
    generator is not registered, the name is not its pattern, or the path is
    not scratch. `meta` (a generator with a `pin_rev`: required) -- {"commit":
    the sha its pin resolved to, "source": what the bytes were built from}."""
    g = SCRATCH_GENERATORS.get(generator)
    if g is None:
        raise SimRefused("sim_run: %s is not a registered scratch-image "
                         "generator (SCRATCH_GENERATORS)" % generator)
    if g.get("pin_rev") and not (meta and meta.get("commit") and meta.get("source")):
        raise SimRefused("sim_run: generator %s is pinned to %s -- its images record the "
                         "commit and the source (meta)" % (generator, g["pin_rev"]))
    name = os.path.basename(path)
    if not _pattern_ok(name, g):
        raise SimRefused("sim_run: %s does not match generator %s's pattern "
                         "%s" % (name, generator, g["pattern"]))
    if not _dir_ok(path, g):
        raise SimRefused("sim_run: %s is not under generator %s's directory %s"
                         % (path, generator, g["dir"]))
    if not is_scratch(path):
        raise SimRefused("sim_run: %s is not under scratch -- a registered "
                         "generator's output may not live in the committed "
                         "tree" % path)
    a = os.path.abspath(path)
    mf = os.path.join(os.path.dirname(a), MANIFEST)
    # ⛔ parallel gate lanes share this manifest: the read-modify-write holds a lock, and
    # the new manifest replaces the old atomically (a reader never sees half a file)
    with _ManifestLock(mf):
        try:
            with open(mf, encoding="utf-8") as fh:
                m = _js.load(fh)
        except (OSError, ValueError):
            m = {}
        m[os.path.normcase(a)] = dict({"generator": generator, "sha": _sha(a),
                                       "token": run_token()},
                                      **({"meta": dict(meta)} if meta else {}))
        tmp = "%s.%d.tmp" % (mf, os.getpid())
        with open(tmp, "w", encoding="utf-8") as fh:
            _js.dump(m, fh, indent=1, sort_keys=True)
        _replace(tmp, mf)
    return a


class _ManifestLock:
    """An exclusive lock on `<manifest>.lock` (msvcrt on Windows, fcntl elsewhere),
    held across one read-modify-write of the manifest."""

    def __init__(self, mf):
        self.path = mf + ".lock"

    def __enter__(self):
        self.fh = open(self.path, "a+")
        if os.name == "nt":
            import msvcrt
            t0 = _time.time()
            while True:
                try:
                    self.fh.seek(0)
                    msvcrt.locking(self.fh.fileno(), msvcrt.LK_NBLCK, 1)
                    break
                except OSError:
                    if _time.time() - t0 > 60:
                        raise SimRefused("sim_run: could not lock %s in 60 s" % self.path)
                    _time.sleep(0.02)
        else:
            import fcntl
            fcntl.flock(self.fh.fileno(), fcntl.LOCK_EX)
        return self

    def __exit__(self, *exc):
        try:
            if os.name == "nt":
                import msvcrt
                self.fh.seek(0)
                msvcrt.locking(self.fh.fileno(), msvcrt.LK_UNLCK, 1)
            else:
                import fcntl
                fcntl.flock(self.fh.fileno(), fcntl.LOCK_UN)
        finally:
            self.fh.close()
        return False


def _replace(tmp, dst):
    """os.replace, retried while a reader holds `dst` open (Windows refuses the
    replace then); a replace that never succeeds raises."""
    t0 = _time.time()
    while True:
        try:
            os.replace(tmp, dst)
            return
        except PermissionError:
            if _time.time() - t0 > 30:
                raise
            _time.sleep(0.02)


def provenance(path):
    """The registered generator that created `path` THIS RUN, under scratch,
    with its CURRENT content -- or None."""
    e = provenance_entry(path)
    return None if e is None else e["generator"]


def provenance_entry(path):
    """`provenance`'s manifest entry ({generator, sha, token[, meta]}), or None. A pinned
    generator's entry also needs its recorded commit == its pin resolved NOW."""
    a = os.path.abspath(path)
    if not is_scratch(a):
        return None
    try:
        with open(os.path.join(os.path.dirname(a), MANIFEST),
                  encoding="utf-8") as fh:
            e = _js.load(fh).get(os.path.normcase(a))
    except (OSError, ValueError):
        return None
    if not e or e.get("token") != os.environ.get(TOKEN_ENV):
        return None
    g = SCRATCH_GENERATORS.get(e.get("generator"))
    if g is None or not _pattern_ok(os.path.basename(a), g) or not _dir_ok(a, g):
        return None
    if e.get("sha") != _sha(a):
        return None
    if g.get("pin_rev"):
        mt = e.get("meta") or {}
        now = pin_commit(g["pin_rev"])
        if not mt.get("source") or now is None or mt.get("commit") != now:
            return None
    return e


def _classify(benchset, path):
    """Does `path` have a clocked open-drain lane? ⛔ ANY exception REFUSES the
    run, naming the image (Wilson 10-19, 4b): a classifier that cannot decide
    must never read as "not clocked". The pre-fix rule raised
    ZeroSpacingError on run_wirefeed_mf's delay-0 image; only the record-mode
    recorder (scratch copy) ever saw it, and it swallowed it."""
    try:
        return benchset.has_clocked_od_lane(path)
    except Exception as exc:                         # noqa: BLE001  re-raised
        raise SimRefused("sim_run REFUSED: classifying %s failed (%s: %s) -- "
                         "an image that cannot be classified does not run"
                         % (path, type(exc).__name__, exc)) from exc


# set at IMPORT, before the importing script starts any generator, so the
# generator's children and the later check share it
run_token()


def check(images):
    """Run the lookup on every image; return the stamp text. Raises
    SimRefused on a clocked image with no bound and no registered
    provenance."""
    return lookup(images)[0]


def lookup(images):
    """(stamp, the +A2SLACK plusarg to INJECT or None). Queue 3b (Wilson
    10-19): a bound that exists is ENFORCED -- when exactly one image of a run
    has a bound record, its plusarg is returned for the run; two different
    bounded images in one run are REFUSED as ambiguous."""
    if images is None or isinstance(images, (str, bytes)):
        raise TypeError("sim_run: `images` must be a LIST of image paths "
                        "([] for a run that loads no program image)")
    import benchset
    by_path, by_sha = _universe_index()
    req, notes, args = [], [], set()
    for img in images:
        a = os.path.abspath(img if os.path.isabs(img)
                            else os.path.join(ROOT, img))
        name = os.path.basename(a)
        if os.path.normcase(a) in by_path:
            target = a                               # a universe image
        elif os.path.normcase(a) in _sniff_index():  # the scan's SNIFF image: no bound
            notes.append("%s=sniff" % name)
            continue
        else:
            twin = by_sha.get(_sha(a))
            if twin is not None:                     # a copy: ITS bound
                target = twin
                notes.append("%s=copy-of:%s" % (name, os.path.basename(twin)))
            else:                                    # a scratch image
                # ⛔⛔ CLOCKED OR NOT (Wilson 11-21): provenance is what proves a
                # simulated image came from today's generator and today's sources.
                # An unclocked image used to pass here unasked -- 283 images / 658
                # runs in the gate set (run_arm2, gate_v2_equiv's v1 side,
                # run_drive_sample). The classifier still runs (it refuses an image
                # it cannot classify) and labels the note.
                clk = _classify(benchset, a)
                pe = provenance_entry(a)
                if pe is None and is_cov_path(a):
                    raise SimRefused(
                        "sim_run REFUSED: %s (caller %s) is a generated sweep-arm image "
                        "(probe_cov) with no provenance from this run -- stale from an "
                        "earlier run, or not written by its coverage_arms writer "
                        "(sim_run.COV_WRITERS)" % (a, _caller()))
                if pe is None:
                    raise SimRefused(
                        "sim_run REFUSED: %s (caller %s, %s) is not a universe image "
                        "or a copy of one, and has no provenance from this run "
                        "(created under scratch by a registered generator, this "
                        "run's token, current content; a pinned generator's commit "
                        "== its pin now) -- sim_run.SCRATCH_GENERATORS"
                        % (a, _caller(), "clocked" if clk else "unclocked"))
                pin = (pe.get("meta") or {}).get("commit")
                kind = "generated" if pe["generator"].endswith(COV_SUFFIX) else "scratch"
                notes.append("%s=%s:%s%s%s" % (name, kind, pe["generator"],
                                                    ("@" + pin[:12]) if pin else "",
                                                    "" if clk else ",unclocked"))
                continue
        try:
            arg = benchset.a2_slack_arg(_rel(target))
        except RuntimeError as exc:
            raise SimRefused("sim_run REFUSED: %s" % exc) from None
        except Exception as exc:                     # noqa: BLE001  re-raised
            raise SimRefused("sim_run REFUSED: the bound lookup for %s failed "
                             "(%s: %s) -- a lookup that cannot finish refuses"
                             % (a, type(exc).__name__, exc)) from exc
        if arg is not None:
            req.append(name)
            args.add(arg)
    if len(args) > 1:
        raise SimRefused("sim_run REFUSED: %d bounded clocked images in one run "
                         "(%s) -- which bound to enforce is ambiguous"
                         % (len(args), ", ".join(req)))
    names = [os.path.basename(_rel(i)) for i in images]
    stamp = "sim_run: images=%s bound=%s%s" % (
        ",".join(names) or "-",
        ("ok(%s)" % ",".join(req)) if req else "not-required",
        (" " + " ".join(notes)) if notes else "")
    return stamp, (next(iter(args)) if args else None)


def argv(cmd, images, must_fire=None, arm=None):
    """`cmd` after the lookup -- with the run's A2 bound APPENDED when exactly
    one of its images has one and `cmd` carries no +A2SLACK yet (queue 3b) --
    wrapped in the monitor judge (`wrap`). THE function every run takes its
    command from."""
    stamp, inject = lookup(images)
    cmd = list(cmd)
    if inject and not any(isinstance(c, str) and c.startswith("+A2SLACK=")
                          for c in cmd):
        cmd.append(inject)
        stamp += " a2=injected"
    # ⛔ STDOUT, the caller's own stream: on stderr (unbuffered) beside the
    # caller's block-buffered stdout, a stamp landed MID-LINE in the combined
    # log -- measured, 1 of 301 in the identity run; on a pass-token line that
    # would turn a gate red. Same stream = same order, whole lines.
    print(stamp, flush=True)
    return wrap(cmd, must_fire, arm)


def images_in(args):
    """The `+IMG=` images in a run's own argument list -- for callers whose
    arguments arrive as an opaque list, so the images passed are exactly the
    ones the run will load. ⚠ An image a bench `$readmemh`s by a HARDCODED
    path, or binds at compile time, is not in any plusarg; such callers name
    it themselves."""
    # +IMG= everywhere; tb_reload also reads +IMG0= (its first program), tb_crc +IMG2= (its
    # second phase, after a reset; 12-07)
    return [a.split("=", 1)[1] for a in args
            if isinstance(a, str) and a.startswith(("+IMG=", "+IMG0=", "+IMG2="))]


def hardcoded_images(bench):
    """Images a testbench `$readmemh`s by a HARDCODED path (no plusarg), read
    from its source -- so a caller running it names them without typing them.
    `bench` is a top name (`tb_edge`) or a repo-relative path to the .v."""
    import re
    if not bench.endswith(".v"):
        bench = os.path.join("test", bench + ".v")
    p = bench if os.path.isabs(bench) else os.path.join(ROOT, bench)
    if not os.path.isfile(p):
        return []
    with open(p, encoding="utf-8", errors="replace") as fh:
        src = fh.read()
    # (1) `$readmemh("x.hex", ...)` literals; (2) the image a bench falls back
    # to when no +IMG / +IMG0 is given (`imgfile = "x.hex"`). (2) is named even
    # when the caller does pass +IMG -- over-approximate, the safe direction.
    lits = re.findall(r'\$readmem[hb]\s*\(\s*"([^"]+\.hex)"', src)
    dflt = re.findall(r'\b(?:imgfile|img0)\s*=\s*"([^"]+\.hex)"', src)
    return lits + [d for d in dflt if d not in lits]


def vvp(args, images, must_fire=None):
    """`[vvp] + args`, after the lookup -- the ONLY place a `vvp` command is
    built (gate_sim_runs: `tool("vvp")` anywhere else is red). `must_fire`:
    this arm's id in MONITOR_MUST_FIRE when it is red ON PURPOSE."""
    from toolchain import tool
    return argv([tool("vvp")] + list(args), images, must_fire)


# =============================================================================
# THE MONITOR JUDGE (Wilson 11-14, coverage step 2 item 3). A monitor a bench
# `include`s (progress.vh layer A, clocked_conform, rx_e2e, the s12
# assertions, ...) prints `*** FAIL` / `*** ASSERT` into the run's output --
# and NOTHING READ IT: run_usbbuf / run_usbaddr / run_usbrst printed
# progress.vh[A] FAILs on every run and stayed green, because each runner
# parses only its own result lines. A per-runner rule rots the way the
# orphaned runners did, so the judging is HERE, on the one path every run takes:
#   * every run's command is wrapped in `sim_run.py judge` -- the simulator's
#     stdout / stderr pass through UNCHANGED and its exit code is kept, so no
#     caller's parse or output moves -- and every monitor FAIL line is written
#     to a LEDGER under the run's SCOPE (the top-level runner, or the gate
#     ci/run_gates.sh is running);
#   * a monitor FAIL is RED unless the arm is declared in MONITOR_MUST_FIRE
#     (ONE list) AND the FAIL is exactly the declared one; a declared arm whose
#     expected FAIL does NOT appear is red too (it must prove it fired);
#   * the verdict: the top-level Python runner's exit (an `atexit` hook, so no
#     runner is edited to get it) and ci/run_gates.sh per gate (`sim_run.py
#     verdict`), which also covers the shell runners (`sim_exec` wraps too).
# Runners keep parsing their own result lines on top of this.
# =============================================================================
import re as _re_m


def _monitor_tags():
    """Every `*** FAIL <tag>` a test/*.vh monitor prints -- read from the
    files, so a new monitor joins by itself."""
    import glob
    tags = set()
    for f in glob.glob(os.path.join(HERE, "*.vh")):
        with open(f, encoding="utf-8", errors="replace") as fh:
            tags |= set(_re_m.findall(r"\*\*\* FAIL ([A-Za-z0-9_.]+)", fh.read()))
    return tags


MONITOR_TAGS = _monitor_tags()
#: a monitor line: `*** FAIL <a monitor's tag>` or the RTL's `*** ASSERT `
_MON_RE = _re_m.compile(r"^\s*\*\*\* (?:ASSERT |FAIL (?:%s)(?![A-Za-z0-9_]))"
                        % "|".join(sorted(_re_m.escape(x) for x in MONITOR_TAGS)))


def monitor_fails(text):
    """The monitor FAIL / ASSERT lines in a run's output."""
    return [ln.strip() for ln in text.splitlines() if _MON_RE.match(ln)]


#: THE ONE DECLARATION LIST (Wilson 11-14, option (b)): the must-fire arms,
#: keyed on each arm's IDENTITY. `test/monitor_mustfire.py` holds the data
#: (MUST_FIRE, CLEAN_BUILD_EXCEPTIONS); this module judges it. Each entry:
#:   runner   repo-relative script the arm runs under (the gate, or the script
#:            that built the command)
#:   build    the EXACT compiled-bench basename -- a mutant / variant build is
#:            named for what it was built with -- never a pattern
#:   define   the define that build carries (checked to exist in the sources
#:            and to be named by the runner); None ONLY for a
#:            CLEAN_BUILD_EXCEPTIONS id
#:   plusargs plusargs that must ALL be present (a plusarg-selected arm)
#:   image    the exact image basename, optional
#:   expect   a regex EVERY monitor line of the run must match (>= 1 must)
#:   why      why the arm is red on purpose
#: NARROW BY CONSTRUCTION: no build and no plusargs is red (over-broad), a
#: clean-build entry outside the listed exceptions is red (the guard), and an
#: entry no run matched in a full gate pass is STALE, red.
import monitor_mustfire as _MMF                                   # noqa: E402
MONITOR_MUST_FIRE = _MMF.MUST_FIRE
CLEAN_BUILD_EXCEPTIONS = _MMF.CLEAN_BUILD_EXCEPTIONS
RUNNER_ENV = "SIM_RUN_RUNNER"

#: "record" writes the ledger and reports; "enforce" also turns the scope red.
#: ENFORCE since the full inventory landed (Wilson 11-14); SIM_RUN_MONITORS=record for an inventory run.
MONITOR_MODE = os.environ.get("SIM_RUN_MONITORS", "enforce")   # ENFORCE (Wilson 11-14): the full inventory landed
SCOPE_ENV, LEDGER_ENV = "SIM_RUN_SCOPE", "SIM_RUN_LEDGER"


def _ledger_path(scope):
    """The scope's ledger DIRECTORY: one record file per run."""
    import tempfile
    return os.environ.get(LEDGER_ENV) or os.path.join(
        tempfile.gettempdir(), "sim_run_ledger_%s" % scope)


_OWN_SCOPE = []


def _scope():
    """This run's judging scope: inherited from a parent runner / gate, else
    opened here -- and then THIS process judges it at exit."""
    s = os.environ.get(SCOPE_ENV)
    if not os.environ.get(RUNNER_ENV):
        os.environ[RUNNER_ENV] = _caller()
    if not s:
        s = "py%d-%s" % (os.getpid(), _hl.sha256(os.urandom(8)).hexdigest()[:8])
        os.environ[SCOPE_ENV] = s
        _OWN_SCOPE.append(s)
        import atexit
        atexit.register(_judge_at_exit, s)
    return s


def _caller():
    """This process's script, repo-relative (the runner that builds a command)."""
    a = os.path.abspath(sys.argv[0]) if sys.argv and sys.argv[0] else ""
    try:
        return os.path.relpath(a, ROOT).replace(os.sep, "/")
    except ValueError:
        return a.replace(os.sep, "/")


def _rel_plusarg(x):
    """A plusarg whose value is a path INSIDE THE REPO, as its repo-relative form with '/'.
    ⛔ 11-15: an arm keyed on `+OUT=D:\\...\\wt_s12c\\test\\...` can never match the same
    arm on CI (`+OUT=/home/runner/...`), so every declared run read UNDECLARED there (the
    `uart` shard red since 9c0df0c). Where a run writes is not what the run IS; the
    repo-relative path is the same on every machine. Values outside the repo are kept."""
    if not (isinstance(x, str) and x.startswith("+") and "=" in x):
        return x
    k, v = x.split("=", 1)
    p = v.replace("\\", "/")
    root = ROOT.replace("\\", "/").rstrip("/") + "/"
    if p.lower().startswith(root.lower()):
        return "%s=%s" % (k, p[len(root):])
    # an absolute path recorded on ANOTHER checkout (a Windows drive path read on Linux,
    # or the reverse): repo-relative from the first repo top-level dir it passes through
    for top in ("/test/", "/model/", "/fpga/", "/src/", "/host/"):
        i = p.find(top)
        if i >= 0 and (_re_m.match(r"^[A-Za-z]:/", p) or p.startswith("/")):
            return "%s=%s" % (k, p[i + 1:])
    return x


def entry_matches(e, r):
    """True if ledger record `r` is the arm entry `e` names (exact identity; plusarg
    paths inside the repo compare repo-relative, `_rel_plusarg`)."""
    if e.get("runner") not in (r.get("runner"), r.get("caller")):
        return False
    if e.get("build") and e["build"] not in r.get("builds", []):
        return False
    if e.get("image") and e["image"] != r.get("image"):
        return False
    pa = {_rel_plusarg(x) for x in r.get("plusargs", [])}
    if any(_rel_plusarg(x) not in pa for x in e.get("plusargs") or ()):
        return False
    return bool(e.get("build") or e.get("plusargs"))


def _src_text():
    import glob
    out = []
    for pat in (os.path.join(ROOT, "src", "*.v"), os.path.join(HERE, "*.v"),
                os.path.join(HERE, "*.vh"), os.path.join(ROOT, "model", "*.v")):
        for f in glob.glob(pat):
            with open(f, encoding="utf-8", errors="replace") as fh:
                out.append(fh.read())
    return "\n".join(out)


def guard_problems(entries=None, clean_ok=None, src_text=None):
    """[problem] for the declaration list itself (Wilson's guard): an entry with
    no build and no plusargs is OVER-BROAD; a clean-build entry (no define) is
    red unless its id is one of the listed exceptions; a declared define must
    exist in the sources and be named by its runner."""
    entries = MONITOR_MUST_FIRE if entries is None else entries
    clean_ok = CLEAN_BUILD_EXCEPTIONS if clean_ok is None else clean_ok
    src_text = _src_text() if src_text is None else src_text
    out = []
    for k, e in sorted(entries.items()):
        if not isinstance(e, dict):
            continue                     # a must_fire-id (legacy) entry
        if not (e.get("build") or e.get("plusargs")):
            out.append("%s: OVER-BROAD -- no build and no plusargs, it would cover every "
                       "arm of %s" % (k, e.get("runner")))
            continue
        if not e.get("expect") or not e.get("why"):
            out.append("%s: no expect / why" % k)
        d = e.get("define")
        if d is None:
            if k not in clean_ok:
                out.append("%s: a CLEAN-BUILD entry (no define) that is not one of the "
                           "listed exceptions -- it could cover a shipped image's clean arm" % k)
            continue
        # what a build was built WITH: an `ifdef` / -D macro in the sources, a
        # scratch source patch `S_*` (test/scratch_heads.py or the runner's own
        # table), or `patch:<function>` -- a patching function the runner defines
        name = d.split("=")[0]
        rp = os.path.join(ROOT, e.get("runner", ""))
        rtext = ""
        if os.path.isfile(rp):
            with open(rp, encoding="utf-8", errors="replace") as fh:
                rtext = fh.read()
        else:
            out.append("%s: runner %s does not exist" % (k, e.get("runner")))
        if name.startswith("patch:"):
            if not _re_m.search(r"^def %s\(" % _re_m.escape(name[6:]), rtext, _re_m.M):
                out.append("%s: %s -- the runner defines no such patch" % (k, d))
            continue
        known = _re_m.search(r"\b%s\b" % _re_m.escape(name), src_text)
        if not known and name.startswith("S_"):
            sh = os.path.join(HERE, "scratch_heads.py")
            known = name in rtext or (os.path.isfile(sh) and name in open(sh, encoding="utf-8").read())
        if not known:
            out.append("%s: define %s is in no source file and no scratch patch" % (k, d))
        if rtext and name not in rtext and not name.startswith("S_"):
            out.append("%s: runner %s never names define %s" % (k, e["runner"], name))
    for k in sorted(set(clean_ok) - set(entries)):
        out.append("CLEAN_BUILD_EXCEPTIONS names %s, which is not an entry" % k)
    return out


def judge_records(records, stale_for=None):
    """[problem] for ledger records (dicts) -- pure, so the must-fires price it.
    `stale_for`: runners for which these records are a FULL gate pass, so an
    entry of theirs that matched no run is STALE."""
    probs = []
    used, fired = set(), set()
    for r in records:
        mf, fails, what = r.get("must_fire"), r.get("fails", []), r.get("cmd", "")
        if mf:
            d = MONITOR_MUST_FIRE.get(mf)
            if d is None:
                probs.append("%s: must-fire id %r is not in MONITOR_MUST_FIRE" % (what, mf))
                continue
            rx = _re_m.compile(d["expect"] if isinstance(d, dict) else d[0])
            used.add(mf)
            if not any(rx.search(f) for f in fails):
                probs.append("%s: declared must-fire %s did NOT produce its FAIL (%s)"
                             % (what, mf, rx.pattern))
            probs += ["%s: must-fire %s produced an UNDECLARED monitor FAIL: %s"
                      % (what, mf, f) for f in fails if not rx.search(f)]
            continue
        hits = [k for k, e in MONITOR_MUST_FIRE.items()
                if isinstance(e, dict) and entry_matches(e, r)]
        if not hits:
            probs += ["%s: UNDECLARED monitor FAIL: %s" % (what, f) for f in fails]
            continue
        used.update(hits)
        rxs = [_re_m.compile(MONITOR_MUST_FIRE[k]["expect"]) for k in hits]
        # one mutant build runs several scenarios and only some trip a monitor
        # (the rest are judged by the runner's own lines): the entry must fire
        # at least ONCE over the pass, and no run may carry another FAIL
        if fails:
            fired.update(k for k, x in zip(hits, rxs) if any(x.search(f) for f in fails))
        probs += ["%s: must-fire %s produced an UNDECLARED monitor FAIL: %s"
                  % (what, "/".join(hits), f) for f in fails
                  if not any(x.search(f) for x in rxs)]
    for k in sorted(used - fired):
        if isinstance(MONITOR_MUST_FIRE.get(k), dict):
            probs.append("%s: declared must-fire matched its arm but NEVER produced its FAIL "
                         "(%s)" % (k, MONITOR_MUST_FIRE[k]["expect"]))
    for k, e in sorted(MONITOR_MUST_FIRE.items()):
        if (isinstance(e, dict) and stale_for and e.get("runner") in stale_for
                and k not in used):
            probs.append("%s: STALE -- no run of %s matched it in this gate pass"
                         % (k, e["runner"]))
    return probs


def ledger(scope, path=None):
    """The ledger records written under `scope`: one FILE per run in the
    scope's directory. ⛔ Not one appended file: runners that simulate in a
    POOL (run_pit_gcd) interleaved concurrent appends and corrupted a record
    (measured, 11-14) -- and a record nobody can read is a run nobody judged,
    so an unreadable record is itself reported as a monitor FAIL."""
    import glob
    import json
    d = path or _ledger_path(scope)
    out = []
    for f in sorted(glob.glob(os.path.join(d, "*.json"))):
        try:
            with open(f, encoding="utf-8") as fh:
                r = json.load(fh)
        except (OSError, ValueError) as exc:
            r = {"scope": scope, "must_fire": None, "cmd": os.path.basename(f),
                 "fails": ["*** FAIL sim_run ledger: unreadable record (%s)" % exc]}
        if r.get("scope") == scope:
            out.append(r)
    return out


def _report(scope, stale_for=None):
    probs = judge_records(ledger(scope), stale_for)
    if probs:
        print("*** sim_run monitors [%s]: %d monitor FAIL problem(s)%s:"
              % (MONITOR_MODE, len(probs),
                 "" if MONITOR_MODE == "enforce" else " (RECORD mode: not yet red)"),
              flush=True)
        for q in probs[:40]:
            print("    " + q, flush=True)
    return probs


def _judge_at_exit(scope):
    if scope not in _OWN_SCOPE:
        return
    probs = _report(scope)
    if probs and MONITOR_MODE == "enforce":
        sys.stdout.flush()
        sys.stderr.flush()
        os._exit(1)


def wrap(cmd, must_fire=None, arm=None):
    """`cmd` wrapped in the judge (the scope opened if this is the first run)."""
    _scope()
    return ([sys.executable, os.path.abspath(__file__), "judge", must_fire or "-",
             "--caller=" + _caller()] + (["--arm=" + arm] if arm else []) + ["--"]
            + list(cmd))


def unwrap(cmd):
    """The simulator command inside a `wrap` (for checks that compare it)."""
    cmd = list(cmd)
    if len(cmd) > 4 and cmd[2] == "judge" and "--" in cmd:
        return cmd[cmd.index("--") + 1:]
    return cmd


def _judge_main(args):
    """`judge <must_fire|-> -- cmd...`: run cmd, pass its output through
    unchanged, keep its exit code, and ledger its monitor FAIL lines."""
    import json
    import subprocess
    import threading
    mf = None if args[0] == "-" else args[0]
    caller = next((a.split("=", 1)[1] for a in args[1:args.index("--")]
                   if a.startswith("--caller=")), "")
    arm = next((a.split("=", 1)[1] for a in args[1:args.index("--")]
                if a.startswith("--arm=")), None)
    cmd = args[args.index("--") + 1:]
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    fails = []

    def pump(src, dst):
        for raw in iter(src.readline, b""):
            dst.write(raw)
            dst.flush()
            if _MON_RE.match(raw.decode("utf-8", "replace")):
                fails.append(raw.decode("utf-8", "replace").strip())

    ts = [threading.Thread(target=pump, args=(proc.stdout, sys.stdout.buffer)),
          threading.Thread(target=pump, args=(proc.stderr, sys.stderr.buffer))]
    for th in ts:
        th.start()
    for th in ts:
        th.join()
    rc = proc.wait()
    scope = os.environ.get(SCOPE_ENV, "unscoped")
    # the arm's identity: the simulator, its compiled bench (a mutant build is
    # named for its define), and the image / scenario plusargs
    sims = [os.path.basename(str(c)) for c in cmd[1:3]
            if str(c).endswith((".vvp", ".sim", ".exe")) or os.sep in str(c) or "/" in str(c)]
    what = (os.path.basename(str(cmd[0])) + " " + " ".join(sims[:1]) + " " + " ".join(
        str(c) for c in cmd[1:] if str(c).startswith(("+IMG", "+SCEN", "+CASE", "+HOST")))).strip()
    # the arm's IDENTITY (Wilson 11-14): every plusarg, every file argument's
    # basename (the compiled bench -- a mutant build is named for its define),
    # the image, the gate (`runner`) and the script that built the command
    plus = [str(c) for c in cmd[1:] if str(c).startswith("+")]
    builds = [os.path.basename(str(c).replace("\\", "/")) for c in cmd[1:]
              if not str(c).startswith(("+", "-"))
              and ("/" in str(c) or "\\" in str(c) or "." in os.path.basename(str(c)))]
    if arm:
        builds.insert(0, arm)     # the runner's own name for this build
    img = next((os.path.basename(x.split("=", 1)[1].replace("\\", "/"))
                for x in plus if x.startswith("+IMG=")), None)
    try:
        d = _ledger_path(scope)
        os.makedirs(d, exist_ok=True)
        rec = os.path.join(d, "%d-%s.json" % (os.getpid(), _hl.sha256(os.urandom(8)).hexdigest()[:8]))
        with open(rec + ".tmp", "w", encoding="utf-8") as fh:
            json.dump({"scope": scope, "must_fire": mf, "fails": fails,
                       "cmd": what, "rc": rc, "runner": os.environ.get(RUNNER_ENV, ""),
                       "caller": caller, "builds": builds, "plusargs": plus,
                       "image": img}, fh)
        os.replace(rec + ".tmp", rec)       # the whole record or none
    except OSError as exc:
        print("*** sim_run judge: could not write the ledger (%s)" % exc,
              file=sys.stderr, flush=True)
        return rc or 98
    return rc


def _verdict_dry(args):
    """Judge a ledger directory (one record per file) or an old appended .jsonl
    (corrupt lines tolerated and counted) AS IF enforcing; `runner` fills the
    records that lack one. Exit 1 on any problem."""
    import glob
    import json
    src = args[0]
    runner = args[1] if len(args) > 1 else None
    recs, bad = [], 0
    # a DIRECTORY is the per-run ledger (even when it carries a legacy
    # `.jsonl` name, as the inventory drivers' ledgers do); a FILE is the old
    # appended format
    files = (sorted(glob.glob(os.path.join(src, "*.json"))) if os.path.isdir(src)
             else [src])
    for f in files:
        with open(f, encoding="utf-8") as fh:
            lines = fh.readlines() if f.endswith(".jsonl") else [fh.read()]
        for ln in lines:
            try:
                r = json.loads(ln)
            except ValueError:
                bad += 1
                continue
            if runner and not r.get("runner"):
                r["runner"] = runner
            recs.append(r)
    stale = {runner} if runner else {r.get("runner") for r in recs if r.get("runner")}
    probs = guard_problems() + judge_records(recs, stale)
    print("verdict-dry %s: %d run(s), %d unreadable, %d problem(s)"
          % (os.path.basename(src.rstrip("/\\")), len(recs), bad, len(probs)))
    for q in probs[:60]:
        print("    " + q)
    return 1 if probs or bad else 0


def trace_incomplete(out, cmd):
    """None if a tb_trace run FINISHED, else why not. ⛔⛔ R3 (10-23): every
    layer's verdict line prints from a `final` block, which runs on ANY
    $finish, so a run stopped a third of the way through still prints
    "ok --" lines (MEASURED: 10-15 per arm). Finished means no FATAL line and
    tb_trace's normal-path line with the cycles that RAN equal to the run's
    own `+NCYC` -- read from `cmd`, the very list handed to the bench, so the
    check can never carry a second constant. The shell form is ci/tools.sh's
    `trace_completed`. `*** FAIL` lines are NOT judged: a must-fire arm is red
    on purpose."""
    import re as _re
    ncyc = [a.split("=", 1)[1] for a in cmd if str(a).startswith("+NCYC=")]
    if not ncyc:
        return "no +NCYC on the command line, so completion is undefined"
    if "FATAL" in out:
        return "the bench stopped FATAL: %s" % next(
            l.strip() for l in out.splitlines() if "FATAL" in l)[:120]
    m = _re.search(r"^tb_trace: (\d+) cycles", out, _re.M)
    if m is None:
        return "no 'tb_trace: N cycles' line -- the bench did not reach its end"
    if m.group(1) != ncyc[-1]:
        return "ran %s of its planned %s cycles" % (m.group(1), ncyc[-1])
    return None


def cli_images(items):
    """The shell form's image list: `--bench TOP` adds that bench's hardcoded
    / default images; an item starting with `+` is a run plusarg whose
    `+IMG=` / `+IMG0=` value is taken (`images_in`); anything else is an
    image path."""
    out, it = [], iter(items)
    plus = []
    for a in it:
        if a == "--bench":
            out += hardcoded_images(next(it, ""))
        elif a.startswith("+"):
            plus.append(a)
        else:
            out.append(a)
    return out + images_in(plus)


def main(args):
    if args and args[0] == "judge":
        return _judge_main(args[1:])
    if args and args[0] == "verdict":
        # ci/run_gates.sh, per gate: judge the gate's scope -- a FULL gate pass,
        # so the gate's own entries that matched nothing are STALE
        g = os.environ.get(RUNNER_ENV)
        probs = guard_problems() + judge_records(ledger(args[1]), {g} if g else None)
        if probs:
            print("*** sim_run monitors [%s]: %d problem(s)%s:" % (
                MONITOR_MODE, len(probs),
                "" if MONITOR_MODE == "enforce" else " (RECORD mode: not yet red)"))
            for q in probs[:40]:
                print("    " + q)
        return 1 if (probs and MONITOR_MODE == "enforce") else 0
    if args and args[0] == "verdict-dry":
        # `verdict-dry <ledger dir | old .jsonl> [runner]`: judge AS IF enforcing
        return _verdict_dry(args[1:])
    if not args or args[0] != "check":
        print("usage: sim_run.py check [--bench TOP] [+PLUSARG ...] [image ...]",
              file=sys.stderr)
        return 2
    # ⛔ SILENT ON A PASS in the shell form: the run's own redirection
    # (`> log 2>&1`) wraps sim_exec, so a stamp here would land INSIDE the
    # simulation's output and change it -- measured: every gate_xsim
    # comparison differed at line 1. A refusal is loud (exit 3, the image
    # named) and the run never starts.
    # (queue 3b) the ONE thing printed on a pass: the +A2SLACK plusarg to
    # inject, on stdout, which `sim_exec` CAPTURES -- so it never reaches the
    # run's log; it appends it unless the command already carries one.
    try:
        _stamp, inject = lookup(cli_images(args[1:]))
    except SimRefused as exc:
        print("*** %s" % exc, file=sys.stderr, flush=True)
        return 3
    if inject:
        print(inject, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
