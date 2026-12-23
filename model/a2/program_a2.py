"""program_a2 -- A2's post-HIGH gap bound, derived PER PROGRAM (ruling S).

⛔⛔ WHAT WAS WRONG, AND IT IS THE SAME CATEGORY ERROR THIS SESSION HAS MADE
FOUR TIMES. `test/clocked_conform.vh` bounded every clocked lane's post-HIGH
release at `d + CK_GAP_SLACK` with `CK_GAP_SLACK = 8 = L_SYNC + 1 + (r_i - C)`,
and that `r_i` came from `gate_clocked_lane_a2.build()` -- the A2 MODEL's
shipped lane set (UART-tx, SPI-tx, UART-rx, SPI-rx, one clocked I2C lane). The
bound was then enforced on `ckod`, whose lane set is FOUR clocked open-drain
lanes at 33/60/120/240 and nothing else. A number derived for one lane set,
enforced on another. It happened to hold (measured 7 against 8), which is
exactly why it went unnoticed -- and every other clocked arm ran with the bound
switched OFF because nobody had a number for its lane set.

⇒ `r_i` belongs to the pair (PROGRAM, LANE). This module derives it from the
  program's OWN image: its own headers, its own delays, its own `J`.

THE LANE SET, READ FROM THE IMAGE AND NOT ASSUMED:

    T        the lane's MINIMUM action delay over every action it can reach.
             By P8 the timestamp advances absolutely by `a_dly`, so the tightest
             delay is the tightest inter-release.
    C        `C_SHIPPED` -- the measured dispatch service time.
    D_sched  the header's `dsched`, because that IS the engine's EDF key.
             ⛔ Not a protocol tolerance. `r_i` depends on priority, and the
             silicon's priority is this field; using anything else would derive
             the response of a differently-scheduled machine.
    D_tol    the header's `dtol`. Admissibility only -- it does not move `r_i`.
    J        `j_of(d_min_program, k)` for every lane, plus `L_JIT` on a lane
             released by an OBSERVED EDGE (a clocked open-drain lane parks on
             SCL's rise). J is a function of the program, not one number
             (ruling 1(b)), so the program's own `d_min` sets it.

⚠ AN OVERLOADED PROGRAM HAS NO BOUND, AND THAT IS A RESULT, NOT A GAP. A lane
set whose utilisation exceeds 1 has no finite worst-case response; the RTA does
not converge and pyRTA returns no bound. `corpus_all5` runs four lanes at
d = 9..13 beside a clocked lane at 70, ON PURPOSE (it is the scheduler stress
image), and its clocked lane MEASURED 131 cycles late. Quoting a bound for it
would be inventing one. It is reported UNBOUNDED with the utilisation that
makes it so, and the bench reports its lateness without a verdict -- which is
the status Wilson's earlier ruling already gave it.
"""

from __future__ import annotations

import glob
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "model"))
sys.path.insert(0, os.path.join(ROOT, "test"))

import gate_degenerate_fields as dgf                              # noqa: E402
import gate_j_program as jp                                       # noqa: E402
import zero_spacing as zs                                         # noqa: E402
import pe_isa as I                                                # noqa: E402
import pyrta_bound                                                # noqa: E402
from bursty import C_SHIPPED, L_JIT, L_SYNC, BLane, response_time_b  # noqa
from pyrta_src import pinned_pyrta                                # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

N_PINS = I.UO3 + 1
OUT_JSON = os.path.join(ROOT, "test", "clocked_a2_bounds.json")


def lanes_of(img):
    """Every lane the image runs, as (lane, header, actions)."""
    by = {}
    for ln, h, a in dgf.walk(img):
        # ⭐ v2 primitive 1 (Wilson 10-27, R2c): a BRANCH_BIT is a TIMED
        # action -- its successor releases W after it -- so A2 prices it as
        # an ordinary action whose delay is W (its delay field is the
        # target). The walk reaches both paths. Measured: the W-replaced
        # control matches the branch image lane for lane (R2c).
        if a["op"] in I.BRANCH_OPS:
            a = dict(a, delay=I.branch_wait(a))
        # ⭐ the symbol generator's SYMDEF (Wilson 11-17): its delay field is config
        # payload; the RTL advances the lane by the header period `t` (`a_dly_sg`),
        # so A2 prices it as an ordinary action at delay t -- never payload as delay
        elif a["op"] == I.OP_SYMDEF:
            a = dict(a, delay=h["t"])
        by.setdefault(ln, (h, []))[1].append(a)
    return [(ln, h, acts) for ln, (h, acts) in sorted(by.items())]


# ⛔⛔ THE DISPATCHER-STALL BLOCK (Wilson 11-13, the A2 audit; agent 2 729111f).
# When the EDF winner's head is empty the dispatcher stalls EVERY lane, and a
# word after a branch can arrive later than the dispatch-jitter budget this
# model prices -- so "d_min >= D* gives J = 1" does NOT hold for a program with
# a branch lane. Until the dispatcher-stall fix lands ((b') skip empty heads,
# or (c) the proved stall bound in J), no A2 certificate is issued or quoted
# for such an image: the per-image entry points RAISE `StallFixPending`, and
# the set builders leave the image out BY NAME (`REFUSED`). The DEBT entry in
# model/stale_records.py records the gap; this is what enforces it.
# ⇒ When the fix lands, J comes from ITS result (0 extra under (b'), the proved
# bound under (c)) and this flag goes False in the same commit.
# ⭐ LIFTED 11-14 (agent 2, Wilson 11-14 option 1): (b') landed (no global
# stall), and the branch-1 budget B is CERTIFIED PER IMAGE in
# model/branch_budget.json (model/gen_branch_budget.py; gate_lane_cert check 5
# holds it current). A branch image is certified only when ALL of:
#   * its budget entry matches its bytes (sha == image_sha) and B is finite;
#   * every lane's J is ITS certificate's, lane_j_obs (branch_budget.lane_j_pin; lane_j where unrecorded)
#     = 1 + its max certified lateness (no hand formula, Wilson 11-14); a lane
#     quoted at J = 1 must ALSO pass proof_constants.j1_ok(d, R, B) on its own
#     spacing d and response R (OptRun.head_valid_nonbranch);
#   * its lane set forms (an edge-paced lane needs a T_ext).
# The word after a branch of wait W then carries J = proof_constants.branch_j(B, W),
# that lane's own (stall_free_bprime). Anything else is A2-UNCERTIFIED with the
# reason (`uncertified_reason`) -- never certified, never silently priced at J = 1.
STALL_FIX_PENDING = False

#: the certified branch-1 budget per image (agent 2's generator writes it)
BRANCH_BUDGET_JSON = os.path.join(ROOT, "model", "branch_budget.json")


class StallFixPending(RuntimeError):
    """An A2 certificate asked for on an image with a branch lane."""


def branch_lanes(img):
    """The lanes of `img` that carry a branch word (pe_isa.BRANCH_OPS)."""
    return sorted({ln for ln, _h, a in dgf.walk(img) if a["op"] in I.BRANCH_OPS})


def branch_budget(img, path=None):
    """(name, entry) of `img`'s certified branch-1 budget, matched BY SHA (the
    record names the image as the generator saw it; the bytes are what bind),
    or (None, None) when no entry carries this image's sha."""
    path = path or BRANCH_BUDGET_JSON
    if not os.path.isfile(path):
        return None, None
    with open(path, encoding="utf-8") as fh:
        recs = json.load(fh).get("images", {})
    sha = image_sha(img)
    for name, e in sorted(recs.items()):
        if e.get("sha") == sha:
            return name, e
    return None, None


def certified_B(img, path=None):
    """The image's certified B (an int), or None (no record / no finite B)."""
    _n, e = branch_budget(img, path)
    return None if e is None else e.get("B")


def uncertified_reason(img, path=None):
    """None if A2 may certify `img`; else WHY it is A2-UNCERTIFIED. An image
    with no branch lane is never held here."""
    import proof_constants as PC
    # ⭐ an event-flag WAIT (Wilson 11-19): the waiting lane's release depends on
    # ANOTHER lane's POST, so its lateness is not bounded by its own program --
    # A2 does not certify it until the ENABLE lemma and the lag bound are in
    wl = sorted({ln for ln, _h, a in dgf.walk(img) if a["op"] == I.OP_FLAG_WAIT})
    if wl:
        return ("event-flag WAIT on lane(s) %s: release waits on another lane's POST "
                "(the ENABLE lemma and the lag bound owed, Wilson 11-19)"
                % ",".join(map(str, wl)))
    bl = branch_lanes(img)
    if not bl:
        return None
    lanes = ",".join(map(str, bl))
    if STALL_FIX_PENDING:
        return ("branch lane(s) %s: dispatcher-stall fix pending (Wilson 11-13, "
                "agent 2 729111f)" % lanes)
    name, e = branch_budget(img, path)
    if e is None:
        return ("branch lane(s) %s: no certified branch-1 budget B for this image "
                "(sha %s... not in model/branch_budget.json; run "
                "model/gen_branch_budget.py)" % (lanes, image_sha(img)[:12]))
    if e.get("B") is None:
        return "branch lane(s) %s: no finite B (%s)" % (lanes, e.get("reason", "?"))
    B = e["B"]
    try:
        lset, _d_min, _k, _j = lane_set(img, budget_path=path)
    except (EdgePacedNoTExt, zs.ZeroSpacingError) as exc:
        return "branch lane(s) %s, B = %d: lane set does not form (%s)" % (lanes, B, exc)
    # ⛔ PER LANE, THAT LANE'S OWN SPACING AND RESPONSE (agent 2 11-14, the
    # Lean: head_valid_nonbranch's d and R are lane y's own; an image-wide
    # minimum is never used). Each lane's J is its certificate's (lane_j); a
    # lane certified at J = 1 must also meet j1_ok -- J = 1 only under j1_ok.
    import branch_budget as BB
    lrec = e.get("lanes", {})
    bad = []
    for r in lset:
        ln = r["lane"]
        if ln == I.USB_LANE and any(ln == u for u in bl) and                 lrec.get(str(ln), {}).get("R", 0) is None:
            continue    # the USB lane: whole-lane J = 1 + max_late (ArmSplit), no j1_ok
        jl = lane_j_obs(e, ln)
        if jl is None:
            bad.append("lane %d: not in the record" % ln)
        elif jl == 1 and not PC.j1_ok(r["T"], lrec[str(ln)]["R"], B):
            bad.append("lane %d: J = 1 needs j1_ok, fails at d=%s R=%s (floor %d)"
                       % (ln, r["T"], lrec[str(ln)]["R"],
                          PC.j1_dmin(lrec[str(ln)]["R"], B)))
    if bad:
        return ("branch lane(s) %s, B = %d: %s (head_valid_nonbranch, per lane)"
                % (lanes, B, "; ".join(bad)))
    # Wilson 11-15 item 2: an unclocked SHIFT lane's response bound R is OWED
    # before the image can be quoted (j1_ok needs R) -- agent 2, with R_usb
    tx = sorted({ln for ln, h, acts in lanes_of(img) for a in acts
                 if a["op"] == I.OP_SHIFT and not is_clocked(h, a)})
    if tx:
        resp = {}
        if os.path.isfile(RESP_JSON):
            with open(RESP_JSON, encoding="utf-8") as fh:
                resp = json.load(fh)
        if name not in resp:
            return ("branch lane(s) %s, B = %d: unclocked SHIFT lane(s) %s -- response "
                    "bound R owed (agent 2, with R_usb; Wilson 11-15)"
                    % (lanes, B, ",".join(map(str, tx))))
    return None


def refuse_branch(img, name="image", path=None):
    """Raise StallFixPending (A2-UNCERTIFIED) unless A2 may certify `img`."""
    why = uncertified_reason(img, path)
    if why:
        raise StallFixPending("%s: A2-UNCERTIFIED -- %s" % (name, why))


#: {image name: reason} -- the images a set builder left out under the block
REFUSED = {}


def _admit(name, img):
    """True if A2 may certify `img`; else record it in REFUSED, by name."""
    try:
        refuse_branch(img, name)
        return True
    except StallFixPending as exc:
        REFUSED[name] = str(exc)
        return False


def is_clocked(h, a):
    return (h["clkpin"] < N_PINS and a["level"] == 1
            and a["op"] in (I.OP_SHIFT, I.OP_SHIFTIN))


def gaps(h, a):
    """The release gaps one action puts on its lane (ruling CE1).

    ⛔⛔ THE TWO-LEVEL LANE. A clocked action on a HALF_HIGH lane releases at
    alternating gaps: `d` after each LOW, `d // 2` after each HIGH (plus the
    sync latency on an open-drain clock, which only lengthens it). Every other
    action releases at `d`. The A2 model takes such a lane as SPORADIC WITH
    MINIMUM SEPARATION `d // 2` -- it never releases faster than that, so its
    demand on the engine is bounded by it. ⚠ CONSERVATIVE, AND SAID SO: half
    the lane's gaps are really `d`, so the bound over-counts its interference.
    The same `d // 2` is what J = 1's premise is judged on (`pe_asm` refuses
    HALF_HIGH when it is under D*), so the premise holds PER GAP."""
    sys.path.insert(0, os.path.dirname(HERE))
    from clocked_phase import high_gap
    half = bool(h.get("flags", 0) & I.FLAG_HALF_HIGH)
    if is_clocked(h, a) and half:
        return [a["delay"], high_gap(a["delay"], True)]
    return [a["delay"]]


#: ⛔⛔ EDGE-PACED LANES (Wilson 10-18 ruling 3, built 10-20). A lane whose
#: data actions are each released by a delay-0 ARM on a PEER edge -- the SPI
#: target answers SCK one bit at a time -- has no period of its own: the
#: smallest action delay (its SHIFT's 20) is the gap AFTER a bit, not the gap
#: between bits, and taking it as T judged the lane at the wrong rate. Its T
#: is the peer's claimed maximum clock, T_EXT, and its D_tol is that clock's
#: half-period budget (`bursty.abs_tolerance`) -- at 2 MHz that budget is 4.
#: ⭐ THE RULE: two or more delay-0 ARMs in one lane. One ARM that starts an
#: internally timed frame (UART-rx, the edge images) is NOT edge-paced;
#: checked 10-20 against all 49 universe images -- none has two.
#: ⭐ A TWO-PIN LEVEL ARM (ARM_MOD_LEVEL2) IS NOT A PEER CLOCK (Nathan 12-06): the
#: I2C repeated-start guard -- SDA + SCL high, delay 0, then a d no-op, then START
#: (agent 3's measurement) -- waits for the bus to go idle / a stretch to end, as
#: the clocked shifter's park waits for SCL's rise. It is not counted here, and its
#: wait is priced the park's way: the clocked open-drain lane's L_JIT (`lane_rows`).
#: ⛔ FAIL CLOSED: an edge-paced lane with no T_EXT entry is REFUSED, never
#: given a period. Keyed by the image's SHA-256 (images carry no name; the
#: content is the identity, as in v3_table): sha -> {lane: T_ext cycles}.
EDGE_PACED_MIN_ARMS = 2
#: the SPI-target witness images (make_smoke_image.py --sptgt): the master's
#: claimed maximum SCK RATE -- 1 MHz MISO-only, 500 kHz for the MOSI-capture
#: variant. ⭐ IN Hz, NOT CYCLES (Wilson 11-03): `t_ext_cycles` converts at the
#: target's clock (50 / 100 cycles at 50 MHz, 60 / 120 at 60); they were
#: typed 50 / 100. Each sha is the image's own.
#: ⭐ 12-20 (Nate's go): these are the master's CLAIMED rates -- the period 1.6a and D_tol
#: judge the lane at. The certificate's master PREMISES are separate and MEASURED
#: (premises.PICO_SPI_SCK / PICO_SPI_TCSS, spi_premise): 500 kHz, mode 0 only (HW-SB5 B12
#: run 5). So sptgt_m0 (mode 0, declared 1 MHz) is certified AT THE WITNESSED 500 kHz and its
#: 1 MHz stays declared PENDING THE 1 MHz BENCH WITNESS (the stamp says so); sptgt_m1 / m2 /
#: m3 (modes 1 / 2 / 3) take no premise until a witness covers their mode. The bench image
#: (fpga/bench/switchboard/progs/spitgt/image.hex) is declared at the rate it was witnessed.
T_EXT_HZ = {
    "802711cf77da7a48a3790327732d0531720ad0e2b2dd9061fa9cf59ef0c5c050": {0: 1_000_000},   # sptgt_m0 (1 MHz: pending the 1 MHz bench witness)
    "0e5d330bc4e1f97c6bdee31a76d9b09eb8a4c3749d134bc1651e11535c5a2a7c": {0: 1_000_000},   # sptgt_m1 (1 MHz; mode 1: pending the mode-1 witness)
    "0cb283c1cf4d562d8521f7ca166dd4134eddeca4d98d59b184028ff7ca29a629": {0: 1_000_000},   # sptgt_m2
    "c1e41e8bec9162558dfd28d2ec7a4a9039dd4abe5537f0aed8844483477e8cf9": {0: 1_000_000},   # sptgt_m3
    "c3a50d028537f8a3ca78c4be10b1235aef205bf2509d92eef7426b20f9389d8b": {0: 500_000},  # sptgt_mosi
    # B3b, the contention arm (make_smoke_image.py --b3b): lane 0 is the SPI
    # target at 1 MHz beside the four other shipped lanes
    "6594891e083cfe06a888022c08ce5cc8cd54228400ebcae5652d9416b135980a": {0: 1_000_000},   # b3b_a
    "80da023512c78c18d51e9e2248ec6f9b6464494bcdf1e3e7760ad040937665df": {0: 1_000_000},   # b3b_a3
    "60df2086bdcac9cee7be6b2bbbe995a8841b257441498694cc0a48cea0a65971": {0: 1_000_000},   # b3b_b
    "738df4dc5d0a7be590400e42d475dee5a98e72bd6c6727d8bc80dfecdf2da8eb": {0: 1_000_000},   # b3b_bnoi2c
    # 12-20: the B12 bench image (fpga/bench/switchboard/progs/spitgt/image.hex, bench_progs.
    # SpiTarget: mode 0, MOSI captured) at the rate it RAN and was witnessed: the Pico's
    # spi_master.main('ok'), 500 kHz (records/spitgt_2026-12-15_hwsb5_ok_run5.json, PASS)
    "ccbae618035ec250bb92a0645c5aebda2fd8dbb55f34cc5e4af29a9c6350c9a6": {0: 500_000},     # bench spitgt
}


class EdgePacedNoTExt(ValueError):
    pass


def usb_tipd_cycles(f=None):
    """TIPD in cycles at the target's clock: the host's minimum gap between
    packets (USB 2.0 §7.1.18.1, `clock.USB_TIPD_BITS` LS bit times)."""
    import clock
    return clock.USB_TIPD_BITS * clock.usb_bit_cycles(f)


def usb_edge_min_cycles(f=None):
    """The SHORTEST spacing the bus guarantees between two edges that release
    an edge-paced USB lane, in cycles -- the minimum over its release gaps:
      * SOP -> the packet's SE0: a whole packet, >= SYNC + PID = 16 bits;
      * SE0 -> J (arm_se0 -> arm_j): the EOP's SE0, which a receiver must
        honour from TLEOPR = 670 ns (Table 7-10), counted at the band's SLOW
        edge (fewest cycles: `clock.usb_se0q_bounds`' upper end);
      * J -> the next SOP: TIPD (2 bit times, §7.1.18.1).
    ⛔ CORRECTED 11-14 (agent 2): it was TIPD alone, the gap BETWEEN packets
    -- LONGER than the EOP's SE0, so it overstated the period, the unsafe
    side for a deadline, and contradicted the Lean edge premises."""
    import clock
    return min(16 * clock.usb_bit_cycles(f),
               clock.usb_se0q_bounds(f)[1],
               usb_tipd_cycles(f))


def usb_t_ext(rows):
    """{USB_LANE: T_ext} when the USB lane carries a USB receive and is
    edge-paced, else {}. ⭐ GENERATED, NOT BY SHA (Wilson 11-13, 2e): an edge-
    paced USB lane is released by the HOST's packet edges; its external bound
    is the shortest spacing the bus guarantees between them
    (`usb_edge_min_cycles`) -- so the rule is the program's shape, and a
    regenerated USB image (new sha) keeps it."""
    import proof_constants as pc
    progs = {ln: (h, acts) for ln, h, acts in rows}
    if (pc.usb_receive_live(progs, I) and I.USB_LANE in progs
            and edge_paced(progs[I.USB_LANE][1])):
        return {I.USB_LANE: usb_edge_min_cycles()}
    return {}



def peer_arm(a):
    """a delay-0 ARM released by a PEER's edge: not a two-pin LEVEL ARM (the bus-idle /
    stretch wait, Nathan 12-06)"""
    return (a["op"] == I.OP_ARM and a["delay"] == 0
            and not a.get("mod", 0) & I.ARM_MOD_LEVEL2)


def edge_paced(acts):
    return sum(1 for a in acts if peer_arm(a)) >= EDGE_PACED_MIN_ARMS


def image_sha(img):
    import hashlib
    return hashlib.sha256(bytes(img)).hexdigest()


#: ⭐ BENCH-PEER T_ext, IN CYCLES (Wilson 11-19): edge-paced test images whose peer is
#: a testbench. GENERATED by `python test/run_arm2.py --write-t-ext` from the phases the
#: bench is driven with (the A5 `seq` images), never typed; each entry is labelled
#: `read (bench)` and cites the bench lines. gate_admissible_images re-derives it and
#: reds a mismatch. In cycles because the bench drives simulation cycles, which do not
#: move with the target clock.
T_EXT_BENCH = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                           "a2", "t_ext_bench.json")
_BENCH_CACHE = []


def bench_t_ext():
    """{sha: entry} from T_EXT_BENCH ({} when the file is absent)."""
    if not _BENCH_CACHE:
        try:
            with open(T_EXT_BENCH, encoding="utf-8") as fh:
                _BENCH_CACHE.append(json.load(fh))
        except FileNotFoundError:
            _BENCH_CACHE.append({})
    return _BENCH_CACHE[0]


def t_ext_cycles(sha):
    """{lane: the peer's shortest clock period, in cycles at the target's
    clock} -- floored, so the period assumed is never longer than the peer's
    (the conservative side for a deadline). A bench-peer entry is in cycles
    already."""
    import clock
    out = {ln: clock.hz() // hz for ln, hz in T_EXT_HZ.get(sha, {}).items()}
    for ln, c in bench_t_ext().get(sha, {}).get("lanes", {}).items():
        out[int(ln)] = int(c)
    return out


#: kept as the {sha: {lane: cycles}} view at the target's clock, for callers
#: that read it directly
class _TExt(dict):
    def get(self, sha, default=None):
        v = t_ext_cycles(sha)
        return v if v else default

    def __contains__(self, sha):
        return sha in T_EXT_HZ or sha in bench_t_ext()

    def __getitem__(self, sha):
        if sha not in self:
            raise KeyError(sha)
        return t_ext_cycles(sha)

    def keys(self):
        return list(T_EXT_HZ) + [s for s in bench_t_ext() if s not in T_EXT_HZ]

    def __iter__(self):
        return iter(self.keys())

    def __len__(self):
        return len(self.keys())


T_EXT = _TExt()


# ---------------------------------------------------------------------------
# ⭐ THE CS-ENTRY SPLIT (Nathan go 12-23, option 1 of the sptgt diagnosis). An
# SPI-target lane's certificate (12-20, master premises) carries lateness on the
# words released by CS FALLING -- the first MISO bit and the first SCK ARM (m0:
# 17 / 18 cycles). Their deadline is the master's t_CSS, which the certificate's
# own arming check covers (spi_premise gap_rows kind "first": +279 / +259 on
# m0 / mosi). `lane_j_obs` took the max over EVERY pin word, so that CS-window
# lateness was charged as release jitter on every SCK-edge release against the
# per-edge D_tol (half the SCK period): m0 / mosi read r 24 > D_tol 17 at any
# clock. ⇒ The per-edge J is 1 + the lateness of the STEADY (SCK-released)
# pin words; the CS-entry words are checked against t_CSS and the program
# FAILS CLOSED (CsEntryUncovered) if any of them is late with no t_CSS margin
# >= 0 covering it -- never silently dropped. Computed from what spi_premise /
# branch_budget expose in memory; the record (branch_budget.json) is untouched.
# ---------------------------------------------------------------------------
#: must-fire hooks for gate_a2_program: "charge" = the old behaviour (CS-entry
#: lateness charged as per-edge J), "drop" = CS-entry lateness dropped with NO
#: t_CSS cover check. None in production.
CS_SPLIT_MUT = None


class CsEntryUncovered(RuntimeError):
    pass


class UsbReceiveUnderpriced(RuntimeError):
    pass


def _usb_live(rows):
    import proof_constants as pc
    return pc.usb_receive_live({ln: (h, acts) for ln, h, acts in rows}, I)


def _usb_dispatch_floor():
    """one LS bit in cycles at the target's clock (clock.usb_bit_cycles: 40 at
    60 MHz) -- the spacing of a USB receive's per-bit re-dispatches"""
    import clock
    return clock.usb_bit_cycles()


def cs_entry_split(img):
    """{lane: {"cs_entry": set(words), "j_steady": int, "first_margin": {ARM: m},
    "lat": {word: lateness}}} for every SPI-target lane that takes the master
    premises. Raises CsEntryUncovered when a late CS-entry word has no covering
    first-SCK (t_CSS) margin >= 0."""
    global _CS_SPLIT_BUSY
    # ⛔ RE-ENTRANCY: image_budget reads lane_set (1.6a's queue) itself; inside
    # this derivation the record's own J is used, exactly as before the split
    if _CS_SPLIT_BUSY:
        return {}
    _CS_SPLIT_BUSY = True
    try:
        return _cs_entry_split(img)
    finally:
        _CS_SPLIT_BUSY = False


_CS_SPLIT_BUSY = False


def _tcss_margins(rows, lat):
    """the first-SCK (t_CSS) arming margins the split's cover check reads, on the
    "first" rows: spi_premise.arm_margins' formula (spacing - sync skew - 1 -
    (rel + lateness + 4)) evaluated HERE, independent of spi_premise's own
    must-fire switches (gate_spi_premise's M_SP_FIRST_ARM_OFF switches the first
    ARM out of ITS check; this cover must not silently follow it). Held equal to
    spi_premise.arm_margins by gate_a2_program 4b. A seam for its must-fire."""
    import spi_premise as SPP
    skew = SPP._skew()
    out = {}
    for a, kind, sp, rel in rows:
        if kind != "first":
            continue
        m = sp - skew - 1 - (rel + lat.get(a, 0) + 4)
        out[a] = min(out.get(a, m), m)
    return out


def _cs_entry_split(img):
    import branch_budget as BB
    import lane_cert as LC
    import proof_constants as PC
    import spi_premise as SPP
    img = bytes(img)
    sp = SPP.premise_gaps(img)
    if not sp["lanes"]:
        return {}
    bb = BB.image_budget(img)
    if bb.get("B") is None:
        return {}
    Ii = LC._isa()
    prem = LC.premises(PC.load())
    out = {}
    for ln, li in sorted(sp["lanes"].items()):
        lane_rec = (bb.get("lanes") or {}).get(ln) or (bb.get("lanes") or {}).get(str(ln))
        if not lane_rec:
            continue
        lat = {int(w): v for w, v in lane_rec["lat"].items()}
        g, _p, _gp = LC.build(img, ln, prem, Ii)
        shape = SPP.lane_shape(img, ln, g, Ii)
        firsts = sorted({a for a, kind, _s, _r in li["rows"] if kind == "first"})
        margins = _tcss_margins([r for r in li["rows"] if r[1] == "first"], lat)
        # the CS-entry words: the CS ARM's successor chain up to and including
        # each first SCK ARM (released by the CS fall; armed against t_CSS)
        entry, cover = set(), {}
        for a in firsts:
            w = g[shape["cs_arm"]][1][0] if len(g[shape["cs_arm"]][1]) == 1 else None
            path = []
            while w is not None and w != a and len(path) <= len(g):
                path.append(w)
                w = g[w][1][0] if len(g[w][1]) == 1 else None
            if w != a:
                continue
            for q in path + [a]:
                entry.add(q)
                cover[q] = min(cover.get(q, margins.get(a, -1)), margins.get(a, -1))
        if CS_SPLIT_MUT != "drop":
            bad = sorted(q for q in entry if lat.get(q, 0) > 0 and cover.get(q, -1) < 0)
            if bad:
                raise CsEntryUncovered(
                    "lane %d: CS-entry word(s) %s are late (%s) with no t_CSS margin >= 0 "
                    "covering them (first-SCK margins %s) -- not chargeable per edge and "
                    "not covered by the master premise"
                    % (ln, bad, [lat.get(q) for q in bad], margins))
        steady = [v for w, v in lat.items()
                  if w not in entry and w in g and not BB.no_pin(g[w][0], Ii)]
        out[ln] = {"cs_entry": entry, "j_steady": 1 + max(steady or [0]),
                   "first_margin": margins, "lat": lat,
                   "max_late_pin_live": lane_rec.get("max_late_pin")}
    return out


def lane_j_obs(entry, lane):
    """The lane's J from its certificate: the OBSERVABLE jitter (Wilson 11-15, the plain-lane
    split NopSplit + the arming premise ArmSplit, agent 2 6d24aa9/1300a1b) --
    branch_budget.lane_j_pin, 1 + the largest certified lateness over pin-touching words.
    A record entry with no max_late_pin falls back to lane_j (1 + max_late over every word),
    which is >= it, so the fallback can only refuse more."""
    import branch_budget as BB
    jp_ = BB.lane_j_pin(entry, lane)
    return jp_ if jp_ is not None else BB.lane_j(entry, lane)


def lane_set(img, t_ext=None, j=None, budget_path=None, lateness=True):
    """The program's own A2 lane set, plus which entries are clocked OD.
    `t_ext` ({lane: cycles}) overrides the registry for edge-paced lanes.
    A lane of an image with a CERTIFIED B carries J = max(program J,
    branch_budget.lane_j(record, lane)) -- its own certificate; certification itself
    (premise, record) is `uncertified_reason`'s, not this function's.
    `lateness=False` leaves the record's certified lateness OUT of J (the program at
    its proved J only): Wilson 11-15, a failure that exists only with the lateness in
    J is a CERTIFICATION question (cert_stamp), not a legality refusal (pe_asm)."""
    rows = lanes_of(img)
    if t_ext is None:
        t_ext = dict(T_EXT.get(image_sha(img), {}))
        t_ext.update(usb_t_ext(rows))
    # ⛔⛔ DELAY-0 REARM RULING: the `delay > 0` filters below dropped a
    # delay-0 action's ZERO spacing, so 1.6a (`queue_slot`) certified the
    # WS2812 3-sub-bit build. A zero spacing has no lane set -- no T, no J --
    # so it RAISES here rather than being quoted (`model/zero_spacing.py`;
    # an ARM's delay 0 is "no timeout", exempt by its RTL anchors).
    zs.check([(ln, i, a["op"], a["delay"]) for ln, _h, acts in rows
              for i, a in enumerate(acts)])
    delays = [g for _ln, h, acts in rows for a in acts if a["delay"] > 0
              for g in gaps(h, a)]
    d_min = min(delays) if delays else None
    k = len(rows)
    # `j` overrides the program's dispatch jitter: run_branch_check's INTERIM
    # bound (Wilson 11-13: the proved dispatcher-stall J, not the J = 1 that
    # a branch lane can exceed until the dispatcher-stall fix lands)
    j_prog = j if j is not None else (jp.j_of(d_min, k) if d_min else 0)
    # the per-lane post-branch jitter, from the image's certified B (none when
    # `j` overrides, or when B is not certified -- such an image is uncertified)
    br_j = {}
    if j is None and not STALL_FIX_PENDING:
        import proof_constants as PC
        _name, rec = branch_budget(img, budget_path)
        for ln2, _h2, a2 in dgf.walk(img):
            if a2["op"] in I.BRANCH_OPS and rec is not None:
                # certified B: branch_j(B, W) (a floor until agent 2 exports the
                # lane's max certified lateness); a RECORD saying no finite B: no
                # proved J, so the INTERIM J prices the lane (Wilson 11-14).
                # ⚠ NO RECORD AT ALL (a program assembled at run time, e.g. the PIT
                # round trip's UART loop): priced as at 9c0df0c and labelled
                # A2-UNCERTIFIED by `uncertified_reason` -- the live per-program B
                # (agent 2's branch_budget.image_budget) is Wilson's call, pending.
                B = rec.get("B")
                jb = (PC.branch_j(B, I.branch_wait(a2)) if B is not None
                      else PC.load()["j_interim_head_late_optA"])
                br_j[ln2] = max(br_j.get(ln2, 0), jb)
        import branch_budget as BB
        # ⛔ Wilson 11-21: an image refused BY 1.6a with its lateness in J keeps the
        # numbers that refusal read (queue_B / queue_lanes); 1.6a here reads the SAME
        # J, so the gate and the record cannot disagree (the gate used to judge it at J = 1)
        qrec = BB.queue_entry(rec)
        if lateness and qrec is not None:
            # certified B: EVERY lane's J is its own certificate's, 1 + its max
            # certified lateness (branch_budget.lane_j) -- replaces the branch_j
            # floor wherever the record carries the lane (Wilson 11-14: j_lane
            # from the image's own certificate, no hand-shifted formula)
            split = cs_entry_split(img) if CS_SPLIT_MUT != "charge" else {}
            for ln2 in {r[0] for r in rows}:
                jl = lane_j_obs(qrec, ln2)
                if jl is not None:
                    sl = split.get(ln2)
                    # ⭐ CS-entry split: the per-edge J from the steady words only
                    # (cs_entry_split, above), never above the record's own J; only
                    # when the live certificate matches the record's lateness
                    if (sl is not None and sl["max_late_pin_live"] is not None
                            and 1 + sl["max_late_pin_live"] == jl):
                        jl = min(jl, sl["j_steady"])
                    br_j[ln2] = jl
    out = []
    for ln, h, acts in rows:
        T = min((g for a in acts if a["delay"] > 0 for g in gaps(h, a)),
                default=500)
        ck_od = any(is_clocked(h, a) for a in acts) and h["mode"] == 0
        # ⛔ BLane asserts D_sched <= D_tol; a header that violates it is a
        # program whose EDF key is looser than its own tolerance, which the
        # model refuses rather than silently swapping.
        ds, dt = h["dsched"], h["dtol"]
        if ds > dt:
            dt = ds
        if edge_paced(acts):
            if ln not in t_ext:
                raise EdgePacedNoTExt(
                    "lane %d is EDGE-PACED (%d delay-0 ARMs: the peer's edges "
                    "release it) and has no T_ext -- its period is the peer's "
                    "claimed maximum clock, not its smallest action delay (%d); "
                    "add it to program_a2.T_EXT (image sha %s...)"
                    % (ln, sum(1 for a in acts if peer_arm(a)), T, image_sha(img)[:12]))
            from bursty import abs_tolerance
            T = int(t_ext[ln])
            dt = min(dt, abs_tolerance(T // 2, c9_at_completion=True,
                                       C=C_SHIPPED))
            ds = min(ds, dt)
        # the observed-edge wait: a clocked open-drain lane's park on SCL's rise. The I2C
        # repeated-start guard's two-pin LEVEL ARM sits on that same clocked open-drain lane,
        # so its bus-idle / stretch wait is in this one L_JIT (Nathan 12-06). LEVEL2 ARMs on
        # other lanes (the USB lane's SE0 / J waits) keep their own pricing (usb_t_ext)
        J = max(j_prog, br_j.get(ln, 0)) + (L_JIT if ck_od else 0)
        # ⭐ recert-60 step 4: the USB receive's DATA-DEPENDENT LENGTH. A USB receive
        # (C_USB, a self-timed SHIFTIN) is re-dispatched on the same PC once per bit
        # and once per stuffed bit (pe_engine.v ck_hold: st_act & ~(st_last &
        # ~xs_stuff)): up to pe_isa.usb_stuffed_bits(n) = n + ceil(n/6) jobs a
        # word, one per LS bit. The lane is priced as ONE job per T, gapless --
        # the densest arrival a burst of any length can produce -- so it covers
        # every receive length iff T <= one LS bit. HELD, not assumed: a USB lane
        # priced at a longer period (one job per packet edge) is REFUSED.
        # ⛔ rean_floor (23) IS NOT 1.6a's PERIOD (recert-60, 12-23, Nathan go on
        # option 1): the re-anchor can bring a USB receive's next release to
        # rean_floor after the previous one (pe_engine.v 3239 / 3321: now + d/2),
        # but ONLY while that next release is still in the future (3272, 3309:
        # rean_cap gates on tf_diff(now_n, l_timestamp)), i.e. after the previous
        # dispatch's writeback (3242). So a re-anchored release never overlaps
        # the previous job -- no queue for 1.6a to see -- and lane_cert already
        # prices the re-anchored gaps (its USB SHIFTIN gaps are
        # min(d, rean_floor), lane_cert.py 288). T stays usb_edge_min_cycles (38).
        if (CS_SPLIT_MUT != "usb_per_edge" and ln == I.USB_LANE
                and _usb_live(rows) and T > _usb_dispatch_floor()):
            raise UsbReceiveUnderpriced(
                "lane %d: a USB receive dispatches once per LS bit (%d cycles) and "
                "once per stuffed bit, but the lane is priced at one job per %d cycles"
                % (ln, _usb_dispatch_floor(), T))
        bl = BLane("lane%d%s" % (ln, " ckOD" if ck_od else ""), T=T,
                   C=C_SHIPPED, D_tol=dt, D_sched=ds, J=J)
        loads, chains = hold_profile(h, acts)
        cap = cap_profile(h, acts)
        out.append({"lane": ln, "blane": bl, "clocked_od": ck_od, "T": T,
                    "loads_hold": loads, "chains": chains,
                    "chain_gaps": chain_gaps(h, acts),
                    "loads_cap": cap is not None, "cap_lat": cap})
    return out, d_min, k, j_prog


# ---------------------------------------------------------------------------
# RULING RX4 -- THE CAPTURE GATE (silicon fix #7) IS OWN-LANE BLOCKING TOO
# ---------------------------------------------------------------------------
# ⛔⛔ RX1 makes a PUSH-PULL clocked SHIFTIN lane ineligible while its capture
# is pending, exactly as W1 makes a hold-loading lane ineligible while its
# hold runs, so A2 carries it the same way (W6): as release jitter on that
# lane, seen by every OTHER lane, by the same fixed point.
# THE LATENCY, FROM THE RTL'S OWN PIPELINE (not fitted): the HIGH job is
# picked, DRIVEs the next cycle and writes back the cycle after (2); the
# writeback loads the capture slot `ppc_n` with 2 for a `uo_out` clock (one
# extra cycle behind `uo_q`) or 1 for a `uio` clock, and the capture fires
# when it reaches 0 (+ ppc_n + 1): pick + 5 on a uo clock, measured on
# corpus_all5 lane 2 (writeback at 2082, capture at 2085). The gate is EXACT:
# a LOW picked in cycle c consumes at c + 2, so it is allowed once the capture
# will have landed by c + 1 -- eligible from pick + 2 + ppc_n, the quantity
# that plays W6's `HS + 2` (HS + HOLD_PICK_LAG, corrected by HC1):
#     J_cap(i) = max(0, CAP_i + (r_i - C) - T_i),  CAP_i = 2 + ppc_n
# ⇒ the delayed job is the LOW (the consume), which arms no capture, so a
#   capture-blocked job is never itself capture-delayed: no chaining case.
PICK_TO_WB = 2


def cap_profile(h, acts):
    """CAP_i for a push-pull lane that runs a clocked SHIFTIN, else None."""
    if h["mode"] != 1 or h["clkpin"] >= N_PINS:
        return None
    if not any(is_clocked(h, a) and a["op"] == I.OP_SHIFTIN for a in acts):
        return None
    ppc_n = 2 if h["clkpin"] >= 8 else 1
    return PICK_TO_WB + ppc_n


def utilisation(ls):
    return sum(r["blane"].C / float(r["T"]) for r in ls)


# ---------------------------------------------------------------------------
# RULING W6 -- W1 IS OWN-LANE BLOCKING, ACCOUNTED AS RELEASE JITTER
# ---------------------------------------------------------------------------
# ⛔⛔ W1 makes a lane INELIGIBLE until SDA_HOLD + SDA_SETUP cycles after the
# dispatch that loaded its hold. MEASURED to bind on admissible programs under
# contention (`ckdense`, d = 20..23), so "it cannot bind at the mode floor" is
# FALSE and the bound has to carry it.
# THE DERIVATION. A loading job of lane i is picked at lateness j <= r_i - C
# (r_i measured from the nominal release, C the service time). The DRIVE is
# the cycle after the pick; the hold load is written at the edge that ENDS the
# DRIVE, so `l_hcnt` reads HS from pick + 2 and reaches 0 at pick + HS + 2 --
# the lane is next eligible HS + 2 cycles after the pick (HS + 1 after DRIVE).
# Its next job is released T_i after the loading job's release, so W1 holds
# that job back by
#     J_w1(i) = max(0, HS + 2 + (r_i - C) - T_i)
# ⛔ HC1 (Lean agent; RTL decides): this read HS + 1 -- "loaded at the DRIVE
# edge one cycle after the pick" counted the DRIVE cycle's START, not the edge
# that ends it. MEASURED on RTL signals, 2,556 hold loads over five images,
# HS = 18: load visible at pick + 2, l_hcnt == 0 and hz_q == 1 at pick + 20,
# `ready` at pick + 20 wherever the hold binds. Not TM1: M_TM1_UNREG gives the
# same +20. `model/gate_hold_offset.py` holds this constant to the RTL.
HOLD_PICK_LAG = 2      # eligible HS + HOLD_PICK_LAG cycles after the pick
# ⇒ TO EVERY OTHER LANE THAT IS RELEASE JITTER on lane i (`BLane.N_J`): lane i
#   still delivers one C per release, but up to J_w1 later. It costs the engine
#   nothing while blocked (a blocked lane is not served).
# ⇒ TO LANE i ITSELF the delayed job is the SCL RELEASE (the HIGH, or the
#   unclocked `OP_LEVEL` after the data). It loads no hold, and the bench's A2
#   check bounds the gap AFTER the high, not before it -- so the subject's own
#   `r_i` keeps its base J, and only the OTHER lanes see J + J_w1.
# ⚠ THAT RESTS ON "A LOADING JOB IS NEVER ITSELF W1-DELAYED", which holds iff
#   no lane runs two hold loads back to back. Checked per lane (`chains`), never
#   assumed: such a lane would feed its own delay back into its lateness, the
#   recurrence has no fixed point, and the lane is reported UNBOUNDED with that
#   reason rather than given a number.
LOADERS_UNCLOCKED = (I.OP_SHIFT, I.OP_SHIFTIN, I.OP_READBIT)


def _hs():
    import hold_bound
    return hold_bound.bound() + hold_bound.setup()


def chain_gaps(h, acts):
    """The spacings that follow a hold-LOADING action whose successor also
    loads -- the pairs where a loading job could itself be W1-delayed.
    [] when the lane has no such chain (same marks as `hold_profile`)."""
    if h["mode"] != 0 or h["clkpin"] >= N_PINS:
        return []
    def marks(a):
        if is_clocked(h, a):
            return (True, False)
        if a["op"] == I.OP_SHIFT and a["level"] == 0:
            return (True, True)
        if a["op"] in (I.OP_SHIFTIN, I.OP_READBIT) and a["pin"] == h["pin"]:
            return (True, True)
        return (False, False)
    n = len(acts)
    return [acts[i]["delay"] for i in range(n)
            if n > 1 and marks(acts[i])[1] and marks(acts[(i + 1) % n])[0]]


def hold_profile(h, acts):
    """(loads_hold, chains) for one lane, from its own actions.

    A clocked SHIFT/SHIFTIN loads at its FIRST dispatch (LOW) and ends on a
    dispatch that loads nothing (SHIFT retires on HIGH; SHIFTIN's COLL finds
    SDA already released). An unclocked SHIFT at level 0 loads; an unclocked
    SHIFTIN/READBIT on the lane's own pin may (only if SDA was driven) and is
    counted as loading. A REARM, LEVEL, START, STOP or ARM loads nothing.
    """
    if h["mode"] != 0 or h["clkpin"] >= N_PINS:
        return False, False
    marks = []                          # (loads at start, loads at end)
    for a in acts:
        if is_clocked(h, a):
            marks.append((True, False))
        elif a["op"] == I.OP_SHIFT and a["level"] == 0:
            marks.append((True, True))
        elif (a["op"] in (I.OP_SHIFTIN, I.OP_READBIT)
              and a["pin"] == h["pin"]):
            marks.append((True, True))
        else:
            marks.append((False, False))
    loads = any(s for s, _e in marks)
    n = len(marks)
    chains = any(marks[i][1] and marks[(i + 1) % n][0] for i in range(n)) \
        if n > 1 else (n == 1 and marks[0][0] and marks[0][1])
    return loads, chains


def _with_j(bl, J):
    return BLane(bl.name, T=bl.T, C=bl.C, D_tol=bl.D_tol, D_sched=bl.D_sched,
                 J=J)


def w1_jitter(ls, hs=None, max_iter=64, src=None):
    """Per lane J_w1, by fixed point; None for a lane with no bound.

    Returns (w1 list, reason or None). See the block comment above.
    ⛔⛔ RULING A8: `src` given -> the lateness `r_i - C` inside the fixed
    point is pyRTA's, so the jitter a pyRTA number is computed WITH is pyRTA's
    too and the foreign witness's input is not ours. Without `src` (CI) it is
    our recurrence's -- >= pyRTA on admissible lanes, so a PESSIMISTIC input,
    and every pyRTA figure in this file is computed with the pyRTA-side term.
    """
    hs = _hs() if hs is None else hs
    w1 = [0] * len(ls)
    # ⛔⛔ CHAINED HOLD LOADS (Wilson, WF2 round 2, finding 1 -- the 1-Wire
    # lane). The derivation below assumes a LOADING job is never itself
    # W1-delayed, and a lane whose loading actions follow one another breaks
    # that assumption -- so this used to REFUSE every such lane outright,
    # and pe_asm's 1.6a then SKIPPED the lane with no bound at all.
    # ⭐ EXTENDED, BY INDUCTION, NOT REFUSED: a loading job released on its
    # nominal schedule is picked within r_i - C of its release; its hold makes
    # the lane ineligible until pick + HS + HOLD_PICK_LAG; so the NEXT loading
    # job -- released g cycles later, g the loading action's own delay -- finds
    # the hold already expired iff
    #     HS + HOLD_PICK_LAG + (r_i - C) <= g        for every chained pair.
    # Then no loading job is ever W1-delayed (base case: the first job;
    # step: each one picked on time leaves the next undelayed), the W6 model
    # below holds unchanged, and the chain costs nothing. The condition is
    # CHECKED after the fixed point with the lane's OWN r_i; where it fails the
    # lane is refused exactly as before. 1-Wire: g >= 100 against HS + 2 = 20.
    chained = [r for r in ls if r["loads_hold"] and r["chains"]]
    for _ in range(max_iter):
        new = []
        for i, r in enumerate(ls):
            # RX4: a capture-gated lane blocks for CAP_i the way a hold
            # loader blocks for HS (disjoint: holds are open-drain only)
            if not (r["loads_hold"] or r.get("loads_cap")):
                new.append(0)
                continue
            # eligibility latency after the pick: W1's HS + 2 (HC1); RX1's CAP_i
            blk = hs + HOLD_PICK_LAG if r["loads_hold"] else r["cap_lat"]
            lanes = [ls[k]["blane"] if k == i else
                     _with_j(ls[k]["blane"], ls[k]["blane"].J + w1[k])
                     for k in range(len(ls))]
            rr = (pyrta_bound.bound(src, lanes, i)[0] if src
                  else response_time_b(lanes[i], lanes)["r"])
            if rr is None:
                return None, "pyRTA gave no bound inside the W1 fixed point"
            new.append(max(0, blk + (rr - C_SHIPPED) - r["T"]))
        if new == w1:
            # the induction's premise, on every chained lane's own r_i.
            # ⛔ THE CONSTANTS, BY NAME (Wilson's condition 2): the hold window
            # is `hs + HOLD_PICK_LAG` = HS + 2, the HC1-corrected eligibility
            # lag after the pick (`gate_hold_offset.py` holds it to the RTL),
            # and the lateness is `rr - C_SHIPPED` = r_i - C, the PICK
            # lateness -- the same quantity J_w1 above charges and the bound
            # r_i bounds (release to completion = pick lateness + C). Proof:
            # docs/A2_FRAMEWORK.md, "Chained hold loads".
            for r in chained:
                i = ls.index(r)
                lanes = [ls[k]["blane"] if k == i else
                         _with_j(ls[k]["blane"], ls[k]["blane"].J + w1[k])
                         for k in range(len(ls))]
                rr = (pyrta_bound.bound(src, lanes, i)[0] if src
                      else response_time_b(lanes[i], lanes)["r"])
                g = min(r["chain_gaps"])
                if rr is None or hs + HOLD_PICK_LAG + (rr - C_SHIPPED) > g:
                    return None, (
                        "lane %d runs two hold loads back to back %d cycles "
                        "apart, inside the hold window HS + %d + (r - C) = %s: "
                        "a loading job can itself be W1-delayed and the "
                        "recurrence has no fixed point"
                        % (r["lane"], g, HOLD_PICK_LAG,
                           None if rr is None
                           else hs + HOLD_PICK_LAG + rr - C_SHIPPED))
            return w1, None
        w1 = new
    return None, "W1 jitter did not converge in %d iterations" % max_iter


def with_w1(ls, w1, i):
    """The lane set as lane i's analysis sees it: others carry J + J_w1."""
    return [ls[k]["blane"] if k == i else
            _with_j(ls[k]["blane"], ls[k]["blane"].J + w1[k])
            for k in range(len(ls))]


def queue_slot(img, src=None, t_ext=None, lateness=True, budget_path=None):
    """RULING DT-A -- condition 1.6a PER PROGRAM: r_i <= t_i on every lane.

    ⛔⛔ THE EXACT FORM, MEASURED AGAINST TCHECKER, NOT CHOSEN. `ovr` in the
    exact model (`zone/gen_edf.py`) fires when a lane's next NOMINAL release
    finds its previous job still pending or still waiting out its jitter. r is
    measured from the nominal release and already CONTAINS the lane's own
    delay, so the boundary is `r_i <= t_i` -- not `r_i + J_i <= t_i`, which
    would charge the jitter twice. Equality is admissible: solo T=5, C=2, J=3
    (r = 5 = T) and a blocked T=7 lane (r = 7 = T) both leave `ovr`
    unreachable, while a blocked T=6 lane at r = 7 reaches it.
    ⭐ THE LANE'S OWN W1 DELAY IS IN ITS OWN r HERE, unlike in `derive`: the
    question is whether ANY job of the lane -- including the SCL release W1
    held back -- can still be pending at the next release, so every lane
    carries J + J_w1, subject included.
    ⚠ `t_i` is the lane's tightest action delay (`T` in `lane_set`), which is
    the event spacing the queue slot has to clear.
    Returns {lane: {"r": r or None, "T": t, "ok": bool, "why": str or None}}.
    `t_ext`: the edge-paced lanes' T_ext, declared at build time (lane_set).
    """
    ls, _d, _k, _j = lane_set(img, t_ext, budget_path=budget_path, lateness=lateness)
    u = utilisation(ls)
    out = {}
    if u > 1.0:
        for r in ls:
            out[str(r["lane"])] = {"r": None, "T": r["T"], "ok": False,
                                   "why": "overloaded (U = %.3f)" % u}
        return out
    w1, w1_why = w1_jitter(ls)
    if w1 is None:
        for r in ls:
            out[str(r["lane"])] = {"r": None, "T": r["T"], "ok": False,
                                   "why": w1_why}
        return out
    full = [_with_j(r["blane"], r["blane"].J + w1[k]) for k, r in enumerate(ls)]
    # A8: pyRTA's figure uses pyRTA's own W1 term
    w1p = w1_jitter(ls, src=src)[0] if src else None
    fullp = ([_with_j(r["blane"], r["blane"].J + w1p[k])
              for k, r in enumerate(ls)] if w1p is not None else None)
    for i, r in enumerate(ls):
        try:
            ours = response_time_b(full[i], full)["r"]
        except Exception as exc:                          # noqa: BLE001
            out[str(r["lane"])] = {"r": None, "T": r["T"], "ok": False,
                                   "why": "own recurrence raised %s"
                                   % type(exc).__name__}
            continue
        p = pyrta_bound.bound(src, fullp, i)[0] if fullp else None
        rr = max(x for x in (ours, p) if x is not None)
        # ⭐ BOTH FIGURES ARE KEPT (WF2 / V3-T): `r` stays the max, the CI-safe
        # form 1.6a refuses on; V3-T judges the bench against `r_pyrta`, the
        # PRIMARY bound, so it needs it separately.
        out[str(r["lane"])] = {"r": rr, "T": r["T"], "ok": rr <= r["T"],
                               "why": None, "r_ours": ours, "r_pyrta": p}
    return out


#: WF2 / V3-T: the per-lane response bound the bench's scheduler-conformance
#: check judges every unclocked transmitting lane against.
RESP_JSON = os.path.join(ROOT, "test", "lane_response_bounds.json")


def response_images():
    """(name, img) for every image of the SHARED universe
    (`model/image_universe.py`, Wilson 10-18) with an UNCLOCKED SHIFT on some
    lane. This scanned test/*.hex plus the generated probe_cov_* images and
    missed fpga/images/ (none carries one today, so no bound moves)."""
    # ⛔ THE GENERATED IMAGES ARE BUILT by the universe, with the sweep's own
    # builder, so the set does not depend on whether a sweep ran first. A
    # generator failure or an image that does not load RAISES (gate_except):
    # it must stop the writer, not drop silently out of the bound set.
    import image_universe
    out = []
    for n, img in image_universe.images():        # F1.5: board images native v2
        if any(a["op"] == I.OP_SHIFT and not is_clocked(h, a)
               for _ln, h, acts in lanes_of(img) for a in acts) and _admit(n, img):
            out.append((n, img))
    return out


def response_bounds(src, images=None):
    """{image: {"lanes": {lane: {r_pyrta, r_ours, T, dtol, why}}}}.

    r is 1.6a's own quantity (`queue_slot`): worst-case response from the
    NOMINAL release to completion, W1 jitter on every lane. `dtol` is the
    lane header's declared tolerance. An image with a zero release spacing has
    no lane set (refused by pe_asm) and gets no bound; an overloaded one gets
    r = None with the reason -- the bench reports both as UNBOUNDED, never as a
    pass."""
    blob = {}
    for name, img in (images if images is not None else response_images()):
        refuse_branch(img, name)                  # the dispatcher-stall block
        lanes = {}
        try:
            q = queue_slot(img, src)
        except zs.ZeroSpacingError as exc:
            blob[name] = {"lanes": {}, "why": "zero release spacing: %s"
                          % str(exc)[:80]}
            continue
        hdr = {str(ln): h for ln, h, _a in lanes_of(img)}
        for ln, v in q.items():
            lanes[ln] = {"r_pyrta": v.get("r_pyrta"), "r_ours": v.get("r_ours"),
                         "T": v["T"], "dtol": int(hdr[ln]["dtol"]),
                         "why": v.get("why")}
        blob[name] = {"lanes": lanes, "why": None}
    return blob


def derive(img, src=None, t_ext=None):
    """Per clocked open-drain lane: r_i (pyRTA primary), and the bench slack.

    ⛔⛔ `src=None` IS A SUPPORTED MODE, AND THE FIRST VERSION DID NOT HAVE IT.
    pyRTA is NOT vendored, and every pyRTA-primary gate in this project lives
    OUTSIDE `ci/run_gates.sh` for exactly that reason (`run_a2.py` runs them by
    hand at each checkpoint). Ruling S first wired two pyRTA-dependent checks
    into CI; both passed here only because a pyRTA clone sits in a scratch
    directory, and CI went red at 20 of 22 -- caught by checking CI on the
    exact SHA, which is what ruling CI1 is for.
    ⇒ Without pyRTA this computes EVERYTHING EXCEPT the pyRTA column: the lane
      set, U, J and our own recurrence's `r_ours`. That is what CI re-derives
      to hold the committed JSON current. The pyRTA column -- and therefore the
      bench budgets, which are pyRTA-primary -- is re-derived by
      `gate_a2_bounds_pyrta.py` under `run_a2.py`, RED without pyRTA.
    ⭐ `r_floor` IS THE LARGER OF THE TWO WHEN BOTH EXIST. Measured over every
    clocked lane in the repo, `r_ours >= r_pyrta` (equal on most, larger on two
    `ckdense` lanes), so a floor taken from `r_ours` alone is never LESS strict
    than the pyRTA one on any program we have -- but that is an observation,
    not a theorem, so when pyRTA is present the max is used rather than trusted.
    ⛔⛔ AND THE OBSERVATION WAS FALSE, which is why the max was right -- but
    the first diagnosis of WHY was also false, and is WITHDRAWN (ruling Y-R1).
    Under W1's jitter pyRTA came out above ours on `ckdense`, and this
    docstring blamed pyrta_bound for "charging J twice". TChecker refutes
    that: on large-jitter instances the D - J framing is EXACT (8 of 8 lanes)
    and the "charge once" alternative is BELOW the truth (5 of 8). The defect
    was OURS: `response_time_b` searched only the subject's own release
    offsets, and fell below the exact worst case (7 of 8 queue-depth-one
    instances; 184 of 6,601 even with no jitter). Ruling Z gave it Spuri's full
    candidate set; `model/gate_spuri_candidates.py` holds it there. ⇒ After Z,
    ours >= pyRTA on every lane of every ADMISSIBLE program (checked in
    `gate_a2_program` §1b), which is what CI's pyRTA-free floor needs.
    ⚠ `ckdense` still has ours < pyRTA; it fails 1.6a (ruling DT-B) and is a
    declared stress image, outside what any exact witness adjudicates.
    `t_ext`: the edge-paced lanes' T_ext, declared at build time (lane_set).
    """
    ls, d_min, k, j_prog = lane_set(img, t_ext)
    blanes = [r["blane"] for r in ls]
    u = utilisation(ls)
    res = {"d_min": d_min, "k": k, "J": j_prog, "U": round(u, 4),
           "lanes": {}}
    # ⛔ W6: the W1 release jitter of every hold-loading lane, by fixed point
    # (see `w1_jitter`). Only defined on a set that is not overloaded.
    w1, w1_why, w1p = (None, None, None)
    if u <= 1.0:
        w1, w1_why = w1_jitter(ls)
        res["w1"] = ({str(r["lane"]): w1[i] for i, r in enumerate(ls)
                      if r["loads_hold"]} if w1 is not None else None)
        # ⛔ A8: pyRTA's column is computed with pyRTA's OWN W1 term. Recorded
        # beside ours (top-level key `w1_pyrta`, pyRTA-only like `r_pyrta`).
        w1p = w1_jitter(ls, src=src)[0] if (src and w1 is not None) else None
        if w1p is not None:
            res["w1_pyrta"] = {str(r["lane"]): w1p[i]
                               for i, r in enumerate(ls) if r["loads_hold"]}
    for i, r in enumerate(ls):
        if not r["clocked_od"]:
            continue
        entry = {"T": r["T"], "r_pyrta": None, "r_ours": None, "slack": None,
                 "r_floor": None, "why": None}
        # ⛔ OVERLOAD FIRST: an RTA over a set with U > 1 has no fixed point,
        # and a number returned anyway would be the horizon, not a bound.
        if u > 1.0:
            entry["why"] = ("lane set overloaded (U = %.3f > 1): no finite "
                            "worst-case response exists" % u)
            res["lanes"][str(r["lane"])] = entry
            continue
        if w1 is None:
            entry["why"] = w1_why
            res["lanes"][str(r["lane"])] = entry
            continue
        blanes = with_w1(ls, w1, i)
        try:
            ours = response_time_b(blanes[i], blanes)["r"]
        except Exception as exc:                          # noqa: BLE001
            ours = None
            entry["why"] = "own recurrence raised %s" % type(exc).__name__
        entry["r_ours"] = ours
        if not src:
            # ⭐ NO pyRTA: our recurrence only, and the entry SAYS so. The
            # pyRTA column stays None rather than being filled with `r_ours`,
            # so nothing downstream can mistake one for the other.
            entry["r_floor"] = ours
            res["lanes"][str(r["lane"])] = entry
            continue
        p, err = pyrta_bound.bound(src, with_w1(ls, w1p, i)
                                   if w1p is not None else blanes, i)
        entry["r_pyrta"] = p
        cands = [x for x in (ours, p) if x is not None]
        entry["r_floor"] = max(cands) if cands else None
        if p is None:
            entry["why"] = entry["why"] or ("pyRTA gave no bound: %s" % err)
        else:
            # ⭐ pyRTA IS PRIMARY. The bench budget is the same expression the
            # shipped constant came from -- only the lane set it is evaluated
            # over has changed, which is the entire point of ruling S.
            entry["slack"] = L_SYNC + 1 + (p - C_SHIPPED)
        res["lanes"][str(r["lane"])] = entry
    return res


def lane_responses(img, src=None, j=None):
    """{lane: (r_floor, why)} for EVERY lane, W1 accounted (ruling W7).

    `derive` answers for clocked open-drain lanes only, because the bench's
    post-HIGH budget is theirs. W7's mode floor also judges UNCLOCKED
    open-drain frames, whose low phase shrinks by the same start delay, so it
    needs `r_i` for any lane. Same lane set, same W1 term, same max(ours,
    pyRTA) rule as `derive`.
    """
    ls, _d, _k, _j = lane_set(img, j=j)
    u = utilisation(ls)
    if u > 1.0:
        why = ("lane set overloaded (U = %.3f > 1): no finite worst-case "
               "response exists" % u)
        return {r["lane"]: (None, why) for r in ls}
    w1, w1_why = w1_jitter(ls)
    if w1 is None:
        return {r["lane"]: (None, w1_why) for r in ls}
    w1p = w1_jitter(ls, src=src)[0] if src else None     # A8
    out = {}
    for i, r in enumerate(ls):
        bl = with_w1(ls, w1, i)
        try:
            ours = response_time_b(bl[i], bl)["r"]
        except Exception as exc:                          # noqa: BLE001
            out[r["lane"]] = (None, "own recurrence raised %s"
                              % type(exc).__name__)
            continue
        p = (pyrta_bound.bound(src, with_w1(ls, w1p, i), i)[0]
             if w1p is not None else None)
        out[r["lane"]] = (max(x for x in (ours, p) if x is not None), None)
    return out


def clocked_images():
    """Every image of the SHARED universe (`model/image_universe.py`) that has
    at least one clocked open-drain lane.

    ⛔ THE UNIVERSE IS SHARED (Wilson 10-18). This scanned test/*.hex, then
    test/ + fpga/images/ -- and both times missed images the bench runs: the
    tb_cktx arms probe_cov_pindiv (lane 3) and probe_cov_cemodes (lane 0) had
    clocked open-drain lanes and no bound, so they ran with A2 switched off.
    Readers that load an image BY NAME use `image_universe.resolve`."""
    import image_universe
    out = []
    for name, img in image_universe.images():     # F1.5: board images native v2
        if not _admit(name, img):
            continue
        ls, _d, _k, _j = lane_set(img)
        if any(r["clocked_od"] for r in ls):
            out.append((name, img))
    return out


# ⛔⛔ RULING HC1-B (Wilson): A BUDGET IS EMITTED ONLY ON A BOUND THE PRIMARY
# ANALYSIS PROVED. Under HS + 2, pyRTA's W1 fixed point on `ckdense` gave NO
# bound, and `derive` fell back to pyRTA evaluated with OUR jitter -- a number
# that looked like a bound (r 25, slack 26) and silently became the bench
# budget. An absent result was counted as a pass: the third time that shape
# appeared in one arc (the equivalence tool twice before it).
# ⇒ `budgets()` REFUSES (raises) when a non-overloaded image has a lane whose
#   pyRTA bound or pyRTA W1 term is missing -- unless the image is named here,
#   where its bench budget is EMPIRICAL and labelled as such: the measured
#   widest post-HIGH gap past d (clocked_conform[A2] `lanes ... widest`) plus a
#   STATED margin. Its functional checks (bytes, EX1, rx_e2e) are unchanged.
NO_RTA_BUDGET = {
    "ckdense_image.hex": {
        "why": ("stress image, outside admissibility (fails 1.6a, ruling "
                "DT-B): pyRTA's W1 fixed point gives no bound under HS + 2, "
                "so there is NO ANALYTIC BOUND; the budget is EMPIRICAL"),
        # MEASURED: tb_trace, the benchset `ckdense` arm (+PEER=none, 200k
        # cycles), +A2SLACK absent, seeds 1-3 identical
        "measured_widest": {"0": 6, "1": 7, "2": 10, "3": 5},
        "margin": 4,
    },
}

# ⛔⛔ WILSON, SP2/P4: MEMBERSHIP IS THE REGISTRY's, NOT THIS DICT's. The dict
# above keeps the MEASUREMENT (widest gap, margin -- `measure_a2_widest.py`'s);
# which images may carry an empirical budget at all is
# `model/nonadmissible.py` TIMING_EXEMPT (permit `no_rta_budget`), the same
# file that declares every non-admissible image. A key here the registry does
# not grant -- or a grant here with no measurement -- refuses at import, so no
# tool can run on a budget nobody declared.
import nonadmissible as _NA                                       # noqa: E402
_NRB_PROBS = _NA.no_rta_problems(NO_RTA_BUDGET)
if _NRB_PROBS:
    raise RuntimeError("program_a2.NO_RTA_BUDGET disagrees with the "
                       "non-admissible registry: " + "; ".join(_NRB_PROBS))


def budgets(src, images=None):
    """{image: derive() result with bench budgets}, refusing unbounded ones.

    `images` defaults to every clocked image. ⛔ Raises RuntimeError on an
    image with a missing pyRTA bound that is not in NO_RTA_BUDGET.
    """
    blob = {}
    for name, img in (images if images is not None else clocked_images()):
        refuse_branch(img, name)                  # the dispatcher-stall block
        res = derive(img, src)
        mark = NO_RTA_BUDGET.get(name)
        if mark is not None:
            # ⛔ the registry, every use: a key planted after import is red
            _NA.require(name, _NA.NO_RTA)
            res.pop("w1_pyrta", None)
            for ln, e in res["lanes"].items():
                w = mark["measured_widest"].get(ln)
                if w is None:
                    raise RuntimeError("%s lane %s: marked no_rta_budget but "
                                       "has no measured widest gap" % (name, ln))
                e["r_pyrta"] = None
                e["r_floor"] = e["r_ours"]
                e["slack"] = w + mark["margin"]
                e["budget"] = "EMPIRICAL"
                e["why"] = ("%s -- measured widest %d + stated margin %d"
                            % (mark["why"], w, mark["margin"]))
            blob[name] = res
            continue
        overloaded = res["U"] > 1.0
        holds = res.get("w1") or {}
        if not overloaded and holds and src and res.get("w1_pyrta") is None:
            raise RuntimeError(
                "%s: pyRTA's W1 fixed point gave NO bound (ours: %s). A budget "
                "derived from it would be unsound. Mark the image in "
                "NO_RTA_BUDGET with a measured, labelled budget, or fix the "
                "program." % (name, holds))
        for ln, e in res["lanes"].items():
            if not overloaded and src and e["r_pyrta"] is None:
                raise RuntimeError("%s lane %s: pyRTA gave no bound (%s) -- "
                                   "refusing to emit a budget" % (name, ln, e["why"]))
            if e.get("slack") is not None:
                e["budget"] = "pyRTA"
        blob[name] = res
    return blob


def main() -> int:
    print()
    print("=" * 78)
    print("  RULING S -- A2's POST-HIGH GAP BOUND, PER PROGRAM")
    print("=" * 78)
    # ⛔ P6: only a PINNED (or declared) pyRTA writes the budgets the bench
    # enforces -- an unpinned witness cannot certify a committed artefact.
    src = pinned_pyrta()
    if not src:
        print("  *** pyRTA NOT FOUND -- the per-program bound is pyRTA-primary,")
        print("      so nothing is written rather than a fallback number.")
        return 1
    print("  pyRTA source: %s" % src)
    print("  slack = L_SYNC (%d) + 1 + (r_i - C), r_i from pyRTA over the"
          % L_SYNC)
    print("  program's OWN lane set")
    print()
    print("  %-26s %-5s %-3s %-3s %-7s %-5s %-6s %-7s %-6s %s"
          % ("image", "dmin", "k", "J", "U", "lane", "T", "r(pyRTA)",
             "slack", "note"))
    try:
        blob = budgets(src)
    except RuntimeError as exc:
        print("  *** REFUSED, NOTHING WRITTEN: %s" % exc)
        return 1
    for name, res in blob.items():
        for ln, e in sorted(res["lanes"].items(), key=lambda kv: int(kv[0])):
            print("  %-26s %-5s %-3s %-3s %-7s %-5s %-6s %-7s %-6s %s"
                  % (name, res["d_min"], res["k"], res["J"], res["U"], ln,
                     e["T"], e["r_pyrta"], e["slack"], e["why"] or ""))
    with io.open(OUT_JSON, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(blob, fh, indent=1, sort_keys=True)
    print()
    print("  -> %s (%d image(s))" % (os.path.relpath(OUT_JSON, ROOT),
                                     len(blob)))
    # ⭐ WF2 / V3-T: the per-lane response bound for every image that runs an
    # unclocked transmitter, pyRTA-primary, written beside the clocked one.
    rb = response_bounds(src)
    print()
    print("  %-26s %-5s %-8s %-7s %-5s %s" % ("image (V3-T)", "lane",
                                             "r(pyRTA)", "r(ours)", "dtol",
                                             "note"))
    for name, res in rb.items():
        if not res["lanes"]:
            print("  %-26s %s" % (name, res["why"]))
        for ln, e in sorted(res["lanes"].items(), key=lambda kv: int(kv[0])):
            print("  %-26s %-5s %-8s %-7s %-5s %s"
                  % (name, ln, e["r_pyrta"], e["r_ours"], e["dtol"],
                     e["why"] or ""))
    with io.open(RESP_JSON, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rb, fh, indent=1, sort_keys=True)
    print("  -> %s (%d image(s))" % (os.path.relpath(RESP_JSON, ROOT),
                                     len(rb)))
    for name, why in sorted(REFUSED.items()):
        print("  REFUSED, NO CERTIFICATE: %s" % why)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
