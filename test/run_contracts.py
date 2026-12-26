"""run_contracts -- planted-fault checks for fifteen RTL contracts (12-24/25; model/rtl_contracts.py).

The six contracts in model/rtl_contracts.py that had no RTL-side check of their own: K7,
disp_released_only, pedge, pc1_first (premises of the closures of record), bufeng_cycle and
head_at_release. Every check is TEST SIDE: test/contract_mon.v reads the engine hierarchically
beside the bench, and every plant is either that monitor's own `ifdef` (a force) or a SCRATCH
copy of src/pe_engine.v built here (SCRATCH_MUTANTS; ruling AC2). src/ is never edited.

  contract            check                                        plant (must go RED)
  disp_released_only  contract_mon DISPREL (winner live and due)   M_CMON_DISP_UNREL   DISPREL
  pedge               contract_mon PEDGE (edge word issued tagged) S_PEDGE_UNTAGGED    PEDGE
  pc1_first           contract_mon PC1FIRST (no tagged issue       S_PC1_TAGGED        PC1FIRST
                      before PC+1 after a no-swap writeback)
  K7                  pe_engine SLOTORD (head holds the word at    S_K7_OWN_PTR        SLOTORD
                      the lane's PC); window: second fetches
  bufeng_cycle        model/replay_k6.py, the RTL trace against    S_BUFENG_RR_REVERSE divergence
                      the K6 model cycle for cycle, FT and         M_RK6_PLAIN_FLUSH   divergence
                      plain-ARM images (a plain edge keeps its     (model side: step_b
                      spare; the RTL flushes only at an FT end)    PLAIN_FLUSH_MUT)
  edf_order           contract_mon EDFORDER (the serial argmin     S_EDF_TIE_FLIP      EDFORDER
                      of l_timestamp + l_d - now over `ready`,      S_EDF_LATER         EDFORDER
                      ties to the lowest index)
  slot_owe            contract_mon SLOTOWE (a shadow sq_n from     S_SLOT_OWE_NODEC    SLOTOWE
                      the capture / flush events) and SLOTCNT
                      (slot issues <= 2 x ARM captures)
  slot_traffic_iff_arm contract_mon ARMRAISE (an ARM captured     S_ARM_NORAISE       ARMRAISE
                      with no ft_ne / ft_nt pending, EN_SLOTBUF 1,
                      raises: cap_raise and sq_n = 2 next cycle)
  head_at_release     contract_mon HEADREL on the corpus images,   S_HEAD_LATE_REFILL  HEADREL
                      the lanes lane_cert certifies with lateness 0
                      (the plant: no spare prefetch, an empty head refilled only once released)
  (12-25) the premises of K6HaltHeadP.closeA_joint_rel_t_PSH:
  disp_released_only  hwinH = DISPREL's live half                  S_HALT_NAMED        DISPREL
  refill_buf_untagged RefillWinP (i): no tagged buffered word at   S_RW_BUFTAG         RWBUF
                      f + 1 of a plain edge
  refill_issue_untagged (ii): no tagged empty-head issue for y in  S_RW_ISSTAG         RWISS
                      the refill window
  refill_charge_le_b  (iv): window charge <= the certified B       S_RW_SQANY          RWCHG
                      (+RWB; asserted only where certified)        (judged at +RWB=0)
  slot_req_live       hsqH: SQLIVE (sq_v -> sq_w live)             S_SQ_HALTED         SQLIVE
  no_watchdog_fire    hwd0: WDOG (no clk_stretch_err rise, no      S_WDOG_SHORT        WDOG
                      parked lane halted)
  start_all_live      h0h: H0LIVE (every lane live at the run's    S_H0_HALT           H0LIVE
                      first cycle)
  refill_spare_untagged hnsE: RWSPARE (at f + 1 of an empty-head    S_RW_SPARETAG       RWSPARE
                      plain edge the spare carries no edge tag)
  RefillWinP (iii) (RWCAP): judged, NOT a contract -- a THEOREM in the Lean since 12-25
  (K6StretchP.plain_capP / K6PlainEmptyP.hwinE_of3P: after a plain edge a tagged, unkilled
  capture of y finds y's head valid; the closures ask only fields (i), (ii), (iv)). RWCAP checks
  the restated form (head empty only) and stays clean. PLAINHEAD (the old hK1): a counter, no
  assert.

CLEAN (every check): no `*** ASSERT` line on any run, and each check's window non-zero on every
image of its set (the CMON summary line's counts; the replay's rows):
  DISPREL   every run on every bench: dec > 0
  PEDGE     every FT image (run_ftflush's, less the plain-ARM parkpp): ftarm > 0, eiss > 0
  PC1FIRST  every FT image except plain2 / plain2_t2 (a plain ARM at the FT ARM's PC+2): there the
            FT ARM arms ONCE per run, during start-up (measured 12-24: ftarm 5 over 5 runs), where
            PC+1 is primed into the spare first, so its writeback swaps -- K6's other branch, no
            no-swap window. Every other FT image re-arms after priming: nsw > 0
  EDFORDER  every run's image: edfc > 0 (a decision with two ready lanes); over all: edft > 0
  SLOTOWE   every image: raise > 0 and siss > 0 (ARM captures and slot issues)
  ARMRAISE  over all runs: arm > 0 (in-scope ARM captures), and the excluded captures counted
            apart and reported -- xne (ft_ne pending), xnt (ft_nt only), xsb (EN_SLOTBUF = 0):
            xne + xnt > 0 over all (the exclusion is exercised, not only stated)
  RefillWinP over all runs: rwe > 0 (empty-head plain edges), rwiss > 0, rwcap > 0, rwecap > 0
            (captures with the head empty: (iii)'s scope); reported: rwbuf / pebuf (buffered at
            f + 1), rwtcap, rwetcap (the asserted case), the charge and B*
  RWSPARE   over all runs: rwsp > 0 (empty-head plain edges judged); reported: rwspv (spare valid)
  halts     over all runs: dech > 0 (decisions with a halted lane), sqv > 0, ckp > 0; every run:
            h0 > 0 (H0LIVE saw the start)
  K7        run_slotbuf's fcfs / usb / mask (the images built for a second fetch): second > 0
  HEADREL   every corpus image the window scheme certifies with a lateness-0 lane: hwait > 0
  bufeng    the replayed runs: rows > 0 and no divergence; over the plain-ARM images at least
            one edge where an armed lane keeps a valid spare

POSITIVE TOKEN: `GATE contracts: PASSED`.
"""
from __future__ import annotations

import contextlib
import io
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
from toolchain import banner, tool, scratch_sub     # noqa: E402
import pe_isa as I                                  # noqa: E402
import sim_run                                      # noqa: E402
import run_slotbuf as SB                            # noqa: E402
import run_ftflush as RF                            # noqa: E402
import run_arm2 as A                                # noqa: E402

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

MON = "test/contract_mon.v"
RTL_REST = ["src/pe_store.v", "src/project.v"]
TRACE_BENCH = ["test/tb_trace.v", "test/fram_spi.v", "test/fram_i2c.v"]
ARM2_NCYC = 1500
PHA_RUNS = (-1, 2, 5, 10, 30)          # gate_replay_k6's edge timings, relative to the arming
TRACE_NCYC = 20000
REPLAY_NCYC = 1500
#: the replayed images: three FT ones, and the PLAIN-ARM ones (12-24, the D* agent's finding: the
#: RTL flushes only at a FALLTHROUGH end, so a plain ARM keeps its spare at its edge -- parkpp's
#: looping plain re-arm is where the 12-06 replay diverged, lane 0 around row 316)
REPLAY_IMAGES = ("fall", "quick", "loop", "parkpp", "plain1", "plain2")
PLAIN_IMAGES = ("parkpp", "plain1", "plain2")


def plain_holds(rows):
    """edges at which an armed lane's spare is valid and still valid the next row (a plain ARM's
    edge keeps its spare; an FT edge's flush empties it)"""
    n = 0
    for a, b in zip(rows, rows[1:]):
        for l in range(len(a["sel"])):
            if (a["armed"][l] and a.get("hit", [False] * len(a["sel"]))[l]
                    and a["actv"][l][not a["sel"][l]] and b["actv"][l][not b["sel"][l]]):
                n += 1
    return n

#: scratch-built mutants this file kills (gate_mutant_kills' SCRATCH table)
SCRATCH_MUTANTS = {
    "S_PEDGE_UNTAGGED": "pedge's plant: the slot requester's edge-word fetch issued untagged "
                        "(`pedge <= ft_ne[sq_w]` -> 0); contract_mon PEDGE must report it",
    "S_PC1_TAGGED": "pc1_first's plant: the round robin's fill of an empty head of a lane still "
                    "owing its timeout word issues tagged, so after a no-swap writeback PC+1's "
                    "fetch carries the edge tag; contract_mon PC1FIRST must report it",
    "S_K7_OWN_PTR": "K7's plant: the slot requester's successor address read from its own "
                    "pointer (l_pc + 1 word) instead of the lane's shared fetch pointer l_fpc, so "
                    "a second fetch refetches the spare's word; pe_engine SLOTORD must report it",
    "S_BUFENG_RR_REVERSE": "bufeng_cycle's plant: the refill round robin's idle step walks the "
                           "lanes downward; the K6 model replay (replay_k6) must diverge",
    "S_EDF_TIE_FLIP": "edf_order's plant: every compare of the argmin tree taken as <=, so equal "
                      "keys go to the HIGHER index (the RTL's tie rule flipped); contract_mon "
                      "EDFORDER must report it",
    "S_EDF_LATER": "edf_order's plant, the contract's own wording (a later-deadline pick): the "
                   "lane 1 / lane 0 compare inverted, so lane 1 beats lane 0 when its key is the "
                   "larger; contract_mon EDFORDER must report it",
    "S_SLOT_OWE_NODEC": "slot_owe's plant: a capture no longer takes an owed word off sq_n, so a "
                        "lane keeps requesting slot words after its ARM's two; contract_mon "
                        "SLOTOWE / SLOTCNT must report it",
    "S_ARM_NORAISE": "slot_traffic_iff_arm's plant: a PLAIN ARM's capture raises nothing "
                     "(cap_raise = cap_armft only), so an in-scope ARM -- no FT word pending, "
                     "EN_SLOTBUF 1 -- gets no slot request; contract_mon ARMRAISE must report it",
    "S_RW_BUFTAG": "refill_buf_untagged's plant (RefillWinP (i)): every buffered capture takes "
                   "the edge tag (tg_b <= 1), and the buffer no longer loads into an empty spare "
                   "(only into an empty head), so a buffered, tagged word is held at a plain "
                   "edge's f + 1 (the clean RTL never holds one there: pebuf 0); contract_mon "
                   "RWBUF must report it",
    "S_RW_ISSTAG": "refill_issue_untagged's plant (RefillWinP (ii)): branch 1's fill of a "
                   "released lane's empty head issues tagged (pedge), so the refill after an "
                   "empty-head plain edge issues an edge-tagged fetch; contract_mon RWISS must "
                   "report it",
    "S_RW_SQANY": "refill_charge_le_b's plant (RefillWinP (iv)): the slot requester serves, "
                  "without end, a lane whose head is a branch / chaining word (h_npf) and that "
                  "owes nothing, so the idle lanes take the port by the requester (branch 1 "
                  "yields to the slot) and charge the refilling lane; contract_mon RWCHG (with "
                  "the window's B given) must report it",
    "S_HALT_NAMED": "disp_released_only's live half (Lean hwinH): the release rel_q drops the "
                    "live term, so a halted lane with a valid head and an arrived stamp is named; "
                    "contract_mon DISPREL must report it",
    "S_SQ_HALTED": "slot_req_live's plant (Lean hsqH): the requester's sq_ok drops l_live, and a "
                   "plain timeout's halt leaves the lane owing two slot words (the clean RTL never "
                   "has a halted lane owing one: sqho 0), so the halted lane is named; "
                   "contract_mon SQLIVE must report it",
    "S_WDOG_SHORT": "no_watchdog_fire's plant (Lean hwd0): the stretch watchdog's bound cut to "
                    "zero ticks, so a lane halts as soon as it parks; contract_mon WDOG must "
                    "report it",
    "S_H0_HALT": "start_all_live's plant (Lean h0h): the header load leaves the last lane not "
                 "live, a lane halted at cycle 0; contract_mon H0LIVE must report it",
    "S_RW_SPARETAG": "refill_spare_untagged's plant (Lean hnsE): every plain ARM edge sets the "
                     "edge tag on the lane's spare slot (tg_s[six]), so the cycle after an "
                     "empty-head plain edge the spare is tagged; contract_mon RWSPARE must report it",
    "S_HEAD_LATE_REFILL": "head_at_release's plant: the refill lands only after the release -- "
                          "the round robin prefetches no spare and fetches an empty head only "
                          "once the lane is released (rel_q), so a released lateness-0 lane "
                          "waits with an empty head; contract_mon HEADREL must report it",
}

#: name -> [(landmark, replacement)], each landmark once and live (toolchain.scratch_sub)
SUBS = {
    "S_PEDGE_UNTAGGED": [("pedge <= ft_ne[sq_w];", "pedge <= 1'b0;")],
    "S_PC1_TAGGED": [("pedge <= ft_ne[prr] && (fetch_addr(prr) == ft_ea[prr]);",
                      "pedge <= (ft_ne[prr] && (fetch_addr(prr) == ft_ea[prr])) || "
                      "(ft_nt[prr] && !l_actv[hix[prr]]);")],
    "S_K7_OWN_PTR": [("? l_base[gi] : l_fpc[gi];", "? l_base[gi] : l_pc[gi] + ACT_BYTES[AW-1:0];")],
    "S_BUFENG_RR_REVERSE": [("prr <= (prr == LANE_LAST) ? {LW{1'b0}} : prr + 1'b1;",
                             "prr <= (prr == {LW{1'b0}}) ? LANE_LAST : prr - 1'b1;")],
    "S_EDF_TIE_FLIP": [
        ("      l10 = edf_key_off[1] < edf_key_off[0];", "      l10 = edf_key_off[1] <= edf_key_off[0];"),
        ("      l32 = edf_key_off[3] < edf_key_off[2];", "      l32 = edf_key_off[3] <= edf_key_off[2];"),
        ("      l20 = edf_key_off[2] < edf_key_off[0];", "      l20 = edf_key_off[2] <= edf_key_off[0];"),
        ("      l21 = edf_key_off[2] < edf_key_off[1];", "      l21 = edf_key_off[2] <= edf_key_off[1];"),
        ("      l30 = edf_key_off[3] < edf_key_off[0];", "      l30 = edf_key_off[3] <= edf_key_off[0];"),
        ("      l31 = edf_key_off[3] < edf_key_off[1];", "      l31 = edf_key_off[3] <= edf_key_off[1];"),
        ("      l40 = edf_key_off[4] < edf_key_off[0];", "      l40 = edf_key_off[4] <= edf_key_off[0];"),
        ("      l41 = edf_key_off[4] < edf_key_off[1];", "      l41 = edf_key_off[4] <= edf_key_off[1];"),
        ("      l42 = edf_key_off[4] < edf_key_off[2];", "      l42 = edf_key_off[4] <= edf_key_off[2];"),
        ("      l43 = edf_key_off[4] < edf_key_off[3];", "      l43 = edf_key_off[4] <= edf_key_off[3];"),
    ],
    "S_EDF_LATER": [("      l10 = edf_key_off[1] < edf_key_off[0];",
                     "      l10 = edf_key_off[0] < edf_key_off[1];")],
    "S_SLOT_OWE_NODEC": [("            else if (sq_n[pl] != 2'd0) sq_n[pl] <= sq_n[pl] - 2'd1;",
                          "            else begin end")],
    "S_ARM_NORAISE": [("  wire                  cap_raise = cap_arm | cap_armft;",
                       "  wire                  cap_raise = cap_armft;")],
    "S_RW_BUFTAG": [("            tg_b[pl]    <= pedge;       // piece 3: the edge tag rides with the word",
                     "            tg_b[pl]    <= 1'b1;"),
                    ("        end else if ((SPL > 1) && l_bufv[i] && !tmo_ldblk[i] && !l_actv[six[i]]) begin",
                     "        end else if (1'b0) begin")],
    "S_RW_ISSTAG": [("              paddr <= l_pc[pf_q];",
                     "              paddr <= l_pc[pf_q];\n              pedge <= 1'b1;")],
    "S_RW_SQANY": [("(sq_n[gi] != 2'd0) && l_live[gi] && hv_q &&\n                         !l_bufv[gi] && (!npf_hold || ft_t2) &&",
                    "(((sq_n[gi] != 2'd0) && !l_bufv[gi] && (!npf_hold || ft_t2)) || h_npf) && "
                    "l_live[gi] && hv_q &&")],
    "S_HALT_NAMED": [("                     live_n[i]\n`endif", "                     1'b1\n`endif")],
    "S_SQ_HALTED": [("(sq_n[gi] != 2'd0) && l_live[gi] && hv_q", "(sq_n[gi] != 2'd0) && hv_q"),
                    ("                     live_n[winner]    = 1'b0;       // HALT this lane",
                     "                     live_n[winner]    = 1'b0;       // HALT this lane\n"
                     "                     sq_n[winner]      <= 2'd2;")],
    "S_WDOG_SHORT": [("          if (l_ckwdog[i] >= CK_STRETCH_TO[CKW-1:0]) begin",
                      "          if (l_ckwdog[i] >= {CKW{1'b0}}) begin")],
    "S_H0_HALT": [("                    live_n[hl]   = 1'b1;",
                   "                    live_n[hl]   = (hl != LANE_LAST);")],
    "S_RW_SPARETAG": [("        if (arm_hit[i]) l_ckpark[i] <= 1'b0;\n`endif\n",
                       "        if (arm_hit[i]) l_ckpark[i] <= 1'b0;\n`endif\n"
                       "        if (arm_hit[i] && !l_armft[i]) tg_s[six[i]] <= 1'b1;\n")],
    "S_HEAD_LATE_REFILL": [
        ("      if (!hvalid)\n        want_fetch = 1'b1;",
         "      if (!hvalid)\n        want_fetch = rel_q[ln];"),
        ("      else if (SPL == 1)\n        want_fetch = 1'b0;",
         "      else if (1'b1)\n        want_fetch = 1'b0;"),
    ],
}


#: the window sets (see the docstring)
FT_IMAGES = tuple(k for k in RF.IMAGES if k != "parkpp")
PC1_IMAGES = tuple(k for k in FT_IMAGES if not k.startswith("plain2"))
K7_IMAGES = ("fcfs", "usb", "mask")

_TAG = re.compile(r"^\s*\*\*\* ASSERT (pe_engine|contract_mon) (\w+):", re.M)
_CMON = re.compile(r"^CMON (.*)$", re.M)


def run(cmd):
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")


def engine(tmp, name=None):
    """src/pe_engine.v, or its scratch mutant `name` written under tmp"""
    src = os.path.join(ROOT, "src", "pe_engine.v")
    if name is None:
        return src
    with open(src, encoding="utf-8", newline="") as fh:
        txt = fh.read().replace("\r\n", "\n")
    for a, b in SUBS[name]:
        txt = scratch_sub(txt, a, b, "%s (%r)" % (name, a[:50]))
    out = os.path.join(tmp, "pe_engine_%s.v" % name)
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(txt)
    return out


def build(out, top, bench, eng, defines=(), mon=True, extra=()):
    """`top` + contract_mon (CMON_ENG = top.dut.u_eng) on engine file `eng`"""
    cmd = [tool("iverilog"), "-g2012", "-I", os.path.join(ROOT, "test"), "-I", ROOT, "-o", out,
           "-s", top]
    if mon:
        cmd += ["-s", "contract_mon", "-DCMON_ENG=%s.dut.u_eng" % top,
                "-DCMON_AB=%d" % I.ACT_BYTES, "-DCMON_AW=%d" % I.AW,
                "-DCMON_OPARM=%d" % I.OP_ARM]
    cmd += list(extra) + ["-D%s" % d for d in defines] + list(bench) + ([MON] if mon else [])
    cmd += [eng] + RTL_REST
    r = run(cmd)
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (out, (r.stdout + r.stderr)[-600:]))


def parse(out):
    """(tag -> count, CMON counts)"""
    tags = {}
    for m in _TAG.finditer(out):
        tags[m.group(2)] = tags.get(m.group(2), 0) + 1
    c = _CMON.search(out)
    cm = {k: int(v) for k, v in (kv.split("=") for kv in c.group(1).split())} if c else {}
    return tags, cm


def sim(args, img):
    r = run(sim_run.vvp(args, images=[img]))
    return parse(r.stdout + r.stderr)


def pair_args(vvp, img):
    return [vvp, "+IMG=%s" % img, "+NCYC=%d" % SB.NCYC]


def arm2_args(vvp, img, pha):
    return [vvp, "+IMG=%s" % img, "+IDLE=1", "+PHA=%d" % pha, "+PHB=-1", "+PINA=0",
            "+NCYC=%d" % ARM2_NCYC, "+PHA_ABS=-1", "+QUIESCENT"]


def trace_args(vvp, path, peer, tr, mask):
    import gate_corpus_trace as G
    return ([vvp, "+IMG=%s" % path, "+NBYTES=%d" % I.STORE_BYTES, "+PEER=%s" % peer,
             "+OUT=%s" % tr, "+NCYC=%d" % TRACE_NCYC, "+HRMASK=%s" % format(mask, "05b")]
            + G.feed_args(path))


def images(tmp):
    """{("pair"|"arm2", name): path}: run_slotbuf's and run_ftflush's own images, written and
    registered under their generators (the run_usbpri precedent)"""
    out = {}
    for n in SB.VACUITY:
        p = os.path.join(tmp, "slotbuf_%s.hex" % n)
        I.write_image(p, SB.image(n))
        sim_run.scratch_image(SB.GEN, p)
        out[("pair", n)] = p
    for k in RF.IMAGES:
        p = os.path.join(tmp, "ftflush_%s.hex" % k)
        I.write_image(p, RF.image(k))
        sim_run.scratch_image(RF.GEN, p)
        out[("arm2", k)] = p
    return out


def runs(imgs):
    """[(bench, image name, path, pha)] -- every clean-sweep run"""
    out = [("pair", n, p, None) for (b, n), p in imgs.items() if b == "pair"]
    out += [("arm2", k, p, pha) for (b, k), p in imgs.items() if b == "arm2" for pha in PHA_RUNS]
    return out


def lat0_mask(img):
    """the lanes lane_cert's window scheme certifies with lateness 0 on every word (the record,
    slot off -- gate_lane_cert check 13r's reading), as a bit mask; None if uncertified"""
    import branch_budget as BB
    import lane_cert as LC
    Iv = LC._isa()
    calls, gref = {}, {}
    orig_cert, orig_graphs = LC.certificate, BB._graphs

    def spy(g, preds, gaps, kk, B, tail, *a, **kw):
        r = orig_cert(g, preds, gaps, kk, B, tail, *a, **kw)
        calls[id(g)] = r
        calls[(id(g), tail)] = r
        return r

    def gspy(*a, **kw):
        r = orig_graphs(*a, **kw)
        gref["g"] = r
        return r
    saved = BB.SLOT
    LC.certificate, BB._graphs = spy, gspy
    try:
        BB.SLOT = None
        with contextlib.redirect_stdout(io.StringIO()):
            r = BB._image_budget(img, scheme="window")
    finally:
        LC.certificate, BB._graphs, BB.SLOT = orig_cert, orig_graphs, saved
    if r["B"] is None or "g" not in gref:
        return None
    graphs = gref["g"]
    usb = Iv.USB_LANE if Iv.USB_LANE in graphs and graphs[Iv.USB_LANE][1] is None else None
    mask = 0
    for l in sorted(graphs):
        g = graphs[l][0]
        c = calls.get((id(g), 2)) if l == usb else calls.get(id(g))
        if c is None:
            continue
        if all(v == 0 for v in c[0].values()):
            mask |= 1 << l
    return mask


def image_b(path):
    """the image's CERTIFIED branch budget B (branch_budget._image_budget, the record's reading;
    the window scheme), or None when uncertified -- RefillWinP (iv)'s bound. (12-26) No catch: an
    uncertified image is _image_budget's own B None; a load or budget error is a red run, not a
    silent None (gate_except; none of the 27 images raised when the catch came out)"""
    import branch_budget as BB
    import gate_degenerate_fields as dgf
    with contextlib.redirect_stdout(io.StringIO()):
        return BB._image_budget(dgf.load(path), scheme="window")["B"]


def rwb_args(b):
    """contract_mon's +RWB (RWCHG asserted) when the image has a certified B"""
    return [] if b is None else ["+RWB=%d" % b]


def corpus_images():
    """[(name, path, peer, mask)] for the corpus programs (each with its own peer)"""
    import corpus
    import gate_degenerate_fields as dgf
    out = []
    for n, (_fn, peer) in sorted(corpus.CORPUS.items()):
        path = os.path.join(ROOT, "test", n + ".hex")      # the tracked corpus images
        out.append((n, path, peer, lat0_mask(dgf.load(path))))
    return out


def main() -> int:
    banner("iverilog", "vvp")
    print()
    print("=" * 78)
    print("CONTRACTS -- fifteen RTL contracts' test-side checks and their planted faults")
    print("=" * 78)
    only = set(a for a in sys.argv[1:] if not a.startswith("-"))
    #: plant=NAME (repeatable): build and judge only the named plants
    pick = set(a[len("plant="):] for a in sys.argv[1:] if a.startswith("plant="))
    probs = []
    plain_tot = {}
    tmp = tempfile.mkdtemp(prefix="pe_contracts_")
    src = engine(tmp)
    imgs = images(tmp)
    benches = {"pair": ("tb_pair", [SB.BENCH]), "arm2": ("tb_arm2", [A.BENCH])}
    #: each sweep image's certified B (RefillWinP (iv): RWCHG asserted only where one exists)
    imgb = {k: image_b(p) for k, p in imgs.items()}

    def vv(bench, tag):
        return os.path.join(tmp, "contracts_%s_%s.vvp" % (bench, tag))

    def bargs(bench, vvp, p, pha):
        return pair_args(vvp, p) if bench == "pair" else arm2_args(vvp, p, pha)

    # ---------------------------------------------------------------- clean sweep
    if not only or "clean" in only or "sizing" in only:
        for b, (top, bf) in benches.items():
            build(vv(b, "clean"), top, bf, src)
        tot = {}
        plan = runs(imgs)
        if "sizing" in only:
            plan = [x for x in plan if x[0] == "pair" and x[1] == "fcfs"]
        print("\n  clean build: %d runs (tb_pair %d images, tb_arm2 %d images x %d edge timings)"
              % (len(plan), len(SB.VACUITY), len(RF.IMAGES), len(PHA_RUNS)))
        for b, n, p, pha in plan:
            tags, cm = sim(bargs(b, vv(b, "clean"), p, pha) + rwb_args(imgb[(b, n)]), p)
            if not cm:
                probs.append("%s %s pha %s: no CMON summary line" % (b, n, pha))
                continue
            if tags:
                probs.append("%s %s pha %s: the clean build tripped %s" % (b, n, pha, tags))
            if cm["dec"] <= 0:
                probs.append("%s %s pha %s: DISPREL vacuous (no decision)" % (b, n, pha))
            t = tot.setdefault((b, n), {})
            for k, v in cm.items():
                t[k] = max(t.get(k, -1), v) if k == "rwbs" else t.get(k, 0) + v
            if cm.get("h0", 0) <= 0:
                probs.append("%s %s pha %s: H0LIVE vacuous (no run start seen)" % (b, n, pha))
        for (b, n), t in sorted(tot.items()):
            print("    %-4s %-11s %s" % (b, n, " ".join("%s=%d" % kv for kv in t.items())))
            plain_tot["%s:%s" % (b, n)] = (t.get("pedge", 0), t.get("pheh", 0), t.get("pheh1", 0))
        if "sizing" not in only:
            for k in FT_IMAGES:
                t = tot.get(("arm2", k), {})
                if t.get("ftarm", 0) <= 0 or t.get("eiss", 0) <= 0:
                    probs.append("PEDGE vacuous on %s (ftarm %s, eiss %s)"
                                 % (k, t.get("ftarm"), t.get("eiss")))
            for k in PC1_IMAGES:
                if tot.get(("arm2", k), {}).get("nsw", 0) <= 0:
                    probs.append("PC1FIRST vacuous on %s (no no-swap writeback)" % k)
            # the window with an issue in it: PC+1 fetched after the writeback (elsewhere PC+1 is
            # already held or buffered at the writeback and no fetch issues inside the window)
            if sum(tot.get(("arm2", k), {}).get("nswiss", 0) for k in PC1_IMAGES) <= 0:
                probs.append("PC1FIRST vacuous: no issue inside any no-swap window")
            if sum(t.get("edft", 0) for t in tot.values()) <= 0:
                probs.append("EDFORDER's tie clause vacuous: no decision with a tied least key")
            for (b_, n_), t in sorted(tot.items()):
                if t.get("edfc", 0) <= 0:
                    probs.append("EDFORDER vacuous on %s %s (no decision with two ready lanes)" % (b_, n_))
                if t.get("raise", 0) <= 0 or t.get("siss", 0) <= 0:
                    probs.append("SLOTOWE / SLOTCNT vacuous on %s %s (raise %s, siss %s)"
                                 % (b_, n_, t.get("raise"), t.get("siss")))
            arm = {k: sum(t.get(k, 0) for t in tot.values())
                   for k in ("arm", "armfx", "xne", "xnt", "xsb")}
            print("    ARMRAISE: in scope %(arm)d (effect excused by a same-cycle clear %(armfx)d); "
                  "excluded: ft_ne pending %(xne)d, ft_nt only %(xnt)d, EN_SLOTBUF 0 %(xsb)d" % arm)
            if arm["arm"] <= 0:
                probs.append("ARMRAISE vacuous: no ARM captured with no FT word pending")
            if arm["xne"] + arm["xnt"] <= 0:
                probs.append("ARMRAISE's exclusion never exercised: no ARM captured under a pending FT")
            sm = {k: sum(t.get(k, 0) for t in tot.values())
                  for k in ("rwe", "rwfull", "rwbuf", "pebuf", "rwiss", "rwcap", "rwtcap", "rwecap",
                            "rwetcap", "rwchg",
                            "dech", "sqv", "sqho", "ckp", "rwsp", "rwspv")}
            sm["rwbs"] = max(t.get("rwbs", -1) for t in tot.values())
            sm["ckw"] = max(t.get("ckw", 0) for t in tot.values())
            print("    RefillWinP: windows %(rwe)d (full %(rwfull)d); (i) buffered at f + 1: in a "
                  "window %(rwbuf)d, at any plain edge %(pebuf)d; (ii) empty-head issues %(rwiss)d; "
                  "(iii) captures %(rwcap)d, tagged %(rwtcap)d, head empty %(rwecap)d, both %(rwetcap)d; (iv) charge %(rwchg)d, B* max "
                  "%(rwbs)d" % sm)
            print("    RWSPARE: empty-head plain edges judged %(rwsp)d (spare valid %(rwspv)d)" % sm)
            print("    halts: decisions with a halted lane %(dech)d (DISPREL's live half); requester "
                  "requests %(sqv)d, halted lane owing %(sqho)d; parked cycles %(ckp)d, watchdog "
                  "max %(ckw)d" % sm)
            for k, why in (("rwe", "RefillWinP: no window (no empty-head plain edge)"),
                           ("rwfull", "RefillWinP: no window ran its 23 + B cycles"),
                           ("rwiss", "RWISS vacuous: no empty-head issue in a window"),
                           ("rwcap", "RWCAP vacuous: no capture in a window"),
                           ("rwecap", "RWCAP vacuous: no capture in a window with the head empty"),
                           ("dech", "DISPREL's live half vacuous: no decision with a halted lane"),
                           ("sqv", "SQLIVE vacuous: no slot request"),
                           ("ckp", "WDOG vacuous: no lane parked"),
                           ("rwsp", "RWSPARE vacuous: no empty-head plain edge judged")):
                if sm[k] <= 0:
                    probs.append(why)
            for k in K7_IMAGES:
                if tot.get(("pair", k), {}).get("second", 0) <= 0:
                    probs.append("K7 vacuous on %s (no second fetch)" % k)
            print("    reported: cont %d (decisions with another live lane not yet due), nswiss %d "
                  "(issues inside a no-swap window)"
                  % (sum(t.get("cont", 0) for t in tot.values()),
                     sum(t.get("nswiss", 0) for t in tot.values())))

    # ---------------------------------------------------------------- the monitor plants
    #: (plant, bench, tag that must report it, image names tried in order)
    plants = [("M_CMON_DISP_UNREL", "pair", "DISPREL", ("fcfs", "usb", "npf", "mask")),
              ("S_PEDGE_UNTAGGED", "arm2", "PEDGE", ("fall", "quick", "quick_b7", "spare")),
              ("S_PC1_TAGGED", "arm2", "PC1FIRST", ("fall_b2_t1", "quick_b7", "dw1", "dwrace")),
              ("S_K7_OWN_PTR", "pair", "SLOTORD", K7_IMAGES),
              ("S_EDF_TIE_FLIP", "pair", "EDFORDER", ("fcfs", "usb", "npf", "mask")),
              ("S_EDF_LATER", "pair", "EDFORDER", ("fcfs", "usb", "npf", "mask")),
              ("S_SLOT_OWE_NODEC", "pair", "SLOTOWE", ("fcfs", "usb", "npf", "mask")),
              ("S_ARM_NORAISE", "pair", "ARMRAISE", ("fcfs", "usb", "npf", "mask")),
              ("S_RW_BUFTAG", "pair", "RWBUF", ("fcfs", "usb", "npf", "mask")),
              ("S_RW_ISSTAG", "arm2", "RWISS", ("plain1_t2",)),
              # RefillWinP (iii) (RWCAP): no plant -- a theorem in the Lean since 12-25
              # (plain_capP / hwinE_of3P); RWCAP is judged on the clean sweep in the restated form
              # (iv) judged at B = 0: plain1_t2 has no certified B (the record's reading refuses
              # it), so the clean sweep only reports its charge and B* (0 on both windows); the
              # plant is judged at that B
              ("S_RW_SQANY", "arm2", "RWCHG", ("plain1_t2",), ["+RWB=0"]),
              ("S_HALT_NAMED", "arm2", "DISPREL", ("plain1_t2", "plain1", "plain2", "plain2_t2")),
              ("S_SQ_HALTED", "arm2", "SQLIVE", ("plain1_t2", "plain1", "plain2", "plain2_t2")),
              ("S_WDOG_SHORT", "arm2", "WDOG", ("parkft", "parkqual")),
              ("S_H0_HALT", "pair", "H0LIVE", ("fcfs", "usb")),
              ("S_RW_SPARETAG", "arm2", "RWSPARE", ("plain1_t2", "plain1", "plain2", "plain2_t2"))]
    if not only or "plants" in only:
        print("\n  must-fires")
        for d, b, want, names, *ex in plants:
            if pick and d not in pick:
                continue
            ex = ex[0] if ex else []
            top, bf = benches[b]
            mv = vv(b, d)
            if d.startswith("S_"):
                build(mv, top, bf, engine(tmp, d))
            else:
                build(mv, top, bf, src, defines=[d])
            hit = None
            tried = []
            for n in names:
                p = imgs[(b, n)]
                for pha in ((None,) if b == "pair" else PHA_RUNS):
                    tags, _cm = sim(bargs(b, mv, p, pha) + ex, p)
                    tried.append((n, pha, tags, _cm))
                    if tags.get(want, 0):
                        hit = (n, pha, tags)
                        break
                if hit:
                    break
            print("    %-20s %-9s %s" % (d, want, ("RED on %s pha %s: %s" % hit) if hit
                                         else "*** SURVIVED on %s" % "/".join(names)))
            if not hit:
                for ln, lp, lt, lc in tried:
                    print("      run %s pha %s: tags %s; rwe %s rwcap %s rwtcap %s rwecap %s "
                          "rwetcap %s rwiss %s" % (ln, lp, lt, lc.get("rwe"), lc.get("rwcap"),
                                                    lc.get("rwtcap"), lc.get("rwecap"),
                                                    lc.get("rwetcap"), lc.get("rwiss")))
                probs.append("%s survived on %s (no %s)" % (d, "/".join(names), want))

    # ---------------------------------------------------------------- bufeng_cycle: the replay
    if not only or "bufeng" in only:
        import replay_k6 as R
        print("\n  bufeng_cycle: tb_arm2 + tr_mon traces replayed against the K6 model")
        res = {}
        for tag, eng in (("clean", src), ("S_BUFENG_RR_REVERSE", engine(tmp, "S_BUFENG_RR_REVERSE"))):
            vvp = os.path.join(tmp, "contracts_replay_%s.vvp" % tag)
            build(vvp, "tb_arm2", [A.BENCH, "test/tr_mon.v"], eng, mon=False,
                  extra=("-s", "tr_mon", "-DE=tb_arm2.dut.u_eng", "-DCLK=tb_arm2.clk"))
            reps = []
            for n in REPLAY_IMAGES:
                p = imgs[("arm2", n)]
                for pha in PHA_RUNS:
                    tr = os.path.join(tmp, "trace_%s_%s_a%d.csv" % (tag, n, pha))
                    args = [vvp, "+IMG=" + p, "+IDLE=1", "+PHA=%d" % pha, "+PHB=-1", "+PINA=0",
                            "+NCYC=%d" % REPLAY_NCYC, "+PHA_ABS=-1", "+QUIESCENT", "+SLOTSTAT",
                            "+K6COLS", "+TRACE=" + tr, "+MAXROWS=%d" % REPLAY_NCYC]
                    r = run(sim_run.vvp(args, images=[p]))
                    na = len(re.findall(r"^\s*\*\*\* ASSERT", r.stdout + r.stderr, re.M))
                    reps.append(("%s pha %d" % (n, pha), na, R.replay_file(tr, p), tr, p, n))
            res[tag] = reps
        for name, na, rep, _tr, _p, _n in res["clean"]:
            if na or rep.get("refused") or rep.get("divergence") or rep.get("rows", 0) <= 0:
                probs.append("bufeng clean %s: asserts %d, refused %s, divergence %s, rows %s"
                             % (name, na, rep.get("refused"), rep.get("divergence"), rep.get("rows")))
        # the plain-ARM window: edges where an armed lane keeps its spare
        holds = {}
        for _name, _na, _rep, tr, _p, n in res["clean"]:
            if n in PLAIN_IMAGES:
                holds[n] = holds.get(n, 0) + plain_holds(R.read_trace(tr)[1])
        print("    plain-ARM edges keeping the spare: %s" % holds)
        if not sum(holds.values()):
            probs.append("bufeng: no plain-ARM edge kept a valid spare on %s -- the plain case is "
                         "vacuous" % "/".join(PLAIN_IMAGES))
        # M_RK6_PLAIN_FLUSH (model side): the model flushes at a plain edge too -> must diverge
        import step_b as B
        B.PLAIN_FLUSH_MUT = True
        try:
            mdiv = [(name, R.replay_file(tr, p)) for name, _na, _rep, tr, p, n in res["clean"]
                    if n in PLAIN_IMAGES]
        finally:
            B.PLAIN_FLUSH_MUT = False
        mdiv = [(name, rep["divergence"]) for name, rep in mdiv
                if not rep.get("refused") and rep.get("divergence")]
        print("    %-20s %s" % ("M_RK6_PLAIN_FLUSH", ("RED: diverges on %d run(s), first %s row %d %s"
                                                     % (len(mdiv), mdiv[0][0], mdiv[0][1][0],
                                                        mdiv[0][1][1][:2]))
                                 if mdiv else "*** SURVIVED (the replay never diverged)"))
        if not mdiv:
            probs.append("M_RK6_PLAIN_FLUSH survived: the model dropping the spare at a plain edge "
                         "was not seen by the replay")
        div = [(n, rep["divergence"]) for n, _na, rep, _t, _i, _k in res["S_BUFENG_RR_REVERSE"]
               if not rep.get("refused") and rep.get("divergence")]
        print("    clean: %d runs, %d rows, no divergence expected" % (
            len(res["clean"]), sum(r[2].get("rows", 0) for r in res["clean"])))
        print("    %-20s %s" % ("S_BUFENG_RR_REVERSE", ("RED: diverges on %d of %d runs, first %s row %d %s"
                                                       % (len(div), len(res["S_BUFENG_RR_REVERSE"]),
                                                          div[0][0], div[0][1][0], div[0][1][1][:2]))
                                 if div else "*** SURVIVED (no divergence)"))
        if not div:
            probs.append("S_BUFENG_RR_REVERSE survived: the replay never diverged")

    # ---------------------------------------------------------------- head_at_release
    if not only or "head" in only:
        print("\n  head_at_release: the corpus images on tb_trace, +HRMASK = lane_cert's lateness-0 lanes")
        cimgs = corpus_images()
        for tag, eng in (("clean", src), ("S_HEAD_LATE_REFILL", engine(tmp, "S_HEAD_LATE_REFILL"))):
            vvp = os.path.join(tmp, "contracts_trace_%s.vvp" % tag)
            build(vvp, "tb_trace", TRACE_BENCH, eng)
            hit = None
            for n, path, peer, mask in cimgs:
                if not mask:
                    if tag == "clean":
                        print("    %-14s %s" % (n, "uncertified" if mask is None else "no lateness-0 lane"))
                    continue
                tr = os.path.join(tmp, "trace_%s_%s.txt" % (tag, n))
                tags, cm = sim(trace_args(vvp, path, peer, tr, mask), path)
                if tag == "clean":
                    print("    %-14s mask %s  hwait %s vhead %s  %s" % (
                        n, format(mask, "05b"), cm.get("hwait"), cm.get("vhead"),
                        ("asserts %s" % tags) if tags else "no asserts"))
                    if tags:
                        probs.append("head %s: the clean build tripped %s" % (n, tags))
                    if cm.get("hwait", 0) <= 0:
                        probs.append("HEADREL vacuous on %s" % n)
                else:
                    print("    %-14s %s: hwait %s vhead %s dec %s  %s" % (
                        n, tag, cm.get("hwait"), cm.get("vhead"), cm.get("dec"), tags or "no asserts"))
                    if tags.get("HEADREL", 0):
                        hit = (n, tags)
                        break
            if tag != "clean":
                print("    %-20s %s" % (tag, ("RED on %s: %s" % hit) if hit else "*** SURVIVED"))
                if not hit:
                    probs.append("%s survived (no HEADREL)" % tag)

    # ---------------------------------------------------------------- PLAINHEAD diagnostic (old hK1)
    #: a COUNTER, not a check (12-24): hK1 is gone from the Lean (K6PlainEmptyP handles an empty
    #: head at a plain edge); the plain edges and the empty-head ones are counted per image, on
    #: the corpus (tb_trace) here and on every clean-sweep run above
    if not only or "plain" in only:
        print("\n  PLAINHEAD (diagnostic, no assert): plain edges and empty-head plain edges, the "
              "corpus on tb_trace")
        vvp = os.path.join(tmp, "contracts_plain_clean.vvp")
        build(vvp, "tb_trace", TRACE_BENCH, src)
        for n, path, peer in [(n, os.path.join(ROOT, "test", n + ".hex"), peer)
                              for n, (_fn, peer) in sorted(__import__("corpus").CORPUS.items())]:
            tr = os.path.join(tmp, "trace_plain_%s.txt" % n)
            b_ = image_b(path)
            tags, cm = sim(trace_args(vvp, path, peer, tr, 0) + rwb_args(b_), path)
            print("    %-14s pedge %s pheh %s pheh1 %s | rwe %s rwbuf %s pebuf %s rwiss %s rwcap %s "
                  "rwchg %s rwbs %s (B %s) | sqv %s sqho %s ckp %s ckw %s h0 %s dech %s  %s" % (
                      n, cm.get("pedge"), cm.get("pheh"), cm.get("pheh1"), cm.get("rwe"),
                      cm.get("rwbuf"), cm.get("pebuf"), cm.get("rwiss"), cm.get("rwcap"),
                      cm.get("rwchg"), cm.get("rwbs"), b_, cm.get("sqv"), cm.get("sqho"),
                      cm.get("ckp"), cm.get("ckw"), cm.get("h0"), cm.get("dech"),
                      ("asserts %s" % tags) if tags else "no asserts"))
            if tags:
                probs.append("plain %s: the clean build tripped %s" % (n, tags))
            if cm.get("h0", 0) <= 0:
                probs.append("H0LIVE vacuous on %s (no run start seen)" % n)
            plain_tot[n] = (cm.get("pedge", 0), cm.get("pheh", 0), cm.get("pheh1", 0))
        print("    PLAINHEAD per image (plain edges, empty head at f, still empty at f + 1): %s"
              % " ".join("%s=%s" % kv for kv in sorted(plain_tot.items())))

    print()
    for x in probs:
        print("  *** %s" % x)
    print("=" * 78)
    print("  GATE contracts: %s" % ("PASSED" if not probs else "FAILED"))
    return 0 if not probs else 1


if __name__ == "__main__":
    sys.exit(main())
