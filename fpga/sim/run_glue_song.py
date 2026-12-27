"""run_glue_song -- THE MELODY ON THE BENCH GLUE, PROVEN IN SIMULATION (12-21, a2/glue-repeat).

The program is fpga/bench/switchboard/progs/av_melody (exported by `fpga/host/bench.py export
av_melody`): AvDemo's image and table, its recorded 431-push loop schedule with the I2S pushes
and DMX slots 0-7 as SYN entries, and song.hex = the 'M' payload of bench_progs.AvMelody (the 30 s
A-minor piece at 120 bpm, 8 light scenes). pe_bench_core's content engine (pe_bench_song) makes
the bytes; the CHIP serialises them exactly as in the AV demo.

ARMS (one process each; iverilog; 1 core):
  engine [--mf 5]   THE WHOLE PIECE + the wrap through the engine RTL alone (tb_glue_song.v), in the
                    feed's exact push order for NPASS passes: every byte == the Python REFERENCE
                    MODEL (`model`), then the musical checks on the RTL's own bytes (`judge_song`).
  chip <name> [--mf 5] [--cycles N]   THE WHOLE BENCH: tb_bench_core.v (+SONG) + pe_bench_core + the
                    chip (src/ unchanged), the export's image / feed / table, LOOP, a per-cycle pad
                    dump; the song = SONGS[name]: `excerpt` (a time-scaled piece of the melody that
                    has every boundary type and the song table's wrap) or `head` (the REAL 909-byte
                    song: 'M' accepted and the piece's first ~10 ms). Judged from the WIRE
                    (`judge_wire`): every I2S word and DMX slot == the model's, WS / BCLK cadence,
                    E1.11 timing, then judge_song's checks on the decoded frames.
  neg               the checker's own negatives (a detuned note, a late boundary, a wrong light
                    frame, a torn frame): each must turn the judge RED.
Prints SONG-ARM <arm>: PASSED / FAILED (and MUST-FIRE: RED as wanted / *** SURVIVED)."""
from __future__ import annotations

import argparse
import json
import math
import os
import subprocess
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _d in (HERE, os.path.join(ROOT, "test"), os.path.join(ROOT, "fpga", "host")):
    if _d not in sys.path:
        sys.path.insert(0, _d)
import bench_progs as BP                 # noqa: E402
import sim_run                           # noqa: E402  the one place a vvp command is built (gate_sim_runs)

M = BP.AvMelody
PROG = os.path.join(ROOT, "fpga", "bench", "switchboard", "progs", "av_melody")
CLK = M.clk_hz()
FRAME = M.FRAME                          # 1248 cycles
WORD = FRAME // 2                        # 624
BCLK = BP.AvTone.BIT                     # 39
FS = M.fs()
NSLOT, SLOT = M.NSLOT, M.SLOT            # 41, 2664
DMX_PERIOD = M.PERIOD                    # 119,808
LIGHTS = list(BP.GLUE_LIGHTS)
#: the judge's bounds. CENTS: the measured pitch of every tone entry (a least-squares fit of its
#: square's edges) within CENTS_TOL of equal temperament -- the engine's inc is exact to 0.02 cents,
#: the measurement's own error is ~1 frame over the note. BOUND_US: every boundary's frame within
#: half an I2S frame (10.4 us) of the beat grid. LIGHT_MS: the new scene's first frame on the wire
#: within one DMX frame (+ its slots to channel 7) after the phrase's beat.
CENTS_TOL = {"full": 0.5, "scaled": 5.0}
BOUND_US = 0.5 * FRAME / CLK * 1e6 + 1e-6
#: (2026-12-22, Nathan's ruling) the window carries the glue's MEASURED pipeline delay (AvMelody.GLUE_DELAY_FRAMES,
#: 11 I2S frames on HW-SB6) instead of BREAK + MAB: one loop + the delay + 8 slots = 2.581 ms (was 2.465)
LIGHT_MS = M.light_window_cycles() / CLK * 1e3


# ------------------------------------------------------------------ the program's files
def read_hex(path):
    with open(path, encoding="ascii") as fh:
        return [int(t, 16) for t in fh.read().split() if not t.startswith("//")]


def load_prog(prog=PROG):
    cfg = json.load(open(os.path.join(prog, "config.json")))
    feed = read_hex(os.path.join(prog, "feed.hex"))
    ents = []
    for i in range(0, len(feed), 5):
        off = (feed[i] << 16) | (feed[i + 1] << 8) | feed[i + 2]
        fl, b = feed[i + 3], feed[i + 4]
        ents.append(dict(off=off, q=fl & 3, syn=bool(fl & 8), mark=bool(fl & 0x80), lp=bool(fl & 0x40), byte=b))
    lp = next((i for i, e in enumerate(ents) if e["lp"]), 0)
    return cfg, ents, lp


# ------------------------------------------------------------------ THE REFERENCE MODEL
def parse_payload(p):
    amp = (p[0] << 8) | p[1]
    ns = p[2]
    sc = [p[3 + 16 * s: 3 + 16 * s + 16] for s in range(ns)]
    k = 3 + 16 * ns
    n = (p[k] << 8) | p[k + 1]
    k += 2
    song = []
    for i in range(n):
        e = p[k + 8 * i: k + 8 * i + 8]
        song.append(dict(rest=e[0] & 1, scene=e[1] & 15, inc=(e[2] << 16) | (e[3] << 8) | e[4],
                         dur=(e[5] << 16) | (e[6] << 8) | e[7]))
    return amp, sc, song


def model(ents, lp, payload, npass, mf=0):
    """pe_bench_song, in Python, on the feed's push order: entries 0..N-1, then LP..N-1 per pass ->
    (I2S bytes, DMX bytes, per DMX frame the I2S frame count at its latch). Bit for bit the RTL's
    rules: the byte from the state BEFORE the push's side effect; an advance (sel bit 1; mf 5: bit
    0) adds inc and counts dur down, loading the next entry (wrapping) at 0; C0 latches the scene."""
    amp, sc, song = parse_payload(payload)
    ns = len(sc)
    e = song[0]
    left, inc, rest, scene = e["dur"], e["inc"], e["rest"], e["scene"]
    acc, idx, cur, frames = 0, 0, 0, 0
    oi, od, lat = bytearray(), bytearray(), []
    seq = [x for x in ents if not x["mark"]]
    order = seq + seq[lp:] * npass
    for x in order:
        if x["syn"]:
            s = x["byte"]
            if not s & 0x80:
                v = 0 if rest else ((-amp) & 0xFFFF if acc & 0x800000 else amp)
                b = (v & 0xFF) if s & 1 else (v >> 8)
            elif s & 0x40:
                b = 0
            else:
                b = sc[cur][s & 15] if cur < ns else 0
        else:
            b = x["byte"]
        (oi if x["q"] == 0 else od).append(b)
        if x["syn"]:
            s = x["byte"]
            if not s & 0x80 and (s & 1 if mf == 5 else s & 2):
                acc = (acc + inc) & 0xFFFFFF
                frames += 1
                if left == 1:
                    idx = 0 if idx + 1 >= len(song) else idx + 1
                    e = song[idx]
                    left, inc, rest, scene = e["dur"], e["inc"], e["rest"], e["scene"]
                else:
                    left -= 1
            elif s & 0xC0 == 0xC0:
                cur = scene
                lat.append(frames)
    return bytes(oi), bytes(od), lat


# ------------------------------------------------------------------ the songs
def song_excerpt():
    """THE SIMULATION EXCERPT: the melody's last bar of phrase 7 (a slurred eighth run C5~ B4~ A4~
    B4, then G#4 detached: tone->tone x3, tone->rest, rest->tone), the final A4 whole note (strobe)
    and the first two notes of phrase 1 (red), as one song table, at 1/20 of the real lengths
    (pitches, level, gap rule real): 10 beats = 0.25 s, then the table WRAPS to its first entry
    (red -> amber). Scenes amber -> strobe -> red -> (wrap) amber."""
    P = M.PHRASES
    ph = [("amber", P[6][1][4:]), ("strobe", P[7][1]), ("red", P[0][1][:2])]
    return ph, 1.0 / 20


SONGS = {"excerpt": song_excerpt, "head": lambda: (None, 1.0)}


# ------------------------------------------------------------------ THE SONG JUDGE (frames)
def frames_of(i2s):
    """I2S bytes -> per frame (L, R) as signed ints"""
    a = np.frombuffer(i2s[: len(i2s) // 4 * 4], dtype=np.uint8).reshape(-1, 4).astype(np.int32)
    lr = np.stack([(a[:, 0] << 8) | a[:, 1], (a[:, 2] << 8) | a[:, 3]], axis=1)
    return np.where(lr >= 0x8000, lr - 0x10000, lr)


def pitch(levels):
    """the square's frequency (Hz) from its edges: a least-squares line through the edge frames
    (rising and falling alternate at the half periods) -> half period; None if < 3 edges"""
    s = np.sign(levels)
    ed = np.flatnonzero(s[1:] != s[:-1]) + 1
    if len(ed) < 3:
        return None, len(ed)
    k = np.arange(len(ed))
    half = np.polyfit(k, ed.astype(float), 1)[0]
    return FS / (2 * half), len(ed)


def judge_song(fr, dmx, lat, song_tbl, amp, scenes, kind, t0_s=0.0, tdmx0_s=None, label=""):
    """the musical checks on decoded frames `fr` [(L, R)] and DMX frames `dmx` [[41 bytes]]:
      * every frame L == R (no torn frame) and its sample in {0, +amp, -amp};
      * every song entry's frames: a REST all 0; a tone all +-amp and its pitch (edge fit) within
        CENTS_TOL[kind] of the note's equal-temperament target;
      * every note's start frame within BOUND_US of its beat (frames x 1248 cycles from frame 0),
        and every onset after a rest SEEN in the waveform at exactly the table's frame;
      * every DMX frame: start code 0, channels == one scene of the table, slots 8-40 == 0; the scene
        of frame j == the entry playing at its latch; each light change's first frame within
        LIGHT_MS after its phrase's beat (when tdmx0_s, the wire time of DMX frame 0, is known).
    -> (problems, report dict)"""
    p, rep = [], dict(notes=[], lights=[])
    n = len(fr)
    torn = np.flatnonzero(fr[:, 0] != fr[:, 1])
    if len(torn):
        p.append("%s%d torn frames (L != R), first at frame %d" % (label, len(torn), torn[0]))
    lv = fr[:, 0]
    bad = np.flatnonzero((lv != 0) & (lv != amp) & (lv != -amp))
    if len(bad):
        p.append("%s%d frames with a sample not in {0, +-amp}, first %d = %d" % (label, len(bad), bad[0], lv[bad[0]]))
    f0, worst_c, worst_b, nchk = 0, 0.0, 0.0, 0
    for k, e in enumerate(song_tbl):
        f1 = f0 + e["dur"]
        if f1 > n:
            break
        seg = lv[f0:f1]
        if e["rest"]:
            if np.any(seg != 0):
                p.append("%sentry %d (rest at frame %d): %d frames not silent" % (label, k, f0, int(np.sum(seg != 0))))
            if f1 < n and k + 1 < len(song_tbl) and lv[f1] == 0 and not song_tbl[k + 1]["rest"]:
                p.append("%sentry %d: the onset after the rest is not at frame %d" % (label, k + 1, f1))
        else:
            if np.any((seg != amp) & (seg != -amp)):
                p.append("%sentry %d (%s at frame %d): silent / odd frames inside the tone" % (label, k, e["note"], f0))
            f, ned = pitch(seg)
            c = 1200 * math.log2(f / e["f"]) if f else None
            ideal = 1200 * math.log2(e["inc"] * FS / (1 << 24) / e["f"])
            t_err = (f0 * FRAME / CLK - e["beat0"] * 60.0 / M.BPM * e["scale"]) * 1e6
            worst_b = max(worst_b, abs(t_err))
            rep["notes"].append(dict(k=k, note=e["note"], beat=e["beat0"], frame=f0, frames=e["dur"],
                                     target_hz=round(e["f"], 3), meas_hz=round(f, 3) if f else None,
                                     cents=round(c, 3) if c is not None else None, inc_cents=round(ideal, 4),
                                     edges=ned, start_err_us=round(t_err, 2), slur=e["slur"]))
            nchk += 1
            if c is None or abs(c) > CENTS_TOL[kind]:
                p.append("%sentry %d (%s): %s cents off (tol %.1f)" % (label, k, e["note"], None if c is None else round(c, 2), CENTS_TOL[kind]))
            else:
                worst_c = max(worst_c, abs(c))
            if abs(t_err) > BOUND_US:
                p.append("%sentry %d (%s): starts %.1f us off its beat (tol %.1f)" % (label, k, e["note"], t_err, BOUND_US))
        f0 = f1
    rep.update(tone_entries_checked=nchk, worst_cents=round(worst_c, 3), worst_start_us=round(worst_b, 2),
               frames=n)
    # ---- DMX ----
    # the entry playing at frame f
    starts = np.cumsum([0] + [e["dur"] for e in song_tbl])
    per = int(starts[-1])
    def entry_at(f):
        return int(np.searchsorted(starts, f % per, side="right") - 1)
    want_sc, prev, changes = [], None, []
    for j, fl in enumerate(lat[: len(dmx)]):
        e = song_tbl[entry_at(fl)]
        want_sc.append(e["scene"])
    for j, fr41 in enumerate(dmx):
        if len(fr41) != NSLOT:
            continue
        s = want_sc[j] if j < len(want_sc) else None
        want = [0] + list(scenes[s][:7]) + [0] * (NSLOT - 8) if s is not None else None
        if fr41[0] != 0 or any(fr41[8:]):
            p.append("%sDMX frame %d: start code %02X / slots 8-40 not 0" % (label, j, fr41[0]))
        if want is not None and list(fr41) != want:
            got = next((LIGHTS[i] for i, sc in enumerate(scenes) if [0] + list(sc[:7]) + [0] * (NSLOT - 8) == list(fr41)), "no scene")
            p.append("%sDMX frame %d: %s, want %s" % (label, j, got, LIGHTS[s]))
        if s != prev:
            changes.append((j, s))
            prev = s
    # each change's beat: the first entry of the new scene
    for j, s in changes[1:]:
        fl = lat[j]
        k = entry_at(fl)
        while k > 0 and song_tbl[k - 1]["scene"] == s:
            k -= 1
        cyc = fl - (fl % per) + int(starts[k])                 # that entry's start frame (this pass)
        d = dict(dmx_frame=j, light=LIGHTS[s], phrase_frame=cyc, pass_=fl // per, beat=song_tbl[k]["beat0"])
        if tdmx0_s is not None:
            beat_t = t0_s + cyc * FRAME / CLK
            seen_t = tdmx0_s + j * DMX_PERIOD / CLK + (M.BREAK + M.MAB + 8 * SLOT) / CLK
            d["delay_ms"] = round((seen_t - beat_t) * 1e3, 3)
            if not 0 <= seen_t - beat_t <= LIGHT_MS / 1e3:
                p.append("%slight %s (DMX frame %d) seen %.3f ms after its beat (window 0..%.3f)"
                         % (label, LIGHTS[s], j, (seen_t - beat_t) * 1e3, LIGHT_MS))
        rep["lights"].append(d)
    rep.update(dmx_frames=len(dmx), light_changes=len(changes) - 1)
    return p, rep


def song_table(phrases, scale):
    t = M.song(phrases, scale)
    for e in t:
        e["scale"] = scale
    return t


# ------------------------------------------------------------------ the arms
def arm_engine(work, mf=0, extra_pass=300):
    cfg, ents, lp = load_prog()
    payload = read_hex(os.path.join(PROG, cfg["song"]))
    tbl = song_table(None, 1.0)
    per_frames = sum(e["dur"] for e in tbl)
    ni = sum(1 for e in ents[lp:] if not e["mark"] and e["q"] == 0)
    npass = int(math.ceil(per_frames * 4 / ni)) + extra_pass          # the whole piece + the wrap
    ordp = os.path.join(work, "order.hex")
    with open(ordp, "w") as fh:
        for e in ents:
            if e["mark"]:
                continue
            kd = (0 if e["syn"] else 3) if e["q"] == 0 else (1 if e["syn"] else 2)
            fh.write("%02x\n%02x\n" % (kd, e["byte"]))
    songp = os.path.join(PROG, cfg["song"])
    vvp = os.path.join(work, "tb_glue_song_mf%d.vvp" % mf)
    r = subprocess.run(["iverilog", "-g2012", "-I", ROOT, "-o", vvp, "-s", "tb_glue_song",
                        "-Ptb_glue_song.MF=%d" % mf, os.path.join(HERE, "tb_glue_song.v"),
                        os.path.join(ROOT, "fpga", "rtl", "pe_bench_core.v")],
                       cwd=ROOT, capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(r.stdout + r.stderr)
    oi, od = os.path.join(work, "eng_i2s_mf%d.bin" % mf), os.path.join(work, "eng_dmx_mf%d.bin" % mf)
    nord = sum(1 for e in ents if not e["mark"])
    t0 = time.time()
    r = subprocess.run(sim_run.vvp(["-n", vvp, "+SONG=%s" % songp, "+SONGN=%d" % len(payload),
                                    "+ORD=%s" % ordp, "+ORDN=%d" % nord, "+LP=%d" % lp, "+NPASS=%d" % npass,
                                    "+OUTI=%s" % oi, "+OUTD=%s" % od], images=[]),
                       cwd=ROOT, capture_output=True, text=True)
    dt = time.time() - t0
    print("  engine RTL: %s (%.0f s, %d passes)" % (r.stdout.strip().splitlines()[-2:] if r.stdout else r.stderr[-300:], dt, npass))
    ri, rd = open(oi, "rb").read(), open(od, "rb").read()
    mi, md, lat = model(ents, lp, payload, npass, mf=0)
    p = []
    # 1. the RTL == the reference model (mf 0's model: the must-fire's RTL must differ)
    for nm, a, b in (("I2S", ri, mi), ("DMX", rd, md)):
        if a != b:
            k = next((i for i in range(min(len(a), len(b))) if a[i] != b[i]), min(len(a), len(b)))
            p.append("engine RTL %s bytes != the model's (%d vs %d bytes; first difference at byte %d)" % (nm, len(a), len(b), k))
    print("  RTL vs model: I2S %d bytes, DMX %d bytes: %s" % (len(ri), len(rd), "EQUAL" if not p else "DIFFER"))
    # 2. the musical checks on the RTL's bytes (the frame grid from frame 0; DMX in 41-byte frames)
    fr = frames_of(ri)
    dmx = [rd[i:i + NSLOT] for i in range(0, len(rd) // NSLOT * NSLOT, NSLOT)]
    amp, sc, _s = parse_payload(payload)
    # the wire times (from the full-chip head arm when it ran: frame 0 and DMX frame 0)
    tw = load_times(work)
    jp, rep = judge_song(fr, dmx, lat, tbl, amp, sc, "full", tw.get("t0_s", 0.0), tw.get("tdmx0_s"), "")
    # THE WRAP: the song table's last entry -> entry 0. The second pass judged as the first (its
    # entries' lengths, pitches, silences and start frames, counted from the wrap frame), the
    # phase accumulator running on across the wrap (no reset)
    wrap = fr[per_frames:]
    wp, wr = judge_song(wrap, [], [], tbl, amp, sc, "full", 0.0, None, "after the wrap: ")
    jp += wp
    rep["wrap"] = dict(entries_checked=wr["tone_entries_checked"], worst_cents=wr["worst_cents"],
                       worst_start_us=wr["worst_start_us"], first=wr["notes"][:3])
    rep.update(rtl_vs_model="EQUAL" if not p else "DIFFER", passes=npass, wall_s=round(dt, 1),
               piece_frames=per_frames, piece_s=per_frames * FRAME / CLK,
               wrap_frames_checked=int(len(wrap)), wire_times=tw)
    return p + jp, rep


def load_times(work):
    f = os.path.join(work, "wire_times.json")
    return json.load(open(f)) if os.path.isfile(f) else {}


def i2s_rx(d):
    """I2S from the dump (board 0 BCLK, 1 SD, 2 WS), run_i2s.receive's rule: SD at each BCLK rise;
    a WS change ends the word with THIS bit -> [(ws, word, rise index)], the rises, WS edge cycles"""
    bclk, sd, ws = d & 1, (d >> 1) & 1, (d >> 2) & 1
    rises = np.flatnonzero((bclk[1:] == 1) & (bclk[:-1] == 0)) + 1
    s, w = sd[rises], ws[rises]
    out, cur, started, ws_cur = [], 0, False, None
    nbit = 0
    wch = np.flatnonzero(w[1:] != w[:-1]) + 1
    wset = set(wch.tolist())
    for i in range(len(rises)):
        if started:
            cur = (cur << 1) | int(s[i]); nbit += 1
        if i in wset:
            if started and nbit == 16:
                out.append((ws_cur, cur & 0xFFFF, int(rises[i])))
            cur, nbit, ws_cur, started = 0, 0, int(w[i]), True
    wse = np.flatnonzero(ws[1:] != ws[:-1]) + 1
    return out, rises, wse


def dmx_rx(d, pin=4):
    """DMX frames from the dump (board pin 4): per BREAK, run_dmx.read_wire on that frame's slice
    -> [(break cycle, break len, mab, [bytes], worst edge, problems)]"""
    import run_dmx as D
    v = ((d >> pin) & 1).astype(np.uint8)
    e = np.flatnonzero(v[1:] != v[:-1]) + 1
    out = []
    lows = [(int(a), int(b - a)) for a, b in zip(e[:-1], e[1:]) if v[a] == 0]
    brks = [(a, n) for a, n in lows if n > 2 * SLOT]
    tmp = os.environ.get("GLUE_WORK", ".")
    for k, (b0, bl) in enumerate(brks):
        end = brks[k + 1][0] if k + 1 < len(brks) else len(v)
        if end - b0 < bl + M.MAB + NSLOT * SLOT:
            continue
        sl = os.path.join(tmp, "_dmxslice.bin")
        with open(sl, "wb") as fh:
            fh.write(bytes([2]) * 4 + (v[max(0, b0 - 1):end] << 1).tobytes())
        brk, mab, slots, pp = D.read_wire(sl, nslots=NSLOT)
        os.remove(sl)
        out.append((b0, bl, mab, [b for _t, b, _w in slots], max((w for _t, _b, w in slots), default=99), pp))
    return out, brks


def arm_chip(work, name, mf=0, cycles=None, prog=PROG):
    import run_dmx as D
    cfg, ents, lp = load_prog(prog)
    phrases, scale = SONGS[name]()
    tbl = song_table(phrases, scale)
    payload = M.payload(tbl)
    per_frames = sum(e["dur"] for e in tbl)
    if cycles is None:
        cycles = int(per_frames * FRAME * 1.08) if name == "excerpt" else 1300000
    songp = os.path.join(work, "song_%s.hex" % name)
    with open(songp, "w") as fh:
        fh.write("".join("%02x\n" % b for b in payload))
    vvp = os.path.join(work, "tb_bench_core_mf%d.vvp" % mf)
    if not os.path.isfile(vvp):
        import t0_common as T
        r = subprocess.run(["iverilog", "-g2012", "-I", ROOT, "-o", vvp, "-s", "tb_bench_core",
                            "-Ptb_bench_core.MF=%d" % mf, "fpga/sim/tb_bench_core.v", "fpga/rtl/pe_bench_core.v",
                            "test/ds18b20_model.v"] + T.RTL, cwd=ROOT, capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError(r.stdout + r.stderr)
    MODES = {"OFF": 0, "IN": 1, "PP": 2, "OD": 3}
    table = [((MODES[m] & 3) << 4) | (pn & 0xF) for m, pn in cfg["table"]]
    dump = os.path.join(work, "chip_%s_mf%d.bin" % (name, mf))
    # the exported program's image, copied into this run's scratch and registered (test/sim_run.py
    # SCRATCH_GENERATORS["run_glue_song"]): the helper runs only universe images or images with this
    # run's provenance, and the export under progs/ is neither -- the copy is byte for byte the export
    imgp = os.path.join(work, "glue_song_%s_mf%d.hex" % (name, mf))
    with open(os.path.join(prog, "image.hex"), "rb") as fh:
        img_bytes = fh.read()
    with open(imgp, "wb") as fh:
        fh.write(img_bytes)
    sim_run.scratch_image("run_glue_song", imgp)
    plus = ["+IMG=%s" % imgp, "+FEED=%s" % os.path.join(prog, "feed.hex"),
            "+FEEDN=%d" % len(ents), "+RUNCYC=%d" % cycles, "+LOOP=1", "+DUMP=%s" % dump,
            "+SONG=%s" % songp, "+SONGN=%d" % len(payload)] + ["+T%d=%02x" % (i, b) for i, b in enumerate(table)]
    t0 = time.time()
    r = subprocess.run(sim_run.vvp(["-n", vvp] + plus, images=[imgp]),
                       cwd=ROOT, capture_output=True, text=True)
    dt = time.time() - t0
    out = r.stdout + r.stderr
    with open(os.path.join(work, "chip_%s_mf%d.out" % (name, mf)), "w") as fh:
        fh.write(out)
    lines = [l for l in out.splitlines() if l.startswith(("  ", "STATUS", "LOOP-STOPPED", "BENCH-", "*** ", "DUMPN"))]
    for l in lines:
        print("   | " + l.strip())
    p = []
    if "BENCH-CORE: ok" not in out:
        p.append("bench: no BENCH-CORE: ok (%s)" % "; ".join(l for l in out.splitlines() if "BENCH-FAIL" in l)[:300])
    d = np.fromfile(dump, dtype=np.uint8)
    print("  chip run: %d cycles dumped in %.0f s (%.0f cycles/s)" % (len(d), dt, len(d) / max(dt, 1)))
    # ---- I2S from the wire ----
    words, rises, wse = i2s_rx(d)
    bper = np.diff(rises)
    wdiff = np.diff(wse)
    rep = dict(cycles=int(len(d)), wall_s=round(dt, 1), words=len(words))
    if len(bper) and (bper.min() != BCLK or bper.max() != BCLK):
        p.append("BCLK periods %s, want all %d" % (sorted(set(bper.tolist()))[:6], BCLK))
    # WS: I2STone.receiver_judge's rule (the proven one) -- every WS change inside the LSB's low
    # phase, 1 .. SLOTS[0] + SLOTS[1] - 1 cycles after the BCLK fall before it -- plus the cadence:
    # after the first, every WS edge WORD +- 2 cycles after the previous (the engine's dispatch
    # jitter between the two lanes is a cycle or two; a lost or extra word would be +- 624)
    bclk = d & 1
    falls = np.flatnonzero((bclk[1:] == 0) & (bclk[:-1] == 1)) + 1
    fi = np.searchsorted(falls, wse, side="right") - 1
    ok_f = fi >= 0
    woff = wse[ok_f] - falls[fi[ok_f]]
    lo = BP.AvTone.SLOTS[0] + BP.AvTone.SLOTS[1]
    if len(woff) == 0 or woff.min() < 1 or woff.max() > lo - 1:
        p.append("WS changes %s..%s cycles after a BCLK fall, want inside the low phase 1..%d"
                 % (woff.min() if len(woff) else None, woff.max() if len(woff) else None, lo - 1))
    late = wdiff[1:]
    badw = np.flatnonzero(np.abs(late - WORD) > 2)
    if len(badw):
        p.append("WS: %d edges not %d +- 2 cycles after the previous (first %d at edge %d)"
                 % (len(badw), WORD, int(late[badw[0]]), int(badw[0]) + 2))
    rep.update(bclk_periods=sorted(set(bper.tolist())), ws_intervals_after_first=sorted(set(late.tolist())),
               ws_first_interval=int(wdiff[0]) if len(wdiff) else None,
               ws_offset_range=[int(woff.min()), int(woff.max())] if len(woff) else None, ws_edges=int(len(wse)))
    mi, md, lat = model(ents, lp, payload, 2 + int(cycles // DMX_PERIOD) + 2, mf=0)
    mw = [(mi[2 * k] << 8) | mi[2 * k + 1] for k in range(len(mi) // 2)]
    gw = [w for _ws, w, _t in words]
    # align: the first decoded word is model word k0 (a receiver starts at the second word)
    k0s = [k for k in range(0, 8) if mw[k:k + len(gw)] == gw]
    if len(k0s) != 1:
        best = min(range(8), key=lambda k: sum(1 for a, b in zip(mw[k:], gw) if a != b))
        nb = sum(1 for a, b in zip(mw[best:], gw) if a != b)
        p.append("I2S: the wire's %d words match the model at %d offsets %s (want exactly 1; best %d with %d differences)"
                 % (len(gw), len(k0s), k0s, best, nb))
        k0 = best
    else:
        k0 = k0s[0]
    wsok = all(ws == (k0 + i) % 2 for i, (ws, _w, _t) in enumerate(words))
    if not wsok:
        p.append("I2S: a word on the wrong channel (WS)")
    # frame 0's wire time: word k0 ends at words[0]'s rise; it started 16 bits before
    t_word0 = words[0][2] - 15 * BCLK - (k0 * WORD)
    rep.update(model_word_offset=k0, i2s_matches_model=bool(len(k0s) == 1), frame0_cycle=int(t_word0))
    # ---- DMX from the wire ----
    os.environ["GLUE_WORK"] = work
    frs, brks = dmx_rx(d)
    btb = sorted(set(np.diff([b for b, _n in brks]).tolist()))
    # (12-22) the lane's period is the program's 119,808; the BREAK's start carries the engine's
    # dispatch jitter (+-1 measured, the old glue + board-proven av_jump too): +- 2 cycles, as WS
    if any(abs(x - DMX_PERIOD) > 2 for x in btb):
        p.append("DMX break-to-break %s, want %d +- 2" % (btb, DMX_PERIOD))
    if btb and min(btb) / CLK < 1.204e-3:
        p.append("DMX break-to-break < 1.204 ms")
    ns = 1e9 / CLK
    mdx = [list(md[i:i + NSLOT]) for i in range(0, len(md) // NSLOT * NSLOT, NSLOT)]
    # align: the wire's first whole frame is model frame k0d (the lane's first BREAK starts low at
    # the release, with no fall before it, so the reader may start at the second)
    # The offset is fixed by TIME (frame k's BREAK starts ~k x 119,808 after the release; a scene-only
    # check is ambiguous while every frame is the same light), then the content must match there.
    gotf = [g for _b, _l, _m, g, _w, _p in frs]
    k0d = int(round(frs[0][0] / DMX_PERIOD)) if frs else 0
    if frs and abs(frs[0][0] - k0d * DMX_PERIOD) > SLOT:
        p.append("DMX: the first whole frame's BREAK at %d is not on the lane's 119,808 grid" % frs[0][0])
    if mdx[k0d:k0d + len(gotf)] != gotf:
        p.append("DMX: the wire's %d frames != the model's from frame %d" % (len(gotf), k0d))
    worst = 0.0
    for j, (b0, bl, mab, got, w, pp) in enumerate(frs):
        p += ["DMX frame %d: %s" % (j, x) for x in pp]
        if bl * ns < D.E111_NS["break"]:
            p.append("DMX frame %d: BREAK %.1f us < 92" % (j, bl / 60))
        if mab * ns < D.E111_NS["mab"]:
            p.append("DMX frame %d: MAB %.1f us < 12" % (j, mab / 60))
        if w > D.TOL:
            p.append("DMX frame %d: an edge %.1f cycles off the grid (> %.1f)" % (j, w, D.TOL))
        worst = max(worst, w)
        if j + k0d >= len(mdx) or got != mdx[j + k0d]:
            p.append("DMX frame %d: %s != the model's %s" % (j, got[:8], mdx[j + k0d][:8] if j + k0d < len(mdx) else None))
    mabs = [m for _b, _l, m, _g, _w, _p in frs]
    brls = [l for _b, l, _m, _g, _w, _p in frs]
    rep.update(mab_min_cycles=min(mabs) if mabs else None, mab_max_cycles=max(mabs) if mabs else None,
               mab_min_us=round(min(mabs) / 60, 3) if mabs else None, mab_max_us=round(max(mabs) / 60, 3) if mabs else None,
               break_min_cycles=min(brls) if brls else None, break_max_cycles=max(brls) if brls else None)
    print("  DMX MAB over %d frames: %s..%s cycles (%s..%s us); BREAK %s..%s cycles; btb %s"
          % (len(mabs), rep["mab_min_cycles"], rep["mab_max_cycles"], rep["mab_min_us"], rep["mab_max_us"],
             rep["break_min_cycles"], rep["break_max_cycles"], btb))
    rep.update(dmx_frames=len(frs), dmx_btb=btb, dmx_worst_edge=worst, dmx_model_offset=k0d,
               break_us=round(frs[0][1] / 60, 2) if frs else None, mab_us=round(frs[0][2] / 60, 2) if frs else None,
               dmx0_cycle=int(brks[0][0]) if brks else None)
    # ---- the musical checks on the WIRE's frames ----
    n = (len(gw) // 2) * 2
    wl = np.array(gw[:n], dtype=np.int32)
    wl = np.where(wl >= 0x8000, wl - 0x10000, wl)
    # whole frames from frame ceil(k0/2): if k0 is odd the first word is a right word
    s0 = k0 % 2
    wl = wl[s0: s0 + (len(wl) - s0) // 2 * 2].reshape(-1, 2)
    f_first = (k0 + s0) // 2
    fr = np.vstack([np.zeros((f_first, 2), dtype=np.int32) + 0, wl]) if f_first else wl
    if f_first:                                      # the frames before the first whole word: the model's
        mfr = frames_of(mi)[:f_first]
        fr[:f_first] = mfr
    amp, sc, _s = parse_payload(payload)
    t0_s = t_word0 / CLK
    tdmx_first = frs[0][0] / CLK if frs else None            # the wire time of model DMX frame k0d
    jp, jr = judge_song(fr, gotf, lat[k0d:], tbl, amp, sc, "scaled" if scale < 1 else "full",
                        t0_s, tdmx_first, "wire: ")
    tdmx0 = (frs[0][0] - k0d * DMX_PERIOD) / CLK if frs else None
    if name == "head":
        jp = [x for x in jp if "light" not in x]         # the head has no light change
    p += jp
    rep.update(song=jr, song_frames=per_frames)
    if name == "excerpt" and len(fr) < per_frames + 100:
        p.append("the run ended before the song table's wrap (%d frames < %d)" % (len(fr), per_frames))
    if name in ("head", "excerpt") and mf == 0:
        with open(os.path.join(work, "wire_times.json"), "w") as fh:
            json.dump(dict(t0_s=t0_s, tdmx0_s=tdmx0, frame0_cycle=int(t_word0),
                           dmx0_cycle=int(frs[0][0] - k0d * DMX_PERIOD) if frs else None, from_arm=name), fh)
    if not os.environ.get("GLUE_KEEP"):
        os.remove(dump)
    return p, rep


def arm_neg(work):
    """the checker's own negatives on the model's full piece (each must be RED)"""
    cfg, ents, lp = load_prog()
    payload = read_hex(os.path.join(PROG, cfg["song"]))
    tbl = song_table(None, 1.0)
    per = sum(e["dur"] for e in tbl)
    ni = sum(1 for e in ents[lp:] if not e["mark"] and e["q"] == 0)
    npass = int(math.ceil(per * 4 / ni)) + 2
    amp, sc, _s = parse_payload(payload)
    tw = load_times(work)
    res = []

    def run(label, pay=None, tb=None, fr_edit=None, dmx_edit=None, lat_edit=None):
        mi, md, lat = model(ents, lp, pay or payload, npass)
        fr = frames_of(mi)
        dmx = [list(md[i:i + NSLOT]) for i in range(0, len(md) // NSLOT * NSLOT, NSLOT)]
        if fr_edit:
            fr_edit(fr)
        if dmx_edit:
            dmx_edit(dmx)
        if lat_edit:
            lat = lat_edit(lat)
        p, _r = judge_song(fr, dmx, lat, tb or tbl, amp, sc, "full", tw.get("t0_s", 0.0), tw.get("tdmx0_s"), "")
        res.append((label, p))
        print("  %-44s %s" % (label, "RED as wanted: " + p[0][:90] if p else "*** SURVIVED (judge passed)"))

    run("control: the real song (must PASS)")
    # a note 3 cents sharp
    t2 = [dict(e) for e in tbl]
    k = next(i for i, e in enumerate(t2) if e["note"] == "E5")
    t2[k]["inc"] = int(round(t2[k]["inc"] * 2 ** (3 / 1200)))
    run("detuned E5 +3 cents", pay=M.payload(t2))
    # one boundary 2 frames late (the next entry 2 shorter, total unchanged)
    t3 = [dict(e) for e in tbl]
    t3[4]["dur"] += 2
    t3[5]["dur"] -= 2
    run("boundary 2 frames late", pay=M.payload(t3))
    # a light change one DMX frame early (a scene from the next phrase in a frame)
    def early(dmx):
        j = next(j for j in range(1, len(dmx)) if dmx[j][1:8] != dmx[j - 1][1:8])
        dmx[j - 1] = list(dmx[j])
    run("light change one DMX frame early", dmx_edit=early)
    def torn(fr):
        fr[5000, 1] = -fr[5000, 1]
    run("one torn I2S frame (R inverted)", fr_edit=torn)
    ok = not res[0][1] and all(p for _l, p in res[1:])
    return ([] if ok else ["neg: %s" % [l for l, p in res if bool(p) == (l.startswith("control"))]]), \
        dict(results=[(l, p[:1]) for l, p in res])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("arm", choices=["engine", "chip", "neg"])
    ap.add_argument("song", nargs="?", default="excerpt")
    ap.add_argument("--mf", type=int, default=0)
    ap.add_argument("--cycles", type=int, default=None)
    ap.add_argument("--work", required=True)
    ap.add_argument("--report", default=None)
    ap.add_argument("--prog", default=PROG, help="the exported program dir (default progs/av_melody)")
    ap.add_argument("--tag", default="", help="a suffix for the report's name")
    ap.add_argument("--must-fire-mab", action="store_true",
                    help="(12-22) a MAB must-fire variant: the arm passes only if a frame's MAB check is RED")
    a = ap.parse_args()
    os.makedirs(a.work, exist_ok=True)
    tag = a.arm + ("_" + a.song if a.arm == "chip" else "") + ("_mf%d" % a.mf if a.mf else "") + a.tag
    t0 = time.time()
    if a.arm == "engine":
        p, rep = arm_engine(a.work, a.mf)
    elif a.arm == "chip":
        p, rep = arm_chip(a.work, a.song, a.mf, a.cycles, a.prog)
    else:
        p, rep = arm_neg(a.work)
    rep["problems"] = p[:40]
    rep["n_problems"] = len(p)
    with open(a.report or os.path.join(a.work, "report_%s.json" % tag), "w") as fh:
        json.dump(rep, fh, indent=1, default=str)
    for x in p[:12]:
        print("  *** " + x)
    if a.must_fire_mab:
        red = [x for x in p if "MAB" in x]
        print("SONG-ARM %s: %s (%d MAB problems of %d, %.0f s)" % (tag, "MUST-FIRE RED as wanted (MAB)" if red
              else "*** MUST-FIRE SURVIVED (no MAB problem)", len(red), len(p), time.time() - t0))
        return 0 if red else 1
    if a.mf:
        print("SONG-ARM %s: %s (%d problems, %.0f s)" % (tag, "MUST-FIRE RED as wanted" if p else "*** MUST-FIRE SURVIVED", len(p), time.time() - t0))
        return 0 if p else 1
    print("SONG-ARM %s: %s (%d problems, %.0f s)" % (tag, "PASSED" if not p else "FAILED", len(p), time.time() - t0))
    return 0 if not p else 1


if __name__ == "__main__":
    sys.exit(main())
