"""t0_common -- the shared driver of the Track 0 protocol gates (test/run_swd.py,
test/run_jtag.py, test/run_ps2.py): the image's parked lanes, the static checks every
image passes, the bench build and run on test/tb_t0.v, and sigrok.

It has no verdict of its own; each runner judges its own lines. It exists so the three
runners share ONE bench driver and ONE sigrok call instead of three copies.

sigrok: `$SIGROK_CLI` (default `sigrok-cli`), natively on Linux (CI pins 0.7.2 /
libsigrokdecode 0.5.3), through WSL elsewhere -- the same contract as test/run_recert.py:
a missing tool is a non-zero return code, which every runner reads as RED, never as "no
annotations".
"""
from __future__ import annotations

import os
import re
import shlex
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "model")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import pe_isa as I                      # noqa: E402
import sim_run                          # noqa: E402
import clock                            # noqa: E402
from toolchain import banner, tool      # noqa: E402

BENCH, TOP = "test/tb_t0.v", "tb_t0"
RTL = ["src/pe_engine.v", "src/pe_store.v", "src/project.v"]
D_STAR = 20
SIM_TIMEOUT_S = 600


def headers(lane0, used):
    """lane 0's header bytes + four PARKED lanes, each open-drain on its own `uio` pin
    (its own clock: the load rule), on pins the protocol does not use. `lane0` is
    (pin, clkpin, mode, t, flags, dsched, dtol, order); the base and the park word are
    filled by `image`."""
    free = [p for p in range(I.N_UIO) if p not in used and p != 7]
    if len(free) < I.N_LANES - 1:
        raise ValueError("not enough free uio pins to park four lanes")
    return lane0, free[:I.N_LANES - 1]


def image(prog, lane0, used):
    """prog: lane 0's words (bytes). A parked REARM is appended as the park word."""
    l0 = I.ACT_BASE
    words = list(prog) + [I.act(I.OP_REARM, 0, 0, 500)]
    park = l0 + (len(words) - 1) * I.ACT_BYTES
    (pin, clk, mode, t, flags, ds, dt, order), pk = headers(lane0, used)
    hdrs = [I.hdr(pin, clk, mode, t, flags, ds, dt, l0, order=order)]
    hdrs += [I.hdr(p, p, 0, 500, 0, 200, 240, park) for p in pk]
    return I.join_image(hdrs, words)


def static_problems(img):
    """[problem]: pe_isa's structural refusals, and every timed word's delay >= D*
    (a delay-0 ARM is the one exception the ISA allows; LOOP / branch W >= 33)."""
    out = []
    for f in (I.loop_problems, I.branch_problems, I.unread_problems, I.pin_none_problems,
              I.arm_problems, I.drive_sample_problems, I.flag_word_problems,
              I.cmp_byte_problems):
        out += ["%s: %s" % (f.__name__, p) for p in f(img)]
    hdr0 = I.read_header(img, 0)
    nw = (len(img) - I.ACT_BASE) // I.ACT_BYTES
    for w in range(nw):
        a = I.ACT_BASE + w * I.ACT_BYTES
        x = I._unpack(I.ACT_FIELDS, img[a:a + I.ACT_BYTES], I.ACT_BYTES)
        d = I.dispatch_delay(x, hdr0)
        if x["op"] == I.OP_ARM and d == 0:
            continue
        if d < D_STAR:
            out.append("word %d (op %d): delay %d < D* = %d" % (w, x["op"], d, D_STAR))
    return out


def write(gen, tmp, name, img):
    """the full store to `tmp/name`, with this run's provenance (sim_run)."""
    p = os.path.join(tmp, name)
    I.write_image(p, img)
    sim_run.scratch_image(gen, p)
    return p


def _kill_tree(pid):
    """the child AND its children: sim_run's judge wrapper runs vvp as its own child, and
    killing only the wrapper left vvp running (measured 12-06, an orphan after a timeout)"""
    if os.name == "nt":
        subprocess.run(["taskkill", "/T", "/F", "/PID", str(pid)], capture_output=True)
    else:
        import signal
        try:
            os.killpg(os.getpgid(pid), signal.SIGKILL)
        except OSError:
            pass


def run(cmd, timeout=SIM_TIMEOUT_S):
    """subprocess.run's contract, with the whole process tree killed on a timeout"""
    kw = {} if os.name == "nt" else {"start_new_session": True}
    p = subprocess.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         text=True, encoding="utf-8", errors="replace", **kw)
    try:
        out, err = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        _kill_tree(p.pid)
        p.communicate()
        raise
    return subprocess.CompletedProcess(cmd, p.returncode, out, err)


#: the simulation's measured speed on this bench (~8,000 cycles a second, 12-06); a run is
#: given three times its expected wall time, and never less than SIM_TIMEOUT_S
SIM_CPS = 8000


def sim_timeout(ncyc):
    return max(SIM_TIMEOUT_S, 3 * ncyc // SIM_CPS)


def build(out, defines=()):
    """`defines`: an RTL must-fire (`M_*`, an `ifdef` already in src/) -- src/ is not edited"""
    banner("iverilog", "vvp")            # ruling V2: the log names the binaries
    r = run([tool("iverilog"), "-g2012", "-I", ROOT, "-o", out, "-s", TOP]
            + ["-D%s" % d for d in defines] + [BENCH] + RTL)
    if r.returncode != 0:
        raise RuntimeError("build %s failed: %s" % (out, (r.stdout + r.stderr)[-600:]))


def feed_args(feed):
    """+FN / +F0.. for TX queue 0's cycling pattern (host_feed.vh, up to 8 bytes here)"""
    if not feed:
        return []
    if len(feed) > 8:
        raise ValueError("tb_t0 feeds at most 8 bytes")
    return ["+FN=%d" % len(feed)] + ["+F%d=%02x" % (i, b) for i, b in enumerate(feed)]


def sim(vvp, img, ncyc, plus=(), feed=(), dump=None):
    args = [vvp, "+IMG=%s" % img, "+NCYC=%d" % ncyc] + feed_args(feed) + list(plus)
    if dump:
        args.append("+DUMP=%s" % dump)
    r = run(sim_run.vvp(args, images=[img]), timeout=sim_timeout(ncyc))
    out = r.stdout + r.stderr
    rx = [(int(c), int(d), int(ln)) for c, d, ln in re.findall(r"^RX (\d+) (\d+) (\d+)$", out, re.M)]
    f = re.search(r"^FLT cfg=(\d) ovr=(\d)$", out, re.M)
    cn = re.search(r"^CONTN (\d+)$", out, re.M)
    return {"out": out, "rx": rx, "flt": f.group(0) if f else "no FLT line",
            "cont": int(cn.group(1)) if cn else None, "end": "\nEND" in out,
            "fails": [l for l in out.splitlines() if l.lstrip().startswith("*** ")]}


def common_problems(res):
    """the run finished, no fault flag, no contention, no monitor FAIL"""
    p = []
    if not res["end"]:
        p.append("the bench did not finish")
    if res["flt"] != "FLT cfg=0 ovr=0":
        p.append("faults: " + res["flt"])
    if res["cont"] != 0:
        p.append("chip and peer drove one pin at once %s times" % res["cont"])
    if res["fails"]:
        p.append("monitor: " + res["fails"][0].strip())
    return p


def rx_lane0(res):
    return [d for _c, d, ln in res["rx"] if ln == 0]


def wsl_path(p):
    p = os.path.abspath(p).replace("\\", "/")
    if len(p) > 1 and p[1] == ":":
        return "/mnt/" + p[0].lower() + p[2:]
    return p


def sigrok(path, nch, decoder, ann=None):
    """sigrok-cli over a one-byte-per-cycle dump: `decoder` is the -P value, `ann` the
    -A value. -> (rc, [annotation lines])."""
    exe = os.environ.get("SIGROK_CLI", "sigrok-cli")
    argv = ["-i", path, "-I", "binary:numchannels=%d:samplerate=%d" % (nch, clock.hz()),
            "-P", decoder] + (["-A", ann] if ann else [])
    if os.name != "nt":
        try:
            r = subprocess.run([exe] + argv, cwd=ROOT, capture_output=True, text=True,
                               encoding="utf-8", errors="replace", timeout=SIM_TIMEOUT_S)
            rc, out = r.returncode, (r.stdout or "") + (r.stderr or "")
        except (OSError, subprocess.TimeoutExpired) as e:
            rc, out = 127, "%s: %s" % (exe, e)
    else:
        argv[1] = wsl_path(path)
        fd, wrap = tempfile.mkstemp(prefix="t0_sigrok_", suffix=".sh")
        with os.fdopen(fd, "w", encoding="ascii", newline="\n") as fh:
            fh.write("#!/bin/bash\n%s %s\n" % (exe, " ".join(shlex.quote(a) for a in argv)))
        try:
            r = subprocess.run(["wsl.exe", "-e", "bash", wsl_path(wrap)], capture_output=True,
                               text=True, encoding="utf-8", errors="replace",
                               env=dict(os.environ, MSYS_NO_PATHCONV="1"), timeout=SIM_TIMEOUT_S)
            rc, out = r.returncode, (r.stdout or "") + (r.stderr or "")
        except (OSError, subprocess.TimeoutExpired) as e:
            rc, out = 127, "wsl %s: %s" % (exe, e)
        finally:
            os.remove(wrap)
    return rc, [l.strip() for l in out.replace("\r", "").split("\n") if l.strip()]
