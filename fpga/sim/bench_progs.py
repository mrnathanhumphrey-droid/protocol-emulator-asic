"""bench_progs -- PROGRAMS ADAPTED TO THE REAL BENCH PARTS (audit PLAN_REDTEAM #1, 12-11).

The Track 0 programs (test/run_*.py, agent 3) were written against the Track 0 bench's simulated
peers (a 24C02-style memory with a one-byte pointer, a PHY at address 3 with ID 0141, a DS18B20
model's fixed ROM). The parts on Nathan's bench are different, so the programs here are the
bench's own: each is written from the PART's datasheet, runs through the switchboard simulation
(fpga/sim/run_bench_core.py, its arm judged by the program's protocol judge AND the part judge of
fpga/host/part_judges.py on the PC's bytes), and is exported by `fpga/host/bench.py export`.

Nothing in test/ or src/ is edited. The images are built with the Track 0 helpers (test/pe_isa,
test/t0_common, model/pe_proto) so every structural refusal of the ISA applies.

PROGRAMS
  i2cfram   MB85RC256V (Adafruit #1895, 7-bit address 0x50, a TWO-byte memory address):
            T1  write       S A0 a 00 a 10 a D0 a D1 a D2 a D3 a P
            T2  random read S A0 a 00 a 10 a Sr A1 a [D0] A [D1] A [D2] A [D3] N P
            then the lane PARKS (one pass; no repeat, no idle bytes). The four data bytes are
            the feed's DATA SLOTS: `bench.py run` writes fresh random bytes into them for every
            run (the push schedule of a master is the chip's own clock, independent of the
            bytes), so a read-back equal to them cannot be left over from an earlier run.
            Standard-mode, d = 302 (run_i2cread's, measured against UM10204 Table 10 there).
            Judge: the four ACK slots of T1's address phase + its 4 data ACKs + T2's 4 ACKs = 0;
            the four bytes read == the four written; sigrok `i2c` sees exactly the two
            transactions; UM10204 Standard-mode timing off the wire (run_i2cread.timing_judge).
"""
from __future__ import annotations

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _d in ("test", "model", os.path.join("fpga", "host")):
    if os.path.join(ROOT, _d) not in sys.path:
        sys.path.insert(0, os.path.join(ROOT, _d))
import pe_isa as I                      # noqa: E402
import pe_proto as P                    # noqa: E402
import t0_common as T                   # noqa: E402
import make_smoke_image as M            # noqa: E402


# ================================================================ I2C: MB85RC256V
class I2CFram:
    """the MB85RC256V write + random read (module docstring)"""
    GEN = "run_i2cread"                 # the image is an I2C master's: run_i2cread's generator id
    SDA, SCL = 2, 1
    D = M.D_SM_SHIPPABLE                # 302 at 60 MHz (Standard-mode, UM10204 t_LOW + jitter)
    DEV_W, DEV_R = 0xA0, 0xA1           # 1010 A2 A1 A0 = 1010 000 (the breakout's address pins low)
    ADDR = 0x0010                       # the FRAM word address (15 bits used; v1's address)
    NDATA = 4
    ACK_B, NACK_B = 0x00, 0xFF          # master ACK / NACK: only the MSB of a 1-bit SHIFT is sent
    #: the recording's data (any bytes: the master's pops do not depend on them)
    REC_DATA = (0x11, 0x22, 0x33, 0x44)
    NCYC = 160000                       # T1 + T2 at d = 302: 7 + 8 bytes x 9 bits x 2d + conditions

    @classmethod
    def actions(cls):
        m = P.I2C(cls.SDA, cls.SCL, cls.D, nc_count=0)
        a = m.transaction([("write", 3 + cls.NDATA)], loop=False)
        a += m.transaction([("write", 3), ("read", cls.NDATA)], loop=False)
        return a

    @classmethod
    def image(cls):
        ds, dt = I.d_fields(cls.D)
        lane0 = (cls.SDA, cls.SCL, 0, cls.D, 0, ds, dt, I.ORDER_MSB)
        # T.image appends the parked REARM: after T2 the lane parks (one pass)
        return T.image(P.words(cls.actions()), lane0, used={cls.SDA, cls.SCL})

    @classmethod
    def feed(cls, data=None):
        """the bytes popped, in order: one per SHIFT (8-bit or the master's 1-bit ACK/NACK)"""
        data = tuple(cls.REC_DATA if data is None else data)
        hi, lo = cls.ADDR >> 8, cls.ADDR & 0xFF
        return ([cls.DEV_W, hi, lo] + list(data)
                + [cls.DEV_W, hi, lo, cls.DEV_R] + [cls.ACK_B] * (cls.NDATA - 1) + [cls.NACK_B])

    @classmethod
    def data_positions(cls):
        """indices into `feed()` that are the data bytes D0..D3"""
        return list(range(3, 3 + cls.NDATA))

    @classmethod
    def rx_layout(cls):
        """the receives, in order: T1's 3 + NDATA ACK slots; T2's 3 ACK slots, the address+R ACK
        slot, then the NDATA bytes. -> (ack indices, data indices), total length"""
        n1 = 3 + cls.NDATA
        acks = list(range(n1)) + list(range(n1, n1 + 4))
        data = list(range(n1 + 4, n1 + 4 + cls.NDATA))
        return acks, data, n1 + 4 + cls.NDATA

    @classmethod
    def want_events(cls, data):
        hi, lo = cls.ADDR >> 8, cls.ADDR & 0xFF
        ev = ["Start", ("Address write", 0x50), "ACK", ("Data write", hi), "ACK",
              ("Data write", lo), "ACK"]
        for b in data:
            ev += [("Data write", b), "ACK"]
        ev += ["Stop", "Start", ("Address write", 0x50), "ACK", ("Data write", hi), "ACK",
               ("Data write", lo), "ACK", "Start repeat", ("Address read", 0x50), "ACK"]
        for i, b in enumerate(data):
            ev += [("Data read", b), "ACK" if i < len(data) - 1 else "NACK"]
        return ev + ["Stop"]

    @classmethod
    def sigrok_judge(cls, dump, data):
        """sigrok `i2c` on a dump with SCL = bit 0, SDA = bit 1: the whole write + read, once"""
        rc, lines = T.sigrok(dump, 2, "i2c:scl=0:sda=1", "i2c")
        if rc != 0:
            return ["sigrok-cli exited %d -- the foreign judge did not run: %s"
                    % (rc, " | ".join(lines[:3]))], []
        ev = []
        for l in lines:
            if not l.startswith("i2c-1:"):
                continue
            t = l.split(":", 1)[1].strip()
            mm = re.match(r"(Address write|Address read|Data write|Data read):\s*([0-9A-Fa-f]{2})$", t)
            if mm:
                ev.append((mm.group(1), int(mm.group(2), 16)))
            elif t in ("Start", "Stop", "ACK", "NACK", "Start repeat"):
                ev.append(t)
        want = cls.want_events(data)
        if ev[:len(want)] != want:
            k = next((i for i, (a, b) in enumerate(zip(ev, want)) if a != b), min(len(ev), len(want)))
            return ["sigrok i2c: event %d is %r, want %r (decoded %d events, want %d)"
                    % (k, ev[k] if k < len(ev) else None, want[k] if k < len(want) else None,
                       len(ev), len(want))], ev
        if len(ev) != len(want):
            return ["sigrok i2c: %d events after the write + read (want none: one pass, parked)"
                    % (len(ev) - len(want))], ev
        return [], ev


PROGRAMS = {"i2cfram": I2CFram}
