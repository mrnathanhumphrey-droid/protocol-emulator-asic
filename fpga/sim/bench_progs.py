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
                (12-13: then one more d of bus-free time: t_BUF ~10 us, margin for a 10k pull-up's rise)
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
        # T_BUF MARGIN (12-13): one more d of bus-free time between T1's STOP and T2's START (a
        # no-op LEVEL on no pin, sr_guard's idiom). The chip times t_BUF from its OWN release of
        # SDA; on the bus it is measured from SDA's rise through the threshold, which a 10k pull-up
        # delays ~37 cycles (617 ns): 5033 - 617 = 4417 ns < UM10204's 4700 (measured on the
        # switchboard arm i2cfram_r10k). With 2 d it is ~10 us, ~8.2 us at three times that rise.
        a += [(P.OP_LEVEL, P.PIN_NONE, 0, cls.D, 0, 0)]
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


# ================================================================ 1-Wire: DS18B20
class OneWireDS18B20:
    """THE WHOLE DS18B20 TRANSACTION on a real, VDD-powered probe, in TWO PHASES of one image
    (the PA100T slot engine, onewire.build("fpga"): 2 us init, 13 us sample) and one table:

      phase 1   reset, READ ROM (33h) + 8 bytes, reset, SKIP ROM (CCh), CONVERT T (44h)
      wait      WAIT_S = 1.0 s with the chip HELD and every pad OFF: AB21's 4.7k holds DQ high,
                the probe converts on its own VDD. DS18B20 datasheet: tCONV <= 750 ms at 12 bits,
                so a FIXED wait >= 750 ms replaces the poll (a poll needs a feed paced by the
                part's answer, which a recorded schedule cannot be, and 750 ms of idle slots is
                ~5,900 symbols: more than the glue's 1,024-entry feed).
      phase 2   reset, SKIP ROM (CCh), READ SCRATCHPAD (BEh) + 9 bytes

    Judged by the part's own correctness (fpga/host/part_judges.ds18b20): presence after each
    reset, the echoes, ROM family 28h + CRC-8, scratchpad CRC-8 + fixed bits, the temperature
    NOT the +85 C power-on value and plausible. Not the probe's ROM bytes: any DS18B20 passes.

    ⛔ WIRING: DQ is the chip's uio[2] on AB21 (OD; AB21's on-board 4.7k is the pull-up) and the
    sample pin uio[3] is AB18 (IN), JUMPERED to AB21 on the breadboard: the slot engine samples on
    a second pin because a SHIFTIN releases the pin it samples (pe_proto.OneWire, OW2). Without
    the AB18-AB21 jumper every read is the pad's pull-down: 00, presence 'seen' and the ROM CRC
    of zeros passes -- the family-code check is what catches it."""
    GEN = "run_onewire"
    NAME = "ow_ds18b20_bench.hex"
    VARIANT = "fpga"
    PHASE1 = [("reset",), ("write", 0x33), ("read", 8, "rom"),
              ("reset",), ("write", 0xCC), ("write", 0x44)]
    PHASE2 = [("reset",), ("write", 0xCC), ("write", 0xBE), ("read", 9, "sp")]
    WAIT_S = 1.0
    DS18B20_TCONV_MAX_S = 0.750

    @classmethod
    def image(cls):
        import onewire
        return onewire.build(cls.VARIANT)


# ================================================================ MDIO: LAN8720A
class MdioLAN8720:
    """THE LAN8720A over MDIO (IEEE 802.3 clause 22), from its datasheet (Microchip/SMSC rev 1.4,
    D:/ProtocolEmulator/refs/lan8720a_microchip_rev1.4.pdf): reg 2 = 0007h, reg 3 = C0Fx (OUI bits
    19..24 110000b, model 001111b, revision x), reg 30 Interrupt Mask bits 7:1 R/W (15:8, 0 RO).
    The PHY address is the PHYAD0 strap, 0 or 1 (3.7.1): the module's is not known here, so the
    program addresses BOTH, and the part judge requires one to answer and the other (if it does
    not) to read the pull-up's FFFF.

    THE PROGRAM is run_mdio's frame engine (level-driven MDC = uo_out[1], MDIO = uio[2] open
    drain, d = 30: MDC period 1 us >= the part's 400 ns; the sample in the MDC-low phase, 500 ns
    after the rise >= its tval 300 ns), ONE write and ONE read per pass, looped by REARM:
        LEVEL MDIO 1; 32 preamble clocks; 32 host bits (the write frame)
        LEVEL MDIO 1; 30 preamble clocks; 16 host bits (2 ones + ST OP PHYAD REGAD); 24 samples
    THE PASSES (the host feed, 6 bytes each; for PHY 0 then PHY 1):
        W 30 = 0000, R 2     W 30 = 0000, R 3     W 30 = 00AA, R 30     W 30 = 0000, R 30
    The write register is always 30 (the Interrupt Mask: it only gates the nINT output, the
    least intrusive writable register on the part); every pass but the third writes 0000, so the
    part is left as it powered up, and the pattern's restart (the queue's prefetch after the last
    pass) repeats a harmless pass. NCYC ends the run inside the ninth pass's write frame,
    before its read: 8 reads = 24 PC bytes."""
    GEN = "run_mdio"
    NAME = "mdio_lan8720_bench.hex"
    MDC, MDIO = I.UO1, 2
    D = 30
    REG_IMR, IMR_A = 30, 0x00AA
    PHYS = (0, 1)
    NSAMP = 24

    @classmethod
    def passes(cls):
        out = []
        for phy in cls.PHYS:
            out += [(phy, 0x0000, 2, 0x0007, 0xFFFF), (phy, 0x0000, 3, 0xC0F0, 0xFFF0),
                    (phy, cls.IMR_A, cls.REG_IMR, cls.IMR_A & 0xFE, 0x00FE),
                    (phy, 0x0000, cls.REG_IMR, 0x0000, 0x00FE)]
        return out

    @classmethod
    def plan(cls):
        """the part judge's plan (config key mdio_plan): per address, the reads in order"""
        out = []
        for phy in cls.PHYS:
            out.append(dict(phy=phy, reads=[dict(reg=r, want=w, mask=m)
                                            for p_, _v, r, w, m in cls.passes() if p_ == phy]))
        return out

    @classmethod
    def feed(cls):
        import run_mdio as MD
        f = []
        for phy, val, reg, _w, _m in cls.passes():
            wr = MD.frame_bits(1, 1, phy, cls.REG_IMR, 2, val)
            rd = [1, 1] + MD.frame_bits(1, 2, phy, reg, None)
            f += list(MD.to_bytes(wr + rd))
        return f

    @classmethod
    def program(cls):
        W = I.BR_W_MIN
        p = []

        def clocks(n, body):
            head = len(p)
            p.extend(body)
            p.append(I.act_loop(n, head, W))

        clk0 = I.act(I.OP_LEVEL, cls.MDC, 0, cls.D)
        clk1 = I.act(I.OP_LEVEL, cls.MDC, 1, cls.D)
        shift = I.act(I.OP_SHIFT, cls.MDIO, 0, cls.D, count=7)
        samp = I.act(I.OP_SHIFTIN, cls.MDIO, 0, cls.D, count=8)
        p.append(I.act(I.OP_LEVEL, cls.MDIO, 1, cls.D))
        clocks(32, [clk0, clk1])                     # preamble
        clocks(32, [clk0, shift, clk1])              # the write frame
        p.append(I.act(I.OP_LEVEL, cls.MDIO, 1, cls.D))
        clocks(30, [clk0, clk1])                     # preamble (+ 2 ones in the feed)
        clocks(16, [clk0, shift, clk1])              # ST OP PHYAD REGAD
        clocks(cls.NSAMP, [clk0, samp, clk1])        # TA + data, MDIO released
        p.append(I.act(I.OP_REARM, 0, 1, cls.D))
        return p

    @classmethod
    def pass_cycles(cls):
        """one pass, from the actions' delays only -- a LOWER bound (each LOOP iteration adds its
        own W): the recording's length is a multiple of it and the run is cut by `end_rx`"""
        D = cls.D
        return D * (1 + 32 * 2 + 32 * 3 + 1 + 30 * 2 + 16 * 3 + cls.NSAMP * 3 + 1)

    @classmethod
    def image(cls):
        lane0 = (cls.MDIO, I.PIN_NONE, 1, cls.D, 0, 2 * cls.D, 3 * cls.D, I.ORDER_MSB)
        return T.image(cls.program(), lane0, used={cls.MDIO})


# ================================================================ SPI: MB85RS64V FRAM
class SpiFramRS64V:
    """THE MB85RS64V SPI FRAM (8 KB), from its datasheet (RAMXEED DS501-00015-6v1-E,
    D:/ProtocolEmulator/refs/mb85rs64v_ramxeed.txt): modes 0 and 3, fCK <= 20 MHz, MSB first;
    RDID 9Fh -> 04h (Fujitsu) 7Fh (continuation) 03h (density 64 kbit) 02h; WREN 06h sets WEL;
    WRITE 02h + 2 address bytes (13 bits used) + data, WEL cleared at CS rise; READ 03h + 2
    address bytes + data out, the address incrementing.

    ONE PASS, then park (the SPI flash program's pins and mode, so B1 and B2 share the wiring):
        CS- 9F [4 in] CS+      CS- 06 CS+      CS- 02 00 40 D0 D1 D2 D3 CS+      CS- 03 00 40 [4 in] CS+
    SCK = uo_out[1], MOSI = uo_out[2], CS = uo_out[3], MISO = uio[0]; mode 0 (SCK parked low
    before every select), d = 30 (1 MHz). D0..D3 are DATA SLOTS: fresh random bytes per run.
    Judge (part_judges.spi_fram_rs64v): RDID == 04 7F 03 02 (the part's known answer), the four
    bytes read == the four written."""
    GEN = "run_spiflash"                # an SPI master's image: run_spiflash's generator id
    NAME = "spiflash_fram_bench.hex"
    SCK, MOSI, CS, MISO = I.UO1, I.UO2, I.UO3, 0
    D = 30
    ADDR = 0x0040
    NDATA = 4
    RDID = (0x04, 0x7F, 0x03, 0x02)
    REC_DATA = (0x11, 0x22, 0x33, 0x44)
    NCYC = 20000

    @classmethod
    def actions(cls):
        m = P.SPI(cls.MOSI, cls.SCK, cls.CS, cls.MISO, cls.D, I.ORDER_MSB, nc_count=0, mode0=True)
        return m.transactions([(1, 4), (1, 0), (3 + cls.NDATA, 0), (3, cls.NDATA)], loop=False)

    @classmethod
    def image(cls):
        lane0 = (cls.MOSI, cls.SCK, 1, cls.D, 0, 2 * cls.D, 3 * cls.D, I.ORDER_MSB)   # run_spiflash's
        return T.image(P.words(cls.actions()), lane0, used={cls.MISO})

    @classmethod
    def feed(cls, data=None):
        data = list(cls.REC_DATA if data is None else data)
        hi, lo = cls.ADDR >> 8, cls.ADDR & 0xFF
        return [0x9F, 0x06, 0x02, hi, lo] + data + [0x03, hi, lo]

    @classmethod
    def data_positions(cls):
        return list(range(5, 5 + cls.NDATA))


# ================================================================ SPI: W25Q128JV data read
class W25QData:
    """HW-10's DATA READ on the W25Q128JV, judged on the part's own correctness (Winbond
    W25Q128JV datasheet rev F, D:/ProtocolEmulator/refs/w25q128jv_winbond.pdf: instruction table
    8.1.2, AC table: tSE (4 KB) <= 400 ms, tPP <= 3 ms; Status Register-1 bit 0 = BUSY). THREE
    images, one wiring (the SPI flash's), run as three phases of one bench run:

      w25erase  CS- 06 CS+  CS- 20 A2 A1 A0 CS+                     write enable, erase 4 KB sector
      wait      ERASE_WAIT_S = 1.0 s (tSE max 400 ms)
      w25prog   CS- 05 [1] CS+  CS- 06 CS+  CS- 02 A2 A1 A0 D0..D3 CS+    BUSY clear, program 4 bytes
      wait      PROG_WAIT_S = 0.05 s (tPP max 3 ms)
      w25read   CS- 05 [1] CS+  CS- 5A 00 00 00 dummy [4] CS+  CS- 03 A2 A1 A0 [4] CS+

    D0..D3 are DATA SLOTS (fresh random bytes per run). Judge (part_judges.w25q_data): both
    status reads BUSY = 0 (the fixed waits were long enough), the SFDP header's first four bytes
    = 53 46 44 50 ("SFDP", JESD216: a known answer from the part), the four bytes read == the
    four written. A program into a sector that was NOT erased ANDs the new bits into the old
    ones, so fresh random data read back exactly is the evidence that the erase AND the program
    both happened. Sector ADDR = 7FF000h (the part's last 4 KB sector; the breakout's part holds
    nothing else)."""
    GEN = "run_spiflash"
    SCK, MOSI, CS, MISO = I.UO1, I.UO2, I.UO3, 0
    D = 30
    ADDR = 0x7FF000
    NDATA = 4
    ERASE_WAIT_S, PROG_WAIT_S = 1.0, 0.05
    SFDP_SIG = (0x53, 0x46, 0x44, 0x50)
    REC_DATA = (0x11, 0x22, 0x33, 0x44)
    #: program name -> (CS frames (n_out, n_in), feed, data positions in the feed, recording ncyc)
    A = (ADDR >> 16, (ADDR >> 8) & 0xFF, ADDR & 0xFF)
    PHASES = {
        "w25erase": ([(1, 0), (4, 0)], [0x06, 0x20] + list(A), [], 6000),
        "w25prog": ([(1, 1), (1, 0), (4 + NDATA, 0)],
                    [0x05, 0x06, 0x02] + list(A) + list(REC_DATA), list(range(6, 6 + NDATA)), 12000),
        "w25read": ([(1, 1), (5, 4), (4, NDATA)],
                    [0x05, 0x5A, 0x00, 0x00, 0x00, 0x00, 0x03] + list(A), [], 16000),
    }

    @classmethod
    def image(cls, name):
        m = P.SPI(cls.MOSI, cls.SCK, cls.CS, cls.MISO, cls.D, I.ORDER_MSB, nc_count=0, mode0=True)
        acts = m.transactions(cls.PHASES[name][0], loop=False)
        lane0 = (cls.MOSI, cls.SCK, 1, cls.D, 0, 2 * cls.D, 3 * cls.D, I.ORDER_MSB)   # run_spiflash's
        return T.image(P.words(acts), lane0, used={cls.MISO})

    @classmethod
    def rx_bytes(cls, name):
        return sum(n_in for _o, n_in in cls.PHASES[name][0])


# ================================================================ SPI master MODE 3 (CPOL 1, CPHA 1)
class SpiMode3:
    """THE MODE-3 JUDGES of the W25Q128JV runs in mode 3 (12-22), shared by the switchboard arms
    (fpga/sim/run_bench_core.py) and the capture judge (fpga/host/capture_judge.py), both on a dump
    in the BOARD layout (one byte a chip cycle, bit i = board pin i: SCK 0, MOSI 1, CS 2, MISO 4).

    ⛔ WHY A MODE JUDGE AT ALL: the W25Q128JV reads modes 0 AND 3 (datasheet rev F, 6.1.1: "SPI bus
    operation Mode 0 (0,0) and 3 (1,1) are supported"), and both modes sample on the SCK RISE, so a
    run with the park word missing reads the same bytes back (run_spimodes' `nopark` must-fire saw
    that on tb_t0 12-06). CPOL is ONLY in SCK's level at each CS fall; CPHA is in which edge the
    data is taken on (a decode at CPHA 0 must NOT give the same bytes: the non-vacuity).
      mode_judge   SCK == 1 at EVERY CS fall (n CS falls, exactly or at least): CPOL 1
      frames       sigrok `spi` at cpol 1 + the asked cpha over the CS frames: MOSI and MISO bytes
      data_margin  every MOSI / MISO change inside a CS frame, in cycles from the nearest SCK rise
    """
    #: board pins (the W25Q sheet's routing: bench_feed's table [PP 9, PP 10, PP 11, -, IN 0])
    SCK, MOSI, CS, MISO = 0, 1, 2, 4
    #: run_spiflash / run_spimodes' dump layout <- board pin (sigrok: clk 0, mosi 1, miso 2, cs 3)
    RUNNER = {0: 0, 1: 1, 2: 4, 3: 2}

    @classmethod
    def cs_falls(cls, dump):
        """-> [(cycle, SCK at that cycle, cycles SCK had been high before it)] at every CS fall"""
        with open(dump, "rb") as fh:
            raw = fh.read()
        out, prev, hi_since = [], None, None
        for k, b in enumerate(raw):
            sck, cs = (b >> cls.SCK) & 1, (b >> cls.CS) & 1
            if prev == 1 and cs == 0:
                out.append((k, sck, (k - hi_since) if (sck and hi_since is not None) else 0))
            if sck and hi_since is None:
                hi_since = k
            elif not sck:
                hi_since = None
            prev = cs
        return out

    @classmethod
    def mode_judge(cls, dump, n_want=None, n_min=1):
        """CPOL 1: SCK high at every CS fall -> (problems, details)"""
        cf = cls.cs_falls(dump)
        lv = [s for _k, s, _h in cf]
        p = []
        if n_want is not None and len(cf) != n_want:
            p.append("%d CS falls, want %d" % (len(cf), n_want))
        elif len(cf) < n_min:
            p.append("%d CS falls, want >= %d" % (len(cf), n_min))
        low = [i for i, s in enumerate(lv) if s != 1]
        if low:
            p.append("MODE: SCK low at CS fall(s) %s of %d (CPOL 0 there: not mode 3)" % (low[:6], len(lv)))
        hi = [h for _k, s, h in cf if s]
        return p, dict(cs_falls=len(cf), sck_at_cs_fall="".join(map(str, lv)),
                       sck_high_before_cs_fall_min_cycles=min(hi) if hi else None)

    @classmethod
    def data_margin(cls, dump):
        """the SAMPLING POINT, off the pins: inside every CS-low frame, the cycles from each MOSI / MISO
        change to the nearest SCK RISE (the edge both modes 0 and 3 sample on). -> (min cycles or
        None, rises seen). A clean CPHA-1 waveform changes its data at the falls, half a period
        (30 cycles at 1 MHz) from any rise."""
        with open(dump, "rb") as fh:
            raw = fh.read()
        rises, chg, prev = [], [], None
        for k, b in enumerate(raw):
            if prev is not None and not (b >> cls.CS) & 1 and not (prev >> cls.CS) & 1:
                if (b >> cls.SCK) & 1 and not (prev >> cls.SCK) & 1:
                    rises.append(k)
                if ((b ^ prev) >> cls.MOSI) & 1 or ((b ^ prev) >> cls.MISO) & 1:
                    chg.append(k)
            prev = b
        if not rises or not chg:
            return None, len(rises)
        import bisect
        m = None
        for c in chg:
            i = bisect.bisect_left(rises, c)
            near = min(abs(c - rises[j]) for j in (i - 1, i) if 0 <= j < len(rises))
            m = near if m is None else min(m, near)
        return m, len(rises)

    @classmethod
    def frames(cls, rdump, cpha=1):
        """sigrok `spi` (cpol 1, cpha `cpha`) over a dump ALREADY in the runner's layout (the callers'
        remap(dump, ..., SpiMode3.RUNNER)) -> (rc, MOSI frames, MISO frames): one list of bytes per
        CS-low frame (the decoder's mosi-/miso-transfer)"""
        import t0_common as T
        dec = "spi:clk=0:mosi=1:miso=2:cs=3:cpol=1:cpha=%d" % cpha
        out, rc = [], 0
        for ann in ("spi=mosi-transfer", "spi=miso-transfer"):
            r, lines = T.sigrok(rdump, 4, dec, ann)
            rc = rc or r
            out.append([[int(w, 16) for w in l.split(":", 1)[1].split()] for l in lines
                        if l.startswith("spi-1:")])
        return rc, out[0], out[1]


class SpiFlashM3:
    """B1 IN MODE 3 (12-22): READ JEDEC ID on the W25Q128JV, the chip as an SPI master in mode 3 --
    test/run_spimodes.py's image(3) unchanged (CS, 9Fh, three self-clocked SHIFTIN bytes, REARM),
    which parks SCK HIGH with one LEVEL word before every CS fall (a self-clocked SHIFTIN leaves SCK
    low, so without the word every select after the first would be CPOL 0). The B1 pins and rate:
    SCK = uo_out[1], MOSI = uo_out[2], CS = uo_out[3], MISO = uio[0], d = 30 (1 MHz).
    Judges: part_judges.spiflash_jedec (EF 40 18 every pass) and SpiMode3 (the mode, off the pins)."""
    GEN = "run_spimodes"                # run_spimodes' generator id: the image is its image(3)
    NAME = "spimodes_m3_bench.hex"
    MODE = 3

    @classmethod
    def image(cls):
        import run_spimodes as SM
        return SM.image(3)


class W25QDataM3(W25QData):
    """B1b IN MODE 3 (12-22): W25QData's three phases (erase / program fresh bytes / status + SFDP +
    read-back), every CS frame's park word raising SCK instead of lowering it, so SCK is HIGH at
    every CS fall (CPOL 1); the data is taken on the rise as in mode 0 (CPHA 1 = the trailing edge
    of an idle-high clock). Word for word W25QData's images otherwise (the same count: one park
    word a frame), so the push schedule is the same program's.
    ⚠ SCK AT CS RISE is not the idle level after a frame that ends on a SHIFTIN (status, SFDP, read:
    the shift's collect phase leaves SCK low); frames ending on a SHIFT (WREN, erase, page program)
    end high. Harmless: the part acts on CS rise only for the erase / program frames, which end on
    a whole byte with SCK high. NO raise is added before CS rise: inside CS low it would be an
    extra rising edge, and the part ignores a Page Program that does not end on a byte boundary."""
    PHASES = {n + "_m3": v for n, v in W25QData.PHASES.items()}
    MODE = 3

    @classmethod
    def image(cls, name):
        m = P.SPI(cls.MOSI, cls.SCK, cls.CS, cls.MISO, cls.D, I.ORDER_MSB, nc_count=0, mode0=True)
        frames = cls.PHASES[name][0]
        acts, parks = [], 0
        for a in m.transactions(frames, loop=False):
            if a[0] == P.OP_LEVEL and a[1] == cls.SCK:
                if a[2] != 0:
                    raise ValueError("an SCK LEVEL other than the mode-0 park: %r" % (a,))
                a = (a[0], a[1], 1) + tuple(a[3:])          # park HIGH: CPOL 1
                parks += 1
            acts.append(a)
        if parks != len(frames):
            raise ValueError("%s: %d park words for %d CS frames" % (name, parks, len(frames)))
        lane0 = (cls.MOSI, cls.SCK, 1, cls.D, 0, 2 * cls.D, 3 * cls.D, I.ORDER_MSB)   # run_spiflash's
        return T.image(P.words(acts), lane0, used={cls.MISO})

    @classmethod
    def wire_frames(cls, data):
        """-> [(phase, [(out bytes, n_in)])]: every CS frame of the three phases, in order, the data
        slots holding `data` (the run's bytes)"""
        out = []
        for name, (frames, feed, pos, _n) in cls.PHASES.items():
            f = list(feed)
            for i, k in enumerate(pos):
                f[k] = data[i]
            k, fr = 0, []
            for n_out, n_in in frames:
                fr.append((f[k:k + n_out], n_in))
                k += n_out
            out.append((name, fr))
        return out

    @classmethod
    def wire_judge(cls, mosi, miso, data):
        """THE WIRE, per CS frame (sigrok's MOSI / MISO bytes, one list a frame), against the phases:
        the frames parse as whole phases (each frame's out bytes == the program's, its length == out
        + in), and the part's answers on MISO: Status Register-1 BUSY (bit 0) = 0, SFDP's first four
        bytes 53 46 44 50, the read == `data`. -> (problems, [the phases found, in order])"""
        want = cls.wire_frames(list(data))
        p, got, i = [], [], 0
        while i < len(mosi):
            hit = None
            for name, fr in want:
                if i + len(fr) <= len(mosi) and all(list(mosi[i + j][:len(o)]) == o for j, (o, _n) in enumerate(fr)):
                    hit = (name, fr)
                    break
            if hit is None:
                p.append("CS frame %d: MOSI %s starts no phase" % (i, " ".join("%02X" % b for b in mosi[i][:9])))
                break
            name, fr = hit
            for j, (o, n_in) in enumerate(fr):
                mo, mi = mosi[i + j], (miso[i + j] if i + j < len(miso) else [])
                tag = "%s frame %d (%02X)" % (name, j, o[0])
                if len(mo) != len(o) + n_in or len(mi) != len(o) + n_in:
                    p.append("%s: %d MOSI / %d MISO bytes, want %d" % (tag, len(mo), len(mi), len(o) + n_in))
                    continue
                ib = list(mi[len(o):])
                if o[0] == 0x05 and ib[0] & 1:
                    p.append("%s: status %02X, BUSY" % (tag, ib[0]))
                elif o[0] == 0x5A and tuple(ib[:4]) != cls.SFDP_SIG:
                    p.append("%s: SFDP %s, want 53 46 44 50" % (tag, " ".join("%02X" % b for b in ib[:4])))
                elif o[0] == 0x03 and ib != list(data):
                    p.append("%s: read %s, wrote %s" % (tag, " ".join("%02X" % b for b in ib),
                                                        " ".join("%02X" % b for b in data)))
            got.append(name)
            i += len(fr)
        return p, got


# ================================================================ I2S: PCM5102A tone, LOOPED
class I2STone:
    """A CONTINUOUS TONE for the PCM5102A, in LOOP mode (audit #2, #16).

    ⛔ WHY NOT run_i2s's 8.01 kHz: the PCM510xA's 3-wire PLL mode (SCK tied low -- the module's
    wiring) has NO entry at 8 kHz (TI SLAS859C Table 11: 32 fS needs fS >= 32 kHz, 64 fS fS >= 16
    kHz), so the DAC would never leave mute. This program is run_i2s's shape (symbol generator
    BCLK + SD, LEVEL WS, a BRANCH_BIT-closed stereo frame body) at fS = 48.08 kHz: one bit = 4
    slots of 10 / 10 / 10 / 9 cycles = 39 cycles (BCK 1.538 MHz = 32 fS, +0.16 % from 48 kHz's
    1.536 MHz), SD changing at BCLK fall, WS one bit before each word's MSB, WS_IN = 10 cycles
    into the LSB's low phase (the low phase is 20 cycles). FIRST_SER = 150: the body's SERs are
    dispatched 150 cycles into the previous byte (run_i2s's 900 is more than a whole byte here).

    THE TONE: 48 frames (24 at +TONE_A, 24 at -TONE_A, both channels) = a 1.0016 kHz square
    wave, -18 dBFS (TONE_A = 0x1000). The feed pattern is those 192 bytes; LOOP mode replays the
    steady-state pass with the glue's LOOP POINT (fpga/rtl/pe_bench_core.v): the prologue (the
    queue's prefill) runs once.
    SD = uo_out[2] (10) -> J11 A20 (1), BCLK = uo_out[1] (9) -> J11 B20 (0), WS = uo_out[3]
    (11) -> AA20 (2), all PP: the exported i2s config's pins."""
    GEN = "run_i2s"
    NAME = "i2s_tone48_bench.hex"
    BCLK, SD, WS, JUMP = I.UO1, I.UO2, I.UO3, I.UO0
    SLOTS = (10, 10, 10, 9)
    BIT = sum(SLOTS)                    # 39
    BYTE = 8 * BIT                      # 312
    FRAME = 4 * BYTE                    # 1248 cycles = 1 / 48.08 kHz
    LAT, E0, WS_IN, FIRST_SER = 8, 11, 10, 150
    TONE_A, TONE_FRAMES = 0x1000, 48

    @classmethod
    def words(cls):
        """[(ws, sample)] one tone period: left then right per frame"""
        out = []
        for f in range(cls.TONE_FRAMES):
            v = cls.TONE_A if f < cls.TONE_FRAMES // 2 else (-cls.TONE_A) & 0xFFFF
            out += [(0, v), (1, v)]
        return out

    @classmethod
    def feed(cls):
        f = []
        for _ws, v in cls.words():
            f += [v >> 8, v & 0xFF]
        return f

    @classmethod
    def program(cls):
        """run_i2s.program, with this class's slots, WS_IN and FIRST_SER"""
        sd = [I.SG_D, I.SG_HOLD, I.SG_HOLD, I.SG_HOLD]
        ck = [I.SG_LOW, I.SG_LOW, I.SG_HIGH, I.SG_HIGH]
        p = I.act_symdef(list(cls.SLOTS), sd, ck, 0, 0, cls.LAT)
        p.append(I.act(I.OP_LEVEL, cls.WS, 0, 40))
        ser = lambda d: I.act_ser(cls.SD, cls.BCLK, 8, d)
        nop = lambda d: I.act(I.OP_LEVEL, I.PIN_NONE, 0, d)
        p.append(ser(cls.FIRST_SER))                                        # byte 0
        body = len(p)
        ev = [(cls.FIRST_SER + cls.BYTE * (b - 1), "ser") for b in (1, 2, 3, 4)]
        ev += [(cls.E0 + (16 * w - 1) * cls.BIT + cls.WS_IN, "ws%d" % (w % 2)) for w in (1, 2)]
        ev.sort()
        period_end = cls.FIRST_SER + cls.FRAME
        for k, (t, kind) in enumerate(ev):
            nxt = ev[k + 1][0] if k + 1 < len(ev) else period_end
            span = nxt - t
            if k + 1 == len(ev):
                span -= I.BR_W_MIN                                         # the BRANCH's W
            g = []
            while span > 0:
                x = min(span, 1023)
                if 0 < span - x < 20:
                    x = span - 20
                g.append(x)
                span -= x
            p.append(ser(g[0]) if kind == "ser" else I.act(I.OP_LEVEL, cls.WS, int(kind[2]), g[0]))
            p += [nop(x) for x in g[1:]]
        p.append(I.act_branch_bit(cls.JUMP, 0, body, I.BR_W_MIN))
        return p

    @classmethod
    def image(cls):
        # run_i2s.image's header and parked lanes, exactly
        l0, T_HDR = I.ACT_BASE, 40
        prog = cls.program()
        park = l0 + len(prog) * I.ACT_BYTES
        prog.append(I.act(I.OP_REARM, 0, 0, 500))
        hdrs = [I.hdr(cls.SD, I.PIN_NONE, 1, T_HDR, I.FLAG_SYMGEN, 2 * T_HDR, 3 * T_HDR, l0,
                      order=I.ORDER_MSB)]
        hdrs += [I.hdr(q, q, 0, 500, 0, 200, 240, park) for q in (1, 2, 3, 4)]
        return I.join_image(hdrs, prog)

    @classmethod
    def receiver_judge(cls, dump, min_words):
        """run_i2s's receiver (I2S.receive: SD at each BCLK rise, one-bit-delayed WS framing) on
        SD bit 2 / BCLK bit 1 / WS bit 3; the words == the tone's, cyclically from the first whole
        word, at least `min_words` of them (several loop passes: across the wraps); every WS change
        inside the LSB's low phase (1 .. slot0 + slot1 - 1 cycles after the BCLK fall)"""
        import run_i2s as R
        got = R.receive(dump)
        w = cls.words()
        p = []
        offs = R.ws_offsets(dump)
        lo = cls.SLOTS[0] + cls.SLOTS[1]
        if not offs or any(not 0 < o < lo for o in offs):
            bad = [o for o in offs if not 0 < o < lo]
            p.append("WS changes outside the low phase (1..%d): %s" % (lo - 1, bad[:6]))
        if len(got) < min_words:
            p.append("%d whole words received, want >= %d" % (len(got), min_words))
            return p, got
        start = [k for k in range(len(w)) if all(w[(k + i) % len(w)] == got[i] for i in range(4))]
        if not start:
            return p + ["the first words %s are not the tone's" % got[:4]], got
        k0 = start[0]
        bad = [i for i, g in enumerate(got) if g != w[(k0 + i) % len(w)]]
        if bad:
            p.append("%d of %d words differ from the tone (first at %d: %s)"
                     % (len(bad), len(got), bad[0], got[bad[0]]))
        return p, got


# ================================================================ IR: NEC, the whole carrier frame
class NecCarrierFull:
    """THE WHOLE NEC FRAME ON THE 38 kHz CARRIER (audit #3): run_nec's carrier program (one SHIFT
    every 790 cycles = 37.97 kHz, 50 % duty, host-fed half-periods) with EVERY unit of the frame
    (run_nec's arm stops after 40 of the 121), plus 3 trailing space bytes so the frame's last
    byte has shifted out before the once-run ends. 121 units x 43 half-periods = 5,203 bits =
    651 bytes (+3) = 654 pushes, under the glue's 1,024.
    THE SCHEDULE: the carrier program pops one byte every 8 x 790 = 6,320 cycles, on its own
    clock, whatever the bytes are; tb_t0's feed pattern holds at most 256 bytes, so the first
    REC_BYTES pushes are RECORDED (the prefill, the first pops) and checked to settle on that
    exact spacing, and the rest are that spacing extended (bench_feed `extend`). The switchboard
    arm then runs all 654 pushes through the glue and the chip: no TX-full, no late push, no
    underrun is the proof the extension is the chip's own schedule.
    LED DRIVE (wiring sheet): uo_out[1] -> J11 A20 (PP) -> 270 ohm -> TSAL6200 anode, cathode to
    GND: (3.3 - ~1.2 V) / 270 = 7.8 mA <= the pad's 8 mA."""
    GEN = "run_nec"
    NAME = "nec_carrier_full_bench.hex"
    TRAIL = 3
    REC_BYTES = 64

    @classmethod
    def image(cls):
        import run_nec as NEC
        return NEC.image(NEC.carrier_program(), d=NEC.HALF)

    @classmethod
    def feed(cls, units=None):
        import run_nec as NEC
        bits = []
        for k, x in enumerate(NEC.frame_units() if units is None else units):
            bits += [(1 if (43 * k + j) % 2 == 0 else 0) if x else 0 for j in range(43)]
        return NEC.to_bytes(bits) + [0] * cls.TRAIL

    @classmethod
    def period(cls):
        import run_nec as NEC
        return 8 * NEC.HALF

    @classmethod
    def envelope_units(cls, dump, nunits):
        """per NEC unit (from the first edge, 33,750 cycles each): 1 if the carrier toggles in it"""
        import run_nec as NEC
        with open(dump, "rb") as fh:
            raw = fh.read()
        a = [(b >> 1) & 1 for b in raw]
        edges = [i for i in range(1, len(a)) if a[i] != a[i - 1]]
        if not edges:
            return [], None
        t0 = edges[0]
        # the PROGRAM's unit: 43 carrier half-periods = 33,970 cycles (566.4 us, +0.65 % of NEC's
        # 562.5: run_nec's own note); NEC.UNIT's grid drifts a unit's worth over the frame (12-11)
        U = 43 * NEC.HALF
        units = []
        for u in range(nunits):
            lo, hi = t0 + u * U + NEC.HALF, t0 + (u + 1) * U - NEC.HALF
            units.append(1 if any(lo <= e < hi for e in edges) else 0)
        per = [y - x for x, y in zip(edges, edges[1:])]
        return units, per

    @classmethod
    def judge(cls, dump, tmp):
        """the routed pin (bit 1): the carrier's half-period 790 +- 2 cycles inside the marks; the
        envelope, unit by unit, == the whole frame (121 units); sigrok ir_nec on the envelope:
        leader, address 00, command 45, both complements"""
        import run_nec as NEC
        want = NEC.frame_units()
        got, per = cls.envelope_units(dump, len(want))
        p = []
        # THE CARRIER: full periods (rise to rise) 2 x 790 +- 6 cycles, run_nec.carrier_judge's
        # rule (A8). On the bench the pad is OFF (pulled low by the LED) until 'G' and the chip's
        # pin idles HIGH, so the first rise is the pad turning on, not the carrier: rises before
        # the stream's first fall are not periods (the sim's pin already idles high: none there).
        # Half-periods are not judged one by one: at 100 MHz the analyser's edge on the LED's
        # load moves +-40 ns (2.4 cycles) in short/long pairs whose sum stays 1580 (12-14 bench).
        with open(dump, "rb") as fh:
            v = [(b >> 1) & 1 for b in fh.read()]
        falls = [i for i in range(1, len(v)) if v[i - 1] and not v[i]]
        rises = [i for i in range(1, len(v)) if v[i] and not v[i - 1] and falls and i > falls[0]]
        fper = [y - x for x, y in zip(rises, rises[1:]) if y - x < 4 * NEC.HALF]
        if not fper or any(abs(x - 2 * NEC.HALF) > 6 for x in fper):
            p.append("carrier periods %s, want %d +- 6"
                     % (sorted(set(fper))[:6], 2 * NEC.HALF))
        if got != want:
            k = next((i for i, (x, y) in enumerate(zip(got, want)) if x != y), len(got))
            p.append("envelope unit %d is %s, want %s (%d units decoded)"
                     % (k, got[k] if k < len(got) else None, want[k], len(got)))
        # the envelope as a dump for sigrok's ir_nec (active high, bit 1), one sample per cycle
        with open(dump, "rb") as fh:
            raw = fh.read()
        a = [(b >> 1) & 1 for b in raw]
        last, env = -10 ** 9, bytearray(len(a))
        for i in range(1, len(a)):
            if a[i] != a[i - 1]:
                last = i
            env[i] = 2 if i - last < 2 * NEC.HALF else 0
        ep = os.path.join(tmp, "nec_env.bin")
        with open(ep, "wb") as fh:
            fh.write(bytes(env))
        sp, txt = NEC.nec_judge(ep)
        det = dict(units=len(got), sigrok=txt[:6], carrier_periods=len(fper),
                   carrier_mean=round(sum(fper) / len(fper), 3) if fper else None)
        # THE RECEIVER (validation): a TSOP's OUT on dump bit 0 (capture_judge maps it there when
        # the capture has a second probe), active LOW -> sigrok ir_nec: leader, 00 / 45
        rx = [b & 1 for b in raw]
        if any(x != rx[0] for x in rx):
            rp = os.path.join(tmp, "nec_rx_env.bin")
            with open(rp, "wb") as fh:
                fh.write(bytes(0 if x else 2 for x in rx))
            rq, rtxt = NEC.nec_judge(rp)
            p += ["receiver: " + x for x in rq]
            det["receiver_sigrok"] = [t for t in rtxt if "ddress" in t or "ommand" in t][:4]
        return p + sp, det


class NecReceive:
    """HW-12 IR RECEIVE: a TSOP38238's output (active LOW: low while it sees the 38 kHz carrier)
    on a chip INPUT, sampled by the chip every SAMP = 8,438 cycles (one quarter NEC unit, 140.6 us)
    -- a timed receive: one unclocked SHIFTIN per sample on uio[3] (8 samples a pushed byte, LSB
    = the first), an always-taken BRANCH closing the period exactly (run_nec's unit engine, at a
    quarter unit). No host feed: the once-run's mark alone sets the window (WINDOW cycles, at most
    the glue's 24-bit offset: 279 ms, long enough for two NEC frames 108 ms apart).
    The PC decodes the samples (part_judges.nec_rx): leader 9 ms low + 4.5 ms high, 32 bits LSB
    first (0 = 562.5 us low + 562.5 high, 1 = + 1.6875 ms high), the stop; address and command
    with their complements, == what the remote sent (the Pico's ir_remote.py: 00 / 45).
    PINS: sample uio[3] <- J11 B20 (board 0, IN); uio[2] (the lane's own, never driven) and
    uio[4] (its clock, which silicon requires on an open-drain lane) are not routed."""
    GEN = "run_nec"
    NAME = "nec_rx_bench.hex"
    S, Q, C = 3, 2, 4
    SAMP = 8438
    WINDOW = (1 << 24) - 4096

    @classmethod
    def program(cls):
        rem = cls.SAMP - 20 - I.BR_W_MIN
        p = [I.act(I.OP_SHIFTIN, cls.S, 0, 20, count=8)]
        while rem > 0:
            x = min(rem, 1023)
            if 0 < rem - x < 20:
                x = rem - 20
            p.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
            rem -= x
        p.append(I.act_branch_bit(I.UO3, 0, 0, I.BR_W_MIN))
        return p

    @classmethod
    def image(cls):
        lane0 = (cls.Q, cls.C, 0, 40, 0, 80, 120, I.ORDER_LSB)
        return T.image(cls.program(), lane0, used={cls.Q, cls.S, cls.C})


# ================================================================ UART receive (HW-15)
class UartRx:
    """HW-15 UART RECEIVE at 0 / +-3 % baud: test/uart_rx.py's 8N1 program (ARM on the start
    edge, 8 mid-bit samples, the stop sample; certified by run_uartrx at -3..+3 %) at the board's
    115200 (T = 521), RX = uio[3] <- J11 B20 (board 0, IN). No host feed: a receive window.
    THE PEER (the Pico's uart_sender.py; the sim's PEER 16): bytes k = (37 k + 5) & FF, k = 0, 1,
    ..., 8N1, each frame followed by GAP_BITS idle bits -- the chip pushes TWO bytes a frame
    (the data, then {stop, d7..d1}), so the PC link at 115200 needs the line at most 1/2 busy:
    10 + 20 idle bits a frame = 1/3, the glue's FIFO never fills.
    Judge (part_judges.uart_rx): the pairs; every stop bit 1 (a framing error is reported); the data
    bytes = the pattern, consecutive (k + 1 each), the first pair skipped if the window opened
    mid-frame. The faults (`bench.py run --fault badstop | break`, 12-15): every framing error / BREAK
    record (00 00: the edge ARM fires once in the 60-bit low) on the Pico's 50-frame lattice, about
    frames / 50 of them, the pattern unbroken across them (part_judges._uart_judge)."""
    GEN = "run_uartrx"
    NAME = "uart_bench_rx.hex"
    GAP_BITS = 20
    WINDOW = (1 << 24) - 4096

    @classmethod
    def image(cls):
        import uart_rx
        import clock
        return uart_rx.build(clock.per_rate(uart_rx.BAUD, clock.target_hz("fpga")))


# ================================================================ UART receive at 230,400 (12-25)
class UartRx230:
    """(12-25) UART RECEIVE AT 230,400 BAUD: UartRx's program (test/uart_rx.py's 8N1: ARM on the start edge, 8
    mid-bit samples, the stop sample) built at T = clock.per_rate(230400, the board's 60 MHz) = 260 cycles a bit
    (uart_rx.build; offset 1.5 T - 10 = 380). T_MIN = 232 (uart_rx.py: the re-arm race of BACK-TO-BACK frames) is
    not in play: every frame here is followed by GAP_BITS idle bits. RX = uio[3] <- J11 B20 (board 0, IN), as
    UartRx. No host feed: a receive window.
    THE PEER: the Pico's uart_sender.py with baud=230400 (the sim's PEER 16 with +UARTBAUD=230400): byte k =
    (37 k + 5) & FF, 8N1, GAP_BITS idle bits after each frame; faults badstop / break as UartRx.
    THE GAP (min_gap_bits): the chip pushes TWO PC bytes a frame (the data, then {stop, d7..d1}) and the glue
    sends them to the PC at PC_BAUD = 115,200, 10 bits a byte: 20 PC-link bits = 40 bit times at 230,400 per
    frame. Sustained, the frame period must be >= 40 bits: GAP >= 30 at the nominal rate, >= 32 with the Pico 3 %
    fast (20 x 230400 x 1.03 / 115200 - 10 = 31.2); below that the glue's 1,024-byte PC FIFO (pe_bench_core.v
    `fifo`) fills in well under the 279.6 ms window. GAP_BITS = 50 keeps UartRx's margin: a 60-bit frame period
    for 40 needed (UartRx: 30 for 20 at 115,200), the PC link 2/3 busy (2/3 x 1.03 at +3 %), the RX line 1/6.
    Judge (part_judges.uart_rx230 = uart_rx with uart_baud 230400 / uart_gap GAP_BITS: the rule is the same; the
    baud only sizes the window's capacity, ~1075 frames). Sim arms (run_bench_core): uartrx230_0 / _p3 / _m3 /
    _badstop; MUST-FIRE uartrx230_p7 (+7 %: 9.5 bits x 7 % = 0.665 bit of drift, past the fixed samples' half
    bit), as uartrx_p7 at 115,200."""
    GEN = "run_uartrx"
    NAME = "uart_bench_rx230.hex"
    BAUD = 230400
    PC_BAUD = 115200                    # the switchboard's UART to the PC (fpga/host/bench.py BAUD)
    PC_BITS_PER_FRAME = 20              # two PC bytes a frame (data, then {stop, d7..d1}), 10 bits each
    GAP_BITS = 50
    WINDOW = (1 << 24) - 4096

    @classmethod
    def bit_cycles(cls):
        import clock
        return clock.per_rate(cls.BAUD, clock.target_hz("fpga"))

    @classmethod
    def min_gap_bits(cls, err=0.03):
        """the least idle bits a frame for the PC link to keep up, the sender `err` fast (see the docstring)"""
        import math
        return math.ceil(cls.PC_BITS_PER_FRAME * cls.BAUD * (1 + err) / cls.PC_BAUD - 10)

    @classmethod
    def image(cls):
        import uart_rx
        if cls.GAP_BITS < cls.min_gap_bits():
            raise ValueError("UartRx230.GAP_BITS %d < %d: the PC link cannot keep up" % (cls.GAP_BITS, cls.min_gap_bits()))
        return uart_rx.build(cls.bit_cycles())


# ================================================================ PS/2, device to host (12-25)
class Ps2Host:
    """(12-25) PS/2 DEVICE TO HOST: the chip as the HOST reading a keyboard's frames -- test/run_ps2.py's
    program, byte for byte (run_ps2.image: lane 0, 11 x (ARM CLK falling ; SHIFTIN DATA, delay 40) -- 8 at
    count 8, 3 at count 3 -- then REARM). PINS: CLK = uio[4] <- J11 B20 (board 0, IN), DATA = uio[5] <- J11
    A20 (board 1, IN); the host side of a device-to-host frame drives nothing. The bus is OPEN-DRAIN: the
    device pulls a line low or releases it, a 4.7k on each line to J11 pin 2 (3V3) pulls it up (tb_bench_core
    +PULLUP=03). No host feed: a receive window (the mark), as UartRx.
    THE FRAME (run_ps2's docstring): start 0, 8 data LSB first, odd parity, stop 1; the device clocks at
    12.5 kHz (HALF = 2,400 cycles at 60 MHz: 40 us low, 40 us high), DATA changed in the middle of CLK high,
    sampled by the chip ~40 cycles after CLK falls. Two PC bytes a frame: a = {d6..d0, start} (8 samples),
    b = {stop, parity, d7, d6..d2} (3 more samples shifted into the RX register's top; its low 5 bits are a's
    top 5: run_ps2.frames).
    THE PEER sends SEQ = run_ps2.FRAMES (1C F0 1C 5A AA) over and over, sequence frame BAD = 3 (5A) with a
    WRONG parity bit (run_ps2's corrupted frame: the parity check is live). The Pico 2
    (fpga/bench/pico/ps2_device.py: a PIO state machine at 1 MHz, a 20 us quarter-bit) idles both lines
    5 bits between frames: a frame every 64 quarters = 1.28 ms = PICO_FRAME_CYC; the sim's PEER 30
    (tb_t0 PEER 3 on BOARD pins) idles 4 half periods (tb_t0's). Fault (`bench.py run --fault badstop`,
    the Pico's mode 'badstop'): sequence frame STOPBAD = 1 (F0) also sent with stop 0.
    THE WINDOW OPENS AT ANY PHASE of the Pico's stream, and the program counts CLK falls, not frames: a
    window opened mid-frame groups every later frame's bits off by the same count. So the PC's bytes are
    read as what they are -- the DATA level at every CLK fall, in order (11 samples a pair) -- and
    part_judges.ps2_rx re-slices that bit stream into 11-bit frames at the one offset (0..10) and sequence
    phase (0..4) where the data are the device's sequence. A lost push or a missed / extra CLK fall shifts
    every later frame: red.
    Judge (part_judges.ps2_rx): >= ps2_min frames (default: 90 % of what the window holds); every frame
    start 0, stop 1 (badstop fault: exactly the STOPBAD frames 0), the data the device's sequence,
    consecutive; the parity right on every frame but the BAD ones and wrong on every BAD one (none seen:
    red); each pair's b & 1F == a >> 3 (the RX register is one register). Sim arms (run_bench_core): ps2,
    ps2_mid (the peer starts 4 bits into its first frame: the bench's arbitrary phase); MUST-FIRES
    ps2_late (run_ps2's 'late' image: every byte wrong) and ps2_nobad (the peer sends no bad parity: the
    judge's live-parity rule must fire)."""
    GEN = "run_ps2"
    NAME = "ps2_bench.hex"
    CLK, DATA = 4, 5                    # test/run_ps2.py CLK, DATA (uio[4], uio[5])
    BOARD_CLK, BOARD_DATA = 0, 1        # J11 B20, J11 A20
    HALF = 2400                         # run_ps2.HALF: 12.5 kHz at 60 MHz
    SEQ = (0x1C, 0xF0, 0x1C, 0x5A, 0xAA)    # run_ps2.FRAMES
    BAD = 3                             # run_ps2.BAD: the sequence frame with a wrong parity bit
    STOPBAD = 1                         # the 'badstop' fault's frame (F0): stop 0
    SIM_IDLE_HALVES = 4                 # tb_t0 PEER 3's idle after a frame (4 half periods)
    PICO_QUARTERS = 64                  # ps2_device.py: 44 quarters a frame + 20 idle = 4 PIO words
    PICO_FRAME_CYC = PICO_QUARTERS * HALF // 2      # 76,800 cycles = 1.28 ms
    WINDOW = (1 << 24) - 4096           # 279.6 ms: ~218 Pico frames
    SIM_REP, SIM_SKIP = 2, 4            # the sim arms: the sequence twice; ps2_mid's first frame cut

    @classmethod
    def image(cls, variant="ok"):
        import run_ps2
        return run_ps2.image(variant)

    @classmethod
    def table_bytes(cls):
        t = [0] * 8
        t[cls.BOARD_CLK], t[cls.BOARD_DATA] = (1 << 4) | cls.CLK, (1 << 4) | cls.DATA     # IN
        return t

    @classmethod
    def sim_plus(cls, rep=SIM_REP, skip=0, bad=BAD, stopbad=-1):
        """tb_bench_core PEER 30's plusargs (its header): the sequence, the corrupted frame, the cut. A
        frame index < 0 (none) is left out: the bench's default is -1 (no signed %d parse relied on)"""
        return (["+PEER=30", "+PULLUP=03", "+PSN=%d" % len(cls.SEQ), "+PSH=%d" % cls.HALF,
                 "+PSREP=%d" % rep, "+PSSKIP=%d" % skip, "+PSIDLE=%d" % cls.SIM_IDLE_HALVES]
                + (["+PSBAD=%d" % bad] if bad >= 0 else []) + (["+PSSTOPBAD=%d" % stopbad] if stopbad >= 0 else [])
                + ["+PSB%d=%02x" % (i, b) for i, b in enumerate(cls.SEQ)])

    @classmethod
    def sim_window(cls, rep=SIM_REP):
        """the sim arm's window: the peer's 200-cycle lead, rep x 5 frames of (22 + idle) half periods,
        run_ps2's 6000 cycles after"""
        return 200 + rep * len(cls.SEQ) * (22 + cls.SIM_IDLE_HALVES) * cls.HALF + 6000


# ================================================================ CAN: receive + ACK (HW-9)
def crc15(bits):
    c = 0
    for b in bits:
        top = (c >> 14) & 1
        c = ((c << 1) & 0x7FFF) ^ (0x4599 if (b ^ top) else 0)
    return c


def can_stuff(bits):
    out, run, last = [], 0, None
    for b in bits:
        out.append(b)
        run = run + 1 if b == last else 1
        last = b
        if run == 5:
            out.append(1 - b)
            last, run = 1 - b, 1
    return out


class CanAck:
    """HW-9 CAN RECEIVE + ACK (Nathan: "the dongle must see OUR ACK"). A real CAN 2.0A data frame
    from the USB-CAN dongle at 500 kbit/s (d = 120 cycles), received in CAN MODE on CAN_LANE
    (destuff, CRC15, SJW = d/4: pe_isa.act_shiftin_can), then the ACK as a PROGRAM -- the shape
    docs/PRICING_CLKREC_CANACK.md section 2 prices and model/lane_cert.py certifies (checks
    28-30): the CAN receive's last word ends at the CRC's last bit, BRANCH_BIT CRC15_OK straight
    after it, the taken target LEVEL TX dominant for d at the slot (released ceil(d/2) + off past
    the last sample, off = ceil(e): FORM A, never before the slot), LEVEL TX recessive, REARM to
    the SOF ARM; a bad CRC falls through to the REARM: no ACK. No src/ change (the ACK is a
    program, src/pe_engine.v CAN_LANE comment).
    THE FRAME is fixed (the dongle is set to send exactly it): ID 0x123, RTR 0, IDE 0, r0 0, DLC 2,
    data A5 5A -- 34 + 16 = 50 destuffed bits SOF..CRC = 6 x 8 + 2, the CRC not ending in 5
    equal bits (no stuff bit before the delimiter; checked in `frame`). The PC gets the 50 bits,
    7 bytes a frame, LSB-first packing (run_can's `expect`), and recomputes the CRC.
    PINS: RX = uio[3] <- J11 A20 (board 1, IN) from the SN65HVD230's R (RXD); TX = uio[2] -> J11
    B20 (board 0, PP) to its D (TXD), with a 10k pull-up on TXD (recessive while the chip is
    held: before its first LEVEL the pad is released). The lane's header pin is RX (push-pull,
    clock PIN_NONE: run_can's); the LEVELs drive TX.
    No host feed: a receive window (the mark); the lane loops frame after frame.
    BUS PREMISE for lane_cert (the bench): 500 kbit/s, eps 0.5 % (both crystals), the dongle's
    sample point >= 75 %, t_loop 255 ns (ISO 11898-2 max), 1 m of bus."""
    GEN = "run_can"
    NAME = "can_ack_bench.hex"
    RX, TX = 3, 2
    D = 120
    ID, DLC, DATA = 0x123, 2, (0xA5, 0x5A)
    EPS = (5, 1000)
    IDLE_BITS = 11
    DECL = dict(sp=(3, 4), t_loop_ns=255, len_m=1)
    WINDOW = (1 << 24) - 4096

    @classmethod
    def frame(cls, data=None, flip=None):
        """-> (destuffed bits SOF..CRC, wire bits SOF..CRC stuffed + delimiter / ACK / EOF / IFS
        recessive). `flip`: one destuffed bit index flipped AFTER the CRC (a bad-CRC frame)."""
        data = cls.DATA if data is None else data
        b = [0] + [(cls.ID >> (10 - i)) & 1 for i in range(11)] + [0, 0, 0] + \
            [(cls.DLC >> (3 - i)) & 1 for i in range(4)]
        for x in data:
            b += [(x >> (7 - i)) & 1 for i in range(8)]
        c = crc15(b)
        b += [(c >> (14 - k)) & 1 for k in range(15)]
        if len(set(b[-5:])) == 1:
            raise ValueError("the CRC ends in 5 equal bits: a stuff bit before the delimiter")
        if flip is not None:
            b = b[:flip] + [1 - b[flip]] + b[flip + 1:]
        return b, can_stuff(b) + [1] * (1 + 1 + 1 + 7 + 3)

    @classmethod
    def nbits(cls):
        return 34 + 8 * cls.DLC

    @classmethod
    def expect(cls, bits=None):
        bits = cls.frame()[0] if bits is None else bits
        bits = bits + [0] * (-len(bits) % 8)
        return [sum(bits[8 * k + j] << j for j in range(8)) for k in range(len(bits) // 8)]

    @classmethod
    def program(cls):
        import math
        from fractions import Fraction
        import lane_cert as LC
        d = cls.D
        n = cls.nbits()
        rx = [I.act_shiftin_can(cls.RX, d, 8)] * (n // 8) + \
            ([I.act_shiftin_can(cls.RX, d, n % 8)] if n % 8 else [])
        e = (LC.SYNC_MAX - LC.SYNC_MIN) + LC.CAN_ACK_RUN * d * Fraction(*cls.EPS)
        W = (d - d // 2) + math.ceil(e)
        k = 1 + len(rx)                                  # the branch's word index
        # NO ACK (a CRC or stuff error): wait for BUS IDLE -- IDLE_BITS consecutive recessive
        # samples one bit apart, a dominant one restarting the count -- before re-arming on the next
        # SOF. 12-11 sim (can_stufferr): re-arming at once caught a falling edge inside the rest of
        # the bad frame and lost the NEXT good frame. (ISO 11898-1: a node integrates to the bus
        # after 11 recessive bits.)
        idle0 = k + 1
        # each step: a no-op, then BRANCH_BIT RX == 0 -> back to idle0 (the ISA refuses branch ->
        # branch chains, so a no-op sits between); one step = one bit (d)
        idle = []
        for _ in range(cls.IDLE_BITS):
            idle += [I.act(I.OP_LEVEL, I.PIN_NONE, 0, d - I.BR_W_MIN),
                     I.act_branch_bit(cls.RX, 0, idle0, I.BR_W_MIN)]
        ack = idle0 + len(idle) + 1
        return ([I.act_arm(cls.RX, 0, 0, half=True)] + rx +
                [I.act_branch_bit(I.VPIN_CRC_OK, 1, ack, W)] + idle + [I.act(I.OP_REARM, 0, 1, 20),
                 I.act(I.OP_LEVEL, cls.TX, 0, d), I.act(I.OP_LEVEL, cls.TX, 1, d),
                 I.act(I.OP_REARM, 0, 1, 20)])

    @classmethod
    def image(cls):
        l0 = I.ACT_BASE
        prog = cls.program()
        lp = l0 + len(prog) * I.ACT_BYTES
        prog = prog + [I.act(I.OP_REARM, 0, 0, 500)]
        headers, park = [], 4
        for n in range(I.N_LANES):
            if n == I.CAN_LANE:
                headers.append(I.hdr(cls.RX, I.PIN_NONE, 1, cls.D, 0, 24, 36, l0))
            else:
                headers.append(I.hdr(park, park, 0, 500, 0, 200, 240, lp))
                park = park + 1 if park < 7 else 4
        return I.join_image(headers, prog)

    @classmethod
    def cert_problems(cls, img=None):
        """model/lane_cert.can_ack_problems on this image with the bench's declared bus: the
        ACK must certify (form A) -- the bench program IS a certified shape, not a lookalike"""
        from fractions import Fraction
        import lane_cert as LC
        img = cls.image() if img is None else img
        decl = {"can_ack": {"sp": Fraction(*cls.DECL["sp"]), "t_loop_ns": cls.DECL["t_loop_ns"],
                            "len_m": cls.DECL["len_m"], "source": ("datasheet", "SN65HVD230 + bench")},
                "rx": {I.CAN_LANE: {"N": 10, "asym_ns": 25, "eps": Fraction(*cls.EPS),
                                    "source": ("datasheet", "dongle + board crystals")}}}
        p = LC.can_ack_problems(img, decl)
        return p, (LC.can_ack_problems.last[0] if LC.can_ack_problems.last else {})


# ================================================================ RS-485 (HW-11)
class Rs485:
    """HW-11 RS-485: UART TX with a DIRECTION pin (DE) around each message, and the receive, through
    two MAX3485s back to back (A drives the bus, B listens; B's RO comes back to the chip).
      lane 0 (TX, test/uart_tx.py's frame, 115200, LSB first, push-pull uo_out[0]):
          LEVEL DE 1, T            the driver enabled ONE BIT before the first start bit
          [LEVEL TX 0, T ; SHIFT TX x 8, T ; LEVEL TX 1, T] x NB      NB frames back to back
          LEVEL DE 0, GAP          the driver released AT the last stop bit's end
          REARM, D*
      lane 1 (RX): test/uart_rx.py's 8N1 receive (lanes_headers, moved to lane 1) on uio[3].
    DE = uo_out[1]. The message: 52 53 34 38 ("RS48"); GAP = 60 bits: the chip pushes two bytes a
    received frame to the PC at 115200, so 4 frames (40 bits) need >= 80 bit times of link.
    Judge (part_judges.rs485): the PC's received pairs == the sent bytes, consecutive, stop bits 1;
    the DE timing is judged on the wire (the sim's PEER 18, the DSLogic on the bench): DE high
    >= DE_LEAD_MIN_NS before the start edge, low within [0, 1 bit] after the last stop bit's end,
    and TX never moving while DE is low.
    PINS: TX uo_out[0] -> J11 B20 (0) -> A's DI; RX uio[3] <- J11 A20 (1) <- B's RO; DE uo_out[1]
    -> AA20 (2) -> A's DE and /RE (tied: A's receiver is off while it drives)."""
    GEN = "run_bench_core"             # registered in test/sim_run.py (12-11): bench_*.hex
    NAME = "bench_rs485.hex"
    TX, DE, RX = 8, 9, 3
    MSG = (0x52, 0x53, 0x34, 0x38)
    GAP_BITS = 60
    DE_LEAD_MIN_NS = 1000          # >> the MAX3485's driver-enable time (UNVERIFIED: its datasheet
                                   # was not reachable 12-11; the program leads by a whole bit)

    @classmethod
    def lanes_headers(cls):
        import uart_rx
        from gate_j_program import D_STAR
        import clock
        T = clock.per_rate(115200, clock.target_hz("fpga"))
        # TX to its IDLE level (high) first: uo_out resets LOW, and a low DI when DE rises is a
        # false start bit on the bus (12-11 sim: the receiver framed garbage)
        tx = [(I.OP_LEVEL, cls.TX, 1, D_STAR, 0), (I.OP_LEVEL, cls.DE, 1, T, 0)]
        for _ in cls.MSG:
            tx += [(I.OP_LEVEL, cls.TX, 0, T, 0)] + [(I.OP_SHIFT, cls.TX, 0, T, 0, 7)] * 8 + \
                [(I.OP_LEVEL, cls.TX, 1, T, 0)]
        # DE released at the stop bit's end, then the gap in <= 1023-cycle no-ops (10-bit delays)
        gap = cls.GAP_BITS * T - D_STAR
        first = min(gap, 1000)
        tx.append((I.OP_LEVEL, cls.DE, 0, first, 0))
        gap -= first
        while gap > 0:
            x = min(gap, 1000)
            if 0 < gap - x < 20:
                x = gap - 20
            tx.append((I.OP_LEVEL, I.PIN_NONE, 0, x, 0))
            gap -= x
        tx.append((I.OP_REARM, 0, 1, D_STAR, 0))
        rl, rh = uart_rx.lanes_headers(T)
        lanes = {0: tx, 1: rl[0]}
        headers = {0: (cls.TX, I.PIN_NONE, 1, T, min(T, 255), min(2 * T, 255)), 1: rh[0]}
        return lanes, headers, T

    @classmethod
    def image(cls):
        import pe_asm
        lanes, headers, _T = cls.lanes_headers()
        return pe_asm.assemble(lanes, headers)


# ================================================================ PMBus: INA233 (HW-14)
class Ina233:
    """HW-14 POWER MONITOR, PMBus WITH PEC on the TI INA233 (SBOS790A, D:/ProtocolEmulator/refs/
    ina233_ti.pdf, Table 6-4): test/run_smbus.py's image UNCHANGED (WRITE WORD with the PEC the
    chip's CRC unit emits; READ WORD after a guarded Sr with the PEC CHECKED on chip, a failed
    check pulls the verdict pin uo_out[3] low) -- only the host's bytes differ:
      pass 1  WRITE WORD MFR_CALIBRATION (D4h, R/W, default 0001h) = X ; READ WORD D4h -> X
      pass 2  WRITE WORD D4h = 0001h (the default restored) ; READ WORD TI_MFR_ID (E0h) -> 5449h
    X = the DATA SLOTS (fresh random every run, bit 15 = 0: reserved). The device ACKs a write's
    PEC only if it is right (CAPABILITY B0h: PEC supported), so an ACKed PEC slot is the
    device's verdict on the chip's CRC; the read's PEC is checked on chip AND recomputed on the PC.
    Address 40h (A1 = A0 = GND; the EVM's jumpers -- UNVERIFIED, check its user guide). SMBus
    100 kHz (d = 302), SDA = uio[2] <-> J11 A20, SCL = uio[1] <-> J11 B20, open drain."""
    GEN = "run_smbus"
    NAME = "smb_ina233_bench.hex"
    ADDR = 0x40
    CAL, ID_CMD, ID_WORD, CAL_DEFAULT = 0xD4, 0xE0, 0x5449, 0x0001
    REC_X = 0x1234

    @classmethod
    def image(cls):
        import run_smbus as S
        return S.image()

    @classmethod
    def feed(cls, x=None):
        x = cls.REC_X if x is None else x
        a = cls.ADDR << 1
        w = lambda cmd, v: [a, cmd, v & 0xFF, v >> 8]
        r = lambda cmd: [a, cmd, a | 1, 0x00, 0x00, 0xFF]          # ACK, ACK, NACK
        return w(cls.CAL, x) + r(cls.CAL) + w(cls.CAL, cls.CAL_DEFAULT) + r(cls.ID_CMD)

    @classmethod
    def data_positions(cls):
        return [2, 3]


# ================================================================ ESC: DShot300 / servo PWM
def dshot_packet(value, telem=0):
    """16 bits: 11-bit value, telemetry bit, 4-bit CRC = XOR of the three nibbles of (value << 1 |
    telem) (the DShot protocol as Betaflight / BLHeli define it)"""
    v = ((value & 0x7FF) << 1) | (telem & 1)
    crc = (v ^ (v >> 4) ^ (v >> 8)) & 0xF
    return (v << 4) | crc


class DShot600:
    """HW (new) ESC, DShot600 from the symbol generator, LOOPED: a bit = 100 cycles (1.667 us at
    60 MHz) = slots [38, 37, 25] with A = [HIGH, D, LOW]: a 0 is high 38 cycles (38 %), a 1 high
    75 (75 %); MSB first. (DShot300 needs 75-cycle slots; the generator's slots are <= 63.) one 16-bit packet every PERIOD = 60,000 cycles (1 kHz). The value is
    0 for every packet (DISARMED / throttle zero: what an ESC wants to see to ARM -- props OFF,
    always): the ESC beeps its armed tone, the motor does not turn.
    Judge (judge()): every packet's 16 bits by the high widths (0: 30-45 %, 1: 70-80 % of the bit),
    the CRC, the value == VALUE, the packet period. PINS: uo_out[1] -> J11 A20 (PP) -> the ESC's
    signal through 100 ohm; the ESC's signal GND to J11 GND. ⛔ vcheck.py on the ESC's signal
    first (ESC powered, signal unconnected): some ESCs pull it up to their 5 V BEC."""
    GEN = "run_bench_core"
    NAME = "bench_dshot600.hex"
    PIN = I.UO1
    SLOTS = (38, 37, 25)
    BIT = 100
    PERIOD = 60000
    VALUE = 0
    LAT = 8
    # THE START-UP HIGH (12-20): the pin is up from the release until the program's first LEVEL low,
    # the same 122 cycles as ServoPwm.START_EXTRA / ClockOut. Measured on run_bench_core's dshot600 arm
    # (V21-9): high at the dump's cycle 0, first fall at 122, first packet rise at 1,253. HW-SB5 12-20
    # (records dshot600_2026-12-20_hwsb5*, 3 runs): a 122-cycle high, the first packet 1,252-1,253 after
    # its rise. The sim's dump starts high (no rise: its judge never sees it); a capture sees the rise.
    # Deterministic, so JUDGED by the capture judge (start=True), not skipped
    START_HIGH = 122
    START_TO_PACKET = 1253

    @classmethod
    def feed(cls):
        w = dshot_packet(cls.VALUE)
        return [w >> 8, w & 0xFF]

    @classmethod
    def program(cls):
        # the pin LOW first (uo_out idles high after the load: a long high is garbage to an ESC)
        p = [I.act(I.OP_LEVEL, cls.PIN, 0, 1000)]
        p += I.act_symdef(list(cls.SLOTS), [I.SG_HIGH, I.SG_D, I.SG_LOW], [I.SG_LOW] * 3, 0, 0, cls.LAT)
        ser = lambda d: I.act_ser(cls.PIN, I.UO2, 8, d)
        body = len(p)
        p += [ser(8 * cls.BIT), ser(8 * cls.BIT)]
        rest = cls.PERIOD - 16 * cls.BIT - I.BR_W_MIN
        while rest > 0:
            x = min(rest, 1000)
            if 0 < rest - x < 20:
                x = rest - 20
            p.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
            rest -= x
        p.append(I.act_branch_bit(I.UO3, 0, body, I.BR_W_MIN))
        return p

    @classmethod
    def image(cls):
        l0, T_HDR = I.ACT_BASE, 40
        prog = cls.program()
        park = l0 + len(prog) * I.ACT_BYTES
        prog.append(I.act(I.OP_REARM, 0, 0, 500))
        hdrs = [I.hdr(cls.PIN, I.PIN_NONE, 1, T_HDR, I.FLAG_SYMGEN, 2 * T_HDR, 3 * T_HDR, l0,
                      order=I.ORDER_MSB)]
        hdrs += [I.hdr(q, q, 0, 500, 0, 200, 240, park) for q in (1, 2, 3, 4)]
        return I.join_image(hdrs, prog)

    @classmethod
    def judge(cls, dump, bit=1, min_packets=3, start=False):
        """start=True (a capture's burst): the chip's start-up high (START_HIGH, then the first
        packet START_TO_PACKET after its rise) is CHECKED and taken out if it leads the burst"""
        with open(dump, "rb") as fh:
            a = [(x >> bit) & 1 for x in fh.read()]
        rises = [i for i in range(1, len(a)) if a[i] and not a[i - 1]]
        falls = [i for i in range(1, len(a)) if not a[i] and a[i - 1]]
        highs = []
        for r in rises:
            f = next((x for x in falls if x > r), None)
            if f is not None:
                highs.append((r, f - r))
        packets, cur, p = [], [], []
        for k, (r, w) in enumerate(highs):
            if cur and r - cur[-1][0] > 2 * cls.BIT:
                packets.append(cur)
                cur = []
            cur.append((r, w))
        if cur:
            packets.append(cur)
        startup = None
        if start and len(packets) > 1 and len(packets[0]) == 1 and abs(packets[0][0][1] - cls.START_HIGH) <= 3:
            r0 = packets[0][0][0]
            gap = packets[1][0][0] - r0
            startup = dict(high=packets[0][0][1], to_packet=gap)
            if abs(gap - cls.START_TO_PACKET) > 3:
                p.append("start-up high %d cycles, first packet %d after it, want %d +- 3"
                         % (packets[0][0][1], gap, cls.START_TO_PACKET))
            packets = packets[1:]
        want = dshot_packet(cls.VALUE)
        good = 0
        for n, pk in enumerate(packets):
            bits = []
            for r, w in pk:
                f = w / cls.BIT
                bits.append(0 if 0.30 <= f <= 0.45 else 1 if 0.70 <= f <= 0.80 else None)
            if len(bits) != 16 or None in bits:
                p.append("packet %d: %d bits, widths %s" % (n, len(bits), sorted({w for _r, w in pk})))
                continue
            v = sum(b << (15 - i) for i, b in enumerate(bits))
            if v != want:
                p.append("packet %d: %04X, want %04X" % (n, v, want))
            else:
                good += 1
        starts = [pk[0][0] for pk in packets]
        per = sorted({y - x for x, y in zip(starts, starts[1:])})
        if per and (per[0] < cls.PERIOD - 40 or per[-1] > cls.PERIOD + 40):
            p.append("packet period %s cycles, want %d +- 40" % (per, cls.PERIOD))
        if good < min_packets:
            p.append("%d good packets, want >= %d" % (good, min_packets))
        det = dict(packets=len(packets), good=good, period=per[:3])
        if startup:
            det["startup"] = startup
        return p, det


class DmxLight:
    """B27 (12-19, Nathan): DMX512 to a REAL 36-LED PAR light (3-pin XLR DMX IN: 1 GND, 2 Data-,
    3 Data+) through a MAX3485 board (V2.05: RXD = DI, EN tied high = always talk). The chip
    program is test/run_dmx.py's image UNCHANGED (Track 0 tier 3: BREAK 100 us, MAB 12 us, 513
    slots at 250 kbaud 8N2, LSB first, TX = uo_out[1] -> J11 A20, PP; sim-passed there by its own
    wire reader + sigrok dmx512 + the E1.11 timing). The host feeds ONE frame, LOOPED by the glue
    (~44 frames a second, as a console sends). tb_t0's host pattern holds 256 bytes, so the frame
    is a 171-byte PATTERN three times (as run_dmx): start code 00, the light's channels, zeros;
    slots 171 / 342 repeat it -- the light reads only its first channels (its DMX address 1)."""
    GEN = "run_dmx"
    NAME = "dmx_bench.hex"
    PIN = I.UO1
    NPAT = 171
    # the light's channels from address 1 (12-19 DEFAULT until its channel map is read: a 7-channel
    # PAR is usually dimmer, R, G, B, strobe, mode, speed -> full red, no strobe, manual mode)
    CHANNELS = (255, 255, 0, 0, 0, 0, 0)

    @classmethod
    def image(cls):
        import run_dmx as D
        return D.image()

    @classmethod
    def pattern(cls):
        return [0x00] + list(cls.CHANNELS) + [0] * (cls.NPAT - 1 - len(cls.CHANNELS))

    @classmethod
    def frame(cls):
        return [cls.pattern()[k % cls.NPAT] for k in range(513)]

    @classmethod
    def judge(cls, dump):
        """the dump's bit 1 = the TX (J11 A20): run_dmx's wire reader -- a BREAK >= 92 us, a MAB >=
        12 us, 513 slots each 8N2 on the 240-cycle grid within E1.11's 4.8 cycles -- and the slots ==
        this frame (start code 00, CHANNELS)"""
        import run_dmx as D
        brk, mab, slots, p = D.read_wire(dump)
        if not brk:
            return p or ["no BREAK on the wire"], {}
        ns = 1e9 / 60e6
        if brk[0][1] * ns < D.E111_NS["break"]:
            p.append("BREAK %.0f ns < %d ns" % (brk[0][1] * ns, D.E111_NS["break"]))
        if mab * ns < D.E111_NS["mab"]:
            p.append("MAB %.0f ns < %d ns" % (mab * ns, D.E111_NS["mab"]))
        got, want = [b for _t, b, _w in slots], cls.frame()
        if len(got) != 513:
            p.append("%d slots read, want 513" % len(got))
        elif got != want:
            k = next(i for i in range(513) if got[i] != want[i])
            p.append("slot %d is %02X, the frame has %02X" % (k, got[k], want[k]))
        worst = max((w for _t, _b, w in slots), default=None)
        if worst is None or worst > D.TOL:
            p.append("worst edge %s cycles off the 240-cycle grid > %.1f (E1.11)" % (worst, D.TOL))
        return p, dict(break_us=round(brk[0][1] / 60, 1), mab_us=round(mab / 60, 1), slots=len(got),
                       channels=got[1:1 + len(cls.CHANNELS)], worst_cycles=worst)


#: (12-20, Nathan) THE DMX COLOUR SET for the video: the light's 7CH map (Czgor A84-236 manual, pasted
#: 12-20): 1 dimmer, 2 R, 3 G, 4 B, 5 strobe (0-7 none, 8-255 faster), 6 mode (0-10 manual = channels 1-5;
#: 211-255 audio), 7 the mode's speed. The chip image is DmxLight's UNCHANGED; only the frame's bytes
#: differ, so each is the same program with other CHANNELS. B27 (red) passed on HW-SB5 12-20 (run 2).
DMX_COLOURS = {
    "green":  (255, 0, 255, 0, 0, 0, 0),
    "blue":   (255, 0, 0, 255, 0, 0, 0),
    "white":  (255, 255, 255, 255, 0, 0, 0),
    "purple": (255, 255, 0, 255, 0, 0, 0),
    "amber":  (255, 255, 100, 0, 0, 0, 0),
    "strobe": (255, 255, 255, 255, 128, 0, 0),     # white, strobe at mid speed
    "audio":  (255, 0, 0, 0, 0, 230, 0),           # mode 211-255: the light's own sound-active show
}
DMX_SET = {"dmx_" + c: type("Dmx_" + c, (DmxLight,), dict(
    CHANNELS=ch, __doc__="DmxLight with CHANNELS %s (%s): the same image, the frame's bytes alone differ" % (ch, c)))
    for c, ch in DMX_COLOURS.items()}


# ================================================================ the video: TONE + LIGHT at once
class AvTone(I2STone):
    """(12-21, the video) the tone that sits BEHIND A VOICE: I2STone's program unchanged (one stereo
    frame looped by its BRANCH_BIT; the tone is in the feed), 96 frames a period = a 500.8 Hz square
    wave at TONE_A 0x0800 = -24.1 dBFS (I2STone: 48 frames, 1.0016 kHz, -18.1 dBFS). fS stays
    48.08 kHz (the PCM5102A's 3-wire PLL mode needs fS >= 32 kHz). 384 feed bytes a period."""
    TONE_A, TONE_FRAMES = 0x0800, 96


class AvDemo:
    """(12-21, Nathan's video) THE TONE AND THE LIGHT AT ONCE, ONE IMAGE, ONE LOOP.

    lane 0  I2S to the PCM5102A: I2STone's lane exactly (SYMGEN, SER from queue 0, BCLK uo_out[1]
            -> J11 B20, SD uo_out[2] -> J11 A20, WS uo_out[3] -> AA20, BRANCH_BIT on uo_out[0]),
            the AvTone feed: 500.8 Hz, -24.1 dBFS. Period 96 x 1248 = 119,808 cycles.
    lane 1  DMX512 to the PAR light through ONE MAX3485 (DI <- AB18): TX = uio[5] PP, SHIFT from
            queue 1, LSB first, run_dmx's slot (start 240, 8 data at 240, 2 stop + MTBS 24 =
            2,664 cycles) and BREAK 6,000 (100 us) / MAB 780 (13 us), but a SHORT frame: the start
            code + 40 channels = 41 slots (E1.11 allows fewer than 512), then an idle mark of
            3,771 cycles and a BRANCH_BIT (W 33) back to the BREAK -- not run_dmx's REARM -- so the
            lane's period is a sum of delays: EXACTLY 119,808 cycles = the tone's. One frame per
            loop: break-to-break 1.997 ms (E1.11 >= 1.204 ms), ~500 frames a second.
            D_sched / D_tol 20 / 30 (run_dmx's TIGHT pair).
    lanes 2-4 parked (I2STone's parking, pins uio 2-4: hence uio[5] for the TX).
    THE FEED: 384 I2S bytes on queue 0 + 41 DMX bytes on queue 1 a loop (+ the prefill + the mark):
    ~430 of the glue's 1,024 entries. tb_t0 feeds queue 0 only, so the schedule is two recordings
    (bench_feed.av_record): the I2S lane alone (AvTone's image) and the DMX lane alone (`twin`: the
    same DMX words on lane 0 / queue 0 / uo_out[1]), the DMX pushes retagged to queue 1, lagged, and
    each placed mid-way between two I2S pushes.
    THE LIGHT'S COLOURS (the Czgor 7CH map, DMX_COLOURS' note): CHANNELS (dimmer, R, G, B, strobe,
    mode, speed); the variants differ in the frame's bytes alone (one image)."""
    GEN = "run_bench_core"
    NAME = "bench_avdemo.hex"
    TONE = AvTone
    TX, JUMP, Q = 5, I.UO0, 1                  # uio[5]; the branch reads uo_out[0] (never driven)
    TWIN_TX = I.UO1
    BIT, MTBS = 240, 24
    SLOT = 11 * BIT + MTBS                     # 2664
    #: (2026-12-27, NATHAN'S RULING: "yes apply it") MAB 780 cycles = 13.0 us on AvDemo and AmStep too (was 720 =
    #: exactly E1.11's 12 us minimum; dispatch jitter measured -2..+0 cycles on it, 718 / 719 on HW-SB6). The
    #: 60 cycles come from the idle mark (idle() = 3,771), so the frame stays 119,808. The 12-20/21 takes at
    #: 720 stay as history.
    BREAK, MAB = 6000, 780
    NSLOT = 41                                 # start code + 40 channels
    PERIOD = AvTone.TONE_FRAMES * AvTone.FRAME  # 119,808
    DS, DT = 20, 30
    T_HDR = 240
    CHANNELS = (255, 0, 0, 0, 0, 185, 128)     # JUMP mode (161-210), mid speed
    E111_BTB_NS = 1204000                      # E1.11 break-to-break minimum

    @classmethod
    def idle(cls):
        return cls.PERIOD - cls.BREAK - cls.MAB - cls.NSLOT * cls.SLOT - I.BR_W_MIN

    @classmethod
    def dmx_program(cls, w0, tx, q):
        """the DMX lane's words, its first word at absolute word w0 (LOOP / BRANCH targets are
        absolute word indices)"""
        p = [I.act(I.OP_LEVEL, tx, 0, 1000)]
        rest = cls.BREAK - 1000
        while rest > 0:
            x = min(rest, 1000)
            p.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
            rest -= x
        p.append(I.act(I.OP_LEVEL, tx, 1, cls.MAB))
        head = w0 + len(p)
        p += [I.act(I.OP_LEVEL, tx, 0, cls.BIT), I.act_shift_timed(tx, cls.BIT, 8, q=q),
              I.act(I.OP_LEVEL, tx, 1, 2 * cls.BIT + cls.MTBS - I.BR_W_MIN),
              I.act_loop(cls.NSLOT, head, I.BR_W_MIN)]
        rest = cls.idle()
        if rest < 20:
            raise ValueError("the DMX frame does not fit the period (idle %d)" % rest)
        while rest > 0:
            x = min(rest, 1023)
            if 0 < rest - x < 20:
                x = rest - 20
            p.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
            rest -= x
        p.append(I.act_branch_bit(cls.JUMP, 0, w0, I.BR_W_MIN))
        return p

    @classmethod
    def image(cls, ds=None, dt=None):
        """lane 0 I2STone's, lane 1 the DMX, lanes 2-4 parked"""
        ds = cls.DS if ds is None else ds
        dt = cls.DT if dt is None else dt
        l0 = I.ACT_BASE
        prog = cls.TONE.program()
        w1 = len(prog)
        prog += cls.dmx_program(w1, cls.TX, cls.Q)
        park = l0 + len(prog) * I.ACT_BYTES
        prog.append(I.act(I.OP_REARM, 0, 0, 500))
        T_I = 40                                                     # I2STone's header
        hdrs = [I.hdr(cls.TONE.SD, I.PIN_NONE, 1, T_I, I.FLAG_SYMGEN, 2 * T_I, 3 * T_I, l0,
                      order=I.ORDER_MSB),
                I.hdr(cls.TX, I.PIN_NONE, 1, cls.T_HDR, 0, ds, dt, l0 + w1 * I.ACT_BYTES,
                      order=I.ORDER_LSB)]
        hdrs += [I.hdr(q, q, 0, 500, 0, 200, 240, park) for q in (2, 3, 4)]
        return I.join_image(hdrs, prog)

    @classmethod
    def twin(cls):
        """the RECORDING twin: the same DMX words on lane 0 / queue 0 / uo_out[1] (tb_t0 feeds
        queue 0 only), lanes 1-4 parked as I2STone's"""
        l0 = I.ACT_BASE
        prog = cls.dmx_program(0, cls.TWIN_TX, 0)
        park = l0 + len(prog) * I.ACT_BYTES
        prog.append(I.act(I.OP_REARM, 0, 0, 500))
        hdrs = [I.hdr(cls.TWIN_TX, I.PIN_NONE, 1, cls.T_HDR, 0, cls.DS, cls.DT, l0,
                      order=I.ORDER_LSB)]
        hdrs += [I.hdr(q, q, 0, 500, 0, 200, 240, park) for q in (1, 2, 3, 4)]
        return I.join_image(hdrs, prog)

    @classmethod
    def frame(cls):
        return [0x00] + list(cls.CHANNELS) + [0] * (cls.NSLOT - 1 - len(cls.CHANNELS))

    @classmethod
    def dmx_judge(cls, dump, min_frames=2):
        """the dump's bit 1 = the DMX TX: EVERY whole frame in it read by run_dmx's wire reader --
        a BREAK >= 92 us, a MAB >= 12 us, 41 slots 8N2 on the 240-cycle grid within E1.11's 4.8
        cycles, the slots == this frame, then idle mark up to the next BREAK (no 42nd slot);
        break-to-break == the period and >= 1.204 ms; at least `min_frames` whole frames"""
        import run_dmx as D
        with open(dump, "rb") as fh:
            raw = fh.read()
        v = [(x >> 1) & 1 for x in raw]
        e = [i for i in range(1, len(v)) if v[i] != v[i - 1]]
        lows = [(a, b - a) for a, b in zip(e, e[1:]) if v[a] == 0]
        brks = [(a, n) for a, n in lows if n > 2 * cls.SLOT]
        p, frames, worst, mabs = [], 0, 0.0, []
        ns = 1e9 / 60e6
        want = cls.frame()
        tmpd = os.path.dirname(dump)
        for k, (b0, bl) in enumerate(brks):
            end = brks[k + 1][0] if k + 1 < len(brks) else len(raw)
            if end - b0 < bl + cls.MAB + cls.NSLOT * cls.SLOT:
                continue                                  # cut by the dump's end
            sl = os.path.join(tmpd, "_avdmx_frame%d.bin" % k)
            with open(sl, "wb") as fh:
                fh.write(bytes([2]) * 4 + raw[max(0, b0 - 1):end])   # a mark before the BREAK
            brk, mab, slots, pp = D.read_wire(sl, nslots=cls.NSLOT)
            os.remove(sl)
            frames += 1
            p += ["frame %d: %s" % (k, x) for x in pp]
            if not brk or brk[0][1] * ns < D.E111_NS["break"]:
                p.append("frame %d: BREAK %s < 92 us" % (k, brk[0][1] if brk else None))
            if mab * ns < D.E111_NS["mab"]:
                p.append("frame %d: MAB %.0f ns < 12 us" % (k, mab * ns))
            mabs.append(mab)
            got = [b for _t, b, _w in slots]
            if got != want:
                i = next((i for i in range(min(len(got), len(want))) if got[i] != want[i]), None)
                p.append("frame %d: %d slots read (want %d)%s" % (
                    k, len(got), cls.NSLOT,
                    "" if i is None else "; slot %d is %02X, the frame has %02X" % (i, got[i], want[i])))
            w = max((x for _t, _b, x in slots), default=None)
            if w is None or w > D.TOL:
                p.append("frame %d: worst edge %s cycles off the grid > %.1f (E1.11)" % (k, w, D.TOL))
            worst = max(worst, w or 0)
            if slots:
                last = slots[-1][0] - 4 + max(0, b0 - 1)          # the slice's index -> the dump's
                extra = [x for x in e if last + 10 * cls.BIT + cls.BIT // 2 < x < end and v[x] == 0
                         and not (x == e[-1] and v[-1] == 0)]   # not a BREAK cut by the dump's end
                if extra:
                    p.append("frame %d: a fall at %d after the last slot, before the next BREAK"
                             % (k, extra[0]))
        btb = [brks[k + 1][0] - brks[k][0] for k in range(len(brks) - 1)]
        if any(x != cls.PERIOD for x in btb):
            p.append("break-to-break %s cycles, want %d" % (sorted(set(btb)), cls.PERIOD))
        if btb and min(btb) * ns < cls.E111_BTB_NS:
            p.append("break-to-break %.0f us < 1204 us" % (min(btb) / 60))
        if frames < min_frames:
            p.append("%d whole DMX frames in the dump, want >= %d" % (frames, min_frames))
        return p, dict(frames=frames, breaks=len(brks),
                       break_us=round(brks[0][1] / 60, 1) if brks else None,
                       mab_us=round(min(mabs) / 60, 1) if mabs else None,
                       break_to_break=sorted(set(btb)), slots=cls.NSLOT,
                       channels=want[1:1 + len(cls.CHANNELS)], worst_cycles=worst)


#: (12-21) the video's variants: the same image, the DMX frame's bytes alone differ (CHANNELS =
#: dimmer, R, G, B, strobe, mode, speed). av_jump = AvDemo (the base: the light's own jump mode).
AV_VARIANTS = {
    "gradient": (255, 0, 0, 0, 0, 85, 128),        # mode 61-110: the light's gradient, mid speed
    "red":      (255, 255, 0, 0, 0, 0, 0),         # manual
    "blue":     (255, 0, 0, 255, 0, 0, 0),
    "white":    (255, 255, 255, 255, 0, 0, 0),
}
AV_SET = {"av_jump": AvDemo, **{"av_" + c: type("AvDemo_" + c, (AvDemo,), dict(
    CHANNELS=ch, __doc__="AvDemo with CHANNELS %s (%s): the same image, the DMX bytes alone differ" % (ch, c)))
    for c, ch in AV_VARIANTS.items()}}


# ================================================================ the video: the A-minor sequence
class AmStep(AvDemo):
    """(12-21, the video) ONE STEP OF THE A-MINOR SEQUENCE: AvDemo's image and pins EXACTLY (lane 0
    I2STone's I2S lane, lane 1 the DMX on uio[5] -> AB18, BREAK 100 us, MAB 13 us, start code + 40
    channels, -24.1 dBFS), only the TONE's period differs: N frames a period (an integer, fS = 48.08
    kHz), ONE period a loop = one DMX frame. A low note's period is longer than AvDemo's 119,808, so
    the DMX lane's idle mark (PERIOD - BREAK - MAB - 41 slots - the closing BRANCH_BIT) is far
    longer than a chain of 1,023-cycle no-ops fits in the store: it is a LOOP of IDLE_ITER-cycle
    passes ([no-op IDLE_ITER - W, LOOP W]) then ONE no-op of the remainder (20 .. 1,019 cycles), the
    lane's second LOOP after the slot LOOP -- sequential, not nested (pe_isa.act_loop: the counter
    is 0 again at the exit); the remainder sits between the LOOP and the closing BRANCH_BIT (a
    LOOP's not-taken successor may not be a branch: pe_isa's branch->branch refusal). The lane's period is still a sum of delays, EXACTLY the tone's.
    NOTE / MIDI / N_EXPECT: the step's note, its MIDI number (A4 = 69, equal temperament), the
    frames a period the step claims -- the pitch judge (run_bench_core.am_judge_for) measures the
    tone's period from the sim's I2S words and checks it against N_EXPECT and the true pitch."""
    NOTE, MIDI, N_EXPECT = "A4", 69, 109
    IDLE_ITER = 1000
    CENTS_MAX = 10.0

    @classmethod
    def true_hz(cls):
        return 440.0 * 2 ** ((cls.MIDI - 69) / 12.0)

    @classmethod
    def idle_split(cls):
        """-> (remainder no-op cycles, LOOP passes) of the idle mark"""
        idle = cls.idle()
        n = (idle - 20) // cls.IDLE_ITER
        if n < 1:                       # (a count above the LOOP's field: pe_isa.act_loop refuses it)
            raise ValueError("idle %d: %d LOOP passes" % (idle, n))
        r = idle - n * cls.IDLE_ITER
        if not 20 <= r <= 1023:
            raise ValueError("idle %d: remainder %d outside 20..1023" % (idle, r))
        return r, n

    @classmethod
    def dmx_program(cls, w0, tx, q):
        """AvDemo.dmx_program's BREAK / MAB / slot LOOP word for word; the idle mark = a LOOP of
        IDLE_ITER-cycle passes + a remainder no-op; the closing BRANCH_BIT back to the BREAK"""
        p = [I.act(I.OP_LEVEL, tx, 0, 1000)]
        rest = cls.BREAK - 1000
        while rest > 0:
            x = min(rest, 1000)
            p.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
            rest -= x
        p.append(I.act(I.OP_LEVEL, tx, 1, cls.MAB))
        head = w0 + len(p)
        p += [I.act(I.OP_LEVEL, tx, 0, cls.BIT), I.act_shift_timed(tx, cls.BIT, 8, q=q),
              I.act(I.OP_LEVEL, tx, 1, 2 * cls.BIT + cls.MTBS - I.BR_W_MIN),
              I.act_loop(cls.NSLOT, head, I.BR_W_MIN)]
        r, n = cls.idle_split()
        ihead = w0 + len(p)
        p += [I.act(I.OP_LEVEL, I.PIN_NONE, 0, cls.IDLE_ITER - I.BR_W_MIN),
              I.act_loop(n, ihead, I.BR_W_MIN)]
        # the remainder AFTER the idle LOOP: a LOOP's not-taken successor may not be a branch
        p.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, r))
        p.append(I.act_branch_bit(cls.JUMP, 0, w0, I.BR_W_MIN))
        return p


#: (12-21) the proven light settings (Czgor 7CH from address 1: dimmer, R, G, B, strobe, mode,
#: speed); gradient (mode 85) and the sound-active mode are NOT proven on the light: not used
AM_LIGHTS = {
    "red":    (255, 255, 0, 0, 0, 0, 0),
    "green":  (255, 0, 255, 0, 0, 0, 0),
    "blue":   (255, 0, 0, 255, 0, 0, 0),
    "white":  (255, 255, 255, 255, 0, 0, 0),
    "purple": (255, 255, 0, 255, 0, 0, 0),
    "amber":  (255, 255, 100, 0, 0, 0, 0),
    "strobe": (255, 255, 255, 255, 128, 0, 0),
    "jump":   (255, 0, 0, 0, 0, 185, 128),
}
#: (12-21) the notes: MIDI number and frames a period N (fS = 60 MHz / 1248 = 48,076.9 Hz). N = the
#: EVEN neighbour of fS / f where its detune is within 10 cents (a clean square, equal halves),
#: else the nearer one: A4's even neighbour 110 is -11.6 cents, so A4 = 109 (54 / 55 halves);
#: A3 = 218 = 2 x 109 (the A3-A4 octave exact)
AM_NOTES = {"A3": (57, 218), "B3": (59, 194), "C4": (60, 184), "D4": (62, 164), "E4": (64, 146),
            "G4": (67, 122), "A4": (69, 109)}
#: (12-21) THE SEQUENCE: A natural minor, A3 C4 E4 A4 G4 E4 D4 C4 B3 A3; one light a note (A red,
#: C amber, E purple, G white, D green, B blue), the jump show on the top note A4, the strobe on
#: the last A3; no two neighbours share a light
AM_SEQ = [("A3", "red"), ("C4", "amber"), ("E4", "purple"), ("A4", "jump"), ("G4", "white"),
          ("E4", "purple"), ("D4", "green"), ("C4", "amber"), ("B3", "blue"), ("A3", "strobe")]


def _am_step(note, light, n=None):
    midi, n0 = AM_NOTES[note]
    n = n0 if n is None else n
    tone = type("AmTone_%d" % n, (AvTone,), dict(
        TONE_FRAMES=n, __doc__="AvTone at %d frames a period" % n))
    return type("AmStep_%s_%s" % (note, light), (AmStep,), dict(
        TONE=tone, PERIOD=n * AvTone.FRAME, CHANNELS=AM_LIGHTS[light], NOTE=note, MIDI=midi,
        NAME="bench_am_%s_%s_%d.hex" % (note.lower(), light, n),
        N_EXPECT=n0, __doc__="AmStep: %s (N %d), light %s %s" % (note, n, light, AM_LIGHTS[light])))


AM_SET = {"am%02d_%s_%s" % (k + 1, nt.lower(), lt): _am_step(nt, lt) for k, (nt, lt) in enumerate(AM_SEQ)}
#: (12-21) THE MUST-FIRE: step 4's note and light CLAIMED (A4, N_EXPECT 109) but the tone fed at
#: N = 110 (437.06 Hz, -11.6 cents) -- the pitch judge must go red -- and the image at DS / DT
#: 255 / 255 (av_loose's) -- the DMX judge must go red. The arm passes only if BOTH fire.
AmLoose = _am_step("A4", "jump", n=110)


# ================================================================ (12-21) THE MELODY: 30 s, one run
#: (12-22, Nathan: "more variety") THE LIGHT FOLLOWS THE NOTES: 16 scenes (the engine's maximum) on
#: the light's 7CH map from DMX address 1 (dimmer, R, G, B, strobe, mode, speed). Only channel
#: settings already proven on HW-SB5 are used: mode 0, strobe 0 or 128; RGB / dimmer are plain levels.
#: A note's colour is its pitch class; its dimmer is FULL on a bar's downbeat or a note of >= 2 beats,
#: else MID; a detached note's silent tail is BLACK (the light pulses with the notes); the last A = strobe.
NOTE_RGB = {"A": (255, 0, 0), "B": (255, 100, 0), "C": (0, 255, 0), "D": (0, 0, 255),
            "E": (255, 0, 255), "F": (0, 255, 255), "G": (255, 255, 255)}
DIM_FULL, DIM_MID = 255, 110
GLUE_LIGHTS = {}
for _pc, _rgb in NOTE_RGB.items():
    GLUE_LIGHTS[_pc + "_full"] = (DIM_FULL,) + _rgb + (0, 0, 0)
    GLUE_LIGHTS[_pc + "_mid"] = (DIM_MID,) + _rgb + (0, 0, 0)
GLUE_LIGHTS["black"] = (0, 0, 0, 0, 0, 0, 0)
GLUE_LIGHTS["strobe"] = (255, 255, 255, 255, 128, 0, 0)
assert len(GLUE_LIGHTS) == 16


class AvMelody(AvDemo):
    """(12-21, a2/glue-repeat) A 30 s PIECE IN A MINOR AT 120 BPM WITH THE LIGHT ON ITS PHRASES, ONE RUN.

    THE CHIP SIDE IS AvDemo's, UNCHANGED: the same image (I2STone's lane 0 -> the PCM5102A, the
    41-slot DMX lane 1 -> AB18 -> the MAX3485), the same table, the same recorded two-queue
    schedule (bench_feed.av_record: 431 pushes + mark, one 119,808-cycle loop). ONLY THE BYTES
    differ: every I2S push and DMX slots 0-7 are SYN entries (pe_bench_core 'F' flag bit 3)
    whose byte comes from the glue's content engine (pe_bench_song): a phase-accumulator square
    at AMP 0x0800 (-24.1 dBFS, AvTone's level) and the scene table GLUE_LIGHTS; the song table
    ('M') walks the notes, frame-exact, and wraps (the piece repeats while the loop runs).
    I2S selectors per frame: L_hi 00, L_lo 01, R_hi 00, R_lo 03 (bit 1: the frame ends);
    DMX: slot 0 C0 (start code + LATCH the scene), slots 1-7 80..86 (channel 0..6), 8-40 literal 0.

    THE PIECE (PHRASES): 15 bars of 4/4 = 60 beats = 30.0 s; starts and ends on A; eighths to
    whole notes; G#4 (A harmonic minor's leading tone) only in the last cadence. A note is
    DETACHED (its last GAP_S silent) unless it is SLURRED into the next ("~"): the eighth runs.
    (12-22) The light changes on EVERY NOTE (light_for): colour = pitch class, dimmer accent on
    downbeats / long notes, black in a detached note's tail; the phrase's "strobe" label still
    marks the last A. (Before 12-22: one scene per 2-bar phrase.)"""
    NAME = AvDemo.NAME                    # the same image file name as the AV demo's
    FRAME = AvTone.FRAME                  # 1248 cycles: fS = 48,076.92 Hz
    BPM = 120
    AMP = AvTone.TONE_A                   # 0x0800 = -24.1 dBFS
    GAP_S = 0.0125                        # a detached note's silent tail
    ACC_BITS = 24
    #: (2026-12-22, NATHAN'S RULING: "yes rule it to include the measured glue delay yes the honest fix") THE
    #: GLUE'S PIPELINE DELAY between the DMX scene latch and the I2S wire: the scene latched at a DMX start
    #: code is the entry playing GLUE_DELAY_FRAMES I2S frames BEFORE the frame on the wire at that slot 0.
    #: MEASURED on HW-SB6 (av_melody take 1, 12-22): a constant -11-frame latch offset over all 16,942 DMX
    #: frames; 8 of 113 light changes, all into black, were seen 2.483-2.566 ms after their entry -- past
    #: the old window (one loop + BREAK + MAB + 8 slots = 2.465 ms), which omitted this delay. The light
    #: window is now one loop + GLUE_DELAY_FRAMES x FRAME + 8 slots (light_window_cycles) = 2.581 ms.
    GLUE_DELAY_FRAMES = 11
    #: (12-22, Nathan's go: the MAB fix) MAB 780 cycles = 13.0 us on the melody, not AvDemo's 720 = exactly
    #: E1.11's 12 us minimum: the lanes' dispatch jitter measured -2..+0 cycles on it (718 / 719 on frames
    #: 12 / 25, the old glue + av_jump too), so the worst case is now 778 = 12.97 us (58 cycles of margin).
    #: The 60 cycles come from the idle mark (idle() = 3,771): the frame stays 119,808. (Merge note: the
    #: fix is scoped to AvMelody, the image the melody took ran with; AvDemo / AmStep keep 720.) (12-27:
    #: Nathan's ruling put 780 on AvDemo / AmStep too; this line now matches the parent and stays explicit.)
    MAB = 780

    @classmethod
    def light_window_cycles(cls):
        """the latest a light change may be SEEN (its slot 7's end) after its entry's start on the wire:
        one DMX loop (the latch just missed) + the glue's delay + slots 0-7"""
        return cls.PERIOD + cls.GLUE_DELAY_FRAMES * cls.FRAME + 8 * cls.SLOT
    PHRASES = [                           # (light, [(note, beats), ...]); "~": slurred into the next
        ("red",    [("A4", 1), ("C5", 1), ("E5", 1), ("D5", .5), ("C5", .5), ("B4", 1), ("G4", 1), ("A4", 2)]),
        ("amber",  [("C5", 1), ("D5", 1), ("E5", 1.5), ("D5", .5), ("E5", 4)]),
        ("blue",   [("F5", 1), ("E5", 1), ("D5", 1), ("C5", 1), ("B4~", .5), ("C5~", .5), ("D5~", .5), ("E5", .5), ("C5", 2)]),
        ("purple", [("A4", 1), ("B4", 1), ("C5", 1), ("A4", 1), ("E5", 4)]),
        ("green",  [("A5", 1.5), ("G5", .5), ("F5", 1), ("E5", 1), ("D5", 1), ("F5", 1), ("E5", 2)]),
        ("white",  [("C5~", .5), ("D5~", .5), ("E5~", .5), ("F5", .5), ("E5", 1), ("C5", 1), ("D5", 1), ("B4", 1), ("C5", 2)]),
        ("amber",  [("E5", 1), ("D5", 1), ("C5", 1), ("B4", 1), ("C5~", .5), ("B4~", .5), ("A4~", .5), ("B4", .5), ("G#4", 2)]),
        ("strobe", [("A4", 4)]),
    ]
    NOTE_SEMI = {"C": -9, "C#": -8, "D": -7, "D#": -6, "E": -5, "F": -4, "F#": -3, "G": -2, "G#": -1,
                 "A": 0, "A#": 1, "B": 2}

    @classmethod
    def clk_hz(cls):
        """the board's clock (fpga/board.yaml through model/clock.py), never typed"""
        import clock
        return clock.target_hz("fpga")

    @classmethod
    def fs(cls):
        return cls.clk_hz() / cls.FRAME

    @classmethod
    def freq(cls, note):
        """equal temperament, A4 = 440 Hz"""
        n, o = note[:-1], int(note[-1])
        return 440.0 * 2 ** ((cls.NOTE_SEMI[n] + 12 * (o - 4)) / 12)

    @classmethod
    def inc(cls, f):
        return int(round(f * (1 << cls.ACC_BITS) / cls.fs()))

    @classmethod
    def scenes(cls):
        """the 'M' scene table: GLUE_LIGHTS in order, 16 bytes each (channels 0-6, then 0)"""
        return [list(ch) + [0] * (16 - len(ch)) for ch in GLUE_LIGHTS.values()]

    @classmethod
    def light_for(cls, nt, b0, b1, phrase_light):
        """the scene name for note nt over beats b0..b1 (see GLUE_LIGHTS)"""
        if phrase_light == "strobe":
            return "strobe"
        full = (b0 % 4 == 0) or (b1 - b0 >= 2)
        return nt[0] + ("_full" if full else "_mid")

    @classmethod
    def notes(cls, phrases=None):
        """[(note, beat0, beat1, slur, light)] over the piece"""
        out, b = [], 0.0
        for light, ns in (phrases or cls.PHRASES):
            for nt, beats in ns:
                out.append((nt.rstrip("~"), b, b + beats, nt.endswith("~"), light))
                b += beats
        return out

    @classmethod
    def song(cls, phrases=None, scale=1.0):
        """THE SONG TABLE: [dict(rest, scene, inc, dur, note, f, beat0, beat1, light, frame0)].
        Note k's start frame = round(beat0 x frames_per_beat x scale) -- boundaries quantised to the
        I2S frame, never accumulating; a detached note's last round(GAP_S x fS x scale) frames are
        a REST entry. `scale` < 1 (the simulation excerpt): every length scaled, pitches real."""
        fpb = cls.fs() * 60.0 / cls.BPM * scale
        gap = max(1, int(round(cls.GAP_S * cls.fs() * scale)))
        lights = list(GLUE_LIGHTS)
        out = []
        for nt, b0, b1, slur, light in cls.notes(phrases):
            f0, f1 = int(round(b0 * fpb)), int(round(b1 * fpb))
            f = cls.freq(nt)
            light = cls.light_for(nt, b0, b1, light)
            sc = lights.index(light)
            tone = (f1 - f0) if slur else (f1 - f0 - gap)
            out.append(dict(rest=0, scene=sc, inc=cls.inc(f), dur=tone, note=nt, f=f, beat0=b0,
                            beat1=b1, light=light, frame0=f0, slur=slur))
            if not slur:
                out.append(dict(rest=1, scene=lights.index("black"), inc=0, dur=gap, note="rest",
                                f=0.0, beat0=b1, beat1=b1, light="black", frame0=f1 - gap, slur=False))
        return out

    @classmethod
    def payload(cls, song, amp=None):
        """the 'M' payload (without 'M' and the checksum): AH AL NS scenes NH NL entries"""
        amp = cls.AMP if amp is None else amp
        sc = cls.scenes()
        p = [(amp >> 8) & 0xFF, amp & 0xFF, len(sc)] + [b for s in sc for b in s]
        p += [(len(song) >> 8) & 0xFF, len(song) & 0xFF]
        for e in song:
            if not (1 <= e["dur"] < 1 << 24 and 0 <= e["inc"] < 1 << 23 and 0 <= e["scene"] < len(sc)):
                raise ValueError("song entry %r out of range" % e)
            p += [e["rest"], e["scene"], (e["inc"] >> 16) & 0xFF, (e["inc"] >> 8) & 0xFF, e["inc"] & 0xFF,
                  (e["dur"] >> 16) & 0xFF, (e["dur"] >> 8) & 0xFF, e["dur"] & 0xFF]
        return p


class EthHello:
    """(12-20, Nathan: the video) 10BASE-T HELLO: run_10baset's image UNCHANGED (B8 passed on HW-SB5
    12-20: 7,388 frames into a stock PC NIC, 0 errors), the 46-byte payload = a readable MESSAGE
    instead of 20h..4Dh. The chip computes the FCS itself (CRC unit, CRC-32), so a new message needs
    no new image: the host feeds preamble, SFD, the 60 frame bytes, the NLP's 01. On the PC: Wireshark,
    filter `eth.type == 0x88b5`, the message in the bytes pane, one frame per 16 ms."""
    GEN = "run_10baset"
    NAME = "eth_hello_bench.hex"
    MESSAGE = b"Hello, world! from a Tiny Tapeout chip (PE)"

    @classmethod
    def payload(cls):
        assert len(cls.MESSAGE) <= 46, len(cls.MESSAGE)
        return cls.MESSAGE.ljust(46, b" ")

    @classmethod
    def frame(cls):
        import run_10baset as E
        return E.DEST + E.SRC + E.ETYPE + cls.payload()

    @classmethod
    def feed(cls):
        return bytes([0x55] * 7 + [0xD5]) + cls.frame() + bytes([0x01])

    @classmethod
    def image(cls):
        import run_10baset as E
        return E.image()


class UartHello:
    """(12-20, Nathan: the video) UART HELLO: test/uart_tx.py's published UART-tx lane UNCHANGED at its
    rated 115200 (T = clock.per_rate = 521 at 60 MHz; window-certified, run_uarttx), TX = uo_out[0] (8)
    -> J11 A20 (board 1), PP. The host feeds ONE message line, LOOPED by the glue (the lane sends
    back to back: ~230 lines a second). The Pico (fpga/bench/pico/uart_listen.py, a PIO receiver on
    GP1) counts the lines and the exact ones. Judge: every frame on the wire (stop bit 1) and the
    text == the message repeated, FROM THE FIRST BYTE (silicon fix #8: no leading 00)."""
    GEN = "run_bench_core"
    NAME = "bench_uart_hello.hex"
    # 50 bytes (the text space-padded to 48 + CR LF): the recording's host top-ups carry an 11-cycle
    # step twice every 50 pushes (12-20, measured: indices 20/39 mod 50); a 45-byte loop never
    # recurs within LOOP_TOL, a 50-byte one does (loop point 2, period 260,500 = 50 x 10 x 521)
    MESSAGE = b"Hello, world! from a Tiny Tapeout chip (PE)".ljust(48) + b"\r\n"
    PIN = 8
    #: the plain UART-tx lane's certified response bound (window certificate, Rr 14 cycles)
    RR = 14

    @classmethod
    def T(cls):
        import uart_tx
        return uart_tx.T_NOMINAL

    @classmethod
    def image(cls):
        import uart_tx
        assert uart_tx.T_NOMINAL == 521, uart_tx.T_NOMINAL
        return uart_tx.build()

    @classmethod
    def decode(cls, dump):
        """the 8N1 frames on the dump's bit 1 at T cycles a bit: [(start cycle, byte, stop ok)]"""
        T = cls.T()
        with open(dump, "rb") as fh:
            a = [(x >> 1) & 1 for x in fh.read()]
        out, i = [], 1
        while i + 10 * T < len(a):
            if a[i] == 0 and a[i - 1] == 1:
                bits = [a[i + T // 2 + T * (k + 1)] for k in range(8)]
                out.append((i, sum(b << k for k, b in enumerate(bits)), a[i + T // 2 + 9 * T] == 1))
                i += 9 * T + T // 2
            else:
                i += 1
        return out

    @classmethod
    def judge(cls, dump):
        fr = cls.decode(dump)
        got = bytes(b for _t, b, _s in fr)
        p = []
        bad = sum(1 for _t, _b, s in fr if not s)
        if bad:
            p.append("%d frames with a stop bit 0" % bad)
        want = (cls.MESSAGE * (len(got) // len(cls.MESSAGE) + 1))[:len(got)]
        if got != want:
            k = next((i for i in range(len(got)) if got[i] != want[i]), len(got))
            p.append("byte %d is %r, the message has %r" % (k, got[k:k + 1], want[k:k + 1]))
        T = cls.T()
        dev = [abs((b[0] - a[0]) - 10 * T) for a, b in zip(fr, fr[1:])]
        if dev and max(dev) > cls.RR:
            p.append("a frame start %d cycles off the 10-bit grid > Rr %d" % (max(dev), cls.RR))
        if len(got) < 2 * len(cls.MESSAGE):
            p.append("%d bytes, want >= 2 whole messages (%d)" % (len(got), 2 * len(cls.MESSAGE)))
        return p, dict(bytes=len(got), lines=got.count(b"\n"), framing_errors=bad, first=got[:len(cls.MESSAGE)],
                       worst_start_dev_cycles=max(dev) if dev else None)


class ServoPwm:
    """HW (new) ESC / servo, standard PWM: a HIGH pulse of PULSE_US every 20 ms (50 Hz), LEVEL-driven,
    no host data (the feed is the mark alone; LOOP). 1000 us = the ESC's zero throttle (arming)."""
    GEN = "run_bench_core"
    NAME = "bench_servo.hex"
    PIN = I.UO1
    PULSE_US = 1000
    PERIOD = 1_200_000                   # 20 ms
    # THE START-UP PULSE (12-19): the FIRST high after release is 122 cycles longer -- the pin is up
    # from the release and the first wait runs after the lane's start-up, the same 122 cycles as
    # ClockOut.START_HIGH (30,122 vs 30,000). Measured on run_bench_core's servo arm (V21-9): the pin
    # high at the dump's cycle 0, first fall at 60,122, then every high 60,000 and every period
    # 1,200,000 (the first rise-to-rise 1,200,122). HW-SB5 12-19: first pulse 1,002.1 us, the rest
    # 1,000.0 us. Deterministic, so JUDGED.
    START_EXTRA = 122

    @classmethod
    def program(cls):
        """LEVEL high, run_10baset.wait_words (LOOP blocks of no-ops) to the pulse's end, LEVEL low,
        wait_words to 20 ms, an always-taken BRANCH back (exact period)"""
        import run_10baset as E
        p = [I.act(I.OP_LEVEL, cls.PIN, 1, 20)]
        p += E.wait_words(cls.PULSE_US * 60 - 20, len(p))
        p.append(I.act(I.OP_LEVEL, cls.PIN, 0, 20))
        p += E.wait_words(cls.PERIOD - cls.PULSE_US * 60 - 20 - I.BR_W_MIN, len(p))
        p.append(I.act_branch_bit(I.UO3, 0, 0, I.BR_W_MIN))
        return p

    @classmethod
    def image(cls):
        lane0 = (cls.PIN, I.PIN_NONE, 1, 40, 0, 20, 30, I.ORDER_LSB)
        return T.image(cls.program(), lane0, used=set())


class ClockOut:
    """HW-5 BOARD CLOCK ACCURACY (OD-7): the chip divides its own clock to a 1 kHz square wave on a
    pin -- LEVEL high, wait_words to 30,000 cycles, LEVEL low, wait_words, an always-taken BRANCH:
    exactly 60,000 board-clock cycles a period, every period (a LEVEL-only lane: no host data, no
    jitter from a feed). Looped (the feed is the mark alone, 1 period). Measured by the DSLogic (a
    long capture, periods counted; its timebase accuracy recorded beside) AND by the Pico
    (fpga/bench/pico/clock_check.py: edges counted against the Pico's own crystal) -- the
    board / Pico ratio does not depend on the analyser. uo_out[1] -> J11 A20 (PP)."""
    GEN = "run_bench_core"
    NAME = "bench_clockout.hex"
    PIN = I.UO1
    HALF = 30000
    PERIOD = 60000
    # THE START-UP HIGH (12-15): the FIRST high after release is longer than HALF -- the program's
    # start (the pin is up from the release; the first wait runs after the lane's start-up). Measured
    # on run_bench_core's clockout arm (V21-9): 30,122 cycles from the dump's start (one cycle after
    # the release), every later high exactly 30,000. The HW-SB5 capture (12-15) shows the same:
    # first high 5,020 samples at 10 MHz (= 30,120 +- 6 cycles). Deterministic, so JUDGED (not skipped).
    START_HIGH = 30122

    @classmethod
    def program(cls):
        import run_10baset as E
        p = [I.act(I.OP_LEVEL, cls.PIN, 1, 20)]
        p += E.wait_words(cls.HALF - 20, len(p))
        p.append(I.act(I.OP_LEVEL, cls.PIN, 0, 20))
        p += E.wait_words(cls.HALF - 20 - I.BR_W_MIN, len(p))
        p.append(I.act_branch_bit(I.UO3, 0, 0, I.BR_W_MIN))
        return p

    @classmethod
    def image(cls):
        lane0 = (cls.PIN, I.PIN_NONE, 1, 40, 0, 20, 30, I.ORDER_LSB)
        return T.image(cls.program(), lane0, used=set())


# ================================================================ WS2812B NeoPixel Stick 8
class Ws2812:
    """THE WS2812B FRAME from the symbol generator, with the T1L fix (track0_addons/PHASE_A.md
    section 1): K = 3 slots [20, 24, 35], A = [HIGH, D, LOW] -> T0H 20 (333 ns), T1H 44 (733),
    T0L 59 (983), T1L 35 (583); a bit 79 cycles (1,317 ns). Meets BOTH datasheet tables: WS2812B-V5
    (T0H 220-380, T1H 580-1000, T0L 580-1000, T1L 580-1000 ns, RES > 280 us) and the older WS2812B
    (T0H 400 +-150, T1H 800 +-150, T0L 850 +-150, T1L 450 +-150 ns, RES > 50 us) -- the stick's die is
    UNVERIFIED, so both. (The old bench image ws2812_sub3_rearm21 fails T1L: PHASE_A.)
    THE PROGRAM (owner lane 0, MSB first, DIN = uo_out[1]): SYMDEF x3; 24 SERs one byte (632 cycles)
    apart (GRB x 8 pixels); then the generator idles LOW (its idle A = 0) -- the latch -- for
    LATCH_US before the once-run ends; parked. One frame a run.
    THE COLOURS (dim, every pixel different, all three channels distinct somewhere, so a GRB/RGB or
    bit-order slip is visible): COLOURS below.
    Judge (judge()): every high pulse classified by the windows of BOTH tables (a 0 or a 1, else a
    violation), every low inside a frame in its window, the 192 bits == the feed's bits MSB first,
    the trailing low >= 280 us (V5 RES)."""
    GEN = "run_bench_core"
    NAME = "bench_ws2812.hex"
    PIN = I.UO1
    SLOTS = (20, 24, 35)
    BIT = sum(SLOTS)                    # 79
    BYTE = 8 * BIT                      # 632
    LAT = 8
    LATCH_US = 320
    COLOURS = [(0x10, 0x00, 0x00), (0x00, 0x10, 0x00), (0x00, 0x00, 0x10), (0x10, 0x10, 0x00),
               (0x00, 0x10, 0x10), (0x10, 0x00, 0x10), (0x08, 0x08, 0x08), (0x20, 0x04, 0x01)]
    #: (lo, hi) ns windows: V5 and the older table; a pulse passes if inside BOTH
    WIN = {"T0H": ((220, 380), (250, 550)), "T1H": ((580, 1000), (650, 950)),
           "T0L": ((580, 1000), (700, 1000)), "T1L": ((580, 1000), (300, 600))}

    #: the latch (and the pre-frame low) in cycles; None = LATCH_US x 60 (the B14 program's 19,200)
    LATCH_CYC = None

    @classmethod
    def latch_cycles(cls):
        return cls.LATCH_CYC if cls.LATCH_CYC is not None else cls.LATCH_US * 60

    @classmethod
    def ncyc(cls):
        """the recording's / the bench run's length: the pre-frame low, the frame, the latch, 3,000"""
        return 3 * len(cls.COLOURS) * cls.BYTE + 2 * cls.latch_cycles() + 3000

    @classmethod
    def variant(cls, name, slots, colours, latch_cycles, hexname):
        """(B26, 12-15) THE SAME PROGRAM with other numbers: the symbol generator's slots [a, d, c]
        (A = [HIGH, D, LOW]: T0H a, T1H a + d, the bit a + d + c; each 1..63, SYMDEF's own check),
        the pixels' (r, g, b), the latch in cycles. fpga/host/loop_ws2812.py builds one from a sniff.
        The class's both-tables `judge` is B14's rule; a variant is judged by loop_ws2812 per table."""
        slots = tuple(int(x) for x in slots)
        return type(name, (cls,), dict(NAME=hexname, SLOTS=slots, BIT=sum(slots), BYTE=8 * sum(slots),
                                       COLOURS=[tuple(int(v) for v in c) for c in colours],
                                       LATCH_CYC=int(latch_cycles)))

    @classmethod
    def feed(cls):
        """GRB per pixel (the WS2812's order), 3 bytes a pixel (B14: 24 bytes)"""
        out = []
        for r, g, b in cls.COLOURS:
            out += [g, r, b]
        return out

    @classmethod
    def program(cls):
        import run_10baset as E
        # uo_out idles HIGH after the load (12-11 sim: a 4 us high before bit 0): drive DIN LOW and
        # hold it LATCH_US first -- a clean reset before the frame
        p = [I.act(I.OP_LEVEL, cls.PIN, 0, 20)]
        p += E.wait_words(cls.latch_cycles(), len(p))
        p += I.act_symdef(list(cls.SLOTS), [I.SG_HIGH, I.SG_D, I.SG_LOW], [I.SG_LOW] * 3, 0, 0, cls.LAT)
        ser = lambda d: I.act_ser(cls.PIN, I.UO2, 8, d)
        p += [ser(cls.BYTE)] * (3 * len(cls.COLOURS))
        latch = cls.latch_cycles()
        while latch > 0:
            x = min(latch, 1000)
            if 0 < latch - x < 20:              # no LEVEL shorter than 20 cycles (as DShot600's rest)
                x = latch - 20
            p.append(I.act(I.OP_LEVEL, I.PIN_NONE, 0, x))
            latch -= x
        return p

    @classmethod
    def image(cls):
        l0, T_HDR = I.ACT_BASE, 40
        prog = cls.program()
        park = l0 + len(prog) * I.ACT_BYTES
        prog.append(I.act(I.OP_REARM, 0, 0, 500))
        hdrs = [I.hdr(cls.PIN, I.PIN_NONE, 1, T_HDR, I.FLAG_SYMGEN, 2 * T_HDR, 3 * T_HDR, l0,
                      order=I.ORDER_MSB)]
        hdrs += [I.hdr(q, q, 0, 500, 0, 200, 240, park) for q in (1, 2, 3, 4)]
        return I.join_image(hdrs, prog)

    @classmethod
    def judge(cls, dump, bit=1, hz=60e6):
        """the pin (dump bit `bit`): pulses -> bits by BOTH tables' windows; == the feed"""
        with open(dump, "rb") as fh:
            raw = fh.read()
        a = [(x >> bit) & 1 for x in raw]
        ns = 1e9 / hz
        runs = []
        for v in a:
            if runs and runs[-1][0] == v:
                runs[-1][1] += 1
            else:
                runs.append([v, 1])
        while runs and runs[0][0] == 0:
            runs.pop(0)
        # the ~2 us after the release before the program's first word (uo_out idles high after the
        # load), then the program's pre-frame low >= 280 us: a reset the pixels discard -- skipped,
        # reported (12-11 sim: 2,033 ns)
        pre = None
        if len(runs) > 2 and runs[1][0] == 0 and runs[1][1] * ns >= 280000:
            pre = runs[0][1] * ns
            runs = runs[2:]
        p, bits = [], []
        inside = lambda w, t: all(lo <= t <= hi for lo, hi in cls.WIN[w])
        for i in range(0, len(runs) - 1, 2):
            (hv, hn), (lv, ln) = runs[i], runs[i + 1]
            th, tl = hn * ns, ln * ns
            last = i + 2 >= len(runs) - 1 or tl > 50000
            if inside("T0H", th):
                bits.append(0)
                if not last and not inside("T0L", tl):
                    p.append("bit %d: T0L %.0f ns outside both tables" % (len(bits) - 1, tl))
            elif inside("T1H", th):
                bits.append(1)
                if not last and not inside("T1L", tl):
                    p.append("bit %d: T1L %.0f ns outside both tables" % (len(bits) - 1, tl))
            else:
                p.append("bit %d: a high of %.0f ns is neither T0H nor T1H (both tables)" % (len(bits), th))
                bits.append(None)
            if last:
                if tl < 280000 and i + 2 < len(runs):
                    p.append("the reset low %.1f us < 280 us (V5 RES)" % (tl / 1000))
                break
        want = [(b >> (7 - k)) & 1 for b in cls.feed() for k in range(8)]
        if bits[:len(want)] != want:
            k = next((j for j, (x, y) in enumerate(zip(bits, want)) if x != y), min(len(bits), len(want)))
            p.append("bit %d decoded %s, want %s (%d bits decoded, want %d)"
                     % (k, bits[k] if k < len(bits) else None, want[k] if k < len(want) else None,
                        len(bits), len(want)))
        return p, dict(bits=len(bits), pre_frame_high_ns=pre)


class Ws2812Sk6812(Ws2812):
    """(B14, 12-16, Nathan) THE SAME FRAME, timed for THE STICK ON THE BENCH: Adafruit 1426, SKC6812
    LEDs (no longer unverified). Ws2812's both-tables timing (T1L 583 ns inside a 580-600 ns overlap)
    left 3 ns of margin, below what the bench analyser can resolve: HW-SB5 12-16 decoded all 192 bits
    right but measured T1L 560-567 ns (records/ws2812_2026-12-16_hwsb5.json). Slots [18, 18, 36]:
    T0H 18 (300 ns), T1H 36 (600), T0L 54 (900), T1L 36 (600), a bit 72 (1,200 ns) -- each in the
    middle of the SK6812 RGB 5050 datasheet's window (T0H 150-450, T1H 450-750, T0L 750-1050, T1L
    450-750 ns, RES >= 80 us), +-150 ns of margin. The latch stays 320 us. Judged on ONE table: the
    SK6812's. Ws2812 itself is unchanged (tier1's chipws replays it cycle for cycle)."""
    NAME = "bench_ws2812_sk.hex"
    SLOTS = (18, 18, 36)
    BIT = sum(SLOTS)                    # 72
    BYTE = 8 * BIT                      # 576
    WIN = {"T0H": ((150, 450),), "T1H": ((450, 750),), "T0L": ((750, 1050),), "T1L": ((450, 750),)}


class Ws2812Dark(Ws2812Sk6812):
    """(B14 / B26, 12-16, Nathan) GO DARK: the SK6812-timed frame (Ws2812Sk6812's slots) with all 8
    pixels 000000 -- every LED latches OFF. Run before a stick test (B26's stage 0) so whatever lights
    afterwards came from that run alone. Judged as Ws2812Sk6812: 192 zero bits in the SK6812 windows."""
    NAME = "bench_ws2812_dark.hex"
    COLOURS = [(0, 0, 0)] * 8


# ================================================================ SPI target (HW-6)
class SpiTarget:
    """HW-6 SPI TARGET, the Pico 2 as the master (OD-11), mode 0, 2-byte transactions, MOSI captured
    (pe_proto.SPITarget(mode 0, sck = uio[4], mosi = uio[5], mosi=True): MISO out from the host
    feed, MOSI in to the PC; its certified limit with MOSI capture is SCK <= 500 kHz, T_ext 120
    cycles at 60 MHz) PLUS a second lane that drives READY (uo_out[1]) high at the release.
    ⛔ WHY READY: the chip has no back-pressure, and an SPI target's pops happen when the MASTER
    clocks, so the host's pushes must follow the master's transactions. The master (the Pico:
    fpga/bench/pico/spi_master.py; the sim's PEER 20) waits for READY to rise, then runs
    transaction k at READY + D0 + k x PERIOD; the glue pushes transaction k's 2 bytes half a
    PERIOD before it (k >= 1; k = 0's are the prefill). An analytic schedule (`schedule`), proven
    by the switchboard arm: no TX-full, no underrun, every MISO byte the feed's.
    PINS: SCK uio[4] <- AA20 (IN), MOSI uio[5] <- AB21 (IN; its 4.7k pull-up is harmless on an
    input driven by the Pico), CS uio[6] <- AB18 (IN), MISO uio[7] -> AA18 (PP), READY uo_out[1] ->
    AB22 (PP). The bytes: MISO k = A0+k, 50+k; MOSI k (the master's) = 30+k, C0+k."""
    GEN = "run_bench_core"
    NAME = "bench_spitgt.hex"
    SCK, MOSI, CS, MISO, READY = 4, 5, 6, 7, 9
    D0, PERIOD, N = 60000, 120000, 6           # 1 ms, 2 ms, 6 transactions
    SCK_HZ = 500_000
    MODE = 0                                    # SPI mode (pe_proto.SPITarget mode)
    MOSI_CAP = True                             # MOSI captured to the PC (certified to 500 kHz only)

    @classmethod
    def lanes_headers(cls):
        from make_smoke_image import OP_LEVEL, OP_REARM
        tg = P.SPITarget(mode=cls.MODE, sck=cls.SCK, mosi_pin=cls.MOSI, mosi=cls.MOSI_CAP)
        lanes = {0: tg.program(), 1: [(OP_LEVEL, cls.READY, 1, 40, 0), (OP_REARM, 0, 0, 500, 0)]}
        hdrs = {0: tg.header(), 1: (cls.READY, I.PIN_NONE, 1, 40, 20, 30)}
        return lanes, hdrs, tg

    @classmethod
    def image(cls):
        lanes, hdrs, tg = cls.lanes_headers()
        return P.image(lanes, hdrs, t_ext=tg.t_ext(cls.SCK_HZ))

    @classmethod
    def miso(cls):
        return [b for k in range(cls.N) for b in (0xA0 + k, 0x50 + k)]

    @classmethod
    def mosi(cls):
        return [b for k in range(cls.N) for b in (0x30 + k, 0xC0 + k)]

    @classmethod
    def schedule(cls):
        """[(off, tag, byte)]: the prefill (transaction 0's) at 3 / 17, then transaction k's at
        D0 + k PERIOD - PERIOD / 2 (k >= 1); -> (pushes, the run's end)"""
        b = cls.miso()
        out = [(3, 0, b[0]), (17, 0, b[1])]
        for k in range(1, cls.N):
            t = cls.D0 + k * cls.PERIOD - cls.PERIOD // 2
            out += [(t, 0, b[2 * k]), (t + 14, 0, b[2 * k + 1])]
        return out, cls.D0 + cls.N * cls.PERIOD


class SpiTarget1M(SpiTarget):
    """(12-20, Nathan's go) THE 1 MHz MODE-0 WITNESS for premises.PICO_SPI_SCK / PICO_SPI_TCSS: SpiTarget
    with the Pico at SCK 1 MHz (spi_master.main('ok', sck_hz=1_000_000)), MISO ONLY: MOSI capture is
    certified to 500 kHz (Wilson 10-18; the 12-20 probe: with MOSI the lane has no certificate at
    T_ext 60 -- 1.6a r 67 > T 60 -- and arming margin -28; MISO-only: B 12, margin 32, first-SCK 118).
    The Pico still sends 30+k, C0+k (the capture judge reads them off the wire); the PC gets nothing."""
    NAME = "bench_spitgt_1m.hex"
    SCK_HZ = 1_000_000
    MOSI_CAP = False


class SpiTargetM1(SpiTarget):
    """(12-20, Nathan's go) THE 500 kHz MODE-1 WITNESS: SpiTarget in mode 1 (CPOL 0, CPHA 1: the chip
    drives MISO at each SCK rise, no bit at the CS fall; MOSI sampled after the fall), MOSI captured;
    the Pico: spi_master.main('ok', spi_mode=1) (its spi16_m1). Same bytes, schedule, pins."""
    NAME = "bench_spitgt_m1.hex"
    MODE = 1


class SpiTargetM1_1M(SpiTarget):
    """(12-24, Nathan's go) THE 1 MHz MODE-1 WITNESS for premises.PICO_SPI_SCK_M1 / PICO_SPI_TCSS_M1 (56b5a094,
    a2/recert-60: certified from the 500 kHz mode-1 rerun; the lane's declared rate is 1 MHz): SpiTargetM1's mode (CPOL 0, CPHA 1) at
    SpiTarget1M's rate, MISO ONLY (MOSI capture is certified to 500 kHz, as SpiTarget1M). The Pico:
    machine.freq(160_000_000), then spi_master.main('ok', sck_hz=1_000_000, spi_mode=1) (its spi16_m1; at
    160 MHz the SM's 4 MHz divider is exactly 40 -- at 150 MHz it is 37.5 and the 12-23 spitgt_1m captures
    saw SCK low 490 ns / a 996 ns period). It still sends 30+k, C0+k (judged off the wire); the PC gets
    nothing. Same bytes, schedule, pins as spitgt."""
    NAME = "bench_spitgt_m1_1m.hex"
    SCK_HZ = 1_000_000
    MOSI_CAP = False
    MODE = 1


class SpiTargetM2(SpiTarget):
    """(12-23) THE 500 kHz MODE-2 PROGRAM (CPOL 1, CPHA 0): SpiTarget in mode 2 -- SCK idles HIGH; the chip
    drives MISO bit 7 at the CS fall and every later bit at an SCK RISE (the trailing edge); both sides
    sample at the FALL (the leading edge); MOSI captured. The Pico: spi_master.main('ok', spi_mode=2)
    (its spi16_m2). Same bytes, schedule, pins as spitgt.
    ⛔ THE CAPTURE DECIDES: a mode-2 image also reads byte-for-byte under a mode-0 master (its change edge
    is then the master's sample edge, a few cycles of hold), so only the pins show the mode: SCK HIGH at
    every CS fall (CPOL) and every data change half a period from the sample edges (CPHA): mode_judge."""
    NAME = "bench_spitgt_m2.hex"
    MODE = 2


class SpiTargetM3(SpiTarget):
    """(12-23) THE 500 kHz MODE-3 PROGRAM (CPOL 1, CPHA 1): SpiTarget in mode 3 -- SCK idles HIGH; no bit at
    the CS fall; the chip drives each MISO bit at an SCK FALL (the leading edge); both sides sample at the
    RISE; MOSI captured. The Pico: spi_master.main('ok', spi_mode=3) (its spi16_m3). Same bytes, schedule,
    pins as spitgt. The capture decides, as SpiTargetM2 (mode_judge)."""
    NAME = "bench_spitgt_m3.hex"
    MODE = 3


class B3bBench:
    """(12-23, Nathan's go: option 1) B3b ON THE BENCH -- the five-lane CONTENTION image, test/b3b_a_image.hex
    (make_smoke_image.build_b3b("a"), byte for byte), all five lanes running, SEVEN lines routed (the
    switchboard has 8 board pins; b3b needs 11):
      lane 0 SPI TARGET mode 0, MISO only (T_ext 1 MHz): SCK uio[4] <- AA20 (IN), CS uio[6] <- AB18 (IN),
             MISO uio[7] -> AA18 (PP); the Pico 2 is the master at 1 MHz (fpga/bench/pico/b3b_peer.py,
             spi_master's spi16), N transactions PERIOD apart from its trigger + D0: MISO A0+k, 50+k
      lane 1 SPI MASTER 1 MHz, one 2-out / 1-in frame a loop: SCLK uo_out[1] -> J11 B20 (PP), CS uo_out[3]
             -> AB22 (PP, also the Pico's TRIGGER); MOSI uo_out[2] unrouted; MISO uio[0] unrouted (reads 1:
             every in-byte FF, as tb_spitgt's MISO held at 1)
      lane 2 I2C address write: SCL uio[1], SDA uio[2] UNROUTED (the glue reads an unrouted uio input as 1:
             the pull-ups; every ACK slot a NACK, as tb_spitgt's bus with no target)
      lane 3 UART TX 115200: uo_out[0] -> AA21 (PP)
      lane 4 UART RX 115200: uio[3] <- AB21 (IN; the board's 4.7k pull-up idles it high); the Pico sends
             U_N frames back to back from its trigger + U_START, byte k = 0x20 + (37 k + 5) % 95
    THE TRIGGER = lane 1's CS FIRST RISE: CS is low from before the release (the pad's pull-down) through
    the lane's first frame (its first action drives CS low at once), so its first rise -- the end of
    frame 1, a fixed frame length after the release -- is one unambiguous edge; the UART-tx line also
    starts low (its start bit is the lane's first action) but its first rise depends on the byte's bits.
    THE FEED (record + schedule): lanes 1-3 pop on their own clocks, so the switchboard simulation is run
    once with only the prefill (+POPLOG: every consume, valid or not) and each later byte n of a queue
    is pushed between pop n-2 (room) and pop n (its use), mid-way; queue 0 is the Pico's: spitgt's rule
    (transaction k's bytes half a PERIOD before it)."""
    GEN = "run_bench_core"
    NAME = "bench_b3b_a.hex"
    ARM = "a"
    TRACKED = os.path.join("test", "b3b_a_image.hex")
    #: board pin -> (mode, chip pin): J11 B20, J11 A20, AA20, AB21, AB18, AA18, AB22, AA21
    TABLE = [("PP", 9), ("OFF", 0), ("IN", 4), ("IN", 3), ("IN", 6), ("PP", 7), ("PP", 11), ("PP", 8)]
    #: the lines, by board pin
    BOARD = dict(MSCLK=0, SCK=2, URX=3, CS=4, MISO=5, MCS=6, UTX=7)
    SCK_HZ, SPIHALF = 1_000_000, 30
    N, D0, PERIOD = 6, 60000, 60000             # the Pico's transactions: 1 ms after its trigger, 1 ms apart
    U_START, U_N, U_GAP, U_T = 6000, 64, 0, 521
    #: lane 3's bytes (judged off the wire, from the first)
    MESSAGE = b"B3b: five lanes, UART tx under contention\r\n"
    #: a push lands >= this many cycles after the pop that makes room, and its end + the 6-cycle
    #: synchroniser window this many before the pop that takes it
    PUSH_MARGIN = 40
    #: the recording pass: its length (every pop the run's end needs) and its loop's period (one push per
    #: queue: 4 x 14 cycles, every queue refilled long before its next consume)
    REC_END, REC_LOOP = 420000, 70
    #: the glue's settle after the mark (pe_bench_core ST_SETTLE): pops in it still need their byte
    SETTLE = 256
    PREFILL_ORDER = (1, 2, 3, 0)                # lane 1 pops first (~30 cycles in), the target last

    @classmethod
    def image(cls):
        import make_smoke_image as M
        import uart_spacing
        img, _plan = uart_spacing.space(M.build_b3b(cls.ARM), ready=None)
        with open(os.path.join(T.ROOT, cls.TRACKED), encoding="ascii") as fh:
            tracked = bytes(int(x, 16) for x in fh.read().split())
        if bytes(img) != tracked:
            raise RuntimeError("build_b3b(%r) != the tracked %s" % (cls.ARM, cls.TRACKED))
        return img

    @classmethod
    def table_bytes(cls):
        mode = dict(OFF=0, IN=1, PP=2, OD=3)
        return [(mode[m] << 4) | p for m, p in cls.TABLE]

    @classmethod
    def bench_plus(cls):
        return ["+PEER=24", "+SPIHALF=%d" % cls.SPIHALF, "+SPID0=%d" % cls.D0, "+SPIPER=%d" % cls.PERIOD,
                "+SPIN=%d" % cls.N, "+B3UN=%d" % cls.U_N, "+B3UGAP=%d" % cls.U_GAP, "+B3USTART=%d" % cls.U_START]

    @classmethod
    def miso(cls):
        return [b for k in range(cls.N) for b in (0xA0 + k, 0x50 + k)]

    @classmethod
    def uart_rx_bytes(cls, n=None):
        return [0x20 + (37 * k + 5) % 95 for k in range(cls.U_N if n is None else n)]

    @classmethod
    def qbyte(cls, q, n):
        """queue q's n-th byte: 0 the MISO pattern; 1 the master's MOSI (unrouted: n); 2 the I2C address
        byte (unrouted, NACKed: 0x10 + 2 n, a write); 3 the UART message, cyclically"""
        if q == 0:
            return cls.miso()[n]
        if q == 1:
            return n & 0xFF
        if q == 2:
            return (0x10 + 2 * n) & 0xFE
        return cls.MESSAGE[n % len(cls.MESSAGE)]

    @classmethod
    def prefill(cls):
        out, t = [], 3
        for q in cls.PREFILL_ORDER:
            for n in range(2):
                out.append((t, q, cls.qbyte(q, n)))
                t += 14
        return out

    @classmethod
    def end(cls, trig):
        """the mark: half a PERIOD after the last transaction's start"""
        return trig + cls.D0 + (cls.N - 1) * cls.PERIOD + cls.PERIOD // 2

    @classmethod
    def schedule(cls, pops, trig, early=None):
        """pops {queue: [consume rt]} (the recording) + the Pico's trigger rt -> (pushes [(off, queue, byte)],
        problems, details). Queues 1-3: byte n >= 2 between pop n-2 + PUSH_MARGIN and pop n - PUSH_MARGIN -
        14, aimed mid-way, for every pop up to the mark + SETTLE (and pushed before the mark); queue 0:
        transaction k >= 1's two bytes at trig + D0 + k PERIOD - PERIOD / 2. Then every push >= 14 after
        the one before (the glue's rule), still inside its window."""
        end = cls.end(trig)
        want = []                                   # (aim, lo, hi, queue, byte)
        p = []
        for q in (1, 2, 3):
            pq = sorted(pops.get(q, []))
            need = [t for t in pq if t <= end + cls.SETTLE]
            if not pq or pq[-1] <= end + cls.SETTLE:
                p.append("queue %d: the recording ends before the run's end needs (last pop %d)" % (q, pq[-1]))
            for n in range(2, len(need)):
                lo, hi = pq[n - 2] + cls.PUSH_MARGIN, min(pq[n] - cls.PUSH_MARGIN - 14, end - 14)
                aim = (pq[n - 2] + pq[n]) // 2 if early is None else pq[n - 2] - early   # early: a must-fire's
                want.append((aim, lo if early is None else 0, hi, q, cls.qbyte(q, n)))
        for k in range(1, cls.N):
            t = trig + cls.D0 + k * cls.PERIOD - cls.PERIOD // 2
            # the room: transaction k-1 took its bytes PERIOD / 2 before; the use: transaction k, PERIOD / 2 after
            want += [(t, t - cls.PERIOD // 2 + 2000, t + cls.PERIOD // 2 - 2000, 0, cls.miso()[2 * k]),
                     (t + 14, t - cls.PERIOD // 2 + 2014, t + cls.PERIOD // 2 - 1986, 0, cls.miso()[2 * k + 1])]
        want.sort()
        pre = cls.prefill()
        out, prev, worst = list(pre), pre[-1][0], None
        for aim, lo, hi, q, b in want:
            t = max(aim, lo, prev + 14, 3)
            if t > hi:
                p.append("queue %d: no room for a push in [%d, %d] (the feed is too dense there)" % (q, lo, hi))
            m = min(t - lo, hi - t)
            worst = m if worst is None else min(worst, m)
            out.append((t, q, b))
            prev = t
        per_q = {q: sum(1 for _t, qq, _b in out if qq == q) for q in range(4)}
        return out, p, dict(trigger=trig, end=end, pushes=len(out), per_queue=per_q, window_margin_min=worst)


# ================================================================ SWD / JTAG (12-25): the chip as the debug HOST
def _tbyte(mode, pin):
    """a routing-table byte {2'b00, mode, pin} (bench_feed.tbyte; modes OFF 0, IN 1, PP 2, OD 3)"""
    return (dict(OFF=0, IN=1, PP=2, OD=3)[mode] << 4) | pin


class SwdDpidr:
    """(12-25) B31 SWD (ARM ADIv5 Serial Wire Debug) -- THE CHIP AS THE DEBUG HOST reads DPIDR: test/run_swd.py's
    image, byte for byte (run_swd.image(); test/run_swd.py:5-19 has the program: line reset, JTAG-to-SWD E79Eh,
    line reset, 4 idle, request A5h = DP read of address 0, 40 samples, 8 idle, REARM; the host feeds 9E E7 A5).
    Level-driven SWCLK (run_swd.py:15-19: the target changes SWDIO at the rise, the chip samples in the LOW
    phase, D after the fall and D before the rise -- not the self-clocked SHIFTIN's own-rise race).
      PINS   SWCLK uo_out[1] (chip pin 9) -> AB22 = board pin 6 (PP); SWDIO uio[2] <-> AB21 = board pin 3 (OD:
             R80's 4.7k on the board is the line's pull-up -- the turnaround / a released target reads 1, as
             tb_t0's od_bus pull-up; pe_bench_core.v header: AB21 is OD / IN only).
      PEER   sim: tb_bench_core PEER 1 (tb_t0 PEER 1 on those board pins). Bench: the Pico 2 EMULATING a
             SINGLE-DROP SW-DP (fpga/bench/pico/swd_target.py: PIO on SWCLK's edges, ACK OK, DPIDR, parity).
             ⛔ A REAL RP2040 / RP2350 WILL NOT ANSWER this program: both are MULTI-DROP SW-DPs (DPv2) that need a
             dormant wake-up (the selection alert) and a TARGETSEL write after the line reset, which the program
             (and src/) does not send; a single-drop part (an STM32 / nRF52 / SAMD SW-DP) or the emulator does.
      CLOCK  at the board's 60 MHz, D = 30 and the LOOP word W = I.BR_W_MIN (33): a plain clock (line reset /
             idle) 2D + W = 93 cycles = 1.55 us (645 kHz); a data clock (request / read) 3D + W = 123 cycles =
             2.05 us (488 kHz); every high phase D + W = 1.05 us, every low phase >= D = 0.5 us. The Pico's PIO at
             150 MHz follows an edge in <= ~5 PIO cycles (~33 ns: 2-cycle synchroniser + wait + out), and the
             chip samples a target bit ~1.55 us after the rise that changed it: > 10x margin, so the bench image
             is run_swd's own (no slower delays needed; `swclk()` prints these numbers).
      READS  NREADS = 8 per run (8 loops; the first is the switch, every later loop's E79Eh reaches a target
             already in SWD mode and is refused as a malformed request: run_swd's non-vacuity). The recording
             is cut right after the 8th read's last push (bench_feed end_rx = 5 x NREADS): 40 PC bytes.
      JUDGES sim arm (run_bench_core `swd`): run_swd.host_judge + peer_judge + sigrok swd on the routed pins,
             part_judges.swd_dpidr, capture_judge.j_swd on the dump, PC == tb_t0's lane-0 RX. Bench:
             part_judges.swd_dpidr on the PC's bytes (every read trn 1, ACK OK, DPIDR == DPIDR, parity, released
             after) and capture_judge.j_swd on a DSLogic capture (SWD decoded off the pins).
      MUST-FIRES (sim arms) swd_badpar (the peer's wrong parity bit) and swd_noswitch (run_swd's noswitch image:
             no E79Eh, the target stays in JTAG mode, ACK 111). Bench faults (`bench.py run --fault`, the
             Pico's mode of the same name): badpar, wrongid (DPIDR WRONG_DPIDR), jtagmode (never answers)."""
    GEN = "run_swd"
    NAME = "swd_dpidr_bench.hex"
    SWCLK, SWDIO = I.UO1, 2                  # chip pins (run_swd.SWCLK / SWDIO)
    BOARD_SWCLK, BOARD_SWDIO = 6, 3          # AB22, AB21
    DPIDR = 0x2BA01477                       # run_swd.DPIDR = tb_t0's default +ID (an ARM SW-DP's)
    WRONG_DPIDR = 0x0BC12477                 # the `wrongid` fault: the RP2040's own SW-DP DPIDR (its 2-wire DP)
    NREADS = 8
    NSAMP = 40                               # run_swd.NREAD: trn, ACK x 3, 32 data, parity, 3 released
    LOOP_CYC = 24000                         # an UPPER bound on one loop (run_swd.py:61 says ~23,600)

    @classmethod
    def image(cls, variant="ok"):
        import run_swd
        return run_swd.image(variant)

    @classmethod
    def feed(cls, variant="ok"):
        import run_swd
        return run_swd.feed(variant)

    @classmethod
    def table(cls):
        t = [0] * 8
        t[cls.BOARD_SWDIO] = _tbyte("OD", cls.SWDIO)
        t[cls.BOARD_SWCLK] = _tbyte("PP", cls.SWCLK)
        return t

    @classmethod
    def ncyc(cls):
        """the tb_t0 recording's length: one loop more than NREADS (end_rx cuts it after the 8th read)"""
        return (cls.NREADS + 1) * cls.LOOP_CYC

    @classmethod
    def swclk(cls, hz=60e6):
        """the program's SWCLK at the board clock, from run_swd's delays (CLOCK above)"""
        import run_swd as SW
        plain, data = 2 * SW.D + SW.W, 3 * SW.D + SW.W
        return dict(plain_cycles=plain, plain_hz=hz / plain, data_cycles=data, data_hz=hz / data,
                    high_us=(SW.D + SW.W) / hz * 1e6, low_min_us=SW.D / hz * 1e6)

    @classmethod
    def judge(cls, pc, cfg=None):
        """the bench's rule on the PC's bytes (part_judges.swd_dpidr)"""
        import part_judges as PJ
        return PJ.judge("swd_dpidr", bytes(pc), dict(cfg or {}, swd_reads=cls.NREADS))


class JtagIdcode:
    """(12-25) B32 JTAG (IEEE 1149.1) -- THE CHIP AS THE TAP MASTER reads IDCODE: test/run_jtag.py's image, byte for
    byte (run_jtag.image(); test/run_jtag.py:5-19: TMS walk 5Fh = Test-Logic-Reset x 5, Run-Test/Idle, Select-DR,
    Capture-DR; 00h one bit = Shift-DR; 32 TDO samples (8 + 8 + 8 + 7, LEVEL TMS 1, the 32nd into Exit1-DR); 01h
    two bits = Update-DR, Run-Test/Idle; REARM). Self-clocked SHIFT / SHIFTIN: TMS / TDI change with TCK low and
    the TAP samples them at the rise; the TAP changes TDO at the fall and the chip samples it at its own rise, D
    after. After Test-Logic-Reset the IDCODE instruction is selected: no IR scan.
      PINS   TCK uo_out[1] (9) -> AA20 = board pin 2 (PP); TMS uo_out[2] (10) -> AB18 = board pin 4 (PP); TDI
             uo_out[3] (11) -> AB22 = board pin 6 (PP); TDO uio[0] <- AA18 = board pin 5 (IN). B12's (spitgt's)
             rows and 330 ohm lines; AB21 (board 3) is OFF.
      PEER   sim: tb_bench_core PEER 2 (tb_t0 PEER 2 on those board pins). Bench: the Pico 2 EMULATING a TAP that
             returns IDCODE after Test-Logic-Reset (fpga/bench/pico/jtag_tap.py: PIO on TCK's edges).
      CLOCK  TCK = 2D = 60 cycles = 1 us (1 MHz) inside every self-clocked word, 500 ns each phase; the Pico's
             PIO follows an edge in ~33 ns and drives TDO ~500 ns before the chip's sampling rise: > 10x margin,
             the bench image is run_jtag's own.
      READS  NREADS = 8 per run; 5 PC bytes a read (three bytes, a 7-bit push, a 1-bit push: run_jtag.ids);
             the recording cut after the 8th read (end_rx = 5 x NREADS).
      JUDGES sim arm (run_bench_core `jtag`): run_jtag.host_judge + the TAP's JTAGCAP + sigrok jtag on the
             routed pins, part_judges.jtag_idcode, capture_judge.j_jtag on the dump, PC == tb_t0's lane-0 RX.
             Bench: part_judges.jtag_idcode (every read == IDCODE, bit 0 = 1) and capture_judge.j_jtag (the TAP
             walked off the pins: 16-state controller over TMS at the TCK rises, every Shift-DR scan's TDO).
      MUST-FIRES (sim arms) jtag_bypass (the TAP's reset instruction BYPASS: reads FFFFFFFE) and jtag_short
             (run_jtag's short image: the walk one clock short, every bit one late). Bench faults: bypass, wrongid
             (IDCODE WRONG_IDCODE)."""
    GEN = "run_jtag"
    NAME = "jtag_idcode_bench.hex"
    TCK, TMS, TDI, TDO = I.UO1, I.UO2, I.UO3, 0
    BOARD_TCK, BOARD_TMS, BOARD_TDO, BOARD_TDI = 2, 4, 5, 6       # AA20, AB18, AA18, AB22
    IDCODE = 0x4BA00477                      # run_jtag.IDCODE = tb_t0's PEER 2 default +ID (an ARM JTAG-DP's)
    BYPASS_READ = 0xFFFFFFFE                 # BYPASS captures 0, then shifts TDI's 1s (tb_t0's {31'h0, tdi})
    WRONG_IDCODE = 0x6BA00477                # the `wrongid` fault: the same part number, version 6
    NREADS = 8
    LOOP_CYC = 13000                         # an UPPER bound (run_jtag.NCYC = 26000 holds two loops)

    @classmethod
    def image(cls, variant="ok"):
        import run_jtag
        return run_jtag.image(variant)

    @classmethod
    def feed(cls, variant="ok"):
        import run_jtag
        return run_jtag.feed(variant)

    @classmethod
    def table(cls):
        t = [0] * 8
        t[cls.BOARD_TCK] = _tbyte("PP", cls.TCK)
        t[cls.BOARD_TMS] = _tbyte("PP", cls.TMS)
        t[cls.BOARD_TDO] = _tbyte("IN", cls.TDO)
        t[cls.BOARD_TDI] = _tbyte("PP", cls.TDI)
        return t

    @classmethod
    def ncyc(cls):
        return (cls.NREADS + 1) * cls.LOOP_CYC

    @classmethod
    def tck(cls, hz=60e6):
        import run_jtag as JT
        return dict(period_cycles=2 * JT.D, hz=hz / (2 * JT.D), phase_us=JT.D / hz * 1e6)

    @classmethod
    def judge(cls, pc, cfg=None):
        import part_judges as PJ
        return PJ.judge("jtag_idcode", bytes(pc), dict(cfg or {}, jtag_reads=cls.NREADS))


#: (12-23) the SPI-target sampling margin's floor, as a fraction of the SCK period: a clean waveform changes
#: its data at the change edges, half a period from every sample edge (the chip's MISO a few cycles later);
#: the wrong CPHA (or a change edge on the sample edge) puts a change within the chip's latency of one
SPITGT_MARGIN_FRAC = 0.25


def _lv(ts, l0, t):
    """the level of an edge list (sorted times, initial level l0) at time t (an edge AT t counts)"""
    import bisect
    return l0 ^ (bisect.bisect_right(ts, t) & 1)


def spitgt_mode_judge(S, ed, tick_s):
    """(12-23) THE MODE OFF THE PINS of an SPI-target run (SpiTarget classes; shared by the switchboard arm
    on its dump and fpga/host/capture_judge.py on a DSLogic capture). ed: {"SCK", "MOSI", "CS", "MISO":
    (sorted edge times in ticks, the initial level)}; tick_s: seconds a tick.
      CPOL    SCK == S.MODE >> 1 at EVERY CS fall
      CPHA    the sample edges (rises in modes 0 / 3, falls in 1 / 2): every MOSI / MISO change strictly
              inside a CS-low frame >= SPITGT_MARGIN_FRAC of the period from the nearest sample edge of its
              frame (the data was stable where it was taken; the wrong CPHA changes it AT the sample edge)
    -> (problems, details)"""
    cpol, cpha = S.MODE >> 1, S.MODE & 1
    cs_t, cs0 = ed["CS"]
    sck_t, sck0 = ed["SCK"]
    frames = []
    for i, t in enumerate(cs_t):
        if _lv(cs_t, cs0, t) == 0:
            nxt = [u for u in cs_t[i + 1:] if _lv(cs_t, cs0, u) == 1]
            frames.append((t, nxt[0] if nxt else None))
    lv = [_lv(sck_t, sck0, f) for f, _r in frames]
    want_dir = 1 if S.MODE in (0, 3) else 0
    p, margin, nsmp = [], None, []
    for f, r in frames:
        r = float("inf") if r is None else r
        smp = [t for t in sck_t if f < t < r and _lv(sck_t, sck0, t) == want_dir]
        nsmp.append(len(smp))
        for k in ("MOSI", "MISO"):
            for c in ed[k][0]:
                if f < c < r and smp:
                    m = min(abs(c - x) for x in smp)
                    margin = m if margin is None else min(margin, m)
    per = 1.0 / S.SCK_HZ
    det = dict(mode=S.MODE, cpol=cpol, cpha=cpha, cs_falls=len(frames), sck_at_cs_fall="".join(map(str, lv)),
               sample_edge="rise" if want_dir else "fall",
               data_margin_ns=None if margin is None else round(margin * tick_s * 1e9, 1),
               margin_floor_ns=round(SPITGT_MARGIN_FRAC * per * 1e9, 1))
    if not frames:
        p.append("MODE: no CS fall")
    bad = [i for i, x in enumerate(lv) if x != cpol]
    if bad:
        p.append("MODE: SCK %d at CS fall(s) %s of %d, want CPOL %d (not mode %d)"
                 % (1 - cpol, bad[:6], len(lv), cpol, S.MODE))
    if frames and (margin is None or margin * tick_s < SPITGT_MARGIN_FRAC * per):
        p.append("MARGIN: a data change %s ns from an SCK %s (the mode-%d sample edge), want >= %s ns: the data "
                 "moved where it is taken (the wrong CPHA)" % (det["data_margin_ns"], det["sample_edge"], S.MODE,
                                                               det["margin_floor_ns"]))
    return p, det


def spitgt_dump_edges(dump, pins):
    """a tb_bench_core dump (one byte a cycle, bit i = board pin i) -> {name: (edge cycles, initial level)}
    for pins {name: board pin}"""
    with open(dump, "rb") as fh:
        raw = fh.read()
    out = {}
    for name, b in pins.items():
        if not raw:
            out[name] = ([], 0)
            continue
        l0 = (raw[0] >> b) & 1
        ts, prev = [], l0
        for k, x in enumerate(raw):
            v = (x >> b) & 1
            if v != prev:
                ts.append(k)
                prev = v
        out[name] = (ts, l0)
    return out


# ================================================================ USB device pins (HW-3)
class UsbPins:
    """HW-3 USB KEYBOARD through the switchboard -- the GLUE's promises (fpga/sim/run_fpga_usb.py's,
    for the switchboard): test/usbdev.py's certified device program (DM = uio[2], DP = uio[3]),
    D+ = uio[3] PP <-> J11 B20, D- = uio[2] PP <-> J11 A20 (PP now feeds the pad back: the chip
    reads the bus while it listens), the soft-attach pull-up = chip pin 12 (HI) PP on AB18 (high
    only while the run is live; 1.5k from AB18 to D- on the breadboard: a LOW-speed device).
    The sim checks the pins both ways (PEER 21 drives J / K / SE0 on D+ / D- and the chip's uio_in
    must follow while it is not driving) and the attach pad; enumeration is the bench's (a PC host;
    the replayed schedule does not matter: the device program takes no host feed).
    ⚠ USB timing is tight (the v1 build's USB_OUT_LAT = 1 = this glue's PAD_OUT_LAT): unchanged."""
    GEN = "run_bench_core"
    NAME = "bench_usbdev.hex"

    @classmethod
    def image(cls):
        import usbdev
        return usbdev.image()


class UsbDesc8(UsbPins):
    """(12-22, HW-3 milestone M1, Nathan's go) THE FIRST DATA PACKET ON A REAL BUS: UsbPins' image,
    pins and table (test/usbdev.py's certified device program, unchanged; the HW-SB5 glue,
    unchanged), with a LOOPED feed that keeps (re)loading the chip's response buffer with the first
    8 bytes of a low-speed HID keyboard's DEVICE descriptor as a DATA1 packet (+ CRC16), so the IN
    after a host's SETUP GET_DESCRIPTOR(device) is answered with it.
    EVERY PASS (PERIOD cycles = 3.33 ms), from the release: tag 2 0x01 (the reset acknowledgement:
    lowers the fence a bus reset raised; a no-op with the fence down), then the tag-3 load (the
    length byte, then the 12 line bytes: SYNC + DATA1 + 8 bytes + CRC16, NRZI, no stuff bit falls
    in this payload). While READY every tag-3 byte is REFUSED by the chip (the unACKed packet is
    kept, never mixed), so a pass changes the buffer only once the host's ACK cleared READY, or a
    bus reset emptied it; and before the USB lane is live (the host's first packet) tag 2 / 3 are
    plain 2-deep queues. Both set the chip's sticky TX-FULL: EXPECTED for this config and declared
    (fpga/host/bench.py STATUS_ALLOWED), never silently.
    THE DESCRIPTOR (USB 2.0 §9.6.1; HID 1.11 puts the class in the interface): bcdUSB 1.10, class /
    subclass / protocol 0, bMaxPacketSize0 8 (a low-speed device's only legal EP0 size), VID 0x1209
    / PID 0x0001 = pid.codes' TEST PID (pid.codes reserves it for private testing; never another
    vendor's VID). Only bytes 0..7 go on the wire in M1 (VID / PID are bytes 8..11): the whole 18
    are kept here so M2 sends the same descriptor."""
    NAME = "bench_usbdev.hex"
    PERIOD = 200000
    VID, PID, BCD_DEVICE = 0x1209, 0x0001, 0x0100
    PID_DATA1, PID_DATA0 = 0x4B, 0xC3

    @classmethod
    def descriptor(cls):
        return [0x12, 0x01, 0x10, 0x01, 0x00, 0x00, 0x00, 0x08,
                cls.VID & 0xFF, cls.VID >> 8, cls.PID & 0xFF, cls.PID >> 8,
                cls.BCD_DEVICE & 0xFF, cls.BCD_DEVICE >> 8, 0x00, 0x00, 0x00, 0x01]

    @classmethod
    def payload(cls):
        return cls.descriptor()[:8]

    @classmethod
    def packet(cls, pid=None, crc_xor=0):
        """the DATA packet's bytes (SYNC, PID, payload, CRC16 low first); `pid` / `crc_xor`: the
        must-fires' wrong toggle / broken CRC"""
        import run_usbrx as U
        c = U.crc16(cls.payload())
        return ([0x80, cls.PID_DATA1 if pid is None else pid] + cls.payload()
                + [c[0] ^ (crc_xor & 0xFF), c[1] ^ (crc_xor >> 8)])

    @classmethod
    def loads(cls, pid=None, crc_xor=0):
        """[(byte, tag)] one pass pushes: the reset acknowledgement, then the buffer load"""
        import run_usbbuf as B
        line = B.line_bits(cls.packet(pid, crc_xor))
        return [(I.CTL_RST_ACK, I.USB_CTL_Q), (I.buf_len_byte(len(line), 0), I.USB_BUF_Q)] + \
            [(b, I.USB_BUF_Q) for b in B.pack(line)]

    @classmethod
    def schedule(cls, pid=None, crc_xor=0):
        """[(off, tag, byte)], the mark: one pass, back to back from FIRST_OFF (3), 14 cycles a push"""
        out = [(3 + 14 * k, tag, b) for k, (b, tag) in enumerate(cls.loads(pid, crc_xor))]
        return out, cls.PERIOD


# ================================================================ UART receive, RECOVERED (HW-15)
class UartRec:
    """HW-15 UART RECEIVE WITH CLOCK RECOVERY: run_recv's recovered receive (pe_isa.act_shiftin_rec:
    NRZ, every edge re-anchors the next sample to edge + d/2) on a REC lane (lane 1), shaped as an
    8N1 receiver at the board's 115200 (d = 521): ARM on the start bit's fall (HALF), a 1-bit
    recovered SHIFTIN (the start bit), an 8-bit recovered SHIFTIN (the data, LSB first), a 1-bit
    recovered SHIFTIN (the stop bit), REARM. THREE pushes a frame (start, data, stop; a 1-bit push
    sits in bit 7). Where test/uart_rx.py's fixed mid-bit samples drift 9.5 bits x the baud error
    (certified -3..+3 %), the re-anchoring holds +-5 % whenever the data has an edge every few bits
    (the senders' pattern 37k + 5 does; the worst byte 00h runs 9 low bits: 0.45 bit of drift at
    5 %). RX = uio[3] <- J11 B20 (board 0, IN). No feed: a window. The PC link: 3 bytes a frame at
    115200 -> the sender leaves >= 30 bit times a frame (GAP_BITS 30: uart_sender.py gap=30).
    Judge (part_judges.uart_rec): start sample 0, stop sample 1 (a framing error is reported: the
    badstop / break faults want them, on the Pico's 50-frame lattice: part_judges._uart_judge), the
    data the sender's pattern, consecutive."""
    GEN = "run_bench_core"
    NAME = "bench_uart_rec.hex"
    RX, LANE = 3, 1
    GAP_BITS = 30
    WINDOW = (1 << 24) - 4096

    @classmethod
    def T(cls):
        import clock
        return clock.per_rate(115200, clock.target_hz("fpga"))

    @classmethod
    def image(cls):
        T = cls.T()
        l0 = I.ACT_BASE
        prog = [I.act_arm(cls.RX, 0, 0, half=True), I.act_shiftin_rec(cls.RX, T, 1),
                I.act_shiftin_rec(cls.RX, T, 8), I.act_shiftin_rec(cls.RX, T, 1),
                I.act(I.OP_REARM, 0, 1, 20)]
        lp = l0 + len(prog) * I.ACT_BYTES
        prog.append(I.act(I.OP_REARM, 0, 0, 500))
        headers, park = [], 4
        for n in range(I.N_LANES):
            if n == cls.LANE:
                headers.append(I.hdr(cls.RX, I.PIN_NONE, 1, T, 0, 24, 36, l0))   # run_recv's header
            else:
                headers.append(I.hdr(park, park, 0, 500, 0, 200, 240, lp))
                park = park + 1 if park < 7 else 4
        return I.join_image(headers, prog)


# ================================================================ window peer (HW-7)
class WindowPeer:
    """HW-7 THE WINDOW COUNTER WITH AN EXTERNAL PEER: test/run_window.py's x1 FALLTHROUGH window,
    looped, every pass's verdict ON THE PINS. Per pass (lane 0): LEVEL A (uo_out[0]) low; WIN
    [lo, hi) = (100, 300) ticks at x1 naming B (uio[3]); a FALLTHROUGH windowed ARM on B's fall
    (delay hi): a HIT takes the edge path -- SCK (uo_out[1]) pulses at once; a FIRED window (B
    early, or no B by hi) retires to the marker word: MARK (uo_out[2]) rises, then SCK. Then A
    high, MARK low again, REARM. The peer (the Pico: fpga/bench/pico/window_peer.py; the sim's
    PEER 22) drops B a set delay after each A fall and releases it when A rises.
    The judge (judge()): per pass, from the pins: B - A (the offset), the verdict (MARK raised
    within the pass: early if MARK rises within EARLY_SLACK of B's fall, else late; no MARK and SCK
    right after B: a hit), and the bounds: every offset < LO is early, LO..HI-1 a hit, >= HI late,
    with LO / HI MEASURED by the sweep (WINDOW_SWEEP) and checked against the derivation from the
    window (lo / hi ticks after the WIN's writeback, A + GAP, plus the pads' and synchroniser's
    latency: `bounds_derived`). PINS: A -> J11 B20 (0), SCK -> J11 A20 (1), MARK -> AA20 (2), all
    PP; B <- AB18 (4), IN."""
    GEN = "run_bench_core"
    NAME = "bench_window.hex"
    CS, SCK, MRK, B = 0, 1, 2, 3
    GAP, MARK_D = 20, 60
    LO, HI = 100, 300
    EARLY_SLACK = 12
    BOUND_TOL = 4
    BAND = 2                    # cycles either side of a bound where the verdict may go either way
    #: the bounds measured in the switchboard sim 12-11 (board-pin cycles, A's fall to B's fall):
    #: B at SIM_LO.. is a hit, at SIM_HI.. late (318 also late once: the band). The sim arm checks
    #: them; the export puts them in the config for the Pico's offsets and the capture judge
    SIM_LO, SIM_HI = 118, 320

    @classmethod
    def program(cls):
        lvl = lambda pin, v, d: I.act(I.OP_LEVEL, I.UO0 + pin, v, d)
        return [lvl(cls.CS, 0, cls.GAP),
                I.act_win(cls.LO, 1, cls.GAP, pin=cls.B, level=0),
                I.act(I.OP_ARM, cls.B, 0, cls.HI, count=I.ARM_CNT_WIN, mod=I.ARM_MOD_FT),
                lvl(cls.MRK, 1, cls.MARK_D),                 # the timeout path's marker
                lvl(cls.SCK, 1, cls.GAP), lvl(cls.SCK, 0, cls.GAP),
                lvl(cls.CS, 1, 400), lvl(cls.MRK, 0, 200),
                I.act(I.OP_REARM, 0, 1, 20)]

    @classmethod
    def image(cls):
        l0 = I.ACT_BASE
        prog = cls.program()
        lp = l0 + len(prog) * I.ACT_BYTES
        prog.append(I.act(I.OP_REARM, 0, 0, 500))
        headers = [I.hdr(I.UO0, I.UO0, 1, 12, 0, 24, 36, l0)]       # run_window's header
        for n in range(1, I.N_LANES):
            headers.append(I.hdr(n + 3, n + 3, 0, 500, 0, 200, 240, lp))
        return I.join_image(headers, prog)

    @classmethod
    def sweep(cls):
        """the sim's offsets (chip cycles A -> B at the board pins): across both bounds, 1 apart"""
        return list(range(cls.LO - 15, cls.LO + 40)) + list(range(cls.HI - 10, cls.HI + 50)) + [0]

    @classmethod
    def passes(cls, dump, a=0, sck=1, mrk=2, b=4):
        """[(offset, verdict, B fall, MARK rise or None, SCK rise or None)] per A fall"""
        with open(dump, "rb") as fh:
            raw = fh.read()
        lv = lambda i, k: (raw[i] >> k) & 1
        afalls = [i for i in range(1, len(raw)) if lv(i - 1, a) and not lv(i, a)]
        out = []
        for n, t in enumerate(afalls):
            end = afalls[n + 1] if n + 1 < len(afalls) else len(raw)
            if lv(t, mrk) or lv(t, sck):
                # the pins' idle-high after the load: MARK / SCK not yet driven low by the program
                # (every pass ends with both low), so this pass's edges can't be read: not a pass
                continue
            bf = next((i for i in range(t, end) if lv(i - 1, b) and not lv(i, b)), None)
            mr = next((i for i in range(t, end) if not lv(i - 1, mrk) and lv(i, mrk)), None)
            sr = next((i for i in range(t, end) if not lv(i - 1, sck) and lv(i, sck)), None)
            if mr is None:
                v = "hit" if bf is not None and sr is not None and sr > bf else "none"
            else:
                # a fired window: EARLY fires at B (before the window's middle), LATE at hi (12-11:
                # "MARK near B" mis-called a late verdict whose B also arrived near hi)
                v = "early" if mr - t < cls.GAP + (cls.LO + cls.HI) // 2 else "late"
            out.append((None if bf is None else bf - t, v, bf, mr, sr))
        return out

    @classmethod
    def judge(cls, dump, min_passes=7, bounds=None, classes=False, **pins):
        """every pass classified; monotone in the offset: early below LO, hit LO..HI-1, late from
        HI (or no B); returns the measured (LO, HI); `bounds` (from the config / the sim) checked"""
        ps = cls.passes(dump, **pins)
        p = []
        if len(ps) < min_passes:
            p.append("%d passes, want >= %d" % (len(ps), min_passes))
        hits = sorted(o for o, v, *_ in ps if v == "hit" and o is not None)
        early = sorted(o for o, v, *_ in ps if v == "early" and o is not None)
        late = sorted(o for o, v, *_ in ps if v == "late" and o is not None)
        none = [x for x in ps[:-1] if x[1] == "none"]           # (the last pass: cut by the run's end)
        if none:
            p.append("%d passes with no verdict on the pins" % len(none))
        lo = hits[0] if hits else None
        hi = hits[-1] + 1 if hits else None
        if not hits:
            p.append("no hit")
        else:
            # monotone up to the synchroniser's band: B (and A) are asynchronous to the chip's tick,
            # so an offset within a cycle or two of a bound can land either side (12-11, sim: 318
            # late, 319 hit, 320 late). Outside the band the verdicts must be strictly ordered.
            if early and early[-1] + 1 - lo > cls.BAND:
                p.append("an EARLY at offset %d, %d past the first hit %d (band %d)"
                         % (early[-1], early[-1] + 1 - lo, lo, cls.BAND))
            if late and hi - late[0] > cls.BAND:
                p.append("a LATE at offset %d, %d inside the last hit %d (band %d)"
                         % (late[0], hi - late[0], hi - 1, cls.BAND))
            # the derivation: the window opens at the WIN's writeback, A + GAP; at x1 its bounds
            # are LO / HI ticks later, give or take the pads' and the synchroniser's few cycles.
            # Checked per verdict (so a sparse bench sweep is judged as well as the sim's dense one)
            dl, dh, tol = cls.GAP + cls.LO, cls.GAP + cls.HI, cls.BOUND_TOL
            bad = [("early", o) for o in early if o >= dl + tol] + \
                  [("hit", o) for o in hits if not dl - tol <= o < dh + tol] + \
                  [("late", o) for o in late if o < dh - tol]
            if bad:
                p.append("verdicts off the derived window [%d, %d) +- %d: %s" % (dl, dh, tol, bad[:6]))
            if bounds:
                if (lo, hi) != tuple(bounds):
                    p.append("bounds measured (%s, %s), want (%s, %s)" % (lo, hi, bounds[0], bounds[1]))
        if classes and not (hits and early and late):
            p.append("want every verdict seen: %d early, %d hits, %d late" % (len(early), len(hits), len(late)))
        return p, dict(passes=len(ps), hits=len(hits), early=len(early), late=len(late), lo=lo, hi=hi,
                       band_lo=(lo, early[-1] + 1) if hits and early else None,
                       band_hi=(late[0], hi) if hits and late else None,
                       just=[(o, v) for o, v, *_ in ps][:12])


def _window_selftest():
    """the window judge's must-fires on synthetic dumps (the Pico's 7 offsets at the sim's bounds):
    clean -> no problem; a hit flipped to LATE mid-window, a just-inside-lo flipped, no LATE at
    all -> each red. Returns [problem] (empty = the judge discriminates)"""
    import tempfile
    W = WindowPeer

    def synth(path, offs, flip=None):
        out = bytearray()
        for k, o in enumerate(offs):
            v = "early" if o < W.SIM_LO else "hit" if o < W.SIM_HI else "late"
            if flip == k:
                v = "late" if v == "hit" else "hit"
            buf = bytearray(1300)
            for i in range(1300):
                a = 0 if i < 900 else 1
                b = 0 if o <= i < 900 else 1
                m = 1 if (v == "early" and o + 7 <= i < 900) or (v == "late" and W.SIM_HI + 5 <= i < 900) else 0
                s = 1 if (v == "hit" and o + 6 <= i < o + 8) or (v != "hit" and 383 <= i < 385) else 0
                buf[i] = a | s << 1 | m << 2 | b << 4
            out += bytes([1] * 20) + buf
        with open(path, "wb") as fh:
            fh.write(bytes(out))

    offs = [88, 115, 121, 219, 317, 323, 380]
    p = []
    with tempfile.TemporaryDirectory() as td:
        f = os.path.join(td, "w.bin")
        for name, o, flip, want_red in (("clean", offs, None, False), ("mid flipped", offs, 3, True),
                                        ("lo+3 flipped", offs, 2, True), ("no late", offs[:5], None, True)):
            synth(f, o, flip)
            red = bool(W.judge(f, min_passes=len(o), classes=True)[0])
            if red != want_red:
                p.append("selftest %s: judge %s" % (name, "red" if red else "green"))
    return p


# ================================================================ Manchester TX (IEEE 802.3), 12-25
class Manch10:
    """(12-25) MANCHESTER TRANSMIT, IEEE 802.3 convention, at 10 Mb/s: test/run_manch.py's image
    UNCHANGED (`image(h, variant)`, h = 3 cycles a half-bit at 60 MHz; Track 0 tier 3, GATE manch
    passed there by its own edge decoder + sigrok `ook`). The symbol generator's Manchester path:
    SYMDEF K = 2 slots of h cycles, A = [~D, D] (a 1 is low-then-high at mid-bit, 802.3), B = [D, ~D]
    = A's complement (the differential pair); one SER per byte (LSB first), then a 2,000-cycle gap
    (the generator runs out: both pins idle low) and a REARM: the frame again. The host feeds
    55 55 55 55 D5 DE AD BE (preamble, SFD, payload) per frame (run_manch.FEED), LOOPED by the glue
    (the loop point and the period MEASURED on the recording: bench_feed.loop_schedule, period None).
    PINS (10BASE-T's, fpga/sim/bench_feed.py "10baset"): A = uo_out[1] (9) -> J11 A20 (board 1), PP;
    B = uo_out[2] (10) -> AA20 (board 2), PP. NO PEER: the chip drives two pins.
    Judges: the sim arm -- run_manch.decoder_judge on the routed pins (A's edge intervals classed
    h / 2h, B == ~A, >= 2 frames == D5 DE AD BE) and THIS class's edge decoder (`decode_edges`, the
    capture's judge, capture_judge.j_manch) on the same dump. The bench -- capture_judge.j_manch on
    the DSLogic capture (raw edges, no re-sampling): every whole frame == D5 DE AD BE, B the
    complement of A, the half-bit = h cycles +- 5 %, the frames periodic. The 10 Mb/s arm: a 50 ns
    half-bit is 12.5 samples at 250 MHz, the rate B8 10BASE-T (the same 3-cycle half-bit, the same
    pins) passed on (records/eth1_2026-12-10.json), so BOTH rates are bench programs."""
    GEN = "run_manch"
    NAME = "manch_h3_bench.hex"
    H = 3
    VARIANT = "ok"
    #: frames recorded on tb_t0 (loop_schedule needs >= L + 2 x 8 pushes: 3 frames; 6 for margin)
    FRAMES_REC = 6
    #: the loop body's lag (bench_feed.loop_schedule): host_feed.vh tops a queue up a cycle or two after
    #: each pop; the glue's replay is exact, so the body lands LAG later. A byte lasts 16 h cycles and the
    #: queue is 2 deep: the push has 32 h - 14 cycles before the byte is wanted (h = 3: 82)
    LAG = 16
    #: a frame's 8 bytes at 16 h cycles each: the whole frame's span on the pins (the capture's frame)
    @classmethod
    def frame_data_cycles(cls):
        return 16 * cls.H * 8

    @classmethod
    def frame_cycles(cls):
        """run_manch's own frame estimate (its sim length: 16 h x 8 + GAP + 300)"""
        import run_manch as M
        return 16 * cls.H * len(M.FEED) + M.GAP + 300

    @classmethod
    def feed(cls):
        import run_manch as M
        return list(M.FEED)

    @classmethod
    def want(cls):
        """the bytes a frame decodes to from its SFD on (the decoder aligns on D5)"""
        import run_manch as M
        return list(M.FEED[4:])

    @classmethod
    def image(cls):
        import run_manch as M
        return M.image(cls.H, cls.VARIANT)

    @classmethod
    def decode_edges(cls, ea, la, eb, lb, a0, b0, n, sr, chip_hz=60e6):
        """THE CAPTURE'S MANCHESTER DECODER (capture_judge.j_manch; run_bench_core's arm runs it on the
        sim dump too). Raw edge sample indices of A (`ea`, first level `la`) and B, the burst [a0, b0],
        the capture's samples `n`, at `sr` Hz. A's intervals are classed against the NOMINAL half-bit
        hs = H cycles in samples: short |g - hs| <= hs/4 + 1, long |g - 2 hs| <= hs/4 + 1, an interval
        > 3 hs ends a frame (the generator's gap); the classic recovery as run_manch.decode (sync on
        the first long: a mid-bit edge, the bit = the level after it, 802.3; a long = the bit changes,
        two shorts = the same bit; a short into the gap = the frame's end). Each frame's bits aligned on
        the SFD D5 (LSB first 1 0 1 0 1 0 1 1) -> bytes. B: at the middle of every in-frame A interval
        B == 1 - A, and every in-frame A edge has a B edge within hs/4 + 1 samples.
        -> (problems, details)"""
        import bisect
        hs = cls.H * sr / chip_hz
        tol = hs / 4 + 1
        ea_all = [int(x) for x in ea]
        k0 = bisect.bisect_left(ea_all, a0)
        e = [x for x in ea_all[k0:] if x <= b0]
        lv = lambda k: (la + 1 + k0 + k) & 1             # A's level after the burst's edge k
        frames, cur, p = [], None, []                    # frames: [(first edge, bits)]
        short_g, long_g, in_frame = [], [], []           # in_frame: (edge, next edge, A's level between)
        i = 0
        while i < len(e) - 1:
            g = e[i + 1] - e[i]
            if g > 3 * hs:                               # the gap: the frame ended
                if cur:
                    frames.append(cur)
                cur = None
                i += 1
                continue
            if cur is None:
                if abs(g - 2 * hs) <= tol:               # sync: a long ends at a mid-bit edge
                    cur = (e[i + 1], [lv(i + 1)])
                    in_frame.append((e[i], e[i + 1], lv(i)))
                    long_g.append(g)
                i += 1
                continue
            if abs(g - 2 * hs) <= tol:                   # long: the bit changes
                cur[1].append(lv(i + 1))
                in_frame.append((e[i], e[i + 1], lv(i)))
                long_g.append(g)
                i += 1
            elif abs(g - hs) <= tol and i + 2 < len(e) and abs(e[i + 2] - e[i + 1] - hs) <= tol:
                cur[1].append(lv(i + 2))                 # two shorts: the same bit
                in_frame += [(e[i], e[i + 1], lv(i)), (e[i + 1], e[i + 2], lv(i + 1))]
                short_g += [g, e[i + 2] - e[i + 1]]
                i += 2
            elif abs(g - hs) <= tol and (i + 2 >= len(e) or e[i + 2] - e[i + 1] > 3 * hs):
                in_frame.append((e[i], e[i + 1], lv(i)))  # the last bit's return to idle at its end
                short_g.append(g)
                i += 1
            else:
                p.append("an A interval of %d samples (%.0f ns) fits neither h nor 2h (h = %.2f samples)"
                         % (g, g / sr * 1e9, hs))
                frames.append(cur)                       # judged as it stands: a bad frame
                cur = None
                i += 1
        if cur:
            frames.append(cur)
        sfd = [1, 0, 1, 0, 1, 0, 1, 1]
        want = cls.want()
        out = []
        for _s, bits in frames:
            k = next((j for j in range(len(bits) - 7) if bits[j:j + 8] == sfd), None)
            out.append(None if k is None else
                       [sum(bits[k + j + t] << t for t in range(8)) for j in range(0, len(bits) - k - 7, 8)])
        starts = [s for s, _b in frames]
        # a frame cut by the capture's opening (the first, within one frame period of sample 0) or by its end
        # (the last, within 1.5 frame spans of the last sample) is not judged
        fspan = cls.frame_data_cycles() * sr / chip_hz
        cut_head = bool(out) and starts[0] < cls.frame_cycles() * sr / chip_hz and out[0] != want
        cut_tail = bool(out) and (n - starts[-1]) < 1.5 * fspan and out[-1] != want
        judged = list(range(len(out)))
        if cut_tail:
            judged = judged[:-1]
        if cut_head:
            judged = judged[1:]
        bad = [k for k in judged if out[k] != want]
        good = [k for k in judged if out[k] == want]
        if bad:
            k = bad[0]
            p.append("%d of %d frames wrong; frame %d decoded %s, want %s"
                     % (len(bad), len(judged), k, None if out[k] is None else " ".join("%02X" % x for x in out[k]),
                        " ".join("%02X" % x for x in want)))
        # B: the complement of A inside every frame interval, and its edges with A's
        ebl = [int(x) for x in eb]
        nb_bad, skew = 0, 0.0
        for s, t, la_ in in_frame:
            if ((lb + bisect.bisect_right(ebl, (s + t) / 2.0)) & 1) != 1 - la_:
                nb_bad += 1
            j = bisect.bisect_left(ebl, s)
            near = [abs(ebl[q] - s) for q in (j - 1, j) if 0 <= q < len(ebl)]
            skew = max(skew, min(near) if near else float(n))
        if nb_bad:
            p.append("B is not A's complement in %d of %d frame intervals" % (nb_bad, len(in_frame)))
        if in_frame and skew > tol:
            p.append("a B edge %.0f ns from its A edge (> h/4 + 1 sample = %.0f ns)" % (skew / sr * 1e9, tol / sr * 1e9))
        hb = None
        if short_g or long_g:
            hb = (sum(short_g) + sum(long_g)) / float(len(short_g) + 2 * len(long_g))
            if abs(hb / hs - 1) > 0.05:
                p.append("the half-bit is %.2f ns, want %.2f (h = %d cycles) +- 5 %%"
                         % (hb / sr * 1e9, hs / sr * 1e9, cls.H))
        gs = [starts[k + 1] - starts[k] for k in good if k + 1 in good]
        if gs and max(gs) - min(gs) > 2 + 2 * sr / chip_hz:
            p.append("frame periods %d..%d samples: not periodic (want within 2 samples + 2 cycles)" % (min(gs), max(gs)))
        if len(good) < 2:
            p.append("%d good frames, want >= 2" % len(good))
        det = dict(frames=len(out), judged=len(judged), good=len(good), cut_head=bool(cut_head),
                   cut_tail=bool(cut_tail), b_mismatch=nb_bad, b_skew_ns_max=round(skew / sr * 1e9, 1),
                   half_bit_ns=round(hb / sr * 1e9, 2) if hb else None,
                   frame_period_cycles=round(sorted(gs)[len(gs) // 2] / sr * chip_hz, 1) if gs else None,
                   first=" ".join("%02X" % x for x in out[good[0]]) if good else None)
        return p, det


class Manch1(Manch10):
    """(12-25) THE SAME, at 1 Mb/s: run_manch.image(30) (h = 30 cycles, 500 ns a half-bit), the same
    pins, feed and judges (+ sigrok `ook`, run_manch.sigrok_judge, in the sim arm)."""
    NAME = "manch_h30_bench.hex"
    H = 30
    LAG = 100


class ManchThomas(Manch10):
    """(12-25) MUST-FIRE (sim only): run_manch's `thomas` variant (the G. E. Thomas convention, A = [D, ~D])
    at 10 Mb/s: every byte decodes inverted, no SFD -- both judges must be red"""
    NAME = "manch_thomas_bench.hex"
    VARIANT = "thomas"


class ManchSkew(Manch1):
    """(12-25) MUST-FIRE (sim only): run_manch's `skew` variant at 1 Mb/s (slots [20, 40]: the half-bits 1:2,
    the bit time unchanged): the interval classes break -- both judges must be red"""
    NAME = "manch_skew_bench.hex"
    VARIANT = "skew"


# ================================================================ IRIG-B (B00x) + 1PPS, locked to a PPS (12-25)
def _edge_pulses(e, l0, a0, b0):
    """[(rise, high width)] of one line's raw edges inside [a0, b0]: whole pulses only (a rise, then its fall)"""
    out, r = [], None
    for k, x in enumerate(e):
        x = int(x)
        if x < a0 or x > b0:
            continue
        up = (l0 + 1 + k) & 1
        if up:
            r = x
        elif r is not None:
            out.append((r, x - r))
            r = None
    return out


def _edge_dirs(e, l0, a0, b0, rising):
    return [int(x) for k, x in enumerate(e) if a0 <= int(x) <= b0 and ((l0 + 1 + k) & 1) == (1 if rising else 0)]


class IrigB:
    """(12-25) IRIG-B (IRIG Standard 200, B00x: DC level shift, no carrier) + 1PPS, generated by the chip,
    locked ONCE to a reference PPS rising edge, timed by the chip's own clock -- test/run_irig.py's engine
    and frame (its builder `frame`, `units`, the host's two bits a 1 ms unit, the rotation that leads every
    second with its P0; run_irig.decode is the frame reader), ADAPTED TO THE SWITCHBOARD in one way:
    a UNIT MARKER. WHY: the glue's feed offsets are 24 bits (2^24 cycles = 279.6 ms, pe_bench_core.v
    'F'), so a 1-second frame can be neither one time-paced once-run nor a LOOP (the loop replays the same
    bytes each period: a valid frame is not periodic under 1 s); and the lock comes whenever the
    reference's edge does (the Pico runs free, as a GPS), so a time-paced push cannot know when the pops
    start. So the feed is EDGE-PACED (pe_bench_core.v PACE) on a pin that falls once a unit: lane 0's two
    no-op LEVELs of run_irig's unit (PIN_NONE) here drive uo_out[0] -- LOW right after the SHIFTs, HIGH
    at the unit's end -- the SAME words and delays (the unit's timing is run_irig's, cycle for cycle, at
    U = 60,000; at a short U a three-word split, same sum). Every push after the 2-byte prefill is keyed
    to a marker fall (the glue counts them, 12-bit: <= 4,094 units = 4.09 s), so the run is as long as
    the frames need, whatever the reference's phase.
    THE ENGINE (lane 0, LSB first): LEVEL IRIG 0, LEVEL PPS 0, LEVEL MARK 1, ARM reference rising (no
    timeout: the one-time lock); u: SHIFT IRIG <- host bit (D_FIRST = 20), SHIFT PPS <- host bit, LEVEL
    MARK 0 (x n in a LOOP at U = 60,000), LEVEL MARK 1, BRANCH_BIT uo_out[3] == 0 -> u (always taken).
    One unit = U cycles exactly (unit_cycles, checked). IRIG-B: a bit = 10 units, high 2 = '0', 5 = '1',
    8 = 'P'; 1PPS high 100 units every 1,000; the 1PPS rise follows the IRIG rise by D_FIRST cycles.
    THE STREAM (`stream`): symbols 98, 99 (= '0', P0) of the first second, then SECONDS whole frames
    (TIME, TIME + 1 s, ...), then PAD units of zeros (the run ends inside them: the last byte is queued
    before the lane could underrun). 4 units a byte (two bits each): (20 + 1000 x SECONDS + 8) / 4 bytes.
    THE FEED (`schedule`): bytes 0, 1 time-paced at 3 / 17 (N = 0: before the lock, the queue's prefill);
    byte m >= 2 at marker fall N = 4m - 5 (unit 4m - 6, two units after byte m - 2 is popped, two before
    byte m is wanted) + DPUSH cycles; the mark at unit (units - END_BACK)'s fall + DMARK. One entry a
    byte: 757 + the mark at SECONDS = 3 (FEED_N = 1024).
    PINS: reference PPS -> J11 B20 (board 0) -> uio[3], IN; IRIG-B uo_out[1] -> J11 A20 (1), 1PPS
    uo_out[2] -> AA20 (2), the unit marker uo_out[0] -> AB18 (4, THE PACING PIN: table bit 7), all PP.
    THE PEER: the Pico 2's fpga/bench/pico/pps_source.py on GP15 (free-running, 1 s, high 100 ms); in
    simulation tb_bench_core's PEER 25 (one rise at +XPPS after the release, +PPSN / +PPSPER more).
    THE BENCH RUN (this class: U = 60,000, SECONDS = 3, a once-run of ~3.03 s after the lock): three
    consecutive IRIG-B frames (day 340 12:34:56, :57, :58, year 26, SBS) decoded off the capture, three
    1PPS pulses 100 ms high exactly 60,000,000 board cycles apart, each 20 cycles after its frame's Pr
    edge; the lock: the first IRIG edge <= LAT_MAX cycles after the Pico's edge (+ the probe quantum);
    and, information, the chip's 1PPS drift against the Pico's later edges (board vs Pico crystal, ppm).
    Judge: capture_judge.j_irig -> `decode_edges` (this class). Sim arms: IrigBSim (U = 300, one frame,
    run_irig.frame_judge + sigrok pwm + decode_edges), IrigBReal (U = 60,000, the first units: the real
    1 ms unit and the lock), must-fires IrigBShort (every unit 10 cycles short) / IrigBBad (the minutes'
    BCD wrong in the feed)."""
    GEN = "run_bench_core"
    NAME = "bench_irig.hex"
    IRIG, PPS, MARK, JUMP, REF = I.UO1, I.UO2, I.UO0, I.UO3, 3
    U = 60000
    SECONDS = 3
    D_FIRST = 20
    LEAD, PAD, END_BACK = 20, 8, 6
    DPUSH, DMARK = 100, 100
    LAT_MAX = 24                         # run_irig.LAT_MAX: reference edge -> first IRIG edge, cycles
    JITTER = 6                           # run_irig.JITTER
    BASE = 4                             # the unit's first word (after LEVEL x 3 + the ARM)
    BOARD_REF, BOARD_IRIG, BOARD_PPS, BOARD_MARK = 0, 1, 2, 4
    SHORT = False                        # the must-fire: every unit 10 cycles short
    BAD = False                          # the must-fire: the first frame's minutes units bit flipped
    TRUNC = None                         # IrigBReal: only the stream's first TRUNC units (then PAD)
    XPPS = 2000                          # the sim's reference edge, cycles after the release
    PUSH_CYC = 14

    @classmethod
    def unit_words(cls, u):
        """the unit's words: [SHIFT IRIG, SHIFT PPS, LEVEL MARK 0 (+ LOOP), LEVEL MARK 1, BRANCH -> BASE],
        delays summing to exactly u. At u = 60,000 these are run_irig.unit_words(u)'s words with the two
        PIN_NONE LEVELs on MARK (SHIFT PPS 1023, LEVEL 1000 x 47 in a LOOP of W 250, LEVEL 174, BRANCH 33)"""
        W = I.BR_W_MIN
        rest = u - cls.D_FIRST - W
        w = [I.act(I.OP_SHIFT, cls.IRIG, 0, cls.D_FIRST, count=7)]
        if rest > 3 * 1023:
            dp = 1023
            rem = rest - dp
            n = -(-(rem - 1023) // 1250)                 # LOOP turns of 1000 + W 250: the tail <= 1023
            tail = rem - n * 1250
            if not (1 <= n <= 255 and 20 <= tail <= 1023):
                raise ValueError("unit %d: LOOP %d, tail %d" % (u, n, tail))
            w += [I.act(I.OP_SHIFT, cls.PPS, 0, dp, count=7), I.act(I.OP_LEVEL, cls.MARK, 0, 1000),
                  I.act_loop(n, cls.BASE + 2, 250), I.act(I.OP_LEVEL, cls.MARK, 1, tail)]
        else:
            d0 = d1 = rest // 3
            dp = rest - d0 - d1
            if not (20 <= min(dp, d0, d1) and max(dp, d0, d1) <= 1023):
                raise ValueError("unit %d: split %d / %d / %d" % (u, dp, d0, d1))
            w += [I.act(I.OP_SHIFT, cls.PPS, 0, dp, count=7), I.act(I.OP_LEVEL, cls.MARK, 0, d0),
                  I.act(I.OP_LEVEL, cls.MARK, 1, d1)]
        return w + [I.act_branch_bit(cls.JUMP, 0, cls.BASE, W)]

    @staticmethod
    def words_cycles(words):
        """the sum of the words' delays (run_irig.unit_cycles' arithmetic, any word list: a LOOP repeats the
        word before it)"""
        tot, prev_d = 0, 0
        for wd in words:
            x = I._unpack(I.ACT_FIELDS, wd, I.ACT_BYTES)
            if x["op"] == I.OP_LOOP:
                n = I.loop_count(x)
                tot += (n - 1) * (prev_d + I.branch_wait(x)) + I.branch_wait(x)
            else:
                prev_d = I.dispatch_delay(x, {"t": 0})
                tot += prev_d
        return tot

    @classmethod
    def mark_fall_at(cls):
        """the marker's fall, cycles after the unit's SHIFT IRIG (the SHIFT PPS's delay after D_FIRST)"""
        x = I._unpack(I.ACT_FIELDS, cls.unit_words(cls.U)[1], I.ACT_BYTES)
        return cls.D_FIRST + x["delay"]

    @classmethod
    def program(cls):
        w = cls.unit_words(cls.U)
        if cls.SHORT:                                    # run_irig's shortunit: the SHIFT PPS 10 cycles short
            x = I._unpack(I.ACT_FIELDS, w[1], I.ACT_BYTES)
            w[1] = I.act(I.OP_SHIFT, cls.PPS, 0, x["delay"] - 10, count=7)
        # uo_out idles HIGH after the load: IRIG and 1PPS low first, the marker HIGH (its first fall is then
        # unit 0's, whatever the idle), then the lock
        return [I.act(I.OP_LEVEL, cls.IRIG, 0, 40), I.act(I.OP_LEVEL, cls.PPS, 0, 40),
                I.act(I.OP_LEVEL, cls.MARK, 1, 40), I.act_arm(cls.REF, 1, 0)] + w

    @classmethod
    def image(cls):
        lane0 = (cls.IRIG, I.PIN_NONE, 1, 40, 0, 80, 120, I.ORDER_LSB)
        return T.image(cls.program(), lane0, used={cls.REF})

    @classmethod
    def table(cls):
        """the routing table bytes {mode, pin} (bench_feed.tbyte's): IN 3, PP 9, PP 10, -, PP 8; the pacing
        bit (7) on board pin 4 is bench_feed.pace_table's"""
        t = [0] * 8
        t[cls.BOARD_REF] = (1 << 4) | cls.REF
        t[cls.BOARD_IRIG] = (2 << 4) | cls.IRIG
        t[cls.BOARD_PPS] = (2 << 4) | cls.PPS
        t[cls.BOARD_MARK] = (2 << 4) | cls.MARK
        return t

    @classmethod
    def times(cls):
        """the SECONDS frames' times: run_irig.TIME, then + 1 s each (carried into min / hour / day)"""
        import run_irig as R
        out, t = [], dict(R.TIME)
        for _k in range(cls.SECONDS):
            out.append(dict(t))
            t["sec"] += 1
            if t["sec"] == 60:
                t["sec"], t["min"] = 0, t["min"] + 1
                if t["min"] == 60:
                    t["min"], t["hour"] = 0, t["hour"] + 1
                    if t["hour"] == 24:
                        t["hour"], t["day"] = 0, t["day"] + 1
        return out

    @classmethod
    def want(cls):
        """run_irig.decode's dict per frame (+ the SBS)"""
        return [dict(t, sbs=t["hour"] * 3600 + t["min"] * 60 + t["sec"]) for t in cls.times()]

    @classmethod
    def stream(cls):
        """(IRIG units, 1PPS units): the lead (symbols 98, 99 of the first second), SECONDS frames, PAD zeros"""
        import run_irig as R
        frames = [R.frame(t) for t in cls.times()]
        if cls.BAD:
            frames[0][10] = "1" if frames[0][10] == "0" else "0"        # run_irig's badframe: the minutes' units
        irig = R.units(frames[0][98]) + R.units(frames[0][99]) + sum((R.units(x) for f in frames for x in f), [])
        pps = [0] * cls.LEAD + ([1] * 100 + [0] * 900) * cls.SECONDS
        if cls.TRUNC is not None:
            irig, pps = irig[:cls.TRUNC], pps[:cls.TRUNC]
        irig, pps = irig + [0] * cls.PAD, pps + [0] * cls.PAD
        assert len(irig) == len(pps) and len(irig) % 4 == 0, (len(irig), len(pps))
        return irig, pps

    @classmethod
    def feed_bytes(cls):
        """two bits a unit (IRIG, 1PPS), LSB first, 4 units a byte (run_irig.feed_bytes' packing)"""
        irig, pps = cls.stream()
        bits = []
        for a, b in zip(irig, pps):
            bits += [a, b]
        return [sum(bits[i + j] << j for j in range(8)) for i in range(0, len(bits), 8)]

    @classmethod
    def units(cls):
        return len(cls.stream()[0])

    @classmethod
    def schedule(cls):
        """THE EDGE-PACED FEED (bench_feed's 'F' entries: (offset, tag, byte, mark); offset = {N[23:12],
        d[11:0]}, N = the marker's falls since the release, d = cycles after the N-th). -> (entries, problems)"""
        b = cls.feed_bytes()
        nu = 4 * len(b)
        ents = [(3, 0, b[0], 0), (3 + cls.PUSH_CYC, 0, b[1], 0)]
        for m in range(2, len(b)):
            ents.append((((4 * m - 5) << 12) | cls.DPUSH, 0, b[m], 0))
        ents.append((((nu - cls.END_BACK + 1) << 12) | cls.DMARK, 0, 0, 1))
        p = []
        nmax = max(e[0] >> 12 for e in ents)
        if nmax > (1 << 12) - 2:
            p.append("marker fall %d past the glue's 12-bit count (4,094)" % nmax)
        if not 2 <= cls.DPUSH < cls.U - cls.mark_fall_at() - cls.PUSH_CYC:
            p.append("DPUSH %d does not land the push inside its unit (fall at %d of %d)"
                     % (cls.DPUSH, cls.mark_fall_at(), cls.U))
        return ents, p

    @classmethod
    def ncyc(cls):
        """the simulated run's dump: the reference edge, the units to the mark's, the hold, a margin"""
        return cls.XPPS + (cls.units() - cls.END_BACK + 2) * cls.U + 1000

    @classmethod
    def run_s_max(cls):
        """the bench once-run's longest wall time: <= 1 s for the Pico's first edge, the units, a margin
        (bench.py run waits this long for the 'S' trailer: the PC gets nothing before it)"""
        return round(1.0 + cls.units() * cls.U / 60e6 + 0.5, 2)

    @classmethod
    def decode_edges(cls, ref, irig, pps, mark, a0, b0, n, sr, chip_hz=60e6, ppm=100):
        """THE CAPTURE'S IRIG-B JUDGE (capture_judge.j_irig; run_bench_core's irig arms run it on the sim dump
        too). Each line (edges, first level) in samples at sr; `mark` may be None (not probed).
          LOCK   the first IRIG pulse >= 1.5 units wide is the stream's first symbol (98, a '0'); every IRIG /
                 1PPS pulse before it is the run's start-up (uo_out idles high after the load: dropped,
                 counted). The reference's last rise before it: the lock latency, 0 < lat <= LAT_MAX + 2
                 cycles + 1 sample.
          IRIG   every pulse a whole number of units (2 / 5 / 8 -> '0' / '1' / 'P') within 1 sample + 2 cycles +
                 `ppm` (the board's clock, clock.SOURCE_PPM) of it; every rise 10 units after the last; the
                 frames (run_irig.decode at every P0 + Pr) == TIME, TIME + 1 s, ... (SECONDS of them).
          1PPS   SECONDS whole pulses, each 100 units high, 1,000 units apart; each rise D_FIRST cycles after
                 its frame's Pr rise (+- 1 sample + 2 cycles).
          MARK   (if probed) every fall but the last (the run's end) one unit after the one before.
        Information: the reference's period (the Pico), the chip's 1PPS against it (ppm). -> (problems, det)"""
        import run_irig as R
        us = cls.U * sr / chip_hz
        cyc = lambda x: x / sr * chip_hz
        tol = lambda x: 1 + 2 * sr / chip_hz + ppm * 1e-6 * x
        p = []
        pi = _edge_pulses(irig[0], irig[1], a0, b0)
        first = next((k for k, (_r, w) in enumerate(pi) if w >= 1.5 * us), None)
        if first is None:
            return ["no IRIG pulse >= 1.5 units: the chip never locked (or IRIG is not on its probe)"], \
                dict(irig_pulses=len(pi))
        t_lock = pi[first][0]
        startup = first
        pi = pi[first:]
        pp_all = _edge_pulses(pps[0], pps[1], a0, b0)
        pp = [x for x in pp_all if x[0] >= t_lock]
        sym = []
        for r, w in pi:
            k = int(round(w / us))
            s = {2: "0", 5: "1", 8: "P"}.get(k, "?")
            if (s == "?" or abs(w - k * us) > tol(w)) and len(p) < 4:
                p.append("an IRIG pulse of %.1f cycles at %.3f ms: not 2 / 5 / 8 units of %d (+- %.1f)"
                         % (cyc(w), r / sr * 1e3, cls.U, cyc(tol(w))))
            sym.append(s)
        rises = [r for r, _w in pi]
        gaps = [y - x for x, y in zip(rises, rises[1:])]
        badg = [g for g in gaps if abs(g - 10 * us) > tol(10 * us)]
        if badg:
            p.append("%d IRIG bit periods off 10 units (first %.1f cycles, want %d)" % (len(badg), cyc(badg[0]), 10 * cls.U))
        got, pr_at, k = [], [], 1
        while k < len(sym):
            if sym[k] == "P" and sym[k - 1] == "P" and len(sym) - k >= 100:
                dct, err = R.decode(sym[k - 1:k + 100])
                got.append(dct if not err else err)
                pr_at.append(rises[k])
                k += 100
            else:
                k += 1
        want = cls.want()
        if got != want:
            p.append("IRIG-B frames decode %s, want %s" % (got, want))
        # 1PPS
        whole = [(r, w) for r, w in pp]
        bad_w = [w for _r, w in whole if abs(w - 100 * us) > tol(100 * us)]
        if len(whole) < cls.SECONDS:
            p.append("%d whole 1PPS pulses after the lock, want %d" % (len(whole), cls.SECONDS))
        if bad_w:
            p.append("1PPS high %.1f cycles, want %d (100 units)" % (cyc(bad_w[0]), 100 * cls.U))
        prs = [r for r, _w in whole]
        pg = [y - x for x, y in zip(prs, prs[1:])]
        if any(abs(g - 1000 * us) > tol(1000 * us) for g in pg):
            p.append("1PPS periods %s cycles, want %d" % ([round(cyc(g)) for g in pg], 1000 * cls.U))
        offs = [cyc(x - y) for x, y in zip(prs, pr_at)]
        if not offs or any(abs(o - cls.D_FIRST) > 2 + chip_hz / sr for o in offs):
            p.append("1PPS rise - its frame's Pr rise = %s cycles, want %d (+- 2 + 1 sample)"
                     % ([round(o, 1) for o in offs], cls.D_FIRST))
        # the lock
        rr = _edge_dirs(ref[0], ref[1], a0, b0, True)
        before = [x for x in rr if x <= t_lock]
        lat = cyc(t_lock - before[-1]) if before else None
        if lat is None or not 0 < lat <= cls.LAT_MAX + 2 + chip_hz / sr:
            p.append("lock latency %s cycles (the reference's rise -> the first IRIG rise), want 1..%d + 2 + 1 sample"
                     % (None if lat is None else round(lat, 1), cls.LAT_MAX))
        det = dict(frames=["%03d %02d:%02d:%02d" % (g["day"], g["hour"], g["min"], g["sec"]) if isinstance(g, dict)
                           else g for g in got],
                   symbols=len(sym), startup_pulses=startup, lock_latency_cycles=None if lat is None else round(lat, 1),
                   pps_pulses=len(whole), pps_minus_pr_cycles=[round(o, 1) for o in offs],
                   quantum_ns=round(1e9 / sr, 2))
        if pg:
            det["pps_period_cycles"] = round(cyc(sum(pg) / len(pg)), 1)
        rg = [y - x for x, y in zip(rr, rr[1:]) if x >= t_lock - 2 * sr]
        if rg and pg:
            rp = sum(rg) / len(rg)
            det.update(ref_period_s=round(rp / sr, 7),
                       chip_pps_vs_ref_ppm=round((sum(pg) / len(pg) / rp - 1) * 1e6, 2))
        if mark is not None:
            mf = [x for x in _edge_dirs(mark[0], mark[1], a0, b0, False) if x >= t_lock]
            mg = [y - x for x, y in zip(mf, mf[1:])][:-1]
            badm = [g for g in mg if abs(g - us) > tol(us)]
            det["marker_falls"] = len(mf)
            if badm:
                p.append("%d marker periods off one unit (first %.1f cycles, want %d)" % (len(badm), cyc(badm[0]), cls.U))
        return p, det


class IrigBSim(IrigB):
    """(12-25) the sim arm's program: IrigB at U = 300 (run_irig's U_SHORT), ONE frame (lead + 1,000 units +
    PAD), the same engine words (the 3-word split), the same schedule shape (keyed to the marker's falls,
    not to U)"""
    NAME = "bench_irig_sim.hex"
    U = 300
    SECONDS = 1


class IrigBShort(IrigBSim):
    """(12-25) MUST-FIRE: every unit 10 cycles short (run_irig's shortunit, at U = 300): the pulses and the
    bit periods are off their units -- both frame judges red"""
    NAME = "bench_irig_short.hex"
    SHORT = True


class IrigBBad(IrigBSim):
    """(12-25) MUST-FIRE: the frame's minutes units bit flipped in the feed (run_irig's badframe): the decoders
    read 12:35:56 -- both red"""
    NAME = "bench_irig_bad.hex"
    BAD = True


class IrigBReal(IrigB):
    """(12-25) the REAL-RATE sim arm: IrigB's own image (U = 60,000), the stream's first TRUNC = 8 units
    (symbol 98: IRIG high 2 units) + PAD: the 1 ms unit exact in cycles (the marker's falls 60,000 apart,
    the first IRIG pulse 120,000), the lock latency. ~11 units = 0.66 M cycles"""
    NAME = "bench_irig_real.hex"
    TRUNC = 8


PROGRAMS = {"window": WindowPeer, "uartrec": UartRec, "usb": UsbPins, "spitgt": SpiTarget, "spitgt_1m": SpiTarget1M, "spitgt_m1": SpiTargetM1, "spitgt_m1_1m": SpiTargetM1_1M, "spitgt_m2": SpiTargetM2, "spitgt_m3": SpiTargetM3, "b3b": B3bBench, "dshot600": DShot600, "servo": ServoPwm, "ws2812": Ws2812, "ws2812_sk": Ws2812Sk6812, "ws2812_dark": Ws2812Dark, "clockout": ClockOut, "ina233": Ina233, "rs485": Rs485, "can_ack": CanAck, "uartrx": UartRx, "uartrx230": UartRx230, "ps2": Ps2Host, "nec_carrier_full": NecCarrierFull, "nec_rx": NecReceive, "i2s_tone": I2STone, "w25q": W25QData, "w25q_m3": W25QDataM3, "spiflash_m3": SpiFlashM3, "spifram": SpiFramRS64V, "i2cfram": I2CFram, "ds18b20": OneWireDS18B20, "lan8720": MdioLAN8720,
            # (12-25) Manchester TX (capture_judge.j_manch picks H by the program)
            "manch10": Manch10, "manch1": Manch1, "manch_thomas": ManchThomas, "manch_skew": ManchSkew,
            # (12-25) IRIG-B + 1PPS (capture_judge.j_irig picks U / SECONDS by the program)
            "irig": IrigB, "irig_sim": IrigBSim, "irig_real": IrigBReal, "irig_short": IrigBShort, "irig_bad": IrigBBad,
               # (12-25) B31 SWD / B32 JTAG, the chip as the debug host
               "swd": SwdDpidr, "jtag": JtagIdcode}
