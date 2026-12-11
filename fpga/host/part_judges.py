"""part_judges -- THE REAL PART'S OWN CORRECTNESS, judged on the bytes the PC received from a bench
run (fpga/host/bench.py run, config key `part_judge`). Audit PLAN_REDTEAM #1 (12-10): a bench run
must not be judged against the SIMULATED peer's data (a sim model's ROM, a sim PHY's ID), only
against what the real part is known to answer, or against a property the part's answer must have
whatever it is (a read-back equals what was written; a CRC-8 checks; a datasheet OUI).

Each judge: judge(name, pc: bytes, cfg: dict) -> (problems: [str], details: dict). Pure functions:
no port, no file, no simulation -- the switchboard simulation (fpga/sim/run_bench_core.py) calls the
same functions on the simulated PC bytes, so the bench and the sim share one rule.

THE PC BYTES are the chip's lane-0 RX stream in order, the 'S' + status trailer already removed by
bench.py. Each program's docstring (test/run_<prog>.py) says what it receives in which order; the
judges below name the slices they read.
"""
from __future__ import annotations

#: the W25Q128 on the bench: Winbond W25Q128JV, JEDEC ID (datasheet 8.2.30 "Read JEDEC ID"):
#: manufacturer EF (Winbond), memory type 40, capacity 18 (2^24 bytes = 128 Mbit). The 12-11 bench
#: read it (fpga/bench/switchboard/records/spiflash1_2026-12-11.json).
W25Q128_JEDEC = bytes([0xEF, 0x40, 0x18])


def crc8_maxim(data):
    """Dallas/Maxim 1-Wire CRC-8: x^8 + x^5 + x^4 + 1, reflected (0x8C), init 0 (DS18B20 datasheet,
    "CRC Generation"). A ROM or scratchpad whose last byte is its CRC gives 0 over all 8/9 bytes."""
    c = 0
    for b in data:
        for _ in range(8):
            mix = (c ^ b) & 1
            c >>= 1
            if mix:
                c ^= 0x8C
            b >>= 1
    return c


def spiflash_jedec(pc, cfg):
    """run_spiflash: the image reads JEDEC ID (9Fh) once per pass; each pass = 3 PC bytes.
    Pass: >= 3 whole replies, each EF 40 18 (the part's datasheet ID)."""
    n = len(pc) // 3
    reps = [pc[3 * i:3 * i + 3] for i in range(n)]
    p = []
    if n < 3:
        p.append("%d whole JEDEC replies, want >= 3" % n)
    bad = [r.hex(" ").upper() for r in reps if r != W25Q128_JEDEC]
    if bad:
        p.append("JEDEC replies %s != EF 40 18 (W25Q128JV)" % bad[:3])
    return p, dict(replies=n, first=reps[0].hex(" ").upper() if reps else None)


def _data_written(cfg):
    d = cfg.get("data_written")
    if d is None:
        return None
    return bytes.fromhex(d) if isinstance(d, str) else bytes(d)


def i2c_fram_readback(pc, cfg):
    """fpga/sim/bench_progs.I2CFram on the MB85RC256V: the PC gets, in order, T1's 3 + N ACK
    slots, T2's 3 ACK slots + the address+R ACK slot, then the N bytes read (N = 4). Pass: every
    ACK slot is an ACK (bit 0 = 0) and the bytes read == `data_written` (the fresh bytes bench.py
    put in the feed's data slots for THIS run). An absent part reads NACKs and FF."""
    data = _data_written(cfg)
    n = len(data) if data is not None else 4
    nack, ndat = 3 + n + 4, n
    p = []
    if data is None:
        p.append("the config / run gives no data_written: the read-back cannot be judged")
    if len(pc) < nack + ndat:
        return p + ["%d PC bytes, want %d (%d ACK slots + %d data)" % (len(pc), nack + ndat, nack, ndat)], \
            dict(pc=pc.hex(" ").upper())
    acks, got = pc[:nack], pc[nack:nack + ndat]
    bad = [i for i, b in enumerate(acks) if b & 1]
    if bad:
        p.append("ACK slots %s read NACK (bytes %s)" % (bad, acks.hex(" ").upper()))
    if data is not None and got != data:
        p.append("read back %s, wrote %s" % (got.hex(" ").upper(), data.hex(" ").upper()))
    if len(pc) > nack + ndat:
        p.append("%d PC bytes after the read (want none: one pass, then parked)" % (len(pc) - nack - ndat))
    return p, dict(written=data.hex(" ").upper() if data else None, read=got.hex(" ").upper(),
                   acks=acks.hex(" ").upper())


#: the v1 bench's probe (fpga/witness/onewire_hw_witness.json, model/gate_onewire_hw_witness.py
#: point 3). INFORMATION ONLY: the judge checks the family code and the CRC, so another probe passes.
V1_PROBE_ROM = bytes.fromhex("288A7AA911000030")
#: DS18B20 power-on scratchpad temperature, 85 C (datasheet Figure 9 / "Operation -- Measuring
#: Temperature": the register reads +85 C until the first conversion)
DS18B20_POR_RAW = 0x0550
#: a bench in a room; a probe held in a hand stays well inside it
DS18B20_PLAUSIBLE_C = (-20.0, 60.0)


def _expand(rxmap, rx):
    """the receive map's entries paired with the received bytes (None where nothing came)"""
    return [(tuple(r), rx[k] if k < len(rx) else None) for k, r in enumerate(rxmap)]


def ds18b20(pc, cfg):
    """fpga/sim/bench_progs.OneWireDS18B20 on a real DS18B20, VDD-powered: per phase, the PC's
    bytes against that phase's receive map (pe_proto.OneWire.feed's): every reset's presence
    (bit 5 = 0, bits 4..0 = 0) and an idle bus after it (FF); every command echo == the command;
    READ ROM: family 28h, CRC-8 over the 8 bytes == 0, not all zero; READ SCRATCHPAD: CRC-8 over
    the 9 bytes == 0, not all zero / all FF, the config register's fixed bits (bit 7 = 0, bits
    4..0 = 1), the reserved bytes 5 = FFh and 7 = 10h, the temperature NOT the power-on +85 C
    (Convert T completed within the host's fixed wait) and inside DS18B20_PLAUSIBLE_C. The ROM
    is compared with the v1 probe's for information only."""
    phases = cfg.get("_phase_pc")
    maps = [ph.get("rxmap") for ph in cfg.get("phases", [])]
    if phases is None:
        phases = [pc]
        maps = [cfg.get("rxmap")]
    p, det = [], {}
    if not maps or any(m is None for m in maps):
        return ["no receive map in the config: the 1-Wire bytes cannot be placed"], det
    if len(phases) != len(maps):
        return ["%d phases of PC bytes, %d receive maps" % (len(phases), len(maps))], det
    rom, sp = [], []
    for n, (rx, rxmap) in enumerate(zip(phases, maps)):
        if len(rx) < len(rxmap):
            p.append("phase %d: %d bytes received, the map wants %d" % (n + 1, len(rx), len(rxmap)))
        seq = _expand(rxmap, rx)
        for k, (r, b) in enumerate(seq):
            if r == ("reset", 0):
                if b is None or (b >> 5) & 1 or b & 0x1F:
                    p.append("phase %d byte %d: no presence pulse (reset byte %s)"
                             % (n + 1, k, "--" if b is None else "%02X" % b))
                nb = seq[k + 1][1] if k + 1 < len(seq) else None
                if nb != 0xFF:
                    p.append("phase %d byte %d: the bus is not idle after presence (%s)"
                             % (n + 1, k + 1, "--" if nb is None else "%02X" % nb))
            elif r[0] == "echo" and b != r[1]:
                p.append("phase %d byte %d: command %02X echoed as %s"
                         % (n + 1, k, r[1], "--" if b is None else "%02X" % b))
            elif r[0] == "read" and r[1] == "rom":
                rom.append(b)
            elif r[0] == "read" and r[1] == "sp":
                sp.append(b)
    if rom:
        det["rom"] = " ".join("--" if b is None else "%02X" % b for b in rom)
        if None in rom or len(rom) != 8:
            p.append("READ ROM: %d of 8 bytes" % len([b for b in rom if b is not None]))
        else:
            rb = bytes(rom)
            if rb[0] != 0x28:
                p.append("ROM family %02X, want 28h (DS18B20)" % rb[0])
            if crc8_maxim(rb) != 0:
                p.append("ROM CRC-8 fails (crc8 of the first 7 = %02X, byte 8 = %02X)"
                         % (crc8_maxim(rb[:7]), rb[7]))
            if not any(rb):
                p.append("ROM all zero (a bus held low passes the CRC)")
            det["rom_is_v1_probe"] = rb == V1_PROBE_ROM
    elif any(r and r[0] == "read" and r[1] == "rom" for m in maps for r in m):
        p.append("no ROM bytes placed")
    if sp:
        det["scratchpad"] = " ".join("--" if b is None else "%02X" % b for b in sp)
        if None in sp or len(sp) != 9:
            p.append("READ SCRATCHPAD: %d of 9 bytes" % len([b for b in sp if b is not None]))
        else:
            s = bytes(sp)
            if crc8_maxim(s) != 0:
                p.append("scratchpad CRC-8 fails (crc8 of the first 8 = %02X, byte 9 = %02X)"
                         % (crc8_maxim(s[:8]), s[8]))
            if not any(s) or all(b == 0xFF for b in s):
                p.append("scratchpad all 00 / all FF")
            if s[4] & 0x80 or (s[4] & 0x1F) != 0x1F:
                p.append("config register %02X: bit 7 must be 0 and bits 4..0 = 1" % s[4])
            if s[5] != 0xFF or s[7] != 0x10:
                p.append("reserved bytes 5 / 7 = %02X / %02X, want FF / 10" % (s[5], s[7]))
            raw = s[0] | s[1] << 8
            c = (raw - 0x10000 if raw & 0x8000 else raw) / 16.0
            det["temperature_c"] = c
            det["resolution_bits"] = 9 + ((s[4] >> 5) & 3)
            if raw == DS18B20_POR_RAW:
                p.append("temperature +85.0 C = the power-on value: Convert T did not complete")
            elif not DS18B20_PLAUSIBLE_C[0] <= c <= DS18B20_PLAUSIBLE_C[1]:
                p.append("temperature %.4f C outside the bench's %s C" % (c, DS18B20_PLAUSIBLE_C))
    elif any(r and r[0] == "read" and r[1] == "sp" for m in maps for r in m):
        p.append("no scratchpad bytes placed")
    return p, det


#: LAN8720A (Microchip/SMSC datasheet rev 1.4, refs/lan8720a_microchip_rev1.4.pdf): PHY
#: Identifier 1 (reg 2) = 0007h; PHY Identifier 2 (reg 3) = OUI bits 19..24 110000b, model 001111b,
#: revision (silicon dependent) -> C0Fx; Interrupt Mask (reg 30): bits 7:1 R/W, 15:8 and 0 RO.
#: PHY address = the PHYAD0 strap: 0 or 1 (section 3.7.1).
LAN8720_ID1, LAN8720_ID2_MASK, LAN8720_ID2 = 0x0007, 0xFFF0, 0xC0F0
LAN8720_IMR_MASK = 0x00FE


def mdio_reads(pc, nsamp=24):
    """[(ta bits, data)] per read: `nsamp` samples per read, MSB-first bytes (run_mdio.reads)"""
    bits = []
    for b in pc:
        bits += [(b >> (7 - i)) & 1 for i in range(8)]
    out = []
    for i in range(0, len(bits) - nsamp + 1, nsamp):
        r = bits[i:i + nsamp]
        out.append((tuple(r[0:2]), int("".join(map(str, r[2:18])), 2)))
    return out


def lan8720_mdio(pc, cfg):
    """fpga/sim/bench_progs.MdioLAN8720: per PHY address in cfg["mdio_plan"] (0 and 1, the strap's
    two values) the reads, in order, of: reg 30 after writing IMR_A, reg 30 after writing 0000,
    reg 2, reg 3. A PRESENT address: TA's second bit 0 on every read, reg 30 & 00FE == IMR_A &
    00FE then 0000 (the write path, two values), reg 2 == 0007, reg 3 & FFF0 == C0F0 (OUI + model
    001111b; the revision nibble is recorded). An ABSENT address: every read FFFF with TA 11 (the
    pull-up; TA's first sample is the master's own last bit, not judged). Pass: at least one
    present address, every address either present or absent."""
    plan = cfg.get("mdio_plan")
    if not plan:
        return ["no mdio_plan in the config"], {}
    reads = mdio_reads(pc)
    want_n = sum(len(x["reads"]) for x in plan)
    p, det = [], {}
    if len(reads) < want_n:
        return ["%d MDIO reads, want %d" % (len(reads), want_n)], dict(pc=pc.hex(" ").upper())
    k, present = 0, []
    for blk in plan:
        phy, rs = blk["phy"], blk["reads"]
        got = reads[k:k + len(rs)]
        k += len(rs)
        det["phy%d" % phy] = ["r%d=%04X ta%d%d" % (r["reg"], v, t[0], t[1]) for r, (t, v) in zip(rs, got)]
        # ABSENT: the pull-up -- data FFFF and TA's SECOND bit 1 (nobody drives it). TA's first
        # sample is not judged: it sees the master's own last REGAD bit while the line rises
        # (12-11 sim: r2 -> TA 01, r3 -> TA 11 on an absent address)
        if all(v == 0xFFFF and t[1] == 1 for t, v in got):
            continue
        bad = []
        for r, (t, v) in zip(rs, got):
            if t[1] != 0:
                bad.append("reg %d: TA second bit %d (the PHY drives 0)" % (r["reg"], t[1]))
            if (v & r["mask"]) != r["want"]:
                bad.append("reg %d read %04X, want %04X under mask %04X" % (r["reg"], v, r["want"], r["mask"]))
        if bad:
            p += ["PHY %d: %s" % (phy, x) for x in bad]
        else:
            present.append(phy)
            id2 = [v for r, (t, v) in zip(rs, got) if r["reg"] == 3]
            det["phy%d_revision" % phy] = id2[0] & 0xF if id2 else None
    det["present"] = present
    if not present and not p:
        p.append("no PHY answered at %s: every read FFFF (module absent / unpowered / MDIO unwired)"
                 % [b["phy"] for b in plan])
    if len(reads) > want_n:
        p.append("%d reads after the plan (want none: one pass, parked)" % (len(reads) - want_n))
    return p, det


#: MB85RS64V RDID (RAMXEED DS501-00015-6v1-E, "RDID"): Fujitsu 04h, continuation 7Fh, product
#: ID 03h (density 64 kbit) 02h
MB85RS64V_RDID = bytes([0x04, 0x7F, 0x03, 0x02])


def spi_fram_rs64v(pc, cfg):
    """fpga/sim/bench_progs.SpiFramRS64V: the PC gets RDID's 4 bytes, then the 4 bytes read back.
    Pass: RDID == 04 7F 03 02 (the part's datasheet answer) and the read == `data_written`."""
    data = _data_written(cfg)
    p = []
    if data is None:
        p.append("no data_written: the read-back cannot be judged")
    n = 4 + (len(data) if data else 4)
    if len(pc) < n:
        return p + ["%d PC bytes, want %d (RDID 4 + data)" % (len(pc), n)], dict(pc=pc.hex(" ").upper())
    rdid, got = pc[:4], pc[4:n]
    if rdid != MB85RS64V_RDID:
        p.append("RDID %s != 04 7F 03 02 (MB85RS64V)" % rdid.hex(" ").upper())
    if data is not None and got != data:
        p.append("read back %s, wrote %s" % (got.hex(" ").upper(), data.hex(" ").upper()))
    if len(pc) > n:
        p.append("%d PC bytes after the read (want none: one pass, parked)" % (len(pc) - n))
    return p, dict(rdid=rdid.hex(" ").upper(), read=got.hex(" ").upper(),
                   written=data.hex(" ").upper() if data else None)


#: JESD216 SFDP header: the signature "SFDP" at SFDP address 0, first byte 53h
SFDP_SIGNATURE = b"SFDP"


def w25q_data(pc, cfg):
    """fpga/sim/bench_progs.W25QData, three phases (erase / program / read): phase 2's PC bytes =
    Status Register-1; phase 3's = Status Register-1, the SFDP header's first 4 bytes, the 4
    bytes read. Pass: both status reads BUSY (bit 0) = 0, SFDP == 53 46 44 50, read == written."""
    phases = cfg.get("_phase_pc")
    data = _data_written(cfg)
    if not phases or len(phases) != 3:
        return ["want three phases of PC bytes (erase, program, read), got %s"
                % (None if phases is None else len(phases))], {}
    e, pr, rd = phases
    p, det = [], {}
    if data is None:
        p.append("no data_written: the read-back cannot be judged")
    if e:
        p.append("the erase phase returned %d PC bytes (want none)" % len(e))
    if len(pr) != 1:
        p.append("the program phase returned %d PC bytes (want 1: the status)" % len(pr))
    n = 1 + 4 + (len(data) if data else 4)
    if len(rd) != n:
        p.append("the read phase returned %d PC bytes (want %d)" % (len(rd), n))
    if p and (len(pr) < 1 or len(rd) < n):
        return p, dict(phases=[x.hex(" ").upper() for x in phases])
    sr2, sr3, sfdp, got = pr[0], rd[0], rd[1:5], rd[5:n]
    det.update(sr_after_erase=sr2, sr_after_program=sr3, sfdp=sfdp.hex(" ").upper(),
               read=got.hex(" ").upper(), written=data.hex(" ").upper() if data else None)
    if sr2 & 1:
        p.append("status after the erase wait %02X: BUSY -- the erase had not finished" % sr2)
    if sr3 & 1:
        p.append("status after the program wait %02X: BUSY -- the program had not finished" % sr3)
    if sfdp != SFDP_SIGNATURE:
        p.append("SFDP header %s != 53 46 44 50 ('SFDP')" % sfdp.hex(" ").upper())
    if data is not None and got != data:
        p.append("read back %s, wrote %s" % (got.hex(" ").upper(), data.hex(" ").upper()))
    return p, det


#: NEC timing (562.5 us units) in the receive program's samples (fpga/sim/bench_progs.NecReceive:
#: one sample every 8,438 cycles at 60 MHz = a quarter unit)
NEC_SAMPLES_PER_UNIT = 4.0


def nec_decode(samples, spu=NEC_SAMPLES_PER_UNIT, active_low=True):
    """samples (0/1, in time order) -> [frames]; a frame = dict(addr, naddr, cmd, ncmd, ok, why).
    Run lengths in units: leader mark 16 (+-25 %), space 8; a bit = mark 1 + space 1 (0) or 3 (1);
    32 bits LSB first; a REPEAT code (mark 16, space 4, mark 1) is reported as such."""
    mark = [(1 - s) if active_low else s for s in samples]
    runs = []
    for v in mark:
        if runs and runs[-1][0] == v:
            runs[-1][1] += 1
        else:
            runs.append([v, 1])
    u = [(v, n / spu) for v, n in runs]
    near = lambda x, want, tol=0.3: abs(x - want) <= max(tol * want, 0.6)
    frames, i = [], 0
    while i < len(u) - 1:
        if u[i][0] == 1 and near(u[i][1], 16, 0.25) and u[i + 1][0] == 0:
            if near(u[i + 1][1], 4, 0.3) and i + 2 < len(u) and u[i + 2][0] == 1 and near(u[i + 2][1], 1):
                frames.append(dict(repeat=True, ok=True))
                i += 3
                continue
            if not near(u[i + 1][1], 8, 0.25):
                # a leader followed by neither a frame's 4.5 ms nor a repeat's 2.25 ms space (a bad
                # repeat code: ir_remote.py 'badrepeat'): reported, never silently skipped
                frames.append(dict(repeat=False, ok=False, why="leader then a %.2f-unit space"
                                   % u[i + 1][1]))
                i += 2
                continue
            bits, j, why = [], i + 2, None
            while len(bits) < 32 and j + 1 < len(u):
                m, s = u[j], u[j + 1]
                if m[0] != 1 or not near(m[1], 1):
                    why = "bit %d: mark %.2f units" % (len(bits), m[1])
                    break
                if near(s[1], 1):
                    bits.append(0)
                elif near(s[1], 3):
                    bits.append(1)
                else:
                    why = "bit %d: space %.2f units" % (len(bits), s[1])
                    break
                j += 2
            if len(bits) == 32 and why is None:
                if not (j < len(u) and u[j][0] == 1 and near(u[j][1], 1)):
                    why = "no stop mark"
            byt = [sum(bits[8 * k + b] << b for b in range(8)) for k in range(len(bits) // 8)]
            f = dict(repeat=False, bytes=byt, why=why)
            if len(byt) == 4:
                f.update(addr=byt[0], naddr=byt[1], cmd=byt[2], ncmd=byt[3])
            f["ok"] = why is None and len(byt) == 4 and byt[0] ^ byt[1] == 0xFF and byt[2] ^ byt[3] == 0xFF
            frames.append(f)
            i = j
        else:
            i += 1
    return frames


def nec_rx(pc, cfg):
    """fpga/sim/bench_progs.NecReceive: the PC's bytes are the chip's samples of the TSOP output,
    8 a byte, LSB = the earliest. Pass: at least one whole NEC frame decodes with both complements
    right and address / command == cfg["nec_expect"] (default 00 / 45: fpga/bench/pico/ir_remote.py),
    and no frame decodes wrong (a repeat code is allowed)."""
    want = cfg.get("nec_expect") or [0x00, 0x45]
    samples = [(b >> k) & 1 for b in pc for k in range(8)]
    fr = nec_decode(samples)
    good = [f for f in fr if not f["repeat"] and f["ok"]]
    p = []
    if not good:
        p.append("no whole NEC frame decoded from %d samples (%s)" % (len(samples),
                 [f.get("why") for f in fr][:3] or "no leader"))
    bad = [f for f in fr if not f["repeat"] and not f["ok"]]
    if bad:
        p.append("%d NEC frame(s) decoded wrong: %s" % (len(bad), [f.get("why") or f.get("bytes") for f in bad][:3]))
    wrong = [f for f in good if [f["addr"], f["cmd"]] != list(want)]
    if wrong:
        p.append("decoded address / command %s, want %02X / %02X"
                 % (["%02X/%02X" % (f["addr"], f["cmd"]) for f in wrong][:3], want[0], want[1]))
    return p, dict(frames=len([f for f in fr if not f["repeat"]]), repeats=len([f for f in fr if f["repeat"]]),
                   good=len(good), samples=len(samples))


def uart_pattern(k):
    """the UART senders' byte k (fpga/bench/pico/uart_sender.py, tb_bench_core PEER 16)"""
    return (37 * k + 5) & 0xFF


def uart_rx(pc, cfg):
    """fpga/sim/bench_progs.UartRx (test/uart_rx.py): two PC bytes a frame -- the data, then
    {stop, d7..d1}. Pass: >= cfg["uart_min"] (default 8) frames; every frame's stop bit 1 and its
    second byte consistent with the first (d7..d1); the data the sender's pattern, consecutive.
    The first frame may be skipped (the window opened mid-frame on the bench). With
    cfg["uart_badstop"] = True (the fault): EXACTLY ONE framing error is wanted, the rest good."""
    pairs = [(pc[i], pc[i + 1]) for i in range(0, len(pc) - 1, 2)]
    p, det = [], dict(frames=len(pairs))
    seq = cfg.get("uart_seq")                   # a repeating message instead of the 37k + 5 pattern
    pat = (lambda k: seq[k % len(seq)]) if seq else uart_pattern
    if len(pc) % 2:
        p.append("an odd number of PC bytes (%d): a frame's second byte is missing" % len(pc))
    if not pairs:
        return p + ["no frame received"], det
    # the sender's index of the first plausible frame (0 or 1: a mid-frame start)
    inv = {}
    for k in range(256 if not seq else len(seq)):
        inv.setdefault(pat(k), k)
    start = 0 if pairs[0][0] in inv and (pairs[0][1] & 0x7F) == pairs[0][0] >> 1 else 1
    use = pairs[start:]
    det["skipped_first"] = bool(start)
    if len(use) < int(cfg.get("uart_min", 8)):
        p.append("%d whole frames, want >= %d" % (len(use), int(cfg.get("uart_min", 8))))
    ferr = [i for i, (d, s) in enumerate(use) if not s & 0x80]
    incons = [i for i, (d, s) in enumerate(use) if (s & 0x7F) != d >> 1]
    det.update(framing_errors=len(ferr), first=("%02X" % use[0][0]) if use else None)
    if incons:
        p.append("frames %s: the stop byte's d7..d1 differ from the data byte" % incons[:4])
    if cfg.get("uart_badstop"):
        if len(ferr) != 1:
            p.append("%d framing errors, the fault wants exactly 1" % len(ferr))
    elif ferr:
        p.append("framing errors at frames %s" % ferr[:4])
    if use and use[0][0] in inv:
        k0 = inv[use[0][0]]
        bad = [i for i, (d, _s) in enumerate(use) if d != pat(k0 + i)]
        if bad:
            p.append("%d of %d bytes break the sender's pattern (first at frame %d: %02X, want %02X)"
                     % (len(bad), len(use), bad[0], use[bad[0]][0], pat(k0 + bad[0])))
    else:
        p.append("the first byte %s is not the sender's" % (("%02X" % use[0][0]) if use else None))
    return p, det


#: the bench's CAN frame (fpga/sim/bench_progs.CanAck): ID 123h, DLC 2, data A5 5A; its 50
#: destuffed bits SOF..CRC, packed LSB-first 8 a byte (the chip's CAN-mode pushes)
CAN_ID, CAN_DATA = 0x123, (0xA5, 0x5A)


def can_crc15(bits):
    c = 0
    for b in bits:
        top = (c >> 14) & 1
        c = ((c << 1) & 0x7FFF) ^ (0x4599 if (b ^ top) else 0)
    return c


def can_frame_bits(can_id=CAN_ID, data=CAN_DATA):
    b = [0] + [(can_id >> (10 - i)) & 1 for i in range(11)] + [0, 0, 0] + \
        [(len(data) >> (3 - i)) & 1 for i in range(4)]
    for x in data:
        b += [(x >> (7 - i)) & 1 for i in range(8)]
    c = can_crc15(b)
    return b + [(c >> (14 - k)) & 1 for k in range(15)]


def can_rx(pc, cfg):
    """fpga/sim/bench_progs.CanAck: the PC gets each received frame's destuffed bits SOF..CRC,
    LSB-first, 7 bytes a frame (50 bits; the 7th push carries 2 bits, in its top two). Per 7-byte group: the bits; its CRC15 recomputed here
    (ISO 11898-1: x^15+x^14+x^10+x^8+x^7+x^4+x^3+1, init 0, over SOF..data) == the frame's; the
    ID / DLC / data == the dongle's frame. Pass: >= cfg["can_good"] (default 1) good frames and,
    unless cfg["can_fault"], none bad. (Whether the DONGLE saw our ACK is the dongle's own
    report on the PC -- its TX-OK / no ACK-error counters -- recorded beside this verdict.)"""
    want = can_frame_bits(cfg.get("can_id", CAN_ID), tuple(cfg.get("can_data", CAN_DATA)))
    nb = len(want)
    per = (nb + 7) // 8
    groups = [pc[i:i + per] for i in range(0, len(pc) - per + 1, per)]
    good, bad = 0, []
    r = nb % 8 or 8                      # the last push's bit count (50 = 6 x 8 + 2)
    # an n-bit LSB-first push shifts in at bit 7: its n bits sit in bits 8-n .. 7 (the low bits
    # are the register's leftovers -- 12-11 sim: the 2-bit tail read 3A, its top bits 00)
    pos = lambda k: (k % 8) if k < nb - r else (8 - r) + (k - (nb - r))
    for g in groups:
        bits = [(g[k // 8] >> pos(k)) & 1 for k in range(nb)]
        crc_ok = can_crc15(bits[:-15]) == sum(b << (14 - k) for k, b in enumerate(bits[-15:]))
        if bits == want and crc_ok:
            good += 1
        else:
            bad.append((g.hex(" ").upper(), "CRC ok" if crc_ok else "CRC BAD"))
    p = []
    if good < int(cfg.get("can_good", 1)):
        p.append("%d good frames, want >= %s" % (good, cfg.get("can_good", 1)))
    if bad and not cfg.get("can_fault"):
        p.append("%d frame(s) differ from the dongle's: %s" % (len(bad), bad[:2]))
    if len(pc) % per:
        p.append("%d trailing PC bytes (a partial frame)" % (len(pc) % per))
    return p, dict(frames=len(groups), good=good, bad=len(bad))


def uart_rec(pc, cfg):
    """fpga/sim/bench_progs.UartRec (the RECOVERED receive, 8N1): THREE PC bytes a frame -- the
    start sample (a 1-bit push: bit 7), the data byte, the stop sample (bit 7). Pass: >= uart_min
    frames; every start 0; the data the sender's pattern (37 k + 5), consecutive, the first frame
    skippable (the window opened mid-frame); every stop 1 -- except the faults: uart_badstop wants
    exactly one stop 0; uart_break wants a BREAK seen (a frame of data 00 with stop 0) and the
    pattern resumed after it (bytes lost in the break are allowed there only)."""
    tr = [tuple(pc[i:i + 3]) for i in range(0, len(pc) - 2, 3)]
    p, det = [], dict(frames=len(tr))
    if len(pc) % 3:
        p.append("%d PC bytes: not whole frames of 3" % len(pc))
    if not tr:
        return p + ["no frame received"], det
    inv = {uart_pattern(k): k for k in range(256)}
    ok0 = lambda t: not (t[0] >> 7) & 1 and t[1] in inv and (t[2] >> 7) & 1
    start = 0 if ok0(tr[0]) else 1
    use = tr[start:]
    det["skipped_first"] = bool(start)
    if len(use) < int(cfg.get("uart_min", 8)):
        p.append("%d whole frames, want >= %d" % (len(use), int(cfg.get("uart_min", 8))))
    bad_start = [i for i, t in enumerate(use) if (t[0] >> 7) & 1]
    ferr = [i for i, t in enumerate(use) if not (t[2] >> 7) & 1]
    brk = [i for i, t in enumerate(use) if t[1] == 0x00 and not (t[2] >> 7) & 1]
    det.update(framing_errors=len(ferr), breaks=len(brk))
    if bad_start:
        p.append("frames %s: the start sample reads 1" % bad_start[:4])
    if cfg.get("uart_break"):
        if not brk:
            p.append("no BREAK seen (a frame of data 00 with stop 0)")
        good = [t for i, t in enumerate(use) if i not in ferr]
    else:
        if cfg.get("uart_badstop"):
            if len(ferr) != 1:
                p.append("%d framing errors, the fault wants exactly 1" % len(ferr))
        elif ferr:
            p.append("framing errors at frames %s" % ferr[:4])
        good = use
    seq = [t[1] for t in good]
    if seq and seq[0] in inv:
        k0 = inv[seq[0]]
        # consecutive, except across a break (the sender's frames lost there)
        ks = [inv.get(b) for b in seq]
        steps = [(b - a) % 256 for a, b in zip(ks, ks[1:]) if a is not None and b is not None]
        jumps = [s for s in steps if s != 1]
        if None in ks or (jumps and not (cfg.get("uart_break") and len(jumps) == 1)):
            p.append("the data break the sender's pattern (steps %s)" % sorted(set(steps))[:5])
        det["first"] = "%02X" % seq[0]
        det["k0"] = k0
    else:
        p.append("the first byte is not the sender's")
    return p, det


#: the RS-485 message (fpga/sim/bench_progs.Rs485.MSG): "RS48"
RS485_MSG = (0x52, 0x53, 0x34, 0x38)


def rs485(pc, cfg):
    """fpga/sim/bench_progs.Rs485: the chip's own messages back through the second transceiver,
    received by test/uart_rx.py's program: uart_rx's rules with the message as the pattern (its
    bytes in order, repeating, stop bits 1). The DE timing is judged on the wire, not here."""
    c = dict(cfg)
    c.setdefault("uart_seq", list(cfg.get("rs485_msg") or RS485_MSG))
    return uart_rx(pc, c)


def smbus_crc8(data):
    """SMBus PEC: x^8 + x^2 + x + 1, MSB first, init 0"""
    c = 0
    for b in data:
        c ^= b
        for _ in range(8):
            c = ((c << 1) ^ 0x07) & 0xFF if c & 0x80 else (c << 1) & 0xFF
    return c


#: TI INA233 (SBOS790A Table 6-4): MFR_CALIBRATION D4h (R/W, default 0001h), TI_MFR_ID E0h = 5449h
INA233_ADDR, INA233_CAL, INA233_ID, INA233_ID_WORD = 0x40, 0xD4, 0xE0, 0x5449


def ina233(pc, cfg):
    """fpga/sim/bench_progs.Ina233 (run_smbus's image): two passes of 11 PC bytes -- the write
    word's 5 ACK slots (address, command, low, high, PEC), the read word's 3 ACK slots (address,
    command, the Sr's address), the low and high data bytes, the device's PEC. Pass: every ACK
    slot an ACK (the PEC slot ACKed = the device accepted the chip's CRC unit's PEC); pass 1 read
    MFR_CALIBRATION == X (data_written, low byte first); pass 2 read TI_MFR_ID == 5449h ("TI");
    every read's PEC == an independent CRC-8 over address, command, address+R, low, high."""
    data = _data_written(cfg)
    p = []
    if data is None or len(data) < 2:
        return ["no data_written (X)"], {}
    if len(pc) < 22:
        return ["%d PC bytes, want 22 (two passes of 11)" % len(pc)], dict(pc=pc.hex(" ").upper())
    a = cfg.get("ina_addr", INA233_ADDR) << 1
    det = {}
    for n, (cmd, want) in enumerate(((INA233_CAL, data[0] | data[1] << 8), (INA233_ID, INA233_ID_WORD))):
        g = pc[11 * n:11 * n + 11]
        acks, lo, hi, pec = g[:8], g[8], g[9], g[10]
        if any(b & 1 for b in acks):
            p.append("pass %d: NACK in the ACK slots %s%s" % (n + 1, acks.hex(" ").upper(),
                     " (slot 5 = the write's PEC: the device refused the chip's PEC)" if acks[4] & 1 else ""))
        v = lo | hi << 8
        if v != want:
            p.append("pass %d: read %04X from %02Xh, want %04X" % (n + 1, v, cmd, want))
        if pec != smbus_crc8([a, cmd, a | 1, lo, hi]):
            p.append("pass %d: the read's PEC %02X != CRC-8 %02X" % (n + 1, pec, smbus_crc8([a, cmd, a | 1, lo, hi])))
        det["pass%d" % (n + 1)] = "%02Xh -> %04X PEC %02X" % (cmd, v, pec)
    return p, det


def spi_target(pc, cfg):
    """fpga/sim/bench_progs.SpiTarget: the PC gets the MOSI bytes the master sent, 2 a transaction:
    (30+k, C0+k), k = 0..N-1 (fpga/bench/pico/spi_master.py sends exactly these). The MISO side
    is the master's report (the Pico prints what it read: A0+k, 50+k)."""
    n = int(cfg.get("spi_n", 6))
    want = bytes(b for k in range(n) for b in (0x30 + k, 0xC0 + k))
    p = [] if pc[:len(want)] == want else ["MOSI bytes %s != the master's %s" % (pc.hex(" ").upper(),
                                                                               want.hex(" ").upper())]
    if len(pc) > len(want):
        p.append("%d PC bytes after the %d transactions" % (len(pc) - len(want), n))
    return p, dict(mosi=pc[:len(want)].hex(" ").upper())


JUDGES = {
    "uart_rec": uart_rec,
    "spi_target": spi_target,
    "ina233": ina233,
    "rs485": rs485,
    "can_rx": can_rx,
    "uart_rx": uart_rx,
    "nec_rx": nec_rx,
    "w25q_data": w25q_data,
    "spi_fram_rs64v": spi_fram_rs64v,
    "lan8720_mdio": lan8720_mdio,
    "spiflash_jedec": spiflash_jedec,
    "i2c_fram_readback": i2c_fram_readback,
    "ds18b20": ds18b20,
}


def judge(name, pc, cfg):
    if name not in JUDGES:
        return ["unknown part judge %r (fpga/host/part_judges.py)" % name], {}
    return JUDGES[name](bytes(pc), cfg or {})


def selftest():
    # DS18B20 datasheet's worked CRC example ROM: 02 1C B8 01 00 00 00, CRC A2
    assert crc8_maxim(bytes.fromhex("021CB801000000")) == 0xA2
    assert crc8_maxim(bytes.fromhex("021CB801000000A2")) == 0
    p, d = spiflash_jedec(W25Q128_JEDEC * 4, {})
    assert not p and d["replies"] == 4
    p, _ = spiflash_jedec(W25Q128_JEDEC * 2 + b"\xff\xff\xff", {})
    assert p, "an absent part (FF FF FF) passed"
    cfg = dict(data_written="5A C3 0F E1")
    good = bytes(11) + bytes.fromhex("5AC30FE1")
    assert i2c_fram_readback(good, cfg)[0] == []
    assert i2c_fram_readback(bytes(11) + bytes.fromhex("5AC30FE0"), cfg)[0], "a wrong byte passed"
    assert i2c_fram_readback(bytes([1] * 11) + b"\xff" * 4, cfg)[0], "an absent FRAM passed"
    assert i2c_fram_readback(good, {})[0], "no data_written passed"
    # DS18B20: the v1 probe's ROM; a +21.5 C scratchpad (0158h) with its CRC; JSON-shaped maps
    rst = [["reset", 0], ["reset", 1]]
    m1 = rst + [["echo", 0x33]] + [["read", "rom", i] for i in range(8)] + rst + \
        [["echo", 0xCC], ["echo", 0x44]]
    m2 = rst + [["echo", 0xCC], ["echo", 0xBE]] + [["read", "sp", i] for i in range(9)]
    sp8 = bytes.fromhex("58014B467FFF0810")
    spd = sp8 + bytes([crc8_maxim(sp8)])
    pres = bytes([0xC0, 0xFF])
    ph1 = pres + b"\x33" + V1_PROBE_ROM + pres + b"\xcc\x44" + b"\xff\xff"
    ph2 = pres + b"\xcc\xbe" + spd
    c = dict(phases=[dict(rxmap=m1), dict(rxmap=m2)], _phase_pc=[ph1, ph2])
    p, d = ds18b20(ph1 + ph2, c)
    assert not p and d["temperature_c"] == 21.5 and d["rom_is_v1_probe"], (p, d)
    por8 = bytes.fromhex("50054B467FFF0C10")
    c["_phase_pc"] = [ph1, pres + b"\xcc\xbe" + por8 + bytes([crc8_maxim(por8)])]
    assert any("power-on" in x for x in ds18b20(b"", c)[0]), "an 85 C scratchpad passed"
    c["_phase_pc"] = [bytes([0x00] * len(ph1)), ph2]
    assert ds18b20(b"", c)[0], "a bus held low passed"
    badrom = bytearray(V1_PROBE_ROM)
    badrom[3] ^= 1
    c["_phase_pc"] = [pres + b"\x33" + bytes(badrom) + pres + b"\xcc\x44", ph2]
    assert any("ROM CRC" in x for x in ds18b20(b"", c)[0]), "a bad ROM CRC passed"
    c["_phase_pc"] = [bytes([0xFF, 0xFF]) + ph1[2:], ph2]
    assert any("presence" in x for x in ds18b20(b"", c)[0]), "a missing presence passed"
    # LAN8720A: reads packed as 24 samples (TA 2 + 16 data + 6 released ones), MSB first
    def rd(ta, v):
        bits = list(ta) + [int(b) for b in "{:016b}".format(v)] + [1] * 6
        return bits

    def pack(reads):
        bits = sum(reads, [])
        return bytes(int("".join(map(str, bits[i:i + 8])), 2) for i in range(0, len(bits), 8))
    plan = [dict(phy=phy, reads=[dict(reg=2, want=0x0007, mask=0xFFFF), dict(reg=3, want=0xC0F0, mask=0xFFF0),
                                 dict(reg=30, want=0xAA, mask=0xFE), dict(reg=30, want=0, mask=0xFE)])
            for phy in (0, 1)]
    absent = [rd((1, 1), 0xFFFF)] * 4
    good = [rd((1, 0), 0x0007), rd((1, 0), 0xC0F1), rd((1, 0), 0x00AA), rd((1, 0), 0x0000)]
    p, d = lan8720_mdio(pack(absent + good), dict(mdio_plan=plan))
    assert not p and d["present"] == [1] and d["phy1_revision"] == 1, (p, d)
    assert lan8720_mdio(pack(absent + absent), dict(mdio_plan=plan))[0], "no PHY passed"
    bad = good[:3] + [rd((1, 0), 0x00AA)]
    assert lan8720_mdio(pack(absent + bad), dict(mdio_plan=plan))[0], "a stuck mask register passed"
    wrongid = [rd((1, 0), 0x0022)] + good[1:]
    assert lan8720_mdio(pack(wrongid + absent), dict(mdio_plan=plan))[0], "a wrong PHY ID passed"
    # MB85RS64V
    cfg = dict(data_written="5A C3 0F E1")
    assert spi_fram_rs64v(MB85RS64V_RDID + bytes.fromhex("5AC30FE1"), cfg)[0] == []
    assert spi_fram_rs64v(b"\xff" * 8, cfg)[0], "an absent SPI FRAM passed"
    # W25Q128 three phases
    w = [b"", b"\x00", b"\x00" + SFDP_SIGNATURE + bytes.fromhex("5AC30FE1")]
    assert w25q_data(b"", dict(_phase_pc=w, data_written="5A C3 0F E1"))[0] == []
    w2 = [b"", b"\x03", w[2]]
    assert any("BUSY" in x for x in w25q_data(b"", dict(_phase_pc=w2, data_written="5A C3 0F E1"))[0])
    w3 = [b"", b"\x00", b"\x00" + SFDP_SIGNATURE + bytes.fromhex("5A830F01")]
    assert w25q_data(b"", dict(_phase_pc=w3, data_written="5A C3 0F E1"))[0], "an unerased AND passed"
    # NEC receive: units -> 4 samples each, TSOP active low, LSB-first bytes; idle high around
    def nec_units(addr, cmd, ncmd=None):
        ncmd = (~cmd & 0xFF) if ncmd is None else ncmd
        un = [1] * 16 + [0] * 8
        for byte in (addr, ~addr & 0xFF, cmd, ncmd):
            for i in range(8):
                un += [1] + [0] * (3 if (byte >> i) & 1 else 1)
        return un + [1]

    def nec_pc(units):
        s = [1] * 40 + [1 - x for x in units for _ in range(4)] + [1] * 60
        s += [1] * (-len(s) % 8)
        return bytes(sum(s[i + k] << k for k in range(8)) for i in range(0, len(s), 8))
    assert nec_rx(nec_pc(nec_units(0x00, 0x45)), {})[0] == []
    assert nec_rx(nec_pc(nec_units(0x00, 0x46)), {})[0], "a wrong command passed"
    assert nec_rx(nec_pc(nec_units(0x00, 0x45, ncmd=0xBB)), {})[0], "a bad complement passed"
    assert nec_rx(bytes([0xFF] * 40), {})[0], "silence passed"
    # UART receive: pairs (data, {stop, d7..d1})
    ub = lambda k, stop=1: bytes([uart_pattern(k), (stop << 7) | (uart_pattern(k) >> 1)])
    good = b"".join(ub(k) for k in range(3, 15))
    assert uart_rx(good, {})[0] == []
    assert uart_rx(b"".join(ub(k) for k in (3, 4, 6, 7, 8, 9, 10, 11, 12)), {})[0], "a lost byte passed"
    one_bad = b"".join(ub(k, 0 if k == 7 else 1) for k in range(3, 15))
    assert uart_rx(one_bad, {})[0], "a framing error passed"
    assert uart_rx(one_bad, dict(uart_badstop=True))[0] == []
    assert uart_rx(good, dict(uart_badstop=True))[0], "the fault with no framing error passed"
    rb = lambda x: bytes([x, 0x80 | (x >> 1)])
    msgs = b"".join(rb(RS485_MSG[k % 4]) for k in range(1, 13))
    assert rs485(msgs, {})[0] == [], rs485(msgs, {})
    assert rs485(b"".join(rb(RS485_MSG[k % 4]) for k in (1, 2, 3, 5, 6, 7, 8, 9, 10)), {})[0], "a lost byte passed"
    # the recovered UART: (start bit 7 = 0, data, stop bit 7 = 1)
    tri = lambda k, stop=1: bytes([0x00, uart_pattern(k), 0x80 if stop else 0x00])
    assert uart_rec(b"".join(tri(k) for k in range(2, 26)), dict(uart_min=20))[0] == []
    assert uart_rec(b"".join(tri(k, 0 if k == 9 else 1) for k in range(2, 26)), dict(uart_min=20))[0]
    assert uart_rec(b"".join(tri(k, 0 if k == 9 else 1) for k in range(2, 26)),
                    dict(uart_min=20, uart_badstop=True))[0] == []
    brk = b"".join(tri(k) for k in range(2, 10)) + bytes([0, 0, 0]) + b"".join(tri(k) for k in range(12, 26))
    assert uart_rec(brk, dict(uart_min=20, uart_break=True))[0] == [], uart_rec(brk, dict(uart_min=20, uart_break=True))
    assert uart_rec(brk, dict(uart_min=20))[0], "a break passed without the fault flag"
    print("PART-JUDGES selftest: ok")
    return 0


if __name__ == "__main__":
    import sys
    sys.exit(selftest())
