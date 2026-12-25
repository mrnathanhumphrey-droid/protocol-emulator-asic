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
#: THE LEADER'S SPACE, in units, and its bands. A frame's is 8 (4.5 ms), a repeat code's 4 (2.25 ms),
#: each +- NEC_SPACE_TOL: the sampling's quarter unit and the TSOP38238's pulse distortion (a few
#: carrier cycles, ~0.3 unit) both fit well inside 1. ⛔ 12-15: the frame's band was +- 2 units
#: (near(x, 8, 0.25)), which took the Pico's broken repeat -- ir_remote.py repeat_words(bad=True):
#: 129 carrier cycles = 3.395 ms = NEC_BADREPEAT_SPACE units -- as a frame's leader and then
#: failed it as "bit 0: space". Between the two bands (5..7 units) nothing is a valid NEC leader.
NEC_FRAME_SPACE, NEC_REPEAT_SPACE, NEC_SPACE_TOL = 8.0, 4.0, 1.0
NEC_BADREPEAT_SPACE = 129 / 38000.0 / 562.5e-6
#: a 'badrepeat' fault run: each broken repeat's space within this of NEC_BADREPEAT_SPACE (it stays
#: inside the gap between the bands: 6.04 +- 0.75 = 5.29 .. 6.79)
NEC_BADREPEAT_TOL = 0.75


def nec_decode(samples, spu=NEC_SAMPLES_PER_UNIT, active_low=True):
    """samples (0/1, in time order) -> [frames]; a frame = dict(kind, repeat, ok, why, ...).
    Run lengths in units: leader mark 16 (+-25 %), then its space: 8 +- 1 a FRAME (a bit = mark 1 +
    space 1 (0) or 3 (1); 32 bits LSB first; addr, naddr, cmd, ncmd), 4 +- 1 a REPEAT code (then a
    1-unit mark). A leader whose space is in neither band is reported, never skipped: kind
    "badrepeat" when it is followed by a repeat code's 1-unit mark and then silence (a broken
    repeat: ir_remote.py 'badrepeat'), else kind "badleader". `space` = the leader's space, units."""
    mark = [(1 - s) if active_low else s for s in samples]
    runs = []
    for v in mark:
        if runs and runs[-1][0] == v:
            runs[-1][1] += 1
        else:
            runs.append([v, 1])
    u = [(v, n / spu) for v, n in runs]
    near = lambda x, want, tol=0.3: abs(x - want) <= max(tol * want, 0.6)
    in_band = lambda x, want: abs(x - want) <= NEC_SPACE_TOL
    # after a repeat code's 1-unit mark: silence (a long space, or the end of the samples)
    silent = lambda k: k >= len(u) or (u[k][0] == 0 and (u[k][1] >= NEC_FRAME_SPACE or k == len(u) - 1))
    frames, i = [], 0
    while i < len(u) - 1:
        if u[i][0] == 1 and near(u[i][1], 16, 0.25) and u[i + 1][0] == 0:
            sp = u[i + 1][1]
            tail = i + 2 < len(u) and u[i + 2][0] == 1 and near(u[i + 2][1], 1)
            if in_band(sp, NEC_REPEAT_SPACE):
                frames.append(dict(kind="repeat", repeat=True, ok=bool(tail), space=sp,
                                   why=None if tail else "repeat code: no 1-unit mark after its "
                                                         "%.2f-unit space" % sp))
                i += 3 if tail else 2
                continue
            if not in_band(sp, NEC_FRAME_SPACE):
                # a leader followed by neither a frame's 4.5 ms (8 units) nor a repeat's 2.25 ms (4)
                # space: reported, never silently skipped
                if tail and silent(i + 3):
                    frames.append(dict(kind="badrepeat", repeat=True, ok=False, space=sp,
                                       why="broken repeat code: leader, a %.2f-unit space (a repeat's "
                                           "is %g, a frame's %g), the 1-unit mark"
                                           % (sp, NEC_REPEAT_SPACE, NEC_FRAME_SPACE)))
                    i += 3
                else:
                    frames.append(dict(kind="badleader", repeat=False, ok=False, space=sp,
                                       why="leader then a %.2f-unit space (a frame's is %g, a "
                                           "repeat's %g)" % (sp, NEC_FRAME_SPACE, NEC_REPEAT_SPACE)))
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
            f = dict(kind="frame", repeat=False, bytes=byt, why=why, space=sp)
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
    8 a byte, LSB = the earliest. CLEAN pass: at least one whole NEC frame decodes with both
    complements right and address / command == cfg["nec_expect"] (default 00 / 45:
    fpga/bench/pico/ir_remote.py), no frame decodes wrong, no broken leader / repeat (a valid repeat
    code is allowed).
    THE FAULT cfg["nec_badrepeat"] (`bench.py run --fault badrepeat`; ir_remote.main('badrepeat'):
    one frame, then repeat codes whose space is 3.4 ms instead of 2.25): pass only if >= 1 broken
    repeat is decoded AS one (kind "badrepeat", its space NEC_BADREPEAT_SPACE +- NEC_BADREPEAT_TOL),
    NO valid repeat code is decoded (one would be the fault not sent, or a receiver that accepts
    it), and every whole frame seen is right. A good frame is not required: the window (279 ms)
    catches the remote's first frame only when the run starts before the Pico."""
    want = cfg.get("nec_expect") or [0x00, 0x45]
    fault = bool(cfg.get("nec_badrepeat"))
    samples = [(b >> k) & 1 for b in pc for k in range(8)]
    fr = nec_decode(samples)
    good = [f for f in fr if f["kind"] == "frame" and f["ok"]]
    bad = [f for f in fr if f["kind"] in ("frame", "badleader") and not f["ok"]]
    reps = [f for f in fr if f["kind"] == "repeat" and f["ok"]]
    badreps = [f for f in fr if f["kind"] == "badrepeat" or (f["kind"] == "repeat" and not f["ok"])]
    p = []
    if not good and not fault:
        p.append("no whole NEC frame decoded from %d samples (%s)" % (len(samples),
                 [f.get("why") for f in fr][:3] or "no leader"))
    if bad:
        p.append("%d NEC frame(s) decoded wrong: %s" % (len(bad), [f.get("why") or f.get("bytes") for f in bad][:3]))
    wrong = [f for f in good if [f["addr"], f["cmd"]] != list(want)]
    if wrong:
        p.append("decoded address / command %s, want %02X / %02X"
                 % (["%02X/%02X" % (f["addr"], f["cmd"]) for f in wrong][:3], want[0], want[1]))
    if fault:
        if not badreps:
            p.append("the badrepeat fault: no broken repeat code decoded (%d valid repeats, %d frames)"
                     % (len(reps), len(good)))
        off = [f for f in badreps if f["kind"] != "badrepeat"
               or abs(f["space"] - NEC_BADREPEAT_SPACE) > NEC_BADREPEAT_TOL]
        if off:
            p.append("the badrepeat fault: %d broken repeat(s) not the remote's (space %s units, want "
                     "%.2f +- %.2f): %s" % (len(off), ["%.2f" % f["space"] for f in off][:3],
                                            NEC_BADREPEAT_SPACE, NEC_BADREPEAT_TOL,
                                            [f.get("why") for f in off][:2]))
        if reps:
            p.append("the badrepeat fault: %d VALID repeat code(s) decoded (the fault wants every repeat "
                     "broken)" % len(reps))
    elif badreps:
        p.append("%d broken repeat code(s): %s" % (len(badreps), [f.get("why") for f in badreps][:2]))
    return p, dict(frames=len([f for f in fr if not f["repeat"]]), repeats=len(reps),
                   broken_repeats=len(badreps), good=len(good), samples=len(samples),
                   broken_repeat_space=["%.2f" % f["space"] for f in badreps][:4] or None,
                   fault="badrepeat" if fault else None)


def uart_pattern(k):
    """the UART senders' byte k (fpga/bench/pico/uart_sender.py, tb_bench_core PEER 16)"""
    return (37 * k + 5) & 0xFF


#: THE PICO'S UART FAULTS (fpga/bench/pico/uart_sender.py, FAULT_EVERY = 50): sender frame k --
#: counted from the sender's start -- is faulted when k % 50 == 49. 'badstop': that frame's stop
#: bit is 0. 'break': BEFORE that frame, the line LOW for 60 bit times, then 20 idle bits, then the
#: frame itself (the break is INSERTED: no frame is lost). The bench window (279.6 ms) opens at an
#: arbitrary phase of the stream, so it holds about frames / 50 faults on one lattice.
UART_FAULT_EVERY = 50


def _uart_judge(recs, partial, cfg, gap_default):
    """THE SHARED RULE of uart_rx / uart_rec on the chip's records, each (data, start sample, stop
    sample, consistent). What the chip records (src/pe_engine.v: a one-pin ARM fires on an EDGE --
    `arm_raw` = pin_fall -- so a line held low cannot re-trigger it):
      a good frame      the data, start 0, stop 1
      a 'badstop' frame the data (still the sender's), stop 0
      a 'break'         ONE record of data 00, start 0, stop 0 (every sample inside the 60-bit
                        low); the ARM then waits for the NEXT fall -- frame k's start bit
    The walk: the first record anchors the sender's index k (the pattern 37k + 5 is one-to-one mod
    256); every later frame must be k + 1 -- across a break too (cfg uart_break_lost: frames a break
    REPLACES; 0 = the Pico's, which inserts it; tb_bench_core's PEER 16 replaces 2). The first record
    is dropped when the walk without it has fewer errors (the window opened mid-frame: the ARM took a
    data bit's fall). A trailing partial record (the window closed mid-frame) is kept only if its
    bytes are the next frame's.
    CLEAN (no fault flag): every stop 1 -- a framing error or a break fails the run.
    FAULT (uart_badstop / uart_break): every framing error (badstop) / break record (break) sits on
    ONE lattice of UART_FAULT_EVERY sender frames (consecutive faults exactly 50 apart), every
    lattice point inside the frames caught has its fault (a break just before the first frame or
    after the last is optional: the window may have opened / closed inside it), the count is within
    +-1 of (frames caught) / 50, and every other record is a good frame of the pattern."""
    seq = cfg.get("uart_seq")                   # a repeating message instead of the 37k + 5 pattern
    pat = (lambda k: seq[k % len(seq)]) if seq else uart_pattern
    mod = len(seq) if seq else 256
    inv = {}
    for k in range(mod):
        inv.setdefault(pat(k), k)
    badstop, brk = bool(cfg.get("uart_badstop")), bool(cfg.get("uart_break"))
    every = int(cfg.get("uart_fault_every", UART_FAULT_EVERY))
    lost = int(cfg.get("uart_break_lost", 0))
    p, det = [], dict(records=len(recs))
    if not recs:
        return p + ["no frame received"], det

    #: the walk's error classes, one problem line each (capture_judge filters the framing line out
    #: when it judges the wire's own records: a pattern error must never share it)
    ERR = (("pattern", "the data break the sender's pattern"), ("framing", "framing errors (stop 0)"),
           ("break", "BREAK records (data 00, stop 0) with no break fault"),
           ("start", "the start sample reads 1"), ("cons", "the stop byte's d7..d1 differ from the data"))

    def walk(s):
        ev, k, after = [], None, False
        errs = {c: [] for c, _t in ERR}
        for i in range(s, len(recs)):
            d, st, sp, cons = recs[i]
            if brk and d == 0 and st == 0 and sp == 0:
                ev.append(["break", None if k is None else k + 1, i])
                after = True
                continue
            if d == 0 and st == 0 and sp == 0 and not (k is not None and pat(k + 1) == 0):
                # a BREAK's record with no break fault flag: one error, and the walk is not re-anchored
                errs["break"].append("record %d" % i)
                continue
            if k is None:
                if d not in inv:
                    errs["pattern"].append("record %d: data %02X is not the sender's" % (i, d))
                    continue
                k = inv[d]
                for e in ev:                    # a break before the first frame caught
                    if e[1] is None:
                        e[1] = k - lost
            else:
                want = k + 1 + (lost if after else 0)
                if d != pat(want):
                    errs["pattern"].append("record %d: data %02X, the sender's next is %02X%s"
                                           % (i, d, pat(want), " (after a break)" if after else ""))
                    k = want + ((inv[d] - want) % mod if d in inv else 0)
                else:
                    k = want
            after = False
            if st:
                errs["start"].append("record %d (data %02X)" % (i, d))
            if not cons:
                errs["cons"].append("record %d (data %02X)" % (i, d))
            if not sp:
                if badstop:
                    ev.append(["badstop", k, i])
                else:
                    errs["framing"].append("record %d (data %02X)" % (i, d))
            ev.append(["frame", k, i])
        return dict(ev=ev, errs=errs, nerr=sum(len(v) for v in errs.values()), k=k, after=after, start=s)

    w = walk(0)
    if len(recs) > 1:
        w1 = walk(1)
        if w1["nerr"] < w["nerr"]:
            w = w1
    det["skipped_first"] = bool(w["start"])
    ks = [e[1] for e in w["ev"] if e[0] == "frame"]
    det.update(frames=len(ks), framing_errors=sum(1 for d, _a, sp, _c in recs[w["start"]:] if not sp),
               first=("%02X" % pat(ks[0])) if ks else None)
    if len(ks) < int(cfg.get("uart_min", 8)):
        p.append("%d whole frames, want >= %d" % (len(ks), int(cfg.get("uart_min", 8))))
    for c, txt in ERR:
        if w["errs"][c]:
            p.append("%s: %d record(s), %s" % (txt, len(w["errs"][c]), w["errs"][c][:4]))
    # the window closed mid-frame: the partial record's bytes must be the next frame's
    if partial is not None:
        det["trailing_partial"] = list(partial)
        nxt = None if w["k"] is None else pat(w["k"] + 1 + (lost if w["after"] else 0))
        pst, pd = partial
        if pst or (pd is not None and pd != nxt and not (brk and pd == 0)):
            p.append("a trailing partial record %s is not the sender's next frame (%s)"
                     % (partial, None if nxt is None else "%02X" % nxt))
    if not ks:
        return p, det
    k0, k1 = ks[0], ks[-1]
    span = k1 - k0 + 1
    det.update(span=span)
    if cfg.get("run_cycles"):                   # information: what a full window holds
        # 115200 at the board's 60 MHz = 521 (bench_progs.UartRx); (12-25) cfg uart_baud: 230400 = 260 (UartRx230)
        T = round(60e6 / float(cfg.get("uart_baud", 115200)))
        cap = int(cfg["run_cycles"]) / ((10 + int(cfg.get("uart_gap", gap_default))) * T)
        det["window_capacity_frames"] = round(cap)
    if not (badstop or brk):
        return p, det
    name = "framing error" if badstop else "break"
    faults = sorted(e[1] for e in w["ev"] if e[0] in ("badstop", "break") and e[1] is not None)
    det.update(fault="badstop" if badstop else "break", faults=len(faults),
               fault_at=[j - k0 for j in faults][:30], fault_expect=round(span / float(every), 2))
    if not faults:
        return p + ["the %s fault: no %s seen in %d frames (the sender's every %d -> about %.1f)"
                    % (det["fault"], name, span, every, span / float(every))], det
    gaps = sorted(set(b - a for a, b in zip(faults, faults[1:])))
    if any(g != every for g in gaps):
        p.append("the %s fault: %ss %s frames apart, want every %d (frames %s, relative)"
                 % (det["fault"], name, gaps, every, [j - k0 for j in faults][:12]))
    lo = k0 + (1 if brk else 0)
    missing = [j for j in range(lo, k1 + 1) if (j - faults[0]) % every == 0 and j not in faults]
    if missing:
        p.append("the %s fault: no %s at sender frame(s) %s (relative) on the %d-frame lattice"
                 % (det["fault"], name, [j - k0 for j in missing][:8], every))
    if abs(len(faults) - span / float(every)) > 1:
        p.append("the %s fault: %d %ss in %d frames, want %.1f +- 1"
                 % (det["fault"], len(faults), name, span, span / float(every)))
    return p, det


def uart_rx(pc, cfg):
    """fpga/sim/bench_progs.UartRx (test/uart_rx.py): two PC bytes a frame -- the data, then
    {stop, d7..d1} (the stop SHIFTIN shifts the data register right once). Pass: >= cfg["uart_min"]
    (default 8) frames and `_uart_judge`'s rule: the data the sender's pattern, consecutive; clean:
    every stop 1; the faults (cfg uart_badstop / uart_break: `bench.py run --fault badstop|break`)
    on the Pico's 50-frame lattice. A break is ONE record (00, 00): the 8 samples and the stop all
    inside the 60-bit low."""
    n = len(pc) // 2
    recs = [(pc[2 * i], 0, pc[2 * i + 1] >> 7, (pc[2 * i + 1] & 0x7F) == pc[2 * i] >> 1) for i in range(n)]
    partial = (0, pc[-1]) if len(pc) % 2 else None
    return _uart_judge(recs, partial, cfg, 20)


#: (12-25) UART receive at 230,400 (fpga/sim/bench_progs.UartRx230): its gap (the Pico's uart_sender gap=50)
UART230_BAUD, UART230_GAP = 230400, 50


def uart_rx230(pc, cfg):
    """(12-25) fpga/sim/bench_progs.UartRx230: uart_rx's rule unchanged (the data, every stop, the faults' lattice)
    at 230,400 baud -- the baud and the gap (cfg uart_baud / uart_gap) only size the window's capacity (info)"""
    c = dict(cfg)
    c.setdefault("uart_baud", UART230_BAUD)
    c.setdefault("uart_gap", UART230_GAP)
    return uart_rx(pc, c)


#: (12-25) THE PS/2 DEVICE'S STREAM (fpga/sim/bench_progs.Ps2Host; the Pico's fpga/bench/pico/ps2_device.py,
#: tb_bench_core PEER 30): test/run_ps2.py's FRAMES over and over, sequence frame PS2_BAD with a wrong
#: parity bit; the 'badstop' fault: sequence frame PS2_STOPBAD with stop 0 as well
PS2_SEQ = (0x1C, 0xF0, 0x1C, 0x5A, 0xAA)
PS2_BAD, PS2_STOPBAD = 3, 1
#: the Pico's frame period in board cycles (bench_progs.Ps2Host.PICO_FRAME_CYC: 64 x 20 us): what the window holds
PS2_PICO_FRAME_CYC = 76800


def ps2_bits(pc):
    """the chip's pairs -> (the DATA level at every CLK fall, in order; pairs whose b & 1F != a >> 3; a
    trailing odd byte). a = samples 1..8 in bits 0..7, b = samples 9..11 in bits 5..7 over a's top 5
    (test/run_ps2.frames: the RX register shifts right, LSB first)"""
    bits, cons = [], []
    for i in range(len(pc) // 2):
        a, b = pc[2 * i], pc[2 * i + 1]
        if (b & 0x1F) != (a >> 3):
            cons.append(i)
        bits += [(a >> j) & 1 for j in range(8)] + [(b >> j) & 1 for j in (5, 6, 7)]
    return bits, cons, len(pc) % 2


def ps2_rx(pc, cfg):
    """fpga/sim/bench_progs.Ps2Host (test/run_ps2.py's host program): the PC's bytes are the DATA level at
    every CLK fall (ps2_bits), 11 a pair -- but the window opens at any phase of the device's stream and the
    program counts falls, not frames, so the stream is RE-SLICED: every offset 0..10 and sequence phase
    0..len(seq)-1 is tried and the one whose frames' data are the device's sequence, consecutive, is kept
    (exactly one may match them all; the leading `offset` bits are the cut frame's tail). Pass: that slice
    exists; >= ps2_min frames (default 8; with cfg run_cycles -- the bench's config -- 90 % of the Pico's
    frames in the window); every frame start 0 and stop 1 (cfg ps2_badstop -- `bench.py run --fault
    badstop` -- the PS2_STOPBAD frames stop 0, and at least one seen); odd parity right on every frame but
    the ps2_bad ones (default PS2_BAD; -1: none) and WRONG on every one of those, at least one seen (the
    check is live: run_ps2's corrupted frame); every pair one RX register (b & 1F == a >> 3)."""
    seq = tuple(cfg.get("ps2_seq") or PS2_SEQ)
    L = len(seq)
    bad = int(cfg.get("ps2_bad", PS2_BAD))
    badstop = bool(cfg.get("ps2_badstop"))
    bits, cons, odd = ps2_bits(pc)
    det = dict(pairs=len(pc) // 2, bits=len(bits), trailing_byte=bool(odd))
    if cfg.get("ps2_min") is not None:
        need = int(cfg["ps2_min"])
    elif cfg.get("run_cycles"):
        cap = int(cfg["run_cycles"]) / float(PS2_PICO_FRAME_CYC)
        det["window_capacity_frames"] = round(cap)
        need = int(0.9 * cap)
    else:
        need = 8
    p = []
    best, full = None, []
    for o in range(11):
        frs = [bits[o + 11 * k:o + 11 * k + 11] for k in range((len(bits) - o) // 11)]
        if not frs:
            continue
        data = [sum(f[1 + i] << i for i in range(8)) for f in frs]
        for ph in range(L):
            m = sum(1 for k, d in enumerate(data) if d == seq[(ph + k) % L])
            if best is None or m > best[0]:
                best = (m, o, ph, frs, data)
            if m == len(frs):
                full.append((o, ph))
    if best is None:
        return ["no whole frame received (%d PC bytes)" % len(pc)], det
    m, o, ph, frs, data = best
    det.update(offset=o, phase=ph, frames=len(frs), first="%02X" % data[0])
    if len(full) > 1:
        p.append("the bit stream slices into the device's sequence %d ways %s: ambiguous" % (len(full), full[:4]))
    if len(frs) < need:
        p.append("%d whole frames, want >= %d" % (len(frs), need))
    errs = dict(data=[], start=[], stop=[], parity=[])
    nbad = nstop = 0
    for k, (f, d) in enumerate(zip(frs, data)):
        j = (ph + k) % L
        if d != seq[j]:
            errs["data"].append("frame %d: %02X, the device's %02X" % (k, d, seq[j]))
            continue
        if f[0] != 0:
            errs["start"].append("frame %d (%02X)" % (k, d))
        want_stop = 0 if (badstop and j == PS2_STOPBAD) else 1
        nstop += (badstop and j == PS2_STOPBAD)
        if f[10] != want_stop:
            errs["stop"].append("frame %d (%02X): stop %d, want %d" % (k, d, f[10], want_stop))
        par_ok = (bin(d).count("1") + f[9]) % 2 == 1
        nbad += (j == bad)
        if par_ok == (j == bad):
            errs["parity"].append("frame %d (%02X): parity %s, the device sent it %s"
                                  % (k, d, "right" if par_ok else "wrong", "wrong" if j == bad else "right"))
    for c, txt in (("data", "the data break the device's sequence"), ("start", "start bit 1"),
                   ("stop", "stop bits"), ("parity", "parity")):
        if errs[c]:
            p.append("%s: %d frame(s), %s" % (txt, len(errs[c]), errs[c][:4]))
    if bad >= 0 and not nbad:
        p.append("no frame with the device's wrong parity (sequence frame %d) seen: the parity check is not shown live" % bad)
    if badstop and not nstop:
        p.append("the badstop fault: no frame with stop 0 (sequence frame %d) seen" % PS2_STOPBAD)
    if cons:
        p.append("%d pair(s) whose second byte is not the first's RX register (b & 1F != a >> 3): %s" % (len(cons), cons[:4]))
    det.update(parity_errors_seen=nbad, stop0_seen=nstop)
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


def can_stuff(bits):
    """CAN bit stuffing (ISO 11898-1): after 5 equal bits, one of the opposite level"""
    out, run, last = [], 0, None
    for b in bits:
        out.append(b)
        run = run + 1 if b == last else 1
        last = b
        if run == 5:
            out.append(1 - b)
            last, run = 1 - b, 1
    return out


def can_chip_destuff(wire, n):
    """THE CHIP'S CAN-MODE DESTUFFER (src/pe_engine.v CAN mode: at the SOF `can_prev` = 1, `can_run`
    = 0; after 5 equal bits the next sample is the STUFF SLOT -- dropped whatever its level (a level
    equal to the run sets STUFF_ERR, which the bench program does not read) and it starts the next
    run): the first n data bits it shifts in from `wire` (SOF first)"""
    prev, run, out = 1, 0, []
    for b in wire:
        if len(out) == n:
            break
        if run == 5:
            run, prev = 1, b
            continue
        run = run + 1 if b == prev else 1
        prev = b
        out.append(b)
    return out


#: fpga/bench/pico/can_frames.py's modes, as `bench.py run --fault` names them (config can_frames)
CAN_PICO_FAULTS = ("badcrc", "stuff", "fast", "slow")


def can_pico_fault_bits(mode, can_id=CAN_ID, data=CAN_DATA):
    """the destuffed bits SOF..CRC the chip records for can_frames.py's CORRUPTED frame (its
    frame(mode), lines 53-68): 'badcrc' = destuffed bit 25 (a data bit) flipped after the CRC was
    computed, then stuffed; 'stuff' = the stuffed frame with 6 copies of wire bit 13 inserted at 14 (a
    stuff error), read through the chip's destuffer"""
    b = can_frame_bits(can_id, data)
    if mode == "badcrc":
        b = b[:25] + [1 - b[25]] + b[26:]
        return b
    if mode == "stuff":
        w = can_stuff(b)
        w = w[:14] + [w[13]] * 6 + w[14:]
        return can_chip_destuff(w + [1] * 13, len(b))
    raise ValueError("no corrupted frame for mode %r" % mode)


def can_pack(bits):
    """the chip's pushes of a frame's bits (LSB first, 8 a push; the last push's r bits in its top
    r bits, its low bits 0 here -- on the chip they are the register's leftovers)"""
    nb = len(bits)
    r = nb % 8 or 8
    out = [0] * ((nb + 7) // 8)
    for k, b in enumerate(bits):
        out[k // 8] |= b << ((k % 8) if k < nb - r else (8 - r) + (k - (nb - r)))
    return bytes(out)


def can_rx(pc, cfg):
    """fpga/sim/bench_progs.CanAck: the PC gets each received frame's destuffed bits SOF..CRC,
    LSB-first, 7 bytes a frame (50 bits; the 7th push carries 2 bits, in its top two). Per 7-byte
    group: the bits; its CRC15 recomputed here (ISO 11898-1: x^15+x^14+x^10+x^8+x^7+x^4+x^3+1, init
    0, over SOF..data) == the frame's; the ID / DLC / data == the bench frame (123h, A5 5A).
    The first group is dropped when it is neither a good frame nor the fault's and more follow (the
    window opened mid-frame: the ARM took a data edge for the SOF); a trailing partial group (the
    window closed mid-frame) must be the first bytes of an expected frame.
    CLEAN (config can_ack: the dongle in NORMAL mode sends the frame; config can_frames with no
    --fault, or --fault fast / slow: the Pico's can_frames.py at 0 / +1.5 / -1.5 % bit rate):
    >= cfg["can_good"] (default 1) good frames, none bad.
    THE PICO'S CORRUPTED FRAMES (config can_frames, --fault badcrc / stuff: can_fault = the mode):
    >= cfg["can_good"] (default 1) frames, EVERY one exactly the corrupted frame the chip must
    record (`can_pico_fault_bits`: CRC BAD), none good. That the chip did NOT ACK them is the
    Pico's own report (CAN-FRAMES ... 0/n ACKed), recorded beside this verdict.
    cfg can_fault = True (the simulation's CAN_ARMS): bad frames allowed beside can_good good ones.
    (Whether the DONGLE saw our ACK is the dongle's own report on the PC -- its TX-OK / no
    ACK-error counters -- recorded beside this verdict.)"""
    cid, cdata = cfg.get("can_id", CAN_ID), tuple(cfg.get("can_data", CAN_DATA))
    want = can_frame_bits(cid, cdata)
    mode = cfg.get("can_fault")
    if isinstance(mode, str) and mode not in CAN_PICO_FAULTS:
        return ["unknown can_fault %r (can_frames.py's modes: %s)" % (mode, CAN_PICO_FAULTS)], {}
    corrupt = mode in ("badcrc", "stuff")
    fbits = can_pico_fault_bits(mode, cid, cdata) if corrupt else None
    nb = len(want)
    per = (nb + 7) // 8
    groups = [pc[i:i + per] for i in range(0, len(pc) - per + 1, per)]
    r = nb % 8 or 8                      # the last push's bit count (50 = 6 x 8 + 2)
    # an n-bit LSB-first push shifts in at bit 7: its n bits sit in bits 8-n .. 7 (the low bits
    # are the register's leftovers -- 12-11 sim: the 2-bit tail read 3A, its top bits 00)
    pos = lambda k: (k % 8) if k < nb - r else (8 - r) + (k - (nb - r))

    def kind(g):
        bits = [(g[k // 8] >> pos(k)) & 1 for k in range(nb)]
        crc_ok = can_crc15(bits[:-15]) == sum(b << (14 - k) for k, b in enumerate(bits[-15:]))
        if bits == want and crc_ok:
            return "good", crc_ok
        if fbits is not None and bits == fbits:
            return "fault", crc_ok
        return "bad", crc_ok
    ks = [kind(g) for g in groups]
    skip = 1 if len(ks) > 1 and ks[0][0] == "bad" else 0
    good = sum(1 for k, _c in ks[skip:] if k == "good")
    flt = sum(1 for k, _c in ks[skip:] if k == "fault")
    bad = [(g.hex(" ").upper(), "CRC ok" if c else "CRC BAD") for g, (k, c) in zip(groups[skip:], ks[skip:])
           if k == "bad"]
    p = []
    need = int(cfg.get("can_good", 1))
    if corrupt:
        if flt < need:
            p.append("the %s fault: %d corrupted frame(s) as the Pico sends them, want >= %d" % (mode, flt, need))
        if good:
            p.append("the %s fault: %d GOOD frame(s) on the bus (can_frames.py sends only corrupted "
                     "ones; is the dongle in LISTEN-ONLY?)" % (mode, good))
        if bad:
            p.append("the %s fault: %d frame(s) neither good nor the corrupted one: %s" % (mode, len(bad), bad[:2]))
    else:
        if good < need:
            p.append("%d good frames, want >= %s" % (good, need))
        if bad and mode is not True:
            p.append("%d frame(s) differ from the bench frame: %s" % (len(bad), bad[:2]))
    tail = pc[len(groups) * per:]
    if tail:
        heads = [can_pack(want)] + ([can_pack(fbits)] if fbits else [])
        if not any(h[:len(tail)] == tail for h in heads):     # whole pushes only: exact bytes
            p.append("%d trailing PC bytes %s: not the first bytes of a frame"
                     % (len(tail), tail.hex(" ").upper()))
    return p, dict(frames=len(groups), good=good, bad=len(bad), corrupted=flt if corrupt else None,
                   skipped_first=bool(skip), trailing=len(tail) or None,
                   fault=mode if isinstance(mode, str) else None)


def uart_rec(pc, cfg):
    """fpga/sim/bench_progs.UartRec (the RECOVERED receive, 8N1): THREE PC bytes a frame -- the
    start sample (a 1-bit push: bit 7), the data byte, the stop sample (bit 7). Pass: >= uart_min
    frames and `_uart_judge`'s rule: every start 0; the data the sender's pattern (37 k + 5),
    consecutive; clean: every stop 1; the faults (cfg uart_badstop / uart_break: `bench.py run
    --fault badstop|break`) on the Pico's 50-frame lattice. A break is ONE record (start 0, data 00,
    stop 0). The simulation's PEER 16 break REPLACES two frames: its arm passes uart_break_lost=2."""
    n = len(pc) // 3
    recs = [(pc[3 * i + 1], pc[3 * i] >> 7, pc[3 * i + 2] >> 7, True) for i in range(n)]
    tail = pc[3 * n:]
    partial = (tail[0] >> 7, tail[1] if len(tail) > 1 else None) if tail else None
    return _uart_judge(recs, partial, cfg, 30)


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


def spi_target_miso(pc, cfg):
    """(12-20) fpga/sim/bench_progs.SpiTarget1M (MISO only, 1 MHz): the chip captures nothing -- the PC
    gets no bytes. The MISO side is the master's report and the capture's (capture_judge.j_spitgt)."""
    return ([] if not pc else ["%d PC bytes from a MISO-only target" % len(pc)]), dict(pc_bytes=len(pc))


#: (12-23) b3b: the Pico's UART frames (fpga/bench/pico/b3b_peer.py, bench_progs.B3bBench.uart_rx_bytes)
B3B_U_N = 64


def b3b_uart_byte(k):
    return 0x20 + (37 * k + 5) % 95


def b3b_rx(pc, cfg):
    """(12-23) fpga/sim/bench_progs.B3bBench: the PC stream carries FOUR lanes' RX payloads, UNTAGGED (the
    glue sends the bytes raw), told apart by value:
      FF          lane 1's in-byte (its MISO unrouted reads 1) and lane 2's ACK-slot byte (NACK: 1s)
      00-1F, 7F   lane 2's first ACK-slot bytes (its RX register filling with 1s: 01 07 1F 7F, simulated)
      20-7E       lane 4's data (the Pico's bytes are printable: b3b_uart_byte)
      80-BF       lane 4's second push {stop, d7..d1}: 80 | data >> 1
    Pass: lane 4's data an IN-ORDER run of the Pico's B3B_U_N bytes, every second push one of theirs.
    ⭐ NATHAN'S RULING (12-23): a MISSING lane-4 payload (a frame's data or its second byte) PASSES only if
    the chip flagged an RX drop -- status bit 6 (RX-drop: a payload landed inside another's 50-cycle slot
    and the one-deep register refused it) in cfg["_status"], the run's readback (bench.py sets it); any
    missing payload with bit 6 clear (or no status) FAILS. The drop count is recorded either way."""
    n_want = int(cfg.get("b3b_u_n", B3B_U_N))
    want = [b3b_uart_byte(k) for k in range(n_want)]
    seconds = {0x80 | (w >> 1) for w in want}
    ff = low = other = bad = 0
    data, paired, lone2, pend = [], 0, 0, None
    for b in pc:
        if b == 0xFF:
            ff += 1
        elif b < 0x20 or b == 0x7F:
            low += 1
        elif b <= 0x7E:
            pend = b
            data.append(b)
        elif 0x80 <= b <= 0xBF:
            if pend is not None and b == (0x80 | (pend >> 1)):
                paired += 1
            elif b in seconds:
                lone2 += 1                       # a second push whose data byte was dropped
            else:
                bad += 1
            pend = None
        else:
            other += 1
    it = iter(want)
    sub = all(any(w == b for w in it) for b in data)   # an in-order subsequence of the Pico's bytes
    miss_data = n_want - len(data)
    miss_second = len(data) - paired
    st = cfg.get("_status")
    flagged = st is not None and bool(int(st) & 0x40)
    det = dict(pc_bytes=len(pc), ff=ff, i2c_fill=low, uart_frames=len(data), paired=paired,
               rx_missing=miss_data + miss_second, missing_data=miss_data, missing_second=miss_second,
               lone_second=lone2, bad_second=bad, other=other, status=st, rx_drop_flag=flagged)
    p = []
    if not data:
        p.append("no UART-rx frame in the PC's bytes")
    elif not sub:
        p.append("the UART-rx bytes are not the Pico's, in order: %s" % bytes(data[:12]))
    if bad or other:
        p.append("%d second push(es) of no Pico byte, %d byte(s) of no lane" % (bad, other))
    if (miss_data + miss_second) and not flagged:
        p.append("%d lane-4 payload(s) missing (%d data, %d second) and the chip's RX-drop flag (status bit 6) "
                 "is %s: unexplained loss" % (miss_data + miss_second, miss_data, miss_second,
                                                "clear" if st is not None else "unknown"))
    return p, det

#: (12-25) B31 SWD (fpga/sim/bench_progs.SwdDpidr; the Pico's fpga/bench/pico/swd_target.py): the emulated
#: single-drop SW-DP's DPIDR (= test/run_swd.py DPIDR, tb_t0 PEER 1's default), the `wrongid` fault's (the
#: RP2040's own SW-DP DPIDR), the samples a read (run_swd.NREAD) and the reads a run (bench_progs NREADS)
SWD_DPIDR, SWD_WRONG_DPIDR, SWD_NSAMP, SWD_READS = 0x2BA01477, 0x0BC12477, 40, 8
#: (12-25) B32 JTAG (bench_progs.JtagIdcode; fpga/bench/pico/jtag_tap.py): the TAP's IDCODE (= run_jtag IDCODE),
#: what BYPASS reads (0, then TDI's 1s), the `wrongid` fault's, the reads a run
JTAG_IDCODE, JTAG_BYPASS_READ, JTAG_WRONG_IDCODE, JTAG_READS = 0x4BA00477, 0xFFFFFFFE, 0x6BA00477, 8


def swd_reads(pc, nsamp=SWD_NSAMP):
    """the chip's SWD samples (each PC byte LSB first: run_swd.samples) -> [40-sample reads]"""
    s = [(b >> i) & 1 for b in pc for i in range(8)]
    return [s[i:i + nsamp] for i in range(0, len(s) - nsamp + 1, nsamp)]


def swd_dpidr(pc, cfg):
    """(12-25) fpga/sim/bench_progs.SwdDpidr: the PC gets 5 bytes a read = the chip's 40 SWDIO samples after the
    request A5h (DP read of DPIDR), LSB first: [0] the turnaround (released: 1), [1..3] ACK (OK = 1, 0, 0 on the
    wire), [4..35] the 32 data bits LSB first, [36] the parity bit, [37..39] released (1). Pass: exactly
    cfg["swd_reads"] (8) reads, each trn 1, ACK OK, data == SWD_DPIDR, parity == the data's, released after.
    FAULTS (`bench.py run --fault`; the Pico's swd_target.py mode of the same name):
      swd_badpar   every read ACK OK, data SWD_DPIDR, the parity bit WRONG (the chip passes the bit through)
      swd_wrongid  every read ACK OK, data SWD_WRONG_DPIDR, parity right
      swd_silent   (`jtagmode`: the target never left JTAG mode) every read all 40 samples 1 (ACK 111: no
                   target drove the line; AB21's pull-up)"""
    n = int(cfg.get("swd_reads", SWD_READS))
    badpar, wrongid, silent = bool(cfg.get("swd_badpar")), bool(cfg.get("swd_wrongid")), bool(cfg.get("swd_silent"))
    want = SWD_WRONG_DPIDR if wrongid else SWD_DPIDR
    reads = swd_reads(pc)
    p, det = [], dict(reads=len(reads), want_reads=n, fault=("badpar" if badpar else "wrongid" if wrongid else
                                                             "jtagmode" if silent else None))
    if len(reads) != n or len(pc) != 5 * n:
        p.append("%d PC bytes = %d whole reads, want %d bytes = %d reads" % (len(pc), len(reads), 5 * n, n))
    vals = []
    for k, r in enumerate(reads):
        ack, data, par = r[1:4], sum(b << i for i, b in enumerate(r[4:36])), r[36]
        vals.append("%s/%08X/%d" % ("".join(map(str, ack)), data, par))
        if silent:
            if r != [1] * len(r):
                p.append("read %d: ACK %s data 0x%08X: the jtagmode fault wants no target (all 40 samples 1)"
                         % (k, "".join(map(str, ack)), data))
            continue
        if r[0] != 1:
            p.append("read %d: turnaround sample %d, want released (1)" % (k, r[0]))
        if ack != [1, 0, 0]:
            p.append("read %d: ACK %s, want OK (100 on the wire)%s" % (k, "".join(map(str, ack)),
                                                                     " -- no target (111)" if ack == [1, 1, 1] else ""))
            continue
        if data != want:
            p.append("read %d: DPIDR 0x%08X, want 0x%08X" % (k, data, want))
        good = par == bin(data).count("1") % 2
        if good == badpar:
            p.append("read %d: parity bit %d %s the data's parity%s" % (k, par, "matches" if good else "does not match",
                                                                       " (the badpar fault wants it wrong)" if badpar else ""))
        if r[37:] != [1] * (len(r) - 37):
            p.append("read %d: SWDIO not released after the parity bit (%s)" % (k, r[37:]))
    det["reads_ack_data_par"] = vals[:n]
    return p, det


def jtag_ids(pc):
    """the chip's IDCODE reads, 5 PC bytes each (run_jtag.ids): three bytes, a 7-bit push (the RX register
    shifts right: 7 samples in bits 7..1), a 1-bit push (bit 7)"""
    return [pc[i] | pc[i + 1] << 8 | pc[i + 2] << 16 | (pc[i + 3] >> 1) << 24 | (pc[i + 4] >> 7) << 31
            for i in range(0, len(pc) - 4, 5)]


def jtag_idcode(pc, cfg):
    """(12-25) fpga/sim/bench_progs.JtagIdcode: the PC gets 5 bytes a read (jtag_ids). Pass: exactly
    cfg["jtag_reads"] (8) reads, each == JTAG_IDCODE, bit 0 = 1 (an IDCODE register, not BYPASS's 0).
    FAULTS (`bench.py run --fault`; the Pico's jtag_tap.py mode): jtag_bypass every read JTAG_BYPASS_READ (bit 0
    = 0); jtag_wrongid every read JTAG_WRONG_IDCODE."""
    n = int(cfg.get("jtag_reads", JTAG_READS))
    want = (JTAG_BYPASS_READ if cfg.get("jtag_bypass") else JTAG_WRONG_IDCODE if cfg.get("jtag_wrongid")
            else JTAG_IDCODE)
    ids = jtag_ids(pc)
    p = []
    if len(ids) != n or len(pc) != 5 * n:
        p.append("%d PC bytes = %d whole reads, want %d bytes = %d reads" % (len(pc), len(ids), 5 * n, n))
    for k, v in enumerate(ids):
        if v != want:
            p.append("read %d: 0x%08X, want 0x%08X%s" % (k, v, want, " (bit 0 is 0: BYPASS, not an IDCODE)"
                                                         if not v & 1 and want & 1 else ""))
    return p, dict(reads=len(ids), want_reads=n, want="0x%08X" % want, ids=["0x%08X" % v for v in ids[:n]])


JUDGES = {
    "swd_dpidr": swd_dpidr,
    "jtag_idcode": jtag_idcode,
    "uart_rec": uart_rec,
    "spi_target": spi_target,
    "spi_target_miso": spi_target_miso,
    "b3b_rx": b3b_rx,
    "ina233": ina233,
    "rs485": rs485,
    "can_rx": can_rx,
    "uart_rx": uart_rx,
    "uart_rx230": uart_rx230,
    "ps2_rx": ps2_rx,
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

    def nec_pc(units, samples=False):
        s = [1] * 40 + [1 - x for x in units for _ in range(1 if samples else 4)] + [1] * 60
        s += [1] * (-len(s) % 8)
        return bytes(sum(s[i + k] << k for k in range(8)) for i in range(0, len(s), 8))
    assert nec_rx(nec_pc(nec_units(0x00, 0x45)), {})[0] == []
    assert nec_rx(nec_pc(nec_units(0x00, 0x46)), {})[0], "a wrong command passed"
    assert nec_rx(nec_pc(nec_units(0x00, 0x45, ncmd=0xBB)), {})[0], "a bad complement passed"
    assert nec_rx(bytes([0xFF] * 40), {})[0], "silence passed"
    # NEC repeat codes, in SAMPLES (4 a unit): ir_remote.py repeat_words -- leader 342 carrier cycles
    # (64 samples), space 86 (2.26 ms: 16 samples) or, 'badrepeat', 129 (3.395 ms: 24 samples), the
    # 21-cycle mark (4 samples), then silence to the next element 108 ms on (~770 samples)
    def rep_s(space):
        return [1] * 64 + [0] * space + [1] * 4 + [0] * 300
    fr_s = [x for x in nec_units(0x00, 0x45) for _ in range(4)] + [0] * 300
    ok2, bad2 = fr_s + rep_s(16) + rep_s(16), fr_s + rep_s(24) + rep_s(24)
    p, d = nec_rx(nec_pc(ok2, samples=True), {})
    assert not p and d["repeats"] == 2 and d["good"] == 1, (p, d)
    fr = nec_decode([1 - x for x in rep_s(24)])
    assert [f["kind"] for f in fr] == ["badrepeat"] and "broken repeat" in fr[0]["why"], fr
    assert abs(fr[0]["space"] - NEC_BADREPEAT_SPACE) < NEC_BADREPEAT_TOL, fr
    p, d = nec_rx(nec_pc(bad2, samples=True), {})
    assert any("broken repeat" in x for x in p) and not any("bit 0" in x for x in p), (p, d)
    p, d = nec_rx(nec_pc(bad2, samples=True), dict(nec_badrepeat=True))
    assert not p and d["broken_repeats"] == 2 and d["good"] == 1, (p, d)
    p, d = nec_rx(nec_pc(rep_s(24) * 3, samples=True), dict(nec_badrepeat=True))
    assert not p and d["broken_repeats"] == 3, ("the window caught only repeats", p, d)
    assert nec_rx(nec_pc(ok2, samples=True), dict(nec_badrepeat=True))[0], "the fault with valid repeats passed"
    assert nec_rx(nec_pc(fr_s, samples=True), dict(nec_badrepeat=True))[0], "the fault with no repeat passed"
    assert nec_rx(nec_pc(fr_s + rep_s(24) + rep_s(16), samples=True), dict(nec_badrepeat=True))[0], \
        "the fault with one valid repeat passed"
    assert nec_rx(nec_pc(fr_s + rep_s(21), samples=True), dict(nec_badrepeat=True))[0], \
        "a broken repeat not the remote's (a 5.25-unit space) passed"
    badlead = [1] * 64 + [0] * 24 + [x for x in nec_units(0x00, 0x45)[24:] for _ in range(4)] + [0] * 300
    fr = nec_decode([1 - x for x in badlead])
    assert fr and fr[0]["kind"] == "badleader", fr
    assert nec_rx(nec_pc(fr_s + badlead, samples=True), {})[0], "a frame with a 6-unit leader space passed"
    # ---- UART receive (uart_rx: (data, {stop, d7..d1}); uart_rec: (start, data, stop)), the chip's
    # records of the Pico's uart_sender.py stream from sender frame k0 on
    def uart_recs(k0, n, mode="ok", rec=False, drop=(), flip=(), lost=0):
        """-> [(k, kind, bytes)] the chip's records. mode 'ok' / 'badstop' / 'break' (uart_sender.py:
        frame k faulted at k % 50 == 49; a break is INSERTED before it and is one record); drop:
        sender frames the chip lost; flip: sender frames whose stop is flipped; lost: frames a break
        replaces (the simulation's PEER 16: 2)"""
        out, reg, skip = [], 0, 0
        for k in range(k0, k0 + n):
            f = k % UART_FAULT_EVERY == UART_FAULT_EVERY - 1
            if mode == "break" and f:
                out.append((k, "break", bytes([reg >> 1, 0, 0]) if rec else b"\x00\x00"))
                reg, skip = 0, lost
            if skip:
                skip -= 1
                continue
            if k in drop:
                continue
            d = uart_pattern(k)
            stop = (0 if (mode == "badstop" and f) else 1) ^ (1 if k in flip else 0)
            # uart_rec: the 1-bit pushes sit in bit 7 over the shift register's leftovers
            out.append((k, "frame", bytes([reg >> 1, d, (stop << 7) | (d >> 1)]) if rec
                        else bytes([d, (stop << 7) | (d >> 1)])))
            reg = (stop << 7) | (d >> 1)
        return out
    pcb = lambda rs: b"".join(b for _k, _t, b in rs)
    good = pcb(uart_recs(3, 12))
    assert uart_rx(good, {})[0] == []
    assert uart_rx(pcb(uart_recs(3, 12, drop=(5,))), {})[0], "a lost byte passed"
    assert uart_rx(pcb(uart_recs(3, 12, flip=(7,))), {})[0], "a framing error passed"
    assert uart_rx(good, dict(uart_badstop=True))[0], "the fault with no framing error passed"
    # one problem line per class: a lost frame's line never says "framing" (capture_judge drops that
    # line when it judges the wire's records, and must still see the pattern break)
    p, _d = uart_rx(pcb(uart_recs(3, 12, drop=(5,), flip=(9,))), {})
    assert any("pattern" in x and "framing" not in x for x in p) and any("framing" in x for x in p), p
    rb = lambda x: bytes([x, 0x80 | (x >> 1)])
    msgs = b"".join(rb(RS485_MSG[k % 4]) for k in range(1, 13))
    assert rs485(msgs, {})[0] == [], rs485(msgs, {})
    assert rs485(b"".join(rb(RS485_MSG[k % 4]) for k in (1, 2, 3, 5, 6, 7, 8, 9, 10)), {})[0], "a lost byte passed"
    # the simulation's arms (tb_bench_core PEER 16: 24 frames from k = 0, +UARTBADSTOP=5; +UARTBREAK=6
    # REPLACES frames 6 and 7 by the break: run_bench_core's uartrec_break must pass uart_break_lost=2)
    assert uart_rx(pcb(uart_recs(0, 24, flip=(5,))), dict(uart_min=20, uart_badstop=True))[0] == []
    assert uart_rec(pcb(uart_recs(0, 24, rec=True, flip=(5,))), dict(uart_min=20, uart_badstop=True))[0] == []
    tb_brk = pcb(uart_recs(0, 6, rec=True)) + bytes(3) + pcb(uart_recs(8, 16, rec=True))
    assert uart_rec(tb_brk, dict(uart_min=20, uart_break=True, uart_break_lost=2))[0] == []
    assert uart_rec(tb_brk, dict(uart_min=20, uart_break=True))[0], "2 frames lost at a Pico break passed"
    # THE BENCH WINDOW: 279.6 ms of the Pico's stream at an arbitrary phase -- uartrx 1073 frames
    # (30 bits each): ~21 faults; uartrec 805 frames (40 bits): ~16; k0 = the sender's frame at the
    # window's start. Plus a mid-frame start (a garbage first record) and end (a partial record).
    for judge, rec, n, k0, garbage in ((uart_rx, False, 1073, 1037, b"\xF3\x79"),
                                       (uart_rec, True, 805, 2222, b"\x00\xF3\x80")):
        nm = judge.__name__
        cl = pcb(uart_recs(k0, n, rec=rec))
        p, d = judge(cl, {})
        assert not p and d["frames"] == n, (nm, p, d)
        part = bytes([uart_pattern(k0 + n)]) if not rec else bytes([0x00, uart_pattern(k0 + n)])
        p, d = judge(garbage + cl + part, {})
        assert not p and d["skipped_first"] and d["trailing_partial"], (nm, "mid-frame start / end", p, d)
        assert judge(cl + (b"\x5A" if not rec else b"\x00\x5A"), {})[0], (nm, "a wrong trailing byte passed")
        lat = [k for k in range(k0, k0 + n) if k % 50 == 49]
        mid = lat[len(lat) // 2]
        for mode in ("badstop", "break"):
            flag = dict(uart_badstop=True) if mode == "badstop" else dict(uart_break=True)
            other = dict(uart_break=True) if mode == "badstop" else dict(uart_badstop=True)
            rs = uart_recs(k0, n, mode, rec=rec)
            st = pcb(rs)
            p, d = judge(st, flag)
            assert not p and d["faults"] == len(lat) and d["frames"] == n, (nm, mode, p, d)
            assert abs(d["faults"] - n / 50.0) <= 1 and 15 <= d["faults"] <= 22, (nm, mode, d)  # clock-ok: n / 50 = one fault every 50th frame (uart_sender), a frame count, not a clock
            p, d = judge(garbage + st + part, flag)
            assert not p and d["skipped_first"], (nm, mode, "mid-frame start / end", p, d)
            assert judge(st, {})[0], (nm, mode, "the fault's stream passed as clean")
            assert judge(st, other)[0], (nm, mode, "passed as the other fault")
            assert judge(cl, flag)[0], (nm, mode, "a clean stream passed as the fault")
            # NEGATIVES: wrong spacing (one fault a frame late) and wrong count (the first and last
            # faults missing: 2 fewer than the lattice wants)
            if mode == "badstop":
                late = uart_recs(k0, n, mode, rec=rec, flip=(mid, mid + 1))
                miss = uart_recs(k0, n, mode, rec=rec, flip=(lat[0], lat[-1]))
            else:
                i = [j for j, (k, t, _b) in enumerate(rs) if t == "break" and k == mid][0]
                late = rs[:i] + [rs[i + 1], rs[i]] + rs[i + 2:]            # the break after frame mid
                miss = [r for r in rs if not (r[1] == "break" and r[0] in (lat[0], lat[-1]))]
            p, d = judge(pcb(late), flag)
            assert any("apart" in x for x in p), (nm, mode, "wrong spacing passed", p, d)
            p, d = judge(pcb(miss), flag)
            assert any("lattice" in x for x in p) and any("+- 1" in x for x in p), \
                (nm, mode, "wrong count passed", p, d)
        # a break followed by a lost frame: the pattern must continue across the fault
        p, d = judge(pcb(uart_recs(k0, n, "break", rec=rec, drop=(lat[3],))), dict(uart_break=True))
        assert any("after a break" in x for x in p), (nm, "a frame lost after a break passed", p, d)
        # the window opened inside a break (no break record before the first frame): still a pass
        rs = uart_recs(lat[2], n, "break", rec=rec)[1:]
        p, d = judge(pcb(rs), dict(uart_break=True))
        assert not p and d["faults"] == len([k for k in range(lat[2], lat[2] + n) if k % 50 == 49]) - 1, (nm, p, d)
    # ---- CAN: the bench frame, and can_frames.py's corrupted ones as the chip records them
    gf = can_pack(can_frame_bits())
    assert can_crc15(can_frame_bits()) == 0
    bc, sf = can_pack(can_pico_fault_bits("badcrc")), can_pack(can_pico_fault_bits("stuff"))
    assert can_crc15(can_pico_fault_bits("badcrc")) and can_crc15(can_pico_fault_bits("stuff")), "a fault frame's CRC checks"
    assert len({gf, bc, sf}) == 3
    assert can_rx(gf * 3, {})[0] == []
    p, d = can_rx(sf[:5][::-1] + bytes(2) + gf * 3 + gf[:4], {})
    assert not p and d["skipped_first"] and d["good"] == 3, ("mid-frame start / end", p, d)
    assert can_rx(gf * 3 + gf[:3][::-1], {})[0], "a trailing partial not a frame's start passed"
    assert can_rx(gf + bc + gf, {})[0], "a bad frame passed clean"
    assert can_rx(gf + bc + gf + gf, dict(can_fault=True, can_good=3))[0] == [], "the simulation's CAN_ARMS rule"
    for m, fb in (("badcrc", bc), ("stuff", sf)):
        p, d = can_rx(fb * 4, dict(can_fault=m))
        assert not p and d["corrupted"] == 4, (m, p, d)
        assert can_rx(fb * 3 + gf, dict(can_fault=m))[0], (m, "a good frame in a corrupted run passed")
        assert can_rx(b"", dict(can_fault=m))[0], (m, "no frame passed")
        assert can_rx(gf * 3, dict(can_fault=m))[0], (m, "good frames passed as the fault")
    assert can_rx(bc * 3, dict(can_fault="stuff"))[0], "badcrc frames passed as the stuff fault"
    for m in ("fast", "slow"):
        assert can_rx(gf * 3, dict(can_fault=m))[0] == [], m
        assert can_rx(gf + bc + gf, dict(can_fault=m))[0], (m, "a bad frame passed")
    assert can_rx(gf, dict(can_fault="nope"))[0], "an unknown CAN fault passed"
    assert spi_target_miso(b"", {})[0] == [], "a silent MISO-only target failed"
    assert spi_target_miso(b"\x30", {})[0], "PC bytes from a MISO-only target passed"
    # (12-23) b3b_rx, Nathan's ruling: a missing lane-4 payload passes only under the chip's RX-drop flag
    w = [b3b_uart_byte(k) for k in range(B3B_U_N)]
    full = b"".join(bytes([0xFF, b, 0x80 | (b >> 1)]) for b in w)
    p, d = b3b_rx(full, {"_status": 0x01})
    assert not p and d["rx_missing"] == 0, (p, d)
    cut = full[:3 * 10 + 1] + full[3 * 10 + 2:]          # frame 10's data byte dropped (its second arrives)
    p, d = b3b_rx(cut, {"_status": 0x41})
    assert not p and d["rx_missing"] == 1 and d["lone_second"] == 1, (p, d)
    p, d = b3b_rx(cut, {"_status": 0x01})                # MUST-FIRE: the same loss, bit 6 clear -> RED
    assert p and "unexplained" in p[-1], (p, d)
    p, d = b3b_rx(cut, {})                               # no status at all -> RED
    assert p, d
    cut2 = full[:3 * 20 + 2] + full[3 * 20 + 3:]         # frame 20's second byte dropped
    assert not b3b_rx(cut2, {"_status": 0x41})[0] and b3b_rx(cut2, {"_status": 0x01})[0]
    assert b3b_rx(full[::-1], {"_status": 0x41})[0]      # out of order: red even under the flag
    # (12-25) uart_rx230: uart_rx's rule; the window's capacity at 230,400 with gap 50: 60 x 260 cycles a frame
    # -> 1075 (uartrx's 30 x 521 -> 1073)
    p, d = uart_rx230(pcb(uart_recs(1037, 1075)), dict(run_cycles=(1 << 24) - 4096))
    assert not p and d["window_capacity_frames"] == 1075, (p, d)
    assert uart_rx(pcb(uart_recs(1037, 1073)), dict(run_cycles=(1 << 24) - 4096))[1]["window_capacity_frames"] == 1073
    assert uart_rx230(pcb(uart_recs(3, 12, flip=(7,))), {})[0], "a framing error passed at 230,400"
    # (12-25) ps2_rx: the device's stream (PS2_SEQ over and over, frame PS2_BAD's parity wrong) as the chip
    # samples it -- the DATA level at every CLK fall, from any bit of the stream -- packed in the chip's pairs
    def ps2_stream(nfr, k0=0, skip=0, bad=PS2_BAD, stopbad=-1, flip=None, drop=None):
        bits = []
        for k in range(k0, k0 + nfr):
            j = k % len(PS2_SEQ)
            d = PS2_SEQ[j]
            par = (bin(d).count("1") + 1) % 2 ^ (1 if j == bad else 0)
            bits += [0] + [(d >> i) & 1 for i in range(8)] + [par, 0 if j == stopbad else 1]
        bits = bits[skip:]
        if flip is not None:
            bits[flip] ^= 1
        if drop is not None:
            del bits[drop]
        out = bytearray()
        for i in range(0, len(bits) - 10, 11):
            f = bits[i:i + 11]
            a = sum(f[j] << j for j in range(8))
            out += bytes([a, (a >> 3) | (f[8] << 5) | (f[9] << 6) | (f[10] << 7)])
        return bytes(out)
    p, d = ps2_rx(ps2_stream(10), dict(ps2_min=10))
    assert not p and d["offset"] == 0 and d["parity_errors_seen"] == 2, (p, d)
    for k0, skip in ((2, 4), (3, 10), (1, 1), (4, 7)):        # the window opened mid-frame, any phase
        p, d = ps2_rx(ps2_stream(40, k0=k0, skip=skip), {})
        assert not p and d["offset"] == (11 - skip) % 11, (k0, skip, p, d)
    assert ps2_rx(ps2_stream(10, bad=-1), {})[0], "a device sending no bad parity passed (the check not live)"
    assert ps2_rx(ps2_stream(10, flip=3 * 11 + 4), {})[0], "a flipped data bit passed"
    assert ps2_rx(ps2_stream(10, drop=30), {})[0], "a lost CLK fall passed"
    assert ps2_rx(ps2_stream(10, stopbad=PS2_STOPBAD), {})[0], "a stop 0 passed in a clean run"
    assert ps2_rx(ps2_stream(10, stopbad=PS2_STOPBAD), dict(ps2_badstop=True))[0] == []
    assert ps2_rx(ps2_stream(10), dict(ps2_badstop=True))[0], "the badstop fault with no stop 0 passed"
    assert ps2_rx(ps2_stream(10)[:-1], {})[0] == [], "a trailing odd byte (the window closed mid-frame) failed"
    assert ps2_rx(ps2_stream(4), {})[0], "4 frames passed (min 8)"
    assert ps2_rx(ps2_stream(200), dict(run_cycles=(1 << 24) - 4096))[0] == []
    assert ps2_rx(ps2_stream(150), dict(run_cycles=(1 << 24) - 4096))[0], "150 of ~218 window frames passed"
    xs = bytearray(ps2_stream(10))
    xs[5] ^= 0x01                                        # pair 2's second byte: not the first's register
    assert any("RX register" in x for x in ps2_rx(bytes(xs), {})[0])
    # (12-25) SWD: a read's 40 samples (trn, ACK, data, parity, 3 released) packed LSB first; JTAG: 5 bytes a read
    def swd_pc(reads):
        s = []
        for ack, data, par in reads:
            s += [1] + ack + [(data >> i) & 1 for i in range(32)] + [par, 1, 1, 1]
        return bytes(sum(s[i + k] << k for k in range(8)) for i in range(0, len(s), 8))
    par = lambda v: bin(v).count("1") % 2
    ok8 = [([1, 0, 0], SWD_DPIDR, par(SWD_DPIDR))] * SWD_READS
    p, d = swd_dpidr(swd_pc(ok8), {})
    assert not p and d["reads"] == 8, (p, d)
    assert swd_dpidr(swd_pc(ok8[:7]), {})[0], "7 reads passed"
    assert any("parity" in x for x in swd_dpidr(swd_pc([([1, 0, 0], SWD_DPIDR, 1 - par(SWD_DPIDR))] * 8), {})[0])
    assert swd_dpidr(swd_pc([([1, 0, 0], SWD_DPIDR, 1 - par(SWD_DPIDR))] * 8), dict(swd_badpar=True))[0] == []
    assert swd_dpidr(swd_pc(ok8), dict(swd_badpar=True))[0], "badpar fault with good parity passed"
    wr8 = [([1, 0, 0], SWD_WRONG_DPIDR, par(SWD_WRONG_DPIDR))] * 8
    assert any("DPIDR" in x for x in swd_dpidr(swd_pc(wr8), {})[0]) and swd_dpidr(swd_pc(wr8), dict(swd_wrongid=True))[0] == []
    silent = bytes([0xFF] * 40)
    assert any("ACK" in x for x in swd_dpidr(silent, {})[0]), "no target (ACK 111) passed"
    assert swd_dpidr(silent, dict(swd_silent=True))[0] == [] and swd_dpidr(swd_pc(ok8), dict(swd_silent=True))[0]
    assert swd_dpidr(swd_pc([([0, 1, 0], SWD_DPIDR, par(SWD_DPIDR))] * 8), {})[0], "ACK WAIT passed"

    def jt_pc(vals):
        out = b""
        for v in vals:          # the RX register shifts right: 7 samples in bits 7..1 (bit 0 the last byte's bit 7)
            out += bytes([v & 0xFF, (v >> 8) & 0xFF, (v >> 16) & 0xFF, ((v >> 24) & 0x7F) << 1 | ((v >> 23) & 1),
                          ((v >> 31) & 1) << 7 | ((v >> 24) & 0x7F)])
        return out
    assert jtag_ids(jt_pc([JTAG_IDCODE, JTAG_WRONG_IDCODE, JTAG_BYPASS_READ])) == [JTAG_IDCODE, JTAG_WRONG_IDCODE,
                                                                                   JTAG_BYPASS_READ]
    assert jtag_idcode(jt_pc([JTAG_IDCODE] * 8), {})[0] == []
    assert any("BYPASS" in x for x in jtag_idcode(jt_pc([JTAG_BYPASS_READ] * 8), {})[0])
    assert jtag_idcode(jt_pc([JTAG_BYPASS_READ] * 8), dict(jtag_bypass=True))[0] == []
    assert jtag_idcode(jt_pc([JTAG_WRONG_IDCODE] * 8), dict(jtag_wrongid=True))[0] == []
    assert jtag_idcode(jt_pc([JTAG_IDCODE] * 8), dict(jtag_wrongid=True))[0], "wrongid fault with the IDCODE passed"
    assert jtag_idcode(jt_pc([JTAG_IDCODE] * 7), {})[0], "7 reads passed"
    print("PART-JUDGES selftest: ok")
    return 0


if __name__ == "__main__":
    import sys
    sys.exit(selftest())
