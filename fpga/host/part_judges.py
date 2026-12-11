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


JUDGES = {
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
    print("PART-JUDGES selftest: ok")
    return 0


if __name__ == "__main__":
    import sys
    sys.exit(selftest())
