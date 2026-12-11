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


JUDGES = {
    "spiflash_jedec": spiflash_jedec,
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
    print("PART-JUDGES selftest: ok")
    return 0


if __name__ == "__main__":
    import sys
    sys.exit(selftest())
