"""Read the CID of an SDHC card and write and read back block 1000000, on the card's native 1-bit bus."""
import os
import sys
import time

sys.path.insert(0, "/pkg")
import chip
import pe_isa as I
import sdlib as S

BLOCK = 1000000
T = S.T
MAXCYC = 16_000_000
SIM = len(sys.argv) > 1                 # any argument: the simulator's short timeouts


def hx(b):
    return bytes(b).hex()


def init():
    """-> (cid 16 bytes, rca, ccs) or None"""
    img = chip.build(S.init_image())
    buf = b""
    need = None
    with chip.live(img, S.PINS) as c:
        t_end = time.monotonic() + 3.5                   # up to 3 s for the card to become ready
        n = 0
        while n < (8 if SIM else 30) or (not SIM and time.monotonic() < t_end):
            n += 1
            buf += c.read(need - len(buf) if need else (6 if len(buf) < 6 else 12 - (len(buf) - 6) % 12), 0.1)
            if need is None and len(buf) >= 18:
                k = 6
                while k + 12 <= len(buf) and buf[k + 6] != 0xFE:
                    k += 12
                if k + 12 <= len(buf):
                    need = k + 12 + 23
            if need is not None and len(buf) >= need:
                break
        r = c.close()
    print("init: %d bytes read, %d at close, flags %s" % (len(buf), len(r.data), r.status))
    for cand in (buf, r.data, buf + r.data):
        got = parse_init(cand)
        if got:
            return got
    print("init stream:", hx(buf), "| close:", hx(r.data))
    return None


def parse_init(buf):
    if len(buf) < 6 + 12 + 23:
        return None
    r7 = S.resp_bits(buf[0:6], 48)
    k = 6
    polls = 0
    while k + 12 <= len(buf) and buf[k + 6] != 0xFE:
        k += 12
        polls += 1
    if len(buf) < k + 12 + 23:
        return None
    r1 = S.resp_bits(buf[k:k + 6], 48)
    r3 = S.resp_bits(buf[k + 6:k + 12], 48)
    r2 = S.resp_bits(buf[k + 12:k + 29], 136)
    r6 = S.resp_bits(buf[k + 29:k + 35], 48)
    print("R7 %s  polls %d  R1(55) %s  R3 %s" % (hx(r7), polls + 1, hx(r1), hx(r3)))
    print("R2 %s  R6 %s" % (hx(r2), hx(r6)))
    cid = r2[1:17]
    if r2[0] != 0x3F or (S.crc7(cid[:15]) << 1 | 1) != cid[15]:
        print("CID: wrong CRC")
        return None
    if not S.r48_ok(r6) or r6[0] != 0x03:
        print("R6: wrong")
        return None
    return cid, (r6[1] << 8) | r6[2], bool(r3[1] & 0x40)


def command(cmds, cycles=None):
    """run commands with 48-bit responses; -> the list of responses (None where one is missing or wrong)"""
    img = chip.build(S.cmd_image(cmds))
    if cycles is None:
        cycles = (40 + 180 * len(cmds)) * T
    r = chip.run(img, S.PINS, cycles=cycles)
    out = []
    for i, (idx, arg, n) in enumerate(cmds):
        raw = r.data[6 * i:6 * i + 6]
        resp = S.resp_bits(raw, 48) if len(raw) == 6 else None
        if resp is not None and not (S.r48_ok(resp) and resp[0] == idx):
            print("CMD%d: bad response %s" % (idx, hx(resp)))
            resp = None
        out.append(resp)
    print("commands %s -> %s flags %s" % ([c[0] for c in cmds], [hx(x) if x else None for x in out], r.status))
    return out


def status(rca):
    """CMD13 -> the card status word, or None; waits out a busy card"""
    for cyc in (None, MAXCYC, MAXCYC):
        (r,) = command([(13, rca << 16, 6)], cyc)
        if r:
            st = int.from_bytes(r[1:5], "big")
            print("card status %08x: state %d%s" % (st, (st >> 9) & 15, "" if st & 0x100 else ", not ready for data"))
            return st
    return None


def write_block(arg, data):
    """-> True if the card accepted the block"""
    frame = bytes([0xFE]) + data + S.crc16(data).to_bytes(2, "big")
    assert len(frame) == S.WR_BYTES
    t0 = 120 + S.WR_START
    pushes = [(max(20 + 20 * k, t0 + 8 * T * k - 12 * T), 1, S.rev(b)) for k, b in enumerate(frame)]
    img = chip.build(S.write_image(arg))
    r = chip.run(img, S.PINS_WR, pushes=pushes, cycles=6_000_000)
    d = r.data
    print("write: %d bytes back: %s flags %s" % (len(d), hx(d), r.status))
    if len(d) < 8:
        return False
    r1 = S.resp_bits(d[0:6], 48)
    bits = [(b >> i) & 1 for b in d[6:8] for i in range(8)]
    tok = None
    if 0 in bits and bits.index(0) + 4 <= len(bits):
        z = bits.index(0)
        tok = bits[z + 1] << 2 | bits[z + 2] << 1 | bits[z + 3]
    print("CMD24 R1 %s, CRC status %s, busy %s" % (hx(r1), None if tok is None else format(tok, "03b"),
                                                   "ended" if len(d) >= 9 else "not ended in this run"))
    return tok == 0b010


def read_block(arg):
    """-> the 512 bytes, or None"""
    img = chip.build(S.read_image(arg))
    for cyc in (3_000_000, MAXCYC):
        r = chip.run(img, S.PINS, cycles=cyc)
        d = bytes(S.rev(b) for b in r.data)
        print("read: %d bytes, flags %s" % (len(d), r.status))
        if len(d) >= 514:
            data, crc = d[:512], int.from_bytes(d[512:514], "big")
            if S.crc16(data) == crc:
                return data
            print("read: wrong CRC16: %04x, computed %04x; first bytes %s" % (crc, S.crc16(data), hx(d[:16])))
        else:
            print("read: short:", hx(d[:32]))
    return None


def attempt(data):
    got = init()
    if not got:
        return None, None
    cid, rca, ccs = got
    print("CID %s RCA %04x %s" % (hx(cid), rca, "SDHC/SDXC" if ccs else "SDSC"))
    arg = BLOCK if ccs else BLOCK * 512
    r7, r13 = command([(7, rca << 16, 6), (13, rca << 16, 6)])
    if not r7:
        return cid, None
    ok = False
    for _ in range(3):
        ok = write_block(arg, data)
        st = status(rca)
        if ok and st is not None:
            break
        ok = False
    if not ok:
        return cid, None
    for _ in range(3):
        back = read_block(arg)
        status(rca)
        if back is not None:
            return cid, back
    return cid, None


def main():
    data = os.urandom(512)
    cid = back = None
    for n in range(1 if SIM else 3):
        try:
            c, back = attempt(data)
        except chip.ChipError as e:
            print("ChipError:", e)
            c, back = None, None
        cid = c or cid
        if cid and back is not None:
            break
        print("attempt %d failed" % (n + 1))
    print("cid", hx(cid or b""), "match", back == data)
    chip.result(cid=hx(cid or b""), written=hx(data), read_back=hx(back or b""))


main()
