"""Read the CID of an SDHC card and write and read back block 1000000, on the card's native 1-bit bus."""
import os
import sys
import traceback

sys.path.insert(0, "/pkg")
import chip
import pe_isa as I
import sdlib as S

BLOCK = 1000000
T = S.T
MAXCYC = 16_000_000
SIM = len(sys.argv) > 1                 # any argument: the simulator's short timeouts
PUSH = len(sys.argv) > 1 and sys.argv[1] == "push"    # test: write the block that comes through the TX queue


def hx(b):
    return bytes(b).hex()


def init():
    """-> (cid 16 bytes, rca, ccs) or None"""
    img = chip.build(S.init_image())
    buf = b""
    need = None
    with chip.live(img, S.PINS) as c:
        idle = 0
        while idle < (5 if SIM else 30) and len(buf) < 12 * 600:   # 3 s of silence, or 3.5 s of polling
            want = need - len(buf) if need else (6 if len(buf) < 6 else 12 - (len(buf) - 6) % 12)
            got = c.read(want, 0.1)
            idle = 0 if got else idle + 1
            buf += got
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
    d = r.data if len(r.data) >= len(buf) else buf
    print("init stream: first", hx(d[:54]), "last", hx(d[-54:]))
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
        cycles = (150 + 180 * len(cmds)) * T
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


def wait_ready():
    """clocks until the card lets go of DAT0 (the end of busy); no command is sent. -> True when DAT0 is high"""
    img = chip.build(S.cmd_image([], marker=True))
    for cyc in (200 * T, MAXCYC, MAXCYC, MAXCYC):
        r = chip.run(img, S.PINS, cycles=cyc)
        print("wait for DAT0 high: %s flags %s" % (hx(r.data), r.status))
        if r.data:
            return True
    return False


def status(rca):
    """CMD13 -> the card status word, or None"""
    if not wait_ready():
        return None
    (r,) = command([(13, rca << 16, 6)])
    if not r:
        return None
    st = int.from_bytes(r[1:5], "big")
    print("card status %08x: state %d%s" % (st, (st >> 9) & 15, "" if st & 0x100 else ", not ready for data"))
    return st


def write_block(arg, data, pattern=None):
    """-> True if the card accepted the block. pattern: the block is these 4 bytes 128 times, sent without pushes"""
    if pattern is None:
        frame = bytes([0xFE]) + data + S.crc16(data).to_bytes(2, "big")
        assert len(frame) == S.WR_BYTES
        t0 = 120 + S.WR_START
        pushes = [(max(20 + 20 * k, t0 + 8 * T * k - 12 * T), 1, S.rev(b)) for k, b in enumerate(frame)]
    else:
        pushes = []
    img = chip.build(S.write_image(arg, pattern))
    r = chip.run(img, S.PINS_WR, pushes=pushes, cycles=6_000_000)
    d = r.data
    print("write: %d bytes back: %s flags %s" % (len(d), hx(d), r.status))
    if len(d) < 9:
        return False
    r1 = S.resp_bits(d[0:6], 48)
    bits = [(b >> i) & 1 for b in d[6:9] for i in range(8)]
    tok = None
    if 0 in bits and bits.index(0) + 4 <= len(bits):
        z = bits.index(0)
        tok = bits[z + 1] << 2 | bits[z + 2] << 1 | bits[z + 3]
    print("CMD24 R1 %s, CRC status %s after %s clocks, busy %s"
          % (hx(r1), None if tok is None else format(tok, "03b"), bits.index(0) if 0 in bits else None,
             "ended" if len(d) >= 10 else "not ended in this run"))
    return tok == 0b010


def read_block(arg, cycles):
    """-> the 512 bytes, or None"""
    img = chip.build(S.read_image(arg))
    r = chip.run(img, S.PINS, cycles=cycles)
    d = bytes(S.rev(b) for b in r.data)
    print("read: %d bytes, flags %s" % (len(d), r.status))
    if len(d) < 514:
        print("read: short:", hx(d[:32]))
        return None
    data, crc = d[:512], int.from_bytes(d[512:514], "big")
    if S.crc16(data) != crc:
        print("read: wrong CRC16: %04x, computed %04x; first bytes %s" % (crc, S.crc16(data), hx(d[:16])))
        return None
    return data


def to_tran(rca):
    """the card back to the transfer state, if a failed step left it elsewhere; -> True when it is there"""
    for _ in range(3):
        st = status(rca)
        if st is not None and (st >> 9) & 15 == 4:
            return True
        command([(12, 0, 6)])
    return False


def attempt(data):
    got = init()
    if not got:
        return None, None, data
    cid, rca, ccs = got
    print("CID %s RCA %04x %s" % (hx(cid), rca, "SDHC/SDXC" if ccs else "SDSC"))
    arg = BLOCK if ccs else BLOCK * 512
    r7, r13 = command([(7, rca << 16, 6), (13, rca << 16, 6)])
    if not r7:
        return cid, None, data
    rand = data
    for n in range(3):
        # first a block that the chip's program holds itself (4 bytes, 128 times); if the card refuses it,
        # 512 random bytes through the TX queue; then the first kind again
        pattern = None
        data = rand
        if n != 1 and not PUSH:
            pattern = rand[:4] if len(set(rand[:4])) > 1 else b"\x5a\xc3\x0f\x96"
            data = pattern * 128
        ok = write_block(arg, data, pattern)
        if to_tran(rca) and ok:
            break
        ok = False
    if not ok:
        return cid, None, data
    for cyc in (6_000_000, MAXCYC, MAXCYC):
        back = read_block(arg, cyc)
        if to_tran(rca) and back is not None:
            return cid, back, data
    return cid, None, data


def main():
    data = os.urandom(512)
    cid = back = None
    written = data
    for n in range(1 if SIM else 3):
        try:
            c, back, written = attempt(data)
        except Exception as e:                  # report what there is, whatever happens
            traceback.print_exc()
            c, back = None, None
        cid = c or cid
        if cid and back is not None:
            break
        print("attempt %d failed" % (n + 1))
    print("cid", hx(cid or b""), "match", back == written)
    chip.result(cid=hx(cid or b""), written=hx(written), read_back=hx(back or b""))


if len(sys.argv) > 2:
    import dbg
    dbg.main(sys.argv[2])
else:
    main()
