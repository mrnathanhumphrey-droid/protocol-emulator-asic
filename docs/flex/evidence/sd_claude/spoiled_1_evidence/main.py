"""Wiring dry run for the SD card. Not a trial program. It only resets the card (CMD0), asks its interface condition (CMD8) and reads its
voltage register (CMD58). No block is read, written or erased.

Why SPI mode: with only those commands the card uses its DAT0 and DAT3 wires in SPI mode and never in native mode. In SPI mode one good
answer needs all four wires: CLK and CMD to ask, DAT3 low to select, DAT0 to answer. The card then stays in SPI mode until it loses power,
so it MUST be taken out of its slot and put back before the counted run (sd.pdf 7.2.1).

CMD, DAT0 and DAT3 are never driven high: open drain or input only. CLK is driven by us alone (the card never drives it)."""
import chip
import pe_isa as I

CLK, CMD, DAT0, DAT3, D = I.UO1, 3, 4, 5, 150          # chip pins (not uio7: the chip only drives that one while uio6 is low); 200 kHz
PINS = {2: ("PP", CLK), 3: ("OD", CMD), 4: ("IN", DAT0), 7: ("OD", DAT3)}


def crc7(b):
    c = 0
    for x in b:
        for k in range(7, -1, -1):
            c = (c << 1 & 127) ^ (9 if (c >> 6 ^ x >> k) & 1 else 0)
    return c


def cmd(i, a):
    b = bytes([64 | i]) + a.to_bytes(4, "big")
    return b + bytes([crc7(b) << 1 | 1])


def talk(steps):
    """steps: ("cs", level) | ("send", bytes) | ("read", pin, n) -> [the bytes of each read]"""
    w, push, t, cuts = [I.act(I.OP_LEVEL, CLK, 0, 1000), I.act(I.OP_LEVEL, CMD, 1, 1000)], [], 2000, []
    for s in steps:
        if s[0] == "cs":
            w.append(I.act(I.OP_LEVEL, DAT3, s[1], 600)); t += 600
        elif s[0] == "send":
            for x in s[1]:
                push.append((t - 1200, 0, x))
                w.append(I.act_shift_clocked(CMD, D)); t += 16 * D
        else:
            w += [I.act_shiftin_clocked(s[1], D)] * s[2]; t += 17 * D * s[2]
            cuts.append(s[2])
    w += [I.act(I.OP_LEVEL, DAT3, 1, 600), I.act(I.OP_REARM, 0, 0, 500)]
    r = chip.run(chip.build({0: (dict(pin=CMD, clkpin=CLK, mode=1, t=D, dsched=40, dtol=60, order=I.ORDER_MSB), w)}),
                 PINS, push, cycles=t + 5000)
    if r.status:
        print("chip flags:", r.status)
    out, d = [], r.data
    for n in cuts:
        out.append(d[:n]); d = d[n:]
    return out


def native():
    """CMD0, CMD8 with DAT3 high: does the card answer on its CMD wire?"""
    _, got = talk([("cs", 1), ("read", DAT0, 10), ("send", cmd(0, 0)), ("read", CMD, 2), ("send", cmd(8, 0x1AA)), ("read", CMD, 16)])[-2:]
    s = "".join(format(x, "08b") for x in got)
    k = s.find("0")
    r = int(s[k:k + 48], 2).to_bytes(6, "big") if k >= 0 and len(s) >= k + 48 else b""
    return r[:5] == bytes.fromhex("08000001aa") and r[5] == crc7(r[:5]) << 1 | 1, got


def r1(b, n):
    """an SPI answer: from the first 0 bit on, 1 + n bytes"""
    s = "".join(format(x, "08b") for x in b)
    k = s.find("0")
    m = 8 * (1 + n)
    return b"" if k < 0 or len(s) < k + m else int(s[k:k + m], 2).to_bytes(1 + n, "big")


nat, raw_n = native()
idle, a0, a8, a58 = talk([("cs", 1), ("read", DAT0, 10), ("cs", 0), ("send", cmd(0, 0)), ("read", DAT0, 10), ("send", cmd(8, 0x1AA)),
                          ("read", DAT0, 16), ("send", cmd(58, 0)), ("read", DAT0, 16)])
e0, e8, e58 = r1(a0, 0), r1(a8, 4), r1(a58, 4)
ocr = int.from_bytes(e58[1:], "big") if len(e58) == 5 else 0
ok = e0 == b"\1" and e8 == bytes.fromhex("01000001aa") and e58[:1] == b"\1" and ocr & 0x300000 == 0x300000
print("card on CMD (native):", "answered" if nat else "silent", "| on DAT0 (SPI): CMD0", e0.hex() or "-", "CMD8", e8.hex() or "-", "CMD58", e58.hex() or "-")
if ok:
    print("WIRING GOOD: the card answered over all four wires (CLK, CMD, DAT0, CD). Check pattern 1AA came back right, voltage register %08X" % ocr)
    print("NOW: take the card out of its slot, count to 5, put it back. The counted run cannot work until that is done.")
else:
    print("WIRING NOT PROVEN")
    seen = b"".join((idle, a0, a8, a58))
    if nat:
        again, _ = native()
        print("  CLK (row 28 LEFT) and CMD (row 27 LEFT) are connected: the card answered on CMD.")
        if again:
            print("  Look at CD to row 26 LEFT, printed CS: the card never noticed that wire go low.")
        else:
            print("  Look at DAT0 to row 29 LEFT, printed MISO: the card took the CS signal, but no good answer came back on this wire.")
    else:
        print("  No good answer on any wire. It can be any of: card not fully in its slot, J11 pin 2 to row 25 LEFT, J11 pin 1 to row 30 LEFT,")
        print("  CLK to row 28 LEFT, CMD to row 27 LEFT.")
        print("  If this dry run was already done since the card last went in: take the card out, count to 5, put it back, run again.")
        print("  (A card still in that mode answers only over CD and DAT0, so those two wires are suspects as well.)")
    if seen and not any(seen):
        print("  DAT0 read low all the time: the 3V3 pull-up on row 29 LEFT does not reach the board through that wire, or something holds it low.")
    print("  After fixing: take the card out of its slot, count to 5, put it back, then run this again.")
chip.result(ok=bool(ok), native=nat, ocr="%08x" % ocr)
