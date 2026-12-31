"""decode the SD traffic in the simulator's wave files, the way a logic analyser would: lines sampled at CLK's rise"""
import sys, glob
sys.path.insert(0, "/pkg"); sys.path.insert(0, "/work")
import sdlib as S

def samples(fn):
    out, prev = [], None
    for l in open(fn):
        c, w, d, p = l.split(); c = int(c); w = int(w, 16)
        if prev is not None and not prev & 4 and w & 4:
            out.append((c, (prev >> 3) & 1, (prev >> 4) & 1))      # levels just before the rise
        prev = w
    return out

def tobytes(bits):
    return bytes(sum(b << (7 - j) for j, b in enumerate(bits[i:i + 8])) for i in range(0, len(bits) - 7, 8))

def decode(fn):
    s = samples(fn)
    print("==", fn, len(s), "clocks; periods", sorted(set(b[0] - a[0] for a, b in zip(s, s[1:])))[:5])
    i, last, lastend, n = 0, None, None, len(s)
    while i < n:
        if s[i][1]:
            i += 1; continue
        host = s[i + 1][1] if i + 1 < n else 0
        ln = 136 if (not host and last == 2) else 48
        if i + ln > n:
            print("  clock %d: CMD frame cut short" % i); break
        b = tobytes([x[1] for x in s[i:i + ln]])
        gap = None if lastend is None else i - lastend - 1
        if host:
            ok = (S.crc7(b[:5]) << 1 | 1) == b[5]
            print("  clock %5d: CMD%-2d %s crc %s, %s clocks after the last frame" % (i, b[0] & 63, b.hex(), "ok" if ok else "BAD", gap))
            last = b[0] & 63
        else:
            body = b[1:16] if ln == 136 else b[:5]
            ok = (S.crc7(body) << 1 | 1) == b[-1]
            print("  clock %5d:   resp %s crc %s, N_CR %s" % (i, b.hex(), "ok" if ok else "bad/none", gap))
        i += ln; lastend = i - 1
    i = 0
    while i < n:
        if s[i][2]:
            i += 1; continue
        if i + 4114 <= n and any(x[2] for x in s[i + 1:i + 40]):
            b = tobytes([x[2] for x in s[i + 1:i + 4113]])
            ok = S.crc16(b[:512]) == int.from_bytes(b[512:514], "big")
            print("  clock %5d: DAT0 block %s.. crc16 %s end bit %d; next 12 bits %s" % (i, b[:8].hex(), "ok" if ok else "BAD",
                  s[i + 4113][2], "".join(str(x[2]) for x in s[i + 4114:i + 4126])))
            i += 4114
        else:
            j = i
            while j < n and not s[j][2]:
                j += 1
            print("  clock %5d: DAT0 low for %d clocks (preceded by %s)" % (i, j - i, "".join(str(x[2]) for x in s[max(0, i - 5):i])))
            i = j

for fn in sorted(glob.glob("/work/wave/run*.txt"), key=lambda f: int(f.split("run")[1].split(".")[0])):
    decode(fn)
