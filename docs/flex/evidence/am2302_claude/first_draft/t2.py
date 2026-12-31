# offline test of the decoder + image checks (no chip)
import sys, random
sys.argv = ["x"]
import chip, pe_isa as I
import importlib.util
spec = importlib.util.spec_from_file_location("m", "/work/main.py"); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
for s in m.STRATEGIES:
    print(s[1](**s[2])[0][:80].hex())
    img, per = s[1](**s[2])
    print(s[0], per, chip.check(img), len(img))

def wave(frame, go=30, rl=80, rh=80, low=50, h0=27, h1=70, jit=0):
    ev = [(1, go), (0, rl), (1, rh)]
    for b in frame:
        for i in range(7, -1, -1):
            ev.append((0, low + random.uniform(-jit, jit)))
            ev.append((1, (h1 if (b >> i) & 1 else h0) + random.uniform(-jit, jit)))
    ev.append((0, 50)); ev.append((1, 1e6))
    return ev
def sample(ev, period, n, phase=0.0, msb=False):
    t = phase; out = []
    edges = []; acc = 0
    for lv, d in ev:
        acc += d; edges.append((acc, lv))
    k = 0
    bits = []
    for i in range(n):
        tt = phase + i * period
        while edges[k][0] <= tt: k += 1
        bits.append(edges[k][1])
    data = bytearray()
    for i in range(0, n, 8):
        v = 0
        for j in range(8):
            v |= bits[i + j] << ((7 - j) if msb else j)
        data.append(v)
    return bytes(data)
random.seed(1)
bad = 0
for trial in range(3000):
    hum = random.randint(0, 1000); tmp = random.randint(0, 800) | (0x8000 if random.random() < .2 else 0)
    f = [hum >> 8, hum & 255, tmp >> 8, tmp & 255]; f.append(sum(f) & 255)
    if not any(f): continue
    ev = wave(f, go=random.uniform(15, 200), low=random.uniform(46, 58), h0=random.uniform(22, 30), h1=random.uniform(66, 76), jit=2)
    per = random.choice([5.0, 5.07])
    d = sample(ev, per, 1488, phase=random.uniform(0, 5), msb=random.random() < .5)
    got = m.decode(d, per)
    if got != bytes(f): bad += 1; print("BAD", bytes(f).hex(), got)
print("bad", bad)
