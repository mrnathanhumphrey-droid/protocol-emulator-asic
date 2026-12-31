"""Read an ATtiny10's signature over TPI with the protocol emulator chip.

Everything the wires do is in the image: no pushes are needed.

  lane 0  RESET and TPICLK (push-pull, chip pins uo_out[2] and uo_out[1])
  lane 1  TPIDATA (chip pin uio[2], open drain on the board): frames from SHIFTI
          immediates, every TPI bit sent as two half-bits; replies are sampled
          raw (one sample per clock, just after the rising edge) and decoded here.
"""
import sys
import chip
import pe_isa as I

CLK, RST, DATA = I.UO1, I.UO2, 2          # chip pins
PINS = {2: ("PP", CLK), 3: ("OD", DATA), 4: ("PP", RST)}

T = 480            # one TPICLK period, cycles: 8 us, 125 kHz
H = T // 2         # half a period; also the SHIFTI bit time (two per TPI bit)
W = 40             # the wait of a LOOP word
OFFS = 40          # TPIDATA changes this long after TPICLK falls
IDLE_BITS = 32     # clocks with TPIDATA high after RESET falls (16 are needed)
WIN_BYTES = 22     # a reply window: 176 clocks (the default guard time is 128 + 2)
N_HI, HI_D, HI_W = 48, 1000, 255          # RESET high first: 48 * 1255 cycles = 1.0 ms
N_LO, LO_D, LO_W = 200, 1000, 200         # RESET low before the first clock: 4.0 ms
T_HI = N_HI * (HI_D + HI_W)
T_LO = N_LO * (LO_D + LO_W)

SKEY_KEY = [0xFF, 0x88, 0xD8, 0xCD, 0x45, 0xAB, 0x89, 0x12]
SIG_ADDR = 0x3FC0

# the session: ("tx", byte) one frame from us, ("rx", name) one reply window
SESSION = ([("tx", 0x8F), ("rx", "tpiir")]                   # SLDCS TPIIR -> 0x80
           + [("tx", 0xE0)] + [("tx", b) for b in SKEY_KEY]  # SKEY + key
           + [("tx", 0x80), ("rx", "tpisr")]                 # SLDCS TPISR -> NVMEN
           + [("tx", 0x68), ("tx", SIG_ADDR & 0xFF),         # SSTPR 0, low
              ("tx", 0x69), ("tx", SIG_ADDR >> 8)]           # SSTPR 1, high
           + [("tx", 0x24), ("rx", "sig0"),                  # SLD PR+
              ("tx", 0x24), ("rx", "sig1"),
              ("tx", 0x24), ("rx", "sig2")]
           + [("tx", 0xC0), ("tx", 0x00)])                   # SSTCS TPISR, 0: NVMEN off


def frame_words(byte):
    """one TPI frame (start, 8 data LSB first, even parity, 2 stop) as 3 SHIFTI words"""
    bits = [0] + [(byte >> i) & 1 for i in range(8)]
    bits += [bin(byte).count("1") & 1, 1, 1]
    half = [b for b in bits for _ in (0, 1)]
    out = []
    for k in range(0, 24, 8):
        v = sum(half[k + i] << i for i in range(8))
        out.append(I.act_shifti(v, DATA, H))
    return out


def data_lane(first):
    w = []
    # the same waits as lane 0, plus IDLE_BITS clocks, plus OFFS
    w += [I.act(I.OP_LEVEL, DATA, 1, HI_D), I.act_loop(N_HI, first, HI_W)]
    total = T_LO + IDLE_BITS * T + OFFS
    n, d, lw = 200, 1023, 0
    lw = total // n - d
    assert n * (d + lw) == total and 33 <= lw <= 255, (total, lw)
    w += [I.act(I.OP_LEVEL, DATA, 1, d), I.act_loop(n, first + 2, lw)]
    bits = IDLE_BITS
    for kind, v in SESSION:
        if kind == "tx":
            w += frame_words(v)
            bits += 12
        else:
            w.append(I.act(I.OP_LEVEL, DATA, 1, H))            # to the rising edge
            head = first + len(w)
            w += [I.act_shiftin_timed(DATA, T, 7),
                  I.act_shiftin_timed(DATA, T - W, 1),
                  I.act_loop(WIN_BYTES, head, W)]
            w.append(I.act(I.OP_LEVEL, DATA, 1, H + T))        # back to the falling edge
            bits += 8 * WIN_BYTES + 2
    w.append(I.act(I.OP_REARM, 0, 0, 500))                     # park
    return w, bits


DATA_BITS = data_lane(0)[1]
N_CLOCKS = DATA_BITS + 16                                      # idle clocks at the end


def clock_lane(first):
    w = [I.act(I.OP_LEVEL, RST, 1, HI_D), I.act_loop(N_HI, first, HI_W),
         I.act(I.OP_LEVEL, RST, 0, LO_D), I.act_loop(N_LO, first + 2, LO_W)]
    left = N_CLOCKS
    while left > 0:
        n = min(left, 255)
        head = first + len(w)
        w += [I.act(I.OP_LEVEL, CLK, 0, H), I.act(I.OP_LEVEL, CLK, 1, H - W),
              I.act_loop(n, head, W)]
        left -= n
    w += [I.act(I.OP_LEVEL, CLK, 1, 1000),
          I.act(I.OP_LEVEL, RST, 1, 1000),                     # leave: RESET released high
          I.act(I.OP_REARM, 0, 0, 500)]
    return w


def image():
    lanes = {0: (dict(pin=CLK, clkpin=15, mode=1, t=T, dsched=20, dtol=40), clock_lane),
             1: (dict(pin=DATA, clkpin=15, mode=1, t=T, dsched=30, dtol=60),
                 lambda first: data_lane(first)[0])}
    return chip.build(lanes)


RUN_CYCLES = T_HI + T_LO + N_CLOCKS * T + 6000


def frames_in(bits):
    """every frame in a stream of samples: (byte, ok)"""
    out, i = [], 0
    while i < len(bits):
        if bits[i]:
            i += 1
            continue
        f = bits[i:i + 12]
        if len(f) < 12:
            out.append((None, False))
            break
        byte = sum(b << k for k, b in enumerate(f[1:9]))
        ok = (sum(f[1:10]) & 1) == 0 and f[10] == 1 and f[11] == 1
        out.append((byte, ok))
        i += 12
    return out


def decode(data):
    """the reply frames of one run, or None; tries both bit orders of the chip's bytes"""
    n_rx = sum(1 for k, _ in SESSION if k == "rx")
    best = None
    for lsb in (True, False):
        bits = []
        for b in data:
            bits += [(b >> i) & 1 for i in (range(8) if lsb else range(7, -1, -1))]
        fr = frames_in(bits)
        print("  %s first: %s" % ("LSB" if lsb else "MSB",
                                  " ".join(("%02X" % b if b is not None else "??") + ("" if ok else "!")
                                           for b, ok in fr)))
        good = len(fr) == n_rx and all(ok for _, ok in fr)
        if good and fr[0][0] == 0x80:
            return [b for b, _ in fr]
        if good and best is None:
            best = [b for b, _ in fr]
    return best


def main():
    img = image()
    probs = chip.check(img)
    if probs:
        print("check:", probs)
    if "--build" in sys.argv:
        print("words: clock lane %d, data lane %d; clocks %d; run %d cycles"
              % (len(clock_lane(0)), len(data_lane(0)[0]), N_CLOCKS, RUN_CYCLES))
        return
    sig = None
    last = None
    for attempt in range(3):
        r = chip.run(img, PINS, cycles=RUN_CYCLES)
        print("attempt %d: %d bytes, status %s" % (attempt + 1, len(r.data), r.status))
        print("  raw:", r.data.hex())
        fr = decode(r.data)
        if fr is not None:
            names = [v for k, v in SESSION if k == "rx"]
            got = dict(zip(names, fr))
            print("  TPIIR %02X  TPISR %02X  signature %02X %02X %02X"
                  % (got["tpiir"], got["tpisr"], got["sig0"], got["sig1"], got["sig2"]))
            last = [got["sig0"], got["sig1"], got["sig2"]]
            if got["tpiir"] == 0x80 and last not in ([0xFF] * 3, [0x00] * 3):
                sig = last
                break
        chip.sleep(0.3)
    if sig is None:
        sig = last
    text = " ".join("%02X" % b for b in sig) if sig else ""
    print("signature:", text)
    chip.result(signature=text)


main()
