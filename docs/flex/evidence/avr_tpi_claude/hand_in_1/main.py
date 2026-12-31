"""Read an ATtiny10's signature over TPI with the protocol emulator chip.

Everything the wires do is in the image: no pushes are needed.

  lane 0  RESET and TPICLK (push-pull, chip pins uo_out[2] and uo_out[1])
  lane 1  TPIDATA (chip pin uio[2], open drain on the board): frames from SHIFTI
          immediates, every TPI bit sent as two half-bits; replies are sampled
          raw (one sample per clock, 1 to 1.7 us after the rising edge) and decoded here.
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
WIN_BYTES = 24     # a reply window: 192 clocks (the default guard time is 128 + 2)
BRK_BITS = 13      # a BREAK: TPIDATA low for this many clocks (12 are needed)
RX_T = T - W // 8  # the sample spacing inside a byte: 8 * RX_T + W = 8 * T
RX_PRE = H + 60    # from the last stop bit's end to the first sample
RX_POST = 2 * T - RX_PRE
assert 8 * RX_T + W == 8 * T
N_HI, HI_D, HI_W = 255, 1000, 255         # RESET high first: 255 * 1255 cycles = 5.3 ms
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


def data_lane(first, breaks=False):
    w = []
    # the same waits as lane 0, plus IDLE_BITS clocks, plus OFFS
    w += [I.act(I.OP_LEVEL, DATA, 1, HI_D), I.act_loop(N_HI, first, HI_W)]
    total = T_LO + IDLE_BITS * T + OFFS
    n, d, lw = 200, 1023, 0
    lw = total // n - d
    assert n * (d + lw) == total and 33 <= lw <= 255, (total, lw)
    w += [I.act(I.OP_LEVEL, DATA, 1, d), I.act_loop(n, first + 2, lw)]
    bits = IDLE_BITS
    for _ in range(2 if breaks else 0):                        # only on a second try
        head = first + len(w)
        n = 6
        d = BRK_BITS * T // n - 33
        assert n * (d + 33) == BRK_BITS * T and d <= 1023
        w += [I.act(I.OP_LEVEL, DATA, 0, d), I.act_loop(n, head, 33),
              I.act(I.OP_LEVEL, DATA, 1, 3 * H), I.act(I.OP_LEVEL, DATA, 1, 3 * H)]
        bits += BRK_BITS + 3
    for kind, v in SESSION:
        if kind == "tx":
            w += frame_words(v)
            bits += 12
        else:
            # samples: one a clock, RX_PRE - OFFS .. - 7 * (T - RX_T) after the rising edge
            w.append(I.act(I.OP_LEVEL, DATA, 1, RX_PRE))
            head = first + len(w)
            w += [I.act_shiftin_timed(DATA, RX_T, 8),          # 8 samples -> one byte to the PC
                  I.act_loop(WIN_BYTES, head, W)]
            w.append(I.act(I.OP_LEVEL, DATA, 1, RX_POST))      # back to the falling edge
            bits += 8 * WIN_BYTES + 2
    w.append(I.act(I.OP_REARM, 0, 0, 500))                     # park
    return w, bits


def clock_lane(first, breaks=False):
    n_clocks = data_lane(0, breaks)[1] + 16                    # idle clocks at the end
    w = [I.act(I.OP_LEVEL, RST, 1, HI_D), I.act_loop(N_HI, first, HI_W),
         I.act(I.OP_LEVEL, RST, 0, LO_D), I.act_loop(N_LO, first + 2, LO_W)]
    left = n_clocks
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


def image(breaks=False):
    """-> the image and the length of its run in cycles"""
    lanes = {0: (dict(pin=CLK, clkpin=15, mode=1, t=T, dsched=20, dtol=40),
                 lambda first: clock_lane(first, breaks)),
             1: (dict(pin=DATA, clkpin=15, mode=1, t=T, dsched=30, dtol=60),
                 lambda first: data_lane(first, breaks)[0])}
    n_clocks = data_lane(0, breaks)[1] + 16
    return chip.build(lanes), T_HI + T_LO + n_clocks * T + 6000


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
    """-> [(byte, ok)] for the reply windows of one run, in order; (None, False) where there is no frame.
    The chip sends WIN_BYTES bytes for every window, the first sample in bit 0."""
    n_rx = sum(1 for k, _ in SESSION if k == "rx")
    bits = [(b >> i) & 1 for b in data for i in range(8)]
    if len(data) == n_rx * WIN_BYTES:
        out = []
        for k in range(n_rx):
            fr = frames_in(bits[k * 8 * WIN_BYTES:(k + 1) * 8 * WIN_BYTES])
            out.append(fr[0] if fr else (None, False))
        return out
    fr = frames_in(bits)                       # not the expected count: take the frames as they come
    return (fr + [(None, False)] * n_rx)[:n_rx]


def main():
    images = [image(False), image(True)]       # the second, with two BREAKs first, only for a retry
    if "--build" in sys.argv:
        for b in (False, True):
            print("breaks %s: check %s; words: clock lane %d, data lane %d; run %d cycles"
                  % (b, chip.check(images[b][0]), len(clock_lane(0, b)), len(data_lane(0, b)[0]),
                     images[b][1]))
        return
    names = [v for k, v in SESSION if k == "rx"]
    sig, last = None, None
    for attempt in range(7 if "--all" in sys.argv else 3):
        img, cycles = images[1 if (attempt > 0 or "--brk" in sys.argv) else 0]
        r = chip.run(img, PINS, cycles=cycles)
        print("attempt %d: %d bytes, status %s" % (attempt + 1, len(r.data), r.status))
        print("  raw:", r.data.hex())
        got = dict(zip(names, decode(r.data)))
        print("  " + "  ".join("%s %s%s" % (n, "--" if got[n][0] is None else "%02X" % got[n][0],
                                             "" if got[n][1] or got[n][0] is None else " (bad frame)") for n in names))
        s3 = [got[n] for n in ("sig0", "sig1", "sig2")]
        if all(b is not None for b, _ in s3):
            last = [b for b, _ in s3]
        good = (all(ok for _, ok in s3) and got["tpiir"] == (0x80, True)
                and last not in ([0xFF] * 3, [0x00] * 3))
        if good:
            sig = last
            if "--all" not in sys.argv:
                break
        else:
            chip.sleep(0.3)
    if sig is None:
        print("no good read; reporting the last one")
        sig = last
    text = " ".join("%02X" % b for b in sig) if sig else ""
    print("signature:", text)
    chip.result(signature=text)


main()
