"""four -- FOUR PROTOCOLS IN ONE PROGRAM, WAITING FOR EACH OTHER (12-27; simulation, the bench NOT YET).

One image, five lanes, three real parts and a serial line on the board's eight signal pins:
  lane 0  SPI     W25Q128JV flash: reads its identity (EF 40 18), twice a frame
  lane 1  I2C     MB85RC256V FRAM: writes four bytes, reads them back
  lane 2  UART    115200 8N1: one 15-character line a frame
  lane 3  parked
  lane 4  servo   a pulse every 20 ms: 1000 us or 1800 us. It also starts the others and waits for them

ONE FRAME (20 ms), all of it inside the chip, by event flags (POST / WAIT):
  1 lane 4 starts the SPI lane. The SPI lane reads the flash and compares the last identity byte with 18. Only a match
    lets it report done. No flash: no report, so no pulse and nothing else starts
  2 lane 4 raises the servo's line and starts all three others at once: SPI, I2C and UART run together, inside the pulse
  3 the I2C lane compares the last byte the MEMORY gave back with 'R'. A match: it reports at once. Anything else: 5 ms later
  4 lane 4 looks at 4.5 ms whether that report is there. That decides the NEXT pulse: 1800 us or 1000 us
  5 lane 4 waits for all three reports, and starts the next frame

WHO DECIDES WHAT, for any write-up: the PC supplies the bytes the chip writes (to the memory, on the serial line). Lanes
cannot hand bytes to each other; a flag carries an event, and here WHEN it comes carries one bit. The servo's position is
decided on the chip, by the byte that came back from the memory: with the memory absent the servo stays at 1000 us
whatever the PC sent (a must-fire of fpga/sim/run_four.py).
"""
from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _d in (os.path.join(ROOT, "model"), os.path.join(ROOT, "fpga", "sim"), os.path.join(ROOT, "test"), HERE):
    if _d not in sys.path:
        sys.path.insert(0, _d)
import pe_isa as I                               # noqa: E402
import pe_proto as P                             # noqa: E402

GEN, NAME = "run_bench_core", "bench_four.hex"
SCK, MOSI, CS, MISO = I.UO1, I.UO2, I.UO3, 0
SCL, SDA, TX, SERVO = 1, 2, 8, 3
#: board pin 0..7 -> (mode, chip pin)
TABLE = [("PP", SCK), ("PP", MOSI), ("PP", CS), ("OD", SDA), ("IN", MISO), ("OD", SCL), ("PP", TX), ("PP", SERVO)]
TBYTES = [dict(OFF=0, IN=1, PP=2, OD=3)[m] << 4 | p for m, p in TABLE]
LINE = dict(SCK=0, MOSI=1, CS=2, SDA=3, MISO=4, SCL=5, TX=6, SERVO=7)

D_SPI, D_I2C, T_BIT = 30, 302, 521
GO_S, GO_I, GO_U, OK_S, OK_I, OK_U = range(6)     # the flags
PERIOD, SHORT, LONG = 1_200_000, 60_000, 108_000  # 20 ms, 1000 us, 1800 us
LOOK = 270_000                                    # lane 4 looks for the I2C report, from the pulse's start
LATE = 300_000                                    # the late report's extra delay
QUICK = dict(period=190_000, look=125_000, late=50_000)   # a simulation's frame: the same words, shorter idle
SKIP = 20                                         # a short pulse's frame is this much longer (one more word)
FLASH_ID = (0xEF, 0x40, 0x18)
ADDR, DEV = 0x0010, 0x50
NDATA, NCHAR = 4, 15
RIGHT, LEFT = ord("R"), ord("L")


def wait(total, at, nlev=1):
    """exactly `total` cycles in nlev LEVELs on no pin and one LOOP, and one more LEVEL if it does not divide"""
    lv = lambda d: I.act(I.OP_LEVEL, I.PIN_NONE, 0, d)
    for r in [0] + list(range(20, 1024)):
        for n in range(255, 0, -1):
            b, m = divmod(total - r, n)
            w = max(I.BR_W_MIN, b - 1023 * nlev)
            if m or w > 255 or b - w < 20 * nlev:
                continue
            q, x = divmod(b - w, nlev)
            return [lv(q + (k < x)) for k in range(nlev)] + [I.act_loop(n, at, w)] + ([lv(r)] if r else [])
    raise ValueError("wait %d" % total)


def start(flag):
    """wait for the flag, then for both I2C lines to be high (the bus idle: it is, whenever a lane is started). The
    second word restarts the lane's clock at that moment: a WAIT alone leaves the lane on its old schedule, and it then
    hurries through up to 2^14 cycles to catch up (12-27: the serial line's first characters were crushed)"""
    return [I.act_wait(flag, 40), I.act_arm2(SDA, SCL, 1, 0)]


def on_queue(acts, q):
    return P.words([a[:4] + (q if a[0] == I.OP_SHIFT else 0,) + a[5:] for a in acts])


def image(period=PERIOD, look=LOOK, late=LATE, cmp_byte=RIGHT, uart_waits=True):
    """the first three: QUICK for a simulation. The other two plant faults"""
    w = []
    at = {}
    # lane 0: SPI
    at[0] = len(w)
    w += start(GO_S)
    w += on_queue(P.SPI(MOSI, SCK, CS, MISO, D_SPI, I.ORDER_MSB, mode0=True).transactions([(1, 3)], loop=False), 0)
    w.append(I.act_cmp_branch(FLASH_ID[2], len(w) + 2, 40))
    park = len(w)
    w += [I.act(I.OP_REARM, 0, 0, 500), I.act_post(OK_S, 40), I.act(I.OP_REARM, 0, 1, 40)]
    # lane 1: I2C
    at[1] = len(w)
    w += start(GO_I) + [I.act(I.OP_LEVEL, I.PIN_NONE, 0, D_I2C)]
    m = P.I2C(SDA, SCL, D_I2C)
    a = m.transaction([("write", 3 + NDATA)], loop=False) + [(P.OP_LEVEL, P.PIN_NONE, 0, D_I2C, 0, 0)]
    a += m.transaction([("write", 3), ("read", NDATA)], loop=False)
    w += on_queue(a, 1)
    late = wait(late, len(w) + 1)
    w.append(I.act_cmp_branch(cmp_byte, len(w) + 1 + len(late), 40))
    w += late + [I.act_post(OK_I, 40), I.act(I.OP_REARM, 0, 1, D_I2C)]
    # lane 2: UART
    at[2] = len(w)
    if uart_waits:
        w += start(GO_U)
    head = len(w)
    w.append(I.act(I.OP_LEVEL, TX, 0, T_BIT))
    w += [I.act(I.OP_SHIFT, TX, 0, T_BIT, count=7, q=2)] * 8
    w += [I.act(I.OP_LEVEL, TX, 1, T_BIT - 40), I.act_loop(NCHAR, head, 40)]
    w += [I.act_post(OK_U, 40), I.act(I.OP_REARM, 0, 1, 40)]
    # lane 4: the servo and the conductor
    at[4] = len(w)
    f = lambda x: w.extend(x)
    f([I.act_observe(OK_I, 40)])                  # 0 reports: the first pulse is short
    top = len(w)
    f([I.act_post(GO_S, 40)])
    f(wait(3960, len(w)))
    f([I.act_wait(OK_S, 40), I.act(I.OP_LEVEL, SERVO, 1, 20), I.act_post(GO_S, 20), I.act_post(GO_U, 20), I.act_post(GO_I, 20)])
    f(wait(SHORT - 80 - 40 - 40, len(w)))
    f([I.act(I.OP_LEVEL, I.PIN_NONE, 0, 40), I.act_cmp_branch(1, len(w) + 3, 40), I.act(I.OP_LEVEL, SERVO, 0, SKIP)])
    f(wait(LONG - SHORT, len(w)))
    f([I.act(I.OP_LEVEL, SERVO, 0, 40)])
    f(wait(look - LONG - 40, len(w)))
    f([I.act_observe(OK_I, 40)])
    f(wait(period - 4040 - look - 40 - 200, len(w), 4))
    f([I.act_wait(OK_S, 40), I.act_wait(OK_I, 40), I.act_wait(OK_U, 40), I.act_branch_bit(I.UO3, 0, top, 80)])  # an output-only pin reads 0: always
    b = lambda k: I.ACT_BASE + at.get(k, park) * I.ACT_BYTES
    ds, dt = I.d_fields(D_I2C)
    h = [I.hdr(MOSI, SCK, 1, D_SPI, 0, 2 * D_SPI, 3 * D_SPI, b(0), order=I.ORDER_MSB),
         I.hdr(SDA, SCL, 0, D_I2C, 0, ds, dt, b(1), order=I.ORDER_MSB),
         I.hdr(TX, I.PIN_NONE, 1, T_BIT, 0, 255, 255, b(2)),
         I.hdr(5, 5, 0, 500, 0, 200, 240, b(3)),
         I.hdr(SERVO, I.PIN_NONE, 1, 40, 0, 20, 30, b(4))]
    return I.join_image(h, w)


def problems(img):
    import t0_common as T
    out = T.static_problems(img)
    for k in ("flag_lag_problems", "observe_rx_problems", "arm_lane_problems", "crc_problems", "i2c_order_problems", "pair_problems"):
        out += ["%s: %s" % (k, x) for x in getattr(I, k)(img)]
    return out


# ---- the bytes ------------------------------------------------------------------------------------------------
def frame_bytes(k, data, cmd):
    """frame k: three free bytes and the command -> {queue: bytes}"""
    d = bytes(data) + bytes([cmd])
    text = b"%04d %c %s\r\n" % (k, cmd, bytes(data).hex().upper().encode())
    assert len(d) == NDATA and len(text) == NCHAR
    a = bytes([DEV << 1, ADDR >> 8, ADDR & 255])
    return {0: b"\x9f\x9f", 1: a + d + a + bytes([DEV << 1 | 1]) + b"\0" * (NDATA - 1) + b"\xff", 2: text}


# ---- when the PC's bytes go in ----------------------------------------------------------------------------------
#: when each lane takes its bytes, in cycles from the frame's first flash read (run_four.py pops: the same in every
#: frame). The I2C lane waits for its clock line to rise, so it runs later on a slow pull-up: rise 0 and 700 ns
FIRST = 245
POPS = {0: [0, 4060], 2: [4543 + 5210 * k for k in range(NCHAR)],
        1: [4646, 10429, 16212, 21995, 27778, 33561, 39344, 46637, 52420, 58203, 65197, 76157, 81940, 87723, 93506]}
SLOW = [4646, 10807, 16968, 23129, 29294, 35457, 41618, 49290, 55453, 61614, 68986, 80659, 86820, 92981, 99142]
ROOM, USE, STEP = 60, 60, 14                      # after the pop that makes room; before the pop that takes it; the feeder's


def bases(sent, period=PERIOD):
    """each frame's first flash read, and one past the last: a frame with a short pulse is SKIP longer"""
    out, long_ = [FIRST], False
    for _data, cmd in sent:
        out.append(out[-1] + period + (0 if long_ else SKIP))
        long_ = cmd == RIGHT
    return out


def feed(sent, period=PERIOD):
    """-> [(cycle, queue, byte, mark)]. Byte n of a queue (each holds two) goes in after byte n-2 is taken and well before
    n is: midway, or soon after there is room if that is a long way off"""
    want = []
    b = bases(sent, period)
    by = [frame_bytes(k, d, c) for k, (d, c) in enumerate(sent)]
    for q in range(3):
        pop = [(b[k] + f, b[k] + s, by[k][q][i]) for k in range(len(sent)) for i, (f, s) in enumerate(
            zip(POPS[q], SLOW if q == 1 else POPS[q]))]
        for n, (fast, _s, x) in enumerate(pop):
            if n < 2:
                want.append((3 + STEP * (2 * q + n), -1 << 30, 1 << 30, q, x))
            else:
                lo, hi = pop[n - 2][1] + ROOM, fast - USE - STEP
                want.append((min((lo + hi) // 2, lo + 2500), lo, hi, q, x))
    want.sort()
    out, t, least = [], -STEP, 1 << 30
    for aim, lo, hi, q, x in want:
        t = max(aim, t + STEP)
        if not lo <= t <= hi:
            raise ValueError("queue %d: no room for a byte in [%d, %d]" % (q, lo, hi))
        least = min(least, t - lo + ROOM, hi - t + USE)
        out.append((t, q, x, 0))
    end = b[-1] - 1500                            # after the last frame's work, before the next one starts
    return out + [(end, 0, 0, 1)], least


def new_frames(n, rnd=os.urandom, half=None):
    """n frames of fresh random bytes; the command changes every `half` frames (none: one random command for the run)"""
    first = rnd(1)[0] & 1
    return [(rnd(NDATA - 1), RIGHT if (first + (k // half if half else 0)) & 1 else LEFT) for k in range(n)]


if __name__ == "__main__":
    img = image()
    print("%d of %d words" % ((len(img) - I.ACT_BASE) // 4, (I.STORE_BYTES - I.ACT_BASE) // 4), problems(img) or "no problems")
    for q in range(6):
        print("  flag %d: posted - consumed <= %s (%s)" % ((q,) + I.flag_lag_bound(img, q)))
