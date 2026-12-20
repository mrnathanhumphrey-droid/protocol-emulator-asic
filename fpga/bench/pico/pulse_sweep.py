# pulse_sweep.py -- the Pico 2 as the PULSE SOURCE for the v2.1 PIT width sweep (pitw_pico_*:
# the capture prescaler + the pulse-width class, fpga/host/pitw.py). MicroPython 1.29, RP2350
# (150 MHz). Desk-written 12-14; RUN on the bench 12-14: B20 6/6 + B22 PASS on HW-SB4 (69b99cf;
# the DMA steps rerun with chained DMA, stall 0: 42f24c1).
#
# One PIO state machine at the full 150 MHz (no fractional divider: no divider jitter). Each FIFO
# word is one segment: bit 0 = the level, bits 31..1 = its length in PIO cycles - 6. The program
# takes EXACTLY x + 6 cycles from one `set pins` to the next (pull, out, out, jmp, set, jmp/nop, then
# x + 1 turns of `jmp x--`), so a segment of N PIO cycles is N x 6.667 ns at the pin, every time.
# The step's pattern REPEATS until the run is over (the chip's capture runs edge to edge, so the
# phase it starts at does not matter). The words are fed from a C loop (sm.put of an array) into
# the 8-deep joined TX FIFO; every segment of every step is >= 75 PIO cycles and each pair of
# segments >= 20 us, so the FIFO holds >= 80 us of pattern -- the Python loop's turn-around is
# far shorter. A FIFO underrun would stretch a segment: the PIO's TXSTALL flag is read at the end
# and printed (`stall`); a run with `stall 1` does not count.
#
# THE STEPS are generated here by the SAME code as fpga/host/pitw.py (`alt_pattern`, `val_pattern`,
# xorshift32): `python fpga/host/pitw.py --pico-check` imports this file on the PC (rp2 / machine
# stubbed) and checks every step's segments equal pitw.PICO_STEPS -- the judge's nominal widths
# are the Pico's own.
#
# WIRING (sheets B20 `pitw_pico_bin_s0` / B22 in docs/HW_BENCH.md §9): Pico GP15 (pin 20, left row
# 21) -> 330 ohm -> row 25 <- J11 B20 (board pin 0: the switchboard routes it IN to the chip's
# uio[3]); Pico GND (pin 18, left row 19) to J11 pin 1 (GND). NO 3V3 link (rule S1: the Pico's
# 3V3 is never joined to J11 3V3).
# RUN (one step per bench run; start the Pico FIRST, then `bench.py run` the step's config):
#   mpremote connect COM4 cp fpga/bench/pico/pulse_sweep.py :pulse_sweep.py
#   mpremote connect COM4 exec "import pulse_sweep; pulse_sweep.main('bin_s0', 20)"
# STEPS (mode -> the configs that use it):
#   bin_s0       pitw_pico_bin_s0        10 us / 20 us highs, lows 10..30 us        (s = 0: BIN)
#   edge_in_s3   pitw_pico_edge_in_s3    5.333 / 8.4 us highs = 40 / 63 ticks at s = 3
#                                        (no claim on V21-9: 63 < 1.6875 a, one population; BIN on v2.1)
#   edge_out_s3  pitw_pico_edge_out_s3   5.333 / 7.6 us highs = 40 / 57 ticks           (no claim)
#   bdry_in_s3   pitw_pico_bdry_in_s3    5.333 / 9.2 us highs = 40 / 69 ticks: V21-9 boundary 67.5 (BIN)
#   bdry_out_s3  pitw_pico_bdry_out_s3   5.333 / 8.8 us highs = 40 / 66 ticks           (no claim)
#   servo3ms     pitw_pico_ovf_s0 AND pitw_pico_val_s1: 1.1..1.9 ms highs, 3 ms period
#                                        (s = 0: every high overflows, no claim; s = 1: VAL)
#   below_s6     pitw_pico_below_s6      0.5 / 1.0 us highs, under one 64-cycle tick (no claim)
# (V21-9, fpga/host/tier1.py) REAL PROTOCOL FRAMES, DMA-fed (DMA_STEPS):
#   ws2812       pitw_t1_pico_ws2812_s1, pitw_t1_part_ws2812_dout_s1 (into a strip's DIN)  3 LEDs GRB
#   dshot300     pitw_t1_pico_dshot300_s0 / _s2       6 frames, throttles 48..2047 -- NEVER into an ESC
#   dshot150     pitw_t1_pico_dshot150_s3             the same frames at DShot150
#   sent3us      pitw_t1_pico_sent_s0 / _s6           4 TLE4998S3-like SENT frames, tick 3 us
#   esc_safe300  pitw_t1_part_esc300_s2 (a real ESC)  DShot300 commands 0 (stop) + 1 (beacon) only
#   esc_safe150  pitw_t1_part_esc150_s3 (a real ESC)  the same at DShot150
# (B26, 12-15) THE FULL LOOP's sender (fpga/host/loop_ws2812.py; sheet B26 `loop_ws2812`):
#   b26          pitw_t1_pico_b26_s1   3 pixels RED, GREEN, BLUE at 0x3C (GRB 003C00 3C0000 00003C), the
#                timing inside BOTH WS2812B tables (12-15; STEP_B26) and 300 us reset, DMA-fed. 3 pixels = what the chip's store holds
#                WHOLE (~100 bits a capture; loop_ws2812's docstring). Run it LONG (the loop's sniff tries,
#                the speak and the capture): main('b26', 600).
# (B24 on the SKC6812 stick, 12-16):
#   stick_dout   pitw_t1_part_sk6812_dout_s1  11 LEDs: 8 x 0x080808 for the stick, then the B26 pixels,
#                which LED 8 forwards out of the stick's DOUT. B26 timing, DMA-fed. main('stick_dout', 60)
#   sk6812_fwd   pitw_t1_pico_sk6812_s1       the stand-in: those 3 pixels at SK6812 typical re-timing
#   Both add NO PIO code and NO pin handling: the ws2812 step's DMA path with other words (as b26).
#   DESK-CHECKED 12-15 (the bug class that hung two scripts this week): b26 adds NO PIO code and NO pin
#   handling -- it is the ws2812 step's DMA path with other words. The program `pulses` has 9
#   instructions; its jumps go to "lo" and "cnt", both inside it; wrap() is the last instruction. The
#   only Pin() after the StateMachine is created is `Pin(OUT_PIN, Pin.OUT).value(0)` AFTER sm.active(0).
# ⚠ MEASURED 12-15 (the B22 / B20 hardware stores, loop_ws2812's agent): the loop below takes x + 7 PIO
#   cycles a segment, not x + 6 -- after `set` come jmp/nop (1), x + 1 turns of `jmp x--`, then pull,
#   out, out, jmp (4), and the next `set` is cycle x + 7. Every segment is ONE PIO cycle (6.7 ns) longer
#   than its nominal count: the WS2812 bit is 190 PIO = 76 board cycles (measured: 38 ticks at s 1), B20
#   bin_s0 600.44 / 1200.6 cycles for 600 / 1200. Inside every judge's tolerance; NOT changed here (the
#   B20 / B22 records were made with it) -- the parent decides.
try:
    import rp2
    from machine import Pin, mem32
    import time
except ImportError:                     # imported on the PC by pitw.py --pico-check
    rp2 = None

OUT_PIN = 15
PIO_HZ = 150_000_000
OVERHEAD = 7                            # PIO cycles a segment costs beyond its x + 0
# (12-15) 6 -> 7: MEASURED on the B20 / B22 hardware stores, every segment ran ONE PIO cycle long
# (set, jmp/nop, x + 1 turns of jmp x--, then pull / out / out / jmp before the next set = x + 7).
# With 7 the wire carries exactly the nominal counts, as the simulation's PEER 23 plays them (the
# B20 / B22 records of 12-14 / 12-15 were made at +1 PIO a segment, inside every judge's tolerance)
PIO0_BASE = 0x50200000                  # RP2350 PIO0
FDEBUG = 0x008                          # TXSTALL = bits 27..24 (one per SM), write 1 to clear


def _prng(seed):
    x = seed & 0xFFFFFFFF or 1
    while True:
        x ^= (x << 13) & 0xFFFFFFFF
        x ^= x >> 17
        x ^= (x << 5) & 0xFFFFFFFF
        yield x


def alt_pattern(n, short, long_, lo_min, lo_max, seed, fixed_period=None, frame=None, gap=0):
    r = _prng(seed)
    segs = []
    for k in range(n):
        v = next(r)
        w = short if (v & 1) else long_
        if k < 2:
            w = (short, long_)[k]
        lo = (fixed_period - w) if fixed_period else lo_min + (v >> 8) % (lo_max - lo_min + 1)
        if frame and (k + 1) % frame == 0 and k < n - 1:
            lo = gap
        segs += [(1, w), (0, lo)]
    return segs


def val_pattern(n, wmin, wmax, period, seed):
    r = _prng(seed)
    segs = []
    for k in range(n):
        w = wmin + next(r) % (wmax - wmin + 1)
        if k == 0:
            w = wmin
        elif k == 1:
            w = wmax
        segs += [(1, w), (0, period - w)]
    return segs


# ---- (V21-9, 12-14) REAL PROTOCOL FRAMES: WS2812, DShot, SENT. Integer segment lengths in ANY unit
# (PIO cycles here; fpga/host/tier1.py calls the same functions in board cycles for the loopback), so
# the Pico's frames and the PC's are one code. Every frame is a real one: WS2812 GRB MSB first,
# DShot with its CRC, SENT with the J2716 recommended CRC-4.
def ws2812_frame(leds, t0h, t0l, t1h, t1l, reset):
    """leds = [0xGGRRBB, ...] -> [(level, len)]: 24 bits a LED, MSB first, then the reset low"""
    segs = []
    for c in leds:
        for k in range(23, -1, -1):
            if (c >> k) & 1:
                segs += [(1, t1h), (0, t1l)]
            else:
                segs += [(1, t0h), (0, t0l)]
    segs[-1] = (0, segs[-1][1] + reset)
    return segs


def dshot_word(throttle, telem=0, inverted=False):
    """the 16-bit DShot frame: 11-bit value, telemetry bit, 4-bit CRC (bidirectional: CRC inverted)"""
    v = ((throttle & 0x7FF) << 1) | (telem & 1)
    crc = (v ^ (v >> 4) ^ (v >> 8)) & 0xF
    if inverted:
        crc ^= 0xF
    return (v << 4) | crc


def dshot_frames(words_, bit, t0h, t1h, period):
    """each 16-bit word MSB first: high t0h / t1h, low to `bit`; frames `period` apart (start to start)"""
    segs = []
    for w in words_:
        for k in range(15, -1, -1):
            h = t1h if (w >> k) & 1 else t0h
            segs += [(1, h), (0, bit - h)]
        segs[-1] = (0, segs[-1][1] + period - 16 * bit)
    return segs


SENT_CRC4 = (0, 13, 7, 10, 14, 3, 9, 4, 1, 12, 6, 11, 15, 2, 8, 5)


def sent_crc(data):
    """SAE J2716 recommended CRC-4 (poly x^4 + x^3 + x^2 + 1, seed 0101) over the data nibbles,
    with the extra zero nibble the recommended form appends"""
    c = 5
    for n in list(data) + [0]:
        c = SENT_CRC4[c] ^ (n & 15)
    return c


def sent_frames(frames, tick, low=5, pause=0, lead=0):
    """frames = [(status, [6 data nibbles]), ...] -> [(level, len)]: idle HIGH; each pulse = a `low`-tick
    low then the high to its length (sync 56 ticks, a nibble 12 + v); `pause` > 0 adds a pause pulse of
    that many ticks; `lead` ticks of high first"""
    segs = [(1, lead * tick)] if lead else []
    for st, data in frames:
        lens = [56, 12 + (st & 15)] + [12 + (d & 15) for d in data] + [12 + sent_crc(data)]
        if pause:
            lens.append(pause)
        for n in lens:
            segs += [(0, low * tick), (1, (n - low) * tick)]
    return segs


def tle4998_frames(n, seed=0x4998):
    """n TLE4998S3-like fast-channel frames: a 16-bit Hall value (4 nibbles) + an 8-bit temperature
    (2 nibbles), the status nibble's two low bits a rolling counter (SHAPE only; the real part's
    content is its own)"""
    r = _prng(seed)
    out = []
    for f in range(n):
        h = 0x8000 + (next(r) & 0x0FFF) - 0x0800
        t = 0x55 + (f & 3)
        out.append((f & 3, [(h >> 12) & 15, (h >> 8) & 15, (h >> 4) & 15, h & 15, (t >> 4) & 15, t & 15]))
    return out


#: the frames' content, shared by every step and the loopback (fpga/host/tier1.py)
WS_LEDS = [0x10E040, 0x8020F0, 0x33CC0F]                        # 3 LEDs, GRB
DSHOT_THROTTLE = [0x30, 0x2A5, 0x5B3, 0x14C, 0x7FF, 0x3D9]     # 48 .. 2047, varied bits


def dshot_words(n, telem=0):
    return [dshot_word(DSHOT_THROTTLE[k % len(DSHOT_THROTTLE)], telem) for k in range(n)]


#: (V21-9) the protocol steps in PIO cycles at 150 MHz (6.667 ns): WS2812 at the datasheet's T0H 0.4 /
#: T0L 0.85, T1H 0.8 / T1L 0.45 us (60 / 128 / 120 / 68 PIO: 0.853 and 0.453 us, the nearest), 300 us
#: reset; DShot300 bit 3.333 us (500), T0H 37.5 % (188), T1H 75 % (375), frames 500 us apart; DShot150
#: bit 6.667 us (1000), 375 / 750, 1 ms apart; SENT tick 3 us (450), 5-tick lows, no pause, a 2-frame
#: lead of idle high is NOT needed (the step loops)
STEP_WS2812 = lambda: ws2812_frame(WS_LEDS, 60, 128, 120, 68, 45_000)
STEP_DSHOT300 = lambda: dshot_frames(dshot_words(6), 500, 188, 375, 75_000)
STEP_DSHOT150 = lambda: dshot_frames(dshot_words(6), 1000, 375, 750, 150_000)
STEP_SENT3US = lambda: sent_frames(tle4998_frames(4), 450)
#: THE ESC's ARMING-SAFE STREAM: no throttle value ever. Frames alternate DShot command 0 (MOTOR_STOP,
#: telemetry bit set: 0x0011) and command 1 (BEACON1, telemetry bit set: 0x0033) -- the ESC arms on the
#: stops and beeps on the beacons (the audible witness that it decodes the frames); the motor never
#: turns. Stop-only frames (two 1 bits in 16) were NOT robust in the desk study (v2's NRZ_ASYNC /
#: MANCHESTER took 3-8 of 40 captures at every s); stop + beacon was 40 / 40 BIN (DShot300 s 1..3,
#: DShot150 s 2..4). 1 ms apart.
ESC_SAFE_WORDS = [dshot_word(0, 1), dshot_word(1, 1)] * 3
STEP_ESC_SAFE300 = lambda: dshot_frames(ESC_SAFE_WORDS, 500, 188, 375, 150_000)
STEP_ESC_SAFE150 = lambda: dshot_frames(ESC_SAFE_WORDS, 1000, 375, 750, 150_000)
#: (12-20) THE ROOMMATE's FLIGHT CONTROLLER (SpeedyBee F405 Mini, Betaflight 4.4.2, DShot300), measured on
#: its motor wire (captures/fc_all4_1100_2026-12-20.dsl, motor test value 1100 over MSP, no ESC): frame
#: 0x1EC3 = throttle 246, telemetry 0, CRC 3, 401 / 401; bit 3.330 us, T0H 1.17 us (Betaflight's 35 %),
#: T1H 2.33-2.34 us (70 %), frames 248.2 us apart (start to start). In PIO cycles: bit 500, T0H 175,
#: T1H 350, period 37_230 (pitw_t1_part_fc300_s3). The Pico plays it as the sim / bench stand-in; the run itself sniffs the FC
FC300_WORDS = [dshot_word(246)] * 6
STEP_FC300 = lambda: dshot_frames(FC300_WORDS, 500, 175, 350, 37_230)
#: (B26) THE LOOP's frame: pixel 1 RED, 2 GREEN, 3 BLUE, each one channel at 0x3C (60 / 255: bright on
#: camera, ~5 mA a LED; four 1 bits a channel, so the width class sees both populations), GRB words.
#: The B26 judge NEVER reads this list as an input: loop_ws2812 builds the chip's program from the
#: chip's sniff alone; the list is what the frame on the wire is checked against afterwards.
B26_LEDS = [0x003C00, 0x3C0000, 0x00003C]
#: (12-15, Nathan: option 1) RETIMED INSIDE BOTH WS2812B TABLES (V5 and the older one): T0H 50 PIO
#: (333 ns), T0L 147 (980), T1H 109 (727), T1L 88 (587); bit 197 PIO = 1313 ns = 78.8 board cycles.
#: The chip's sniff -> spec -> program then rounds to its own Ws2812 slots [20, 24, 35] (333 / 733 /
#: 983 / 583 ns): every width the chip speaks is inside both tables, whatever die the stick has
STEP_B26 = lambda: ws2812_frame(B26_LEDS, 50, 147, 109, 88, 45_000)
#: (B24 on the stick, 12-16) THE STICK's DOUT: the Adafruit 1426 stick's DOUT pad is after LED 8, and every
#: LED keeps its first 24 bits and forwards the rest. So the Pico sends 11 LEDs' worth: 8 for the stick
#: (dim white 0x080808: the witness that the stick took its bits) + the B26 pixels, which LED 8 forwards
#: out of DOUT re-timed by ITS OWN oscillator -- what the chip sniffs. The B26 timing (inside both
#: WS2812B tables and SK6812's). Through the shifter (LV1 -> HV1 -> DIN at 5 V).
STICK_LEDS = [0x080808] * 8
STEP_STICK_DOUT = lambda: ws2812_frame(STICK_LEDS + B26_LEDS, 50, 147, 109, 88, 45_000)
#: (B24's SIM STAND-IN) what LED 8's DOUT should look like: the 3 forwarded pixels at the SK6812
#: datasheet's typical re-timing (T0H 0.3 / T0L 0.9, T1H 0.6 / T1L 0.6 us: 45 / 135 / 90 / 90 PIO), the
#: wire held low while the stick takes its 192 bits (192 x 197 PIO) plus the 300 us reset. Into J11 B20
#: directly, no stick: the chip's sniff and the judge's SK6812 windows on a known waveform.
STEP_SK6812_FWD = lambda: ws2812_frame(B26_LEDS, 45, 135, 90, 90, 45_000 + 192 * 197)


# PIO cycles at 150 MHz; the same arguments as fpga/host/pitw.py's tests
STEPS = {
    "bin_s0": lambda: alt_pattern(32, 1500, 3000, 1500, 4500, 0x11),
    "edge_in_s3": lambda: alt_pattern(32, 800, 1260, 1250, 3750, 0x22),
    "edge_out_s3": lambda: alt_pattern(32, 800, 1140, 1250, 3750, 0x22),
    "bdry_in_s3": lambda: alt_pattern(32, 800, 1380, 1250, 3750, 0x22),     # V21-9: 69 ticks -> BIN
    "bdry_out_s3": lambda: alt_pattern(32, 800, 1320, 1250, 3750, 0x22),    # V21-9: 66 ticks -> no record
    "servo3ms": lambda: val_pattern(20, 165_000, 285_000, 450_000, 0x33),
    "below_s6": lambda: alt_pattern(32, 75, 150, 3000, 6000, 0x44),
    # (V21-9) real protocol frames
    "ws2812": STEP_WS2812,
    "dshot300": STEP_DSHOT300,
    "dshot150": STEP_DSHOT150,
    "sent3us": STEP_SENT3US,
    "esc_safe300": STEP_ESC_SAFE300,
    "esc_safe150": STEP_ESC_SAFE150,
    "fc300": STEP_FC300,                # (12-20) the roommate's FC, as measured
    "b26": STEP_B26,                    # (B26) the full loop's sender
    "stick_dout": STEP_STICK_DOUT,      # (B24 on the stick) 8 LEDs for the stick + 3 out of DOUT
    "sk6812_fwd": STEP_SK6812_FWD,      # (B24's stand-in) LED 8's DOUT at SK6812 typical timing
}


def words(segs):
    out = []
    for lvl, n in segs:
        if n < OVERHEAD + 1:
            raise ValueError("segment %d PIO cycles < %d" % (n, OVERHEAD + 1))
        out.append(((n - OVERHEAD) << 1) | (lvl & 1))
    return out


if rp2 is not None:
    @rp2.asm_pio(set_init=rp2.PIO.OUT_LOW, out_shiftdir=rp2.PIO.SHIFT_RIGHT,
                 fifo_join=rp2.PIO.JOIN_TX)
    def pulses():
        wrap_target()
        pull(block)
        out(y, 1)                       # bit 0: the level
        out(x, 31)                      # the length - 6
        jmp(not_y, "lo")
        set(pins, 1)
        jmp("cnt")
        label("lo")
        set(pins, 0)
        nop()                           # the jmp's cycle on the other path
        label("cnt")
        jmp(x_dec, "cnt")
        wrap()


#: (V21-9) the steps whose segments are too short for the Python put loop (a WS2812 bit is two FIFO
#: words in 1.25 us): fed by DMA from the array, paced by the PIO's TX DREQ. Each pass ends on a long
#: low (the WS2812 reset, a DShot frame gap) or a SENT pulse (>= 5 ticks low + 7 high = 36 us); the
#: FIFO's last 8 words cover the DMA re-arm between passes. TXSTALL still judges it.
DMA_STEPS = ("ws2812", "dshot300", "dshot150", "sent3us", "esc_safe300", "esc_safe150", "fc300", "b26",
             "stick_dout", "sk6812_fwd")
TXF0 = 0x010                            # PIO0 SM0's TX FIFO
DREQ_PIO0_TX0 = 0
DMA_BASE = 0x50000000                   # RP2350 DMA; channel n's registers at + 0x40 n
AL3_READ_ADDR_TRIG = 0x03C              # alias 3: writing READ_ADDR here also triggers the channel


def main(step="bin_s0", seconds=20):
    """play `step` in a loop for `seconds`, then stop with the pin low; print the TXSTALL verdict"""
    from array import array
    buf = array("I", words(STEPS[step]()))
    sm = rp2.StateMachine(0, pulses, freq=PIO_HZ, set_base=Pin(OUT_PIN))
    total = sum(n for _l, n in STEPS[step]())
    use_dma = step in DMA_STEPS
    print("PULSE-SWEEP step %s: %d segments, pattern %.1f us, %d s%s" % (step, len(buf), total / 150, seconds,
          ", DMA-fed" if use_dma else ""))
    n = 1
    t_end = time.ticks_add(time.ticks_ms(), int(seconds * 1000))
    if use_dma:
        # (12-14, bench) TWO CHAINED CHANNELS, no CPU in the loop. The 12-14 bench run re-armed one channel
        # from Python between passes: slower than the FIFO's last words, so TXSTALL read 1 on ws2812 /
        # dshot300 / dshot150 (a stretched inter-frame gap). Now `data` streams buf into the PIO and chains
        # to `ctl`, which writes buf's address into data's AL3_READ_ADDR_TRIG: data restarts at once (its
        # TRANS_COUNT reloads on the trigger). Stop: disable ctl, so the chain ends after the current pass.
        import uctypes
        data, ctl = rp2.DMA(), rp2.DMA()
        head = array("I", [uctypes.addressof(buf)])
        data.config(read=buf, write=PIO0_BASE + TXF0, count=len(buf), trigger=False,
                    ctrl=data.pack_ctrl(size=2, inc_read=True, inc_write=False, treq_sel=DREQ_PIO0_TX0,
                                        chain_to=ctl.channel))
        ctl.config(read=head, write=DMA_BASE + 0x40 * data.channel + AL3_READ_ADDR_TRIG, count=1, trigger=False,
                   ctrl=ctl.pack_ctrl(size=2, inc_read=False, inc_write=False))
        sm.active(1)
        data.active(1)                  # the first pass; every later one comes from the chain
        time.sleep_ms(1)
        mem32[PIO0_BASE + FDEBUG] = 1 << 24          # clear the start-up TXSTALL (the SM waited for data)
        while time.ticks_diff(t_end, time.ticks_ms()) > 0:
            time.sleep_ms(10)
        n = max(1, int(seconds * 150_000_000 // total))   # passes played (the chain does not count them)
        stall = (mem32[PIO0_BASE + FDEBUG] >> 24) & 1    # judged BEFORE the stop (the stop itself drains)
        ctl.active(0)
        time.sleep_ms(int(total / 150_000) + 2)
        data.active(0)
        ctl.close()
        data.close()
    else:
        sm.put(buf[:8])                 # prime the FIFO before the SM starts
        sm.active(1)
        sm.put(buf[8:])
        mem32[PIO0_BASE + FDEBUG] = 1 << 24          # clear SM0's TXSTALL (set while it waited to start)
        while time.ticks_diff(t_end, time.ticks_ms()) > 0:
            sm.put(buf)
            n += 1
    if not use_dma:
        stall = (mem32[PIO0_BASE + FDEBUG] >> 24) & 1
    time.sleep_ms(int(total / 150_000) + 2)      # let the last pattern out
    sm.active(0)
    Pin(OUT_PIN, Pin.OUT).value(0)
    print("PULSE-SWEEP done: %d patterns, stall %d%s" % (n, stall, "" if not stall else
          "  *** the FIFO ran dry: a segment was stretched -- this run does not count"))
