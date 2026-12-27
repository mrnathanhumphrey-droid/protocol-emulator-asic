# blind_rec.py -- the Pico 2 as the RECORDER of the chip's playback in the blind test (fpga/host/blind_bench.py,
# which sends this file after blind_src.py: they share one session). MicroPython 1.29, RP2350.
#
# GP16 / GP17 / GP18 (Pico pins 21 / 22 / 24, RIGHT side) are INPUTS here, always. PIO1 waits for the first change
# on any of the three, then stores 3 bits every 13.33 ns (75 MHz) by DMA until the buffer is full.
# A word = 10 samples, the first in bits 4..2, the last in bits 31..29.
import binascii
import gc
import rp2
import time
from machine import Pin, mem32

REC_PIN, REC_HZ, REC_MS = 16, 75_000_000, 8
PIO1_BASE, FDEBUG1, RXF0 = 0x50300000, 0x008, 0x020
DREQ_PIO1_RX0 = 12


@rp2.asm_pio(in_shiftdir=rp2.PIO.SHIFT_RIGHT, autopush=True, push_thresh=30, fifo_join=rp2.PIO.JOIN_RX)
def recorder():
    in_(pins, 3)
    mov(x, isr)
    label("wait")
    mov(isr, null)
    in_(pins, 3)
    mov(y, isr)
    jmp(x_not_y, "go")
    jmp("wait")
    label("go")
    mov(isr, null)
    wrap_target()
    in_(pins, 3)
    wrap()


class Recorder:
    def __init__(self):
        self.n = REC_HZ // 1000 * REC_MS // 10
        self.buf = bytearray(4 * self.n)            # once, before anything else takes the heap
        for p in range(3):
            Pin(REC_PIN + p, Pin.IN, None)
        self.dma = rp2.DMA()

    def arm(self):
        """-> prints the levels the three lines rest at"""
        self.sm = rp2.StateMachine(4, recorder, freq=REC_HZ, in_base=Pin(REC_PIN))
        self.sm.restart()
        while self.sm.rx_fifo():
            self.sm.get()
        self.dma.config(read=PIO1_BASE + RXF0, write=self.buf, count=self.n, trigger=True,
                        ctrl=self.dma.pack_ctrl(size=2, inc_read=False, inc_write=True, treq_sel=DREQ_PIO1_RX0))
        mem32[PIO1_BASE + FDEBUG1] = 1
        self.sm.active(1)
        print("REC armed %d" % sum(Pin(REC_PIN + p).value() << p for p in range(3)))

    def finish(self, ms):
        """waits up to `ms` for a full buffer; -> prints done / nothing, and whether a sample was lost"""
        t0, lost = time.ticks_ms(), 0
        while self.dma.active() and time.ticks_diff(time.ticks_ms(), t0) < ms:
            # a stall seen while the DMA still wants words = a lost sample (after the last word the machine
            # runs into a full FIFO, which means nothing)
            if mem32[PIO1_BASE + FDEBUG1] & 1 and self.dma.active():
                lost = 1
        full = not self.dma.active()
        self.sm.active(0)
        self.dma.active(0)
        print("REC %s lost %d" % ("full" if full else "short", lost))

    def sha(self):
        import hashlib
        print("REC sha " + binascii.hexlify(hashlib.sha256(self.buf).digest()).decode())

    def dump(self):
        m = memoryview(self.buf)
        for i in range(0, len(m), 3000):
            print(binascii.b2a_base64(m[i:i + 3000]).decode(), end="")
