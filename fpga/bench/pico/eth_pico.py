# eth_pico.py -- the Pico 2's two jobs in the Ethernet ping (fpga/host/eth_ping.py sends this file over the raw REPL;
# nothing is left on the Pico). MicroPython 1.29, RP2350.
#
# Nlp   THE LINK PULSES while the chip listens. The chip's engine is halted during a capture, so it cannot send them.
#       GP14 (Pico pin 19, LEFT) -> 220 ohm -> TD+, GP15 (pin 20, LEFT) -> 220 ohm -> TD-. Every 16 ms: TD+ high and
#       TD- low for 100 ns, both low for 300 ns, then BOTH PINS LET GO. The Pico sends no frame, ever.
# Rmii  THE REHEARSAL ONLY: plays one frame as a LAN8720 set to 10 Mb/s would, a dibit every 200 ns on GP13 (RXD0)
#       and GP14 (RXD1), once.
import rp2
from machine import Pin

PIO0_BASE, TXF0 = 0x50200000, 0x010
HZ = 10_000_000                             # clock-ok: the Pico's own PIO rate, not the chip's clock; 100 ns a PIO cycle: the 150 MHz clock over a whole 15


@rp2.asm_pio(set_init=(rp2.PIO.IN_LOW, rp2.PIO.IN_LOW))
def pulses():
    pull(block)
    wrap_target()
    mov(x, osr)
    label("wait")
    jmp(x_dec, "wait")
    set(pins, 1)                            # still let go: the level only waits in the register
    set(pindirs, 3)                         # the pulse: this cycle is its 100 ns
    set(pins, 0)[2]
    set(pindirs, 0)
    wrap()


@rp2.asm_pio(out_init=(rp2.PIO.OUT_LOW, rp2.PIO.OUT_LOW), out_shiftdir=rp2.PIO.SHIFT_RIGHT, autopull=True,
             pull_thresh=32, fifo_join=rp2.PIO.JOIN_TX)
def dibits():
    out(pins, 2)[1]


class Nlp:
    PERIOD = 160_000                        # 16 ms

    def __init__(self, pin=14):
        self.pins = [Pin(pin + k, Pin.IN, None) for k in range(2)]
        self.sm = rp2.StateMachine(1, pulses, freq=HZ, set_base=Pin(pin))

    def start(self):
        self.sm.restart()
        self.sm.put(self.PERIOD - 8)        # mov 1 + (x + 1) + set, set, 3, set = x + 8
        self.sm.active(1)
        print("NLP on")

    def stop(self):
        self.sm.active(0)
        for p in self.pins:
            p.init(Pin.IN, None)
        print("NLP off")


class Rmii:
    def __init__(self, pin=13):
        self.sm = rp2.StateMachine(0, dibits, freq=HZ, out_base=Pin(pin))
        self.dma, self.pin = rp2.DMA(), pin
        self.sm.active(1)

    def load(self, hexwords):
        """dibits, the first in bits 1..0 of each little-endian word; the last word must be 0: the wires rest low"""
        import binascii
        self.buf = bytearray(binascii.unhexlify(hexwords))
        print("RMII loaded %d" % len(self.buf))

    def go(self):
        self.dma.config(read=self.buf, write=PIO0_BASE + TXF0, count=len(self.buf) // 4, trigger=True,
                        ctrl=self.dma.pack_ctrl(size=2, inc_read=True, inc_write=False, treq_sel=0))
        print("RMII sent")

    def stop(self):
        self.sm.active(0)
        self.dma.active(0)
        self.dma.close()
        for k in range(2):
            Pin(self.pin + k, Pin.IN, None)
        print("RMII off")
