# i2c_target.py -- the Pico 2 as an I2C TARGET for HW-2 row 3's faults ("then the Pico as an I2C
# slave: NACK, clock stretching"). MicroPython 1.29 (machine.I2CTarget, rp2), RP2350.
# Desk-written 12-11, NOT YET RUN: check `import machine; machine.I2CTarget` exists on the Pico's
# build first (it is in MicroPython from 1.25 on, rp2 port).
#
# It emulates the MB85RC256V's protocol (7-bit address 50h, a 2-BYTE memory address, auto-increment)
# with machine.I2CTarget(mem=..., mem_addrsize=16), so the `i2cfram` config (fpga/bench/switchboard/
# progs/i2cfram) runs UNCHANGED against it: the write of 4 fresh bytes at 0010h and the read-back.
# MODES:
#   'ok'       the memory target: the chip's part judge must PASS (read == written)
#   'nack'     the target answers address 51h instead: every ACK slot reads NACK -> the part judge
#              must be RED (the fault: "an absent / wrong-address device is seen")
#   'stretch'  an IRQ handler that holds SCL low ~50 us at every address match and every byte
#              (the RP2350 stretches while its handler runs): the chip's clocked shifts park on the
#              observed SCL rise -> the part judge must PASS, and the DSLogic shows the stretches
# WIRING (sheet `i2cfram`, with the Pico in place of the FRAM breakout): J11 B20 (SCL) -> Pico GP5
# (I2C0 SCL, pin 7, left row 8); J11 A20 (SDA) -> Pico GP4 (I2C0 SDA, pin 6, left row 7); 4.7k from
# SCL and from SDA to J11 pin 2 (3V3: the board's rail, never the Pico's 3V3 -- rule S1); Pico GND
# to J11 pin 1.
# RUN:  mpremote connect COM4 cp fpga/bench/pico/i2c_target.py :i2c_target.py
#       mpremote connect COM4 exec "import i2c_target; i2c_target.main('stretch', 60)"
#       then `bench.py run COM6 fpga/bench/switchboard/progs/i2cfram/config.json ...`
import time
import machine
from machine import Pin

ADDR = 0x50
STRETCH_US = 50


def main(mode="ok", seconds=60):
    mem = bytearray(32768)
    for i in range(len(mem)):
        mem[i] = (i ^ (i >> 8) ^ 0x96) & 0xFF            # unlike any written data (as the sim model)
    addr = ADDR + (1 if mode == "nack" else 0)
    t = machine.I2CTarget(0, addr, mem=mem, mem_addrsize=16, scl=Pin(5), sda=Pin(4))
    n = [0]
    if mode == "stretch":
        def irq(i2c):
            n[0] += 1
            time.sleep_us(STRETCH_US)                    # SCL held low while this runs
        t.irq(irq, machine.I2CTarget.IRQ_ADDR_MATCH_READ | machine.I2CTarget.IRQ_ADDR_MATCH_WRITE
              | machine.I2CTarget.IRQ_READ_REQ | machine.I2CTarget.IRQ_WRITE_REQ, hard=True)
    print("I2C-TARGET mode %s at %02Xh for %d s" % (mode, addr, seconds))
    time.sleep(seconds)
    print("I2C-TARGET done: mem[0010h..0013h] = %s, %d IRQs" % (bytes(mem[0x10:0x14]).hex(), n[0]))
    t.deinit()
