import sys
import chip, pe_isa as I
import sdlib as S
from sdlib import P, CMD, DAT, CLK, T, DS, WL, RXPH, TXPH

def run(name, fn, cycles=80000, pins=S.PINS, pushes=()):
    def lane0(first):
        p = P(first); fn(p); p.park(); return p.w
    img = chip.build({0: (S.H_CMD, lane0), 1: (S.H_CLK, S.clock_lane)})
    pr = chip.check(img)
    r = chip.run(img, pins, pushes=pushes, cycles=cycles)
    print(name, "->", r.data.hex(), r.status, pr or "")
    return r

def cmd08(p):
    p.level(CMD, 1, T + TXPH); p.nop(3000)
    p.command(0, 0); p.level(CMD, 1, 1000); p.nop(1000)
    p.command(8, 0x1AA); p.release(CMD, RXPH - TXPH)

def a(p):
    p.nop(1000); p.add(I.act_shiftin_timed(CMD, T, 8), 0)
def b(p):
    p.nop(1000); p.rx(CMD, 3)
def c(p):
    p.nop(1000); p.wait_high(CMD); p.add(I.act_shiftin_timed(CMD, T, 8), 0)
def v1(p):
    cmd08(p)
    for _ in range(9): p.add(I.act_shiftin_timed(CMD, T, 8), 0)
def v2(p):
    cmd08(p); p.wait_low(CMD); p.rx(CMD, 6)
def v3(p):
    cmd08(p); p.add(I.act_arm(CMD, 0, 0, half=True), 0); p.rx(CMD, 6)
def v4(p):
    cmd08(p); p.nop(1000); p.add(I.act(I.OP_READBIT, CMD, 0, 200), 0); p.nop(200)
    for _ in range(8): p.add(I.act(I.OP_READBIT, CMD, 0, 200), 0)

def sweep():
    for ph in (40, 45, 50, 60, 100, 160, 170, 180, 190, 200):
        S.RXPH = ph
        r = run("RXPH %d" % ph, lambda p: (cmd08x(p), p.response(6)))

def cmd08x(p):
    p.level(CMD, 1, T + TXPH); p.nop(3000)
    p.command(0, 0); p.level(CMD, 1, 1000); p.nop(1000)
    p.command(8, 0x1AA)

def main(which):
    if which == "sweep":
        return sweep()
    for name, fn in (("v1", v1), ("v2", v2), ("v3", v3), ("v4", v4)):
        if which in ("all", name):
            run(name, fn)
