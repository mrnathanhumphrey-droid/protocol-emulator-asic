"""UART-tx under REAL contention -- lane 0 is the published UART-tx lane
beside four lanes doing real protocol work at their published rates.
(Variant "tgt" below is the base design; "tx2s" is the default build.)

The white-paper claim this image is for: "UART TX bit cells stay within R
cycles of their exact grid while the other lanes do real protocol work".
`uart_tx_busy_image.hex` (four lanes toggling every D* = 20 cycles) is a
STRESS load, not protocol work; this image replaces it with the shipped
builders, the same set `make_smoke_image.build_b3b("a")` assembles (there
the UART-tx sits on lane 3; here it is lane 0, as the claim names it).

THE LANES (60 MHz target clock, clock.per_rate / cycles_nominal):
  0  UART-tx 8N1, 115200 baud -- `uart_tx.lanes_headers`, T = 521 cycles,
     push-pull uo_out[0], TX queue 0. Byte for byte the plain image's lane.
  1  SPI master, 1 MHz (SCK period 2d, d = SPI_1MHZ_D = 30), MSB first,
     SCLK/MOSI/CS on uo_out[1..3], MISO uio[0], TX queue 1. One
     `pe_proto.SPI.transactions([(2, 1)])` frame: CS-, 2 bytes out, 1 in,
     CS+ -- the B3b master frame (an MB85RS64V-shaped READ).
  2  I2C Fast-mode 400 kHz, open-drain SCL uio[1] / SDA uio[2], TX queue 2:
     `pe_proto.i2c_fram_write` at the shipped d = D_FM_SHIPPABLE (87) and its
     shipped header -- START, address, data, ACK slots, STOP, loop.
  3  SPI target, 1 MHz external SCK, mode 0 (`pe_proto.SPITarget`, SCK
     uio[4], MOSI uio[5], CS uio[6], MISO uio[7]), TX queue 3, T_ext = the
     1 MHz clock's half period declared at assembly.
  4  UART-rx 8N1, 115200 baud -- `uart_rx.lanes_headers`, T = 521, RX on
     uio[3] (ARM on the start edge, 8 mid-bit SHIFTINs + stop sample).
Every lane is its shipped builder, unmodified but for the TX queue its SHIFTs
name (pe_asm ruling 1: one queue per shifting lane).

VARIANT "tx2" (lane 3 replaced): the SPI target is EDGE-PACED (delay-0 ARMs
released by the master's SCK) and no SPI-target image certifies today
(corpus_sptgt, sptgt_m0..m3, b3b_*: "no lateness certificate at B = 0", the
lane certificate's gap, not contention). "tx2" puts a SECOND UART-tx 8N1 at
115200 (T = 521) on uio[4], push-pull, TX queue 3 -- the same lane as lane 0,
pin moved -- so every neighbour is a lane the certificate covers.

VARIANT "tx2s" (THE DEFAULT; tx2 with the stop bit re-split): both UART-tx
lanes end `LEVEL high T - D2 ; REARM D2` with D2 = STOP_SPLIT = 64 instead of
D* = 20. The stop bit is still exactly T (frame unchanged on the wire); only
the REARM's release gap grows, from 20 to 64. Why: under "tx2" the 20-cycle
REARM gap is the one word short of the K6 gap premise (gap >= Rr + 3) on both
UART-tx lanes, and the window scheme rejects the image (lane 1 at B = 8);
with D2 = 64 the window scheme certifies and the premise holds on every word
of every lane (scratchpad uart_real.md, 12-20).

WHICH BOUND A CLAIM QUOTES (Nate 12-20): claims about this image use the lane
certificate's R (model/branch_budget.json: lane 0 R = 26 cycles, window
scheme, B = 8), the bound proved in Lean. pyRTA's r (test/
lane_response_bounds.json, r = 16 on lanes 0 and 3) is the INDEPENDENT
cross-check, and it is what the bench's V3-T layer judges against.

Usage:  python test/uart_tx_real.py <out.hex> [tgt | tx2 | tx2s]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "model"))
import pe_proto                                                  # noqa: E402
import uart_tx                                                   # noqa: E402
import uart_rx                                                   # noqa: E402
from make_smoke_image import (OP_SHIFT, SPI_1MHZ_D,               # noqa: E402
                              D_FM_SHIPPABLE)
from corpus import P_M_SCLK, P_M_MOSI, P_M_CS, P_M_MISO, P_SCL, P_SDA  # noqa: E402


def _on_queue(acts, q):
    return [tuple(a[:4]) + (q,) + tuple(a[5:]) if a[0] == OP_SHIFT
            else tuple(a) for a in acts]


P_TX2 = 4           # uio[4], push-pull: the second UART's TX (variant tx2)


def _second_uart_tx():
    """uart_tx's lane, byte for byte, moved from uo_out[0] to uio[4]."""
    txl, txh = uart_tx.lanes_headers(T=uart_tx.T_NOMINAL)
    acts = [(a[0], P_TX2 if a[1] == uart_tx.P_TX else a[1]) + tuple(a[2:])
            for a in txl[0]]
    return acts, (P_TX2,) + tuple(txh[0][1:])


VARIANTS = ("tgt", "tx2", "tx2s")
STOP_SPLIT = 64     # variant tx2s: the REARM's share of the stop bit, cycles


def _stop_split(acts, d2):
    """`LEVEL high T - D* ; REARM D*` -> `LEVEL high T - d2 ; REARM d2`."""
    from make_smoke_image import OP_LEVEL, OP_REARM
    out = list(acts)
    lv, rr = out[-2], out[-1]
    assert lv[0] == OP_LEVEL and lv[2] == 1 and rr[0] == OP_REARM
    T = lv[3] + rr[3]
    out[-2] = (OP_LEVEL, lv[1], 1, T - d2) + tuple(lv[4:])
    out[-1] = (OP_REARM, rr[1], rr[2], d2) + tuple(rr[4:])
    return out


def lanes_headers(variant="tx2s"):
    """({lane: actions}, {lane: header}, t_ext)"""
    if variant not in VARIANTS:
        raise SystemExit("variant must be one of %s" % (VARIANTS,))
    txl, txh = uart_tx.lanes_headers(T=uart_tx.T_NOMINAL)
    spi = pe_proto.SPI(P_M_MOSI, P_M_SCLK, P_M_CS, P_M_MISO, d=SPI_1MHZ_D,
                       order=pe_proto.ORDER_MSB)
    i2l, i2h, _ = pe_proto.i2c_fram_write(d=D_FM_SHIPPABLE, sda=P_SDA,
                                          scl=P_SCL)
    tg = pe_proto.SPITarget(mode=0, sck=4, mosi_pin=5)
    rxl, rxh = uart_rx.lanes_headers(T=uart_rx.T_NOMINAL)
    lanes = {0: _on_queue(txl[0], 0),
             1: _on_queue(spi.transactions([(2, 1)]), 1),
             2: _on_queue(i2l[0], 2),
             3: _on_queue(tg.program(), 3),
             4: rxl[0]}
    hdrs = {0: txh[0], 1: spi.header(), 2: tuple(i2h[0]), 3: tg.header(),
            4: rxh[0]}
    if variant in ("tx2", "tx2s"):
        a, h = _second_uart_tx()
        lanes[3], hdrs[3] = _on_queue(a, 3), h
        if variant == "tx2s":
            lanes[0] = _stop_split(lanes[0], STOP_SPLIT)
            lanes[3] = _stop_split(lanes[3], STOP_SPLIT)
        return lanes, hdrs, None
    # the target's T_ext is keyed {0: ...} by pe_proto (it assumes lane 0);
    # here the target is lane 3
    return lanes, hdrs, {3: tg.t_ext()[0]}


def build(variant="tx2s"):
    lanes, hdrs, t_ext = lanes_headers(variant)
    return pe_proto.image(lanes, hdrs, t_ext=t_ext)


def main():
    out = sys.argv[1]
    variant = sys.argv[2] if len(sys.argv) > 2 else "tx2s"
    img = build(variant)
    with open(out, "w", encoding="ascii", newline="\n") as fh:
        fh.write("\n".join("%02x" % b for b in img) + "\n")
    print("uart_tx_real[%s]: T=%d -> %s (%d bytes)"
          % (variant, uart_tx.T_NOMINAL, out, len(img)))


if __name__ == "__main__":
    main()
