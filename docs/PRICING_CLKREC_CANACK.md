# Pricing: clock recovery + the CAN ACK slot (agent 2, 2026-12-01)

> **STATUS: E11 partial.** Clock recovery and the CAN ACK deadline are priced here; the window counter is not (no design yet). Section 4's three questions RULED 12-01 (SJW d/4, form A, 500 k / 40 m). Not yet coded into `lane_cert` / Lean -- that waits on his answers. Numbers: `model/price_clkrec_can.py`.

The prices the 11-26 ruling asks for **before** the RTL lands (ruling item 3), against agent 1's
design draft `ProtocolEmulator_internal/v2/v2_batch_clockrec_canack_design.draft1.md`:

1. the recovered receive's lane-certificate terms: jitter and drift tolerance between re-anchors;
2. the CAN ACK slot's reflex deadline: CRC check → ACK bit.

Engine constants come from `lean/JLane/proof_constants.json` and `model/lane_cert.py`:

- D\* = 20, R = 14 alone and 24 co-resident with USB;
- `reanFloor d = 3 + ⌊d/2⌋`;
- pin sync spread 1 cycle (SYNC 1..2);
- the re-anchor guard, 2 cycles (`rean_cap` drops an edge when the next release is due within one cycle).

Board and bus values are **premises**: the program declares them, as with `source datasheet`. The
defaults used below are marked [premise]. The script is `price_clkrec_can.py`, and every number
here is its output at 60 MHz.

## 1. Recovered receive: drift and jitter between re-anchors

**Model.** A re-anchor on an edge sets the lane's next release to the edge's cycle + d/2. The k-th
sample after that edge is off the bus bit's middle by `c + k·d·ε`:

- `c` is the static jitter: sync spread (1 cycle), the `⌊d/2⌋` floor at odd d (½), and in NRZ mode
  the transceiver's edge-polarity asymmetry `a` [premise, 25 ns = 1.5 cycles];
- `ε` is the relative rate mismatch between the bus and our clock, both ends together.

The sample is good while the error stays inside the usable half-bit
`H = d/2 − guard − sync spread − a` (− ½ at odd d). The guard side matters too: an edge has to
arrive ≥ 2 cycles before the next release, or it is dropped.

**Term (NRZ mode, every edge re-anchors).** Let N be the longest edge-free run in bits. N is a
premise of the program, as the USB lane's N = 7 (bit stuffing) already is.

    tolerance:  N · d · ε  ≤  H        →   ε_max = H / (N·d)

This generalizes `lane_cert`'s `rean_drift` (USB: 7 bits) from the USB lane to every lane in the
lane mask. ε_max in %, with a = 1.5 cycles:

| bit rate | d | N=5 | N=6 | N=7 | N=10 |
|---|---|---|---|---|---|
| 125 k | 480 | 9.81 | 8.18 | 7.01 | 4.91 |
| 250 k | 240 | 9.62 | 8.02 | 6.88 | 4.81 |
| 500 k | 120 | 9.25 | 7.71 | 6.61 | 4.62 |
| 1 M | 60 | 8.50 | 7.08 | 6.07 | 4.25 |

**Term (CAN mode: hard sync at SOF, then recessive→dominant only, clamped by SJW).** Polarity
asymmetry drops out, because only one edge direction is used. Under stuffing, recessive→dominant
edges are at most 10 bits apart (5 dominant + 5 recessive). The clamp absorbs the whole phase error
at each edge iff `10·d·ε ≤ SJW`, and before the edge the error has to fit H:

    ε_max = min(SJW, H) / (10·d)

ε_max in %:

| bit rate | d | SJW = d/8 | **SJW = d/4** | SJW = d/2 − 3 |
|---|---|---|---|---|
| 125 k | 480 | 1.25 | **2.50** | 4.94 |
| 250 k | 240 | 1.25 | **2.50** | 4.88 |
| 500 k | 120 | 1.25 | **2.50** | 4.75 |
| 1 M | 60 | 1.17 | **2.50** | 4.50 |

The proposed must-fire `M_RECV_NO_REANCHOR` claims ±1.5 % at 500 k. That needs SJW ≥ 18 cycles.

**Lean on SJW: d/4, computed per lane from the head word's own d** (`u_half >> 1`, next to the
existing `u_half`).

- It needs no new config field and no encoding.
- It gives 2.5 % at every bit rate. ISO 11898-1's node tolerance is ≤ 1.58 %, so that's covered with
  margin, and so is the ±1.5 % must-fire.
- A clamp at d/4 still rejects a mid-bit glitch, which would land about d/2 away from the expected
  edge. SJW = d/2 − 3 would let a glitch pull the sample.

This is the cost the ruling asked to have reported: the polarity select plus a ±d/4 clamp on the
re-anchor delta.

**What this assumes of the RTL** (for agent 1; each item is a sentence in the RTL comment):

- (a) the CAN-mode re-anchor moves the release by the delta from its expected position, clamped to
  ±SJW; it does not jump to edge + d/2;
- (b) the SOF hard sync is unclamped;
- (c) the guard and the registered capture are bundle 3's, per lane;
- (d) the NRZ mode is bundle 3's rule unchanged, on each masked lane.

**R does not move at CAN rates.** A re-anchoring lane can bring its next release as close as
`reanFloor d`, and that is ≥ D\* iff d ≥ 34. Every CAN rate has d ≥ 60, and the floor at 500 k is
63, so a recovered lane's spacing never drops below D\* and the certified R (14 / 24) stands.

A recovered receive at d < 34 (≥ 1.77 Mbit/s) would compress spacing below D\*. `lane_cert` should
refuse that image until R is re-certified on it. **This is a rule to add, not a figure that moves.**

## 2. The CAN ACK slot: reflex deadline

**Shape.**

1. The CRC's 15 bits arrive as one CAN-mode SHIFTIN (with any stuff bit after the last).
2. `BRANCH_BIT CRC15_OK`.
3. `LEVEL` dominant for d at the ACK slot.
4. `LEVEL` recessive.

`CRC15_OK` is the combinational compare (as `usb_crc_ok`), read at the branch's dispatch. A lane's
words retire in order, so the branch always sees the last CRC bit. Releases are absolute (stored
timestamp + delay), so lateness doesn't accumulate along the chain.

**Chain spacing.** From the last CRC sample to the slot start is 1.5 T. `BRANCH_BIT` and `LEVEL` need
2·D\* = 40.

| bit rate | 1.5 T | fits 2·D\*? | delimiter sampled between (0.5 T left)? |
|---|---|---|---|
| 125 k | 720 | yes | yes (240) |
| 250 k | 360 | yes | yes (120) |
| 500 k | 180 | yes | yes (60) |
| 1 M | 90 | yes | **no (30 < 40)** |

**Shape rule:** the branch comes right after the CRC SHIFTIN. The delimiter sample is optional and,
at 1 M, impossible between the branch and the ACK. The draft's order (CRC, delimiter, branch, ACK)
works only at d ≥ 80.

**Deadline.** Our dominant must reach the transmitter inside its window from the delimiter's sample
point to the ACK slot's sample point, which is one bit long. The engine-owned terms are:

- `L`: the certified lateness of the ACK `LEVEL` on the CAN lane. The pin moves at writeback, in
  [release + 2, release + L]; L = 14 alone, 24 with USB.
- `e = 1 + 11·d·ε`: phase error at the slot. The slot starts ≤ 11 bits after the last
  recessive→dominant resync: up to 10 in the CRC tail, plus the delimiter.

The board terms [premise] are:

- the round trip `rt = 2·t_loop + 2·5 ns/m · length`, with t_loop = 255 ns per node (ISO 11898-2
  max);
- the transmitter's sample point `sp`;
- the output register (1 cycle).

There are two forms:

- **A, never early anywhere:** release at our slot estimate + e. Needs `2e + L + 1 + rt ≤ sp·T`.
- **B, centred in the transmitter's window:** needs `4e + (L − 2) + 1 + rt ≤ T`.

Longest bus in metres, at t_loop = 255 ns:

| bit rate | ε | L=14, A sp .75 | L=14, A sp .875 | L=14, B | L=24, A sp .75 | L=24, A sp .875 | L=24, B |
|---|---|---|---|---|---|---|---|
| 125 k | 0.5 % | 432 | 532 | 544 | 416 | 516 | 528 |
| 125 k | 1.5 % | 256 | 356 | 192 | 240 | 340 | 176 |
| 250 k | 0.5 % | 176 | 226 | 232 | 160 | 210 | 216 |
| 250 k | 1.5 % | 88 | 138 | 56 | 72 | 122 | 40 |
| 500 k | 0.5 % | 48 | 73 | 76 | 32 | 57 | 60 |
| 500 k | 1.5 % | 4 | 29 | — | — | 13 | — |
| 1 M | any | — | — | — | — | — | — |

(— = no bus length works.)

**Findings.**

- **The ACK budget binds, not the receive tolerance.** At 500 k with a 0.5 % bus, the ACK reaches
  48–76 m alone and 32–60 m co-resident with USB. At the must-fire's ±1.5 %, it reaches ≤ 29 m.
- **1 Mbit/s ACK is out with 255 ns transceivers**, under either form. Form B at 1 M, ε 0.5 %,
  L 14, 10 m needs t_loop ≤ ~200 ns. The outward description should name the rates and bus lengths
  the certificate covers.
- **Co-residence with USB costs 10 cycles of ACK budget** (L 14 → 24), i.e. ~16 m at 500 k. That
  belongs in the USB + CAN concurrent scenario the ruling asks for.

**Certificate term** (`lane_cert`, per image): the program declares bit rate, `sp`, `t_loop`, bus
length and ε (source datasheet). The check is form A by default (form B only by ruling): the ACK
`LEVEL`'s certified L on the CAN lane must satisfy the inequality, else the image is refused by name.
This needs one must-fire: an image whose declared bus is 1 m too long is refused.

## 3. Lean / A2 cost

- **`ReanFloorModel` per masked lane.** The USB lane's named hypothesis `reanFloor d ≤ dly`
  (UsbLane) becomes a premise over the lane mask. The `run_rean_floor` sweep extends to one masked
  lane per config.
- **`can_rx` stuffing bound** `n + ⌊(4+n)/5⌋`, beside `usb_rx`'s `n + ⌊(5+n)/6⌋`. It's a small
  arithmetic lemma plus the new dispatch kind in `pe_isa.DISPATCH_KINDS` / `progress.vh`.
- **The tolerance and ACK inequalities** are arithmetic premises, gate-checked the way `rean_drift` is
  today. No new engine theorem: releases are absolute, and lateness is the existing certified L.

## 4. RULED (Wilson 12-01)

1. **SJW = d/4 per lane, from the word's own delay: accepted.** Add a must-fire showing a mid-bit glitch is rejected (agent 1, RTL).
2. **ACK deadline: form A, accepted.** The chip never drives dominant before the slot, at any node (agent 1, RTL).
3. **Envelope: 500 kbit/s up to 40 m, running alone**, for the certificate and the ISA table wording; 1 Mbit/s stated as out of scope with 255 ns transceivers (certificate, after the lock).

The questions as asked:

## 4a. (was) Open, for Wilson

1. **SJW = d/4 per lane (my lean, above), or another value.**
2. **ACK form A or B.** My lean is A. It never drives before the slot at any node, and needs no
   per-node distance reasoning. B buys ~25–50 % more bus at 0.5 % but relies on every other node's
   delimiter sample being early enough.
3. **Covered envelope.** Do the outward description and the must-fires name 500 k / ≤ 40 m (alone)
   as the reference point, with 1 M out at 255 ns transceivers?
