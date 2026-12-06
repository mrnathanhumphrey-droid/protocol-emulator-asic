# Pricing: clock recovery + the CAN ACK slot (agent 2, 2026-12-01)

> **STATUS (12-06, DEF-16):** Clock recovery and the CAN ACK deadline are priced here (sections 1-2, ruled 12-01 in section 4); the window counter is priced in section 5, derived from the RTL. All three are **coded into `lane_cert`** and gated (`gate_lane_cert` checks 28-30, section 6). Lean: not yet. **Open: the RTL's SJW is a fixed 15 cycles, not the ruled d/4** (section 6). Numbers: `model/price_clkrec_can.py` (sections 1-2) and `lane_cert` (all).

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

## 5. The window counter (agent 1, 12-06)

Derived from the RTL (`src/pe_engine.v` at `f176fd5`; line numbers below are that file's). No
new must-fire in the RTL: `test/run_window.py` already covers the verdicts. Tiers: **[RTL l.N]**
is read from that line; **[measured]** is a `run_window` number; **[certified]** is a proof
constant; **[derived]** follows from the lines cited.

**WIN's dispatch and release.** WIN (opcode 24) is an ordinary timed word with no pin effect
(`OP_WIN: ;` [RTL l.4954]). It is not held, so its dispatch kind is `other`, one dispatch
(`pe_isa.dispatch_max("other")` = 1). Its writeback adds its delay field to the timestamp, like
any word (`a_dly_wb = a_dly` [RTL l.2439-2441]; `pe_isa.dispatch_delay`). lo rides in
{count, q, pinb} and never touches the delay.

**The window opens at WIN's writeback t_W:** count := 0, lo, the prescale, and B's snapshot
(`pin_in` at t_W) [RTL l.5983-5989]. From then the count ticks once per prescaled tick and
saturates at 1023 [RTL l.6004-6014]. The prescaler `win_pre` is one free-running 12-bit counter
shared by every lane [RTL l.5791], so its phase is unrelated to t_W. **[derived]** For P ∈ {1, 16,
256, 4096}, the count at cycle c is

    count(c) ∈ { ⌊m/P⌋, ⌈m/P⌉ },   m = c − t_W − 1

which is exactly m at x1. `run_window`'s top-of-range derivation (count = k one cycle after the
k-th tick) is the same rule, and was measured to the cycle at hi = 1023, x4096 **[measured,
run_window_top]**.

**B is seen 1-2 cycles after it lands.** `pin_in = uio_q1`, `rise = q1 & ~q2` (`src/project.v`
l.305, 333, 343): a pin edge at x is seen at c ∈ [x + 1, x + 2] (SYNC 1..2, as lane_cert). Only
uio pins are seen; the uo_out bank reads low.

**The verdicts.** The windowed ARM is armed at its writeback t_A. It reads the edge from t_A + 1
(`arm_on = l_armed`, registered [RTL l.1715]). Every case:

| B seen at c | verdict | RTL |
|---|---|---|
| c ≤ t_W | **unseen**: B's snapshot already holds it. If B rests at the target, no edge ever comes, so it reads LATE at hi | l.5987, l.5032 |
| t_W < c ≤ t_A (the **blind interval**) | **EARLY** at t_A + 1, via B's snapshot (`w_pe`), unless the count has already reached hi (then LATE). A B that toggles out and back inside the interval is invisible | l.5032, l.1745 |
| c ≥ t_A + 1, count(c) < lo | **EARLY**, at c | l.1733, l.1745 |
| c ≥ t_A + 1, lo ≤ count(c) < hi | **hit**: the edge path, the window closes | l.1749, l.5998 |
| no edge before count reaches hi | **LATE**, at the first armed cycle with count ≥ hi; it beats an edge in the same cycle | l.1740, l.1749 |

A fired window sets the timestamp to `now` [RTL l.3131, l.5991] and clears the no-timeout bit, so
the next pick takes the ARM's own timeout path: PC+1 for FALLTHROUGH, a halt for a plain ARM.
**[derived]** That path's successor can come one cycle earlier than a plain edge's
(`now` ≥ t_A + 1 ≥ release + 3, against the edge's release + 4). That is `lane_cert.WIN_FIRE_FLOOR`.
A windowed ARM's delay field is hi in ticks, never a cycle count, so `upper_gaps` gives no upper
bound for it.

**The blind interval.** With the words released T_W (WIN) and T_A = T_W + gap (gap = WIN's delay,
plus A's when A's LEVEL sits between them), each written back in [release + 2, release + R]:

    t_A − t_W ∈ [Bmin, Bmax] = [ max(gap + 2 − R, 3·n), gap + R − 2 ]

Here n is the number of dispatches from WIN to the ARM (one per word, 3 cycles each), and R is the
lane's writeback bound: **[certified]** R_base = 14 alone, usb_other_R = 24 with a USB program
co-resident (section 2's L). At zero lateness this is gap + 2. With the ARM reading from t_A + 1,
the first judged cycle is about **delay + 3** after WIN's writeback, as the WIN comment says.

**What the certificate may state, in x = cycles after t_W at which B lands on its pin**
(`lane_cert.win_verdict_bounds`):

- **certain hit:** x ∈ [ max(lo·P, Bmax), (hi − 1)·P − 1 ]. Both seen cycles and both count
  values are inside [lo, hi), and the edge is seen after the arming.
- **certain EARLY:** x ∈ [ 0, max((lo − 1)·P − 1, Bmin − 2) ]. The edge is either in the blind
  interval for sure, or seen while the count is < lo for sure.
- **certain LATE:** x ≥ hi·P, or no edge. LATE fires at t_W + [max(Bmin + 1, (hi − 1)·P + 2),
  max(Bmax + 1, hi·P + 1)].
- **the band between** (P − 1 cycles of tick phase plus 1 of sync, on each side) is either
  verdict. No certificate states it.

**Anchored on A** (the stimulus LEVEL; its pin moves one cycle after its writeback, through the
output register **[measured: run_window, WIN after A writes back at A + GAP − 1]**), let
Δ = A's pin edge − t_W:

- Δ ∈ [oA + 3 − R, oA + R − 1], where oA is A's release minus WIN's release.
- The lane retires in order, so Δ ≥ 4 when A comes after WIN, and Δ ≤ −2 when A comes before it.
- A peer delay y after A gives x = y + Δ. The certain regions shift by Δmin / Δmax, whichever is
  worse.

**WIN, A, ARM** sees every edge after A (Δ > 0). **A, WIN, ARM** leaves A … t_W unseen, so it can
claim no EARLY for y < −Δmin. That is pe_isa's placement note, priced.

Worked numbers (`run_window`'s own images, R 14):

| image | P | lo | hi | certain EARLY (y after A) | certain hit | certain LATE |
|---|---|---|---|---|---|---|
| WIN, A, ARM | 1 | 100 | 300 | [0, 65] | [91, 265] | ≥ 291 |
| A, WIN, ARM | 1 | 100 | 300 | [31, 105] | [131, 305] | ≥ 331 |
| A, WIN, ARM | 16 | 10 | 30 | [31, 150] | [191, 470] | ≥ 511 |
| A, WIN, ARM | 256 | 2 | 5 | [31, 262] | [543, 1030] | ≥ 1311 |
| A, WIN, ARM | 4096 | 2 | 4 | [31, 4102] | [8223, 12294] | ≥ 16415 |

Every early / inside / late delay `run_window` simulates (`DLY`) falls in the matching column.
`gate_lane_cert` check 30 asserts this.

**Refusals** (`lane_cert.win_problems`, each by name):

- **armed after the window can close** (Bmax > (hi − 1)·P): a blind-interval edge could read LATE.
- **no declared window.** The program declares `accept (a, b)`, `early_before e` and
  `late_after l`, anchored on A or on WIN. Each claim must lie inside the matching certain region;
  one cycle outside is refused.
- **an EARLY claim on edges before WIN's writeback.**
- **B on a uo_out pin.**
- **a windowed ARM on a live USB lane**: its L is the USB certificate's per-word lateness, which
  is not priced here.

**What this does not price.** The window is clocked from t_W with the lane's writeback bound R.
That bound is the on-time word's, as section 2 takes it for the ACK. A lane whose own head-late
certificate gives lateness > 0 at WIN or at the ARM widens Bmax and Δ by that lateness, and this
version does not add it.

## 6. Coded into lane_cert (DEF-16, agent 1, 12-06)

`model/lane_cert.py`, `v2_problems(img, decl)`, is called from `full_report`, so it fails closed:
a word that needs a premise and has none is refused by name. The premises are declared by the
program, in the style of `source datasheet` (`decl`, documented at the block). A source that
resolves to a registered, stamp-usable datasheet (`model/premises.py`) is recorded as that
premise; any other source is recorded "image-only".

| check | formula | source |
|---|---|---|
| recovered receive below D* | refuse d < `rec_d_min()` = 34, the least d with reanFloor d ≥ D* | section 1 |
| NRZ tolerance | eps ≤ H / (N·d), H = d/2 − 2 − 1 − a (− ½ at odd d), N and a declared | section 1; `drift_cycles` is the one drift term, and USB's `rean_drift` is now `rean_drift(bit, 7, TLDRATE)` |
| CAN tolerance | eps ≤ min(SJW, H) / (10·d), SJW = min(d/4, the RTL's CAN_SJW) | section 1, section 4 |
| CAN ACK | the branch directly after the CAN receive; 1.5 T ≥ 2 D*; release off = W − ⌈d/2⌉ ≥ e (never early); off + e + L + 1 + rt ≤ sp·T | section 2, form A |
| window | section 5 | section 5 |

The formulas reproduce sections 1-2's tables exactly, and check 28 / 29 assert that:

- NRZ 4.62 / 6.07 / 9.81 %;
- CAN 2.50 % at d/4;
- the longest ACK bus 48 / 73 / 32 / 57 m.

The ACK at the ruled envelope (500 k, 40 m, alone, ε 0.5 %, sp 0.75) certifies. Form A certifies
up to 48 m, and 49 m is refused.

**⛔ SJW as built is not as ruled.** `src/pe_engine.v` clamps the CAN re-anchor to the fixed
parameter `CAN_SJW = 15` (l.533, l.3251), not d/4 from the word. The certificate prices the
silicon:

| bit rate | ε_max with SJW 15 | ruled (d/4) |
|---|---|---|
| 1 M | 2.50 % | 2.50 % |
| 500 k | 1.25 % | 2.50 % |
| 250 k | 0.62 % | 2.50 % |
| 125 k | 0.31 % | 2.50 % |

At 500 k that is below the ±1.5 % `run_can` simulates (it passes on its own frame; the certificate
prices the 10-bit worst case, which that frame may not reach) and below ISO 11898-1's 1.58 %. The ruling's d/4 needs the RTL
change (`u_half >> 1`, section 1). Until then the certificate states 1.25 % at 500 k.

**Built, switched off: `DEF16_GAPS`.** `word_gaps` still prices a recovered or CAN bit at
min(d, reanFloor of the USB bit). That is wrong both ways:

- at d < 34 it over-claims the spacing;
- at d > 40 it under-claims it.

It also leaves out CAN's stuffed dispatches, and gives a windowed ARM the plain edge floor 4
instead of 3. The fix is in `word_gaps` behind `DEF16_GAPS = False`. Turning it on moves
`model/branch_budget.json`:

- ccan_f1 and crecv_lane1: the other lanes' R goes 17 → 14;
- the cwin_* images (already uncertified): lane 0's lateness goes 105 → 126, and cwin_nowin's
  185 → 187.

So it lands with the record regenerated.

**Open in the stamp path.** `cert_stamp` (through `pe_asm.compute_j`) certifies a recovered
receive at d = 24 or 33 (J = 1, d_min = d), because it never sees the re-anchor floor.
`lane_cert` refuses those images (check 28, M_LC_REC_D33), but the stamp does not call
`v2_problems`. Closing this needs `cert_stamp` to call it.
