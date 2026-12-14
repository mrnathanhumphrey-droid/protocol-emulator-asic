# The poset spec language — reference (DRAFT v0, for Wilson's ruling)

A **poset spec** says which wire events happen, in what order, and within what time bounds.
It is what the PIT emits after sniffing a bus (emitter v2), what the host compiler turns into a
chip program, and what the validator checks against the live bus (guiding doc, steps 4–6).

It extends the RPL spec of emitter v1 (`model/pit_emit.py`, Wilson 11-06 D1). **Every v1 spec stays a
valid v2 spec.** The pattern operators are Rapide's (LRM vol. 5, *Patterns*, §2.4), restricted
to the ones a chip or a host can check, plus vol. 5's `Timing` macro in its `during` form (§2.6).

## 1. File shape (v1, unchanged)

```
spec <name> is
  <statement> ;
  ...
end <name> ;
```
One statement per line, each ending in `;`. `--` starts a comment, which parsers drop. Real time
everywhere: bounds are in ns, and the target clock is applied by the compiler (v1 D1 change 1).

## 2. Grammar (EBNF)

```
spec        ::= 'spec' NAME 'is' { statement ';' } 'end' NAME ';'
statement   ::= v1_statement                       -- captured, partial, wire, crc, bus, '? unknown'
              | 'pattern' pattern [ timing | obligation ] { clause }
              | 'never'   pattern [ timing ] { clause }

pattern     ::= term { binop term }                -- one precedence level, left-associative (vol5 §2.1)
term        ::= event | '(' pattern ')' | repeat
binop       ::= '->'                               -- sequence            (vol5 §2.4.1)
              | '|>'                               -- immediate sequence  (vol5 §2.4.2)
              | '||'                               -- independence        (vol5 §2.4.4)
              | '~'                                -- join                (vol5 §2.4.3)
              | 'or'                               -- disjunction         (vol5 §2.4.5)
              | 'and'                              -- conjunction         (vol5 §2.4.6)
repeat      ::= '[' INT '->' ']' term              -- bounded iteration, '->' only (vol5 §2.4.8, bounded form)

event       ::= KIND '(' WIRE { ',' WIRE } ')'
KIND        ::= 'Rise' | 'Fall' | 'Edge'           -- raw pin events
              | 'Start' | 'Stop'                   -- I2C conditions on (sda, scl)
              | 'Frame' | 'Byte'                   -- decoded, on a data wire (v1's Frame)
WIRE        ::= 'uio' DIGIT                        -- v1's wire names

timing      ::= 'during' '(' TIME ',' TIME ')'     -- vol5 Timing macro, as v1 already parses
obligation  ::= 'within' '(' TIME ',' TIME ')' 'else' ( 'abort' | 'continue' ) [ 'nodrain' ]
                                                   -- a PROGRAM obligation (Wilson 11-15): its own
                                                   -- keyword, never `during` + else; one timing per statement
TIME        ::= NUMBER 'ns'
clause      ::= 'observed' INT                     -- the bound and the order were seen in INT instances
              | 'given' NAME                       -- the order holds only under a stated condition (v1 style)
              | 'source' ( 'data' | 'datasheet' STRING )
```

Dropped from vol. 5, with the reasons:
- **Placeholders and guards** (`(?x : T)`, `where`) need value matching. The chip validator's predicates are order, window, membership and integrity (guiding doc step 4), and none of them bind variables.
- **`union`** is redundant with `and` for checking.
- **Unbounded iteration**: the compiler needs a static instance count.

v1's stray `<` operator (in `_PAT`) is **not** in v2. It has no meaning in vol. 5. v1 text never emits it.

## 3. Meaning

**Events and their instants.** An event is an instance seen on the capture, stamped at the capture's resolution.

| kind | instant |
|---|---|
| `Rise(w)`, `Fall(w)`, `Edge(w)` | the sampled transition on `w` |
| `Start(sda, scl)`, `Stop(sda, scl)` | the `sda` transition while `scl` is high |
| `Frame(w)` | the first edge of a frame on data wire `w` (v1) |
| `Byte(w)` | the sample instant of the byte's last data bit |

Instances of one kind are numbered in time order: the 1st, 2nd, … instance.

**Operators.** These are checked on instance numbers, the way the validator's ordering predicate is: "the nth A before the nth B".

| pattern | holds when |
|---|---|
| `A -> B` | every instance of A is followed, later, by its matching instance of B |
| `A \|> B` | as `->`, and no other event *of the kinds this pattern names* falls between them (vol5's "no intervening event", scoped to the pattern's own alphabet: see the note below) |
| `A \|\| B` | both orders occur among the instance pairs (§4: only ever emitted when both were seen) |
| `A ~ B` | both occur; their order is not constrained |
| `A or B`, `A and B` | either / both of the sub-patterns hold |
| `[n ->] A` | n instances of A in sequence |

**A deliberate difference from vol. 5 (Wilson 11-12, ruling 4b).** In vol. 5, `A |> B` forbids any intervening event in the whole match set S. Here it forbids only events of the kinds the pattern itself names. On a sniffed bus, S is every edge on every wire, so vol. 5's reading would almost never hold, and nothing the PIT emits could use it. Read a v2 `|>` as "immediately, among the events this pattern talks about", never as vol. 5's `|>`.

**Timing.** `P during (lo, hi)` means: for every match of `P`, (last instant − first instant) ∈ [lo, hi]. Comparison uses the tolerance in guiding doc §7 step 6: ±J (J = 2 cycles), plus 1 sync cycle, plus the capture resolution, converted at the target clock. A bound tighter than ±J is refused by the compiler.

**Obligation: `A -> B within (lo, hi) else X`** (Wilson 11-15). `during` says what was *seen*; `within` says what the *program does*. The program waits for B after each A. If B comes by `hi`, the program continues on its success path; if not, it takes `else X`. A and B are single `Rise` / `Fall` events. A must be a transition our program makes (a LEVEL word on a wire the lowering drives). B must be on a wire the peer drives: B on a wire we drive is refused by name, since for our own outputs a window would constrain the delay we choose, not a wait. The `else` set is closed: `abort` and `continue`. A general handler (`else` jumping to user code) is not in v2; it is recorded on `V2_MASTER_LIST`.

**The lower bound.** `lo > 0` is the **program's** to catch unless the peer guarantees it. Without a `source datasheet "<part>"` clause, the compiler lowers the statement onto the chip's **window counter** (the WIN form, below), and an early B fires the window **EARLY**: the program takes `else X` and the host gets a window notice with its early bit set. With a registered datasheet the peer's guarantee stands in for the check, and the ARM-only form below is used. Either way, the bound `[lo, hi]` is also a WINDOW predicate in the check-set, so the validator checks an early B on the bus too.

**The WIN form (no peer premise; POS-1, 12-10).** Each A word becomes three: `WIN` (opcode 24: `lo` in ticks, the prescale, and B's pin and edge), then A's LEVEL, then a **windowed ARM** on B (ARM `count[2]`, `hi` in ticks in its delay). WIN opens the window and snapshots B before A moves its pin, so an edge anywhere from A to the arming is caught (the blind interval, Wilson 12-01). A moves D* later than in the plain lowering, never earlier. The ticks are solved from the window certificate (`lane_cert.win_problems`): the spec's `[lo, hi]` must lie inside the window's **certain hits**, rounded outward so a legal B is never flagged (OD-3). The prescale is the smallest whose 10-bit field holds `hi` (P2). A window narrower than the counter's band is refused by name (P3), and so is one where the ARM would be armed after `lo` ("window too tight"). The compile result states, per window, what the chip guarantees to flag: EARLY for a B up to one bound, LATE from another, with the band between them and the spec's own bounds. A fired window takes the ARM's timeout path exactly as below (`abort` halts the lane, `continue` retires to PC+1). `else abort` certifies with no premise: on its edge path a HIT cannot come before `lo`, so the certificate prices the ARM's successor from that (`lane_cert.win_edge_floors`). `else continue` certifies too (12-10): an early fire refetches the timeout path's no-op PC+1, late but driving nothing, so its drain is generated against the pin-touching words (the observable J, NopSplit), and each lane's branch-1 budget counts only the other lanes' refills, as the proofs' premise does. Checked by `run_poset_compile` C18. Checked by `run_poset_compile` C17 (read back from the image) and C18 and on the RTL by `test/run_within_mf.py` W5–W11 (B placed at the certificate's own bounds).

**How it lowers with a peer premise, onto the existing ISA.** After each A word, A's spacing becomes the ARM's lead `pre`, with timed no-ops (LEVEL on `PIN_NONE`) past D*. Then comes an ARM on B's pin and edge, with timeout T:
- **`else continue`**: a FALLTHROUGH ARM (`mod[1]`). An edge goes to PC+2; a timeout goes to PC+1, a no-op that runs into PC+2. PC+2 is the original next word, behind a join no-op when that word is a SHIFT, because a FALLTHROUGH edge path cannot start with one: it is refilled after the flush. It gets the generated **drain** on the same rules as `else abort` (Wilson 11-20): the drain goes on PC+2's delay (the edge path) and on PC+1's (the timeout path, where K6's swap drops PC+2 and it is refetched); `else continue nodrain` adds none and stamps UNCERTIFIED.
- **`else abort`**: a plain timed ARM. An edge releases the next word, after the **drain**: cycles the compiler adds to that word's delay so the lateness after the reactive release drains (Wilson 11-15). The drain is generated per window, never typed: the least value at which the certificate gives the lane J 1, cross-checked against its closed form (generated block below). `else abort nodrain` adds none and the image is stamped UNCERTIFIED with the reason. A `during` or `within` bound on the event after B that is shorter than the drain is refused: "the drain (N cycles) would push the next action past <bound>". A timeout **halts the lane**, and the hardware state afterwards is:
  - that lane's `live` and `armed` are cleared; the other lanes keep running;
  - the per-lane `l_timeout` sticky is set; the host has no readout for it;
  - the host sees status bit 3 (`ovr`) with bits 5 and 7 clear. It cannot tell which lane timed out, nor a timeout from another engine fault once one has also set `ovr`;
  - the lane's pins keep their last driven level. This is inferred from pin writes happening only on dispatch, and is still to be confirmed in simulation.

An unconnected B wire is routed to the lowest `uio` input that no word or parked header names. The compiler reports that route.

**Certification.** The lowered image goes through the same certificate as every image, and the compiler's `within` field says whether every ARM is armed before its B can be seen, using the certified lateness of the windowed image. A FALLTHROUGH ARM on any lane gets the USB lane's terms (the post-flush lateness floor on PC+2, the disarm cycle on PC+1). An uncertified window is a stamp; `--require-cert` refuses it.

**A peer premise in the certificate (Wilson 11-15).** A window's `source datasheet "<part>"` may carry the peer's guarantee into the certificate. The guarantee is that B is not seen before A + lo, so the ARM's successor comes at least that late after the ARM's release. The conditions:
- **The part must be registered** in `model/premises.py`, with an ID, its source, the source's SHA-256 (checked on every use) and the label "read".
- **The stamp records the premise ID.** A part that isn't registered, or whose source is missing or its SHA-256 differs, gets the image-only certificate, and the `within` field says "image-only".
- **The chip checks the premise too.** The same bound is a WINDOW predicate in the check-set, so a peer that breaks its datasheet is seen on the bus.

No peer datasheet is registered today. The compiler's lowering options are:
- `arm`: late (the default) or early, at A + D*;
- `drain`: cycles added to the first word on the edge path;
- `premise`.

Their effect on J per lane shape is generated by `host/poset/drain_table.py`.

<!-- gen:within_limits -->
**Limits of `within` on this target (60000000 Hz).** The ARM's timeout is its 10-bit delay field: at most 1023 cycles (17.05 µs) from the ARM's release, so a window whose `hi` needs more is refused with "unsupported: needs window counter (V2_MASTER_LIST)". The ARM must be armed before B can be seen: A's pin moves at its writeback, at least 2 cycles after A's release; B is seen at least 1 cycle(s) after it moves; the ARM is armed by its release + L + 4 (L its certified lateness). So the ARM's lead after A is pre = lo − 2 − L cycles, and pre must be at least D* = 20: **lo ≥ 22 cycles (366.7 ns) at L = 0**, or the window is refused as too tight. The deadline covers a B at hi seen late: T = hi + L_A + 4 + 2 − pre (L_A, A's certified lateness). **The drain after an `else abort` window** has the closed form head_slack 26 - 2 (ArmRetire: the next word is released at least that long after the ARM's writeback) - (the next word's delay - 1, the rebase cycle) = 5 cycles for a next word at D* = 20; the compiler's search (0..40 cycles: the ARM's own response 14 + head_slack) must agree with it. Every number here is the compiler's own constant or `proof_constants.json`'s.
<!-- /gen -->

**`never P`**: no match of `P` occurs. Validator verdicts are VIOLATION or ABSTAIN. "Conforms" means every armed check passed **on positive evidence** (guiding doc §5).

**Target rule: lanes sharing an image with the USB receive** (generated from `lean/JLane/proof_constants.json` by `gen_spec_doc.py`; never edit inside the markers):

<!-- gen:usb_coresident -->
**In an image using the USB receive, every other lane's per-action spacing is ≥ 57 cycles** (a branch's wait W counts as its spacing; every word reachable from the lane is checked). So a protocol lane that needs actions faster than 57 cycles (fast SPI, for instance) cannot share a chip image with the USB receive. Why: with the USB program co-resident, another lane's writeback can come up to R = 24 cycles after its release (14 without the USB lane). R is certified, not typed: `model/lane_cert.py` evaluates `RespSpan.wb_close_span` on the USB program -- the USB lane's re-anchor can bring its next release as close as 3 + ⌊d/2⌋ cycles (23 at d = 40), its FALLTHROUGH flush path raises its worst response, and its disarm cycles count as idle -- and `model/gen_cert_constants.py` writes it to `proof_constants.json`. The USB lane may also take the slower refill path (branch 1) at most 2 times in any 31-cycle window, each costing another lane's refill 4 cycles (budget B = 8). The no-stall theorem (`usb_nostall`) then needs d ≥ R + 25 + B = 57 on every co-resident lane (Wilson 11-13; R certified, Wilson 11-14). The compiler refuses a program that breaks this, by name; the A2 certificate records the threshold.
<!-- /gen -->

## 4. What the PIT is allowed to emit (inference rules, guiding doc step 6)
- `->` when A preceded B in every one of n ≥ 1 observed instance pairs. The statement carries `observed n`, and its confidence is the rule of three (3/n), stated in the clause and never rounded up.
- `||` only when **both** orders were observed. Otherwise the order stays `->` with `observed n` ("ordered-as-observed").
- **Every bound the PIT emits is `observed`**: `during (min seen, max seen)`. A datasheet bound is `source datasheet "<part>"`, written by a person, never by the PIT.
- Unknowns stay v1's `? unknown <field> -- <reason>;` lines. Nothing is inferred on the host.
- **Never `within` or `else`.** A fail path is never observed, so these are written by a person, as `source datasheet` is.

## 5. Examples (the golden model's three known buses)

```
-- SPI: chip select falls before the first clock edge (the "lead" time)
pattern Fall(uio3) |> Rise(uio1) during (83.3 ns, 2083.3 ns) observed 37;
-- I2C: START before the first SCL fall (t_HD;STA), and before the first data byte
pattern Start(uio2, uio1) |> Fall(uio1) during (600.0 ns, 900.0 ns) observed 12;
pattern Start(uio2, uio1) -> Byte(uio2) observed 12;
-- UART: the start bit before the byte's last data bit. Frame, not Fall: a raw Fall(uio0) also
-- matches the data bits' falling edges inside the frame, so `Fall(uio0) |> Byte(uio0)` does not hold
pattern Frame(uio0) |> Byte(uio0) during (30000.0 ns, 31000.0 ns) observed 64;
```
These numbers are **placeholders that show the shape**. The golden model generates the real ones (operating rule: numbers are generated, never typed).

## 6. Open decisions (for Wilson)
1. **The event vocabulary.** A closed set (above, 7 kinds), or open, with the kinds declared in the spec? Closed keeps the compiler and the validator total. **Recommend closed for v2.**
2. **`|>` scoped to the pattern's own alphabet.** vol. 5 scopes it to the whole match set S, which on a sniffed bus is every edge on every wire, so the pattern would almost never hold. **Recommend the pattern's alphabet.**
3. **Placeholders and guards dropped** for v2, as above.
4. **`observed n` on every inferred statement**, with the rule-of-three confidence in the clause.
5. **Instance matching for `->`:** nth-to-nth (the validator's ordering predicate). The alternative is Rapide's "some match exists", which is weaker and isn't checkable causally. **Recommend nth-to-nth.**
