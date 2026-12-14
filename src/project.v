/*
 * Copyright (c) 2026 Nathan Humphrey
 * SPDX-License-Identifier: Apache-2.0
 *
 * TOP -- the pin banks, the mode control, the program loader, the readback
 * serialiser, and the SPI-target MISO release path.
 *
 * ⛔⛔ BUILT WITH NO REFERENCE TO ANY OTHER COMPETITION ENTRANT'S REPOSITORY OR
 * PULL-REQUEST CONTENT (the S2 quarantine covers the engine, not only the PDN).
 *
 * =====================================================================
 * THE TWO BANKS, AND WHY THE SPLIT IS BY ELECTRICAL CLASS
 * =====================================================================
 * `uo_out` is output-only AND ALWAYS DRIVEN. `uio` has an enable. So the split
 * is not by DIRECTION -- on that axis an SPI target's MISO is just "an output"
 * and lands on `uo_out`, which is exactly the error the pin table used to
 * contain. The question is whether a pin must be able to STOP DRIVING:
 *
 *   push-pull output      drive 0 and 1            -> either bank
 *   input                 not drive at all         -> uio
 *   open-drain (I2C)      release, pull-up wins    -> uio ONLY
 *   tri-state target MISO release, another target  -> uio ONLY
 *                         drives the shared line
 *
 * ⭐ Primary evidence for the last row is the part this demo writes: MB85RS64V's
 * own pin table says that with CS high the device "is in deselect (standby)
 * status and SO becomes High-Z".
 *
 * MAP:  pin index 0..7   -> uio[0..7]
 *       pin index 8..11  -> uo_out[0..3]   (the push-pull protocol outputs)
 *       uo_out[4..6]                       (the 3-pin serial host view)
 *       uo_out[7]                          (spare -- PUSH-PULL ONLY)
 * ⛔ `uio` is EXACTLY FULL at 8 of 8. The one spare `uo_out` pin can absorb
 *    another push-pull output and NOTHING ELSE: the constraint moved banks when
 *    MISO moved, it did not loosen.
 *
 * =====================================================================
 * ⛔⛔ RESET, AND A REFINEMENT TO "RESET HIGH"
 * =====================================================================
 * The ruling was: protocol outputs reset HIGH, because `uo_out` cannot go
 * high-Z and pin roles are per program, so reset cannot know which pin is CS --
 * and HIGH is simultaneously inactive for every role (UART TX idles high, CS is
 * inactive high, SCLK/MOSI are ignored while CS is high).
 *
 * ⭐ THAT REASONING IS SPECIFIC TO `uo_out`, AND `uio` CAN DO BETTER. A `uio`
 * pin CAN release, and releasing is strictly safer than driving a level onto a
 * bus whose other devices are unknown at reset. So:
 *       uo_out protocol pins  -> reset HIGH   (forced: release is impossible)
 *       uio pins              -> reset RELEASED (oe = 0; available, so used)
 * The ruling's REASON applies where its premise does. Recorded as a refinement
 * rather than silently implemented.
 *
 * ⛔ Program start drives the idle levels and asserts CS LAST.
 *
 * =====================================================================
 * ⛔⛔ THE MISO RELEASE PATH, AND A SCOPE LIMIT IT FORCES
 * =====================================================================
 * 1.6r: release is ASYNCHRONOUS. CS rising async-clears the MISO output enable,
 * so the release lag is a pad plus a flop's clear delay instead of
 * L_sync + out_reg = 4 cycles (80 ns at 50 MHz). The ASSERT path stays
 * synchronised, so nothing metastable reaches the pad. F2 still holds: the pin
 * is a flop's Q, and an async-clear flop IS a flop.
 *
 * ⛔ AND THIS FORCES MISO_PIN / CS_PIN TO BE BUILD PARAMETERS, NOT PROGRAM
 * FIELDS. A programmable mux selecting which pin async-clears the enable would
 * put a COMBINATIONAL MUX ON AN ASYNCHRONOUS RESET. A glitch there releases
 * MISO mid-transfer, and the whole reason the asymmetry is allowed is that the
 * release direction is glitch-SAFE -- an argument that collapses if the glitch
 * can come from the mux itself.
 * ⇒ SO THE GENERALITY CLAIM HAS A NAMED EXCEPTION: pins are assigned per
 *   program, EXCEPT the SPI-target MISO/CS pair, which is fixed at build time.
 *   That is a real limit on "pins are assigned per program" and it is recorded
 *   here rather than discovered later.
 * ⚠ Phase 4 owes RECOVERY/REMOVAL constraints on the clear's deassert edge: an
 *   async clear releasing near a clock edge is its own metastability hazard,
 *   moved rather than removed.
 *
 * ⛔ GLITCH SENSITIVITY IS RECORDED, NOT FILTERED. A digital CS filter needs the
 * clock, so it re-introduces the very release lag the async clear removes
 * (the filtered path contends for N-1 cycles under a zero-gap master). The only
 * compatible filter is analog and therefore off-chip.
 * ⇒ BOARD NOTE: KEEP CS CLEAN. A CS glitch costs ONE floating bit and can never
 *   cause contention, because a glitch can only turn a driver OFF.
 */

`default_nettype none

module tt_um_protocol_emulator #(
    // ⭐ EVERY quantity a scaling sweep would vary is a PARAMETER, so scaling
    //    costs a RUN and not a refactor. Checked by part1_param_contract.py.
    parameter integer N_LANES  = 5,     // lanes the engine schedules
    parameter integer AW       = 9,     // 2**AW program bytes (v2: 512 B)
    parameter integer N_PINS   = 12,    // addressable protocol pins, both banks
    parameter integer TS_W     = 16,    // global counter / timestamp width
    parameter integer DLY_W    = 10,    // program delay field
    parameter integer D_W      = 8,     // D_sched field
    // ⭐ THE LATCH STORE (Wilson 10-31, Track 2): the 512 bytes in latches, one
    // clock gate per row -- -30 % of the chip in stock cells. "flops" is the
    // reference arm (and v1-lock's store).
    // ⭐ THE SRAM STORE IS THE STORE (Wilson 11-07): the latch store fails CTS at
    // density 60 and worse at 58 (DPL-0036 on its gated-row clock buffers, a
    // local clock-tree wall); the IHP 1P 256x32 macro clears CTS and global
    // routing and saves ~146k placed. The fallbacks stay selectable:
    // PE_MEM_LATCH (the latch store), PE_MEM_FLOPS (the reference / v1-lock).
`ifdef PE_MEM_LATCH
    parameter         MEM_TYPE = "latch",
`elsif PE_MEM_FLOPS
    parameter         MEM_TYPE = "flops",
`else
    parameter         MEM_TYPE = "sram",
`endif
    // ⛔ `RX_SERIAL` WAS DELETED HERE, by ruling. It was overridden nowhere in
    // the tree, so its `else` was source no configuration executed; the serial
    // RX view is now unconditional at its one use site. It is NOT coming back
    // as an `ifdef`: the point of the deletion is that an unexercised knob is
    // not a priced alternative, and an `ifdef` would restore the dead arm
    // without restoring a build that runs it.
    // ⛔ fixed at build time because the async release path cannot be muxed
    // ⛔⛔ THE CHIP'S CLOCK, in whole picoseconds, rounded down (Wilson
    // 11-03). `model/gate_clock_consistency.py` holds it to info.yaml's
    // clock_hz, config.json's CLOCK_PERIOD and pe_engine.v's default. The FPGA
    // core passes its own board's period. See src/pe_engine.v.
    parameter integer CLK_PERIOD_PS = 16666,
    // the clock-stretch BUS-FAULT bound: 35 ms (the SMBus figure), as ticks
    // of a 16384-cycle prescaler -- 107 at 50 MHz, 129 at 60. See
    // src/pe_engine.v.
    // ⛔ PASSED THROUGH so the two t_HD;DAT must-fire builds are ordinary
    // builds with one number changed: `-GSDA_HOLD=0` restores the measured
    // zero-hold defect, `-GSDA_HOLD=40` runs past `t_VD;DAT` at Fm+.
    parameter integer SDA_HOLD_NS = 300,
    parameter integer CK_STRETCH_NS  = 35000000,
    // ⭐ THE TICK COUNT IS DERIVED FROM THE SHIPPED PRESCALER, NOT FROM
    // `CK_STRETCH_PRE`: a bench shortens the prescaler to reach the SAME
    // tick bound in hundreds of cycles (`corpus_i2c_sclfault`), so the bound
    // must not grow when it does.
    parameter integer CK_TICK_SHIPPED = 16384,
    parameter integer CK_STRETCH_PRE = CK_TICK_SHIPPED,
    parameter integer CK_STRETCH_TO  =
        (CK_STRETCH_NS + (CK_TICK_SHIPPED * CLK_PERIOD_PS) / 1000 - 1)
        / ((CK_TICK_SHIPPED * CLK_PERIOD_PS) / 1000),
    parameter integer MISO_PIN = 7,     // uio index of the SPI-target MISO
    parameter integer CS_PIN   = 6,     // uio index of its CS input
    // ⭐ ACTION SLOTS PER LANE: 2 = double buffer (shipped), 1 = single.
    // ⛔ IN THE PARAMETRIC CONTRACT, NOT AN `ifdef`. The single-buffer engine
    // is a design alternative worth 169 flops, so it has to be BUILDABLE to
    // be measured; the stored `SWEEP_SINGLE` sweep described a configuration
    // that no command could produce. Passed through here so a bench can
    // elaborate either depth without editing the engine.
    parameter integer SPL      = 2,
    // ⭐ THE FALLBACK LADDER (Wilson 11-24, step 2): 1 = built, 0 = absent (pe_engine says what
    // each 0 removes). Defaults are the shipped chip; a 0 also drops the feature's opcodes from
    // BUILT_OPS below, so an image using them is refused at load.
    parameter integer EN_SLOTBUF = 1,
    parameter integer EN_SYMGEN  = 1,
    parameter integer EN_FLAGS   = 1,
    parameter integer EN_DS      = 1,
    parameter integer EN_WIN     = 1,           // the window counter: WIN (24) + the windowed ARM
    parameter integer EN_CRC     = 1,           // the CRC unit: CRC (15)
    parameter integer REC_MASK   = 30,          // clock recovery: the recovered-receive lanes (bit i = lane i)
    parameter integer CAN_LANE   = 1,           // CAN mode's one lane (never the USB lane)
    parameter integer CAN_SJW    = 15,          // CAN resync jump limit, cycles -- count-ok: the SJW clamp (RTL-5 / RTL-17), not a protocol tolerance
    parameter integer EN_CAN     = 1,           // 0 = CAN mode refused (config_err)
    // EN_PIT (Wilson 11-27): the PIT's fallback rung. 0 = no PIT: a SNIFF image is refused at load (bad_magic,
    // the same status bit as any refused image) and the PIT's store writes are tied off, so synthesis removes
    // it. Default 1 = the design as committed. USING 0 IS NATHAN'S CALL ONLY (the PIT is a flagship feature).
    parameter integer EN_PIT     = 1,
    // EN_PITW (v2.1, 12-09): the PIT's time-encoded additions -- the capture prescaler (SNIFF image byte 2)
    // and, later, the pulse-width class. 0 = the locked v2 PIT exactly: byte 2 is never latched, so the
    // prescale is 0 and every PIT equation folds to v2's (proved by the split equivalence against v2).
    parameter integer EN_PITW    = 1
) (
    input  wire [7:0] ui_in,
    output wire [7:0] uo_out,
    input  wire [7:0] uio_in,
    output wire [7:0] uio_out,
    output wire [7:0] uio_oe,
    input  wire       ena,
    input  wire       clk,
    input  wire       rst_n
);

  // ---- dedicated-input control map. ⛔ NEVER on uio: the protocol pins stay
  //      free, which is what deleted the address bus in the first place.
  localparam integer PIN_PROG = 7;      // 1 = loading, 0 = running
  localparam integer PIN_WR   = 6;      // rising edge writes uio_in at ptr
  localparam integer PIN_RST  = 5;      // reset the write pointer

  localparam integer SER_DATA = 4;      // uo_out indices of the serial trio
  localparam integer SER_STRB = 5;
  localparam integer SER_VLD  = 6;

  // =====================================================================
  // ⭐⭐ RULING CDC2 -- SILICON FIXES #4 AND #5: THE HOST LEVEL CONTROLS AND
  // THE RESET RELEASE ARE SYNCHRONISED. `ui_in[7]` (PROG) fed `run` straight
  // into the engine's time counter and key adders, `ui_in[5]` (PTR_RST) fed
  // the load pointer, and `rst_n` released ~3,430 flops directly. All three
  // are asynchronous to `clk` (TT: "`clk` and `rst_n` pins are handled like
  // any other input pins"), so a transition near an edge could split the
  // state -- part of the engine running, part not; some pointer bits reset,
  // some not. Invisible to simulation and to STA (the SDC's 4 ns input delay
  // assumes a synchronous host); found because the worst timing path of
  // the 29aaeb3 canary STARTED AT A PORT.
  //   D1 `rst_n`: asserts asynchronously, RELEASES through two flops
  //      (`rst_n_s`, k = 2). Every core flop resets on `rst_n_s`; only the
  //      synchronisers themselves see the raw pin.
  //   D2/D3 `ena`, PROG, PTR_RST: two flops each (k = 2). All logic reads
  //      the synchronised copies.
  //   D4 the TX nibble and tag are NOT per-bit synchronised (a bus through
  //      per-bit synchronisers can resolve bits differently): they are
  //      sampled when the synchronised WR edge is detected, and the host
  //      holds them stable until then (docs/HOST_INTERFACE.md).
  // ⛔ M_CDC_RAW restores the 94cebb7 wiring (raw pins, raw reset release).
  // Cost: 8 flops.
  // =====================================================================
  reg [1:0] rst_sync, prog_sync, ptr_sync, ena_sync;
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      rst_sync  <= 2'b00;
      prog_sync <= 2'b00;
      ptr_sync  <= 2'b00;
      ena_sync  <= 2'b00;
    end else begin
      rst_sync  <= {rst_sync[0], 1'b1};
      prog_sync <= {prog_sync[0], ui_in[PIN_PROG]};
      ptr_sync  <= {ptr_sync[0], ui_in[PIN_RST]};
      ena_sync  <= {ena_sync[0], ena};
    end
  end
`ifdef M_CDC_RAW
  wire rst_n_s = rst_n;
  wire prog_s  = ui_in[PIN_PROG];
  wire ptr_s   = ui_in[PIN_RST];
  wire ena_s   = ena;
  wire prog_n  = ui_in[PIN_PROG];
  wire ena_n   = ena;
`else
  wire rst_n_s = rst_sync[1];
  wire prog_s  = prog_sync[1];
  wire ptr_s   = ptr_sync[1];
  wire ena_s   = ena_sync[1];
  wire prog_n  = prog_sync[0];   // prog_s's NEXT value (step 1: the mode flops)
  wire ena_n   = ena_sync[0];
`endif

  // ⛔⛔ v2 SLACK RECOVERY (Wilson 10-27), steps 1 + 1b. `prog_mode` and `run`
  // ARE FLOPS, and `prog_mode` IS REPLICATED. They are mode signals (they
  // change only on entering / leaving load mode); as a gate, `prog_mode` led
  // the slow corner's worst path -- ena_s -> nand -> inv -> one buffer tree
  // across the store (canary 40421958249, +0.870 ns; +2.073 as one flop,
  // +3.124 replicated). Each flop loads `prog_n & ena_n` -- prog_s/ena_s's
  // NEXT value -- so it EQUALS the old `prog_s & ena_s` in every cycle after
  // the synchronised reset releases (gate_v2_equiv 42/42 is the check).
  // ⚠ RESET FROM `rst_n_s`, like all non-synchroniser logic (gate_cdc): the
  // one difference from the old gate is a PROG held high THROUGH reset
  // release, which this flop sees one cycle later.
  // REPLICATION: one copy per consumer cone (loader, store read select, pins)
  // and one per store bank (the write enable), each a `pe_dup_ff` (end of
  // this file) marked (* keep_hierarchy *) -- measured on yosys 0.69,
  // identical flops are merged back into one by opt_merge after flattening
  // whatever `keep` on a reg or an instance says; only a kept hierarchy
  // stops it. Under M_CDC_RAW the same flops load the RAW pins.
  wire prog_mode, pm_rd, pm_pin;
  wire pm_next = prog_n & ena_n;
  pe_dup_ff u_pm_ld  (.clk(clk), .rst_n(rst_n_s), .d(pm_next), .q(prog_mode));
  pe_dup_ff u_pm_rd  (.clk(clk), .rst_n(rst_n_s), .d(pm_next), .q(pm_rd));
  pe_dup_ff u_pm_pin (.clk(clk), .rst_n(rst_n_s), .d(pm_next), .q(pm_pin));
  reg run;
  always @(posedge clk or negedge rst_n_s) begin
    if (!rst_n_s) run <= 1'b0;
    else          run <= ~prog_n & ena_n;
  end

  // =====================================================================
  // INPUT SYNCHRONISERS. ⛔ Every pin input is asynchronous to `clk`; sampling
  // one combinationally is how a load port double-writes or drops a byte, and
  // both are silent. L_sync in the model is this chain.
  // =====================================================================
  reg [2:0] wr_sync;
  reg [1:0] uio_s0, uio_s1;             // two-flop sync, per uio bit
  // ⭐⭐ THREE STAGES NOW, NOT TWO, AND THE THIRD IS WHAT MAKES `L_sync = 3`
  // TRUE OF THE CHIP. The A2 model has carried `L_SYNC = 3` and an async-capture
  // uncertainty `L_JIT = 1` for reactive lanes since 0.9b; the chip had two
  // stages and no edge detect at all, so those constants described a mechanism
  // that did not exist. `uio_q2` completes the chain and gives edge detection
  // for free off it.
  reg [7:0] uio_q0, uio_q1, uio_q2;
  // ⭐ PE_SIM_LATE_WR -- SIMULATION ONLY (Wilson 11-10, the host hold rule): the
  // synchroniser's first flop RESOLVING LATE, the case a zero-delay simulator
  // never produces. The pad level reaches wr_sync[0] one cycle later, so every
  // push captures on the 4th edge after the pad edge instead of the 3rd -- the
  // worst case docs/HOST_FIRMWARE.md FW-1 is sized for. Never in a flow config
  // (gate_clock_consistency check 5 refuses bench-only defines in synthesis).
`ifdef PE_SIM_LATE_WR
  reg wr_pad_late;
  always @(posedge clk) wr_pad_late <= ui_in[PIN_WR];
`endif
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      wr_sync <= 3'b000;
      uio_q0  <= 8'h00;
      uio_q1  <= 8'h00;
      uio_q2  <= 8'h00;
    end else begin
`ifdef PE_SIM_LATE_WR
      wr_sync <= {wr_sync[1:0], wr_pad_late};
`else
      wr_sync <= {wr_sync[1:0], ui_in[PIN_WR]};
`endif
      uio_q0  <= uio_in;
      uio_q1  <= uio_q0;
      uio_q2  <= uio_q1;
    end
  end
  wire wr_rise = (wr_sync[2:1] == 2'b01);

  // ---- EDGE DETECT on every protocol input pin -------------------------
  // ⛔⛔ THIS IS THE SECOND DAY-ONE COMMITMENT, BUILT LATE. ARCH_PREREG_01
  // commitment 1: "edge timestamping on input pins -- cheap (a counter and a
  // capture register), and it is the entire substrate for protocol discovery.
  // Built even though nothing consumes it yet." It was not built, and because
  // it was not, `OP_ARM` was a no-op and the two REACTIVE lanes (UART-rx,
  // SPI-target) plus three I2C rulings rested on a mechanism that was absent.
  //
  // ⛔ AND THE RULINGS SAID IT ALREADY EXISTED. R3: "the engine already has a
  // reactive release on the observed SCL rise ... the correct rule costs
  // nothing". N1a: "the same sampled-SCL-high condition is already required by
  // A2 Part 4, so no new mechanism is needed." Both were true of the MODEL and
  // false of the CHIP: gate 0.9b CLASSIFIES a lane REACTIVE-J, and a
  // classification is not an implementation. Each ruling cited the other's
  // requirement as evidence the mechanism was there.
  //
  // ⭐ `rise = q1 & ~q2` IS A COMBINATIONAL READ OF THE SYNC CHAIN -- the edge
  // detect itself costs no flops, only the third stage does. Both polarities are
  // emitted because `OP_ARM` selects one with the action's existing level bit:
  // UART-rx arms on the START BIT'S FALL, SPI-target on CS FALL, I2C on the
  // SCL RISE. One of those is not like the others, so the polarity cannot be
  // fixed in hardware.
  wire [7:0] uio_rise = uio_q1 & ~uio_q2;
  wire [7:0] uio_fall = ~uio_q1 &  uio_q2;

  // ---- the engine's view of the pins, both banks -----------------------
  // ⭐ Inputs only ever come from `uio`; `uo_out` has no input path, which is
  //   precisely why the open-drain and tri-state classes cannot live there.
  // ⛔ The upper bits are TIED LOW for `pin_in` and for both edge vectors, so a
  //   program that arms on a `uo_out` pin can never see an edge -- it will time
  //   out rather than release, which is the safe direction and is what 1.6
  //   rejects at load time.
  wire [N_PINS-1:0] pin_in   = {{(N_PINS-8){1'b0}}, uio_q1};
  wire [N_PINS-1:0] pin_rise = {{(N_PINS-8){1'b0}}, uio_rise};
  wire [N_PINS-1:0] pin_fall = {{(N_PINS-8){1'b0}}, uio_fall};

  // =====================================================================
  // PROGRAM LOADER -- the address bus is deleted by AUTO-INCREMENT, and the
  // byte port is `uio` reused, because loading and running are mutually
  // exclusive (HALT, RELOAD, RESUME).
  // =====================================================================
  reg [AW-1:0] ptr;
  always @(posedge clk or negedge rst_n_s) begin
    if (!rst_n_s)          ptr <= {AW{1'b0}};
    else if (prog_mode) begin
      if (ptr_s)           ptr <= {AW{1'b0}};
      else if (wr_rise)    ptr <= ptr + 1'b1;
    end
  end

  // =====================================================================
  // RULING M5 -- THE CHIP REFUSES A PARTIAL LOAD.
  // ⛔⛔ The store has no reset. A host that loads 51 bytes leaves 205 holding
  // power-up contents, and the image audit cannot reach a host's bytes. So the
  // chip counts: `wr_run` is the number of CONSECUTIVE writes since the last
  // pointer reset, and its top bit -- `store_full` -- is set once 2^AW of them
  // have landed. Because the pointer auto-increments and wraps, 2^AW
  // consecutive writes from ANY start cover every address, so the flag means
  // exactly "every store byte has been written since power-on".
  // ⭐ STICKY UNTIL `rst_n`, because a byte once written stays written: a
  //   later partial re-load over a fully written store leaves no power-up byte.
  // ⛔ A POINTER RESET BEFORE SATURATION RESTARTS THE COUNT. Counting all
  //   writes instead would accept "200 bytes, pointer reset, 60 bytes" -- 260
  //   writes with 200..255 never written.
  // ⇒ TWO CONSEQUENCES, deliberately split:
  //   * the ENGINE does not run until the flag is set (`eng_run` below). That
  //     covers the power-up window too: with PROG low at reset release the
  //     engine used to start on whatever the store powered up holding.
  //   * RELEASING load mode with the flag clear sets `short_load`, a sticky
  //     reported as CONFIG_ERR (status bit 5), so the host is told WHY the
  //     part is silent. It is set at the RELEASE, not at every run entry, so
  //     a reset with PROG low -- no load attempted yet -- is not an error.
  // ⚠ The first cut set CONFIG_ERR inside the engine at run entry, and every
  //   full load was refused: benches (and hosts) release reset with PROG low
  //   for a cycle, the check fired on the empty store, and the sticky outlived
  //   the full load that followed. Measured by `test/store_run.sh`.
  // Cost: AW+3 flops.
  // =====================================================================
  reg [AW:0] wr_run;
  wire       store_full = wr_run[AW];
  reg        prog_q, short_load;
  wire       prog_rise = prog_mode & ~prog_q;   // Q2: the reload flush
  // ⭐ Q2 rule 1's switch: the queues and the RX pending byte clear on it.
  // `M_NO_RELOAD_FLUSH` is the must-fire (no flush: A7 re-sent after a
  // reload, an unread byte reaches the host).
`ifdef M_NO_RELOAD_FLUSH
  wire       reload_flush = 1'b0;
`else
  wire       reload_flush = prog_rise;
`endif
  always @(posedge clk or negedge rst_n_s) begin
    if (!rst_n_s) begin
      wr_run     <= {(AW+1){1'b0}};
      prog_q     <= 1'b0;
      short_load <= 1'b0;
    end else begin
      prog_q <= prog_mode;
      if (prog_q && !prog_mode && !store_full) short_load <= 1'b1;
      if (prog_mode && !store_full) begin
        if (ptr_s)                       wr_run <= {(AW+1){1'b0}};
        else if (wr_rise)                wr_run <= wr_run + 1'b1;
      end
    end
  end
  // ⛔ M_NO_STORE_FULL restores the old behaviour: the engine runs whatever
  //   the store holds. `test/store_run.sh` requires a 51-byte load to RUN on
  //   that build, so the gate below is shown to be what refuses it.
  // ⛔⛔ v2 (Wilson Q3): THE IMAGE'S 16-BIT MAGIC + VERSION, checked AS IT
  // LOADS. In v1 byte 30 was the first action's first byte, so a v1 image can
  // hold anything there; bytes 30-31 = 0x56 0x32 leave 1 in 65,536. Latched
  // from the write stream -- ZERO cycles at run, so a good image's trace is
  // untouched -- and an image without it is refused exactly as a short load
  // is: the engine does not run and CONFIG_ERR is reported.
  // MAGIC_AT is derived from the header layout (model/gate_one_encoder.py
  // holds it to test/pe_isa.py's HDR_REGION).
  localparam integer MAGIC_PINW = (N_PINS <= 2) ? 1 : (N_PINS <= 4) ? 2 :
                                  (N_PINS <= 8) ? 3 : (N_PINS <= 16) ? 4 : 5;
  localparam integer MAGIC_AT = N_LANES *
      ((MAGIC_PINW * 2 + 1 + DLY_W + 4 + D_W + D_W + 8 + 1 + 7) / 8);
  localparam [7:0] MAGIC_HI = 8'h56, MAGIC_LO = 8'h32;
  localparam [AW-1:0] MAGIC_A0 = MAGIC_AT[AW-1:0];
  localparam [AW-1:0] MAGIC_A1 = MAGIC_A0 + {{(AW-1){1'b0}}, 1'b1};
  reg magic_hi, magic_lo;
  // ⭐ v2 PIT (Wilson 10-28): the SNIFF magic 'S' 'N' at the same two bytes
  // selects SNIFF mode -- NO new pin (all 8 ui_in are used). Byte 0 of a
  // SNIFF image is the wire mask. The engine never runs on a SNIFF image.
  localparam [7:0] SNIFF_HI = 8'h53, SNIFF_LO = 8'h4E;
  reg sniff_hi, sniff_lo;
  reg [7:0] pit_mask;
  reg [7:0] pit_bud;     // SNIFF image byte 1: the capture budget, 2^b cycles (0 = off)
  reg [3:0] pit_pre;     // SNIFF image byte 2, low 4 bits (v2.1): the capture tick is 2^s cycles (0 = every cycle)
  always @(posedge clk or negedge rst_n_s) begin
    if (!rst_n_s) begin
      magic_hi <= 1'b0;
      magic_lo <= 1'b0;
      sniff_hi <= 1'b0;
      sniff_lo <= 1'b0;
      pit_mask <= 8'h00;
      pit_bud  <= 8'h00;
      pit_pre  <= 4'h0;
    end else if (prog_mode & wr_rise) begin
      if (ptr == MAGIC_A0) magic_hi <= (uio_q1 == MAGIC_HI);
      if (ptr == MAGIC_A1) magic_lo <= (uio_q1 == MAGIC_LO);
      if (ptr == MAGIC_A0) sniff_hi <= (uio_q1 == SNIFF_HI);
      if (ptr == MAGIC_A1) sniff_lo <= (uio_q1 == SNIFF_LO);
      if (ptr == {AW{1'b0}}) pit_mask <= uio_q1;
      if (ptr == {{(AW-1){1'b0}}, 1'b1}) pit_bud <= uio_q1;
      // the high nibble is ignored here; the toolchain refuses a non-zero one (v2.1 ruling Q8)
`ifdef M_PITW_LEAK
      if (ptr == {{(AW-2){1'b0}}, 2'b10}) pit_pre <= uio_q1[3:0];
`else
      if (ptr == {{(AW-2){1'b0}}, 2'b10}) pit_pre <= (EN_PITW != 0) ? uio_q1[3:0] : 4'h0;
`endif
    end
  end
  wire sniff = sniff_hi & sniff_lo & (EN_PIT != 0);   // EN_PIT = 0: a SNIFF image is not a magic -> bad_magic
`ifdef M_NO_MAGIC
  wire bad_magic = 1'b0;
`else
  wire bad_magic = store_full & ~((magic_hi & magic_lo) | sniff);
`endif
  // ⭐ v2: one action word = ACT_BYTES bytes, read as one store row. DERIVED
  // (the engine's ACT_W, inlined: OP_W 5 + PINW + 1 + DLY_W + BPW 4 + BQW 2 +
  // PINB_W 4 + MOD_W 2); model/gate_one_encoder.py holds it to pe_isa.
  localparam integer ACT_BYTES_T =
      (5 + MAGIC_PINW + 1 + DLY_W + 4 + 2 + 4 + 2 + 7) / 8;
  // ⛔⛔ v2 (Wilson 10-26): A RESERVED OPCODE IS REFUSED AT LOAD. The engine's
  // `case (a_op)` names only the BUILT opcodes; v2's opcode is 5 bits, so a
  // raw image (no pe_asm) holding an opcode outside BUILT_OPS would reach its
  // `default:` and dispatch a SILENT no-op on silicon. The loader already
  // sees every byte (the magic check above): the FIRST byte of each action
  // word carries the opcode in its top OP_W bits, so it is tested as it
  // streams in -- zero run-time cost, nothing behind `cur` -- and an image
  // holding one is refused exactly as a bad magic is: the engine never
  // starts, CONFIG_ERR is reported. A new load (pointer reset) starts clean.
  // BUILT_OPS and OP_W are held to test/pe_isa.py by gate_one_encoder.
  // ⭐ A SET, NOT A LIMIT (v2 final batch, 11-19): bit k set = opcode k is built.
  // It was `N_BUILT_OPS = 12` ("below this is built"); the batch builds 13 and 22
  // with 12, 14 and 18..21 still reserved, so the refusal tests membership.
  localparam integer OP_W_T      = 5;
  localparam [(1 << OP_W_T)-1:0] BUILT_OPS = 32'h01c3_bfff   // 0..11, DRIVE_SAMPLE 12, SER 13, CRC 15, POST 16, WAIT 17, SYMDEF 22, OBSERVE 23, WIN 24
      & ~((EN_DS     != 0) ? 32'h0 : 32'h0000_1000)           // the fallback ladder: DRIVE_SAMPLE
      & ~((EN_SYMGEN != 0) ? 32'h0 : 32'h0040_2000)           //   SER, SYMDEF
      & ~((EN_FLAGS  != 0) ? 32'h0 : 32'h0083_0000)           //   POST, WAIT, OBSERVE
      & ~((EN_WIN    != 0) ? 32'h0 : 32'h0100_0000)           //   WIN
      & ~((EN_CRC    != 0) ? 32'h0 : 32'h0000_8000);          //   CRC
  localparam integer ACT_BASE_T  = MAGIC_AT + 2;
  localparam [AW-1:0] ACT_BASE_A = ACT_BASE_T[AW-1:0];
  localparam [AW-1:0] ACT_MASK_A = ACT_BYTES_T[AW-1:0] - {{(AW-1){1'b0}}, 1'b1};
  reg bad_op;
  always @(posedge clk or negedge rst_n_s) begin
    if (!rst_n_s) begin
      bad_op <= 1'b0;
    end else if (prog_mode & ptr_s) begin
      bad_op <= 1'b0;
    end else if (prog_mode & wr_rise & ~store_full & (ptr >= ACT_BASE_A)
                 & (((ptr - ACT_BASE_A) & ACT_MASK_A) == {AW{1'b0}})
                 & ~BUILT_OPS[uio_q1[7 -: OP_W_T]]) begin
      bad_op <= 1'b1;
    end
  end
`ifdef M_NO_STORE_FULL
  wire eng_run = run & ~bad_magic & ~bad_op & ~sniff;
`else
  wire eng_run = run & store_full & ~bad_magic & ~bad_op & ~sniff;
`endif
  // ⭐⭐ CANARY (reset-network halt, Wilson): THE ENGINE'S RESET IS ONE FLOP.
  // Async-cleared by the synchronised power-on reset; otherwise it follows
  // `eng_run` on the clock, so a halt (PROG high, or a store not yet full)
  // ASSERTS it synchronously and a run DEASSERTS it synchronously. A flop's
  // Q drives the reset net: no gate, so no glitch, and STA times its
  // recovery/removal like any reset. ⚠ It is one cycle behind `eng_run` in
  // both directions -- the engine starts one cycle later than the
  // synchronous-halt design did (cycle digests would move; timing-canary only).
  reg eng_rst_n;
  always @(posedge clk or negedge rst_n_s)
    if (!rst_n_s) eng_rst_n <= 1'b0;
    else          eng_rst_n <= eng_run;
  wire cfg_err_any;          // the engine's CONFIG_ERR, or a short load

  // =====================================================================
  // THE STORE -- one instance, shared between the loader and the engine.
  // =====================================================================
  wire [AW-1:0] e_raddr;
  wire          e_re;
  wire [7:0]    s_rdata;

  // readback walk for load-mode verification
  reg [AW-1:0] rb_ptr;
  // ⛔⛔ D1: `rb_addr` IS THE ADDRESS ACTUALLY READ, AND IT EXISTS BECAUSE
  // PROGRAM BYTE 0 WAS UNREADABLE WITHOUT IT. The readback branch queues a
  // frame, increments `rb_ptr` and asserts `rb_re` on the SAME EDGE; with the
  // store's `raddr` wired to `rb_ptr` the read therefore used the
  // ALREADY-INCREMENTED pointer, so address 0 was never requested and the first
  // frame carried `s_rdata` from before any read at all.
  // ⭐ Measured, not inferred: loading [0xAA,0x22,0x33,...] and harvesting the
  // serial stream yielded 0x22,0x33,... and 0xAA never appeared.
  // ⚠ IT ALSO MADE THE RESET ALLOWLIST'S REASON FOR `s_rdata` FALSE. That entry
  // argues write-before-read because "H_CAP only runs after H_REQ", which says
  // nothing about this path; the first readback frame consumed `s_rdata`
  // unwritten. With the pre-increment address latched here, `s_rdata` is
  // consumed only after a real read and the stated reason becomes true.
  reg [AW-1:0] rb_addr;
  // ⭐ THE READBACK PRIME COUNTER, and the HOST CONTRACT it implements:
  //   * readback starts at ADDRESS 0 and the first payload frame IS byte 0;
  //   * the rewind trigger is `rst_n` -- NOT entering load mode, because the
  //     stream runs CONCURRENTLY with loading, so by the last write the walk is
  //     already past the image. The program store is deliberately unreset, so a
  //     reset rewinds the walk and keeps the image;
  //   * the stream is only meaningful once the load is COMPLETE.
  // This is written into docs/ as the host-facing contract next to the framing.
  reg [1:0]    rb_prime;
  reg [2:0]    rb_bit;
  reg          rb_re;

  wire [ACT_BYTES_T*AW-1:0] e_wraddr_bk;   // step 2: one copy per bank
  wire           e_wre;
  wire [ACT_BYTES_T*8-1:0] s_wrdata;

  // ⭐ step 1b: ONE prog_mode copy PER STORE BANK for the write enable
  wire [ACT_BYTES_T-1:0] pm_we;
  genvar gpw;
  generate
    for (gpw = 0; gpw < ACT_BYTES_T; gpw = gpw + 1) begin : g_pm_we
      pe_dup_ff u_pm_we (.clk(clk), .rst_n(rst_n_s), .d(pm_next), .q(pm_we[gpw]));
    end
  endgenerate

  // ⭐ v2 PIT: SNIFF mode's capture is the store's third write source (the
  // engine never writes it; the loader writes only in load mode)
  wire           pit_run = run & store_full & sniff;
  // EN_PIT = 0: the PIT's two store writers tied off (with sniff held 0 its read select folds too) -> no PIT output is read
  wire           pit_we_e, s0_we_e;
  wire           pit_we;
  wire [AW-1:0]  pit_waddr;
  wire [7:0]     pit_wdata;
  wire           pit_stopped;
  wire           pit_cap_done;
  wire [13:0]    pit_cap_n;
  wire [7:0]     pit_cap_lv0;
  // the clocked bus's second capture (Wilson 11-06): stage 0 configures it
  wire           ck_arm, ck_i2c, ck_act, ck_edge, ck_done;
  wire [2:0]     ck_c, ck_d, ck_f;
  wire [AW-1:0]  ck_wp;
  wire [7:0]     ck_nmsg;
  pe_pit #(.AW(AW)) u_pit (
      .clk(clk), .rst_n(rst_n_s), .run(pit_run), .uio(uio_q1), .mask_cfg(pit_mask), .bud_cfg(pit_bud),
      .pre_cfg(pit_pre),
      .we(pit_we), .waddr(pit_waddr), .wdata(pit_wdata), .stopped(pit_stopped),
      .cap_done(pit_cap_done), .cap_n(pit_cap_n), .cap_lv0(pit_cap_lv0),
      .ck_arm(ck_arm), .ck_i2c(ck_i2c), .ck_c(ck_c), .ck_d(ck_d), .ck_f(ck_f), .ck_act(ck_act),
      .ck_edge(ck_edge), .ck_done(ck_done), .ck_wp(ck_wp), .ck_nmsg(ck_nmsg));
  // ⭐ v2 PIT chunk 2: STAGE 0, run once the capture has stopped. It READS the
  // store through the narrow port (the engine is halted in SNIFF, so the
  // select never contends with refill) and writes the role table, 32..38.
  wire           s0_re, s0_we, s0_done, s0_rhi, s0_whi;
  wire [AW-1:0]  s0_raddr, s0_waddr;
  wire [7:0]     s0_wdata;
`ifdef M_PITW_LEAK
  localparam integer PITW_PW = 1;                     // the leak: the width class runs with EN_PITW = 0
`else
  localparam integer PITW_PW = (EN_PITW != 0) ? 1 : 0;
`endif
  pe_pit_s0 #(.AW(AW), .PW(PITW_PW)) u_s0 (
      .clk(clk), .rst_n(rst_n_s), .run(pit_run), .start(pit_cap_done), .n_rec(pit_cap_n),
      .lv0(pit_cap_lv0), .re(s0_re), .raddr(s0_raddr), .rhi(s0_rhi), .rdata(s_rdata),
      .we(s0_we), .waddr(s0_waddr), .whi(s0_whi), .wdata(s0_wdata), .done(s0_done),
      .ck_arm(ck_arm), .ck_i2c(ck_i2c), .ck_c(ck_c), .ck_d(ck_d), .ck_f(ck_f), .ck_act(ck_act),
      .ck_edge(ck_edge), .ck_done(ck_done), .ck_wp(ck_wp), .ck_nmsg(ck_nmsg));
  wire _unused_s0 = &{1'b0, s0_done};
  assign pit_we_e = pit_we & (EN_PIT != 0);
  assign s0_we_e  = s0_we  & (EN_PIT != 0);
  // bundle 5: the USB response buffer's store side, declared ahead of the
  // store (the buffer block below the TX queue drives them)
  reg  [4:0]    ub_wp;
  reg  [3:0]    ub_rp;
  wire [4:0]    ub_wpe;                         // the load index this byte takes
  wire          ub_bwe, ub_bre, ub_bre_go;
  wire [7:0]    ub_in, ub_brd;
  // ⛔⛔ CDC bundle (Wilson 11-10): NO RAW PIN REACHES THE SRAM MACRO. The write
  // strobe and index are registered (ub_bwe / ub_wpe are decided from the raw
  // nibble: the length check, the refusal), and the data is tx_asm, captured
  // on nib_lo -- one cycle of write latency. Checked: model/gate_macro_inputs.py.
  reg           ub_bwe_q;
  reg  [3:0]    ub_bwi_q;
  reg  [7:0]    tx_asm;                         // the half-assembled byte
  pe_store #(.AW(AW), .MEM_TYPE(MEM_TYPE), .WIDE_B(ACT_BYTES_T)) u_store (
      .clk(clk), .rst_n(rst_n_s),
      .we((pm_we & {ACT_BYTES_T{wr_rise}}) | {ACT_BYTES_T{pit_we_e | s0_we_e}}),
      .waddr(pit_we_e ? pit_waddr : s0_we_e ? s0_waddr : ptr),
      .wdata(pit_we_e ? pit_wdata : s0_we_e ? s0_wdata : uio_q1),
      // the SNIFF-only select sits on the ENGINE side of pm_rd's mux: pm_rd's
      // own level is unchanged (sniff is a static mode bit)
      .re(pm_rd ? rb_re : (sniff ? s0_re : e_re)),
      .raddr(pm_rd ? rb_addr : (sniff ? s0_raddr : e_raddr)),
      // the spare half (Wilson 12-02): ONLY stage 3's own accesses, in SNIFF, never
      // a load-mode readback, never the capture's write (it wins the write mux)
      .rhi(~pm_rd & sniff & s0_rhi),
      .whi(~pit_we_e & s0_we_e & s0_whi),
      .rdata(s_rdata),
      .wre(e_wre & run), .wraddr_bk(e_wraddr_bk),
      .wrdata(s_wrdata),
      // M_MACRO_RAW_BWD: the pre-CDC-bundle data path (the raw byte) restored --
      // gate_macro_inputs must go red on A_DIN
`ifdef M_MACRO_RAW_BWD
      .bwe(ub_bwe_q), .bwi(ub_bwi_q), .bwd(ub_in),
`else
      .bwe(ub_bwe_q), .bwi(ub_bwi_q), .bwd(tx_asm),
`endif
      .bre(ub_bre), .bri(ub_rp), .bre_go(ub_bre_go), .brd(ub_brd)
  );

  // =====================================================================
  // THE ENGINE
  // =====================================================================
  wire [N_PINS-1:0]  e_pin_out, e_pin_oe;
  wire [N_PINS-1:0]  e_pin_inv;                // CE2: inverted clock pins
  wire [N_PINS-1:0]  e_pin_isck;               // 1': declared clock pins
  wire [N_LANES-1:0] e_under, e_ovf;
  wire               e_ovr, e_busy, e_rx_push;
  wire               e_host_pop;
  wire               e_cfg_err;
  assign cfg_err_any = e_cfg_err | short_load | bad_magic | bad_op;   // M5: one status bit
  wire               e_clk_stretch;
  wire [7:0]         e_rx_data;
  // DECLARED WITH AN EXPLICIT WIDTH, NOT `LW`, because `LW` is a localparam
  // defined further down this file. iverilog and yosys both accepted the
  // forward reference, but a width that depends on a parameter declared after
  // it is the kind of thing that elaborates in two tools and not a third --
  // and this project has already lost a harden to tool-dependent elaboration.
  // The width is checked against `LW` by an assertion below.
  wire [2:0]         e_rx_lane;

  // =====================================================================
  // THE HOST TX DATA CHANNEL -- F1's nibble channel, AS RULED
  // =====================================================================
  // ⛔⛔⛔ THIS WAS THE FOURTH DAY-ONE COMMITMENT FOUND UNBUILT, after edge
  // capture, the no-op half-bit and ruling 1.5 -- and unlike those it was the
  // direct CAUSE of a blocked work item. PHASE1_CLOSEOUT_PART3 ruled:
  //     ui_in[6]   prog: WR strobe / run: TX payload PUSH
  //     ui_in[4:1] TX payload nibble (2 pushes per byte)
  //     uio[7:0]   protocol pins ONLY -- zero spent on the data channel
  // What was built instead took `host_data` from `uio_q1` -- EIGHT BITS OF THE
  // PROTOCOL BUS -- and pushed on `ui_in[0]`, while `ui_in[4:1]` sat in the
  // `_unused` concatenation. So a host could not deliver a payload byte without
  // driving the very pins a live protocol was using, which is exactly why
  // `corpus_spim` could not address the SPI FRAM and why no I2C ACK (and
  // therefore no peer-driven clock stretch) was reachable.
  // ⚠ PART4 superseded the RX HALF of that table -- 3 spare `uo_out` pins
  // cannot carry a nibble plus a valid, so RX went bit-serial -- and PART5 framed
  // status INTO the stream, which retires the `ui_in[5]` pop and the `ui_in[0]`
  // view select. Neither supersedes the TX nibble or "zero uio spent".
  //
  // ⭐ AND ONE FIFO, which was also unbuilt. The engine's consume site read
  // `if (host_valid) l_data[cur] <= host_data; else underrun`, so the byte had to
  // be present in the EXACT cycle a lane wanted it. No real host can meet that;
  // it would simply log underruns. Two entries is enough to stage a byte ahead
  // of the lane that consumes it, and the engine pops what it takes.
  // ⛔ ONE FIFO, NOT ONE PER LANE, per the ruling: "the shift action names its
  // lane, so the host pushes bytes into one FIFO and the engine routes them as
  // the program consumes them" -- the same trick that deleted the address bus.
  // ⛔⛔⛔ PER-LANE QUEUES WITH A TAG ON PUSH, and a single shared queue was
  // WRONG. The one-FIFO design rested on "the shift action already names its
  // lane, so the program does the addressing" -- which holds only if the HOST
  // CAN PREDICT WHICH LANE CONSUMES THE NEXT BYTE. With more than one
  // TX-consuming lane active, consumption order is the EDF dispatch interleave,
  // which depends on phase and timing, so the host would have to simulate the
  // scheduler. Get it wrong and the wrong lane transmits the wrong byte, and
  // NOTHING FLAGS IT.
  //
  // ⚠ AND THERE ARE FOUR TX-CONSUMING LANES, NOT THREE. `OP_SHIFT` reads
  // `l_data[cur][0]`, so any lane that shifts consumes payload -- and the
  // SPI-TARGET transmits on MISO. The shipped set is lanes 0 (UART-tx),
  // 1 (SPI-master MOSI), 2 (I2C SDA) and 4 (SPI-target MISO); lane 3 (UART-rx)
  // is the only receive-only lane.
  // ⛔ SO THE TAG IS EXACTLY FULL AT 2 BITS, with no headroom, and "lane 3
  // cannot be fed" is baked into hardware. That is a real restriction on a
  // table-driven design, and it is here because only two input pins came free
  // (the retired RX pop and view select). ⭐ THE ESCAPE HATCH, if a fifth
  // transmitter is ever wanted, is to carry the tag IN THE DATA STREAM rather
  // than on pins -- 1.6n measures the channel at 10.7 % utilised, so a third
  // push per byte is affordable and the tag width stops being pin-limited.
  //
  // ⭐ PER-LANE QUEUES RATHER THAN ONE TAGGED QUEUE, and the difference is
  // correctness, not cost. A single queue whose entries carry a tag HEAD-OF-LINE
  // BLOCKS: if the head is tagged for lane A and lane B consumes first, B
  // underruns while A's byte sits in front of it -- the ordering problem back in
  // another form. Each lane popping its own queue cannot do that.
  // ⛔ THE SAME DERIVATION AS pe_engine.v, COPIED VERBATIM rather than
  // written as a literal 3: a lane-index width kept in two files as two
  // different expressions is the drift this project keeps paying for, and a
  // bare literal would also break the no-bare-widths rule the RTL follows.
  localparam integer LW    = (N_LANES <= 2) ? 1 : (N_LANES <= 4) ? 2 :
                             (N_LANES <= 8) ? 3 : 4;
  localparam integer TXD  = 2;                // depth per lane, bytes
  localparam integer TXN  = 4;                // queues = TX-consuming lanes

  wire push_rise = run & wr_rise;             // `ui_in[6]` is WR in load mode
  wire [1:0] tx_tag_pins = {ui_in[5], ui_in[0]};

  // flat arrays with index arithmetic: a 2-D unpacked array is legal
  // Verilog-2001 but risks the non-SystemVerilog reader the synthesis gate uses.
  reg  [7:0] tx_mem [0:TXN*TXD-1];
  reg  [1:0] tx_cnt [0:TXN-1];
  reg        tx_wp  [0:TXN-1];
  reg        tx_rp  [0:TXN-1];
  // (tx_asm, the half-assembled byte, is declared above the store: its low
  // nibble is the response buffer's write data since the CDC bundle)
  reg        tx_half;                         // 0 = expect HIGH nibble
  reg  [1:0] tx_tag;                          // LATCHED at the first push
  reg        tx_full_sticky;
  integer    ti;

  // ---- the queue is named by the ACTION, not by the lane ---------------
  // ⛔⛔ THE FIRST VERSION BAKED LANE NUMBERS INTO HARDWARE: tag -> lanes
  // {0,1,2,4}, which made "lane 3 cannot be fed" a hardware fact in a chip whose
  // whole premise is that roles are assigned per program. A protocol constant in
  // disguise. Now the 2-bit tag names a QUEUE, each SHIFT action names the queue
  // it draws from, and ANY lane may transmit.
  wire [LW-1:0] e_host_lane;                  // diagnostics only
  wire [1:0]    e_host_q;
  wire [1:0]    q_sel    = e_host_q;
  // ⭐ v2 primitive 3 bundle 5 (Wilson 11-08): while the USB lane is live
  // (`e_usb_on`), queue 3 IS the response buffer -- on both sides: the
  // engine's q = 3 reads the buffer's next line byte, and a host byte tagged 3
  // is written to the buffer instead of the queue. Before that, and in every
  // program without a USB receive, tag 3 is an ordinary TX queue.
  wire          e_usb_on, e_usb_sent, e_usb_clr;
  wire          e_usb_brst, e_usb_acmt;         // bundle 6: bus reset, hardware address commit
  wire [N_LANES-1:0] e_win_fire, e_win_early;    // the window counter's verdict, per lane (RX kind 6)
  reg           ub_bv;                          // the next line byte is ready
  reg  [7:0]    ub_byte;
`ifdef M_TAG3_ALWAYS_BUF
  wire          ub_sel   = (q_sel == 2'd3);     // the mutant: tag 3 is never a queue
  wire          ub_tag   = (tx_tag == 2'd3);
`else
  wire          ub_sel   = e_usb_on & (q_sel == 2'd3);
  wire          ub_tag   = e_usb_on & (tx_tag == 2'd3);
`endif
  wire          tx_valid = ub_sel ? ub_bv : (tx_cnt[q_sel] != 2'd0);
  wire [7:0]    tx_head  = ub_sel ? ub_byte : tx_mem[{q_sel, tx_rp[q_sel]}];

  // ⭐ THE POP AS A PER-QUEUE VECTOR, so the queue block below is the same
  // for every variant of the TX path (silicon fix #8's (a) pops one queue,
  // the action's; (b4) may pop several) and the benches read one interface.
  wire [3:0] do_popq = (e_host_pop & tx_valid & ~ub_sel) ? (4'b0001 << q_sel) : 4'b0000;

  // ⭐ BUNDLE 6 (Wilson 11-09, step 7a §3a, E2): while the USB lane is live,
  // TX TAG 2 IS THE USB CONTROL CHANNEL -- one-byte records, never queued:
  //     1aaaaaaa  the pending address aaaaaaa (refused while READY or the
  //               reset fence is up)
  //     0x01      the reset acknowledgement: lowers the fence
  //     other     reserved: refused
  // A refusal sets the existing TX-full bit. Before usb_on, and in every
  // program without a USB receive, tag 2 is an ordinary queue (pe_isa refuses
  // a USB image whose actions draw queue 2).
`ifdef M_CTL_AS_QUEUE
  wire ctl_tag = 1'b0;                        // the mutant: the record lands in queue 2
`else
  wire ctl_tag = e_usb_on & (tx_tag == 2'd2);
`endif
  wire nib_lo  = push_rise & tx_half;         // the push that completes a byte
  wire do_push = nib_lo & ~ub_tag & ~ctl_tag & ((tx_cnt[tx_tag] != TXD[1:0]) | do_popq[tx_tag]);

  // =====================================================================
  // ⭐ BUNDLE 5: THE USB RESPONSE BUFFER (Wilson 11-08)
  // =====================================================================
  // The host loads one packet through tag 3: byte 0 is its length in BITS
  // (1..112), then ceil(length/8) bytes of LINE bits (stuffed and NRZI-coded
  // by the RP2040; D- levels, first bit in bit 0). The length is kept here
  // (7 flops); the line bytes go to the SRAM's spare half. READY sets when the
  // last byte lands. While READY is set every tag-3 byte is REFUSED with the
  // existing TX-full bit -- so an unACKed packet cannot be overwritten, and a
  // write landing mid-send (a send needs READY) is refused, never mixed in.
  // A send never touches READY; the program clears it after an ACK
  // (`e_usb_clr`), which also rewinds the load address. A finished send
  // (`e_usb_sent`) rewinds the READ side, so a retransmit sends the same bits.
  reg           ub_ready, ub_pend, ub_on_q;
  reg  [6:0]    ub_len;
  // ⭐ BUNDLE 6 (Wilson 11-09, step 7a §2-§3): the device address, the pending
  // one, the reset fence, the buffer's endpoint and the reset notice.
  //   usb_addr      the address we answer (0 after a bus reset)
  //   usb_apend/pv  the pending address (tag 2), committed in HARDWARE on the
  //                 first ACK-clear of READY (trigger 1) or on a CRC5-valid
  //                 IN/OUT/SETUP token to it (trigger 2, `e_usb_acmt`, which
  //                 also clears READY: the stale ZLP is never sent)
  //   usb_fence     set by a bus reset, lowered by the RP2040's
  //                 acknowledgement (tag 2, 0x01); while up, tag-3 and
  //                 pending-address writes are refused. Correct because the TX
  //                 link is in order: a stale record sent before the
  //                 acknowledgement arrives while the fence is still up. An
  //                 acknowledgement with the fence down changes nothing.
  //   ub_ep         bit 7 of the buffer's length byte: the endpoint it is for
  //   rn_pend       the reset notice (RX kind 5), its own pending flop: never
  //                 dropped behind a busy link; two resets give one notice
  reg  [6:0]    usb_addr, usb_apend;
  reg           usb_apv, usb_fence, ub_ep;
  wire          ctl_byte  = nib_lo & ctl_tag;
  wire          ctl_addr  = ctl_byte & ub_in[7];
  wire          ctl_ack   = ctl_byte & (ub_in == 8'h01);
  wire          ctl_refuse = (ctl_addr & (ub_ready | usb_fence)) |
                             (ctl_byte & ~ub_in[7] & (ub_in != 8'h01));
`ifdef M_ADDR_ACK_ONLY
  wire          acmt      = 1'b0;               // the mutant: trigger 2 never commits
`else
  wire          acmt      = e_usb_acmt;
`endif
`ifdef M_ADDR_EARLY
  wire          commit    = ctl_addr & ~ctl_refuse;   // the mutant: switch on the write itself
`else
  wire          commit    = usb_apv & (e_usb_clr | acmt);
`endif
  always @(posedge clk or negedge rst_n_s) begin
    if (!rst_n_s) begin
      usb_addr <= 7'd0; usb_apend <= 7'd0; usb_apv <= 1'b0;
      usb_fence <= 1'b0;
    end else begin
      if (ctl_addr && !ctl_refuse) begin
        usb_apend <= ub_in[6:0];
        usb_apv   <= 1'b1;
      end
      if (ctl_ack) usb_fence <= 1'b0;
`ifdef M_ADDR_EARLY
      if (commit) begin usb_addr <= ub_in[6:0]; usb_apv <= 1'b0; end
`else
      if (commit) begin usb_addr <= usb_apend; usb_apv <= 1'b0; end
`endif
      if (e_usb_brst) begin
`ifndef M_RST_KEEP_ADDR
        usb_addr  <= 7'd0;
`endif
        usb_apend <= 7'd0;
        usb_apv   <= 1'b0;
`ifndef M_RST_NO_FENCE
        usb_fence <= 1'b1;
`endif
      end
    end
  end
  // ub_wp: bytes taken this load, the length byte included; ub_rp: the next
  // line byte for the engine (both declared above the store)
  assign        ub_in   = {tx_asm[7:4], ui_in[4:1]};     // the byte this push completes
  wire [3:0]    ub_nb   = ub_len[6:3] + {3'd0, |ub_len[2:0]};   // ceil(length / 8)
  // M_CDC_RAW_WR (Wilson 11-10, CDC bundle): ONE capture site qualified by the
  // UNSYNCHRONISED WR pad instead of nib_lo -- gate_cdc_qual must go red
`ifdef M_CDC_RAW_WR
  wire          ub_wbyte  = ui_in[6] & tx_half & ub_tag;
`else
  wire          ub_wbyte  = nib_lo & ub_tag;
`endif
  // bundle 6 (Q5): bit 7 of the length byte is the endpoint, 6:0 the length
  wire          ub_len_ok = (ub_in[6:0] != 7'd0) && (ub_in[6:0] <= 7'd112);
  // bundle 6: and refused while the reset fence is up (addition A).
  // `M_BUF_NO_REFUSE`: a write while READY is not refused -- it starts a new
  // load OVER the unACKed packet (what an unguarded buffer would do)
`ifdef M_BUF_NO_REFUSE
  assign        ub_wpe    = ub_ready ? 5'd0 : ub_wp;
  wire          ub_refuse = usb_fence | ((ub_wpe == 5'd0) & ~ub_len_ok);
`else
  assign        ub_wpe    = ub_wp;
  wire          ub_refuse = ub_ready | usb_fence | ((ub_wp == 5'd0) & ~ub_len_ok);
`endif
  assign        ub_bwe    = ub_wbyte & ~ub_refuse & (ub_wpe != 5'd0);
  // ⛔ CDC bundle: the buffer write lands one cycle after its push (ub_bwe_q),
  // so a read must not meet it -- a 1-byte packet's only byte is written in
  // the cycle READY first allows a read (the SRAM arm already holds bre off
  // on bwe; the flop / latch arms' ubuf has no such order)
  assign        ub_bre    = ub_ready & ~ub_bv & ~ub_pend & (ub_rp < ub_nb) & ~ub_bwe_q;
  wire          ub_pop    = e_host_pop & ub_sel & ub_bv;
  always @(posedge clk or negedge rst_n_s) begin
    if (!rst_n_s) begin
      ub_ready <= 1'b0; ub_pend <= 1'b0; ub_on_q <= 1'b0; ub_bv <= 1'b0;
      ub_len <= 7'd0; ub_wp <= 5'd0; ub_rp <= 4'd0; ub_byte <= 8'h00;
      ub_ep <= 1'b0; ub_bwe_q <= 1'b0; ub_bwi_q <= 4'd0;
    end else begin
      ub_on_q <= e_usb_on;
      ub_bwe_q <= ub_bwe;                          // CDC bundle: registered write
      ub_bwi_q <= ub_wpe[3:0] - 4'd1;
      // M_CDC_UB_UNGATED (Wilson 11-10, CDC bundle): the length register samples
      // the raw nibble pins every cycle -- gate_cdc_qual must go red on ub_len
`ifdef M_CDC_UB_UNGATED
      ub_len <= ub_in[6:0];
`endif
      // load
      if (ub_wbyte && !ub_refuse) begin
        if (ub_wpe == 5'd0) ub_len <= ub_in[6:0];
        if (ub_wpe == 5'd0) ub_ep  <= ub_in[7];
        ub_wp <= ub_wpe + 5'd1;
        if (ub_wpe == 5'd0) ub_ready <= 1'b0;    // (only the mutant writes while READY)
        if (ub_wpe != 5'd0 && ub_wpe[3:0] == ub_nb) begin
          ub_ready <= 1'b1;
          ub_rp    <= 4'd0;
          ub_bv    <= 1'b0;
        end
      end
      // read: one line byte ahead of the engine
      if (ub_bre_go) ub_pend <= 1'b1;
      if (ub_pend) begin
        ub_byte <= ub_brd;
        ub_bv   <= 1'b1;
        ub_pend <= 1'b0;
      end
      if (ub_pop) begin
        ub_bv <= 1'b0;
        ub_rp <= ub_rp + 4'd1;
      end
      // a finished send rewinds the read side (a retransmit resends it)
      if (e_usb_sent) begin
        ub_rp <= 4'd0; ub_bv <= 1'b0; ub_pend <= 1'b0;
      end
      // the program's clear (after an ACK), the lane going live, a reload:
      // the load starts again at the length byte
      // bundle 6: and the hardware address commit on a token to the pending
      // address (the lost-ACK case: the stale ZLP must never go out)
      if (e_usb_clr || (e_usb_on && !ub_on_q) || reload_flush || (usb_apv && acmt)) begin
        ub_ready <= 1'b0; ub_wp <= 5'd0; ub_rp <= 4'd0; ub_bv <= 1'b0; ub_pend <= 1'b0;
      end
      // bundle 6: a bus reset empties the buffer (Default state, §2)
      if (e_usb_brst) begin
`ifndef M_RST_KEEP_READY
        ub_ready <= 1'b0;
`endif
        ub_wp <= 5'd0; ub_rp <= 4'd0; ub_bv <= 1'b0; ub_pend <= 1'b0; ub_ep <= 1'b0;
      end
    end
  end

  always @(posedge clk or negedge rst_n_s) begin
    if (!rst_n_s) begin
      tx_asm <= 8'h00; tx_half <= 1'b0; tx_tag <= 2'd0;
      tx_full_sticky <= 1'b0;
      for (ti = 0; ti < TXN; ti = ti + 1) begin
        tx_cnt[ti] <= 2'd0;
        tx_wp[ti]  <= 1'b0;
        tx_rp[ti]  <= 1'b0;
      end
    end else begin
      // ⭐ HIGH NIBBLE FIRST, and THE TAG IS LATCHED WITH IT. A host that
      // changed the tag pins between the two pushes of one byte would otherwise
      // split that byte across two queues; latching at the first push makes the
      // byte and its destination one object.
      if (push_rise) tx_half <= ~tx_half;
      if (push_rise && !tx_half) begin
        tx_asm[7:4] <= ui_in[4:1];
        tx_tag      <= tx_tag_pins;
      end
      // ⛔⛔ CDC bundle (Wilson 11-10): the LOW nibble is captured too, on the
      // same synchronised edge, so the response buffer's write data comes from
      // a flop -- no raw pin reaches the SRAM macro's inputs (bwd = tx_asm)
      if (nib_lo) tx_asm[3:0] <= ui_in[4:1];

      if (do_push) begin
        tx_mem[{tx_tag, tx_wp[tx_tag]}] <= {tx_asm[7:4], ui_in[4:1]};
        tx_wp[tx_tag]                   <= ~tx_wp[tx_tag];
      end
      // ⭐ ONE ASSIGNMENT PER COUNTER, with the same-queue push+pop enumerated.
      // Different queues are independent, so each updates on its own.
      for (ti = 0; ti < TXN; ti = ti + 1) begin
        if (do_popq[ti]) tx_rp[ti] <= ~tx_rp[ti];
        if (do_push && tx_tag == ti[1:0] && do_popq[ti])
          tx_cnt[ti] <= tx_cnt[ti];             // one in, one out
        else if (do_push && tx_tag == ti[1:0])
          tx_cnt[ti] <= tx_cnt[ti] + 2'd1;
        else if (do_popq[ti])
          tx_cnt[ti] <= tx_cnt[ti] - 2'd1;
      end

      // ⛔ A PUSH ON A FULL QUEUE IS REPORTED, NEVER A STALL. The host has no
      // back-pressure pin, so the only honest answer is a sticky flag in the
      // status frame -- the same reasoning as RX overflow: a host that has
      // stopped reading cannot be told by a pin it is not reading.
      if (nib_lo && !do_push && !ub_tag && !ctl_tag) tx_full_sticky <= 1'b1;
      if (ub_wbyte && ub_refuse)         tx_full_sticky <= 1'b1;   // bundle 5: refused
      if (ctl_refuse)                    tx_full_sticky <= 1'b1;   // bundle 6: a refused control record
      // ⛔⛔ RELOAD IS A CLEAN SLATE (Wilson Q2, rule 1): the synchronised PROG
      // rise empties every TX queue and a half-assembled byte. Pushes while
      // PROG is high are store writes (`push_rise` is gated by `run`), so no
      // legitimate byte is lost. After a reload, TX starts with the first byte
      // pushed after PROG falls. Last assignment wins over a same-cycle push.
      // The sticky TX-FULL is status, not queue state, and is kept.
      if (reload_flush) begin
        tx_half <= 1'b0;
        for (ti = 0; ti < TXN; ti = ti + 1) begin
          tx_cnt[ti] <= 2'd0;
          tx_wp[ti]  <= 1'b0;
          tx_rp[ti]  <= 1'b0;
        end
      end
    end
  end

  pe_engine #(
      .N_LANES(N_LANES), .AW(AW), .N_PINS(N_PINS), .N_UIO(8),
      .TS_W(TS_W), .DLY_W(DLY_W), .D_W(D_W), .SPL(SPL),
      .EN_SLOTBUF(EN_SLOTBUF), .EN_SYMGEN(EN_SYMGEN), .EN_FLAGS(EN_FLAGS), .EN_DS(EN_DS),
      .EN_WIN(EN_WIN), .EN_CRC(EN_CRC), .REC_MASK(REC_MASK), .CAN_LANE(CAN_LANE), .CAN_SJW(CAN_SJW), .EN_CAN(EN_CAN),
      // ⭐ PASSED THROUGH so a bench can shorten the prescaler and reach the
      // bus-fault bound in hundreds of cycles instead of 1.75 million.
      .CK_STRETCH_PRE(CK_STRETCH_PRE), .CK_STRETCH_TO(CK_STRETCH_TO),
      // ⭐ PASSED THROUGH so a bench can build the zero-hold defect and an
      // over-long hold, which is what prices the t_HD;DAT requirement at both
      // ends rather than only at its floor.
      .SDA_HOLD_NS(SDA_HOLD_NS), .CLK_PERIOD_PS(CLK_PERIOD_PS)
  ) u_eng (
      .clk(clk), .rst_n(eng_rst_n), .por_n(rst_n_s), .run(eng_run),
      .s_raddr(e_raddr), .s_re(e_re), .s_rdata(s_rdata),
      .s_wraddr_bk(e_wraddr_bk), .s_wre(e_wre),
      .s_wrdata(s_wrdata),
      .pin_out(e_pin_out), .pin_oe(e_pin_oe), .pin_inv(e_pin_inv),
      .pin_isck(e_pin_isck),
      .pin_in(pin_in),
      .pin_rise(pin_rise), .pin_fall(pin_fall),
      .host_data(tx_head), .host_valid(tx_valid), .host_pop(e_host_pop),
        .host_lane(e_host_lane), .host_q(e_host_q),
      .lane_underrun(e_under), .lane_overflow(e_ovf), .sticky_ovr(e_ovr),
        .cfg_err(e_cfg_err),
        .clk_stretch(e_clk_stretch),
      .rx_data(e_rx_data), .rx_lane(e_rx_lane), .rx_push(e_rx_push),
      .usb_ready(ub_ready), .usb_blen(ub_len),
      .usb_on(e_usb_on), .usb_sent(e_usb_sent), .usb_clr(e_usb_clr),
      .usb_addr(usb_addr), .usb_apend(usb_apend), .usb_apv(usb_apv), .usb_bep(ub_ep),
      .usb_brst(e_usb_brst), .usb_acmt(e_usb_acmt),
      .win_fire_o(e_win_fire), .win_early_o(e_win_early),
      .busy(e_busy)
  );

  // =====================================================================
  // THE READBACK / RX SERIALISER -- 3 pins, and it is OFF THE ENGINE.
  // ⛔ As a LANE it would take a scheduling slot, enter every other lane's
  //    interference sum and -- being the longest action -- become the blocking
  //    term max{C_j - 1} for all of them. As dedicated hardware it costs ZERO
  //    schedulability budget, so nothing in A2, the frontier or 1.6 moves.
  // ⭐ It has TWO jobs: the RX payload in run mode, and the program readback in
  //    load mode. The second exists because leaving the readback on the
  //    protocol pins made it a PERIPHERAL DRIVER -- a constructed 64-byte image
  //    clocked WREN+WRITE into the FRAM, 4 writes, on an image that fits.
  // ⛔ The STATUS BYTE is framed INTO the stream, because a host that has
  //    stopped reading cannot be told by a pin it is not reading. RX overflow is
  //    a sticky flag in-stream, never a stall.
  // =====================================================================
  reg       ser_d, ser_s, ser_v;
  // THE FRAME IS 12 BITS: {marker, kind[2:0], data[7:0]}, and it was 9.
  // It carried only {marker, data}, so a payload frame could not say WHICH
  // lane produced it -- and worse, a READBACK byte and an RX payload byte
  // BOTH used marker = 0, so the two were already indistinguishable on the
  // wire and were being told apart by which mode the host believed it was in.
  // THE MARKER IS SHIFTED OUT LAST, so a variable-length frame is not an
  // option: the host cannot know a frame's width until it has already read
  // most of it. Both frame types therefore widen together.
  // `kind` RESOLVES BOTH QUESTIONS AT ONCE:
  //     marker 1              -> STATUS           (kind = KIND_NONE)
  //     marker 0, kind 0..4   -> RX PAYLOAD from THAT LANE
  //     marker 0, kind 7      -> READBACK byte, not a lane
  // Cost: 3 flops on `ser_sh`. `ser_cnt` already had the range.
  localparam [2:0] KIND_NONE = 3'd7;    // "not a lane"
  // ⭐ bundle 6 (Wilson 11-09, Q2): kind 5 = the USB BUS RESET notice
  // (marker 0, data 0). Kinds 5 and 6 were free; 6 stays free.
  localparam [2:0] KIND_USBRST = 3'd5;
  reg       rn_pend;                    // a reset notice not yet framed
  // ⭐ kind 6 = the WINDOW VERDICT notice (Wilson 12-01: a poset window that fails early and
  // one that fails late are different bugs on the bus under test, so the host must tell them
  // apart -- without a new status bit). Data = {early, 4'b0, lane}. One pending flop and one
  // early flop per lane, so two lanes firing in one cycle both reach the host; the lowest
  // lane frames first. Framed after any payload and after the reset notice. Only a WINDOWED
  // ARM (WIN, 12-01) can raise it, so no earlier image ever sees a kind-6 frame.
  // `M_WIN_NOTE_SIDE` frames every verdict as LATE (run_window's must-fire).
  localparam [2:0] KIND_WIN = 3'd6;
  reg  [N_LANES-1:0] wn_pend, wn_early;
  wire               wn_any = |wn_pend;
  reg  [LW-1:0]      wn_sel;
  wire [2:0]         wn_sel3 = wn_sel;     // the frame's 3-bit lane field (kind is 3 bits too)
  integer            wn_k, wn_j;   // one loop variable per always block: a shared one is a 2-driver reg in synthesis
  always @* begin
    wn_sel = {LW{1'b0}};
    for (wn_k = N_LANES - 1; wn_k >= 0; wn_k = wn_k - 1)
      if (wn_pend[wn_k]) wn_sel = wn_k[LW-1:0];
  end
  // THE EXPLICIT WIDTH ABOVE MUST EQUAL `LW`, AND THE CHECK IS IN THE
  // TOOLCHAIN, NOT HERE. `e_rx_lane` is declared [2:0] because `LW` is not in
  // scope that early; if `N_LANES` grew past 8 then `LW` would become 4 and
  // the explicit 3 would SILENTLY TRUNCATE the lane id -- a byte attributed to
  // the WRONG lane, which is the exact failure this field exists to prevent.
  // The `kind` field in the frame is 3 bits too, so growing past 7 lanes needs
  // the frame widened as well.
  // A generate-guarded zero-width net was tried here as a compile-time
  // assertion and iverilog accepted `wire x[-1:0]` SILENTLY -- it was
  // decoration, which is worse than nothing because it reads as a guard.
  // Priced by inverting it: the build stayed green. ⇒ The real check lives in
  // `model/part1_param_contract.py`, which runs in CI.
  reg [11:0] ser_sh;                    // {marker, kind[2:0], data[7:0]}
  reg [3:0] ser_cnt;
  localparam [3:0] FRAME_LEN = 4'd12;
  reg       ser_phase;
  reg [7:0] status_byte;
  reg       status_turn;
  // the ERROR bits only -- status_byte[0] is the always-1 alive bit, so
  // including it would make the stream permanently busy.
  // ⛔⛔ AN RX PENDING REGISTER, BECAUSE PRIORITY AT THE QUEUE POINT IS NOT
  // ENOUGH. `e_rx_push` is a ONE-CYCLE PULSE, so a payload arriving while any
  // frame is shifting was simply LOST -- and once a sticky flag trips,
  // self-started status fills every idle slot, so "status competes with RX"
  // would have meant dropped bytes, not just delay. Holding the payload one
  // deep makes "no RX payload pending" a thing that can be tested, which is
  // what lets status self-start safely.
  // ⚠ ONE DEEP, NOT A FIFO: the serialiser takes 18 cycles per frame and the
  // fastest RX lane delivers a byte every 414, so one holding register is two
  // orders of margin. A second pulse arriving while one is still pending is a
  // genuine overrun and is reported, never silently dropped.
  reg       rx_pend;
  reg [7:0] rx_pend_data;
  reg [LW-1:0] rx_pend_lane;            // travels WITH the byte
  reg       rx_drop_sticky;           // status bit 6

  wire      status_pending = cfg_err_any | tx_full_sticky | e_ovr
                           | rx_drop_sticky
                           | (|e_ovf) | (|e_under);

  always @(posedge clk or negedge rst_n_s) begin
    if (!rst_n_s) begin
      ser_d <= 1'b0; ser_s <= 1'b0; ser_v <= 1'b0;
      rx_pend <= 1'b0; rx_pend_data <= 8'h00;
      rx_pend_lane <= {LW{1'b0}};
      rx_drop_sticky <= 1'b0;
      rn_pend <= 1'b0;
      wn_pend <= {N_LANES{1'b0}}; wn_early <= {N_LANES{1'b0}};
      ser_sh <= 12'h000; ser_cnt <= 4'd0; ser_phase <= 1'b0;
      status_byte <= 8'h00; status_turn <= 1'b0;
      rb_ptr <= {AW{1'b0}}; rb_addr <= {AW{1'b0}}; rb_bit <= 3'd0; rb_re <= 1'b0;
      rb_prime <= 2'd0;
    end else begin
      // the sticky status, assembled once so both modes frame the same byte
      // ⭐ bit 4 = TX-FULL, which F1's status list named and nothing carried.
      // ⭐ bit 5 = CONFIG_ERR (1.6s): the program named an open-drain lane on
      // a `uo_out` pin, so the chip REFUSED TO RUN it. The host learns why
      // from the stream rather than from a part that sits silent.
      // ⭐ bit 6 = RX-DROP: a payload arrived while one was still pending.
      // ⭐ bit 7 = CLOCK-STRETCH: a clocked SHIFTIN consume point found no
      // captured bit, so the peer held the clock past this lane's next
      // dispatch. ⛔ THIS BIT WAS THE HARDCODED 0, which is why adding it
      // changes no existing program's status byte: any image that never runs
      // a clocked SHIFTIN leaves it 0, exactly as the literal did. The
      // bit-identity condition is not weakened by it.
      status_byte <= {e_clk_stretch, rx_drop_sticky, cfg_err_any, tx_full_sticky,
                      e_ovr, |e_ovf, |e_under, 1'b1};
      rb_re <= 1'b0;
      // capture the RX pulse the instant it appears, whatever the serialiser
      // is doing. ⛔ A second pulse while one is pending is an OVERRUN: the
      // host is told, because the alternative is a byte that never existed.
      if (e_rx_push) begin
        if (rx_pend) rx_drop_sticky <= 1'b1;
        else begin
          rx_pend      <= 1'b1;
          rx_pend_data <= e_rx_data;
          rx_pend_lane <= e_rx_lane;
        end
      end

      // ⛔ Q2 RX side: a received byte the host has not read yet is cleared
      // by the reload too (HOST_INTERFACE: drain RX before raising PROG).
      if (reload_flush) rx_pend <= 1'b0;
      // bundle 6: a bus reset raises the notice; it is framed below, after
      // any pending payload. Its own flop, so it is never dropped.
      if (e_usb_brst) rn_pend <= 1'b1;
      if (reload_flush) rn_pend <= 1'b0;
      // the window verdicts: latched per lane the cycle they fire (framed below)
      for (wn_j = 0; wn_j < N_LANES; wn_j = wn_j + 1)
        if (e_win_fire[wn_j]) begin
          wn_pend[wn_j]  <= 1'b1;
`ifdef M_WIN_NOTE_SIDE
          wn_early[wn_j] <= 1'b0;
`else
          wn_early[wn_j] <= e_win_early[wn_j];
`endif
        end
      if (reload_flush) wn_pend <= {N_LANES{1'b0}};
      if (ser_cnt != 4'd0) begin
        // shifting a frame out: one bit per two cycles, strobe in the middle
        ser_phase <= ~ser_phase;
        if (ser_phase) begin
          ser_sh  <= {1'b0, ser_sh[11:1]};
          ser_cnt <= ser_cnt - 4'd1;
          ser_s   <= 1'b0;
        end else begin
          ser_d <= ser_sh[0];
          ser_s <= 1'b1;
        end
        ser_v <= 1'b1;
      end else begin
        ser_s <= 1'b0;
        ser_v <= 1'b0;
        ser_phase <= 1'b0;
        // ⭐ ALTERNATE payload and status, so liveness is in the stream even
        //   when no payload is moving.
        if (status_turn) begin
          ser_sh      <= {1'b1, KIND_NONE, status_byte};
          ser_cnt     <= FRAME_LEN;
          status_turn <= 1'b0;
        end else if (prog_mode) begin
          // ⛔ THE SERIAL RX VIEW IS UNCONDITIONAL. This was wrapped in
          // `if (RX_SERIAL != 0)` until the coverage sweep showed the
          // parameter was overridden NOWHERE in the tree: its only two
          // references were the declaration and this use, so the implicit
          // `else` was shipped source that no configuration executed. The
          // sweep offered two honest resolutions -- sweep it as a build arm
          // the way `SPL_CFG = 1` is, or delete it -- and DELETE was ruled.
          // ⚠ The parameter's stated justification in the Part 1 contract and
          // the S2 freeze was "the sweep needs to be able to turn it off to
          // measure what it costs". That was never exercised in any arm, which
          // is exactly why it went: an unexercised knob is not a priced one.
          // ⛔⛔ PRIME BEFORE FRAMING, and `rb_addr` alone was not enough.
          // Latching the pre-increment address made byte 0 REACHABLE, but a
          // frame is queued from `s_rdata` in the same breath as the read is
          // REQUESTED, so frame 1 still carried whatever the register held
          // from the previous walk: the stream read 0x22(stale), 0xAA, 0x22,
          // ... with the image's own byte 0 arriving SECOND.
          // ⭐ So the first two visits issue the read and let it land,
          // queueing NO frame; from then on every frame carries the byte its
          // own request fetched and byte 0 is the FIRST payload. This is the
          // same prime-before-release shape the engine already uses, for the
          // same reason: a pipeline's first output is not data.
          if (rb_prime != 2'd2) begin
            if (rb_prime == 2'd0) begin
              rb_addr <= rb_ptr;            // address 0, pre-increment
              rb_ptr  <= rb_ptr + 1'b1;
              rb_re   <= 1'b1;
            end
            rb_prime <= rb_prime + 2'd1;
          end else begin
            ser_sh  <= {1'b0, KIND_NONE, s_rdata};
            ser_cnt <= FRAME_LEN;
            rb_addr <= rb_ptr;          // THE PRE-INCREMENT ADDRESS
            rb_ptr  <= rb_ptr + 1'b1;
            rb_re   <= 1'b1;
            status_turn <= 1'b1;
          end
        end else if (rx_pend) begin
          // ⭐ A PAYLOAD ALWAYS WINS THE NEXT FRAME SLOT. Checked before the
          // self-started status below, so a set sticky flag can never push data
          // out of the stream -- it only fills slots the payload did not want.
          // THE LANE TRAVELS WITH THE BYTE, which is the whole point: it is
          // taken from `rx_pend_lane`, captured at the push, and NOT from
          // whatever lane the engine happens to be running now.
          // M_RX_NO_LANE pins the field to 0, which is what shipped in effect
          // -- every received byte looking like lane 0's -- so the field is
          // PRICED rather than only ever seen to carry the right value. ⚠ Note
          // the mutant is NOT "no field at all": the frame keeps its width, so
          // the bench still decodes and the failure is an ATTRIBUTION error
          // rather than a framing one. A mutant that broke the framing would
          // be killed by the wrong assertion.
`ifdef M_RX_NO_LANE
          ser_sh      <= {1'b0, 3'd0, rx_pend_data};
`else
          ser_sh      <= {1'b0, rx_pend_lane, rx_pend_data};
`endif
          ser_cnt     <= FRAME_LEN;
          rx_pend     <= 1'b0;
          status_turn <= 1'b1;
        end else if (rn_pend && !e_usb_brst) begin
          // bundle 6: the USB bus reset notice (kind 5)
          ser_sh      <= {1'b0, KIND_USBRST, 8'h00};
          ser_cnt     <= FRAME_LEN;
          rn_pend     <= 1'b0;
          status_turn <= 1'b1;
        end else if (wn_any && !(|e_win_fire)) begin
          // the window verdict notice (kind 6): {early, 0000, lane}
          ser_sh      <= {1'b0, KIND_WIN, wn_early[wn_sel], 4'b0000, wn_sel3};
          ser_cnt     <= FRAME_LEN;
          wn_pend[wn_sel] <= 1'b0;
          status_turn <= 1'b1;
        end else if (status_pending) begin
          // ⛔⛔ A SILENT PART CANNOT REPORT WHY IT IS SILENT. In run mode the
          // stream only ever carried a status frame AFTER a payload frame, so
          // with no RX traffic NOTHING was emitted at all -- and a program the
          // chip REFUSES to run produces no traffic by definition. CONFIG_ERR
          // was therefore unreadable exactly when it mattered.
          // ⚠ The comment above claims "liveness is in the stream even when no
          // payload is moving". That was true of the intent and not of the code.
          // ⭐ RATE-LIMITED BY THE FLAGS THEMSELVES, not by a timer: status is
          // self-started only while a sticky error is set. An unconditional
          // idle heartbeat would emit a frame every 18 cycles and, because
          // `e_rx_push` is a PULSE that is lost while a frame shifts, would
          // turn the heartbeat into RX overflow -- paying for liveness with the
          // data it exists to report. 1.6p prices that channel at 2.2 %.
          ser_sh      <= {1'b1, KIND_NONE, status_byte};
          ser_cnt     <= FRAME_LEN;
        end
      end
    end
  end

  // =====================================================================
  // ⛔⛔ THE MISO OUTPUT ENABLE -- ASYNC CLEAR ON CS RISING (1.6r)
  // =====================================================================
  // CS is active LOW, so "deselected" is CS high, and that level async-clears
  // the enable. ⭐ The pin is still a flop's Q, so F2 holds.
  wire cs_deasserted = uio_in[CS_PIN];

  // ⭐⭐ SILICON FIX #6 (ruling CS1): THE CLEAR'S RELEASE MUST FIND D = 0.
  // CS falls at any instant relative to `clk`, so the async clear can be
  // released inside the flop's recovery window -- harmless only if D is
  // already 0 then. It was NOT: the engine holds `pin_oe[MISO]` = 1 between
  // transactions, and `test/inv_cdc.vh` saw D = 1 on the first CS fall of
  // corpus_sptgt (CDC2 D5; the "benign" argument was refuted by its own
  // check). So D is qualified by the SYNCHRONISED CS (`uio_q1`): it stays 0
  // until the uio synchroniser has seen CS low, and a marginal release
  // resolves to 0 by construction. The clear on CS high is unchanged: MISO
  // still releases the instant the master deselects. Cost: one gate. The
  // enable now rises 2 cycles after CS falls (docs/HOST_INTERFACE.md).
  // ⛔ M_CS_RAW_D restores the unqualified D input.
  reg miso_oe_q;
`ifdef M_CS_RAW_D
  wire miso_oe_d = e_pin_oe[MISO_PIN] & run;
`else
  wire miso_oe_d = e_pin_oe[MISO_PIN] & run & ~uio_q1[CS_PIN];
`endif
  always @(posedge clk or posedge cs_deasserted or negedge rst_n_s) begin
    if (!rst_n_s)            miso_oe_q <= 1'b0;
    else if (cs_deasserted)  miso_oe_q <= 1'b0;   // ASYNC release
    else                     miso_oe_q <= miso_oe_d;
  end

  // =====================================================================
  // OUTPUT MUX -- every bit below is a REGISTERED value or a constant tie.
  // ⛔ No combinational function of the store reaches a pin. That is ruling F2,
  //    and it is also what retired the 18.4388-of-20 ns feedthrough.
  // =====================================================================
  // ---- `uio`: engine bits 0..7, with MISO's enable from the async-clear flop
  wire [7:0] uio_oe_eng = e_pin_oe[7:0];
  wire [7:0] uio_oe_run = (uio_oe_eng & ~(8'b1 << MISO_PIN))
                        | ({7'b0, miso_oe_q} << MISO_PIN);

  // ⛔⛔ THE `prog_mode` MUX IS GONE, AND F2 FACE 3 IS WHY. It used to read
  //   assign uio_oe  = prog_mode ? 8'h00 : uio_oe_run;
  //   assign uio_out = prog_mode ? 8'h00 : e_pin_out[7:0];
  // which is a COMBINATIONAL function of `prog_mode` = `ui_in[7] & ena`, a RAW
  // ASYNCHRONOUS INPUT. The first real gate-level netlist showed all 16
  // `uio_out`/`uio_oe` bits driven by `and2`/`nor2` rather than a flop: a host
  // transition on prog_mode could glitch every uio pin, and SCL and SCLK are in
  // that bank, where a glitch is an EXTRA CLOCK EDGE -- a corruption, not a
  // margin problem. Ruling F2 exists for precisely this.
  // ⭐ LOAD MODE STILL RELEASES EVERY `uio`, but now at the SOURCE: the engine
  // clears `pin_oe` in its `!run` branch, so the release happens behind the
  // flop that was already there and every bit here is a flop Q.
  // ⭐⭐ AND MISO'S ASYNC CLEAR SURVIVES, which a 16-flop output register would
  // have destroyed: 1.6r requires `uio_oe[MISO]` to release ASYNCHRONOUSLY on
  // CS, so re-registering it would have made the release synchronous and broken
  // the ruling while satisfying F2. `miso_oe_q` reaches the pin directly, still
  // a flop Q, still async-cleared -- the two rulings are compatible only
  // because the fix went upstream rather than downstream.
  // ⛔ M_COMB_OUT restores the defect, so the local F2 check is PRICED: a
  // structural check that has only ever been seen pass has unknown strength,
  // and this one is new. The mutant must make it RED.
`ifdef M_COMB_OUT
  assign uio_oe  = pm_pin ? 8'h00 : uio_oe_run;
  assign uio_out = pm_pin ? 8'h00 : e_pin_out[7:0];
`else
  assign uio_oe  = uio_oe_run;
  assign uio_out = e_pin_out[7:0];
`endif

  // ---- `uo_out`: 4 protocol + 3 serial + 1 spare
  // ⛔ In LOAD MODE the 4 protocol outputs are HELD AT IDLE (high), not used for
  //    readback. Readback goes out on the serial trio above. This is the fix for
  //    the constructed-image FRAM write.
  // ⛔⛔ RULING CE2 -- CLK_INV, AND WHY ONLY HERE. An inverted clock pin turns
  // SPI mode 3 into mode 1 and mode 0 into mode 2 with the phase machine
  // untouched (the push-pull capture fires at the engine's own HIGH phase,
  // which on an inverted pin IS the falling edge modes 1/2 sample on). The XOR
  // sits BEFORE `uo_q`, so every `uo_out` bit is still a flop Q (F2). On `uio`
  // the only place left would be after the last flop -- F2 forbids it, so a
  // `uio` clock with CLK_INV is refused by the toolchain and never set.
  // ⚠ THE IDLE LEVEL FLIPS ONCE, when the header loads: before it every
  // protocol output idles high; after it an inverted SCK idles low. Headers
  // load before any dispatch, so CS is still deasserted -- a bench checks it.
  // `M_CLKINV_IGNORED` drops the XOR.
  // ⛔⛔ OPTION 1' (Wilson): A TWO-PHASE HALT. Forcing all four protocol
  // outputs high in ONE cycle raised CS and SCK on the same edge, and on real
  // pads skew decides which lands first: SCK first after 7 bits makes an SPI
  // peer complete a byte with a stale 8th bit and WRITE it. So in the FIRST
  // PROG cycle (`prog_rise`) every output except a declared clock pin goes
  // idle, and the clock pins hold their running level; from the second cycle
  // all four are forced as before. CS therefore leads any halt-caused SCK
  // edge by a full clock. `M_ONE_PHASE_HALT` restores the single-phase force.
`ifdef M_ONE_PHASE_HALT
  wire [3:0] halt_force = 4'b1111;
`else
  wire [3:0] halt_force = prog_rise ? ~e_pin_isck[11:8] : 4'b1111;
`endif
`ifdef M_CLKINV_IGNORED
  wire [3:0] run_out   = e_pin_out[11:8];
`else
  wire [3:0] run_out   = e_pin_out[11:8] ^ e_pin_inv[11:8];
`endif
  wire [3:0] proto_out = pm_pin ? (halt_force | (run_out & ~halt_force))
                                   : run_out;

  reg [7:0] uo_q;
  always @(posedge clk or negedge rst_n_s) begin
    // ⭐ RESET: the 4 protocol outputs go HIGH (forced -- `uo_out` cannot
    //    release), the serial trio goes low, the spare goes low.
    if (!rst_n_s) uo_q <= 8'h0F;
    else        uo_q <= {1'b0, ser_v, ser_s, ser_d, proto_out};
  end
  assign uo_out = uo_q;

  // ---- unused -----------------------------------------------------------
  // ⭐ `ui_in[4:1]` IS NO LONGER UNUSED -- it is the TX payload nibble, which
  // is the whole point of the fix above. `uio_q2` is the edge-detect tail.
  wire _unused = &{e_busy, uio_q2, 1'b0};   // `ena` is read via `ena_sync` (CDC2)

endmodule

// ---------------------------------------------------------------------------
// ============================================================================
// pe_pit_s0 -- v2 PIT chunk 2: STAGE 0 (multi-wire roles) IN RTL. Bit-exact
// against the frozen model's stage0 (pit_golden.py e55d0b63) run on the capture
// AS STORED (pit_capture_golden.decode: whole records, saturating intervals,
// levels rebuilt from byte 39). Stamped prediction: rulings pit_rtl_c2.ea932f34.
// FULLY SEQUENTIAL (Wilson 10-29): every quantity is a FOLD over one WALK of the
// stored records -- a bit-serial decode of bytes 128.. through the store's
// narrow read port, idle in SNIFF -- and the phases replay stage0 in its exact
// order: the pair loop (c ascending, d ascending, roles mutated in place), the
// FRAME pass (clocks ascending), the AMBIGUOUS rule (FRAME wires in INSERTION
// order, as a Python dict iterates), the rate floor. Medians are exact: a
// binary search on value, one walk per bit, the model's own indices.
// The role table (bytes 32..38): wire w's 7 bits {change level, partner (3),
// role (3)} at bit 7w of a 56-bit word; byte 32 + i = its bits 8i+7 .. 8i.
// ============================================================================
module pe_pit_s0 #(parameter integer AW = 9, parameter integer PW = 0) (
    input  wire          clk,
    input  wire          rst_n,
    input  wire          run,          // SNIFF running (low: clear, ready for a new capture)
    input  wire          start,        // the capture has stopped and written its status
    input  wire [13:0]   n_rec,        // whole records stored
    input  wire [7:0]    lv0,          // the starting levels (byte 39)
    output wire          re,           // the decoder's reads, or stage 3's (after every walk)
    output wire [AW-1:0] raddr,
    output wire          rhi,          // stage 3's read is in the store's spare half (12-02)
    input  wire [7:0]    rdata,
    output wire          we,
    output wire [AW-1:0] waddr,
    output wire          whi,          // stage 3's write is in the spare half (12-02)
    output wire [7:0]    wdata,
    output reg           done,
    // the clocked bus's second capture (Wilson 11-06): its configuration to pe_pit
    output reg           ck_arm,
    output reg           ck_i2c,
    output reg  [2:0]    ck_c, ck_d, ck_f,
    output reg           ck_act,
    output reg           ck_edge,
    input  wire          ck_done,
    input  wire [AW-1:0] ck_wp,
    input  wire [7:0]    ck_nmsg
);
  // ---- widths and codes -----------------------------------------------------
  localparam integer TW  = 25;               // t: ~341 records x 0xFFFF
  localparam integer NW  = 9;                // a count of records / edges
  localparam integer IVW = 16;               // a stored interval
  localparam [13:0] N_RAW = 14'd16;
  localparam [2:0] R_NONE = 3'd0, R_CLOCK = 3'd1, R_SYNC = 3'd2, R_FRAME = 3'd3,
                   R_AMBIG = 3'd4, R_CLOCK_I2C = 3'd5, R_SYNC_I2C = 3'd6, R_REFUSED = 3'd7;
  localparam [NW-1:0] MIN_CLOCK_EDGES = 9'd16;   // S0_MIN_CLOCK_EDGES
  localparam [TW-1:0] RATE_FLOOR      = 25'd8;   // S0_RATE_FLOOR
  localparam [AW-1:0] CAP_BASE = 9'd128, TABLE_AT = 9'd32;
  localparam [NW-1:0] ONE = {{(NW-1){1'b0}}, 1'b1};

  // ===========================================================================
  // THE DECODER: one walk = every stored record in order, one bit a cycle.
  // ===========================================================================
  localparam [1:0] D_IDLE = 2'd0, D_REQ = 2'd1, D_LAT = 2'd2, D_BIT = 2'd3;
  localparam [2:0] F_RAW = 3'd0, F_K = 3'd1, F_Q = 3'd2, F_LO = 3'd3, F_ESC = 3'd4, F_MASK = 3'd5;
  reg  [1:0]     ds;
  reg            dload;
  reg  [7:0]     sh;
  reg  [3:0]     nb;
  reg  [2:0]     fs;
  reg  [4:0]     fc;
  reg  [3:0]     kk;
  reg  [IVW-1:0] iv;
  reg  [7:0]     mk;
  reg  [13:0]    r;
  reg  [AW-1:0]  ba;
  reg  [TW-1:0]  t;                     // the record's time (valid with rec_v)
  reg  [7:0]     lv;                    // every wire's level just after it
  reg  [7:0]     rm;                    // its change mask
  reg            rec_v, walk_done, walk_go;
  wire           s12_walk_go, s12_hold, s12_we, s12_done, s12_re, s12_rhi, s12_whi;
  wire [AW-1:0]  s12_raddr;
  reg            dre;                   // the decoder's own read (stage 3 reads only after every walk)
  reg  [AW-1:0]  draddr;
  wire           s3_found, s3_fbs;
  wire [7:0]     s3_nmsg;
  wire           ck_req;                // stage 3 found no UART wire: the clocked bus, if any
  reg            ck_fin, ck_ok;         // ... answered: ck_ok = its second capture's messages are in
  reg  [3:0]     ck_why;                // ... else why (golden WHY3 6..10, Wilson 11-06)
  reg            k_seen;                // P_KSEL met a SYNC_DATA wire (6 vs 7)
  assign re    = dre | s12_re;
  assign raddr = s12_re ? s12_raddr : draddr;
  assign rhi   = s12_re & s12_rhi;
  wire [2:0]     s12_w;
  wire [AW-1:0]  s12_waddr;
  wire [7:0]     s12_wdata;
  wire           b    = sh[7];
  wire [7:0]     mk_n = {mk[6:0], b};
  wire [13:0]    r_n  = r + 14'd1;
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      ds <= D_IDLE; dload <= 1'b0; sh <= 8'h00; nb <= 4'd0; fs <= F_RAW; fc <= 5'd0; kk <= 4'd0;
      iv <= {IVW{1'b0}}; mk <= 8'h00; r <= 14'd0; ba <= CAP_BASE; t <= {TW{1'b0}}; lv <= 8'h00;
      rm <= 8'h00; rec_v <= 1'b0; walk_done <= 1'b0; dre <= 1'b0; draddr <= {AW{1'b0}};
    end else if (!run) begin
      ds <= D_IDLE; rec_v <= 1'b0; walk_done <= 1'b0; dre <= 1'b0;
    end else begin
      rec_v <= 1'b0; walk_done <= 1'b0; dre <= 1'b0;
      // ⭐ HOLD (Wilson 10-31): stages 1-2 freeze the walk while an interval divides
      // (29 cycles; records are >= 8 apart). Never raised during stage 0, which
      // stays bit-exact (gate pit-s0).
      // ⭐ 12-02 (pieces go): a hold that lands while a read is in flight (D_LAT) sends the
      // decoder back to D_REQ for the SAME byte -- stage 3's byte engine reads the store
      // through this port during a hold, so rdata is not the decoder's any more. Never
      // raised during stage 0 (gate pit-s0); stages 1-2 re-read the same byte.
      if (s12_hold) begin
        if (ds == D_LAT) begin ds <= D_REQ; ba <= ba - {{(AW-1){1'b0}}, 1'b1}; end
      end else
      case (ds)
        D_IDLE: if (walk_go | s12_walk_go) begin
          t <= {TW{1'b0}}; lv <= lv0; r <= 14'd0; fs <= F_RAW; fc <= 5'd0; ba <= CAP_BASE;
          if (n_rec == 14'd0) walk_done <= 1'b1;
          else ds <= D_REQ;
        end
        D_REQ: begin dre <= 1'b1; draddr <= ba; ba <= ba + {{(AW-1){1'b0}}, 1'b1}; dload <= 1'b0; ds <= D_LAT; end
        // the store registers rdata on the edge that sees `re`: one cycle to wait
        D_LAT: begin
          if (dload) begin sh <= rdata; nb <= 4'd8; ds <= D_BIT; end
          dload <= 1'b1;
        end
        default: begin   // D_BIT
          sh <= {sh[6:0], 1'b0};
          nb <= nb - 4'd1;
          if (nb == 4'd1) ds <= D_REQ;
          case (fs)
            F_RAW: begin iv <= {iv[IVW-2:0], b}; fc <= fc + 5'd1;
                     if (fc == 5'd15) begin fc <= 5'd0; fs <= F_MASK; end end
            F_K:   begin kk <= {kk[2:0], b}; fc <= fc + 5'd1;
                     if (fc == 5'd3) begin fc <= 5'd0; fs <= F_Q; end end
            F_Q:   if (b) begin
                     fc <= fc + 5'd1;
                     if (fc == 5'd15) begin fc <= 5'd0; fs <= F_ESC; end   // 16 ones: the escape
                   end else begin
                     iv <= {11'd0, fc}; fc <= 5'd0; fs <= (kk == 4'd0) ? F_MASK : F_LO;
                   end
            F_LO:  begin iv <= {iv[IVW-2:0], b}; fc <= fc + 5'd1;
                     if (fc + 5'd1 == {1'b0, kk}) begin fc <= 5'd0; fs <= F_MASK; end end
            F_ESC: begin iv <= {iv[IVW-2:0], b}; fc <= fc + 5'd1;
                     if (fc == 5'd15) begin fc <= 5'd0; fs <= F_MASK; end end
            default: begin   // F_MASK: the record completes on its 8th mask bit
              mk <= mk_n; fc <= fc + 5'd1;
              if (fc == 5'd7) begin
                fc <= 5'd0;
                t <= t + {{(TW-IVW){1'b0}}, iv};
                lv <= lv ^ mk_n; rm <= mk_n; rec_v <= 1'b1; r <= r_n;
                if (r_n == n_rec) begin ds <= D_IDLE; walk_done <= 1'b1; end
                else if (r_n == N_RAW) fs <= F_K;
                else if (r_n < N_RAW) fs <= F_RAW;
                else fs <= F_Q;
              end
            end
          endcase
        end
      endcase
    end
  end

  // ===========================================================================
  // THE FOLDS: one consumer per walk, chosen by `wk`, over wires c / d.
  // ===========================================================================
  // W_S12: stages 1-2's walks -- no stage-0 fold reads them (cnt[] keeps W_CNT's counts)
  localparam [2:0] W_CNT = 3'd0, W_LVL = 3'd1, W_PROBE = 3'd2, W_NEAR = 3'd3, W_PAIR = 3'd4, W_S12 = 3'd5;
  reg  [2:0]    wk;
  reg  [2:0]    wc, wd;
  reg  [1:0]    psel;                  // W_PROBE: 0 / 1 = the level-0 / level-1 intervals, 2 = all
  reg  [NW-1:0] cnt [0:7];             // edges per wire (W_CNT)
  reg           has_c, last_l;         // the walk's previous c edge, and c's level after it
  reg  [TW-1:0] last_t;
  // ⛔ THE FOLD IS PIPELINED (canary 10-30: u_s0.t -> near1, 42 stages, +0.334 ns,
  // the binder). Each record passes two register stages before it is folded:
  // P1 takes the record and the two subtractions against the fold's state
  // (t - last_t, t - pend_x), P2 takes |interval - median|; the fold then reads
  // only registers. Free because records are >= 8 cycles apart (8 mask bits
  // are decoded one per cycle), so the state P1 reads was folded long before;
  // the walk's done signal is delayed to match. Bit-exact: gate pit-s0.
  // ⭐ TRIMMED (lever 3, 10-30): P1 LOADS ONLY ON A RECORD and so holds it
  // until the next (>= 8 cycles) -- the fold reads P1 directly, and only
  // |interval - median| needs a second stage. last_t and pend_x update as the
  // record enters P1 (the next record's P1 is >= 8 cycles later), so no copy
  // of t is kept. 216 pipeline flops -> 91.
  reg           p1_v, p2_v;
  reg  [7:0]    p1_rm, p1_lv;
  reg  [1:0]    p1_dt;                 // the record's own interval, saturated at 2
  reg  [TW-1:0] p1_civ;
  // ⭐ p_aux: ONE register for two walks' values (lever 3, 10-30): in a W_PAIR
  // walk it is t - pend_x (the FRAME pass's right neighbour), loaded as the
  // record enters P1; in every other walk it is |interval - median| (W_NEAR's
  // fold), registered in P2. `wk` is fixed for a whole walk, so they never meet.
  reg  [TW-1:0] p_aux;
  reg           wdone_p1, wdone_p2;
  wire          ce = p1_rm[wc], de = p1_rm[wd];
  wire          cl = p1_lv[wc], dl = p1_lv[wd];
  wire [TW-1:0] civ = p1_civ;          // the interval this record closes on c (valid if has_c)
  reg  [NW-1:0] nlv0, nlv1, near0, near1;
  reg  [TW-1:0] med0, med1;
  // ⭐ half SHARES med0's register (lever 3): the two medians are dead once
  // clock_like's near walk is done, before half is computed for that c, and
  // half is dead before the next c's clock_like overwrites med0.
  wire [TW-1:0] half = med0;
  // the median unit (k-th smallest of the selected intervals, MSB first)
  reg  [TW-1:0] m_ans;
  reg  [4:0]    m_bit;
  reg  [NW-1:0] m_k, pcnt;
  wire [TW-1:0] m_cand = m_ans | ({{(TW-1){1'b0}}, 1'b1} << m_bit);
  // the pair folds
  reg  [NW-1:0] in0, in1, nd, nc;
  reg           idle_ok, frame_ok, all_high;
  reg           pend_i, pend_f;        // d edges waiting for the next c edge (idle / FRAME)
  reg  [TW-1:0] pend_x;                // the latest of them (the closest to that c edge)
  reg           ev_any, ev_prev_start, sig_bad;
  reg  [1:0]    starts;
  reg  [3:0]    g_sat, g_m9;           // SCL falls since the last event: min(g, 10) and g mod 9
  wire [TW+1:0] two_h  = {1'b0, half, 1'b0};
  wire [TW+1:0] four_h = {half, 2'b00};
  wire [TW-1:0] med_l  = last_l ? med1 : med0;
  wire [TW-1:0] dlt    = p_aux;      // |interval - median| (not in a W_PAIR walk)
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      p1_v <= 1'b0; p2_v <= 1'b0; wdone_p1 <= 1'b0; wdone_p2 <= 1'b0;
      p1_rm <= 8'h00; p1_lv <= 8'h00; p1_dt <= 2'd0;
      p1_civ <= {TW{1'b0}}; p_aux <= {TW{1'b0}};
      last_t <= {TW{1'b0}}; pend_x <= {TW{1'b0}};
    end else begin
      p1_v <= rec_v; p2_v <= p1_v; wdone_p1 <= walk_done & run; wdone_p2 <= wdone_p1 & run;   // V2E3: !run clears the done pipe
      if (rec_v) begin
        p1_rm <= rm; p1_lv <= lv;
        p1_dt <= (iv >= 16'd2) ? 2'd2 : iv[1:0];          // the clocked fold's ages (sat 2)
        p1_civ <= t - last_t;
        if (wk == W_PAIR) p_aux <= t - pend_x;
        if (rm[wc]) last_t <= t;                          // the fold's c edge
        if (wk == W_PAIR && rm[wd] && !rm[wc]) pend_x <= t;   // the fold's pending d edge
      end
      if (wk != W_PAIR) p_aux <= (p1_civ > med_l) ? p1_civ - med_l : med_l - p1_civ;
    end
  end
  // a START's gap is bad when < 9 falls, or (Wilson 10-28) not 1 + 9n with n >= 1
`ifdef M_S0_NO_MOD9
  wire          gap_bad = (g_sat < 4'd9);
`else
  wire          gap_bad = (g_sat < 4'd10) | (g_m9 != 4'd1);
`endif
  integer i;
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      for (i = 0; i < 8; i = i + 1) cnt[i] <= {NW{1'b0}};
      has_c <= 1'b0; last_l <= 1'b0;
      nlv0 <= {NW{1'b0}}; nlv1 <= {NW{1'b0}}; near0 <= {NW{1'b0}}; near1 <= {NW{1'b0}};
      pcnt <= {NW{1'b0}};
      in0 <= {NW{1'b0}}; in1 <= {NW{1'b0}}; nd <= {NW{1'b0}}; nc <= {NW{1'b0}};
      idle_ok <= 1'b1; frame_ok <= 1'b1; all_high <= 1'b1;
      pend_i <= 1'b0; pend_f <= 1'b0;
      ev_any <= 1'b0; ev_prev_start <= 1'b0; sig_bad <= 1'b0; starts <= 2'd0;
      g_sat <= 4'd0; g_m9 <= 4'd0;
    end else if (walk_go) begin
      has_c <= 1'b0;
      if (wk == W_CNT) for (i = 0; i < 8; i = i + 1) cnt[i] <= {NW{1'b0}};
      if (wk == W_LVL) begin nlv0 <= {NW{1'b0}}; nlv1 <= {NW{1'b0}}; end
      if (wk == W_NEAR) begin near0 <= {NW{1'b0}}; near1 <= {NW{1'b0}}; end
      pcnt <= {NW{1'b0}};
      in0 <= {NW{1'b0}}; in1 <= {NW{1'b0}}; nd <= {NW{1'b0}}; nc <= {NW{1'b0}};
      idle_ok <= 1'b1; frame_ok <= 1'b1; all_high <= 1'b1; pend_i <= 1'b0; pend_f <= 1'b0;
      ev_any <= 1'b0; ev_prev_start <= 1'b0; sig_bad <= 1'b0; starts <= 2'd0;
      g_sat <= 4'd0; g_m9 <= 4'd0;
    end else if (p2_v) begin
      if (wk == W_CNT)
        for (i = 0; i < 8; i = i + 1) if (p1_rm[i]) cnt[i] <= cnt[i] + ONE;
      // ---- the c wire's own intervals: LVL / PROBE / NEAR ----
      if (ce) begin
        if (has_c) begin
          if (wk == W_LVL) begin
            if (last_l) nlv1 <= nlv1 + ONE; else nlv0 <= nlv0 + ONE;
          end
          if (wk == W_PROBE && (psel == 2'd2 || psel[0] == last_l) && civ < m_cand)
            pcnt <= pcnt + ONE;
          if (wk == W_NEAR && ({dlt, 3'b000} <= {3'b000, med_l})) begin
            if (last_l) near1 <= near1 + ONE; else near0 <= near0 + ONE;
          end
        end
        has_c <= 1'b1; last_l <= cl;          // last_t: set as the record entered P1
      end
      // ---- the pair (c, d): bracket, in_idle_gaps, FRAME pass, I2C, all_high ----
      if (wk == W_PAIR) begin
        if (ce) begin
          nc <= nc + ONE;
          // in_idle_gaps: d edges with a c edge before them (k > 0), closing on
          // this c edge (ce[k], possibly in the same record): its gap vs 2 half
          if (has_c && (pend_i || de) && ({2'b00, civ} <= two_h)) idle_ok <= 1'b0;
          // FRAME pass, the right neighbour: this c edge vs the latest d edge
          if (pend_f && ({2'b00, p_aux} <= four_h)) frame_ok <= 1'b0;   // t - pend_x
          if (de) frame_ok <= 1'b0;            // a c edge AT the d edge: distance 0
          pend_i <= 1'b0; pend_f <= 1'b0;
        end
        if (de) begin
          nd <= nd + ONE;
          if (cl) in1 <= in1 + ONE; else in0 <= in0 + ONE;
          if (!cl) all_high <= 1'b0;
          if (!ce) begin
            pend_i <= has_c; pend_f <= 1'b1;   // pend_x: set as the record entered P1
            // FRAME pass, the left neighbour: the c edge before it (ce[k-1])
            if (has_c && ({2'b00, civ} <= four_h)) frame_ok <= 1'b0;
          end
        end
        // the I2C signature (c = SCL, d = SDA). A fall (c low after) and an
        // event (c high after) cannot share a record, so the order is moot.
        if (ce && !cl) begin
          g_sat <= (g_sat == 4'd10) ? 4'd10 : g_sat + 4'd1;
          g_m9  <= (g_m9 == 4'd8) ? 4'd0 : g_m9 + 4'd1;
        end
        if (de && cl) begin
          if (ev_any && ev_prev_start && gap_bad) sig_bad <= 1'b1;
          if (ev_any && !ev_prev_start && dl) sig_bad <= 1'b1;   // STOP after STOP
          ev_any <= 1'b1; ev_prev_start <= ~dl;
          if (!dl && starts != 2'd3) starts <= starts + 2'd1;
          g_sat <= 4'd0; g_m9 <= 4'd0;
        end
      end
    end
  end

  // ---- THE CLOCKED BUS's folds (golden clocked_bus, Wilson 11-06), in W_PAIR
  // walks on (c = ck_c, d = ck_d) with f = ck_f. Pass 0 (and stage 0's own
  // pair folds): CS high at c's edges (ck_hi, of nc), and the I2C signature.
  // Pass 1: is any COUNTED data edge within 1 cycle of a rise / a fall?
  // Counted: I2C, not START / STOP (c high before and after); SPI, CS active
  // before and after. Ages since the last rise / fall / counted edge, from
  // each record's own interval, saturate at 2: only <= 1 is ever asked.
  reg           ck_pass;
  reg  [NW-1:0] ck_hi;
  reg           ck_dr, ck_df, ck_sn0, ck_sn1;      // dirty rise / fall; counted edges seen in c level 0 / 1
  reg  [1:0]    ck_ar, ck_af, ck_ad;
  reg           ck_vr, ck_vf, ck_vd;
  // THE DESCRIPTOR's CPOL (Wilson 11-06, golden clocked_desc), pass 1: the
  // records where CS goes ACTIVE (ck_cn) and, of them, those with the clock
  // HIGH before the record (ck_ch: cl ^ ce, the level the record left)
  reg  [NW-1:0] ck_cn, ck_ch;
  wire          k_fe = p1_rm[ck_f], k_fl = p1_lv[ck_f];
  wire          k_rise = ce & cl, k_fall = ce & ~cl;
  wire          k_cnt = de & (ck_i2c ? ~(cl & ~ce) : (~k_fe & (k_fl == ck_act)));
  wire [2:0]    k_ar = {1'b0, ck_ar} + {1'b0, p1_dt};
  wire [2:0]    k_af = {1'b0, ck_af} + {1'b0, p1_dt};
  wire [2:0]    k_ad = {1'b0, ck_ad} + {1'b0, p1_dt};
  wire          k_nr = ck_vr & (k_ar <= 3'd1), k_nf = ck_vf & (k_af <= 3'd1), k_nd = ck_vd & (k_ad <= 3'd1);
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      ck_hi <= {NW{1'b0}}; ck_dr <= 1'b0; ck_df <= 1'b0; ck_sn0 <= 1'b0; ck_sn1 <= 1'b0;
      ck_ar <= 2'd0; ck_af <= 2'd0; ck_ad <= 2'd0; ck_vr <= 1'b0; ck_vf <= 1'b0; ck_vd <= 1'b0;
      ck_cn <= {NW{1'b0}}; ck_ch <= {NW{1'b0}};
    end else if (walk_go) begin
      ck_hi <= {NW{1'b0}}; ck_dr <= 1'b0; ck_df <= 1'b0; ck_sn0 <= 1'b0; ck_sn1 <= 1'b0;
      ck_vr <= 1'b0; ck_vf <= 1'b0; ck_vd <= 1'b0;
      ck_cn <= {NW{1'b0}}; ck_ch <= {NW{1'b0}};
    end else if (p2_v && wk == W_PAIR) begin
      if (ce && k_fl) ck_hi <= ck_hi + ONE;
      if (ck_pass) begin
        if (k_cnt && (k_nr || k_rise)) ck_dr <= 1'b1;
        if (k_cnt && (k_nf || k_fall)) ck_df <= 1'b1;
        if (k_rise && k_nd) ck_dr <= 1'b1;
        if (k_fall && k_nd) ck_df <= 1'b1;
        if (k_cnt) begin if (cl) ck_sn1 <= 1'b1; else ck_sn0 <= 1'b1; end
        if (k_fe && k_fl == ck_act) begin
          ck_cn <= ck_cn + ONE;
          if (cl ^ ce) ck_ch <= ck_ch + ONE;
        end
      end
      ck_ar <= k_rise ? 2'd0 : (k_ar[2:1] != 2'd0) ? 2'd2 : k_ar[1:0];
      ck_af <= k_fall ? 2'd0 : (k_af[2:1] != 2'd0) ? 2'd2 : k_af[1:0];
      ck_ad <= k_cnt  ? 2'd0 : (k_ad[2:1] != 2'd0) ? 2'd2 : k_ad[1:0];
      if (k_rise) ck_vr <= 1'b1;
      if (k_fall) ck_vf <= 1'b1;
      if (k_cnt)  ck_vd <= 1'b1;
    end
  end

  // ===========================================================================
  // THE ROLE TABLE + the insertion order the AMBIGUOUS pass walks
  // ===========================================================================
  reg  [2:0] role [0:7];
  reg  [2:0] part [0:7];
  reg        clvl [0:7];
  reg  [2:0] rank [0:7];
  reg  [3:0] nrank;
  wire [7:0] act;
  genvar ga;
  generate
    for (ga = 0; ga < 8; ga = ga + 1) begin : g_act
      assign act[ga] = (cnt[ga] >= {{(NW-2){1'b0}}, 2'd2});
    end
  endgenerate
  wire          c_none  = (role[wc] == R_NONE);
  wire          c_clock = (role[wc] == R_CLOCK) | (role[wc] == R_CLOCK_I2C);
  // stage0's bracket test and its I2C branch, on the folded pair
  wire [NW-1:0] best = (in0 >= in1) ? in0 : in1;
  wire          blvl = ~(in0 >= in1);
  reg           regular;
  wire          brk  = regular && (nd >= 9'd4) && ({best, 3'b000} >= ({nd, 3'b000} - {3'b000, nd}))
                       && ({nd, 4'b0000} <= ({1'b0, nc, 3'b000} + {4'b0000, nc}));
  wire          sig_ok = !sig_bad && (starts >= 2'd2);
  wire          i2c  = sig_ok && (in0 >= 9'd4) && ({in0, 4'b0000} <= ({1'b0, nc, 3'b000} + {4'b0000, nc}));
  reg           sync_of_c;              // a SYNC_DATA of clock c exists (the tie-break)
  reg           ar_hit;
  reg  [2:0]    ar_w;                   // the wire with insertion rank `ar`
  reg  [3:0]    ar;
  reg           refused;
  reg  [2:0]    refuse_w;
  reg  [55:0]   tword;
  integer       j;
  always @(*) begin
    sync_of_c = 1'b0; ar_hit = 1'b0; ar_w = 3'd0; tword = 56'd0;
    for (j = 0; j < 8; j = j + 1) begin
      if ((role[j] == R_SYNC || role[j] == R_SYNC_I2C) && part[j] == wc) sync_of_c = 1'b1;
      if (role[j] != R_NONE && {1'b0, rank[j]} == ar && !ar_hit) begin ar_hit = 1'b1; ar_w = j[2:0]; end
      tword = tword | ({49'd0, (refused ? {1'b0, refuse_w, R_REFUSED} : {clvl[j], part[j], role[j]})} << (7 * j));
    end
  end

  // ===========================================================================
  // STAGES 1-2 (Wilson 10-31): after the table, per role-less active wire
  // ===========================================================================
  wire [7:0]  roled;
  wire [71:0] cnt_flat;
  genvar gs;
  generate
    for (gs = 0; gs < 8; gs = gs + 1) begin : g_s12
      assign roled[gs] = (role[gs] != R_NONE);
      assign cnt_flat[gs*9 +: 9] = cnt[gs];
    end
  endgenerate
  wire           s12_go;               // = (ph == P_S12), assigned after the sequencer's declarations
  pe_pit_s12 #(.AW(AW), .PW(PW)) u_s12 (
      .clk(clk), .rst_n(rst_n), .run(run), .go(s12_go),
      .act(act), .roled(roled), .refused(refused), .cnt_flat(cnt_flat),
      .walk_go(s12_walk_go), .hold(s12_hold), .w(s12_w),
      .p1_v(p1_v), .p1_rm(p1_rm), .p1_lv(p1_lv), .p1_civ(p1_civ), .wdone_p1(wdone_p1),
      .we(s12_we), .waddr(s12_waddr), .whi(s12_whi), .wdata(s12_wdata), .done(s12_done),
      .re(s12_re), .raddr(s12_raddr), .rhi(s12_rhi), .rdata(rdata),
      .s3_found(s3_found), .s3_fbs(s3_fbs), .s3_nmsg(s3_nmsg),
      .ck_req(ck_req), .ck_fin(ck_fin), .ck_ok(ck_ok), .ck_w(ck_d), .ck_wp(ck_wp), .ck_nmsg(ck_nmsg),
      .ck_why(ck_why));

  // ===========================================================================
  // THE SEQUENCER: stage0's phases, in its order.
  // ===========================================================================
  localparam [4:0] P_IDLE  = 5'd0,  P_CNEXT = 5'd1,  P_CLVL  = 5'd2,  P_CMED0 = 5'd3,
                   P_CMED1 = 5'd4,  P_CNEAR = 5'd5,  P_CHALF = 5'd6,  P_DNEXT = 5'd7,
                   P_DASGN = 5'd8,  P_FCNEXT = 5'd9, P_FHALF = 5'd10, P_FENEXT = 5'd11,
                   P_FASGN = 5'd12, P_ARANK = 5'd13, P_AASGN = 5'd14, P_RNEXT = 5'd15,
                   P_RMED  = 5'd16, P_WRITE = 5'd17, P_DONE = 5'd18,
                   P_MSTART = 5'd19, P_MSTEP = 5'd20, P_WAIT = 5'd21, P_S12 = 5'd22,
                   P_KSEL = 5'd23, P_KC1 = 5'd24, P_KC2 = 5'd25, P_KCAP = 5'd26, P_KFIN = 5'd27;
  reg  [4:0] ph, m_ret, w_ret;          // the median and a walk return to these
  reg            we0;                   // stage 0's own table write
  reg            tbl_done;              // stage 0's table is written (stages 1-2 may still run)
  reg  [AW-1:0]  waddr0;
  reg  [7:0]     wdata0;
  // after the declarations (WSL iverilog: no use before declaration)
  assign s12_go = (ph == P_S12);
  assign we    = we0 | s12_we;
  assign waddr = s12_we ? s12_waddr : waddr0;
  assign whi   = s12_we & s12_whi;
  assign wdata = s12_we ? s12_wdata : wdata0;
  reg  [3:0] ci, di;
  reg  [2:0] wbyte;
  // the clocked bus: candidate d = di's wire; its FRAME (CS) = the lowest of its clock's
  reg        k_maybe;                   // no tag, no CS: I2C only if the signature holds
  reg        ck_used;                   // one answer per run
  wire [2:0] k_d  = di[2:0];
  wire       k_dsync = !refused && (role[k_d] == R_SYNC || role[k_d] == R_SYNC_I2C);
  reg        k_hf;
  reg  [2:0] k_fw;
  integer    kj;
  always @(*) begin
    k_hf = 1'b0; k_fw = 3'd0;
    for (kj = 7; kj >= 0; kj = kj - 1)
      if (role[kj] == R_FRAME && part[kj] == part[k_d]) begin k_hf = 1'b1; k_fw = kj[2:0]; end
  end
  // pass 0's CS level: active 1 at >= 7/8 of c's edges high, 0 at >= 7/8 low
  wire [NW+2:0] k_hi8 = {ck_hi, 3'b000}, k_lo8 = {nc - ck_hi, 3'b000}, k_nc7 = {3'b000, nc} * 7;
  // the descriptor (results byte 3): CPOL known / CPOL, >= 7/8 of CS's activations
  wire [NW+2:0] k_ch8 = {ck_ch, 3'b000}, k_cl8 = {ck_cn - ck_ch, 3'b000}, k_cn7 = {3'b000, ck_cn} * 7;
  wire          k_cphi = !ck_i2c && (ck_cn != {NW{1'b0}}) && (k_ch8 >= k_cn7);
  wire          k_cplo = !ck_i2c && (ck_cn != {NW{1'b0}}) && (k_cl8 >= k_cn7);
`ifdef M_CK_CPOL_INV
  wire          k_cpol = !k_cphi && k_cplo;
`else
  wire          k_cpol = k_cphi;
`endif
  wire [7:0]    k_desc = {1'b1, k_cphi | k_cplo, k_cpol, ck_edge, !ck_i2c && ck_act, 3'b000};
  wire          k_cr = !ck_dr, k_cf = !ck_df;
`ifdef M_S0_MED_OFF1
  wire [NW-1:0] m_keff = m_k + ONE;     // the must-fire: every median one index high
`else
  wire [NW-1:0] m_keff = m_k;
`endif
  // ⛔ ITS OWN loop variable: `i` belongs to the counting block above, and an
  // integer written by two processes is 32 conflicting drivers to synthesis
  // (LibreLane's pre-synth check, canary 10-30) though simulation never minds
  integer ri;
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      ph <= P_IDLE; m_ret <= P_IDLE; w_ret <= P_IDLE; walk_go <= 1'b0; wk <= W_CNT;
      wc <= 3'd0; wd <= 3'd0; psel <= 2'd0; regular <= 1'b0; ci <= 4'd0; di <= 4'd0; ar <= 4'd0;
      refuse_w <= 3'd0; refused <= 1'b0; wbyte <= 3'd0; done <= 1'b0; tbl_done <= 1'b0;
      med0 <= {TW{1'b0}}; med1 <= {TW{1'b0}};
      m_ans <= {TW{1'b0}}; m_bit <= 5'd0; m_k <= {NW{1'b0}};
      we0 <= 1'b0; waddr0 <= {AW{1'b0}}; wdata0 <= 8'h00; nrank <= 4'd0;
      ck_arm <= 1'b0; ck_i2c <= 1'b0; ck_c <= 3'd0; ck_d <= 3'd0; ck_f <= 3'd0; ck_act <= 1'b0;
      ck_edge <= 1'b0; ck_pass <= 1'b0; ck_fin <= 1'b0; ck_ok <= 1'b0; ck_used <= 1'b0; k_maybe <= 1'b0;
      ck_why <= 4'd0; k_seen <= 1'b0;
      for (ri = 0; ri < 8; ri = ri + 1) begin role[ri] <= R_NONE; part[ri] <= 3'd0; clvl[ri] <= 1'b0; rank[ri] <= 3'd0; end
    end else if (!run) begin
      ph <= P_IDLE; walk_go <= 1'b0; we0 <= 1'b0; done <= 1'b0; tbl_done <= 1'b0; refused <= 1'b0; nrank <= 4'd0;
      ck_arm <= 1'b0; ck_fin <= 1'b0; ck_ok <= 1'b0; ck_used <= 1'b0;
      for (ri = 0; ri < 8; ri = ri + 1) begin role[ri] <= R_NONE; part[ri] <= 3'd0; clvl[ri] <= 1'b0; rank[ri] <= 3'd0; end
    end else begin
      walk_go <= 1'b0;
      we0 <= 1'b0;
      ck_arm <= 1'b0; ck_fin <= 1'b0;
      case (ph)
        P_IDLE: if (start && !done) begin
                  wk <= W_CNT; walk_go <= 1'b1; ph <= P_WAIT; w_ret <= P_CNEXT; ci <= 4'd0;
                end
        // a walk is running: wait for its last record
        P_WAIT: if (wdone_p2) ph <= w_ret;
        // ---- the exact median (k = m_k): one probe walk per bit ----
        P_MSTART: begin wk <= W_PROBE; walk_go <= 1'b1; ph <= P_WAIT; w_ret <= P_MSTEP; end
        P_MSTEP: begin
                   if (pcnt <= m_keff) m_ans <= m_cand;    // fewer than k + 1 below: the bit is set
                   if (m_bit == 5'd0) ph <= m_ret;
                   else begin m_bit <= m_bit - 5'd1; ph <= P_MSTART; end
                 end
        // ---- the pair loop: c ascending ----
        P_CNEXT: if (ci == 4'd8) begin ph <= P_FCNEXT; ci <= 4'd0; end
                 else if (act[ci[2:0]] && cnt[ci[2:0]] >= MIN_CLOCK_EDGES
                          && (role[ci[2:0]] == R_NONE || role[ci[2:0]] == R_CLOCK || role[ci[2:0]] == R_CLOCK_I2C)) begin
                   wc <= ci[2:0]; wk <= W_LVL; walk_go <= 1'b1; ph <= P_WAIT; w_ret <= P_CLVL;
                 end else ci <= ci + 4'd1;
        // clock_like: each level needs >= 4 intervals, then its median and near count
        P_CLVL: if (nlv0 < 9'd4 || nlv1 < 9'd4) begin regular <= 1'b0; ph <= P_CHALF; end
                else begin
                  psel <= 2'd0; m_k <= nlv0 >> 1; m_ans <= {TW{1'b0}}; m_bit <= 5'd24;
                  ph <= P_MSTART; m_ret <= P_CMED0;
                end
        P_CMED0: begin
                   med0 <= m_ans;
                   psel <= 2'd1; m_k <= nlv1 >> 1; m_ans <= {TW{1'b0}}; m_bit <= 5'd24;
                   ph <= P_MSTART; m_ret <= P_CMED1;
                 end
        P_CMED1: begin med1 <= m_ans; wk <= W_NEAR; walk_go <= 1'b1; ph <= P_WAIT; w_ret <= P_CNEAR; end
        P_CNEAR: begin
                   regular <= ({near0, 2'b00} >= ({nlv0, 1'b0} + {1'b0, nlv0}))
                            && ({near1, 2'b00} >= ({nlv1, 1'b0} + {1'b0, nlv1}));
                   ph <= P_CHALF;
                 end
        // half = sorted(every c interval)[len(ce) // 2]
        P_CHALF: begin
                   psel <= 2'd2; m_k <= cnt[wc] >> 1; m_ans <= {TW{1'b0}}; m_bit <= 5'd24;
                   ph <= P_MSTART; m_ret <= P_DNEXT; di <= 4'd0;
                 end
        P_DNEXT: begin
                   if (m_ret == P_DNEXT) begin med0 <= m_ans; m_ret <= P_IDLE; end   // = half
                   if (di == 4'd8) begin ci <= ci + 4'd1; ph <= P_CNEXT; end
                   else begin
`ifdef M_S0_PAIR_ORDER
                     wd <= 3'd7 - di[2:0];            // the must-fire: d descending
`else
                     wd <= di[2:0];
`endif
                     ph <= P_DASGN; w_ret <= P_IDLE;
                   end
                 end
        P_DASGN: begin
                   // stage0's skip: d == c, d inactive, c holding a non-CLOCK role, d holding any
                   if (w_ret == P_IDLE) begin
                     if (wd == wc || !act[wd] || (!c_none && !c_clock) || role[wd] != R_NONE) begin
                       di <= di + 4'd1; ph <= P_DNEXT;
                     end else begin
                       wk <= W_PAIR; walk_go <= 1'b1; ph <= P_WAIT; w_ret <= P_DASGN;
                     end
                   end else begin
                     w_ret <= P_IDLE;
                     if (brk || i2c) begin
                       // insertion order: c (setdefault) first, then d
                       if (c_none) begin rank[wc] <= nrank[2:0]; rank[wd] <= nrank[2:0] + 3'd1; nrank <= nrank + 4'd2; end
                       else begin rank[wd] <= nrank[2:0]; nrank <= nrank + 4'd1; end
                       part[wd] <= wc;
                       if (brk) begin
                         if (c_none) role[wc] <= R_CLOCK;
                         if (idle_ok) begin role[wd] <= R_FRAME; clvl[wd] <= 1'b0; end
                         else begin role[wd] <= R_SYNC; clvl[wd] <= blvl; end
                       end else begin   // the I2C branch: c's bus becomes I2C
                         role[wc] <= R_CLOCK_I2C;
                         role[wd] <= R_SYNC_I2C; clvl[wd] <= 1'b0;
                       end
                     end
                     di <= di + 4'd1; ph <= P_DNEXT;
                   end
                 end
        // ---- the FRAME pass: clocks ascending, role-less active e ascending ----
        P_FCNEXT: if (ci == 4'd8) begin ph <= P_ARANK; ar <= 4'd0; end
                  else if (role[ci[2:0]] == R_CLOCK || role[ci[2:0]] == R_CLOCK_I2C) begin
                    wc <= ci[2:0]; psel <= 2'd2; m_k <= cnt[ci[2:0]] >> 1; m_ans <= {TW{1'b0}};
                    m_bit <= 5'd24; ph <= P_MSTART; m_ret <= P_FHALF;
                  end else ci <= ci + 4'd1;
        P_FHALF: begin med0 <= m_ans; di <= 4'd0; ph <= P_FENEXT; end   // = half
        P_FENEXT: if (di == 4'd8) begin ci <= ci + 4'd1; ph <= P_FCNEXT; end
                  else if (!act[di[2:0]] || role[di[2:0]] != R_NONE) di <= di + 4'd1;
                  else begin wd <= di[2:0]; wk <= W_PAIR; walk_go <= 1'b1; ph <= P_WAIT; w_ret <= P_FASGN; end
        P_FASGN: begin
                   if (frame_ok) begin
                     role[wd] <= R_FRAME; part[wd] <= wc; clvl[wd] <= 1'b0;
                     rank[wd] <= nrank[2:0]; nrank <= nrank + 4'd1;
                   end
                   di <= di + 4'd1; ph <= P_FENEXT;
                 end
        // ---- the AMBIGUOUS rule: FRAME wires in insertion order ----
        P_ARANK:
`ifdef M_S0_NO_AMBIG
                 begin ph <= P_RNEXT; ci <= 4'd0; end
`else
                 if (ar == 4'd8) begin ph <= P_RNEXT; ci <= 4'd0; end
                 else if (!ar_hit || role[ar_w] != R_FRAME) ar <= ar + 4'd1;
                 else begin wd <= ar_w; wc <= part[ar_w]; ph <= P_AASGN; w_ret <= P_IDLE; end
`endif
        P_AASGN: begin
                   if (w_ret == P_IDLE) begin
                     // the tie-break reads the CURRENT table, as stage0's roles.values()
                     if (sync_of_c) begin ar <= ar + 4'd1; ph <= P_ARANK; end
                     else begin wk <= W_PAIR; walk_go <= 1'b1; ph <= P_WAIT; w_ret <= P_AASGN; end
                   end else begin
                     w_ret <= P_IDLE;
                     if (all_high && sig_ok) begin
                       role[wc] <= R_AMBIG; part[wc] <= wd; clvl[wc] <= 1'b0;
                       role[wd] <= R_AMBIG; part[wd] <= wc; clvl[wd] <= 1'b0;
                     end
                     ar <= ar + 4'd1; ph <= P_ARANK;
                   end
                 end
        // ---- the rate floor: role-less active wires, ascending ----
        P_RNEXT: if (ci == 4'd8) begin ph <= P_WRITE; wbyte <= 3'd0; end
                 else if (!act[ci[2:0]] || role[ci[2:0]] != R_NONE) ci <= ci + 4'd1;
                 else begin   // sorted(intervals)[(len(ee) - 1) // 2] < 8: the bus is refused
                   wc <= ci[2:0]; psel <= 2'd2; m_k <= (cnt[ci[2:0]] - ONE) >> 1;
                   m_ans <= {TW{1'b0}}; m_bit <= 5'd24; ph <= P_MSTART; m_ret <= P_RMED;
                 end
        P_RMED: begin
`ifdef M_S0_NO_FLOOR
                  if (1'b0) begin
`else
                  if (m_ans < RATE_FLOOR) begin
`endif
                    refused <= 1'b1; refuse_w <= ci[2:0]; ph <= P_WRITE; wbyte <= 3'd0;
                  end else begin ci <= ci + 4'd1; ph <= P_RNEXT; end
                end
        // ---- write the table, bytes 32..38 ----
        P_WRITE: begin
                   we0 <= 1'b1; waddr0 <= TABLE_AT + {{(AW-3){1'b0}}, wbyte};
                   wdata0 <= tword[{wbyte, 3'b000} +: 8];
                   // ⭐ then stages 1-2 (Wilson 10-31), on this decoder, over the role-less wires
                   if (wbyte == 3'd6) begin ph <= P_S12; wk <= W_S12; end else wbyte <= wbyte + 3'd1;
                 end
        // stages 1-2 read wire s12_w's intervals off this fold (`wc`)
        P_S12:  begin
                  tbl_done <= 1'b1; wc <= s12_w;
                  if (s12_done) ph <= P_DONE;
                  else if (ck_req && !ck_used) begin
                    di <= 4'd0; ck_ok <= 1'b0; ck_why <= 4'd0; k_seen <= 1'b0; ph <= P_KSEL;
                  end
                end
        // ---- stage 3 on a clocked bus (golden clocked_bus, Wilson 11-06) ----
        // the first SYNC_DATA wire with frame markers: I2C's tag, a CS (FRAME) of
        // its clock, or (neither) the I2C signature, from pass 0
        P_KSEL: if (di == 4'd8) begin                              // none: no clocked record
`ifdef M_CK_WHY_SWAP
                  ck_why <= k_seen ? 4'd6 : 4'd7;
`else
                  ck_why <= k_seen ? 4'd7 : 4'd6;                   // no frame markers / no data wire
`endif
                  ph <= P_KFIN;
                end
                else if (!k_dsync) di <= di + 4'd1;
                else begin
                  k_seen <= 1'b1;
                  ck_d <= k_d; ck_c <= part[k_d]; ck_f <= k_fw;
                  ck_i2c <= (role[k_d] == R_SYNC_I2C) || !k_hf;
                  k_maybe <= (role[k_d] != R_SYNC_I2C) && !k_hf;
                  wk <= W_PAIR; wc <= part[k_d]; wd <= k_d; ck_pass <= 1'b0;
                  walk_go <= 1'b1; ph <= P_WAIT; w_ret <= P_KC1;
                end
        P_KC1:  if (k_maybe && !sig_ok) begin di <= di + 4'd1; ph <= P_KSEL; end
                else begin
                  k_maybe <= 1'b0;
                  if (!ck_i2c && k_hi8 >= k_nc7) ck_act <= 1'b1;
                  else if (!ck_i2c && k_lo8 >= k_nc7) ck_act <= 1'b0;
                  if (!ck_i2c && k_hi8 < k_nc7 && k_lo8 < k_nc7) begin    // CS level unclear
                    ck_why <= 4'd8; ph <= P_KFIN;
                  end
                  else begin ck_pass <= 1'b1; walk_go <= 1'b1; ph <= P_WAIT; w_ret <= P_KC2; end
                end
        // the sample edge: the clean one; both clean -> the edge ending the data's level
        P_KC2:  begin
                  ph <= P_KCAP; ck_arm <= 1'b1;
                  if (k_cr && !k_cf) ck_edge <= 1'b1;
                  else if (k_cf && !k_cr) ck_edge <= 1'b0;
`ifdef M_CK_NO_REFUSE
                  else ck_edge <= ck_sn0;
`else
                  else if (k_cr && k_cf && (ck_sn0 ^ ck_sn1)) ck_edge <= ck_sn0;
                  else begin                                       // no clean sample edge:
                    ph <= P_KFIN; ck_arm <= 1'b0;                  // both clean = data in both levels
                    ck_why <= (k_cr && k_cf) ? 4'd10 : 4'd9;
                  end
`endif
                end
        P_KCAP: if (ck_done) begin ck_ok <= 1'b1; ph <= P_KFIN; end
        P_KFIN: begin
                  ck_fin <= 1'b1; ck_used <= 1'b1; wk <= W_S12; ph <= P_S12;
                  // the clocked-bus descriptor (golden clocked_desc), once its capture is in
                  if (ck_ok) begin we0 <= 1'b1; waddr0 <= 9'd3; wdata0 <= k_desc; end
                end
        P_DONE: done <= 1'b1;
        default: ph <= P_IDLE;
      endcase
    end
  end
endmodule

// ===========================================================================
// pe_pit_s12 -- PIT STAGES 1-2 (Wilson 10-31, Track 3): per role-less active
// wire, model/pit_golden.py's stage1 (the hypothesis bank, both refines, the
// phase) and stage2 (the encoding class, its condition and the R2 guard), as
// classify_bus runs them. Bit-exact target: the frozen golden (f19f2177 LF).
// It runs AFTER stage 0 has written its table, on stage 0's own decoder walk
// (one walk per pass; nothing per-interval or per-candidate is stored -- a
// value needed twice is recomputed by another walk), and it writes one 10-byte
// record per wire at 40 + 10w (Wilson 10-31: bytes 40..119):
//   b0 {cls[2:0], why[2:0], cond, wh}   b1 {idle, p16[18:16], fb[12:9]}
//   b2 p16[15:8]  b3 p16[7:0]  b4 {fb[8], phase[14:8]}  b5 phase[7:0]
//   b6 score (sat 255)  b7 n (sat 255)  b8 frames (sat 255)  b9 fb[7:0]
// cls: 0 inactive, 1 CLOCK, 2 MANCHESTER, 3 NRZ_ASYNC, 4 NRZI_STUFFED,
//      5 LEVEL_CODE, 6 UNKNOWN, 7 a stage-0 role (see bytes 32..38)
// why (UNKNOWN): 1 < 16 intervals, 2 no candidate reaches 7/8, 3 a
//      non-harmonic rival, 4 no non-idle runs, 5 clock-shaped but irregular,
//      6 stage 0 refused the bus, 7 withheld by R2 (wh: 0 MANCHESTER, 1 NRZ_ASYNC)
// cond: the (b) condition -- "every wire of the bus is on the sniffed pins".
// ⭐ ONE divider, no multiplier: m = round(I/P) is q or q+1, so |I - mP| is the
//   remainder or P minus it. ⭐ ONE accumulator for every pass (measured lever).
// ===========================================================================
module pe_pit_s12 #(parameter integer AW = 9, parameter integer PW = 0) (   // PW: the width class (v2.1, EN_PITW)
    input  wire          clk,
    input  wire          rst_n,
    input  wire          run,
    input  wire          go,           // stage 0 has written its table
    input  wire [7:0]    act,          // >= 2 edges (stage 0's W_CNT)
    input  wire [7:0]    roled,        // stage 0 gave the wire a role
    input  wire          refused,      // stage 0 refused the bus
    input  wire [71:0]   cnt_flat,     // edges per wire, 8 x 9 bits
    output reg           walk_go,      // a walk of stage 0's decoder
    output reg           hold,         // freeze the decoder: an interval is in flight
    output reg  [2:0]    w,            // the wire: stage 0 points its fold's `wc` at it
    // cut 1 (Wilson's budget, 10-31): STAGE 0'S OWN FOLD gives the interval --
    // its P1 stage holds the record and `t - last_t` of wire wc until the next
    // record, which `hold` keeps from coming. No second subtractor, no copy of t.
    input  wire          p1_v,         // a record entered P1 this cycle
    input  wire [7:0]    p1_rm,
    input  wire [7:0]    p1_lv,
    input  wire [24:0]   p1_civ,       // t - (wire wc's previous edge)
    input  wire          wdone_p1,     // the walk's last record is in P1
    output reg           we,
    output reg  [AW-1:0] waddr,
    output reg           whi,          // the write is in the store's spare half (12-02: the byte engine)
    output reg  [7:0]    wdata,
    output reg           done,
    // stage 3 (Wilson 11-05): its reads of stage 2's records and of the decoded
    // messages, through stage 0's read port (idle once its walks are done)
    output reg           re,
    output wire [AW-1:0] raddr,
    output wire          rhi,          // the read is in the spare half (12-02)
    input  wire [7:0]    rdata,
    output reg           s3_found,     // an NRZ_ASYNC wire exists
    output reg           s3_fbs,       // ... with frame_bits < 9: UNKNOWN, not decoded
    output reg  [7:0]    s3_nmsg,      // messages decoded (sat 255)
    // no NRZ_ASYNC wire: ask stage 0 for the clocked bus's second capture (Wilson 11-06)
    output wire          ck_req,
    input  wire          ck_fin,       // answered; ck_ok = messages in, from data wire ck_w
    input  wire          ck_ok,
    input  wire [2:0]    ck_w,
    input  wire [AW-1:0] ck_wp,        // their end
    input  wire [7:0]    ck_nmsg,
    input  wire [3:0]    ck_why        // its refusal's reason code (golden WHY3)
);
  localparam [15:0] OVF     = 16'hFFFF;
  localparam [14:0] P_FIRST = 15'd4, P_LAST = 15'd16384;
  localparam [3:0]  IDLE_M  = 4'd15;
  localparam [2:0]  C_NONE = 3'd0, C_CLOCK = 3'd1, C_MANCH = 3'd2, C_ASYNC = 3'd3, C_NRZI = 3'd4,
                    C_LEVEL = 3'd5, C_UNK = 3'd6, C_ROLE = 3'd7;

  // ---------------- the shared divider: 29 / 23 bits, restoring, 29 cycles ------
  reg  [28:0] dv_q;                 // dividend in, quotient out
  reg  [23:0] dv_r;                 // remainder
  reg  [22:0] dv_d;                 // divisor
  reg  [4:0]  dv_n;
  // ⭐ b2-i (Wilson 11-27 lever (b), the divider's wide buses): the divider above is used by stages 1-2 ONLY
  // (divides start in S_RB / S_REF2 / S_RIVAL and the x_ph path; the 11-30 traced owner map). Stage 3 kept its
  // scratch fields in the divider's 76 bits, which made dv_q / dv_r / dv_d a hub read and written across the block.
  // Stage 3's fields now live in their own registers, loaded from the divider on the edge into S_S3 (S_NEXT), so
  // stage 3 starts from the same values and runs the same writes: bit-exact by construction.
  reg  [28:0] s3_q;                 // stage 3's scratch (was dv_q): G_J..G_S / P_Q..P_TWO
  reg  [23:0] s3_r;                 // (was dv_r): G_HP / G_Q / P_LP / P_LC
  reg  [22:0] s3_d;                 // (was dv_d): G_A / G_BB / P_PZ
  reg         dv_busy;
  wire [23:0] dv_try = {dv_r[22:0], dv_q[28]} - {1'b0, dv_d};
  // round(dividend / divisor) and its distance, from the quotient and remainder
  wire        rnd_c  = ({dv_r[22:0], 1'b0} >= {1'b0, dv_d});
  wire [22:0] err_c  = rnd_c ? (dv_d - dv_r[22:0]) : dv_r[22:0];
  wire [28:0] m_r_c  = dv_q + {28'd0, rnd_c};
  // THE DIVIDER'S TAIL REGISTER (Wilson 11-07, the slow corner): the round / distance / hit chain above ran on
  // through stage 1's harmonic test and stage 2's steps into p / acc in the same cycle. Its results are
  // registered every cycle; a divide holds dv_busy one cycle past its last step, so every reader (all wait
  // on !dv_busy) sees the registered values of the finished divide.
  reg  [22:0] err;
  reg  [28:0] m_r;
  reg         hit;
  reg  [4:0]  m16;                  // a run in bit periods (> 15 = idle)
  always @(posedge clk or negedge rst_n)
    if (!rst_n) begin err <= 23'd0; m_r <= 29'd0; hit <= 1'b0; m16 <= 5'd0; end
    else begin
      err <= err_c; m_r <= m_r_c;
      hit <= (m_r_c != 29'd0) && ({err_c, 3'b000} <= {3'b000, dv_d});
      m16 <= (m_r_c > 29'd15) ? 5'd16 : {1'b0, m_r_c[3:0]};
    end

  // ---------------- control ---------------------------------------------------------
  localparam [4:0] S_IDLE = 5'd0,  S_WIRE = 5'd1,  S_PRE = 5'd2,  S_BANK = 5'd3,  S_RIVAL = 5'd4,
                   S_HARM = 5'd5,  S_RB = 5'd6,    S_REF1 = 5'd7, S_REF2 = 5'd8,  S_REF2D = 5'd9,
                   S_PHASE = 5'd10, S_ST2 = 5'd11, S_ASYNC = 5'd12, S_SPAN = 5'd13, S_CLASS = 5'd14,
                   S_WR = 5'd15,   S_NEXT = 5'd16, S_S3 = 5'd17,
                   S_PW0 = 5'd18,  S_PW1 = 5'd19,  S_PW1D = 5'd20, S_PW2 = 5'd21, S_PW2D = 5'd22;   // the width class (v2.1)
  reg  [4:0]  st;
  reg  [14:0] p;
  wire [14:0] p_step = (p[14:5] == 10'd0) ? 15'd1 : {5'd0, p[14:5]};
  wire [15:0] p_next = {1'b0, p} + {1'b0, p_step};
  wire        p_end  = (p_next > {1'b0, P_LAST});

  // the walk: one wire's intervals, one in flight at a time
  reg         has_prev, last_l, wend;
  reg         x_v, x_lvl;
  reg  [1:0]  x_ph;                 // 0 new, 1 dividing, 2 stepping (ASYNC)
  // the interval in flight, saturated (golden wire_ivs: min(t - prev, OVF)).
  // P1 holds it: `hold` keeps the next record out
  wire [15:0] x_iv = (p1_civ > {9'd0, OVF}) ? OVF : p1_civ[15:0];

  // stage 1
  reg  [8:0]  n, n1;                // non-OVF intervals, and those at level 1
  reg         idle_lvl;
  wire [8:0]  n_act = idle_lvl ? (n - n1) : n1;
  wire [8:0]  n_idl = idle_lvl ? n1 : (n - n1);
  reg  [14:0] bp;
  reg  [8:0]  bh;
  reg         bq, rival, s1ok;          // s1ok: stage 1 returned OK (P_hat, phase, score are claims)
  // cut 2: the harmonic test's larger period, from P and P_best (both stable)
  wire [14:0] rv_hi = (p > bp) ? p : bp;
  reg  [18:0] p16;
  // ⭐ ONE accumulator for every pass (Wilson 10-31, measured lever 3):
  //   stage 1:  HA [8:0]  HI [17:9]  H [26:18]  SI [51:27]  SM [74:52]
  //   stage 2:  BODY [8:0]  IDLE [17:9]  LE0 [26:18]  LE1 [35:27]  N0 [44:36]  N1 [53:45]
  //             ILV [55:54]  BLV [57:56]  M1 58  M2 59  MO 60  M7 61  MMAX [65:62]
  //   ASYNC:    FR [8:0]  FJ [12:9]  INFR 13  ABAD 14  RUN [19:15]
  //   SPAN:     CUR [21:9]  MAX [34:22]  NSP [43:35]
  //   PRE:      IVMAX [15:0] (cut 3: the longest interval, free before the bank)
  //   PHASE:    PH [58:44]  PHDONE 59 (cut 7: the phase from a closing walk -- the
  //             first interval again, divided by the FINAL P_hat; no t0, no phase register)
  reg  [74:0] acc_bk, acc_s3; reg  [65:0] acc_s2;   // acc split by pass group (Wilson 11-27, b1): bank / stage 2 (writes 65..0) / stage 3
  wire        qual   = (acc_bk[8:0] >= n_act - {3'd0, n_act[8:3]}) && ({acc_bk[17:9], 1'b0} >= {1'b0, n_idl});
  // stage 2's tests, reduced to flags as its walk ends (frees the accumulator)
  reg         f_clock, f_manch, f_nrzi, f_irreg, f_atry, f_body, a_idle;
  // ===========================================================================
  // THE WIDTH CLASS (v2.1, 12-10; desk design section 3, rulings Q1-Q3): a wire whose record would be
  // UNKNOWN why 2..4 or LEVEL_CODE is tried as a time-encoded wire before the record is written --
  // every other class is untouched by construction. On the CARRIER level L (the active level first,
  // then the idle one): x = its non-OVF intervals, o = the other level's, T = an x plus the o right after it.
  //   PW0  a = min x, Xmax = max x, Omin = min o, Tmin = min T (no divide)
  //   PW1  the band of a (p16 = 18a: m = 1 and hit <=> x in [0.984a, 1.266a]): c_lo, its mean mu_lo16;
  //        b = the least non-member; n_T = #T <= Tmin + Tmin/8; n_O = #o <= Omin + Omin/4
  //   PW2  the band of b (p16 = 18b): c_hi, mu_hi16
  //   PW_BIN  c >= 16, b < PW_BMAX, c_lo, c_hi >= max(2, c/16), c_lo + c_hi >= c - c/8
  //   PW_VAL  else c >= 16, Xmax > a + a/4 and (n_T >= c - c/8: the period is fixed; or n_O >= #o - #o/8, #o >= 16)
  // Record: cls 6, why 0 (the one unused pair), cond 1, wh = 0 BIN / 1 VAL (layout at S_WR).
  // PW_BMAX 25,890 (not the desk's 29,127): a band member is <= 20.25 b in 16.4 fixed point, so
  // b < 25,890 keeps mu16 < 2^19 and 18b < 2^19 -- p16's 19 bits, the divider's existing ranges.
  // Scratch: the accumulators (stage 3 reads only acc_s3, cleared after the record); acc_s2[59:44]
  // (the phase) is never touched, and p16 is saved and restored when no width class is found.
  // ===========================================================================
  localparam [15:0] PW_BMAX = 16'd25890;
  reg         pw_try, pw_rec, pw_l, pw_2nd, pw_bok, pw_v1, pw_v2;
`define PW_C   acc_bk[8:0]                   // band members (per walk)
`define PW_SI  acc_bk[33:9]                  // their sum
`define PW_XP  acc_bk[49:34]                 // the pending x of a T (16'hFFFF: none)
`define PW_NT  acc_bk[58:50]                 // n_T (PW1)
`define PW_NO  acc_bk[67:59]                 // n_O (PW1)
`define PW_OM  acc_s2[15:0]                  // Omin (PW0-PW1)
`define PW_B   acc_s2[31:16]                 // b (PW1)
`define PW_ML  acc_s2[18:0]                  // mu_lo16 (from PW1D: OM / B are spent)
`define PW_CL  acc_s2[27:19]                 // c_lo (from PW1D)
`define PW_MS  acc_s2[35:28]                 // misses (BIN)
// V21-9: the gap tests' values, all gathered in PW2 (in PW1 acc_s2[31:16] is b's). LX shares MS's bits
// (MS is written only at PW2D, as LX is last read); B2 / HX use PW2's free accumulator fields (PW_XP is
// not written in PW2, PW_NT / PW_NO only in PW1). acc_s2[43:28] is read elsewhere only by fb / frames,
// which apply to NRZ_ASYNC alone (never a width wire).
`define PW_LX  acc_s2[43:28]                 // Lmax: in PW2 the carrier x < b are exactly band a's members
`define PW_B2  acc_bk[49:34]                 // b, kept for PW2D (PW_B's bits are mu_lo16's from PW1D)
`define PW_HX  acc_bk[65:50]                 // Hmax, the largest band-b member (PW2)
`define PW_SV  acc_s3[18:0]                  // p16 as stages 1-2 left it
`define PW_A   acc_s3[34:19]                 // a
`define PW_XM  acc_s3[50:35]                 // Xmax
`define PW_TM  acc_s3[67:51]                 // Tmin (17 bits; all ones: no T)
`define PW_IN0 begin acc_bk <= 75'd0; `PW_XP <= 16'hFFFF; `PW_OM <= 16'hFFFF; `PW_A <= 16'hFFFF; `PW_XM <= 16'd0; `PW_TM <= 17'h1FFFF; end
`define PW_VAL begin pw_rec <= 1'b1; cls <= C_UNK; why <= 3'd0; cond <= 1'b1; wh <= 1'b1; st <= S_WR; end
`ifdef M_S12_PW_ONE_LEVEL
`define PW_NEXT begin p16 <= `PW_SV; st <= S_WR; end   // the must-fire: the idle level is never tried
`else
`define PW_NEXT begin if (!pw_2nd) begin pw_2nd <= 1'b1; pw_l <= ~pw_l; `PW_IN0 walk_go <= 1'b1; st <= S_PW0; end else begin p16 <= `PW_SV; st <= S_WR; end end
`endif
  wire        pw_on   = (PW != 0);
  wire        pw_walk = pw_on && ((st == S_PW0) || (st == S_PW1) || (st == S_PW2));
  wire        pw_r    = pw_on && pw_rec;
  wire [8:0]  pw_c    = pw_l ? n1 : (n - n1);
  wire [8:0]  pw_co   = n - pw_c;
  wire [8:0]  pw_min  = (pw_c[8:4] < 5'd2) ? 9'd2 : {4'd0, pw_c[8:4]};
  wire [8:0]  pw_78   = pw_c - {3'd0, pw_c[8:3]};
  wire [8:0]  pw_o78  = pw_co - {3'd0, pw_co[8:3]};
  wire [16:0] pw_tm   = `PW_TM;
  wire [15:0] pw_om   = `PW_OM;
  wire [15:0] pw_a    = `PW_A;
  wire [15:0] pw_xm   = `PW_XM;
  wire [18:0] pw_ml   = `PW_ML;
  wire [17:0] pw_tthr = {1'b0, pw_tm} + {4'd0, pw_tm[16:3]};
  wire [16:0] pw_othr = {1'b0, pw_om} + {3'd0, pw_om[15:2]};
  wire [16:0] pw_t    = {1'b0, `PW_XP} + {1'b0, x_iv};
`ifdef M_S12_PW_C16
  wire [20:0] pw_18a  = {1'b0, `PW_A, 4'd0};      // the must-fire: band [a, 1.125a]
  wire [20:0] pw_18b  = {1'b0, `PW_B, 4'd0};
`else
  wire [20:0] pw_18a  = {1'b0, `PW_A, 4'd0} + {4'd0, `PW_A, 1'b0};
  wire [20:0] pw_18b  = {1'b0, `PW_B, 4'd0} + {4'd0, `PW_B, 1'b0};
`endif
  wire [9:0]  pw_sum  = {1'b0, `PW_CL} + {1'b0, `PW_C};
  wire [8:0]  pw_miss = pw_c - pw_sum[8:0];
  // BIN: the two populations apart -- b, a non-member of band a, is >= 1.6875a (16b >= 27a), so V21-9 dropped the
  // old b > a + a/2 test (always true); DShot, WS2812 2x, NEC 3x, 1-Wire 10x; the gap tests below refuse a spread
  // (a spread of widths is not two populations). VAL: the width varies (Xmax > a + a/4) -- a fixed width is a clock's duty.
`ifdef M_S12_PW_NO_VAR
  wire        pw_var  = 1'b1;                    // the must-fire: a fixed width is a value
`else
  wire        pw_var  = ({1'b0, pw_xm} > ({1'b0, pw_a} + {3'b000, pw_a[15:2]}));
`endif
`ifdef M_S12_PW_POOL
  wire        pw_oth  = 1'b0;                    // the must-fire: the band folds take the other level too
`else
  wire        pw_oth  = (x_lvl != pw_l);
`endif
`ifdef M_S12_PW_NO_78
  wire        pw_ok78 = 1'b1;                    // the must-fire: no 7/8 acceptance
`else
  wire        pw_ok78 = (pw_sum >= {1'b0, pw_78});
`endif
  // V21-9: the gap b - Lmax at least the low band's spread (b + a >= 2 Lmax) and the high band's
  // (2b >= Hmax + Lmax), both at PW2D (the golden's PW1 test fails to the same VAL / next-level path): two populations, not one spread of widths cut in two by a wide band
`ifdef M_S12_PW_NO_GAP
  wire        pw_gl   = 1'b1;                    // the must-fire: no gap tests
  wire        pw_gh   = 1'b1;
`else
  wire        pw_gl   = ({2'b00, `PW_B2} + {2'b00, pw_a}) >= {1'b0, `PW_LX, 1'b0};
  wire        pw_gh   = {1'b0, `PW_B2, 1'b0} >= ({2'b00, `PW_HX} + {2'b00, `PW_LX});
`endif
  // ASYNC: the frame length under test, and the one found
  reg  [3:0]  L, a_L;
  // the record. cut 4: frame bits and frames are READ from the accumulator as
  // the record is written (SPAN's result stays there until the next wire)
  reg  [2:0]  cls, why;
  // the width class's entry: UNKNOWN 2..4 or LEVEL_CODE. Not why 5 (a possible stretched clock: v2 refuses a data
  // code there on purpose), not 1 / 6 / 7, and no claimed class (CLOCK, MANCHESTER, NRZ_ASYNC, NRZI)
`ifdef M_S12_PW_FIRST
  wire        pw_elig = (cls != C_NONE) && (cls != C_ROLE) && !(cls == C_UNK && (why == 3'd1 || why == 3'd6));   // the must-fire: every class
`else
  wire        pw_elig = (cls == C_LEVEL) || (cls == C_UNK && why >= 3'd2 && why <= 3'd4);
`endif
  reg         cond, wh, f_span;
  reg  [3:0]  wb;
  wire [12:0] fb     = (cls != C_ASYNC) ? 13'd0 : f_span ? acc_s2[34:22] + 13'd1 : {9'd0, a_L};
  wire [7:0]  frames = (cls != C_ASYNC || !f_span) ? 8'd0 : (acc_s2[43:35] > 9'd255) ? 8'd255 : acc_s2[42:35];   // v1-literal-ok: an 8-bit saturation clamp, not a store address

  wire [8:0]  cnt_w [0:7];
  genvar gi;
  generate for (gi = 0; gi < 8; gi = gi + 1) begin : g_cnt
    assign cnt_w[gi] = cnt_flat[gi*9 +: 9];
  end endgenerate
  // R2: another active wire with at least as many edges as this wire has intervals
  reg r2_hit;
  integer j;
  always @(*) begin
    r2_hit = 1'b0;
    for (j = 0; j < 8; j = j + 1)
      if (j[2:0] != w && act[j] && cnt_w[j] >= cnt_w[w] - 9'd1) r2_hit = 1'b1;
  end
  wire [7:0] sc8 = (bh > 9'd255) ? 8'd255 : bh[7:0];   // v1-literal-ok: an 8-bit saturation clamp, not a store address
  wire [7:0] n8  = (n  > 9'd255) ? 8'd255 : n[7:0];   // v1-literal-ok: an 8-bit saturation clamp, not a store address


  // ===========================================================================
  // STAGE 3, PIECE 1 (Wilson 11-05): the decode walk -- golden async_bytes on
  // the first NRZ_ASYNC wire, its messages written BEHIND the read pointer from
  // byte 128 as [length][bytes...] (frame_bits >= 9 keeps the decode moving
  // forward; each decoded byte costs >= 2 records of >= 9 bits). ONE 26-bit ALU
  // (its borrow is every compare), a few cycles a step, and every wide value in
  // a register stages 1-2 are done with (their records are written):
  // ===========================================================================
// 12-02 ("pieces go"): the scan point x, the gap test / sample point lq, the sample
// step sa, the interval's end e, the total tot, fl = (fb p16) >> 4 (all ones if
// >= 2^25), its product p30, frame_bits fb and the interval's length clen live in
// the store's spare half (the byte engine's slots, below); these two flags do not
`define S3_OPEN  s3_open                    // a message is open
`define S3_MBYTE s3_mbyte                   // sampling a byte (else scanning)
`define S3_BY    bh[7:0]
`define S3_MLEN  n[7:0]
`define S3_WP    p[8:0]
`define S3_LA    n1
`define S3_BI    L[2:0]
`define S3_HLE   a_L[0]                     // last_end exists (the multiply's sticky overflow before)
`define S3_CUR   a_L[1]                     // an interval is current
`define S3_L     a_L[2]                     // its level
`define S3_IDLE  a_L[3]                     // the idle level
  localparam [6:0] T_RD = 7'd0, T_RW = 7'd1, T_RV = 7'd2, T_MUL = 7'd3, T_PRE = 7'd4, T_PRE1 = 7'd5,
                   T_CHK = 7'd6, T_LOC = 7'd7, T_ADV = 7'd8, T_STEP = 7'd9, T_FOUND = 7'd10,
                   T_SPL = 7'd11, T_SA0 = 7'd12, T_MID = 7'd13, T_MLOC = 7'd14, T_SAI = 7'd15,
                   T_XE = 7'd16, T_LQ1 = 7'd17, T_LQ2 = 7'd18, T_END = 7'd19, T_DRAIN = 7'd20,
                   T_DONE = 7'd21, T_CK = 7'd115;
  localparam [12:0] S3_MIN_FB = 13'd9;      // start + 8 data bits (Wilson 11-05)
  localparam [AW-1:0] S3_CAP = 9'd128;
  reg  [7:0]  t3;
  reg         s3_wk, s3_open, s3_mbyte;   // stage 0's decode walk is stage 3's (piece 1); its two flags
  // THE REASON CODE (Wilson 11-06; golden WHY3): why the record has no
  // polynomial or no init, written in byte 128's low nibble when init is not.
  // g_try / g_skip: a group of >= 2 frames fit the store / was too big for it
  // (golden: "insufficient store" = skipped and none tried)
  reg  [3:0]  s3_why;
  reg         g_try, g_skip;
  // the benches' snapshot point: the record's last write is about to start
  // (option (a): the messages are checked from a dump taken here)
  wire        s3_rec_wr = (st == S_S3) && (t3 == 7'd112);
  assign      ck_req = (st == S_S3) && (t3 == T_CK);
  wire        t3_walk = (st == S_S3) && s3_wk;      // piece 1's walk, from its first walk_go to T_DRAIN's end
  wire        exh = wend & ~x_v & ~walk_go;      // no interval will come (not the last walk's wend)
  // ===========================================================================
  // STAGE 3, PIECE 2 (Wilson 11-05): the GCD -- golden crc_poly_gcd_s3_fit,
  // bit for bit. Per length group (first-appearance order, >= 4 frames, and
  // 2 L <= 512 - end of messages), per bit order: the differences m_a ^ m_0 into
  // two L-byte buffers after the messages, polynomials RIGHT-ALIGNED (constant
  // term = bit 0 of the last byte), and the BINARY gcd on odd parts (over GF(2)
  // odd(gcd(d...)) = gcd(odd(d)...), which is what the golden keeps): swap so
  // deg x >= deg y, x ^= y, shift x right by its trailing zeros, until x = 0.
  // The best candidate lives in the record (120..127) and the golden's order is
  // a key: more differences, then bit order MSB-first, then the larger group,
  // then the earlier (= the one found first). Every value in an idle register.
  // ===========================================================================
`define G_RA     acc_s3[8:0]                   // the read address
`define G_DX     acc_s3[19:9]                  // deg x (the buffer being reduced)
`define G_DY     acc_s3[30:20]                 // deg y (= g between differences)
`define G_DN     acc_s3[41:31]                 // a pass's top set bit
`define G_TZ     acc_s3[52:42]                 // a pass's lowest set bit (the shift)
`define G_CB     acc_s3[60:53]                 // a byte held across reads
`define G_GRD    acc_s3[68:61]                 // the byte read
`define G_RRET   p16[6:0]                   // where a read returns
`define G_J      s3_q[7:0]                  // byte index from the top (counts down)
`define G_K      s3_q[15:8]                 // byte index from the bottom; the record byte
`define G_S      s3_q[25:16]                // the shift's source index
`define G_HP     s3_r[8:0]                  // the group's first message
`define G_Q      s3_r[17:9]                 // the counting scan
`define G_A      s3_d[8:0]                  // the member being differenced
`define G_BB     s3_d[17:9]                 // buffer B = end + L (buffer A = end)
`define G_LEN    bh[7:0]
`define G_CNT    n[7:0]                     // frames of this length
`define G_USED   n1[7:0]                    // nonzero differences
`define G_SRET   bp[5:0]                    // where a shift returns
`define G_BU     bp[13:6]                   // the best's differences
`define G_LSB    a_L[0]
`define G_GV     a_L[1]                     // g exists
`define G_YS     a_L[2]                     // y's buffer (1 = B)
`define G_XS     a_L[3]                     // x's buffer
`define G_NZ     L[0]                       // a pass saw a set bit
`define G_PAST   L[1]                       // the counting scan has passed the group's first
`define G_NF     L[2]                       // not the first of its length
`define G_NX0    L[3]                       // the shift's source ran out (zeros)
`define G_BF     wb[0]                      // the record holds a candidate
`define G_BL     wb[1]                      // ... in LSB-first order
  localparam [6:0] G_INI = 7'd22, G_HDR = 7'd23, G_HDR1 = 7'd24, G_CS = 7'd25, G_CS1 = 7'd26,
                   G_CSE = 7'd27, G_CAP = 7'd28, G_CAP1 = 7'd29, G_GRP = 7'd30, G_MS = 7'd31,
                   G_MS1 = 7'd32, G_D0 = 7'd33, G_D1 = 7'd34, G_D2 = 7'd35, G_D3 = 7'd36,
                   G_D4 = 7'd37, G_DEND = 7'd38, G_DSH = 7'd39, G_NXM = 7'd40, G_ST = 7'd41,
                   G_X0 = 7'd42, G_X1 = 7'd43, G_X2 = 7'd44, G_X3 = 7'd45, G_X4 = 7'd46,
                   G_XEND = 7'd47, G_SH0 = 7'd48, G_SH1 = 7'd49, G_SH3 = 7'd50, G_SH3B = 7'd51,
                   G_SH4 = 7'd52, G_SH5 = 7'd53, G_SHE = 7'd54, G_GEND = 7'd55, G_C0 = 7'd56,
                   G_C1 = 7'd57, G_C2 = 7'd58, G_C3 = 7'd59, G_CW = 7'd60, G_CW1 = 7'd61,
                   G_GNX = 7'd62, G_RD = 7'd63, G_RW = 7'd64, G_RV = 7'd65, G_FIN = 7'd66, G_SH2 = 7'd67;
  wire [AW-1:0] g_xb = `G_XS ? `G_BB : `S3_WP;  // the buffers' bases
  wire [AW-1:0] g_yb = `G_YS ? `G_BB : `S3_WP;
  function [2:0] g_msb(input [7:0] v);          // the top set bit of a nonzero byte
    g_msb = v[7] ? 3'd7 : v[6] ? 3'd6 : v[5] ? 3'd5 : v[4] ? 3'd4 :
            v[3] ? 3'd3 : v[2] ? 3'd2 : v[1] ? 3'd1 : 3'd0;
  endfunction
  function [2:0] g_lsb(input [7:0] v);          // the lowest set bit of a nonzero byte
    g_lsb = v[0] ? 3'd0 : v[1] ? 3'd1 : v[2] ? 3'd2 : v[3] ? 3'd3 :
            v[4] ? 3'd4 : v[5] ? 3'd5 : v[6] ? 3'd6 : 3'd7;
  endfunction
  // the difference byte, in the group's bit order (LSB-first = each byte reversed)
  wire [7:0]  g_dv  = `G_CB ^ `G_GRD;
  wire [7:0]  g_d   = `G_LSB ? {g_dv[0], g_dv[1], g_dv[2], g_dv[3], g_dv[4], g_dv[5], g_dv[6], g_dv[7]} : g_dv;
  wire [7:0]  g_xv  = `G_CB ^ `G_GRD;            // x ^ y
  wire [7:0]  g_nx  = `G_NX0 ? 8'd0 : `G_GRD;    // the shift's next-higher source byte
  wire [15:0] g_fn  = {g_nx, `G_CB} >> acc_s3[44:42];
  wire [1:0]  g_wc  = (`G_DY == 11'd8) ? 2'd1 : (`G_DY == 11'd16) ? 2'd2 : 2'd3;
  wire        g_cand = `G_GV && (`G_USED >= 8'd3) &&
                       ((`G_DY == 11'd8) || (`G_DY == 11'd16) || (`G_DY == 11'd32));
  // the golden's order as a key (the record holds the best so far)
  wire        g_better = !`G_BF || (`G_USED > `G_BU) ||
                         ((`G_USED == `G_BU) && ((!`G_LSB && `G_BL) || ((`G_LSB == `G_BL) && (`G_CNT > `G_GRD))));
  // the poly bytes: the low w bits of g are its last w / 8 bytes
  wire        g_pb  = (`G_K == 8'd4) || ((`G_K == 8'd5) && (g_wc != 2'd1)) || (s3_q[15:9] == 7'd3 && g_wc == 2'd3);
  // ===========================================================================
  // STAGE 3, PIECE 3 (Wilson 11-05): init and xorout -- golden io_evidence +
  // crc_init_xorout + canonical_member, bit for bit, WITHOUT the golden's
  // matrix (method evidence: model/pit_solver_evidence.py, 6000/6000):
  //   * evidence: lengths in increasing order over every message but the LAST;
  //     a length counts with >= 2 frames whose differences are all 0 mod g (a
  //     shift register over m ^ m_0 must end at 0); the first two lengths
  //     longer than w / 8 bytes give m1, m2 (the first frame of each)
  //   * the golden's columns are x^j P mod g: ONE equation, P init = y (mod g).
  //     Times x^w both sides take WHOLE frames: y' = reg(m1) ^ reg(m2) and
  //     P' = x^(8 L1) + x^(8 L2) mod g, each a shift-register pass
  //   * binary gcd as a modular DIVISION: (a, u) = (P', y'), (b, v) = (g, 0),
  //     keeping a init = u and b init = v (mod g). Halve a (u / x mod g: g is
  //     odd), or swap so a >= b, then a ^= b, u ^= v. At a = 0: u must be 0
  //     (else no init solves), b = h = gcd(P', g), h init = v (mod g):
  //     h | v or no solution, and the canonical member -- the golden's SMALLEST
  //     init -- is (v / h) mod (g / h); a kernel exactly when h != 1
  //   * xorout = c1 ^ reg(d1, init): the register over m1's data, then its last
  //     w / 8 bytes rotated in (the register's top out, XORed with the CRC bit)
  // SPACE RULE (Wilson 11-05, NARROWED 12-02 "store go"): nothing of piece 3
  // goes in bytes 0..511 -- the messages and the GCD's buffers keep the whole
  // of 128..511 (the golden's capacity rule) and the store is only read there;
  // the record's last 8 bytes (128..135) are written LAST (option (a)): init,
  // xorout little-endian, zeros when there is none. a, b, u, v -- the working
  // fields -- live in the store's SPARE HALF (bytes 512 + 128..255, above the
  // program store entirely), worked a byte at a time by the byte engine below.
  // The 11-05 rule protected store capacity and message integrity, not timing
  // or the port: the engine is halted in SNIFF, so no fetch is ever displaced.
  // ===========================================================================
// a (33): the register passes, the gcd's a, the remainder; b (33): P', then the
// gcd's b = h, then init; u (33); v (32) -- in the spare half (the byte engine)
`define P_G      {n[7:0], bh[8:0], bp[14:0]}             // g without its top bit (32)
`define P_A1     n1[8:0]                    // m1's header
`define P_A2     {acc_s3[74:69], wb[2:0]}      // m2's header
`define P_J      {x_ph, why, cls}           // bytes / steps left in a pass
`define P_BI     {f_clock, f_manch, f_nrzi} // the bit in the byte
`define P_NV     {f_irreg, f_atry}          // lengths found as evidence
`define P_OK     f_body                     // every difference so far is 0 mod g
`define P_KER    a_idle                     // the kernel flag (h != 1)
`define P_IO     wh                         // init / xorout found
`define P_YF     n[8]                       // the second frame's pass; xorout's CRC bytes
`define P_LSB    a_L[0]
`define P_WC     a_L[2:1]
`define P_LP     s3_r[11:4]                 // the evidence scan: the last length tried
`define P_LC     s3_r[19:12]                // ... the next (0 = none)
`define P_Q      s3_q[8:0]                  // ... the header scan
`define P_M0     s3_q[17:9]                 // ... the group's first frame
`define P_PM     s3_q[26:18]                // ... the member's byte
`define P_M0F    s3_q[27]
`define P_TWO    s3_q[28]                   // ... a second frame was seen
`define P_PZ     s3_d[8:0]                  // ... m_0's byte
// writes: one per register (yosys refuses some multi-register LHS concatenations)
`define P_G_W(x) begin {n[7:0], bh[8:0], bp[14:0]} <= (x); end  // W1 (12-05): one 32-bit write, was three shifted ones
`define P_A2_W(x) begin {acc_s3[74:69], wb[2:0]} <= (x); end   // W1: one 9-bit write
`define P_J_W(x) begin {x_ph, why, cls} <= (x); end            // W1: one 8-bit write
`define P_BI_W(x) begin {f_clock, f_manch, f_nrzi} <= (x); end // W1: one 3-bit write
`define P_NV_W(x) begin f_irreg <= (x) >> 1; f_atry <= (x); end
  localparam [6:0] P_R0 = 7'd68, P_R1 = 7'd69, P_R2 = 7'd70, P_R3 = 7'd71, P_E0 = 7'd72, P_E1 = 7'd73,
                   P_E2 = 7'd74, P_E3 = 7'd75, P_G1 = 7'd76, P_G2 = 7'd77, P_D1 = 7'd78, P_D2 = 7'd79,
                   P_D3 = 7'd80, P_D4 = 7'd81, P_D5 = 7'd82, P_D6 = 7'd83, P_G5 = 7'd84, P_P0 = 7'd85,
                   P_P1 = 7'd86, P_P2 = 7'd87, P_P3 = 7'd88, P_P4 = 7'd89, P_P5 = 7'd90, P_P6 = 7'd91,
                   P_Y1 = 7'd92, P_Y2 = 7'd93, P_Y3 = 7'd94, P_Y4 = 7'd95, P_Y5 = 7'd96, P_Y6 = 7'd97,
                   P_S0 = 7'd98, P_V0 = 7'd99, P_W2B = 7'd100, P_V2 = 7'd101, P_V4 = 7'd103,
                   P_V6 = 7'd105, P_X1 = 7'd106, P_X2 = 7'd107, P_X3 = 7'd108, P_X4 = 7'd109,
                   P_X5 = 7'd110, P_F = 7'd111, P_W0 = 7'd112, P_W1 = 7'd113, P_W2 = 7'd114;
  // ===========================================================================
  // ⭐ THE BYTE ENGINE (Wilson 12-02, "store go"; pieces 1-2 "pieces go").
  // Stage 3's working fields live in the store's SPARE HALF, not in registers:
  // slot s (4 bits), byte k (bits 8k..8k+7) at spare offset {01, s, k} =
  // 128 + 8 s + k, i.e. store byte 512 + 128 + 8 s + k, macro row 160 + 2 s +
  // k / 4 (row = byte / 4, lane = byte % 4): rows 160..191, outside bytes
  // 0..511 entirely and clear of the USB buffer's rows 128..131.
  //   piece 3: a, b, u (33 bits, byte 4 = bit 32), v (32)
  //   piece 1: x, lq, e, tot, fl (25 bits), sa (23), the product p30 (30),
  //            fb (13: byte 0 = bits 7..0, byte 1 bit 0 = bit 8, byte 2 = 12..9),
  //            clen (16)
  // Every operation of the old one-cycle datapath is a PASS over a field's
  // bytes through the narrow port -- read x (and y), write the result, a carry
  // from byte to byte -- so each result is the old one bit for bit, by
  // construction (the same arithmetic, a byte at a time):
  //   LF    a = (a << 1 within w) ^ (top ^ bit ? K : 0)  (golden _crc_reg; K = g,
  //         or 1 for xorout's CRC bytes), the top read first
  //   DIV   r = {a[31:0], q}; t = r[top(d)]; a = r ^ (t ? d : 0); then the
  //         dividend shifts t in (v, or u) -- top(d) found by a TOP scan before
  //   SHR / HALF   a >> 1; (u ^ (u0 ? gf : 0)) >> 1, MSB first, u0 read first
  //   CMP   a < b, a != 0 (MSB first, one pass); NZ, TOP scans; copies, xors,
  //         swaps, constants (0, 1, gf, all ones)
  //   ADD / SUB   x + y, x - y (its borrow = x < y); an operand is a field or
  //         a register (the interval, p16 and its shifts); a field shifted right
  //         by 4 or 5 is read a byte AHEAD (the lag register holds the last)
  //   MUL   p30 = 2 p30 + (fb's bit ? p16 : 0), the bit read first; its
  //         overflow (old bit 29, a carry into bit 30) sets the sticky HLE
  // A write keeps its field's width (the top byte masked: 33-bit fields keep
  // byte 4's bit 0, v's byte 4 is 0, 25-bit fields keep byte 3's bit 0, ...).
  // A read is the store's: requested in B_GO / B_LX / B_RV, on rdata two cycles
  // later (B_RV); a write never shares a cycle with a read.
  // A step CALLS a pass (`BX_CALL(op, return step)); a pass may chain the next
  // (u_nx) or loop (the division's J steps, the register's 8 bits, the
  // multiply's 13). During stage 0's decode walk a call HOLDS the decoder
  // (`BX_CALLH): the engine's reads share its port and its rdata.
  // ===========================================================================
`define T3(x) t3 <= (x)
`define BX_CALL(op, ret) begin bx_op <= (op); bx_ret <= (ret); t3 <= B_GO; end
`define BX_RET begin t3 <= bx_ret; if (bx_hr) begin hold <= x_v; bx_hr <= 1'b0; end end
`define BX_CALLH(op, ret) begin bx_op <= (op); bx_ret <= (ret); t3 <= B_GO; hold <= 1'b1; bx_hr <= 1'b1; end
  localparam [7:0] B_GO = 8'd116, B_LX = 8'd117, B_RW = 8'd118, B_RV = 8'd119, B_W = 8'd120,
                   B_W2 = 8'd121, B_END = 8'd122,
                   P_D7 = 8'd123, P_S0D = 8'd124, P_V0D = 8'd125, P_V2D = 8'd126, P_W2A = 8'd127,
                   T_MULE = 8'd128, T_MULF = 8'd129, T_PRE0 = 8'd130, T_PRE1B = 8'd131, T_CHK2 = 8'd132,
                   T_LOCW = 8'd133, T_ADV2 = 8'd134, T_SPL2 = 8'd135, T_SA0B = 8'd136, T_MLOCW = 8'd137,
                   T_SAI2 = 8'd138, T_XE2 = 8'd139, T_XE3 = 8'd140, T_LQ2B = 8'd141;
  // the slots
  localparam [3:0] X_A = 4'd0, X_B = 4'd1, X_U = 4'd2, X_V = 4'd3, X_X = 4'd4, X_LQ = 4'd5, X_SA = 4'd6,
                   X_E = 4'd7, X_TOT = 4'd8, X_FL = 4'd9, X_P30 = 4'd10, X_FB = 4'd11, X_CL = 4'd12;
  // a register operand (0: the field)
  localparam [2:0] R_FLD = 3'd0, R_XIV = 3'd1, R_P16 = 3'd2, R_P16X2 = 3'd3, R_P16S6 = 3'd4,
                   R_P16S2 = 3'd5, R_ZERO = 3'd6;
  localparam [3:0] FN_ZERO = 4'd0, FN_ONE = 4'd1, FN_GF = 4'd2, FN_X = 4'd3, FN_Y = 4'd4, FN_XY = 4'd5,
                   FN_LF = 4'd6, FN_DIV = 4'd7, FN_SHL = 4'd8, FN_SHR = 4'd9, FN_HALF = 4'd10,
                   FN_ADD = 4'd11, FN_SUB = 4'd12, FN_MUL = 4'd13, FN_ONES = 4'd14;
  localparam [1:0] SC_NONE = 2'd0, SC_NZ = 2'd1, SC_CMP = 2'd2, SC_TOP = 2'd3;
  localparam [2:0] PR_NONE = 3'd0, PR_LF = 3'd1, PR_HALF = 3'd2, PR_DIV = 3'd3, PR_FB = 3'd4, PR_LAG = 3'd5;
  localparam [2:0] LP_RET = 3'd0, LP_DIVJ = 3'd1, LP_BIT = 3'd2, LP_BITJ = 3'd3, LP_MUL = 3'd4;
  localparam [1:0] PH_P1 = 2'd0, PH_P2 = 2'd1, PH_X = 2'd2, PH_Y = 2'd3;
  // the passes (a chain runs in this order; a division's shift is its op + 1)
  localparam [5:0] U_ZA = 6'd1, U_ZA0 = 6'd2, U_ZA2 = 6'd3, U_ZA4 = 6'd4, U_ONE = 6'd5, U_CAB = 6'd6,
                   U_CAV = 6'd7, U_XABB = 6'd8, U_XAVU = 6'd9, U_CBA = 6'd10, U_GFB = 6'd11, U_ZV = 6'd12,
                   U_CMP = 6'd13, U_SHRA = 6'd14, U_HU = 6'd15, U_SWAB = 6'd16, U_SWUV = 6'd17,
                   U_XABA = 6'd18, U_XUVU = 6'd19, U_NZU = 6'd20, U_NZA = 6'd21, U_TB0 = 6'd22,
                   U_TB2 = 6'd23, U_TU = 6'd24, U_GFU = 6'd25, U_DBV = 6'd26, U_SV1 = 6'd27,
                   U_DBU = 6'd28, U_SU = 6'd29, U_DUV = 6'd30, U_SV2 = 6'd31, U_LF8 = 6'd32,
                   U_LFJ = 6'd33, U_LFX = 6'd34,
                   // piece 1 (the decode)
                   U_ZP30 = 6'd35, U_MUL = 6'd36, U_FLX = 6'd37, U_ONFL = 6'd38, U_ZTOT = 6'd39,
                   U_ZCL = 6'd40, U_ATOT = 6'd41, U_CCL = 6'd42, U_PCL = 6'd43, U_ZX = 6'd44,
                   U_ZE = 6'd45, U_CXT = 6'd46, U_CXE = 6'd47, U_AE = 6'd48, U_STP = 6'd49,
                   U_FND = 6'd50, U_CQX = 6'd51, U_SA0 = 6'd52, U_MID = 6'd53, U_CQE = 6'd54,
                   U_SAI = 6'd55, U_XE = 6'd56, U_ONX = 6'd57, U_LQ1 = 6'd58, U_LQ2 = 6'd59;
  reg  [5:0]  bx_op;                // the pass running
  reg  [7:0]  bx_ret;               // the step it returns to
  reg  [2:0]  bx_k;                 // the byte
  reg  [1:0]  bx_ph;                // what the read in flight is for
  reg  [7:0]  bx_x;                 // x's byte (y stays on rdata until the write)
  reg  [7:0]  bx_yp;                // a lagged operand's previous byte
  reg         bx_cy;                // the carry from byte to byte
  reg         bx_cs;                // MUL: the shift's carry (the add's is bx_cy)
  reg         bx_bl;                // LF: top ^ bit; HALF: u0; DIV: r[top(d)]; CMP / SUB: x < y; MUL: fb's bit; XE: bit 25
  reg         bx_nz, bx_dec;        // a scan saw a nonzero byte; CMP has decided (MUL: the product's bit 29)
  reg         bx_tf;                // TOP: the divisor is nonzero ...
  reg  [5:0]  bx_t;                 // ... and its top set bit
  reg         bx_hr;                // the call held the decoder: the return restores hold = x_v
  // the pass's shape, from its op
  reg         u_rx, u_ry, u_w1, u_w2, u_dn, u_ck, u_ov;
  reg  [3:0]  u_xs, u_ys, u_ws, u_ps;
  reg  [2:0]  u_xr, u_yr, u_pr, u_lp, u_pk, u_k1;
  reg  [1:0]  u_sc, u_yl;
  reg  [3:0]  u_fn;
  reg  [5:0]  u_nx;
  // the width: w = 8 / 16 / 32 (code 1 / 2 / 3), w / 8 CRC bytes
  wire [7:0]  p_nb  = (`P_WC == 2'd1) ? 8'd1 : (`P_WC == 2'd2) ? 8'd2 : 8'd4;
  wire [2:0]  p_tb  = (`P_WC == 2'd1) ? 3'd0 : (`P_WC == 2'd2) ? 3'd1 : 3'd3;   // the register's top byte
  // the register's input bit (golden _crc_reg): bit P_BI of the byte in G_CB
  wire [7:0]  p_cb  = `G_CB;
  wire        p_bit = `P_LSB ? p_cb[`P_BI] : p_cb[3'd7 - `P_BI];
  always @(*) begin
    u_rx = 1'b0; u_ry = 1'b0; u_w1 = 1'b0; u_w2 = 1'b0; u_dn = 1'b0; u_ck = 1'b0; u_ov = 1'b0;
    u_xs = X_A; u_ys = X_B; u_ws = X_A; u_ps = X_A; u_xr = R_FLD; u_yr = R_FLD; u_yl = 2'd0;
    u_pk = p_tb; u_k1 = 3'd4; u_sc = SC_NONE; u_pr = PR_NONE; u_lp = LP_RET; u_fn = FN_ZERO; u_nx = 6'd0;
    case (bx_op)
      U_ZA:   u_w1 = 1'b1;
      U_ZA0:  begin u_w1 = 1'b1; u_nx = U_TB0; end
      U_ZA2:  begin u_w1 = 1'b1; u_nx = U_GFU; end
      U_ZA4:  begin u_w1 = 1'b1; u_nx = U_TU; end
      U_ONE:  begin u_w1 = 1'b1; u_fn = FN_ONE; end
      U_CAB:  begin u_rx = 1'b1; u_w1 = 1'b1; u_ws = X_B; u_fn = FN_X; end
      U_CAV:  begin u_rx = 1'b1; u_w1 = 1'b1; u_ws = X_V; u_fn = FN_X; end
      U_XABB: begin u_rx = 1'b1; u_ry = 1'b1; u_w1 = 1'b1; u_ws = X_B; u_fn = FN_XY; end
      U_XAVU: begin u_rx = 1'b1; u_ry = 1'b1; u_ys = X_V; u_w1 = 1'b1; u_ws = X_U; u_fn = FN_XY; u_nx = U_CBA; end
      U_CBA:  begin u_rx = 1'b1; u_xs = X_B; u_w1 = 1'b1; u_fn = FN_X; u_nx = U_GFB; end
      U_GFB:  begin u_w1 = 1'b1; u_ws = X_B; u_fn = FN_GF; u_nx = U_ZV; end
      U_ZV:   begin u_w1 = 1'b1; u_ws = X_V; end
      U_CMP:  begin u_rx = 1'b1; u_ry = 1'b1; u_dn = 1'b1; u_sc = SC_CMP; end
      U_SHRA: begin u_rx = 1'b1; u_w1 = 1'b1; u_fn = FN_SHR; u_dn = 1'b1; u_nx = U_HU; end
      U_HU:   begin u_pr = PR_HALF; u_ps = X_U; u_pk = 3'd0; u_rx = 1'b1; u_xs = X_U; u_w1 = 1'b1;
                    u_ws = X_U; u_fn = FN_HALF; u_dn = 1'b1; end
      U_SWAB: begin u_rx = 1'b1; u_ry = 1'b1; u_w1 = 1'b1; u_w2 = 1'b1; u_fn = FN_Y; u_nx = U_SWUV; end
      U_SWUV: begin u_rx = 1'b1; u_xs = X_U; u_ry = 1'b1; u_ys = X_V; u_w1 = 1'b1; u_ws = X_U; u_w2 = 1'b1;
                    u_fn = FN_Y; end
      U_XABA: begin u_rx = 1'b1; u_ry = 1'b1; u_w1 = 1'b1; u_fn = FN_XY; u_nx = U_XUVU; end
      U_XUVU: begin u_rx = 1'b1; u_xs = X_U; u_ry = 1'b1; u_ys = X_V; u_w1 = 1'b1; u_ws = X_U; u_fn = FN_XY; end
      U_NZU:  begin u_rx = 1'b1; u_xs = X_U; u_sc = SC_NZ; end
      U_NZA:  begin u_rx = 1'b1; u_sc = SC_NZ; end
      U_TB0:  begin u_rx = 1'b1; u_xs = X_B; u_dn = 1'b1; u_sc = SC_TOP; u_nx = U_DBV; end
      U_TB2:  begin u_rx = 1'b1; u_xs = X_B; u_dn = 1'b1; u_sc = SC_TOP; u_nx = U_DBU; end
      U_TU:   begin u_rx = 1'b1; u_xs = X_U; u_dn = 1'b1; u_sc = SC_TOP; u_nx = U_DUV; end
      U_GFU:  begin u_w1 = 1'b1; u_ws = X_U; u_fn = FN_GF; u_nx = U_TB2; end
      // the division: q from v's bit 31 (byte 3 bit 7) or u's bit 32 (byte 4 bit 0)
      U_DBV:  begin u_pr = PR_DIV; u_ps = X_V; u_pk = 3'd3; u_rx = 1'b1; u_ry = 1'b1; u_w1 = 1'b1;
                    u_fn = FN_DIV; u_nx = U_SV1; u_ck = 1'b1; end
      U_SV1:  begin u_rx = 1'b1; u_xs = X_V; u_w1 = 1'b1; u_ws = X_V; u_fn = FN_SHL; u_lp = LP_DIVJ; end
      U_DBU:  begin u_pr = PR_DIV; u_ps = X_U; u_pk = 3'd4; u_rx = 1'b1; u_ry = 1'b1; u_w1 = 1'b1;
                    u_fn = FN_DIV; u_nx = U_SU; u_ck = 1'b1; end
      U_SU:   begin u_rx = 1'b1; u_xs = X_U; u_w1 = 1'b1; u_ws = X_U; u_fn = FN_SHL; u_lp = LP_DIVJ; end
      U_DUV:  begin u_pr = PR_DIV; u_ps = X_V; u_pk = 3'd3; u_rx = 1'b1; u_ry = 1'b1; u_ys = X_U; u_w1 = 1'b1;
                    u_fn = FN_DIV; u_nx = U_SV2; u_ck = 1'b1; end
      U_SV2:  begin u_rx = 1'b1; u_xs = X_V; u_w1 = 1'b1; u_ws = X_V; u_fn = FN_SHL; u_lp = LP_DIVJ; end
      // the register: the top byte first (its top bit), then the pass
      U_LF8:  begin u_pr = PR_LF; u_rx = 1'b1; u_w1 = 1'b1; u_fn = FN_LF; u_lp = LP_BIT; end
      U_LFJ:  begin u_pr = PR_LF; u_rx = 1'b1; u_w1 = 1'b1; u_fn = FN_LF; u_lp = LP_BITJ; end
      U_LFX:  begin u_pr = PR_LF; u_rx = 1'b1; u_w1 = 1'b1; u_fn = FN_LF; u_lp = LP_BIT; end
      // ---- piece 1: fl = (fb p16) >> 4, 13 shift-adds of the product, fb's bit read first ----
      U_ZP30: begin u_w1 = 1'b1; u_ws = X_P30; u_k1 = 3'd3; end
      U_MUL:  begin u_pr = PR_FB; u_ps = X_FB; u_rx = 1'b1; u_xs = X_P30; u_yr = R_P16; u_w1 = 1'b1;
                    u_ws = X_P30; u_fn = FN_MUL; u_k1 = 3'd3; u_lp = LP_MUL; end
      U_FLX:  begin u_pr = PR_LAG; u_ps = X_P30; u_pk = 3'd0; u_xr = R_ZERO; u_ry = 1'b1; u_ys = X_P30;
                    u_yl = 2'd2; u_w1 = 1'b1; u_ws = X_FL; u_fn = FN_ADD; u_k1 = 3'd3; u_nx = U_ZTOT; end
      U_ONFL: begin u_w1 = 1'b1; u_ws = X_FL; u_fn = FN_ONES; u_k1 = 3'd3; u_nx = U_ZTOT; end
      U_ZTOT: begin u_w1 = 1'b1; u_ws = X_TOT; u_k1 = 3'd3; u_nx = U_ZCL; end
      U_ZCL:  begin u_w1 = 1'b1; u_ws = X_CL; u_k1 = 3'd1; end
      // the pre-pass: tot += the interval; clen < the interval (the longest so far)
      U_ATOT: begin u_rx = 1'b1; u_xs = X_TOT; u_yr = R_XIV; u_w1 = 1'b1; u_ws = X_TOT; u_fn = FN_ADD;
                    u_k1 = 3'd3; u_nx = U_CCL; end
      U_CCL:  begin u_rx = 1'b1; u_xs = X_CL; u_yr = R_XIV; u_fn = FN_SUB; u_k1 = 3'd1; end
      U_PCL:  begin u_xr = R_XIV; u_yr = R_ZERO; u_w1 = 1'b1; u_ws = X_CL; u_fn = FN_ADD; u_k1 = 3'd1; end
      U_ZX:   begin u_w1 = 1'b1; u_ws = X_X; u_k1 = 3'd3; u_nx = U_ZE; end
      U_ZE:   begin u_w1 = 1'b1; u_ws = X_E; u_k1 = 3'd3; end
      // the decode: compares (their borrow), steps, the byte's sampling
      U_CXT:  begin u_rx = 1'b1; u_xs = X_X; u_ry = 1'b1; u_ys = X_TOT; u_fn = FN_SUB; u_k1 = 3'd3; end
      U_CXE:  begin u_rx = 1'b1; u_xs = X_X; u_ry = 1'b1; u_ys = X_E; u_fn = FN_SUB; u_k1 = 3'd3; end
      U_AE:   begin u_rx = 1'b1; u_xs = X_E; u_yr = R_XIV; u_w1 = 1'b1; u_ws = X_E; u_fn = FN_ADD;
                    u_k1 = 3'd3; u_nx = U_PCL; end
      U_STP:  begin u_rx = 1'b1; u_xs = X_X; u_yr = R_P16S6; u_w1 = 1'b1; u_ws = X_X; u_fn = FN_ADD; u_k1 = 3'd3; end
      U_FND:  begin u_rx = 1'b1; u_xs = X_E; u_ry = 1'b1; u_ys = X_CL; u_w1 = 1'b1; u_ws = X_X; u_fn = FN_SUB;
                    u_k1 = 3'd3; end
      U_CQX:  begin u_rx = 1'b1; u_xs = X_LQ; u_ry = 1'b1; u_ys = X_X; u_fn = FN_SUB; u_k1 = 3'd3; end
      U_SA0:  begin u_xr = R_P16; u_yr = R_P16X2; u_w1 = 1'b1; u_ws = X_SA; u_fn = FN_ADD; u_k1 = 3'd3; end
      U_MID:  begin u_pr = PR_LAG; u_ps = X_SA; u_pk = 3'd0; u_rx = 1'b1; u_xs = X_X; u_ry = 1'b1; u_ys = X_SA;
                    u_yl = 2'd1; u_w1 = 1'b1; u_ws = X_LQ; u_fn = FN_ADD; u_k1 = 3'd3; end
      U_CQE:  begin u_rx = 1'b1; u_xs = X_LQ; u_ry = 1'b1; u_ys = X_E; u_fn = FN_SUB; u_k1 = 3'd3; end
      U_SAI:  begin u_rx = 1'b1; u_xs = X_SA; u_yr = R_P16X2; u_w1 = 1'b1; u_ws = X_SA; u_fn = FN_ADD; u_k1 = 3'd3; end
      U_XE:   begin u_rx = 1'b1; u_xs = X_X; u_ry = 1'b1; u_ys = X_FL; u_w1 = 1'b1; u_ws = X_X; u_fn = FN_ADD;
                    u_k1 = 3'd3; u_ov = 1'b1; end
      U_ONX:  begin u_w1 = 1'b1; u_ws = X_X; u_fn = FN_ONES; u_k1 = 3'd3; end
      U_LQ1:  begin u_rx = 1'b1; u_xs = X_X; u_yr = R_P16; u_w1 = 1'b1; u_ws = X_LQ; u_fn = FN_ADD; u_k1 = 3'd3; end
      U_LQ2:  begin u_rx = 1'b1; u_xs = X_LQ; u_yr = R_P16S2; u_w1 = 1'b1; u_ws = X_LQ; u_fn = FN_ADD; u_k1 = 3'd3; end
      default: ;
    endcase
  end
  // the byte datapath: g's byte k (g has no byte 4), gf = g with its top bit at w
  wire [31:0] p_g   = `P_G;
  wire [7:0]  g_k   = (bx_k == 3'd0) ? p_g[7:0] : (bx_k == 3'd1) ? p_g[15:8] :
                      (bx_k == 3'd2) ? p_g[23:16] : (bx_k == 3'd3) ? p_g[31:24] : 8'd0;
  wire [7:0]  gf_k  = g_k | {7'd0, ({5'd0, bx_k} == p_nb)};
  wire [7:0]  k_lf  = ((bx_op == U_LFX) && `P_YF) ? {7'd0, (bx_k == 3'd0)} : g_k;
  // a register operand's byte k
  function [7:0] bx_rop(input [2:0] c, input [2:0] k);
    reg [31:0] v;
    begin
      case (c)
        R_XIV:   v = {16'd0, x_iv};
        R_P16:   v = {13'd0, p16};
        R_P16X2: v = {12'd0, p16, 1'b0};
        R_P16S6: v = {19'd0, p16[18:6]};
        R_P16S2: v = {15'd0, p16[18:2]};
        default: v = 32'd0;
      endcase
      bx_rop = (k == 3'd4) ? 8'd0 : v[{k[1:0], 3'b000} +: 8];
    end
  endfunction
  // y: the byte on rdata, or a lagged field's (a byte AHEAD read; 0 past its top), or a register
  // (y is 0 past its field: a lagged operand's top byte, clen's bytes 2.. -- no read)
  wire        bx_yz  = ((u_yl != 2'd0) && (bx_k == u_k1)) || ((u_ys == X_CL) && bx_k[2:1] != 2'b00);
  wire [7:0]  bx_yr  = bx_yz ? 8'd0 : rdata;
  wire [7:0]  bx_xv  = u_rx ? bx_x : bx_rop(u_xr, bx_k);
  wire [7:0]  bx_yv  = !u_ry ? bx_rop(u_yr, bx_k) :
                       (u_yl == 2'd1) ? {bx_yr[4:0], bx_yp[7:5]} :
                       (u_yl == 2'd2) ? {bx_yr[3:0], bx_yp[7:4]} : bx_yr;
  wire [7:0]  bx_hx  = bx_xv ^ (bx_bl ? gf_k : 8'd0);      // HALF: u ^ (u0 ? gf : 0)
  wire [8:0]  bx_sum = {1'b0, bx_xv} + {1'b0, (u_fn == FN_SUB) ? ~bx_yv : bx_yv} + {8'd0, bx_cy};
  // MUL: {x, shift carry} + (fb's bit ? p16 : 0); byte 3 holds bits 24..29, so its
  // shift leaves old bit 29 out (it is the overflow) and bit 6 of the sum is a carry into bit 30
  wire [7:0]  bx_ms  = (bx_k == 3'd3) ? {2'b00, bx_xv[4:0], bx_cs} : {bx_xv[6:0], bx_cs};
  wire [8:0]  bx_mul = {1'b0, bx_ms} + {1'b0, bx_bl ? bx_yv : 8'd0} + {8'd0, bx_cy};
  reg  [7:0]  bx_r;
  reg         bx_co;
  always @(*) begin
    bx_co = bx_xv[7];
    case (u_fn)
      FN_ONE:  bx_r = {7'd0, (bx_k == 3'd0)};
      FN_GF:   bx_r = gf_k;
      FN_X:    bx_r = bx_xv;
      FN_Y:    bx_r = bx_yv;
      FN_XY:   bx_r = bx_xv ^ bx_yv;
      FN_LF:   bx_r = (({5'd0, bx_k} < p_nb) ? {bx_xv[6:0], bx_cy} : 8'd0) ^ (bx_bl ? k_lf : 8'd0);
      FN_DIV:  bx_r = {bx_xv[6:0], bx_cy} ^ (bx_bl ? bx_yv : 8'd0);
      FN_SHL:  bx_r = {bx_xv[6:0], bx_cy};
      FN_SHR:  begin bx_r = {bx_cy, bx_xv[7:1]}; bx_co = bx_xv[0]; end
      FN_HALF: begin bx_r = {bx_cy, bx_hx[7:1]}; bx_co = bx_hx[0]; end
      FN_ADD, FN_SUB: begin bx_r = bx_sum[7:0]; bx_co = bx_sum[8]; end
      FN_MUL:  begin bx_r = bx_mul[7:0]; bx_co = bx_mul[8]; end
      FN_ONES: bx_r = 8'hFF;
      default: bx_r = 8'd0;
    endcase
  end
  // a write keeps its field's width
  function [7:0] bx_m(input [3:0] f, input [2:0] k, input [7:0] v);
    case (f)
      X_A, X_B, X_U: bx_m = (k == 3'd4) ? {7'd0, v[0]} : v;
      X_V:           bx_m = (k == 3'd4) ? 8'd0 : v;
      X_SA:          bx_m = (k == 3'd3) ? 8'd0 : (k == 3'd2) ? {1'b0, v[6:0]} : v;
      X_P30:         bx_m = (k == 3'd3) ? {2'b00, v[5:0]} : v;
      X_FB, X_CL:    bx_m = v;
      default:       bx_m = (k == 3'd3) ? {7'd0, v[0]} : v;   // x, lq, e, tot, fl: 25 bits
    endcase
  endfunction
  wire [7:0]  bx_wd  = bx_m(u_ws, bx_k, bx_r);
  wire [7:0]  bx_wd2 = bx_m(u_ys, bx_k, bx_x);             // a swap's second write
  wire [5:0]  bx_t1  = bx_t - 6'd1;                       // r's bit top(d) = a's bit top(d) - 1
  // fb's bit wb: bits 7..0 in byte 0, bit 8 in byte 1, bits 12..9 in byte 2
  wire [2:0]  fb_k   = (wb < 4'd8) ? 3'd0 : (wb == 4'd8) ? 3'd1 : 3'd2;
  wire [2:0]  fb_b   = (wb < 4'd8) ? wb[2:0] : (wb == 4'd8) ? 3'd0 : wb[2:0] - 3'd1;   // 9..12 -> 0..3
  // the read in flight (raddr while t3 = B_RW); P_W2A reads the record's init (b), then xorout (a)
  wire [3:0]  bx_rs  = (bx_ph == PH_P1) ? u_ps : (bx_ph == PH_P2) ? X_A : (bx_ph == PH_X) ? u_xs : u_ys;
  wire [2:0]  bx_rk  = (bx_ph == PH_P1) ? ((u_pr == PR_FB) ? fb_k : u_pk) : (bx_ph == PH_P2) ? bx_t1[5:3] :
                       ((bx_ph == PH_Y) && (u_yl != 2'd0)) ? bx_k + 3'd1 : bx_k;
  wire [AW-1:0] bx_ra = {2'b01, bx_rs, bx_rk};
  wire [AW-1:0] w2_ra = {2'b01, 1'b0, 2'b00, ~cls[2], 1'b0, cls[1:0]};   // P_J = 0..7: b's byte J, a's byte J - 4
  // the store read address: the engine's, the record's init / xorout, piece 2-3's G_RA, else stage 2's record
  assign      raddr = (t3 == B_RW) ? bx_ra : (t3 == P_W2A) ? w2_ra : (t3 >= G_INI) ? `G_RA : 9'd40 + {3'd0, w, 3'b000} + {5'd0, w, 1'b0} + {5'd0, wb};
  assign      rhi    = (t3 == B_RW) || (t3 == P_W2A);
  // M_BX_K4, the must-fire (s12-7): an upward pass stops a byte short (its top byte never written)
`ifdef M_BX_K4
  wire        bx_last = u_dn ? (bx_k == 3'd0) : (bx_k == u_k1 - 3'd1);
`else
  wire        bx_last = u_dn ? (bx_k == 3'd0) : (bx_k == u_k1);
`endif
  // MESSAGE POINTERS as 10 bits (Wilson 11-06, found by the reason code):
  // messages that fill the store end at 512, which a 9-bit pointer holds as 0
  // -- the end then read as an empty store (the capacity rule saw a free one)
  // and a scan's next header wrapped to address 0 and ran on. A message
  // pointer is never otherwise 0 (they start at 128), so 0 IS 512.
  function [9:0] e10(input [8:0] v);
    e10 = {(v == 9'd0), v};
  endfunction
  wire [9:0]  s3_end = e10(`S3_WP);
  // THE ALU: a + b or a - b (+ a carry in); on a subtract, al_lt = (a < b)
  reg  [25:0] al_a, al_b;
  reg         al_sub, al_ci;
  wire [26:0] al_c  = {1'b0, al_a} + {1'b0, al_sub ? ~al_b : al_b} + {26'd0, al_sub | al_ci};
  // THE ALU'S REGISTER (Wilson 11-07, the slow corner): a step that reads the ALU takes two cycles -- the
  // first (a_ph 0) only registers al_c, the second runs the step on the registered al. The carry chain
  // ends at a flop instead of running on through the step's muxes into acc / dv_q in the same cycle.
  // The operands stay put across the pair (nothing in stage 3 writes in the first cycle).
  reg  [26:0] al;                   // the ALU result, a cycle late
  reg         al_lt;                // on a subtract, (a < b), a cycle late
  reg         a_ph;                 // 1: this step's result is in al
  always @(*) begin
    al_sub = 1'b0; al_ci = 1'b0; al_a = 26'd0; al_b = 26'd0;
    case (t3)
      // piece 2: addresses, scans and degrees (a + b + 1 steps over a [len] header)
      G_HDR:   begin al_a = {16'd0, e10(`G_HP)}; al_b = {16'd0, s3_end}; al_sub = 1'b1; end
      G_CS:    begin al_a = {16'd0, e10(`G_Q)};  al_b = {16'd0, s3_end}; al_sub = 1'b1; end
      G_CS1:   begin al_a = {17'd0, `G_Q};  al_b = {18'd0, `G_GRD}; al_ci = 1'b1; end
      G_CAP:   begin al_a = {16'd0, s3_end}; al_b = {17'd0, `G_LEN, 1'b0}; end
      G_CAP1:  begin al_a = {17'd0, `S3_WP}; al_b = {18'd0, `G_LEN}; end
      G_GRP:   begin al_a = {17'd0, `G_HP}; al_b = {18'd0, `G_LEN}; al_ci = 1'b1; end
      G_MS:    begin al_a = {16'd0, e10(`G_A)};  al_b = {16'd0, s3_end}; al_sub = 1'b1; end
      G_MS1:   begin al_a = {17'd0, `G_A};  al_b = {18'd0, `G_GRD}; al_ci = 1'b1; end
      G_D1:    begin al_a = {17'd0, `G_A};  al_b = {18'd0, `G_J}; al_ci = 1'b1; end
      G_D2:    begin al_a = {17'd0, `G_HP}; al_b = {18'd0, `G_J}; al_ci = 1'b1; end
      G_D3, G_X1, G_X3, G_SH4:
               begin al_a = {17'd0, g_xb};  al_b = {18'd0, `G_J}; end
      G_X2, G_CW:
               begin al_a = {17'd0, g_yb};  al_b = {18'd0, `G_J}; end
      G_NXM:   begin al_a = {17'd0, `G_A};  al_b = {18'd0, `G_LEN}; al_ci = 1'b1; end
      G_GNX:   begin al_a = {17'd0, `G_HP}; al_b = {18'd0, `G_LEN}; al_ci = 1'b1; end
      G_ST:    begin al_a = {15'd0, `G_DX}; al_b = {15'd0, `G_DY}; al_sub = 1'b1; end
      G_SH0:   begin al_a = {18'd0, `G_LEN}; al_b = ~{18'd0, acc_s3[52:45]}; end   // L - q - 1
      G_SH1, G_SH3B:
               begin al_a = {17'd0, g_xb};  al_b = {16'd0, `G_S}; end
      G_SHE:   begin al_a = {15'd0, `G_DX}; al_b = {15'd0, `G_TZ}; al_sub = 1'b1; end
      // piece 3: the evidence scan (q < end; q + len + 1)
      P_E1, P_G1:
               begin al_a = {16'd0, e10(`P_Q)};  al_b = {16'd0, s3_end}; al_sub = 1'b1; end
      P_E2, P_G2:
               begin al_a = {17'd0, `P_Q};  al_b = {18'd0, `G_GRD}; al_ci = 1'b1; end
      default: ;
    endcase
  end
  // the pass that consumes a divided interval
  wire div_ip  = (st == S_BANK) || (st == S_RIVAL) || (st == S_RB);   // I / P
  wire div_i16 = (st == S_REF2) || (st == S_ST2) || (st == S_ASYNC) || (st == S_SPAN) || (st == S_PHASE);  // 16 I / P_hat
  // ⛔ ONLY ITS OWN WALKS: stage 0's decoder walks for stage 0 first, and an
  // interval taken then would raise `hold` and freeze a decoder that must not
  // miss stage 0's one-cycle walk_go (measured: stage 0 hung in P_WAIT)
  wire mine = (st == S_PRE) || (st == S_BANK) || (st == S_RIVAL) || (st == S_RB) ||
              (st == S_REF2) || (st == S_ST2) || (st == S_ASYNC) || (st == S_SPAN) || (st == S_PHASE) ||
              pw_walk || t3_walk;
  // !walk_go: the cycle a new walk is issued still sees the last walk's `wend`
  wire pass_end = wend && !x_v && !dv_busy && !walk_go;
  // the stage 3 steps that read al / al_lt: each takes the pair
  wire s3_alu = (t3 == G_HDR) || (t3 == G_CS) || (t3 == G_CS1) || (t3 == G_CAP) ||
                (t3 == G_CAP1) || (t3 == G_GRP) || (t3 == G_MS) || (t3 == G_MS1) || (t3 == G_D1) ||
                (t3 == G_D2) || (t3 == G_D3) || (t3 == G_NXM) || (t3 == G_ST) || (t3 == G_X1) ||
                (t3 == G_X2) || (t3 == G_X3) || (t3 == G_SH0) || (t3 == G_SH1) || (t3 == G_SH3B) ||
                (t3 == G_SH4) || (t3 == G_SHE) || (t3 == G_CW) || (t3 == G_GNX) || (t3 == P_E1) ||
                (t3 == P_E2) || (t3 == P_G1) || (t3 == P_G2);

  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      dv_q <= 29'd0; dv_r <= 24'd0; dv_d <= 23'd0; dv_n <= 5'd0; dv_busy <= 1'b0;
      s3_q <= 29'd0; s3_r <= 24'd0; s3_d <= 23'd0;
      st <= S_IDLE; w <= 3'd0; p <= P_FIRST; walk_go <= 1'b0; hold <= 1'b0; done <= 1'b0;
      we <= 1'b0; waddr <= {AW{1'b0}}; whi <= 1'b0; wdata <= 8'h00;
      has_prev <= 1'b0; last_l <= 1'b0; wend <= 1'b0;
      x_v <= 1'b0; x_lvl <= 1'b0; x_ph <= 2'd0;
      n <= 9'd0; n1 <= 9'd0; idle_lvl <= 1'b0;
      bp <= 15'd0; bh <= 9'd0; bq <= 1'b0; rival <= 1'b0; s1ok <= 1'b0; p16 <= 19'd0;
      acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0; f_clock <= 1'b0; f_manch <= 1'b0; f_nrzi <= 1'b0; f_irreg <= 1'b0; f_atry <= 1'b0;
      f_body <= 1'b0; a_idle <= 1'b0; L <= 4'd7; a_L <= 4'd0;
      pw_try <= 1'b0; pw_rec <= 1'b0; pw_l <= 1'b0; pw_2nd <= 1'b0; pw_bok <= 1'b0; pw_v1 <= 1'b0; pw_v2 <= 1'b0;
      cls <= C_NONE; why <= 3'd0; cond <= 1'b0; wh <= 1'b0; f_span <= 1'b0; wb <= 4'd0;
      t3 <= T_RD; re <= 1'b0; s3_found <= 1'b0; s3_fbs <= 1'b0; s3_nmsg <= 8'd0;
      s3_why <= 4'd0; g_try <= 1'b0; g_skip <= 1'b0;
      al <= 27'd0; al_lt <= 1'b0; a_ph <= 1'b0;
      bx_op <= 6'd0; bx_ret <= 8'd0; bx_k <= 3'd0; bx_ph <= PH_P1; bx_x <= 8'd0; bx_yp <= 8'd0;
      bx_cy <= 1'b0; bx_cs <= 1'b0; bx_bl <= 1'b0; bx_nz <= 1'b0; bx_dec <= 1'b0; bx_tf <= 1'b0; bx_t <= 6'd0;
      bx_hr <= 1'b0; s3_wk <= 1'b0; s3_open <= 1'b0; s3_mbyte <= 1'b0;
    end else if (!run) begin
      st <= S_IDLE; walk_go <= 1'b0; hold <= 1'b0; we <= 1'b0; whi <= 1'b0; done <= 1'b0; dv_busy <= 1'b0;
      x_v <= 1'b0; wend <= 1'b0; re <= 1'b0; a_ph <= 1'b0; bx_hr <= 1'b0; s3_wk <= 1'b0;
    end else begin
      walk_go <= 1'b0; we <= 1'b0; whi <= 1'b0; re <= 1'b0;
      // ---- the divider ----
      if (dv_busy) begin
        if (dv_n == 5'd0) dv_busy <= 1'b0;          // the tail: err / m_r / hit / m16 register this cycle
        else begin
          if (!dv_try[23]) begin dv_r <= dv_try; dv_q <= {dv_q[27:0], 1'b1}; end
          else begin dv_r <= {dv_r[22:0], dv_q[28]}; dv_q <= {dv_q[27:0], 1'b0}; end
          dv_n <= dv_n - 5'd1;
        end
      end
      // ---- the walk: this wire's next interval (golden wire_ivs) ----
      if (walk_go) begin has_prev <= 1'b0; wend <= 1'b0; end
      if (wdone_p1 && mine) wend <= 1'b1;
      if (p1_v && p1_rm[w] && mine) begin
        if (has_prev) begin
          x_v <= 1'b1; x_ph <= 2'd0; hold <= 1'b1;
          x_lvl <= last_l;
        end
        last_l <= p1_lv[w]; has_prev <= 1'b1;
      end
      // ---- one interval, by pass (stage 3 takes its own: S_S3 below) ----
      if (x_v && st != S_S3) begin
        if (st == S_PRE) begin
          if (x_iv != OVF) begin
            n <= n + 9'd1;
            if (x_lvl) n1 <= n1 + 9'd1;
            if (x_iv > acc_bk[15:0]) begin acc_bk[15:0] <= x_iv; idle_lvl <= x_lvl; end   // IVMAX
          end
          x_v <= 1'b0; hold <= 1'b0;
        end else if (x_ph == 2'd0) begin
          if (pw_walk && (x_iv == OVF || st == S_PW0 || pw_oth || (st == S_PW1 && !pw_bok))) begin
            // the width passes' undivided intervals: OVF ends a T; PW0's ranges; PW1's counts
            if (x_iv == OVF) begin if (st != S_PW2) `PW_XP <= 16'hFFFF; end           // V21-9: PW2 holds B2 there
            else if (x_lvl == pw_l) begin
              `PW_XP <= x_iv;
              if (st == S_PW0) begin
                if (x_iv < pw_a) `PW_A <= x_iv;
                if (x_iv > pw_xm) `PW_XM <= x_iv;
              end
            end else begin
              if (st != S_PW2) `PW_XP <= 16'hFFFF;
              if (st == S_PW0) begin
                if (x_iv < pw_om) `PW_OM <= x_iv;
                if (`PW_XP != 16'hFFFF && pw_t < pw_tm) `PW_TM <= pw_t;
              end else if (st == S_PW1) begin
                if ({1'b0, x_iv} <= pw_othr) `PW_NO <= `PW_NO + 9'd1;
                if (`PW_XP != 16'hFFFF && {1'b0, pw_t} <= pw_tthr) `PW_NT <= `PW_NT + 9'd1;
              end
            end
            x_v <= 1'b0; hold <= 1'b0;
          end else if (x_iv == OVF && div_ip) begin x_v <= 1'b0; hold <= 1'b0; end     // stage 1: data excludes OVF
          else if (x_iv == OVF && st == S_REF2) begin x_v <= 1'b0; hold <= 1'b0; end
          // the phase walk: golden t0 = the FIRST non-OVF interval, then nothing
          else if (st == S_PHASE && (x_iv == OVF || acc_s2[59])) begin x_v <= 1'b0; hold <= 1'b0; end
          else if (x_iv == OVF) begin                                         // stage 2: an idle run
            x_ph <= 2'd1;                                                     // no divide: m is idle
          end else begin
            x_ph <= 2'd1; dv_busy <= 1'b1; dv_n <= 5'd29; dv_r <= 24'd0;
            dv_q <= div_ip ? {13'd0, x_iv} : {9'd0, x_iv, 4'd0};
            dv_d <= div_ip ? {8'd0, p} : {4'd0, p16};
          end
        end else if (x_ph == 2'd1 && !dv_busy) begin
          // the divide is done (an OVF interval arrives here with m forced idle)
          case (st)
            S_BANK, S_RIVAL, S_RB, S_REF2: begin
              if (hit) begin
                acc_bk[26:18] <= acc_bk[26:18] + 9'd1;                              // H
                if (x_lvl != idle_lvl) acc_bk[8:0] <= acc_bk[8:0] + 9'd1;           // HA
                else acc_bk[17:9] <= acc_bk[17:9] + 9'd1;                           // HI
                acc_bk[51:27] <= acc_bk[51:27] + {9'd0, x_iv};                      // SI
                acc_bk[74:52] <= acc_bk[74:52] + m_r[22:0];                         // SM
              end
              x_v <= 1'b0; hold <= 1'b0;
            end
            S_ST2: begin
              if (x_iv == OVF || m_r > 29'd15) begin
                acc_s2[17:9] <= acc_s2[17:9] + 9'd1; acc_s2[7'd54 + {6'd0, x_lvl}] <= 1'b1;      // IDLE, ILV
              end else begin
                acc_s2[8:0] <= acc_s2[8:0] + 9'd1; acc_s2[7'd56 + {6'd0, x_lvl}] <= 1'b1;        // BODY, BLV
                if (m_r == 29'd1) acc_s2[58] <= 1'b1;
                else if (m_r == 29'd2) acc_s2[59] <= 1'b1;
                else acc_s2[60] <= 1'b1;
                if (m_r == 29'd7) acc_s2[61] <= 1'b1;
                if (m_r[3:0] > acc_s2[65:62]) acc_s2[65:62] <= m_r[3:0];
                if (x_lvl) begin acc_s2[53:45] <= acc_s2[53:45] + 9'd1; if (m_r <= 29'd1) acc_s2[35:27] <= acc_s2[35:27] + 9'd1; end
                else begin acc_s2[44:36] <= acc_s2[44:36] + 9'd1; if (m_r <= 29'd1) acc_s2[26:18] <= acc_s2[26:18] + 9'd1; end
              end
              x_v <= 1'b0; hold <= 1'b0;
            end
            S_PHASE: begin
              acc_s2[58:44] <= dv_r[18:4]; acc_s2[59] <= 1'b1;                       // (16 t0) mod P_hat, / 16
              x_v <= 1'b0; hold <= 1'b0;
            end
            S_ASYNC: begin
              acc_s2[19:15] <= (x_iv == OVF) ? 5'd16 : m16;                       // RUN
              x_ph <= 2'd2;
            end
            S_PW1, S_PW2: begin
              // a carrier interval divided by the band's p16: a member has m = 1 (V21-9: no hit term),
              // and in PW2 is above Lmax (no interval in both bands)
              // in PW2, x < b are exactly band a's members (Lmax), and a band-b member must be >= b
              if (st == S_PW2 && x_iv < `PW_B2) begin if (x_iv > `PW_LX) `PW_LX <= x_iv; end
              else if (pw_on && (m_r == 29'd1)) begin
                `PW_C <= `PW_C + 9'd1; `PW_SI <= `PW_SI + {9'd0, x_iv};
                if (st == S_PW2 && x_iv > `PW_HX) `PW_HX <= x_iv;
              end
              else if (st == S_PW1 && x_iv < `PW_B) `PW_B <= x_iv;
              if (st == S_PW1) `PW_XP <= x_iv;
              x_v <= 1'b0; hold <= 1'b0;
            end
            default: begin   // S_SPAN
              if (x_iv == OVF || m_r > 29'd15) begin
                if (acc_s2[21:9] != 13'd0) begin
                  acc_s2[43:35] <= acc_s2[43:35] + 9'd1;
                  if (acc_s2[21:9] > acc_s2[34:22]) acc_s2[34:22] <= acc_s2[21:9];
                end
                acc_s2[21:9] <= 13'd0;
              end else acc_s2[21:9] <= acc_s2[21:9] + {9'd0, m_r[3:0]};
              x_v <= 1'b0; hold <= 1'b0;
            end
          endcase
        end else if (x_ph == 2'd2) begin
          // ASYNC: one bit of the run per cycle (golden async_frame_len's bits)
          if (acc_s2[19:15] == 5'd0) begin x_v <= 1'b0; hold <= 1'b0; end
          else begin
            acc_s2[19:15] <= acc_s2[19:15] - 5'd1;                                     // RUN
            if (!acc_s2[14]) begin                                                 // !ABAD
              if (!acc_s2[13]) begin                                               // !INFR
                if (x_lvl != a_idle) begin acc_s2[13] <= 1'b1; acc_s2[12:9] <= 4'd1; end
              end else if (acc_s2[12:9] == L - 4'd1) begin
                acc_s2[13] <= 1'b0;
                if (x_lvl != a_idle) acc_s2[14] <= 1'b1;
                else acc_s2[8:0] <= acc_s2[8:0] + 9'd1;                             // FR
              end else acc_s2[12:9] <= acc_s2[12:9] + 4'd1;                            // FJ
            end
          end
        end
      end
      // ---- the passes ----
      case (st)
        S_IDLE: if (go && !done) begin w <= 3'd0; st <= S_WIRE; end
        S_WIRE: begin
          cls <= C_NONE; why <= 3'd0; cond <= 1'b0; wh <= 1'b0; f_span <= 1'b0; a_L <= 4'd0;
          bq <= 1'b0; rival <= 1'b0; s1ok <= 1'b0; bh <= 9'd0; p16 <= 19'd0; a_idle <= 1'b0;
          pw_try <= 1'b0; pw_rec <= 1'b0;
          n <= 9'd0; n1 <= 9'd0; acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0; wb <= 4'd0;
          if (!act[w]) st <= S_WR;                                             // inactive: a zero record
          else if (refused) begin cls <= C_UNK; why <= 3'd6; st <= S_WR; end
          else if (roled[w]) begin cls <= C_ROLE; st <= S_WR; end
          else begin walk_go <= 1'b1; st <= S_PRE; end
        end
        S_PRE: if (pass_end) begin
          if (n < 9'd16) begin cls <= C_UNK; why <= 3'd1; acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0; st <= S_WR; end
          else begin p <= P_FIRST; acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0; walk_go <= 1'b1; st <= S_BANK; end
        end
        S_BANK: if (pass_end) begin
          // ascending P: the last qualifier is the LARGEST qualifying period
          if (qual) begin bq <= 1'b1; bp <= p; bh <= acc_bk[26:18]; end
          acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0;
          if (p_end) begin
            if (!(bq || qual)) begin cls <= C_UNK; why <= 3'd2; st <= S_WR; end
            // `M_S12_NO_RIVAL`, the must-fire: no rival check -- a non-harmonic tie reports a period
`ifdef M_S12_NO_RIVAL
            else begin p <= bp; s1ok <= 1'b1; walk_go <= 1'b1; st <= S_RB; end
`else
            else begin p <= P_FIRST; walk_go <= 1'b1; st <= S_RIVAL; end
`endif
          end else begin p <= p_next[14:0]; walk_go <= 1'b1; end
        end
        S_RIVAL: if (pass_end) begin
          if (qual && acc_bk[26:18] + {4'd0, n[8:4]} >= bh) begin
            // _harmonic(P_best, q): k = round(hi / lo), |hi - k lo| * 8 <= hi
            dv_busy <= 1'b1; dv_n <= 5'd29; dv_r <= 24'd0;
            dv_q <= {14'd0, (p > bp) ? p : bp}; dv_d <= {8'd0, (p > bp) ? bp : p};
            st <= S_HARM;
          end else if (p_end) begin p <= bp; s1ok <= 1'b1; walk_go <= 1'b1; st <= S_RB; end
          else begin p <= p_next[14:0]; walk_go <= 1'b1; end
          acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0;
        end
        S_HARM: if (!dv_busy) begin
          if (!(m_r != 29'd0 && {err, 3'b000} <= {11'd0, rv_hi})) begin
            rival <= 1'b1; cls <= C_UNK; why <= 3'd3; st <= S_WR;               // a non-harmonic rival
          end else if (p_end) begin p <= bp; s1ok <= 1'b1; walk_go <= 1'b1; st <= S_RB; end
          else begin p <= p_next[14:0]; walk_go <= 1'b1; st <= S_RIVAL; end
        end
        S_RB: if (pass_end) begin
          // refine 1: P_hat = (16 SI + SM / 2) / SM over the best's hits (recomputed by this walk)
          dv_busy <= 1'b1; dv_n <= 5'd29; dv_r <= 24'd0;
          dv_q <= {acc_bk[51:27], 4'd0} + {7'd0, acc_bk[74:53]}; dv_d <= acc_bk[74:52];
          st <= S_REF1;
        end
        S_REF1: if (!dv_busy) begin
          p16 <= dv_q[18:0]; acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0; walk_go <= 1'b1; st <= S_REF2;
        end
        S_REF2: if (pass_end) begin
          // refine 2 over the full hit set at P_hat (M2)
          if (acc_bk[74:52] != 23'd0) begin
            dv_busy <= 1'b1; dv_n <= 5'd29; dv_r <= 24'd0;
            dv_q <= {acc_bk[51:27], 4'd0} + {7'd0, acc_bk[74:53]}; dv_d <= acc_bk[74:52];
          end
          st <= S_REF2D;
        end
        S_REF2D: if (!dv_busy) begin
`ifndef M_S12_NO_REF2
          if (acc_bk[74:52] != 23'd0) p16 <= dv_q[18:0];
`endif
          acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0; walk_go <= 1'b1; st <= S_ST2;
        end
        S_PHASE: if (pass_end) st <= S_CLASS;
        S_ST2: if (pass_end) begin
          f_body  <= (acc_s2[8:0] != 9'd0);
          f_clock <= (acc_s2[17:9] == 9'd0) && acc_s2[58] && !acc_s2[59] && !acc_s2[60] && (acc_s2[57:56] == 2'b11);
          f_manch <= acc_s2[58] && acc_s2[59] && !acc_s2[60] && (acc_s2[8:0] >= 9'd16);
          f_atry  <= (acc_s2[17:9] >= 9'd2) && (acc_s2[55:54] != 2'b11);
          f_nrzi  <= (acc_s2[17:9] == 9'd0) && (acc_s2[65:62] <= 4'd7) && acc_s2[61] && (acc_s2[8:0] >= 9'd64);
          f_irreg <= (acc_s2[44:36] != 9'd0) && (acc_s2[53:45] != 9'd0)
                     && ({acc_s2[26:18], 2'b00} >= {2'b00, acc_s2[44:36]} + {1'b0, acc_s2[44:36], 1'b0})
                     && ({acc_s2[35:27], 2'b00} >= {2'b00, acc_s2[53:45]} + {1'b0, acc_s2[53:45], 1'b0});
          a_idle  <= acc_s2[55];                                                   // the idle runs' one level
          acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0;
          st <= S_PHASE; walk_go <= 1'b1; a_L <= 4'd0; L <= 4'd7;
          // the async frame length is needed only on the NRZ_ASYNC branch
          if ((acc_s2[8:0] != 9'd0)
              && !((acc_s2[17:9] == 9'd0) && acc_s2[58] && !acc_s2[59] && !acc_s2[60] && (acc_s2[57:56] == 2'b11))
              && !(acc_s2[58] && acc_s2[59] && !acc_s2[60] && (acc_s2[8:0] >= 9'd16))
              && (acc_s2[17:9] >= 9'd2) && (acc_s2[55:54] != 2'b11)) begin
            st <= S_ASYNC; walk_go <= 1'b1;                                   // FJ, INFR, ABAD: clear (acc)
          end
        end
        S_ASYNC: if (pass_end) begin
          if (!acc_s2[14] && acc_s2[8:0] >= 9'd4) begin a_L <= L; acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0; walk_go <= 1'b1; st <= S_PHASE; end   // the SMALLEST such L
          else if (L == 4'd12) begin acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0; walk_go <= 1'b1; st <= S_SPAN; end
          else begin L <= L + 4'd1; acc_bk <= 75'd0; acc_s2 <= 66'd0; acc_s3 <= 75'd0; walk_go <= 1'b1; end
        end
        S_SPAN: if (pass_end) begin
          // the open span at the end of the walk counts too
          if (acc_s2[21:9] != 13'd0) begin
            acc_s2[43:35] <= acc_s2[43:35] + 9'd1;
            if (acc_s2[21:9] > acc_s2[34:22]) acc_s2[34:22] <= acc_s2[21:9];
          end
          acc_s2[21:9] <= 13'd0;
          walk_go <= 1'b1; st <= S_PHASE;
        end
        S_PW0: if (pass_end) begin
          acc_bk <= 75'd0; `PW_XP <= 16'hFFFF;
          if (pw_c < 9'd16) `PW_NEXT
          else begin
            pw_bok <= (pw_a < PW_BMAX);                                       // else no band divides: VAL only
            p16 <= pw_18a[18:0]; `PW_B <= 16'hFFFF;
            walk_go <= 1'b1; st <= S_PW1;
          end
        end
        S_PW1: if (pass_end) begin
          // the band's mean: mu16 = (16 SI + c / 2) / c, c < 2^9 (refine 1's divide on a count)
          if (pw_bok && `PW_C != 9'd0) begin
            dv_busy <= 1'b1; dv_n <= 5'd29; dv_r <= 24'd0;
            dv_q <= {`PW_SI, 4'd0} + {21'd0, acc_bk[8:1]}; dv_d <= {14'd0, `PW_C};
          end
          st <= S_PW1D;
        end
        S_PW1D: if (!dv_busy) begin
          pw_v1 <= (`PW_NT >= pw_78);
`ifdef M_S12_PW_NO_V2
          pw_v2 <= 1'b0;                                                        // the must-fire: no V2
`else
          pw_v2 <= (pw_co >= 9'd16) && (`PW_NO >= pw_o78);
`endif
          if (pw_bok && `PW_B < PW_BMAX && `PW_C >= pw_min) begin
            `PW_ML <= dv_q[18:0]; `PW_CL <= `PW_C; p16 <= pw_18b[18:0]; `PW_LX <= 16'd0;
            acc_bk <= 75'd0; `PW_B2 <= `PW_B; walk_go <= 1'b1; st <= S_PW2;
`ifdef M_S12_PW_NO_V2
          end else if (pw_var && (`PW_NT >= pw_78)) `PW_VAL
`else
          end else if (pw_var && ((`PW_NT >= pw_78) || ((pw_co >= 9'd16) && (`PW_NO >= pw_o78)))) `PW_VAL
`endif
          else `PW_NEXT
        end
        S_PW2: if (pass_end) begin
          if (`PW_C != 9'd0) begin
            dv_busy <= 1'b1; dv_n <= 5'd29; dv_r <= 24'd0;
            dv_q <= {`PW_SI, 4'd0} + {21'd0, acc_bk[8:1]}; dv_d <= {14'd0, `PW_C};
          end
          st <= S_PW2D;
        end
        S_PW2D: if (!dv_busy) begin
          if (`PW_C >= pw_min && pw_ok78 && pw_gl && pw_gh) begin
            p16 <= dv_q[18:0];                                                  // mu_hi16
            `PW_MS <= (pw_sum >= {1'b0, pw_c}) ? 8'd0 : (pw_miss > 9'd255) ? 8'd255 : pw_miss[7:0];   // v1-literal-ok: an 8-bit saturation clamp, not a store address
            pw_rec <= 1'b1; cls <= C_UNK; why <= 3'd0; cond <= 1'b1; wh <= 1'b0; st <= S_WR;
          end else if (pw_var && (pw_v1 || pw_v2)) `PW_VAL
          else `PW_NEXT
        end
        S_CLASS: begin
          // golden _stage2's order, then stage2's condition and the R2 guard
`ifdef M_S12_NO_BODYCHK
          if (1'b0) begin end  // the must-fire: "no non-idle runs" never reported
`else
          if (!f_body) begin cls <= C_UNK; why <= 3'd4; end
`endif
          else if (f_clock) cls <= C_CLOCK;
          else if (f_manch) begin cls <= C_MANCH; cond <= 1'b1; end
          else if (f_atry && a_L != 4'd0) begin
            cls <= C_ASYNC; cond <= 1'b1;
`ifdef M_S12_NO_SPAN
          end else if (1'b0) begin      // the must-fire: the span fallback off
`else
          end else if (f_atry && acc_s2[43:35] >= 9'd2) begin
`endif
            cls <= C_ASYNC; cond <= 1'b1; f_span <= 1'b1;
          end else if (f_nrzi) begin cls <= C_NRZI; cond <= 1'b1; end
`ifdef M_S12_NO_IRREG
          else if (1'b0) begin end      // the must-fire: the stretched-clock refusal off
`else
          else if (f_irreg) begin cls <= C_UNK; why <= 3'd5; end
`endif
          else cls <= C_LEVEL;
          st <= S_WR;
        end
        S_WR: begin
          // the width class first (v2.1): an UNKNOWN 2..5 / LEVEL_CODE record is held while PW0.. run
          if (pw_on && wb == 4'd0 && !pw_try && pw_elig) begin
            pw_try <= 1'b1; pw_2nd <= 1'b0; pw_l <= ~idle_lvl;
            acc_s3 <= 75'd0; `PW_SV <= p16;
            `PW_IN0
            walk_go <= 1'b1; st <= S_PW0;
          end else
          // the R2 guard (golden stage2, guard=True), applied as the record is written
`ifdef M_S12_NO_R2
          if (1'b0) begin      // the must-fire: the R2 guard off (a clock on another pin is ignored)
`else
          if (wb == 4'd0 && r2_hit && (cls == C_MANCH || cls == C_ASYNC)) begin
`endif
            wh <= (cls == C_ASYNC); cls <= C_UNK; why <= 3'd7; cond <= 1'b0;
          end else begin
            we <= 1'b1;
            waddr <= 9'd40 + {3'd0, w, 3'b000} + {5'd0, w, 1'b0} + {5'd0, wb};
            case (wb)
              4'd0: wdata <= {cls, why, cond, wh};
              // the width record (v2.1): BIN {L} mu_lo16 mu_hi16 {mu_lo[18:16], mu_hi[18:16]} misses;
              // VAL {L, V2, Tmin[16]} Wmin Wmax Tmin. p16 (b1[6:4], b2, b3) = 0: an old emitter says less
              4'd1: wdata <= !pw_r ? {(cls == C_ASYNC) ? a_idle : 1'b0, p16[18:16], fb[12:9]}
                           : wh ? {pw_l, 3'd0, ~pw_v1, 1'b0, pw_tm[16], 1'b0} : {pw_l, 7'd0};
              4'd2: wdata <= pw_r ? 8'd0 : p16[15:8];
              4'd3: wdata <= pw_r ? 8'd0 : p16[7:0];
              4'd4: wdata <= !pw_r ? {fb[8], acc_s2[58:52]} : wh ? pw_a[15:8] : pw_ml[15:8];      // PH
              4'd5: wdata <= !pw_r ? acc_s2[51:44] : wh ? pw_a[7:0] : pw_ml[7:0];
              4'd6: wdata <= !pw_r ? (s1ok ? sc8 : 8'd0) : wh ? pw_xm[15:8] : p16[15:8];
              4'd7: wdata <= !pw_r ? n8 : wh ? pw_xm[7:0] : p16[7:0];
              4'd8: wdata <= !pw_r ? frames : wh ? pw_tm[15:8] : {pw_ml[18:16], p16[18:16], 2'b00};
              default: wdata <= !pw_r ? fb[7:0] : wh ? pw_tm[7:0] : `PW_MS;
            endcase
            wb <= wb + 4'd1;
            if (wb == 4'd9) st <= S_NEXT;
            if (pw_on && wb == 4'd9 && pw_try) acc_s3 <= 75'd0;                  // stage 3's scratch, as it would be
          end
        end
        // stage 3 follows wire 7's record (Wilson 11-05): `done` is stages 1-3
        S_NEXT: if (w == 3'd7) begin
                  w <= 3'd0; wb <= 4'd0; st <= S_S3; `T3((T_RD));
                  s3_q <= dv_q; s3_r <= dv_r; s3_d <= dv_d;   // b2-i: stage 3 starts from the divider's values
                  s3_found <= 1'b0; s3_fbs <= 1'b0; s3_nmsg <= 8'd0;
                  s3_why <= 4'd0; g_try <= 1'b0; g_skip <= 1'b0;
                end else begin w <= w + 3'd1; st <= S_WIRE; end
        S_S3: if (s3_alu && !a_ph) begin
          al <= al_c; al_lt <= al_sub & ~al_c[26]; a_ph <= 1'b1;
        end else begin
          a_ph <= 1'b0;
          case (t3)
            // ---- stage 2's record of the first NRZ_ASYNC wire (40 + 10w + wb) ----
            T_RD: begin re <= 1'b1; `T3((T_RW)); end
            T_RW: `T3((T_RV));                          // the store registers rdata
            T_RV: begin
              `T3((T_RD));
              case (wb)
                4'd0: if (rdata[7:5] == C_ASYNC) begin s3_found <= 1'b1; wb <= 4'd1; end
                      else if (w == 3'd7) `T3((T_CK));         // no UART wire: a clocked bus?
                      else w <= w + 3'd1;
                // fb (13 bits) into its slot as it is read: bits 12..9 (byte 2), 8 (byte 1), 7..0 (byte 0);
                // bx_nz: fb >= 256 (the S3_MIN_FB test needs only that and the low byte)
                4'd1: begin
                  p16[18:16] <= rdata[6:4]; bx_nz <= (rdata[3:0] != 4'd0); wb <= 4'd2;
                  we <= 1'b1; whi <= 1'b1; waddr <= {2'b01, X_FB, 3'd2}; wdata <= {4'd0, rdata[3:0]};
                end
                4'd2: begin p16[15:8] <= rdata; wb <= 4'd3; end
                4'd3: begin p16[7:0] <= rdata; wb <= 4'd4; end
                4'd4: begin
                  if (rdata[7]) bx_nz <= 1'b1; wb <= 4'd9;
                  we <= 1'b1; whi <= 1'b1; waddr <= {2'b01, X_FB, 3'd1}; wdata <= {7'd0, rdata[7]};
                end
                default: begin
                  we <= 1'b1; whi <= 1'b1; waddr <= {2'b01, X_FB, 3'd0}; wdata <= rdata;
                  if (!bx_nz && rdata < S3_MIN_FB[7:0]) begin
                    s3_fbs <= 1'b1; s3_why <= 4'd1; `T3((G_INI)); `G_K <= 8'd0;
                  end
                  else begin `S3_HLE <= 1'b0; wb <= 4'd12; `BX_CALL(U_ZP30, T_MUL) end
                end
              endcase
            end
            // ---- fl = (fb * p16) >> 4 from the product p30: 13 shift-adds (the engine's MUL loop
            //      counts wb down); >= 2^29 (or a sticky overflow) saturates fl past any total ----
            T_MUL:  `BX_CALL(U_MUL, T_MULE)
            T_MULE: if (`S3_HLE | bx_nz) `BX_CALL(U_ONFL, T_MULF)         // then tot = 0, clen = 0
                    else `BX_CALL(U_FLX, T_MULF)
            T_MULF: begin `S3_IDLE <= 1'b0; walk_go <= 1'b1; s3_wk <= 1'b1; `T3((T_PRE)); end
            // ---- the pre-pass: total, and the level of the FIRST longest interval ----
            T_PRE: if (x_v) `BX_CALLH(U_ATOT, T_PRE1)                     // tot += iv; clen < iv
                   else if (pass_end) begin
                     `S3_CUR <= 1'b0; `S3_HLE <= 1'b0;
                     `S3_OPEN <= 1'b0; `S3_MBYTE <= 1'b0; `S3_WP <= S3_CAP; s3_nmsg <= 8'd0;
                     `BX_CALLH(U_ZX, T_PRE0)                                // x = 0, e = 0
                   end
            T_PRE0: begin walk_go <= 1'b1; `T3((T_CHK)); end
            T_PRE1: if (bx_bl) begin `S3_IDLE <= x_lvl; `BX_CALLH(U_PCL, T_PRE1B) end   // max < interval
                    else `T3((T_PRE1B));
            T_PRE1B: begin x_v <= 1'b0; hold <= 1'b0; `T3((T_PRE)); end
            // ---- the decode (golden async_bytes): scan, locate, step / find ----
            T_CHK:  `BX_CALLH(U_CXT, T_CHK2)                               // x < total
            T_CHK2: `T3((bx_bl ? T_LOC : T_END));
            T_LOC:  `BX_CALLH(U_CXE, T_LOCW)                               // x < e
            T_LOCW: if (!`S3_CUR) begin
                      if (x_v) `T3((T_ADV)); else if (exh) `T3((T_END));
                    end else if (bx_bl | exh) `T3(((`S3_L == `S3_IDLE) ? T_STEP : T_FOUND));
                    else if (x_v) `T3((T_ADV));
            T_ADV:  `BX_CALLH(U_AE, T_ADV2)                                // e += iv; clen = iv
            T_ADV2: begin                                                  // the next interval [e, e + len)
              `S3_L <= x_lvl; `S3_CUR <= 1'b1;
              x_v <= 1'b0; hold <= 1'b0; `T3((`S3_MBYTE ? T_MLOC : T_LOC));
            end
            T_STEP:  `BX_CALLH(U_STP, T_CHK)                               // x += step
            T_FOUND: `BX_CALLH(U_FND, T_SPL)                               // s = e - len: back up to the edge
            T_SPL:   `BX_CALLH(U_CQX, T_SPL2)                              // lq < x
            T_SPL2: begin                                                  // s > le + 5 p16 / 4: a new message
              if (`S3_HLE & `S3_OPEN & bx_bl) begin
                we <= 1'b1; waddr <= `S3_LA; wdata <= `S3_MLEN; `S3_OPEN <= 1'b0;
                if (s3_nmsg != 8'hFF) s3_nmsg <= s3_nmsg + 8'd1;
              end
              `T3((T_SA0));
            end
            T_SA0:  `BX_CALLH(U_SA0, T_SA0B)                               // sa = 3 p16
            T_SA0B: begin `S3_BI <= 3'd0; `S3_MBYTE <= 1'b1; `T3((T_MID)); end
            T_MID:  `BX_CALLH(U_MID, T_MLOC)                               // mid = s + (2b + 3) p16 / 32
            T_MLOC: `BX_CALLH(U_CQE, T_MLOCW)                              // mid < e
            T_MLOCW: if (bx_bl | exh) begin `S3_BY <= {`S3_L, bh[7:1]}; `T3((T_SAI)); end
                     else if (x_v) `T3((T_ADV));
            T_SAI:  `BX_CALLH(U_SAI, T_SAI2)                               // sa += 2 p16
            T_SAI2: begin
              `S3_BI <= `S3_BI + 3'd1; `T3((T_MID));
              if (`S3_BI == 3'd7) begin
                we <= 1'b1; wdata <= `S3_BY; `T3((T_XE));
                if (`S3_OPEN) begin waddr <= `S3_WP; `S3_WP <= `S3_WP + 9'd1; `S3_MLEN <= `S3_MLEN + 8'd1; end
                else begin
                  `S3_LA <= `S3_WP; waddr <= `S3_WP + 9'd1; `S3_WP <= `S3_WP + 9'd2;
                  `S3_MLEN <= 8'd1; `S3_OPEN <= 1'b1;
                end
              end
            end
            T_XE:   `BX_CALLH(U_XE, T_XE2)                                 // x += fl (bit 25 -> bx_bl)
            T_XE2:  if (bx_bl) `BX_CALLH(U_ONX, T_XE3)                     // saturated: all ones
                    else `T3((T_XE3));
            T_XE3:  begin `S3_MBYTE <= 1'b0; `T3((T_LQ1)); end
            T_LQ1:  `BX_CALLH(U_LQ1, T_LQ2)                                // lq = x + p16
            T_LQ2:  `BX_CALLH(U_LQ2, T_LQ2B)                               // lq += p16 / 4
            T_LQ2B: begin `S3_HLE <= 1'b1; `T3((T_CHK)); end
            T_END: begin
              if (`S3_OPEN) begin
                we <= 1'b1; waddr <= `S3_LA; wdata <= `S3_MLEN; `S3_OPEN <= 1'b0;
                if (s3_nmsg != 8'hFF) s3_nmsg <= s3_nmsg + 8'd1;
              end
              x_v <= 1'b0; hold <= 1'b0; `T3((T_DRAIN));
            end
            T_DRAIN: begin x_v <= 1'b0; hold <= 1'b0; if (pass_end) begin `T3((G_INI)); `G_K <= 8'd0; s3_wk <= 1'b0; end end
            // ---- the clocked bus (Wilson 11-06): stage 0 picks it, pe_pit captures it
            //      again as messages; the solver below runs on them unchanged ----
            T_CK: if (ck_fin) begin
                    `T3((G_INI)); `G_K <= 8'd0;
                    if (ck_ok) begin s3_found <= 1'b1; w <= ck_w; `S3_WP <= ck_wp; s3_nmsg <= ck_nmsg; end
                    else s3_why <= ck_why;
                  end
            // ================= piece 2: the GCD (golden crc_poly_gcd_s3_fit) =================
            // the record 120..127: wire | 8 (0 with no NRZ_ASYNC wire), the rest 0
            G_INI: begin
              we <= 1'b1; waddr <= {6'b001111, s3_q[10:8]};
              wdata <= (s3_q[10:8] == 3'd0 && s3_found) ? {5'b00001, w} : 8'd0;
              `G_K <= `G_K + 8'd1;
              if (s3_q[10:8] == 3'd7) begin
                if (s3_found && !s3_fbs) begin `G_HP <= S3_CAP; `T3((G_HDR)); end
                else `T3((G_FIN));
              end
            end
            // ---- each message that is the FIRST of its length starts a group ----
            G_HDR:  if (!al_lt) `T3((G_FIN));                               // hp >= end
                    else begin `G_RA <= `G_HP; `G_RRET <= G_HDR1; `T3((G_RD)); end
            G_HDR1: begin
              `G_LEN <= `G_GRD; `G_Q <= S3_CAP; `G_CNT <= 8'd0; `G_NF <= 1'b0; `G_PAST <= 1'b0; `T3((G_CS));
            end
            G_CS:   if (!al_lt) `T3((G_CSE));                               // q >= end
                    else begin `G_RA <= `G_Q; `G_RRET <= G_CS1; `T3((G_RD)); end
            G_CS1: begin                                                    // count, and "first?"
              if (`G_Q == `G_HP) `G_PAST <= 1'b1;
              // the LAST message is never evidence (Wilson 11-06): its q + len + 1 is the end
`ifdef M_S3_LAST_KEEP
              if (`G_GRD == `G_LEN) begin
`else
              if (`G_GRD == `G_LEN && al[8:0] != `S3_WP) begin
`endif
                `G_CNT <= `G_CNT + 8'd1;
                if (!`G_PAST && `G_Q != `G_HP) `G_NF <= 1'b1;
              end
              `G_Q <= al[8:0]; `T3((G_CS));                                  // q + len + 1
            end
            // < 2 frames: not a group (golden); the capacity rule then decides
            // tried / skipped (the reason code), and < 4 frames (< 3
            // differences) is never a candidate
            G_CSE:  if (`G_NF || `G_CNT < 8'd2) begin `G_LSB <= 1'b1; `T3((G_GNX)); end
                    else `T3((G_CAP));
            // the capacity rule: end + 2 L <= 512
            G_CAP:  if (al[9] && al[8:0] != 9'd0) begin g_skip <= 1'b1; `G_LSB <= 1'b1; `T3((G_GNX)); end
                    else begin
                      g_try <= 1'b1;
                      if (`G_CNT < 8'd4) begin `G_LSB <= 1'b1; `T3((G_GNX)); end
                      else `T3((G_CAP1));
                    end
            G_CAP1: begin `G_BB <= al[8:0]; `G_LSB <= 1'b0; `T3((G_GRP)); end
            // ---- one group in one bit order ----
            G_GRP:  begin `G_USED <= 8'd0; `G_GV <= 1'b0; `G_A <= al[8:0]; `T3((G_MS)); end
            G_MS:   if (!al_lt) `T3((G_GEND));                              // a >= end
                    else begin `G_RA <= `G_A; `G_RRET <= G_MS1; `T3((G_RD)); end
`ifdef M_S3_LAST_KEEP
            G_MS1:  if (`G_GRD == `G_LEN) `T3((G_D0));
`else
            G_MS1:  if (`G_GRD == `G_LEN && al[8:0] != `S3_WP) `T3((G_D0));    // the last: not evidence
`endif
                    else begin `G_A <= al[8:0]; `T3((G_MS)); end
            // d = m_a ^ m_0 into x's buffer, bottom byte first: its top bit and lowest bit
            G_D0: begin
              `G_XS <= `G_GV ? ~`G_YS : 1'b0; `G_J <= `G_LEN - 8'd1; `G_K <= 8'd0; `G_NZ <= 1'b0; `T3((G_D1));
            end
            G_D1: begin `G_RA <= al[8:0]; `G_RRET <= G_D2; `T3((G_RD)); end
            G_D2: begin `G_CB <= `G_GRD; `G_RA <= al[8:0]; `G_RRET <= G_D3; `T3((G_RD)); end
            G_D3: begin
              we <= 1'b1; waddr <= al[8:0]; wdata <= g_d;
              if (g_d != 8'd0) begin
                `G_DN <= {`G_K, g_msb(g_d)};
                if (!`G_NZ) `G_TZ <= {`G_K, g_lsb(g_d)};
                `G_NZ <= 1'b1;
              end
              `T3((G_D4));
            end
            G_D4:   if (`G_J == 8'd0) `T3((G_DEND));
                    else begin `G_J <= `G_J - 8'd1; `G_K <= `G_K + 8'd1; `T3((G_D1)); end
            G_DEND: if (!`G_NZ) `T3((G_NXM));                               // d = 0: not counted
                    else begin
                      `G_USED <= `G_USED + 8'd1; `G_DX <= `G_DN;
                      if (`G_TZ != 11'd0) begin `G_SRET <= G_DSH[5:0]; `T3((G_SH0)); end
                      else `T3((G_DSH));
                    end
            G_DSH:  if (!`G_GV) begin `G_GV <= 1'b1; `G_YS <= `G_XS; `G_DY <= `G_DX; `T3((G_NXM)); end
                    else `T3((G_ST));
            G_NXM:  begin `G_A <= al[8:0]; `T3((G_MS)); end                 // a + L + 1
            // ---- the binary gcd: deg x >= deg y (a swap is two buffer bits), x ^= y ----
            G_ST: begin
              if (al_lt) begin `G_XS <= `G_YS; `G_YS <= `G_XS; `G_DX <= `G_DY; `G_DY <= `G_DX; end
              `G_J <= `G_LEN - 8'd1; `G_K <= 8'd0; `G_NZ <= 1'b0; `T3((G_X1));
            end
            G_X1: begin `G_RA <= al[8:0]; `G_RRET <= G_X2; `T3((G_RD)); end
            G_X2: begin `G_CB <= `G_GRD; `G_RA <= al[8:0]; `G_RRET <= G_X3; `T3((G_RD)); end
            G_X3: begin
              we <= 1'b1; waddr <= al[8:0]; wdata <= g_xv;
              if (g_xv != 8'd0) begin
                `G_DN <= {`G_K, g_msb(g_xv)};
                if (!`G_NZ) `G_TZ <= {`G_K, g_lsb(g_xv)};
                `G_NZ <= 1'b1;
              end
              `T3((G_X4));
            end
            G_X4:   if (`G_J == 8'd0) `T3((G_XEND));
                    else begin `G_J <= `G_J - 8'd1; `G_K <= `G_K + 8'd1; `T3((G_X1)); end
            G_XEND: if (!`G_NZ) `T3((G_NXM));                               // x = 0: gcd = y
                    else begin `G_DX <= `G_DN; `G_SRET <= G_ST[5:0]; `T3((G_SH0)); end
            // ---- x >>= tz, in place, top byte last: new[j] = ({old[j-q-1], old[j-q]} >> r) ----
            G_SH0:  begin `G_S <= al[9:0]; `G_J <= `G_LEN - 8'd1; `G_NX0 <= 1'b0; `T3((G_SH1)); end
            G_SH1:  begin `G_RA <= al[8:0]; `G_RRET <= G_SH2; `T3((G_RD)); end   // old[S]
            G_SH2:  begin `G_CB <= `G_GRD; `T3((G_SH3)); end
            G_SH3:  if (`G_S == 10'd0) begin `G_NX0 <= 1'b1; `T3((G_SH4)); end  // above the top: 0
                    else begin `G_S <= `G_S - 10'd1; `T3((G_SH3B)); end
            G_SH3B: begin `G_RA <= al[8:0]; `G_RRET <= G_SH4; `T3((G_RD)); end   // old[S - 1]
            G_SH4:  begin we <= 1'b1; waddr <= al[8:0]; wdata <= g_fn[7:0]; `G_CB <= g_nx; `T3((G_SH5)); end
            G_SH5:  if (`G_J == 8'd0) `T3((G_SHE));
                    else begin `G_J <= `G_J - 8'd1; `T3((G_SH3)); end
            G_SHE:  begin `G_DX <= al[10:0]; `T3(({2'b00, `G_SRET})); end     // deg -= tz
            // ---- the group's candidate against the record's best (the golden's order) ----
            G_GEND: if (g_cand) begin `G_RA <= 9'd120; `G_RRET <= G_C1; `T3((G_RD)); end
                    else `T3((G_GNX));
            G_C1: begin `G_BF <= acc_s3[65]; `G_BL <= acc_s3[67]; `G_RA <= 9'd122; `G_RRET <= G_C2; `T3((G_RD)); end
            G_C2: begin `G_BU <= `G_GRD; `G_RA <= 9'd123; `G_RRET <= G_C3; `T3((G_RD)); end
            G_C3:   if (g_better) begin `G_K <= 8'd0; `G_J <= `G_LEN - 8'd1; `T3((G_CW)); end
                    else `T3((G_GNX));
            // write it: 0..3 from registers (byte 3 = the group's size until G_FIN),
            // 4..7 = g's last w / 8 bytes (the low w bits: the poly without its top)
            G_CW: begin
              if (s3_q[10]) begin
                if (g_pb) begin `G_RA <= al[8:0]; `G_RRET <= G_CW1; `T3((G_RD)); end
                else begin
                  we <= 1'b1; waddr <= {6'b001111, s3_q[10:8]}; wdata <= 8'd0; `G_K <= `G_K + 8'd1;
                  if (s3_q[10:8] == 3'd7) `T3((G_GNX));
                end
              end else begin
                we <= 1'b1; waddr <= {6'b001111, s3_q[10:8]}; `G_K <= `G_K + 8'd1;
                case (s3_q[9:8])
                  2'd0:    wdata <= {1'b0, `G_LSB, 1'b0, 1'b1, 1'b1, w};
                  2'd1:    wdata <= {(`G_LEN > 8'd63) ? 6'd63 : bh[5:0], g_wc};
                  2'd2:    wdata <= `G_USED;
                  default: wdata <= `G_CNT;
                endcase
              end
            end
            G_CW1: begin
              we <= 1'b1; waddr <= {6'b001111, s3_q[10:8]}; wdata <= `G_GRD;
              `G_J <= `G_J - 8'd1; `G_K <= `G_K + 8'd1;
              `T3(((s3_q[10:8] == 3'd7) ? G_GNX : G_CW));
            end
            // the other bit order, else the next header (hp + L + 1)
            G_GNX:  if (!`G_LSB) begin `G_LSB <= 1'b1; `T3((G_GRP)); end
                    else begin `G_HP <= al[8:0]; `T3((G_HDR)); end
            G_FIN:  begin we <= 1'b1; waddr <= 9'd123; wdata <= s3_nmsg; `T3((P_R0)); end
            // ================= piece 3: init and xorout (golden io_evidence +
            // crc_init_xorout + canonical_member, the method in the header) =========
            // the GCD's result from the record: found? bit order, width, g
            P_R0:   begin `G_RA <= 9'd120; `G_RRET <= P_R1; `T3((G_RD)); end
            P_R1:   if (!acc_s3[65]) begin                                    // byte 0 bit 4: a polynomial
                      `T3((P_F));
                      if (s3_found && !s3_fbs) s3_why <= (g_skip && !g_try) ? 4'd2 : 4'd3;
                    end
                    else begin `P_LSB <= acc_s3[67]; `G_RA <= 9'd121; `G_RRET <= P_R2; `T3((G_RD)); end
            P_R2:   begin `P_WC <= acc_s3[62:61]; `G_RA <= 9'd124; `G_RRET <= P_R3; `T3((G_RD)); end
            P_R3: begin
              `P_G_W(({`G_GRD, n[7:0], bh[8:0], bp[14:8]}))                   // little-endian, in from the top
              if (`G_RA == 9'd127) begin `P_NV_W((2'd0)) `P_LP <= 8'd0; `T3((P_E0)); end
              else begin `G_RA <= `G_RA + 9'd1; `T3((G_RD)); end
            end
            // ---- evidence: the next length (the smallest > the last tried), the last message excluded ----
            P_E0:   begin `P_Q <= S3_CAP; `P_LC <= 8'd0; `T3((P_E1)); end
            P_E1:   if (!al_lt) `T3((P_E3));                                // q >= end
                    else begin `G_RA <= `P_Q; `G_RRET <= P_E2; `T3((G_RD)); end
            P_E2: begin
              if (al[8:0] != `S3_WP && `G_GRD > `P_LP && (`P_LC == 8'd0 || `G_GRD < `P_LC)) `P_LC <= `G_GRD;
              `P_Q <= al[8:0]; `T3((P_E1));
            end
            P_E3:   if (`P_LC == 8'd0) begin `T3((P_F)); s3_why <= 4'd4; end  // fewer than two lengths
                    else begin
                      `P_LP <= `P_LC;
                      if (`P_LC <= p_nb) `T3((P_E0));                       // no data bits: not a length
                      else begin `P_Q <= S3_CAP; `P_M0F <= 1'b0; `P_TWO <= 1'b0; `P_OK <= 1'b1; `T3((P_G1)); end
                    end
            // ---- the group of length lc: every member's difference with the first, 0 mod g ----
            P_G1:   if (!al_lt) `T3((P_G5));
                    else begin `G_RA <= `P_Q; `G_RRET <= P_G2; `T3((G_RD)); end
            P_G2: begin
              `P_Q <= al[8:0]; `T3((P_G1));
              if (`G_GRD == `P_LC && al[8:0] != `S3_WP) begin
                if (!`P_M0F) begin `P_M0 <= `P_Q; `P_M0F <= 1'b1; end
                else begin
                  `P_TWO <= 1'b1;
                  if (`P_OK) begin                                          // a = 0, then the difference
                    `P_PM <= `P_Q + 9'd1; `P_PZ <= `P_M0 + 9'd1; `P_J_W((`P_LC)) `BX_CALL(U_ZA, P_D1)
                  end
                end
              end
            end
            P_D1:   begin `G_RA <= `P_PM; `G_RRET <= P_D2; `T3((G_RD)); end
            P_D2:   begin `G_CB <= `G_GRD; `G_RA <= `P_PZ; `G_RRET <= P_D3; `T3((G_RD)); end
            P_D3:   begin `G_CB <= `G_CB ^ `G_GRD; `P_BI_W((3'd0)) `T3((P_D4)); end
            P_D4:   `BX_CALL(U_LF8, P_D5)                                   // the byte's 8 bits
            P_D5: begin
              `P_PM <= `P_PM + 9'd1; `P_PZ <= `P_PZ + 9'd1;
              if (`P_J == 8'd1) `T3((P_D6)); else begin `P_J_W((`P_J - 8'd1)) `T3((P_D1)); end
            end
            P_D6:   `BX_CALL(U_NZA, P_D7)
            P_D7:   begin if (bx_nz) `P_OK <= 1'b0; `T3((P_G1)); end
            P_G5:   if (`P_TWO && `P_OK) begin
                      if (`P_NV == 2'd0) begin `P_A1 <= `P_M0; `P_NV_W((2'd1)) `T3((P_E0)); end
                      else begin `P_A2_W((`P_M0)) `T3((P_P0)); end
                    end else `T3((P_E0));
            // ---- P' = x^(8 L1) + x^(8 L2) mod g: a register shifting zeros from 1 ----
            P_P0:   begin `G_RA <= `P_A1; `G_RRET <= P_P1; `T3((G_RD)); end
            P_P1:   begin `P_J_W((`G_GRD)) `P_BI_W((3'd0)) `BX_CALL(U_ONE, P_P2) end
            P_P2:   `BX_CALL(U_LFJ, P_P3)                                   // 8 L1 zeros
            P_P3:   begin `G_RA <= `P_A2; `G_RRET <= P_P4; `BX_CALL(U_CAB, G_RD) end
            P_P4:   begin `P_J_W((`G_GRD)) `P_BI_W((3'd0)) `BX_CALL(U_ONE, P_P5) end
            P_P5:   `BX_CALL(U_LFJ, P_P6)
            P_P6:   begin `P_YF <= 1'b0; `G_RA <= `P_A1; `G_RRET <= P_Y1; `BX_CALL(U_XABB, G_RD) end
            // ---- y' = reg(m1) ^ reg(m2), whole frames ----
            P_Y1:   begin `P_J_W((`G_GRD)) `G_RA <= `G_RA + 9'd1; `BX_CALL(U_ZA, P_Y2) end
            P_Y2:   begin `G_RRET <= P_Y3; `T3((G_RD)); end
            P_Y3:   begin `G_CB <= `G_GRD; `P_BI_W((3'd0)) `T3((P_Y4)); end
            P_Y4:   `BX_CALL(U_LF8, P_Y5)
            P_Y5: begin
              `G_RA <= `G_RA + 9'd1;
              if (`P_J == 8'd1) `T3((P_Y6)); else begin `P_J_W((`P_J - 8'd1)) `T3((P_Y2)); end
            end
            // v = reg(m1); then u = y' = a ^ v, a = P', b = gf, v = 0
            P_Y6:   if (!`P_YF) begin `P_YF <= 1'b1; `G_RA <= `P_A2; `G_RRET <= P_Y1; `BX_CALL(U_CAV, G_RD) end
                    else `BX_CALL(U_XAVU, P_S0)
            // ---- the binary gcd as a modular division (one step a CMP pass + its operation) ----
            // (a even: halve a, u / x mod g; else swap so a >= b; then a ^= b, u ^= v)
            P_S0:   `BX_CALL(U_CMP, P_S0D)
            P_S0D:  if (!bx_nz) `T3((P_V0));                                // a = 0
                    else if (!bx_x[0]) `BX_CALL(U_SHRA, P_S0)                // a even (bx_x = a's byte 0)
                    else if (bx_bl) `BX_CALL(U_SWAB, P_S0)                   // a < b: swap
                    else `BX_CALL(U_XABA, P_S0)
            // u = 0, or no init solves; q = v / h (h | v, or none); f = g / h; init = q mod f
            P_V0:   `BX_CALL(U_NZU, P_V0D)
            P_V0D:  if (bx_nz) begin `T3((P_F)); s3_why <= 4'd5; end
                    else begin `P_J_W((8'd32)) `BX_CALL(U_ZA0, P_V2) end     // a = 0, top(b), 32 steps of v / b
            P_V2:   begin `P_KER <= !(bx_tf && bx_t == 6'd0); `BX_CALL(U_NZA, P_V2D) end   // b != 1 (TOP of b)
            P_V2D:  if (bx_nz) begin `T3((P_F)); s3_why <= 4'd5; end
                    else begin `P_J_W((8'd33)) `BX_CALL(U_ZA2, P_V4) end     // a = 0, u = gf, top(b), 33 of u / b
            P_V4:   begin `P_J_W((8'd32)) `BX_CALL(U_ZA4, P_V6) end          // a = 0, top(u), 32 of v / u
            // ---- init is a; xorout = c1 ^ reg(d1, init) ----
            P_V6:   begin `P_IO <= 1'b1; `P_YF <= 1'b0; `G_RA <= `P_A1; `G_RRET <= P_X1; `BX_CALL(U_CAB, G_RD) end
            P_X1:   begin `P_J_W((`G_GRD - p_nb)) `G_RA <= `G_RA + 9'd1; `T3((P_X2)); end
            P_X2:   begin `G_RRET <= P_X3; `T3((G_RD)); end
            P_X3:   begin `G_CB <= `G_GRD; `P_BI_W((3'd0)) `T3((P_X4)); end
            P_X4:   `BX_CALL(U_LFX, P_X5)
            P_X5: begin
              `G_RA <= `G_RA + 9'd1;
              if (`P_J != 8'd1) begin `P_J_W((`P_J - 8'd1)) `T3((P_X2)); end
              else if (!`P_YF) begin `P_YF <= 1'b1; `P_J_W((p_nb)) `T3((P_X2)); end
              else `T3((P_W0));
            end
            // (a and b are not cleared: with no init the record's 128..135 never read them)
            P_F:    begin `P_IO <= 1'b0; `P_KER <= 1'b0; `T3((P_W0)); end
            // ---- the record, LAST (option (a)): byte 0's io / kernel bits; 128..135 ----
            P_W0:   begin `G_RA <= 9'd120; `G_RRET <= P_W1; `T3((G_RD)); end
            P_W1: begin
              we <= 1'b1; waddr <= 9'd120; wdata <= `G_GRD | {`P_IO & `P_KER, 1'b0, `P_IO, 5'd0};
              `P_J_W((8'd0)) `T3((P_W2));
            end
            // init unsolved: 128..135 are zero but for the reason code (128, bits 3..0);
            // else init (b's bytes 0..3), then xorout (a's), read from the spare half
            P_W2:   if (!`P_IO) begin
                      we <= 1'b1; waddr <= 9'd128 + {1'b0, `P_J}; `P_J_W((`P_J + 8'd1))
                      wdata <= (`P_J == 8'd0) ? {4'd0, s3_why} : 8'd0;
                      if (`P_J == 8'd7) `T3((T_DONE));
                    end else begin re <= 1'b1; `T3((P_W2A)); end
            P_W2A:  `T3((P_W2B));
            P_W2B: begin
              we <= 1'b1; waddr <= 9'd128 + {1'b0, `P_J}; wdata <= rdata; `P_J_W((`P_J + 8'd1))
              `T3(((`P_J == 8'd7) ? T_DONE : P_W2));
            end
            // ---- THE BYTE ENGINE (12-02): a pass over a field's bytes ----
            B_GO: begin
              bx_k <= u_dn ? u_k1 : 3'd0; bx_cy <= (u_fn == FN_SUB); bx_cs <= 1'b0;
              if (u_sc != SC_NONE) begin bx_nz <= 1'b0; bx_dec <= 1'b0; bx_bl <= 1'b0; end
              if (u_sc == SC_TOP) begin bx_tf <= 1'b0; bx_t <= 6'd0; end
              if (u_pr != PR_NONE) begin re <= 1'b1; bx_ph <= PH_P1; `T3((B_RW)); end   // a bit / byte first
              else `T3((B_LX));
            end
            B_LX:   if (u_rx) begin re <= 1'b1; bx_ph <= PH_X; `T3((B_RW)); end
                    else if (u_ry && !bx_yz) begin re <= 1'b1; bx_ph <= PH_Y; `T3((B_RW)); end
                    else `T3((B_W));
            B_RW:   `T3((B_RV));                                            // the store registers rdata
            B_RV:   case (bx_ph)
                      PH_P1: case (u_pr)
                               PR_LF:   begin bx_bl <= rdata[7] ^ ((bx_op != U_LFJ) & p_bit); `T3((B_LX)); end   // top ^ bit
                               PR_HALF: begin bx_bl <= rdata[0]; `T3((B_LX)); end
                               PR_FB:   begin bx_bl <= rdata[fb_b]; `T3((B_LX)); end           // fb's bit wb
                               PR_LAG:  begin bx_yp <= rdata; `T3((B_LX)); end                // the lagged field's byte 0
                               default: begin                                                // DIV: q in; r's bit top(d)
                                 bx_cy <= (u_pk == 3'd4) ? rdata[0] : rdata[7];
                                 if (bx_tf && bx_t != 6'd0) begin re <= 1'b1; bx_ph <= PH_P2; `T3((B_RW)); end
                                 else begin bx_bl <= bx_tf & ((u_pk == 3'd4) ? rdata[0] : rdata[7]); `T3((B_LX)); end
                               end
                             endcase
                      PH_P2: begin bx_bl <= rdata[bx_t1[2:0]]; `T3((B_LX)); end
                      PH_X:  begin
                               bx_x <= rdata;
                               if (u_ry && !bx_yz) begin re <= 1'b1; bx_ph <= PH_Y; `T3((B_RW)); end
                               else `T3((B_W));
                             end
                      default: `T3((B_W));                                 // y is on rdata
                    endcase
            B_W: begin
              // M_BX_LOW, the must-fire (s12-6): the engine's writes without the spare-half bit, into 256..383
`ifdef M_BX_LOW
              if (u_w1) begin we <= 1'b1; whi <= 1'b0; waddr <= {2'b10, u_ws, bx_k}; wdata <= bx_wd; end
`else
              if (u_w1) begin we <= 1'b1; whi <= 1'b1; waddr <= {2'b01, u_ws, bx_k}; wdata <= bx_wd; end
`endif
              bx_cy <= bx_co; bx_cs <= bx_xv[7]; bx_yp <= bx_yr;
              if (u_fn == FN_MUL && bx_k == 3'd3) begin
                if (bx_xv[5] | bx_mul[6]) `S3_HLE <= 1'b1;               // the product passed 2^30 (sticky)
                bx_nz <= bx_mul[5];                                       // its bit 29
              end
              if (u_ov && bx_k == u_k1) bx_bl <= bx_r[1];                 // XE: x + fl reached 2^25
              if (u_sc != SC_NONE && bx_x != 8'd0) bx_nz <= 1'b1;
              if (u_sc == SC_CMP && !bx_dec && bx_x != rdata) begin bx_dec <= 1'b1; bx_bl <= (bx_x < rdata); end
              if (u_sc == SC_TOP && !bx_tf && bx_x != 8'd0) begin bx_tf <= 1'b1; bx_t <= {bx_k, g_msb(bx_x)}; end
              if (u_w2) `T3((B_W2));
              else if (bx_last) `T3((B_END));
              else begin bx_k <= u_dn ? bx_k - 3'd1 : bx_k + 3'd1; `T3((B_LX)); end
            end
            B_W2: begin                                                     // a swap: y's field gets x
              we <= 1'b1; whi <= 1'b1; waddr <= {2'b01, u_ys, bx_k}; wdata <= bx_wd2;
              if (bx_last) `T3((B_END));
              else begin bx_k <= u_dn ? bx_k - 3'd1 : bx_k + 3'd1; `T3((B_LX)); end
            end
            B_END: begin
              if (u_fn == FN_SUB) bx_bl <= ~bx_cy;                         // the borrow: x < y
              case (u_lp)
                LP_DIVJ: if (`P_J == 8'd1) `BX_RET
                         else begin `P_J_W((`P_J - 8'd1)) bx_op <= bx_op - 6'd1; `T3((B_GO)); end
                LP_BIT, LP_BITJ: begin
                         `P_BI_W((`P_BI + 3'd1))
                         if (`P_BI != 3'd7) `T3((B_GO));
                         else if (u_lp == LP_BIT || `P_J == 8'd1) `BX_RET
                         else begin `P_J_W((`P_J - 8'd1)) `T3((B_GO)); end
                       end
                LP_MUL: begin wb <= wb - 4'd1; if (wb == 4'd0) `BX_RET else `T3((B_GO)); end
                default: if (u_nx == 6'd0) `BX_RET
                         else begin
                           bx_op <= u_nx;
                           if (u_ck) begin bx_k <= 3'd0; bx_cy <= bx_bl; `T3((B_LX)); end   // the dividend's shift: t in
                           else `T3((B_GO));
                         end
              endcase
            end
            // a store read: data 2 cycles after the request
            G_RD:   begin re <= 1'b1; `T3((G_RW)); end
            G_RW:   `T3((G_RV));
            G_RV:   begin `G_GRD <= rdata; `T3(({1'b0, `G_RRET})); end
            default: begin done <= 1'b1; st <= S_IDLE; end      // T_DONE
          endcase
        end
        default: st <= S_IDLE;
      endcase
    end
  end
  wire _unused = &{1'b0, rival};
`ifndef SYNTHESIS
`ifndef PE_S12_NOASSERT
  // ⛔ THE s12 NOTE'S PROOFS, EVERY CYCLE (the PIT suite runs with them on). A
  // failure STOPS the run, so no runner can read past it as a pass.
  // PE_S12_NOASSERT exists ONLY for run_pit_gcd's must-fire, which must show a
  // mutant breaks the RECORD itself, not merely trips the assertion.
  //  12-02 (store go): the byte engine's writes are in the spare half, and only its.
  // ⛔ ONLY AFTER A RESET HAS BEEN SEEN (11-12). `rst_n === 1'b1` alone held
  // in iverilog (registers start X) but not in Verilator, which has no X:
  // there rst_n reads 1 before the bench drives reset, t3 (and f3, then) held
  // arbitrary values, and s12-1 stopped the LN1 export at 8 ns (CI 43305666324).
  reg s12_rst_seen = 1'b0;
  always @(posedge clk or negedge rst_n)
    if (rst_n === 1'b0) s12_rst_seen <= 1'b1;
  //  b2-i (11-30): the entry copy is exact only if no divide is running when stage 3 starts
  always @(posedge clk)
    if (s12_rst_seen && rst_n === 1'b1 && run && st == S_NEXT && w == 3'd7 && dv_busy) begin
      $display("*** ASSERT pe_pit_s12 s12-5: stage 3 entered with a divide running (dv_n = %0d)", dv_n);
      $finish;
    end
  //  s12-6 (12-02, store go): THE SCRATCH STAYS IN THE SPARE HALF. Every byte-engine
  //  write (the cycle after B_W / B_W2) is a spare-half write, and every spare-half
  //  write (the engine's, piece 1's fb) lands at offsets 128..255 -- never a byte of
  //  0..511, so never the messages, the GCD's buffers or the record. M_BX_LOW (the
  //  engine's writes without the spare-half bit, into 256..383) must fire it.
  //  s12-7 (12-02): EVERY PASS IS ITS FIELD'S LENGTH (u_k1 + 1 bytes) -- counted here
  //  independently of the engine's own byte index; M_BX_K4 (a pass a byte short)
  //  must fire it.
  reg [3:0] s12_bxn = 4'd0;
  always @(posedge clk)
    if (!run || st != S_S3) s12_bxn <= 4'd0;
    else if (t3 == B_END) begin
      if (s12_rst_seen && rst_n === 1'b1 && s12_bxn != {1'b0, u_k1} + 4'd1) begin
        $display("*** ASSERT pe_pit_s12 s12-7: a byte-engine pass of %0d bytes (op %0d)", s12_bxn, bx_op);
        $finish;
      end
      s12_bxn <= 4'd0;
    end else if ((t3 == B_W && !u_w2) || t3 == B_W2) s12_bxn <= s12_bxn + 4'd1;
  reg s12_bxw = 1'b0;
  always @(posedge clk) s12_bxw <= run && st == S_S3 && (t3 == B_W || t3 == B_W2);
  always @(posedge clk)
    if (s12_rst_seen && rst_n === 1'b1 && we === 1'b1 &&
        ((whi === 1'b1 && waddr[AW-1:7] != 2'b01) || (s12_bxw && whi !== 1'b1))) begin
      $display("*** ASSERT pe_pit_s12 s12-6: a stage-3 write at %s byte %0d (a byte-engine write: %0d)",
               whi ? "spare" : "store", waddr, s12_bxw);
      $finish;
    end
`endif
`endif
`undef S3_OPEN
`undef S3_MBYTE
`undef S3_BY
`undef S3_MLEN
`undef S3_WP
`undef S3_LA
`undef S3_BI
`undef S3_HLE
`undef S3_CUR
`undef S3_L
`undef S3_IDLE
`undef G_RA
`undef G_DX
`undef G_DY
`undef G_DN
`undef G_TZ
`undef G_CB
`undef G_GRD
`undef G_RRET
`undef G_J
`undef G_K
`undef G_S
`undef G_HP
`undef G_Q
`undef G_A
`undef G_BB
`undef G_LEN
`undef G_CNT
`undef G_USED
`undef G_SRET
`undef G_BU
`undef G_LSB
`undef G_GV
`undef G_YS
`undef G_XS
`undef G_NZ
`undef G_PAST
`undef G_NF
`undef G_NX0
`undef G_BF
`undef G_BL
`undef P_G
`undef P_A1
`undef P_A2
`undef P_J
`undef P_BI
`undef P_NV
`undef P_OK
`undef P_KER
`undef P_IO
`undef P_YF
`undef P_LSB
`undef P_WC
`undef P_LP
`undef P_LC
`undef P_Q
`undef P_M0
`undef P_PM
`undef P_M0F
`undef P_TWO
`undef P_PZ
`undef P_G_W
`undef P_A2_W
`undef P_J_W
`undef P_BI_W
`undef P_NV_W
`undef T3
`undef BX_CALL
`undef BX_CALLH
`undef BX_RET
endmodule

// ---------------------------------------------------------------------------
// pe_dup_ff -- ONE resettable flop that synthesis may NOT merge with its twins
// (step 1b, 10-27). (* keep_hierarchy *) keeps each instance a module through
// `flatten`, so yosys's opt_merge cannot fold identical copies back into one
// flop (measured: `keep` on a reg or an instance does not stop it). Used to
// REPLICATE a high-fanout mode signal (prog_mode) so each copy drives a local
// load instead of one buffer tree across the store.
// ---------------------------------------------------------------------------
(* keep_hierarchy *)
module pe_dup_ff (
    input  wire clk,
    input  wire rst_n,
    input  wire d,
    output reg  q
);
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) q <= 1'b0;
    else        q <= d;
  end
endmodule

// pe_dup_ff with a load enable (v2 slack recovery step 2: pe_engine's
// g_wraddr, one per address bit per bank). Deliberately NOT parameterised:
// a kept `$paramod` module reads as an unmapped cell to LibreLane.
(* keep_hierarchy *)
module pe_dup_ffe (input wire clk, input wire rst_n, input wire en,
                   input wire d, output reg q);
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) q <= 1'b0;
    else if (en) q <= d;
  end
endmodule

// =========================================================================
// v2 PIT, chunk 1 (Wilson 10-28): the SNIFF-mode capture. Records every change
// of the masked uio wires (after the existing 2-flop sync) as (interval since
// the previous record, changed-mask) into store bytes 128..511: the first 16
// raw (16 + 8 bits), then the Rice parameter k (4 bits), then Golomb-Rice
// records (q = I >> k unary, k low bits, the mask; q >= 16 escapes to 16 ones +
// the raw 16 bits). A 64-bit accumulator drains one byte per cycle; a record
// that does not fit it (OVERRUN) or the store (FULL) stops the capture, and the
// status (overflow, record count) is written to bytes 2, 28, 29 once drained.
// Bit-exact golden: pit/pit_capture_golden.py (internal), checked by
// test/run_pit_capture.py. Off every engine path: its inputs are uio_q1 and
// its own registers; its output is the store's byte write port.
//
// ⛔ A NEW SNIFF RUN STARTS FRESH WITHOUT A RESET (Wilson 11-17; spec and
// docs/HOST_INTERFACE.md: PROG up + reload = a clean run). The 11-17 audit found
// st_done (= cap_done) carried across `!run`: re-set only at the new run's
// cycle 0, the cycle stage 0 samples `start`, so run 2 decoded run 1's record
// count over the reloaded store (empty table at cycle 49). It is now cleared
// on `!run` (must-fire M_PIT_STALE_DONE). Every other register of the PIT is
// cleared on `!run` or RE-INITIALISED BEFORE ITS FIRST READER, and is NOT
// cleared defensively (Wilson 11-17: a clear no must-fire can catch is
// untestable logic). That rests on the timing below; an edit that moves a
// reader earlier or an init later breaks it, and gate pit-clk's two-run checks
// (same stimulus; a different stimulus vs a fresh reset) catch it.
//   register(s)                        made fresh by           first reader
//   -- pe_pit (this module) --
//   active, we, s_on, ck_done          cleared on !run         this block; the store port; s0 (ck_done)
//   st_done (cap_done)                 cleared on !run         s0 P_IDLE `start`
//   n (cap_n), cap_lv0                 cycle 0 (!active)       s0's decoder at its first walk_go, after `start`
//   stopped, why_ovr, why_bud          cycle 0                 this block, cycle 1 on (stopped: no design reader)
//   prev, tcnt, acc, acc_n, total,     cycle 0                 this block, cycle 1 on
//     sum, k, wr_idx, st_phase, bud_cnt, pc
//   waddr, wdata                       written with every `we` the store port, only while we = 1
//   s_open, s_pv, s_nbit, s_byte,      ck_arm (2nd capture)    the s_on branch; ck_wp / ck_nmsg: s12 stage 3
//     ck_wp, ck_nmsg, bud_cnt                                    at ck_fin, after ck_done (cleared on !run)
//   s_pend / s_la, s_mlen              with s_pv / with s_openv  under s_pv / under s_open
//   bud_init                           every cycle (copies bud_cfg)  cycle 0 and ck_arm
//   -- pe_pit_s0 (stage 0) --
//   ph, done, tbl_done, refused,       cleared on !run         P_IDLE; s12 `go`; the table write
//     nrank, walk_go, we0, ck_arm,
//     ck_fin, ck_ok, ck_used, role/part/clvl/rank
//   ds, rec_v, walk_done, dre          cleared on !run         the decoder
//   t, lv, r, fs, fc, ba (decoder)     walk_go (D_IDLE)        the walk's first record
//   p1_*, p2_v, wdone_p*, last_t,      drain from rec_v = 0;   guarded by has_c / pend_f, cleared at walk_go
//     pend_x, p_aux                    no !run branch
//   cnt, nlv*, near*, pcnt, in*, nd,   walk_go                 the fold of that walk
//     nc, has_c, idle_ok, frame_ok, all_high, pend_*, ev_*, sig_bad, starts, g_*,
//     ck_hi, ck_dr, ck_df, ck_sn*, ck_v*, ck_cn, ck_ch
//   wk, wc, wd, psel, regular, ci, di,  set by the phase that   that phase's successor
//     ar, m_*, med*, wbyte, refuse_w     starts them (P_IDLE: wk, ci)
//   k_seen, ck_why, ck_i2c/c/d/f/act/   stage-3 entry (P_K*)    P_KSEL on; pe_pit after ck_arm
//     edge, ck_pass, k_maybe
//   -- pe_pit_s12 (stages 1-3) --
//   st, done, dv_busy, x_v, hold,      cleared on !run         S_IDLE `go`; stage 0's decoder (hold)
//     walk_go, we, whi, re, wend, a_ph
//   cls, why, cond, wh, f_span, a_L,   S_WIRE (per wire)       that wire's passes
//     bq, rival, s1ok, bh, p16, a_idle, n, n1, acc, wb
//   has_prev, last_l                   walk_go                 the wire's next interval
//   t3, s3_found, s3_fbs, s3_nmsg,     stage-3 entry (S_S3)    stage 3
//     s3_why, g_try, g_skip
//   err, m_r, hit, m16                 every cycle (divider)   readers wait on !dv_busy
//   dv_q/r/d/n, al, al_lt              written before use      the divide / the ALU step
//   bx_op/ret (a call), bx_k/cy (B_GO), written before use      the byte engine (12-02); its
//     bx_ph/x (a read), bx_bl/nz/dec/tf/t (B_GO of a scan,             fields in the spare half are
//     or the pass's first read)                                        written before read (piece 3)
// =========================================================================
module pe_pit #(parameter integer AW = 9) (
    input  wire          clk,
    input  wire          rst_n,
    input  wire          run,          // SNIFF mode, running
    input  wire [7:0]    uio,          // the synchronised uio bus
    input  wire [7:0]    mask_cfg,     // store byte 0 (0 = all 8 wires)
    input  wire [7:0]    bud_cfg,      // store byte 1: budget 2^b cycles (0 = off)
    input  wire [3:0]    pre_cfg,      // store byte 2 (v2.1): intervals counted in ticks of 2^s cycles
    output reg           we,
    output reg  [AW-1:0] waddr,
    output reg  [7:0]    wdata,
    output reg           stopped,
    // stage 0's inputs (chunk 2): the capture is done, its whole count, its start levels
    output wire          cap_done,
    output wire [13:0]   cap_n,
    output reg  [7:0]    cap_lv0,
    // ⭐ THE SECOND CAPTURE (Wilson 11-06): stage 3 found no UART wire but stage 0
    // named a clocked bus -- look again, SAMPLED: one bit per sample edge of the
    // data wire, written as the decoded messages, [len][bytes] from 128
    input  wire          ck_arm,       // pulse: cycle 0 of the second capture
    input  wire          ck_i2c,       // 1 = I2C (START / STOP frames), 0 = SPI (CS frames)
    input  wire [2:0]    ck_c, ck_d, ck_f,   // clock, data, CS wires
    input  wire          ck_act,       // CS's active level
    input  wire          ck_edge,      // the sample edge: 1 = rise, 0 = fall
    output reg           ck_done,
    output reg  [AW-1:0] ck_wp,        // the end of the messages
    output reg  [7:0]    ck_nmsg       // frames stored (sat 255)
);
  localparam integer CAP_BASE = 128, CAP_BITS = 384 * 8;
  localparam integer SLV_AT = 39;   // the starting-levels byte (results 32-39)
  // named widths: the interval / record counters (16 bits) and the k-choice
  // product (24) -- no bare protocol-looking literal in the RTL
  localparam integer CW = 16, MW = 24;
  // the capture limit as an UNSIGNED 17-bit value, the width `total + l_all` has
  localparam [16:0] CAP_LIM = CAP_BITS;
  // ⭐ THE BUDGET STOP (Wilson 10-29): "listened for as long as asked" -- a
  // NORMAL completion, not PARTIAL. b = image byte 1: 0 = off (every older
  // SNIFF image), 1 .. BMAX = 2^b cycles (b = 6 ~ 1 us .. 35 ~ 9.5 min at
  // 60 MHz), larger b clamps. A DOWN-counter loaded with 2^b - 1 at the PIT's
  // cycle 0 expires exactly at cycle 2^b -- no 36-bit variable shift (the
  // barrel-shifter lesson of chunk 1's area). An edge AT cycle 2^b is not
  // recorded: the budget is checked first.
  localparam integer BW = 36, BMAX = BW - 1;
  localparam [7:0] BMAX8 = BMAX;   // unsigned, the width bud_cfg has
  wire [5:0]    bsel   = (bud_cfg > BMAX8) ? BMAX8[5:0] : bud_cfg[5:0];
  wire          bud_en = (bud_cfg != 8'h00);
  reg  [BW-1:0] bud_cnt;
  // ⛔ THE RELOAD VALUE IN ITS OWN REGISTER (canary 10-30). Computed inside the
  // `!active` branch, `1 << bsel` was mutually exclusive with the record
  // builder's `<< ke` / `>> ke`, and yosys's `share` pass merged them into ONE
  // shifter with muxed inputs: bud_cnt's next state then carried k's whole
  // record-building path (k -> bud_cnt, +2.107 ns, the second-worst family).
  // bud_cfg is store byte 1, fixed long before the PIT starts, so a register
  // that follows it every cycle holds the same value -- and shares nothing.
  reg  [BW-1:0] bud_init;
  always @(posedge clk or negedge rst_n)
    if (!rst_n) bud_init <= {BW{1'b0}};
    else        bud_init <= ({{(BW-1){1'b0}}, 1'b1} << bsel) - {{(BW-1){1'b0}}, 1'b1};
  reg           why_bud;
`ifdef M_PIT_NO_BUDGET
  wire          bud_hit = 1'b0;
`else
  wire          bud_hit = bud_en & (bud_cnt == {BW{1'b0}});
`endif
  wire [7:0] m = (mask_cfg == 8'h00) ? 8'hFF : mask_cfg;
  reg        active;
  reg [7:0]  prev;
  reg [CW-1:0] tcnt, n;
  reg [63:0] acc;
  reg [6:0]  acc_n;
  reg [11:0] total;
  reg [19:0] sum;
  reg [3:0]  k;
  reg [8:0]  wr_idx;
  reg [1:0]  st_phase;
  reg        st_done;
  // ⭐ the STOP REASON (Nate 10-28): 1 = OVERRUN (the accumulator would
  // overflow: the bus outran the drain), 0 = FULL (the store is used up)
  reg        why_ovr;
  // ⭐ THE PRESCALER (v2.1, 12-09). The interval counts TICKS: tick = 1 in the cycle that ends a whole
  // 2^s-cycle step of the PIT's own time (the low s bits of the cycle number all ones), so between two
  // records at cycles a < b the count is floor(b / 2^s) - floor(a / 2^s), clamped at 0xFFFF in the
  // SAME 16-bit register. Prescaling before the clamp is what lifts the 1.09 ms ceiling (2^s x it);
  // clamping first and shifting after would not. s = 0: tick = 1 every cycle, today's capture exactly.
  // The budget and the drain stay in CYCLES. pc is the cycle number mod 2^15, 1 at cycle 1.
  localparam integer PCW = CW - 1;
  reg  [PCW-1:0] pc;
  reg  [PCW-1:0] pmask;
  integer        pi;
  always @(*) begin                  // a thermometer of compares, not a shifter (the 10-30 lesson)
    pmask = {PCW{1'b0}};
    for (pi = 0; pi < PCW; pi = pi + 1)
      if (pi < pre_cfg) pmask[pi] = 1'b1;
  end
  wire        tick  = &(pc | ~pmask);
  wire        tick0 = (pre_cfg == 4'h0);          // the tick of cycle 0 (pc = 0 there)
`ifdef M_PIT_PRE_AFTER_SAT
  wire [CW-1:0] tinc = {{(CW-1){1'b0}}, 1'b1};   // plant: count cycles, clamp, THEN shift
  wire [CW-1:0] tiv  = tcnt >> pre_cfg;
`else
  wire [CW-1:0] tinc = {{(CW-1){1'b0}}, tick};
  wire [CW-1:0] tiv  = tcnt;
`endif
  wire [7:0]  chg   = (uio ^ prev) & m;
`ifdef M_PIT_MASK_DROP
  wire [7:0]  rmask = chg & 8'hFE;
`else
  wire [7:0]  rmask = chg;
`endif
`ifdef M_PIT_K_OFF1
  wire [4:0]  ke    = {1'b0, k} + 5'd1;
`else
  wire [4:0]  ke    = {1'b0, k};
`endif
  wire        rawr  = (n < 16'd16);
  wire [CW-1:0] q   = tiv >> ke;
  wire        esc   = (q >= 16'd16);
  wire [63:0] kmask = (64'd1 << ke) - 64'd1;
  wire [63:0] unary = ((64'd1 << q[4:0]) - 64'd1) << 1;           // q ones, then a 0
  wire [63:0] v_raw = {40'd0, tiv, rmask};
  wire [63:0] v_esc = {24'd0, 16'hFFFF, tiv, rmask};
  wire [63:0] v_gr  = ((((unary << ke) | ({48'd0, tiv} & kmask)) << 8) | {56'd0, rmask});
  wire [6:0]  l_gr  = {2'b0, q[4:0]} + 7'd1 + {2'b0, ke} + 7'd8;
  wire [63:0] v_rec = rawr ? v_raw : esc ? v_esc : v_gr;
  wire [6:0]  l_rec = rawr ? 7'd24 : esc ? 7'd40 : l_gr;
  wire [CW-1:0] n_whole = n - {{(CW-1){1'b0}}, (total[2:0] != 3'd0)};
  assign      cap_done = st_done;
  assign      cap_n    = n_whole[13:0];
  wire        kpre  = (n == 16'd16);                                // k precedes the first coded record
  wire [63:0] v_all = kpre ? (v_rec | ({60'd0, k} << l_rec)) : v_rec;
  wire [6:0]  l_all = kpre ? l_rec + 7'd4 : l_rec;
  // the drain happens first each cycle; the record goes in after it
  wire        drain   = (acc_n >= 7'd8);
  wire [63:0] acc_d   = drain ? (acc << 8) : acc;
  wire [6:0]  acc_n_d = drain ? acc_n - 7'd8 : acc_n;
`ifdef M_PIT_NO_OVERRUN
  wire        room  = ({5'd0, total} + {10'd0, l_all} <= CAP_LIM);
`else
  wire        room  = ({1'b0, acc_n_d} + {1'b0, l_all} <= 8'd64) &&
                      ({5'd0, total} + {10'd0, l_all} <= CAP_LIM);
`endif
`ifdef M_PIT_WHY_DROP
  wire        ovr   = 1'b0;
`else
  wire        ovr   = ({1'b0, acc_n_d} + {1'b0, l_all} > 8'd64);
`endif
  // ---- THE SECOND CAPTURE, sampled (golden sampled_capture, frozen 81ae9563).
  // It runs after the first capture stopped, through the same write port and
  // budget counter (reloaded at its cycle 0). Per cycle, from prev -> uio:
  //   SPI: CS going inactive closes the frame; else a sample edge while open
  //        shifts in the data level of the cycle BEFORE the edge (MSB-first);
  //        CS going active opens a frame.
  //   I2C: SDA moving with SCL high before and after is START (opens; closes
  //        any open frame first: a repeated START) or STOP (closes). A bit
  //        sampled on SCL's rise counts on its next fall; the 9th (ACK) of
  //        each 9 is dropped.
  //   A close KEEPS the frame only with >= 1 byte and no partial byte: its
  //   length goes to its slot. A whole byte that would pass 383 stops it
  //   ("full", the open frame dropped), as the budget does.
  localparam [9:0] S_END = 10'd384;   // 128..383: the GCD's two buffers keep 384..511
  reg         s_on, s_open, s_pv, s_pend;
  reg [AW-1:0] s_la;
  reg [7:0]   s_mlen, s_byte;
  reg [3:0]   s_nbit;
  wire        s_pc   = prev[ck_c], s_cn = uio[ck_c];
  wire        s_cch  = s_pc ^ s_cn;
  wire        s_dch  = prev[ck_d] ^ uio[ck_d];
  wire        s_fch  = prev[ck_f] ^ uio[ck_f];
  wire        s_ev   = ck_i2c & s_dch & s_pc & s_cn;
`ifdef M_CK_CS_INV
  wire        s_actv = ~ck_act;
`else
  wire        s_actv = ck_act;
`endif
`ifdef M_CK_NO_SR
  wire        s_close = ck_i2c ? (s_ev & uio[ck_d]) : (s_fch & (uio[ck_f] != s_actv));
  wire        s_openv = ck_i2c ? (s_ev & ~uio[ck_d] & ~s_open) : (s_fch & (uio[ck_f] == s_actv));
`else
  wire        s_close = ck_i2c ? s_ev : (s_fch & (uio[ck_f] != s_actv));
  wire        s_openv = ck_i2c ? (s_ev & ~uio[ck_d]) : (s_fch & (uio[ck_f] == s_actv));
`endif
`ifdef M_CK_EDGE_INV
  wire        s_edge = ~ck_edge;
`else
  wire        s_edge = ck_edge;
`endif
  wire        s_bit  = ck_i2c ? (~s_ev & s_cch & ~s_cn & s_pv)
                              : (~s_close & s_cch & (s_cn == s_edge) & s_open);
  wire        s_bv   = ck_i2c ? s_pend : prev[ck_d];
  wire [3:0]  s_nb_n = s_nbit + 4'd1;
`ifdef M_CK_ACK_KEEP
  wire [3:0]  s_unit = 4'd8;
`else
  wire [3:0]  s_unit = ck_i2c ? 4'd9 : 4'd8;
`endif
`ifdef M_CK_LSB
  wire [7:0]  s_by_n = (s_nbit < 4'd8) ? {s_bv, s_byte[7:1]} : s_byte;
`else
  wire [7:0]  s_by_n = (s_nbit < 4'd8) ? {s_byte[6:0], s_bv} : s_byte;
`endif
  wire        s_keep = s_close & s_open & (s_mlen != 8'd0) & (s_nbit == 4'd0);
  wire [AW-1:0] s_end = s_la + {{(AW-1){1'b0}}, 1'b1} + {1'b0, s_mlen};   // the next free byte
  wire        s_whole = s_bit & s_open & (s_nb_n == s_unit);
  wire        s_full  = s_whole & ({1'b0, s_end} + 10'd1 > S_END);
  wire [19:0] sum_n = sum + {4'd0, tiv};
  wire [19:0] mean  = sum_n >> 4;
  wire [MW-1:0] v11 = ({4'd0, mean} * 24'd11) >> 4;
  reg  [3:0]  k_new;
  integer     bi;
  always @(*) begin
    k_new = 4'd0;
    for (bi = 0; bi < 16; bi = bi + 1)
      if (v11[bi]) k_new = bi[3:0];
  end
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      active <= 1'b0; prev <= 8'h00; tcnt <= 16'd0; n <= 16'd0; acc <= 64'd0; pc <= {PCW{1'b0}};
      acc_n <= 7'd0; total <= 12'd0; sum <= 20'd0; k <= 4'd0; wr_idx <= 9'd0;
      st_phase <= 2'd0; st_done <= 1'b0; stopped <= 1'b0; why_ovr <= 1'b0;
      why_bud <= 1'b0; bud_cnt <= {BW{1'b0}}; cap_lv0 <= 8'h00;
      we <= 1'b0; waddr <= {AW{1'b0}}; wdata <= 8'h00;
      s_on <= 1'b0; s_open <= 1'b0; s_pv <= 1'b0; s_pend <= 1'b0; s_la <= {AW{1'b0}};
      s_mlen <= 8'd0; s_byte <= 8'd0; s_nbit <= 4'd0;
      ck_done <= 1'b0; ck_wp <= {AW{1'b0}}; ck_nmsg <= 8'd0;
    end else if (!run) begin
      active <= 1'b0;
      we <= 1'b0;
      s_on <= 1'b0; ck_done <= 1'b0;
`ifdef M_PIT_PRE_PHASE
      pc <= pc + {{(PCW-1){1'b0}}, 1'b1};          // plant: the tick phase never re-anchored
`endif
`ifndef M_PIT_STALE_DONE
      st_done <= 1'b0;
`endif
    end else if (!active) begin
      // the PIT's cycle 0: take the levels, start the interval
`ifdef M_PIT_PRE_AFTER_SAT
      active <= 1'b1; prev <= uio; tcnt <= 16'd1; n <= 16'd0; acc <= 64'd0;
`else
      active <= 1'b1; prev <= uio; tcnt <= {{(CW-1){1'b0}}, tick0}; n <= 16'd0; acc <= 64'd0;
`endif
`ifdef M_PIT_PRE_PHASE
      pc <= pc + {{(PCW-1){1'b0}}, 1'b1};
`else
      pc <= {{(PCW-1){1'b0}}, 1'b1};               // cycle 1 is pc = 1: the tick phase starts at the PIT's cycle 0
`endif
      acc_n <= 7'd0; total <= 12'd0; sum <= 20'd0; k <= 4'd0; wr_idx <= 9'd0;
      st_phase <= 2'd0; st_done <= 1'b0; stopped <= 1'b0; why_ovr <= 1'b0;
      why_bud <= 1'b0;
      bud_cnt <= bud_init;
      // ⭐ THE STARTING LEVELS (Wilson 10-29): stage 0 reads ABSOLUTE levels,
      // and the records carry only changes -- byte 39 = uio & mask here.
      we <= 1'b1; waddr <= SLV_AT[AW-1:0];
`ifdef M_PIT_LV0_INV
      wdata <= (uio & m) ^ 8'h01;
      cap_lv0 <= (uio & m) ^ 8'h01;
`else
      wdata <= uio & m;
      cap_lv0 <= uio & m;
`endif
    end else begin
      prev <= uio;
      we <= 1'b0;
      pc <= pc + {{(PCW-1){1'b0}}, 1'b1};
      if (bud_cnt != {BW{1'b0}}) bud_cnt <= bud_cnt - {{(BW-1){1'b0}}, 1'b1};
      if (bud_hit && !stopped) begin
        stopped <= 1'b1;
        why_bud <= 1'b1;
      end
      if (drain) begin
        we    <= 1'b1;
        waddr <= CAP_BASE[AW-1:0] + wr_idx;
        wdata <= acc[63:56];
        wr_idx <= wr_idx + 9'd1;
      end
      acc   <= acc_d;
      acc_n <= acc_n_d;
`ifdef M_PIT_NO_SAT
      tcnt  <= tcnt + tinc;
`else
      tcnt  <= (tcnt == 16'hFFFF) ? tcnt : tcnt + tinc;    // an idle bus saturates (in ticks)
`endif
      if (chg != 8'h00 && !stopped && !bud_hit) begin
        if (room) begin
          acc   <= acc_d | (v_all << (7'd64 - acc_n_d - l_all));
          acc_n <= acc_n_d + l_all;
          total <= total + {5'd0, l_all};
          n     <= n + 16'd1;
`ifdef M_PIT_PRE_RECORD_ONE
          tcnt  <= 16'd1;                                  // plant: one tick per record, not this cycle's
`else
          tcnt  <= tinc;                                   // this cycle's tick starts the next interval
`endif
          if (rawr) sum <= sum_n;
          if (n == 16'd15) k <= k_new;
        end else begin
          stopped <= 1'b1;
          why_ovr <= ovr;
        end
      end
      // the status, once stopped and drained (every stop, budget included):
      // byte 2 bit 7 = TRUNCATED (FULL / OVERRUN: every result PARTIAL; a
      // budget stop is a normal completion), byte 28 bit 7 = overrun, bit 6 =
      // budget, {28[5:0], 29} = WHOLE records -- the last record is cut when
      // the bit total is not byte-aligned (every record is >= 9 bits, so at
      // most one), and the count excludes it (Wilson 10-29).
      if (stopped && !drain && !st_done) begin
        we <= 1'b1;
        case (st_phase)
          // bit 7 TRUNCATED; bits 3..0 the prescale s (v2.1: 0 for every v2 image)
`ifdef M_PIT_PRE_ECHO_DROP
          2'd0: begin waddr <= 9'd2;  wdata <= why_bud ? 8'h00 : 8'h80; end
`else
          2'd0: begin waddr <= 9'd2;  wdata <= {~why_bud, 3'b000, pre_cfg}; end
`endif
          2'd1: begin waddr <= 9'd28; wdata <= {why_ovr, why_bud, n_whole[13:8]}; end
          default: begin waddr <= 9'd29; wdata <= n_whole[7:0]; st_done <= 1'b1; end
        endcase
        st_phase <= st_phase + 2'd1;
      end
      // ---- the second capture (after st_done: the first one's writes are over) ----
      if (ck_arm) begin                                  // its cycle 0: prev <= uio above
        s_on <= 1'b1; s_open <= 1'b0; s_pv <= 1'b0; s_nbit <= 4'd0; s_byte <= 8'd0;
        ck_done <= 1'b0; ck_wp <= CAP_BASE[AW-1:0]; ck_nmsg <= 8'd0;
        bud_cnt <= bud_init;
      end else if (s_on) begin
        if (bud_hit || s_full) begin                     // the budget (edges at 2^b unseen) or full
          s_on <= 1'b0; ck_done <= 1'b1;
        end else begin
          if (ck_i2c) begin
            if (s_ev) s_pv <= 1'b0;
            else if (s_cch && s_cn && s_open) begin s_pv <= 1'b1; s_pend <= prev[ck_d]; end
            else if (s_bit) s_pv <= 1'b0;
          end
          if (s_bit) begin s_nbit <= s_nb_n; s_byte <= s_by_n; end
          if (s_whole) begin                             // a whole byte -> its slot
            we <= 1'b1; waddr <= s_end; wdata <= s_by_n;
            s_mlen <= s_mlen + 8'd1; s_nbit <= 4'd0; s_byte <= 8'd0;
          end
          if (s_close) begin
            s_open <= 1'b0;
            if (s_keep) begin                            // the length, into the frame's slot
              we <= 1'b1; waddr <= s_la; wdata <= s_mlen;
              ck_wp <= s_end;
              if (ck_nmsg != 8'hFF) ck_nmsg <= ck_nmsg + 8'd1;
            end
          end
          if (s_openv) begin
            s_open <= 1'b1; s_la <= s_keep ? s_end : ck_wp;
            s_mlen <= 8'd0; s_nbit <= 4'd0; s_byte <= 8'd0;
          end
        end
      end
    end
  end
endmodule
