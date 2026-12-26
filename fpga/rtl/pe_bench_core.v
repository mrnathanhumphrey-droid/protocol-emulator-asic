// pe_bench_core.v -- THE BENCH SWITCHBOARD: one FPGA build for every bench protocol.
//
// Spec: docs/BENCH_SWITCHBOARD.md (Nathan 12-09, option A). Board-agnostic; the PA100T top is
// fpga/bench/switchboard/pa100t_bench_top.v. fpga/rtl/pe_fpga_core.v stays untouched (the v1
// witnesses' bitstreams were built from it); its LOADER, PADS, HOST_RX, UART and BREAK patterns are
// COPIED here, not shared.
//
// SIMULATED 12-10: fpga/sim/run_bench_core.py GATE bench-core PASSED (spiflash, 10baset, 5 must-fires);
// Vivado build 12-10 (docs/FPGA_BRINGUP.md HW-SB) with the pad check green. NOT YET ON THE BOARD.
//
//   LOADER   the chip's real host interface (PROG / PTR / WR on ui_in, the byte on uio), the same
//            cycle counts as pe_fpga_core (reset 16 cycles, PROG >= 3 before PTR, PTR 3 wide, per
//            byte: data, 2 cycles, WR 3 cycles, 1 more). ONE source: `lbuf`, filled by the PC load.
//            There is no boot ROM: from reset the chip is HELD (in reset) until a load + 'G'.
//   TABLE    eight entries, one per BOARD pin, {mode[1:0], chip_pin[3:0]}. Board pins (index 0..7):
//            J11 B20, J11 A20, AA20 (SD CLK), AB21 (SD CMD, 4.7k pull-up on the board), AB18 (DAT0),
//            AA18 (DAT1), AB22 (DAT2), AA21 (DAT3) -- fpga/bench/sd_pinmap/README.md. Chip pins in
//            agent 3's numbering: uio[0..7] = 0..7, uo_out[0..3] = 8..11.
//              OFF (0)  the pad is an input with its pull-down; reaches no chip input
//              IN  (1)  input; drives the chosen uio[n]'s input
//              PP  (2)  push-pull: uio_out[n] while uio_oe[n], else released; uo_out[n-8] always.
//                       On a uio pin the pad is ALSO fed back as uio[n]'s input (12-11: a
//                       bidirectional pin, USB's D+ / D-); chip pin 12 = HI: the pad driven HIGH
//                       while the run is live (USB's soft-attach pull-up), released otherwise
//              OD  (3)  open drain: pulls low while the chip drives uio[n] low, else released; the
//                       pad is fed back as uio[n]'s input
//            A uio input with no IN / OD board pin reads 1 (the pull-up, as pe_fpga_core's PADS).
//            REFUSED ('E', nothing applied): IN / OD on 8..11; two board pins into one chip input
//            (IN, OD, or PP on a uio pin); PP on board pin 3 (AB21, the 4.7k pull-up: OD or IN
//            there); a chip pin 13..15 in a non-OFF entry, or 12 in any mode but PP; bits 7:6 set.
//   SAFE     every pad is OFF (pad_oe = 0) from reset, during any load, while the chip is held,
//            and until a table is accepted; a new load clears the table. `run_ok` (below) is the
//            ONLY term that enables a pad, and it needs the chip released by THIS glue's load
//            sequence (`rel_q`, set at the PROG fall) and out of reset.
//            The pad outputs are REGISTERED: they reach the pads PAD_OUT_LAT cycle(s) after the
//            chip's uio_out / uio_oe / uo_out, in every mode (as pe_fpga_core's USB_OUT_LAT).
//            The pad INPUTS go raw into uio_in: the chip's own synchroniser does the work, as on
//            silicon (agent 1, 11-14, the USB build's rule).
//   FEEDER   the host's TX nibble channel (HOST_INTERFACE "Supplying a payload byte"), REPLAYING A
//            RECORDED PUSH SCHEDULE (spec §2c, Nathan's option 1): each entry is {cycle offset from
//            the chip's release, queue tag, byte}; the push shape is test/host_feed.vh's, exactly
//            (HF_HOLD = 5): per byte 14 cycles -- high nibble + tag at offset, WR high at +2 for 3
//            cycles, low nibble at +7, WR high at +9 for 3 cycles, done at +14.
//            ⭐ THE RELEASE (offset 0) is the clock edge at which PROG falls at the end of the load
//            'G' starts. tb_t0's `cyc = 0` is the same event (load_and_run drops PROG, then the
//            feeder starts), so an offset recorded there (fpga/sim/bench_feed.py) means the same
//            cycle here. A push found late (its cycle already past) still goes out, and sets the
//            sticky `late` bit the PC reads back: the run does not count.
//   PACE     ⭐ THE EDGE-PACED FEED (12-13, docs/BENCH_SWITCHBOARD.md §2c). Selected per run by the
//            TABLE: an entry with bit 7 set names THE PACING PIN (at most one). With no pacing pin
//            the feed is TIME-PACED, exactly as before (every config up to 12-13). With one, every
//            feed entry's 24-bit offset is read as {N[11:0], d[11:0]}: the push goes out d cycles
//            after the glue SAW the pacing pin's N-th FALLING edge since the release (N = 0: the
//            release itself, so a prefill entry {0, d} is the time-paced offset d). The pin is the
//            board pad's input (whatever its mode), through a 2-flop synchroniser; a fall counts
//            only after the synchronised line was high PACE_MINHI cycles (a slow, noisy RC rise
//            through the threshold cannot add a count). The glue sees a fall PACE_L = 4 cycles
//            after the chip's flop changed the pin (1 registered pad + 2 synchroniser + the count).
//            WHY THE FALL: on an open-drain bus the fall is DRIVEN (the chip's OD pull-down: fast,
//            clean, no pull-up in it) and already carries all the drift before it; the rise is the
//            pull-up's slow RC, the very thing that varies with the board's resistors.
//            The feeder sees a new count one cycle after the edge it is stamped at, so d >= 1 for
//            N >= 1 (d = 0 is always `late`; bench_feed.py uses d >= 2).
//            An entry whose edge has already been passed by a LATER edge when it comes up (its
//            edge's time is not kept) goes out at once and sets `late`. The mark entry is paced the
//            same way (the run ends d cycles after its edge). LOOP + a pacing pin: 'G' refused.
//   GEN      ⭐ THE PULSE GENERATOR (12-14, the v2.1 PIT width tests: a SNIFF image never runs the
//            engine, so the chip cannot make the pulses it measures). A feed entry with flag bit 5
//            (LVL) is NOT pushed: at its offset the glue's `gen` line takes the entry's byte bit 0.
//            A table byte with bit 6 (GEN) on an IN entry drives that board pad PUSH-PULL with
//            `gen` while the run is live, and the pad -- read back through its own input buffer,
//            as every IN pad -- is the routed uio input: a loopback through a real pad, nothing
//            wired. At most one GEN pin; IN on a uio pin only; never board pin 3 (AB21's pull-up).
//            A LVL entry occupies LVL_CYC (4) cycles of the schedule (a push PUSH_CYC = 14).
//   READBACK ⭐ 'B' (12-14): the chip's STORE to the PC after a run (a SNIFF run's results image).
//            The chip is reset (the readback walk's rewind, HOST_INTERFACE "The readback
//            contract"; the store is unreset) and held in load mode with no write: its kind-7
//            frames (store bytes 0, 1, ...) go to the PC, 512 of them, then the chip is held again.
//   HOST_RX  pe_fpga_core's decoder: 12-bit frames, LSB first, {marker, kind[2:0], data}. Every lane's
//            (12-11; was lane 0's only)
//            RX payload bytes go out of the board UART RAW. Status frames are OR-ed into `st_or`
//            (underrun = bit 1, TX-full = bit 4, ...: HOST_INTERFACE "The status byte"), cleared
//            at each 'G', sent as the 'S' trailer at a run's end and read back by '?'.
//
// THE PC COMMANDS (board UART; replies 'K' / 'E'; every checksum: sum of the payload bytes + ck
// == 0 mod 256, the loader's rule):
//   BREAK, A5 5A, PE_STORE_BYTES image bytes, ck   the loader's frame, unchanged. 'K': the image
//            is kept in `lbuf`, the TABLE IS CLEARED, the chip stays HELD (it runs only on 'G').
//            'E': image invalid (G refused) until a good load; the glue keeps listening for A5.
//            A BREAK holds the chip at once (a live run stops; pads OFF).
//   'R' t0..t7 ck          the table, t_i = {pace, gen, mode[1:0], pin[3:0]} for board pin i
//                          (pace = 1: board pin i is THE PACING PIN, see PACE; two refused;
//                          gen = 1: board pin i is THE GEN PIN, see GEN).
//                          Refused while a run is live, on a bad checksum, or by the table check.
//   'F' nH nL e.. ck       the feed: n (16-bit, big-endian) entries of 5 bytes each:
//                            off[23:16] off[15:8] off[7:0] {mark, lp, lvl, 3'b000, tag[1:0]} byte
//                          lp = 1: THE LOOP POINT (12-11), at most one, never on the mark: see LOOP.
//                          lvl = 1: a LEVEL entry (12-14, see GEN): not pushed, `gen` <= byte[0];
//                          never the mark; the next entry may follow LVL_CYC (4) cycles later.
//                          off = cycles after the release; mark = 1: the END / PERIOD entry
//                          (not pushed; its offset ends a once-run or is a loop's period); it
//                          must be the last entry. Checked as received: n <= FEED_N; off[0] >=
//                          FIRST_OFF (3, host_feed.vh's CDC3 wait); every later off >= the
//                          previous entry's off + PUSH_CYC (14) -- the pushes cannot overlap.
//                          Refused while a run is live. ⚠ A REFUSED 'F' LEAVES THE FEED EMPTY
//                          (length 0): its bytes were already written over the old ones.
//   'G' flags              bit 0: loop. Needs an accepted image and table; loop needs a feed
//                          ending in a mark entry and no pacing pin; bits 7:1 must be 0. 'K': the load sequence
//                          runs from `lbuf`, the chip is released, the feeder starts.
//                          ONCE: at the mark entry's offset the feed stops; ST_SETTLE cycles
//                          later the chip is HELD (pads OFF) and 'S' + st_or go to the PC.
//                          With no mark the run lasts until the next BREAK or 'G'.
//                          LOOP: at the mark the schedule restarts from the LOOP POINT entry
//                          L (entry 0 when no entry carries lp), PERIOD = mark offset - off_L
//                          later: pass n >= 1 pushes entry i >= L at off_i + n x PERIOD; the
//                          entries before L (a prologue: the queue's prefill) run once. With no
//                          lp: PERIOD = the mark's offset (entry 0 at off_0 + n x mark), as before.
//                          (A continuous stream -- I2S audio -- never lets its 2-deep queue drain,
//                          so replaying the prefill each pass would push onto a full queue.)
//                          Stopped only by a BREAK (then reload) or a new 'G'.
//   'B'                    (12-14) the chip's store: 'K', then the 512 store bytes in address
//                          order, then ck (the 512 bytes + ck sum to 0). 'E' while a run is
//                          live, before an accepted load, or while a readback is running.
//   'G' bit 1 (12-25)      LIVE: the run takes the PC's pushes while it is on ('P' below) and sends the
//                          PC an ESCAPED stream (below). Needs an empty feed (n = 0), no loop, no pacing
//                          pin; the run lasts until the next BREAK. The 'G' reply itself is plain.
//   'P' n (tag byte) x n ck  (12-25, LIVE only) n = 1..PQ_N pushes, each a tag (bits 1:0; 7:2 zero) and a
//                          byte, pushed in order with the feeder's 14-cycle shape as soon as it is idle.
//                          Reply FE 'K' (accepted) / FE 'E' (refused: not a LIVE run, the previous 'P'
//                          still pushing, n out of range, a tag with bits 7:2 set, a bad checksum --
//                          nothing pushed). ck: n + every byte + ck == 0 mod 256.
//   THE LIVE STREAM (12-25): chip payload bytes (kinds 0..4) go out raw, except 0xFE, sent as FE FE; a
//                          bus-reset notice (RX kind 5, the USB lane) is FE 01; a 'P' reply is FE 'K' /
//                          FE 'E'. '?' is ignored while a LIVE run is on (its bytes would not be framed).
//   'M' AH AL NS sc.. NH NL e.. ck   (12-21) THE SONG -- the content engine's tables
//                          (module pe_bench_song, below): AMP = {AH, AL}; NS (0..16) scenes of 16
//                          bytes each (scene s channel c at s*16 + c); N = {NH, NL} (1..256) song
//                          entries of 8 bytes: {0000000, rest} {0000, scene} inc[23:16] inc[15:8]
//                          inc[7:0] dur[23:16] dur[15:8] dur[7:0] (dur >= 1 frames, inc < 2^23,
//                          scene < NS when NS > 0). Refused while a run is live, on a bad checksum,
//                          or by those checks; ⚠ a REFUSED 'M' leaves NO song (its bytes were
//                          already written). A new load clears the song (as the table).
//                          With a song accepted: 'F' takes flag bit 3 = SYN (the entry's byte is
//                          a SELECTOR, its pushed byte comes from the engine; never on the mark
//                          or a LEVEL entry), and 'G' takes bit 2 = SEQ (the engine runs, from
//                          entry 0, at the 'G'; bit 1 on a2/glue-repeat's own glue, moved to bit 2
//                          when the USB LIVE run took bit 1). A feed with SYN entries needs SEQ;
//                          SEQ with LIVE is refused. With no 'M' (every program before 12-21)
//                          every refusal is as before: bit 3 / bit 2 refused.
//   '?'                    'K' t0..t7 FLH FLL IMGCK STATUS RUNST ck   (15 bytes; ck makes the 13
//                          bytes after 'K' plus ck sum to 0). t_i as sent (bit 7: the pacing
//                          pin; bit 6: the GEN pin). FL = the accepted feed length,
//                          IMGCK = the accepted load's checksum byte, STATUS = st_or, RUNST =
//                          {feed_mark, fifo_ovf, late, img_ok, table_ok, loop, ended, live}.
//                          ⚠ During a live run the readback can interleave with forwarded RX
//                          bytes (no byte is lost; their order is): read it after a run ends.
//
// ⛔ THE GLUE JUDGES ONLY ITS OWN FRAMES (checksums, the table and feed checks). Whether the chip
// ran the protocol right is judged by the PC / the peer, as in pe_fpga_core.
`default_nettype none
module pe_bench_core #(
    // ⛔⛔ THE BOARD'S CLOCK, IN Hz, AND NO DEFAULT (Wilson 11-03, as pe_fpga_core): from
    // fpga/board.yaml through build.tcl, or the sim's fpga_clock.vh. 0 does not elaborate.
    parameter integer CLK_HZ   = 0,
    parameter integer BAUD     = 115200,
    parameter integer UART_DIV = (CLK_HZ + BAUD / 2) / BAUD,   // 521 at 60 MHz
    // a line held low this long is "enter the loader" -- 20 ms, as pe_fpga_core
    parameter integer BRK_MS   = 20,
    parameter integer BRK_CYC  = CLK_HZ / 1000 * BRK_MS,
    // TEST KNOB (simulation must-fires, fpga/sim/run_bench_core.py). 0 in every real build;
    // build.tcl never sets it.
    //   1  board pin 7 (AA21) driven while a run is live, whatever its table entry says
    //   2  every pad driven with the load byte while the chip loads
    //   3  'R' / 'F' checksums ignored
    //   4  the table check disabled (an IN on chip pin 8..11 is accepted)
    //   5  (12-21) the content engine advances a frame on every LOW voice byte (pe_bench_song)
    parameter integer MF       = 0
) (
    input  wire       clk,          // CLK_HZ
    input  wire       rst_n,        // synchronous to clk, active low
    input  wire       uart_rx,      // from the PC (already synchronised by the top)
    output wire       uart_tx,      // to the PC
    output wire [5:0] led,
    // the 8 board pins, index 0..7 = J11 B20, J11 A20, AA20, AB21, AB18, AA18, AB22, AA21
    input  wire [7:0] pad_in,       // the pad, raw
    output wire [7:0] pad_oe,       // 1 = drive the pad with pad_o (registered)
    output wire [7:0] pad_o
);
  //: the pads follow the chip's pins this many cycles late, in every mode (one register)
  localparam integer PAD_OUT_LAT = 1;
  //: the feed buffer: 1024 entries x 37 bits ({syn, lvl, mark, off[23:0], tag[1:0], byte}) = a
  //: RAMB36 (1K x 36) + 1 bit on a 7-series part (12-21: bit 36 = SYN, the content engine's).
  //: 1024 is the spec's "1024 entries is enough"; 10BASE-T's frame
  //: needs ~71 (69 bytes fed + the queue's priming), see fpga/sim/bench_feed.py.
  localparam integer FEED_N    = 1024;
  localparam integer FEED_AW   = 10;
  //: test/host_feed.vh's byte push: 2 x (2 + 3 + HF_HOLD-3) = 14 cycles with HF_HOLD = 5
  localparam integer PUSH_CYC  = 14;
  //: GEN: a LEVEL entry's slot in the schedule (the feeder takes 3 cycles to fetch the next entry)
  localparam integer LVL_CYC   = 4;
  //: host_feed.vh waits 3 cycles after PROG drops before the first push (CDC3)
  localparam integer FIRST_OFF = 3;
  //: as pe_fpga_core: cycles after the run's end before the status trailer, so the status frame
  //: that follows the last payload frame (24 cycles) is decoded first
  localparam integer ST_SETTLE = 256;
  localparam [1:0] M_OFF = 2'd0, M_IN = 2'd1, M_PP = 2'd2, M_OD = 2'd3;
  //: board pin 3 = AB21 (SD CMD): the board's R80 4.7k pull-up -- PP refused there
  localparam integer PAD_AB21 = 3;
  //: PACE: a counted fall needs the synchronised pacing line high this many cycles before it
  localparam integer PACE_MINHI = 8;
  //: LIVE (12-25): the 'P' command's staging buffer
  localparam integer PQ_N = 16;

  // ⛔ NO CLOCK, NO BUILD (as pe_fpga_core)
  generate if (CLK_HZ <= 0) begin : g_need_clk_hz
    CLK_HZ_must_come_from_fpga_board_yaml u_missing ();
  end endgenerate

  // ================================================================ loader
  // the store's size from the one encoder (F1.5), read into THIS module's scope (pe_fpga_core)
`undef PE_STORE_FILLER_VH
`include "test/store_filler.vh"
  localparam integer SB   = PE_STORE_BYTES;
  localparam integer SB_W = $clog2(SB);
  reg  [7:0] lbuf [0:SB-1];
  reg        hold;          // level: chip in reset (listening / ended / never started)
  reg        go_ld;         // pulse: 'G' -- run the load sequence from lbuf, then release

  localparam [2:0] L_RST = 3'd0, L_PROG = 3'd1, L_PTR = 3'd2, L_PTR0 = 3'd3,
                   L_BYTE = 3'd4, L_DONE = 3'd5, L_HOLD = 3'd6, L_RBK = 3'd7;
  reg         go_rb;        // pulse: 'B' -- reset the chip, then hold it in load mode (READBACK)
  reg         rb_mode;      // the sequence running is a readback's
  reg  [2:0]  lst;
  reg  [7:0]  lcnt;
  reg  [SB_W:0] laddr;
  reg  [2:0]  lph;
  reg         chip_rst_n, prog, ptr, wr;
  reg  [7:0]  ldata;
  reg         loading;
  reg         rel_q;        // released by THIS load (PROG fell), cleared by hold / a new load
  // ⭐ THE RELEASE: the edge at which PROG falls (the first L_DONE cycle) -- offset 0
  wire        rel = !hold && !go_ld && (lst == L_DONE) && prog;

  always @(posedge clk) begin
    if (!rst_n) begin
      lst <= L_HOLD; lcnt <= 8'd0; laddr <= {(SB_W+1){1'b0}}; lph <= 3'd0;
      chip_rst_n <= 1'b0; prog <= 1'b0; ptr <= 1'b0; wr <= 1'b0;
      ldata <= 8'hFF; loading <= 1'b1; rel_q <= 1'b0; rb_mode <= 1'b0;
    end else if (hold) begin
      lst <= L_HOLD; chip_rst_n <= 1'b0; prog <= 1'b0; ptr <= 1'b0;
      wr <= 1'b0; ldata <= 8'hFF; loading <= 1'b1; rel_q <= 1'b0; rb_mode <= 1'b0;
    end else if (go_ld || go_rb) begin
      lst <= L_RST; lcnt <= 8'd0; chip_rst_n <= 1'b0; rb_mode <= go_rb && !go_ld;
      prog <= 1'b0; ptr <= 1'b0; wr <= 1'b0; ldata <= 8'hFF; loading <= 1'b1; rel_q <= 1'b0;
    end else begin
      lcnt <= lcnt + 8'd1;
      case (lst)
        L_RST:  if (lcnt == 8'd15) begin chip_rst_n <= 1'b1; end
                else if (lcnt == 8'd17) begin prog <= 1'b1; lst <= rb_mode ? L_RBK : L_PROG; lcnt <= 8'd0; end
        L_PROG: if (lcnt == 8'd3) begin ptr <= 1'b1; lst <= L_PTR;  lcnt <= 8'd0; end
        L_PTR:  if (lcnt == 8'd3) begin ptr <= 1'b0; lst <= L_PTR0; lcnt <= 8'd0; end
        L_PTR0: if (lcnt == 8'd3) begin lst <= L_BYTE; lph <= 3'd0; laddr <= {(SB_W+1){1'b0}}; end
        L_BYTE: begin
          lph <= lph + 3'd1;
          case (lph)
            3'd0: ldata <= lbuf[laddr[SB_W-1:0]];
            3'd2: wr <= 1'b1;
            3'd5: wr <= 1'b0;
            3'd6: begin
              lph <= 3'd0;
              if (laddr == SB - 1) begin lst <= L_DONE; lcnt <= 8'd0; end
              laddr <= laddr + 1'b1;
            end
            default: ;
          endcase
        end
        L_DONE: begin
          prog <= 1'b0; ldata <= 8'hFF;
          if (prog) rel_q <= 1'b1;                 // == `rel`
          if (lcnt == 8'd4) loading <= 1'b0;       // byte held >= 4 cycles past WR
        end
        L_HOLD: ;                                  // left only by `go_ld` / `go_rb` (hold low)
        // READBACK: PROG high, no PTR, no WR -- the chip streams its store as kind-7 frames;
        // `loading` stays 1 (the status OR and the run's payload path ignore the frames). Left
        // by `hold` (the 512th byte, or a BREAK).
        L_RBK:  ;
      endcase
    end
  end

  // ================================================================= table
  reg  [5:0] tbl [0:7];      // {mode[1:0], pin[3:0]} per board pin; OFF = 0
  reg        table_ok;       // a table has been accepted since the last load
  reg        pace_on;        // PACE: the accepted table names a pacing pin (edge-paced feed)
  reg  [2:0] pace_pin;       //       ... this board pin
  reg        gen_on;         // GEN: the accepted table names a generator pin (bit 6) ...
  reg  [2:0] gen_pin;        //      ... this board pin
  reg        gen;            // the generator's level (LEVEL feed entries)
  // ⛔ THE ONLY PAD ENABLE: released by this glue's load, chip out of reset, a table accepted
  wire       run_ok = rel_q && chip_rst_n && table_ok;

  // ================================================================== chip
  wire [7:0] uo_out, uio_out, uio_oe;
  // ui[7] PROG, [6] WR (load) / PUSH (run), [5] PTR (load) / tag[1] (run), [4:1] nibble,
  // [0] tag[0]. The feeder's terms are 0 whenever the chip is not released (cleared by go_ld).
  reg        p_wr;
  reg  [3:0] p_nib;
  reg  [1:0] p_tag;
  wire [7:0] ui_in = {prog, wr | p_wr, ptr | p_tag[1], p_nib, p_tag[0]};

  // the outside world on each uio pin: the load byte while loading; then the IN / OD board pin
  // routed to it (raw), else 1 (the pull-up)
  reg  [7:0] src_v, src_lv;
  integer si, sn;
  always @(*) begin
    for (sn = 0; sn < 8; sn = sn + 1) begin
      src_v[sn] = 1'b0; src_lv[sn] = 1'b1;
      for (si = 0; si < 8; si = si + 1)
        if ((tbl[si][5:4] == M_IN || tbl[si][5:4] == M_OD || tbl[si][5:4] == M_PP) &&
            tbl[si][3:0] == sn) begin                    // PP on a uio pin: fed back (12-11)
          src_v[sn] = 1'b1; src_lv[sn] = pad_in[si];
        end
    end
  end
  wire [7:0] ext    = loading ? ldata : ((src_v & src_lv) | ~src_v);
  wire [7:0] uio_in = (uio_oe & uio_out) | (~uio_oe & ext);

  // ⭐ THE CHIP IS SIZED FOR THIS BOARD'S CLOCK (as pe_fpga_core)
  tt_um_protocol_emulator #(.CLK_PERIOD_PS(1000000000 / (CLK_HZ / 1000))) chip (
      .ui_in(ui_in), .uo_out(uo_out),
      .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
      .ena(1'b1), .clk(clk), .rst_n(chip_rst_n)
  );

  // ================================================================== pads
  // power-up 0 (the FPGA's INIT after configuration) and reset 0: released from the first cycle
  reg  [7:0] pad_oe_q = 8'h00, pad_o_q = 8'h00;
  reg  [7:0] oe_d, o_d;
  reg  [1:0] pm;
  reg  [3:0] pp;
  reg        p_uo, p_uio, p_hi, cv, ce;
  integer    pi;
  always @(*) begin
    for (pi = 0; pi < 8; pi = pi + 1) begin
      pm    = tbl[pi][5:4];
      pp    = tbl[pi][3:0];
      p_uo  = pp[3] & ~pp[2];                    // 8..11 -> uo_out[pp[1:0]]
      p_uio = ~pp[3];                            // 0..7  -> uio[pp[2:0]]
      p_hi  = (pp == 4'd12);                     // 12 -> HI (the table allows PP only)
      cv    = p_hi ? 1'b1 : p_uo ? uo_out[pp[1:0]] : uio_out[pp[2:0]];
      ce    = (p_uo || p_hi) ? 1'b1 : uio_oe[pp[2:0]];
      oe_d[pi] = run_ok && (p_uo || p_uio || p_hi) &&
                 ((pm == M_PP && ce) || (pm == M_OD && p_uio && ce && !cv));
      o_d[pi]  = (pm == M_PP) ? cv : 1'b0;
      // ---- must-fire knobs (MF = 0 in every real build) ----
      // GEN (12-14): the generator pin is driven push-pull with `gen` while the run is live;
      // its table entry is IN, so the pad (read back) is also the routed uio input
      if (gen_on && gen_pin == pi) begin oe_d[pi] = run_ok; o_d[pi] = gen; end
      if (MF == 1 && pi == 7 && rel_q && chip_rst_n) begin oe_d[pi] = 1'b1; o_d[pi] = uo_out[0]; end
      if (MF == 2 && loading && chip_rst_n)         begin oe_d[pi] = 1'b1; o_d[pi] = ldata[pi]; end
    end
  end
  always @(posedge clk) begin
    if (!rst_n) begin pad_oe_q <= 8'h00; pad_o_q <= 8'h00; end
    else        begin pad_oe_q <= oe_d;  pad_o_q <= o_d;   end
  end
  assign pad_oe = pad_oe_q;
  assign pad_o  = pad_o_q;

  // =============================================================== host rx
  wire       ser_d = uo_out[4], ser_s = uo_out[5], ser_v = uo_out[6];
  reg [11:0] fsh;
  reg [3:0]  fcnt;
  reg        v_q;
  reg        f_ok;
  reg [11:0] frame;
  always @(posedge clk) begin
    f_ok <= 1'b0;
    if (!rst_n) begin
      fsh <= 12'd0; fcnt <= 4'd0; v_q <= 1'b0;
    end else begin
      v_q <= ser_v;
      if (ser_v && ser_s) begin
        fsh  <= {ser_d, fsh[11:1]};
        fcnt <= fcnt + 4'd1;
      end
      if (!ser_v && v_q) begin
        if (fcnt == 4'd12) begin f_ok <= 1'b1; frame <= fsh; end
        fcnt <= 4'd0;
      end
    end
  end
  wire       f_marker = frame[11];
  wire [2:0] f_kind   = frame[10:8];
  wire [7:0] f_data   = frame[7:0];

  // ================================================================ UART rx
  reg  [15:0] rdiv;
  reg  [3:0]  rbit;
  reg  [7:0]  rsh;
  reg         rbusy, rx_q, rx_v;
  reg  [7:0]  rx_b;
  always @(posedge clk) begin
    rx_v <= 1'b0;
    rx_q <= uart_rx;
    if (!rst_n) begin
      rbusy <= 1'b0; rx_q <= 1'b1;
    end else if (!rbusy) begin
      if (rx_q && !uart_rx) begin
        rbusy <= 1'b1; rbit <= 4'd0; rdiv <= UART_DIV + UART_DIV / 2 - 1;
      end
    end else if (rdiv != 16'd0) begin
      rdiv <= rdiv - 16'd1;
    end else if (rbit != 4'd8) begin
      rsh <= {uart_rx, rsh[7:1]}; rbit <= rbit + 4'd1; rdiv <= UART_DIV - 1;
    end else begin
      rbusy <= 1'b0;
      if (uart_rx) begin rx_v <= 1'b1; rx_b <= rsh; end
    end
  end

  reg  [23:0] lowc;
  wire        brk = !uart_rx && lowc == BRK_CYC - 1;
  always @(posedge clk) begin
    if (!rst_n || uart_rx) lowc <= 24'd0;
    else if (lowc != BRK_CYC) lowc <= lowc + 24'd1;
  end

  // ============================================================ the commands
  localparam [4:0] C_IDLE = 5'd0, C_LH2 = 5'd1, C_LDATA = 5'd2, C_LCK = 5'd3,
                   C_R = 5'd4, C_RCK = 5'd5, C_FL1 = 5'd6, C_FL2 = 5'd7,
                   C_FE = 5'd8, C_FCK = 5'd9, C_G = 5'd10,
                   C_P1 = 5'd11, C_PD = 5'd12, C_PCK = 5'd13,
                   // (12-21) 'M': the song
                   C_MH = 5'd14, C_MSC = 5'd15, C_MNH = 5'd16, C_ME = 5'd17, C_MCK = 5'd18;
  reg  [4:0]  cs;
  reg         brk_armed;     // a BREAK since the last good load: A5 starts a load frame
  reg  [SB_W:0] lidx;
  reg  [7:0]  lsum;
  reg         img_ok;
  reg  [7:0]  img_ck;
  reg         live;          // a 'G' run is on (not ended, no BREAK since)
  reg         lmode;         // (12-25) the run is a LIVE one ('G' bit 1): 'P' accepted, the stream escaped
  // (12-25) 'P': the staging buffer, written here; the feeder pushes it (pq_req != pq_ack)
  reg  [1:0]  pst_tag  [0:PQ_N-1];
  reg  [7:0]  pst_byte [0:PQ_N-1];
  reg  [7:0]  pn, psum;
  reg  [7:0]  pq_i;          // the pair index: counts all n (only the first PQ_N are kept)
  reg         pb, pbad;
  reg  [4:0]  pq_n;
  reg         pq_req;        // toggled here when a 'P' is accepted
  wire        pq_ack_w;      // the feeder's copy (toggled when its pushes are out)
  wire        pq_busy = (pq_req != pq_ack_w);
  reg         rp_esc;        // the reply goes out escaped (FE first): a LIVE 'P' reply
  reg         loop;
  reg         ended;
  reg         g_start;       // pulse, with go_ld: the feeder re-arms, st_or clears
  reg         rbk_on;        // 'B': a store readback is running
  reg  [SB_W:0] rbk_cnt;     //      store bytes forwarded so far
  reg  [7:0]  rbk_sum;       //      their sum (the trailer is its negation)
  // 'B' (12-14): the store's readback frames (kind 7), only while a readback runs
  wire        f_rbk  = f_ok && !f_marker && f_kind == 3'd7 && rbk_on && lst == L_RBK;
  // replies: one byte ('K' / 'E'), or the readback / trailer sequences (below)
  reg         rp_req;
  reg  [7:0]  rp_data;
  reg         rb_req;
  // 'R'
  reg  [7:0]  rstg [0:7];
  reg  [2:0]  ridx;
  reg  [7:0]  rsum;
  // 'F'
  reg  [15:0] flen, feed_len;
  reg  [7:0]  fsum;
  reg         fbad, feed_mark, last_mark;
  reg  [2:0]  fe_b;          // byte within the entry
  reg  [15:0] fe_kk;         // entry index, full width (for n > FEED_N)
  reg  [23:0] fe_off;
  // the LOOP POINT (12-11): the one entry flagged lp in the accepted feed (0 / 0 when none)
  reg                f_lp_seen;
  reg  [FEED_AW-1:0] f_lp_idx, lp_idx;
  reg  [23:0]        f_lp_off, lp_off;
  reg  [1:0]  fe_tag;
  reg         fe_mark;
  reg         fe_lvl;        // a LEVEL entry (GEN, 12-14)
  reg         fe_syn;        // (12-21) a SYN entry: its byte is a selector for the content engine
  reg         f_syn_seen, feed_syn;   // ... the feed being received / the accepted feed has one
  reg  [24:0] prev_end;
  reg         fw_en;
  reg  [FEED_AW-1:0] fw_a;
  reg  [36:0] fw_d;
  // 'M' (12-21): the song, parsed straight into the content engine's RAMs
  reg  [7:0]  msum;
  reg         mbad;
  reg  [1:0]  mh_i;          // header byte (AH, AL, NS) / NH NL byte
  reg  [15:0] m_amp;
  reg  [7:0]  m_ns;
  reg  [11:0] m_si;          // scene byte index
  reg  [15:0] m_n;
  reg  [15:0] m_ei;          // entry index
  reg  [2:0]  m_eb;          // byte within the entry
  reg  [55:0] m_e;           // the entry's bytes so far
  reg         song_ok;       // an accepted 'M' since the last load
  reg  [8:0]  song_len;
  reg  [15:0] song_amp;
  reg  [4:0]  song_ns;
  reg         seq;           // the live run uses the content engine ('G' bit 2)
  reg         sng_we, scr_we;
  reg  [7:0]  sng_wa, scr_wa, scr_wd;
  reg  [52:0] sng_wd;
  wire        end_req;       // from the feeder: a once-run's end (after ST_SETTLE)

  // ⭐ THE TABLE CHECK (spec §2a), over the staged entries -- combinational, read at the checksum
  reg         tbl_bad;
  reg         r_pace;        // the staged table names a pacing pin (bit 7) ...
  reg  [2:0]  r_pace_pin;    // ... this one
  reg         r_gen;         // the staged table names a GEN pin (bit 6) ...
  reg  [2:0]  r_gen_pin;     // ... this one
  integer     ta, tb2;
  always @(*) begin
    tbl_bad = 1'b0; r_pace = 1'b0; r_pace_pin = 3'd0; r_gen = 1'b0; r_gen_pin = 3'd0;
    for (ta = 0; ta < 8; ta = ta + 1) begin
      if (rstg[ta][6]) begin                                                       // GEN
        if (rstg[ta][5:4] != M_IN || rstg[ta][3] || ta == PAD_AB21) tbl_bad = 1'b1; // IN on uio, not AB21
        if (r_gen) tbl_bad = 1'b1;                                                 // two GEN pins
        r_gen = 1'b1; r_gen_pin = ta[2:0];
      end
      if (rstg[ta][7]) begin                                                       // PACE
        if (r_pace) tbl_bad = 1'b1;                                                // two pacing pins
        r_pace = 1'b1; r_pace_pin = ta[2:0];
      end
      if (rstg[ta][5:4] != M_OFF && rstg[ta][3:2] == 2'b11 &&
          !(rstg[ta][5:4] == M_PP && rstg[ta][3:0] == 4'd12)) tbl_bad = 1'b1;     // 13..15; 12 PP only
      if ((rstg[ta][5:4] == M_IN || rstg[ta][5:4] == M_OD) && rstg[ta][3]) tbl_bad = 1'b1; // 8..11: no input path
      if (rstg[ta][5:4] == M_PP && ta == PAD_AB21) tbl_bad = 1'b1;                 // AB21: pull-up
      for (tb2 = ta + 1; tb2 < 8; tb2 = tb2 + 1)
        if (rstg[ta][5:4] != M_OFF && rstg[tb2][5:4] != M_OFF && !rstg[ta][3] &&
            rstg[ta][3:0] == rstg[tb2][3:0]) tbl_bad = 1'b1;   // two board pins on one uio pin
    end
    if (MF == 4) tbl_bad = 1'b0;
  end
  wire        ck_ign = (MF == 3);

  integer ci;
  always @(posedge clk) begin
    go_ld <= 1'b0; go_rb <= 1'b0; g_start <= 1'b0; rp_req <= 1'b0; rb_req <= 1'b0; fw_en <= 1'b0;
    rp_esc <= 1'b0;
    sng_we <= 1'b0; scr_we <= 1'b0;
    if (!rst_n) begin
      cs <= C_IDLE; hold <= 1'b1; brk_armed <= 1'b0; img_ok <= 1'b0; img_ck <= 8'h00;
      lmode <= 1'b0; pq_req <= 1'b0; pq_n <= 5'd0;
      live <= 1'b0; loop <= 1'b0; ended <= 1'b0; table_ok <= 1'b0; pace_on <= 1'b0; pace_pin <= 3'd0;
      gen_on <= 1'b0; gen_pin <= 3'd0; rbk_on <= 1'b0; rbk_cnt <= {(SB_W+1){1'b0}}; rbk_sum <= 8'd0;
      feed_len <= 16'd0; feed_mark <= 1'b0; lp_idx <= {FEED_AW{1'b0}}; lp_off <= 24'd0;
      feed_syn <= 1'b0; song_ok <= 1'b0; seq <= 1'b0; song_len <= 9'd1; song_amp <= 16'd0;
      song_ns <= 5'd0;
      for (ci = 0; ci < 8; ci = ci + 1) tbl[ci] <= 6'd0;
    end else if (brk) begin
      // a BREAK: the chip held at once (a live run stops, pads OFF), the loader listens
      cs <= C_IDLE; hold <= 1'b1; brk_armed <= 1'b1; live <= 1'b0; rbk_on <= 1'b0; lmode <= 1'b0;
    end else begin
      if (end_req && live && !loop) begin
        hold <= 1'b1; live <= 1'b0; ended <= 1'b1;
      end
      // 'B': count the store bytes forwarded; after the last, hold the chip and send the sum
      if (f_rbk) begin
        rbk_cnt <= rbk_cnt + 1'b1; rbk_sum <= rbk_sum + f_data;
        if (rbk_cnt == SB - 1) begin
          rbk_on <= 1'b0; hold <= 1'b1;
          rp_req <= 1'b1; rp_data <= 8'h00 - (rbk_sum + f_data);
        end
      end
      if (rx_v) begin
        case (cs)
          C_IDLE: begin
            if (rx_b == 8'hA5 && brk_armed) cs <= C_LH2;
            else if (rx_b == "R") begin
              if (live) begin rp_req <= 1'b1; rp_data <= "E"; end
              else begin cs <= C_R; ridx <= 3'd0; rsum <= 8'd0; end
            end else if (rx_b == "F") begin
              if (live) begin rp_req <= 1'b1; rp_data <= "E"; end
              else begin cs <= C_FL1; fsum <= 8'd0; fbad <= 1'b0; end
            end else if (rx_b == "M") begin                            // (12-21) the song
              if (live) begin rp_req <= 1'b1; rp_data <= "E"; end
              else begin
                cs <= C_MH; mh_i <= 2'd0; msum <= 8'd0; mbad <= 1'b0;
                song_ok <= 1'b0;                                       // the RAMs are overwritten
              end
            end else if (rx_b == "G") cs <= C_G;
            else if (rx_b == "P") begin                                 // (12-25) a LIVE push
              if (live && lmode && !pq_busy) begin cs <= C_P1; psum <= 8'd0; pbad <= 1'b0; end
              else begin rp_req <= 1'b1; rp_data <= "E"; rp_esc <= lmode; end
            end
            else if (rx_b == "?" && !(live && lmode)) rb_req <= 1'b1;
            else if (rx_b == "B") begin                                 // (12-14) the store's readback
              rp_req <= 1'b1;
              if (live || !img_ok || rbk_on) rp_data <= "E";
              else begin
                rp_data <= "K"; hold <= 1'b0; go_rb <= 1'b1;
                rbk_on <= 1'b1; rbk_cnt <= {(SB_W+1){1'b0}}; rbk_sum <= 8'd0;
              end
            end
            // anything else: ignored (as pe_fpga_core's listener)
          end
          // ---- the loader's frame (pe_fpga_core S_H2 / S_DATA / S_CK) ----
          C_LH2: if (rx_b == 8'h5A) begin cs <= C_LDATA; lidx <= {(SB_W+1){1'b0}}; lsum <= 8'd0; end
                 else cs <= C_IDLE;                 // still armed: the next A5 retries
          C_LDATA: begin
            lbuf[lidx[SB_W-1:0]] <= rx_b; lsum <= lsum + rx_b; lidx <= lidx + 1'b1;
            img_ok <= 1'b0;                         // lbuf is being overwritten
            if (lidx == SB - 1) cs <= C_LCK;
          end
          C_LCK: begin
            rp_req <= 1'b1; cs <= C_IDLE;
            if (lsum + rx_b == 8'd0) begin
              rp_data <= "K"; img_ok <= 1'b1; img_ck <= rx_b; brk_armed <= 1'b0; lmode <= 1'b0;
              // ⛔ A NEW LOAD CLEARS THE TABLE (spec §2b)
              table_ok <= 1'b0; ended <= 1'b0; pace_on <= 1'b0; pace_pin <= 3'd0;
              gen_on <= 1'b0; gen_pin <= 3'd0;
              song_ok <= 1'b0;                      // (12-21) ... and the song
              for (ci = 0; ci < 8; ci = ci + 1) tbl[ci] <= 6'd0;
            end else begin
              rp_data <= "E";
            end
          end
          // ---- 'R': the table ----
          C_R: begin
            rstg[ridx] <= rx_b; rsum <= rsum + rx_b; ridx <= ridx + 3'd1;
            if (ridx == 3'd7) cs <= C_RCK;
          end
          C_RCK: begin
            rp_req <= 1'b1; cs <= C_IDLE;
            if ((rsum + rx_b == 8'd0 || ck_ign) && !tbl_bad) begin
              rp_data <= "K"; table_ok <= 1'b1; pace_on <= r_pace; pace_pin <= r_pace_pin;
              gen_on <= r_gen; gen_pin <= r_gen_pin;
              for (ci = 0; ci < 8; ci = ci + 1) tbl[ci] <= rstg[ci][5:0];
            end else begin
              rp_data <= "E";                       // nothing applied
            end
          end
          // ---- 'F': the feed ----
          C_FL1: begin flen[15:8] <= rx_b; fsum <= fsum + rx_b; cs <= C_FL2; end
          C_FL2: begin
            flen[7:0] <= rx_b; fsum <= fsum + rx_b;
            fe_kk <= 16'd0; fe_b <= 3'd0; prev_end <= FIRST_OFF; last_mark <= 1'b0;
            f_lp_seen <= 1'b0; f_lp_idx <= {FEED_AW{1'b0}}; f_lp_off <= 24'd0; f_syn_seen <= 1'b0;
            if ({flen[15:8], rx_b} > FEED_N) fbad <= 1'b1;
            cs <= ({flen[15:8], rx_b} == 16'd0) ? C_FCK : C_FE;
          end
          C_FE: begin
            fsum <= fsum + rx_b; fe_b <= fe_b + 3'd1;
            case (fe_b)
              3'd0: fe_off[23:16] <= rx_b;
              3'd1: fe_off[15:8]  <= rx_b;
              3'd2: fe_off[7:0]   <= rx_b;
              3'd3: begin
                fe_tag <= rx_b[1:0]; fe_mark <= rx_b[7]; fe_lvl <= rx_b[5];
                // bit 3 (12-21): SYN, only with an accepted song, never on the mark / a LEVEL entry
                fe_syn <= rx_b[3];
                if (rx_b[3]) f_syn_seen <= 1'b1;
                if (rx_b[4] || rx_b[2] || (rx_b[3] && (!song_ok || rx_b[7] || rx_b[5]))) fbad <= 1'b1;
                if (rx_b[5] && rx_b[7]) fbad <= 1'b1;                    // a level entry is not the mark
                if (rx_b[6]) begin                                       // the loop point
                  if (rx_b[7] || f_lp_seen) fbad <= 1'b1;                // not on the mark; one only
                  f_lp_seen <= 1'b1; f_lp_idx <= fe_kk[FEED_AW-1:0]; f_lp_off <= fe_off;
                end
                if (rx_b[7] && fe_kk != flen - 16'd1) fbad <= 1'b1;    // a mark is the last entry
                if ({1'b0, fe_off} < prev_end) fbad <= 1'b1;            // overlapping / too early
              end
              default: begin                                           // 3'd4: the byte
                fe_b <= 3'd0;
                if (fe_kk < FEED_N) begin
                  fw_en <= 1'b1; fw_a <= fe_kk[FEED_AW-1:0];
                  fw_d  <= {fe_syn, fe_lvl, fe_mark, fe_off, fe_tag, rx_b};
                end
                prev_end <= {1'b0, fe_off} + (fe_lvl ? LVL_CYC : PUSH_CYC);
                last_mark <= fe_mark;
                fe_kk <= fe_kk + 16'd1;
                if (fe_kk == flen - 16'd1) cs <= C_FCK;
              end
            endcase
          end
          C_FCK: begin
            rp_req <= 1'b1; cs <= C_IDLE;
            if ((fsum + rx_b == 8'd0 || ck_ign) && !fbad) begin
              rp_data <= "K"; feed_len <= flen; feed_mark <= last_mark && (flen != 16'd0);
              lp_idx <= f_lp_idx; lp_off <= f_lp_seen ? f_lp_off : 24'd0;
              feed_syn <= f_syn_seen && (flen != 16'd0);
            end else begin
              rp_data <= "E"; feed_len <= 16'd0; feed_mark <= 1'b0;   // ⚠ the feed is EMPTY
              lp_idx <= {FEED_AW{1'b0}}; lp_off <= 24'd0; feed_syn <= 1'b0;
            end
          end
          // ---- 'P' (12-25): n, then n x (tag, byte), then ck ----
          C_P1: begin
            pn <= rx_b; psum <= psum + rx_b; pq_i <= 8'd0; pb <= 1'b0;
            if (rx_b == 8'd0 || rx_b > PQ_N) pbad <= 1'b1;
            cs <= (rx_b == 8'd0) ? C_PCK : C_PD;
          end
          C_PD: begin
            psum <= psum + rx_b; pb <= ~pb;
            if (!pb) begin
              if (pq_i < PQ_N) pst_tag[pq_i[3:0]] <= rx_b[1:0];
              if (rx_b[7:2] != 6'd0) pbad <= 1'b1;
            end else begin
              if (pq_i < PQ_N) pst_byte[pq_i[3:0]] <= rx_b;
              pq_i <= pq_i + 8'd1;
              if (pq_i == pn - 8'd1) cs <= C_PCK;                        // every pair consumed
            end
          end
          C_PCK: begin
            rp_req <= 1'b1; rp_esc <= 1'b1; cs <= C_IDLE;
            if ((psum + rx_b == 8'd0 || ck_ign) && !pbad && live && lmode && !pq_busy) begin
              rp_data <= "K"; pq_n <= pn[4:0]; pq_req <= ~pq_req;
            end else begin
              rp_data <= "E";                                          // nothing pushed
            end
          end
          // ---- 'G': one run ----
          C_G: begin
            rp_req <= 1'b1; cs <= C_IDLE;
            // (12-25) bit 1 = LIVE; (12-21) bit 2 = SEQ: only with an accepted song, never with LIVE;
            // a feed with SYN entries needs it
            if (img_ok && table_ok && rx_b[7:3] == 5'd0 && (!rx_b[0] || (feed_mark && !pace_on)) &&
                (!rx_b[1] || (!rx_b[0] && feed_len == 16'd0 && !pace_on)) &&
                (!rx_b[2] || (song_ok && !rx_b[1])) && (rx_b[2] || !feed_syn)) begin
              rp_data <= "K"; hold <= 1'b0; go_ld <= 1'b1; g_start <= 1'b1;
              live <= 1'b1; loop <= rx_b[0]; ended <= 1'b0; lmode <= rx_b[1]; seq <= rx_b[2];
            end else begin
              rp_data <= "E";
            end
          end
          // ---- 'M' (12-21): the song -> pe_bench_song's RAMs ----
          C_MH: begin                                    // AH AL NS
            msum <= msum + rx_b; mh_i <= mh_i + 2'd1;
            case (mh_i)
              2'd0: m_amp[15:8] <= rx_b;
              2'd1: m_amp[7:0]  <= rx_b;
              default: begin
                m_ns <= rx_b; m_si <= 12'd0; mh_i <= 2'd0;
                if (rx_b > 8'd16) mbad <= 1'b1;
                cs <= (rx_b == 8'd0) ? C_MNH : C_MSC;
              end
            endcase
          end
          C_MSC: begin                                   // NS x 16 scene bytes
            msum <= msum + rx_b; m_si <= m_si + 12'd1;
            if (m_si < 12'd256) begin scr_we <= 1'b1; scr_wa <= m_si[7:0]; scr_wd <= rx_b; end
            if (m_si == {m_ns, 4'd0} - 12'd1) begin cs <= C_MNH; mh_i <= 2'd0; end
          end
          C_MNH: begin                                   // NH NL
            msum <= msum + rx_b; mh_i <= mh_i + 2'd1;
            if (mh_i == 2'd0) m_n[15:8] <= rx_b;
            else begin
              m_n[7:0] <= rx_b; m_ei <= 16'd0; m_eb <= 3'd0;
              if ({m_n[15:8], rx_b} == 16'd0 || {m_n[15:8], rx_b} > 16'd256) mbad <= 1'b1;
              cs <= ({m_n[15:8], rx_b} == 16'd0) ? C_MCK : C_ME;
            end
          end
          C_ME: begin                                    // N x 8 entry bytes
            msum <= msum + rx_b; m_eb <= m_eb + 3'd1;
            m_e <= {m_e[47:0], rx_b};
            if (m_eb == 3'd7) begin
              // m_e[55:0] = flags scene inc2 inc1 inc0 dur2 dur1 (dur0 = rx_b)
              if (m_e[55:49] != 7'd0 || m_e[47:44] != 4'd0 || m_e[39] ||
                  {m_e[15:0], rx_b} == 24'd0 ||
                  (m_ns != 8'd0 && {4'd0, m_e[43:40]} >= m_ns)) mbad <= 1'b1;
              if (m_ei < 16'd256) begin
                sng_we <= 1'b1; sng_wa <= m_ei[7:0];
                sng_wd <= {m_e[48], m_e[43:40], m_e[39:16], m_e[15:0], rx_b};
              end
              m_ei <= m_ei + 16'd1;
              if (m_ei == m_n - 16'd1) cs <= C_MCK;
            end
          end
          C_MCK: begin
            rp_req <= 1'b1; cs <= C_IDLE;
            if ((msum + rx_b == 8'd0 || ck_ign) && !mbad) begin
              rp_data <= "K"; song_ok <= 1'b1; song_len <= m_n[8:0]; song_amp <= m_amp;
              song_ns <= m_ns[4:0];
            end else begin
              rp_data <= "E";                                          // ⚠ no song
            end
          end
          default: cs <= C_IDLE;
        endcase
      end
    end
  end

  // ============================================================ the feeder
  reg  [36:0] fmem [0:FEED_N-1];
  reg  [36:0] fb_q;
  reg  [FEED_AW-1:0] fb_ra;
  always @(posedge clk) begin
    if (fw_en) fmem[fw_a] <= fw_d;
    fb_q <= fmem[fb_ra];
  end

  localparam [3:0] F_IDLE = 4'd0, F_PF1 = 4'd1, F_PF2 = 4'd2, F_ARMD = 4'd3, F_WAIT = 4'd4,
                   F_PUSH = 4'd5, F_LP1 = 4'd6, F_LP2 = 4'd7, F_SETTLE = 4'd8, F_DONE = 4'd9,
                   F_LVL = 4'd10, F_PQ = 4'd11;
  reg  [3:0]  fs;
  reg  [3:0]  fph;
  reg  [39:0] rt;            // cycles since the release: after the release edge P0 it holds 1,
                             // so at edge Pk its (old) value is k
  reg  [39:0] base;          // loop: the start of the current pass
  reg  [36:0] cur, nxt;
  reg  [10:0] fidx;
  reg         late;          // sticky: a push went out after its cycle
  reg  [15:0] npush;         // bytes pushed this run
  reg  [15:0] nlvl;          // LEVEL entries applied this run (GEN)
  reg  [8:0]  settle;
  reg         pq_ack;        // (12-25) toggled when a 'P''s pushes are out
  reg  [4:0]  pidx;          //         the entry being pushed
  assign pq_ack_w = pq_ack;
  // MF 6 (must-fire M_BENCH_LIVE_TAG): a LIVE push loses its tag (every byte on tag 0)
  reg         end_q;
  // PACE: the falls of the pacing pin since the release, and the cycle (rt's old value) the glue
  // counted the latest one at. Edge 0 = the release (rt 0).
  (* ASYNC_REG = "TRUE" *) reg pc_s1, pc_s2;
  reg  [3:0]  pc_hi;         // cycles pc_s2 has been high, saturating at PACE_MINHI
  reg  [11:0] ecnt;
  reg  [39:0] e_t;
  wire        pc_fall = pace_on && rel_q && !pc_s2 && (pc_hi == PACE_MINHI);
  always @(posedge clk) begin
    pc_s1 <= pad_in[pace_pin];
    pc_s2 <= pc_s1;
    if (!rst_n || !pc_s2) pc_hi <= 4'd0;
    else if (pc_hi != PACE_MINHI) pc_hi <= pc_hi + 4'd1;
    if (!rst_n || rel) begin
      ecnt <= 12'd0; e_t <= 40'd0;
    end else if (pc_fall) begin
      if (ecnt != 12'hFFF) ecnt <= ecnt + 12'd1;
      e_t <= rt;
    end
  end
  // the current entry: time-paced, `base + off`; edge-paced, {N, d} = off: d cycles after fall N
  wire [11:0] cur_en = cur[33:22];
  wire        e_wait = pace_on && (ecnt < cur_en);          // its edge not seen yet
  wire        e_lost = pace_on && (ecnt > cur_en);          // a later edge came first: push now, late
  wire [39:0] due = !pace_on ? base + {16'd0, cur[33:10]}
                  : e_lost   ? 40'd0 : e_t + {28'd0, cur[21:10]};
  assign end_req = end_q;

  // (12-21) THE CONTENT ENGINE (module pe_bench_song, below): a SYN entry's (bit 36) pushed byte is
  // the engine's for its selector (cur[7:0]); every other entry's is its own byte, as before.
  // The byte is taken at the push's start (high nibble out, low nibble kept in pb_lo), and the
  // push's side effect (a frame advance, a scene latch) is applied one cycle later (syn_go).
  wire [7:0]  syn_b;
  wire [7:0]  pbyte = cur[36] ? syn_b : cur[7:0];
  reg  [3:0]  pb_lo;
  reg         syn_go;
  reg  [7:0]  syn_sel;
  pe_bench_song #(.MF(MF)) u_song (
      .clk(clk), .rst_n(rst_n), .start(g_start), .song_len(song_len), .amp(song_amp),
      .sc_n(song_ns), .sng_we(sng_we), .sng_wa(sng_wa), .sng_wd(sng_wd),
      .scr_we(scr_we), .scr_wa(scr_wa), .scr_wd(scr_wd),
      .sel(cur[7:0]), .byte_o(syn_b), .go(syn_go), .go_sel(syn_sel));

  always @(posedge clk) begin
    rt <= rt + 40'd1;
    end_q <= 1'b0;
    syn_go <= 1'b0;
    if (!rst_n || brk || g_start) begin
      fs <= g_start ? F_PF1 : F_IDLE; fb_ra <= {FEED_AW{1'b0}}; fidx <= 11'd0;
      base <= 40'd0; fph <= 4'd0; p_wr <= 1'b0; p_nib <= 4'd0; p_tag <= 2'd0;
      settle <= 9'd0; npush <= 16'd0; nlvl <= 16'd0; gen <= 1'b0;
      if (!rst_n || g_start) late <= 1'b0;
      pq_ack <= !rst_n ? 1'b0 : pq_req;                        // a pending 'P' is dropped
      pidx <= 5'd0;
    end else begin
      if (rel) rt <= 40'd1;
      case (fs)
        F_IDLE: ;
        F_PF1:  fs <= F_PF2;                                   // fb_q <= fmem[0] at this edge
        F_PF2:  begin cur <= fb_q; fs <= (feed_len == 16'd0) ? F_DONE : F_ARMD; end
        F_ARMD: if (rel) fs <= F_WAIT;
        F_WAIT: begin
          if (cur[34]) begin                                   // the mark
            if (loop) begin
              // the next pass: entry L at the mark's cycle (base + mark - off_L + off_L)
              base <= due - {16'd0, lp_off}; fb_ra <= lp_idx; fidx <= {1'b0, lp_idx}; fs <= F_LP1;
            end else if (!e_wait && rt >= due) begin
              fs <= F_SETTLE; settle <= 9'd0;                  // the once-run's end
            end
          end else if (!e_wait && rt >= due) begin
            if (rt != due) late <= 1'b1;
            if (cur[35]) begin                                 // GEN: a LEVEL entry, no push
              gen <= cur[0];
              fph <= 4'd1; fs <= F_LVL;
            end else begin
              p_nib <= pbyte[7:4]; p_tag <= cur[9:8];          // HIGH NIBBLE FIRST, tag with it
              pb_lo <= pbyte[3:0];                             // (= cur[3:0] unless SYN)
              syn_go <= cur[36] && seq; syn_sel <= cur[7:0];   // (12-21) the engine's side effect
              fph <= 4'd1; fs <= F_PUSH;
            end
            fb_ra <= fidx[FEED_AW-1:0] + 1'b1;                 // prefetch the next entry
          end
        end
        F_LP1:  fs <= F_LP2;
        F_LP2:  begin cur <= fb_q; fs <= F_WAIT; end
        F_PUSH: begin
          fph <= fph + 4'd1;
          case (fph)
            4'd2:  p_wr <= 1'b1;
            4'd3:  nxt <= fb_q;
            4'd5:  p_wr <= 1'b0;
            4'd7:  p_nib <= pb_lo;
            4'd9:  p_wr <= 1'b1;
            4'd12: p_wr <= 1'b0;
            4'd13: begin
              fph <= 4'd0; npush <= npush + 16'd1;
              if ({5'd0, fidx} + 16'd1 >= feed_len) fs <= F_DONE;   // exhausted, no mark
              else begin cur <= nxt; fidx <= fidx + 11'd1; fs <= F_WAIT; end
            end
            default: ;
          endcase
        end
        // GEN: the next entry lands in fb_q two edges after the prefetch; LVL_CYC = 4 >= 3
        F_LVL: begin
          fph <= fph + 4'd1;
          if (fph == 4'd2) begin
            fph <= 4'd0; nlvl <= nlvl + 16'd1;
            if ({5'd0, fidx} + 16'd1 >= feed_len) fs <= F_DONE;
            else begin cur <= fb_q; fidx <= fidx + 11'd1; fs <= F_WAIT; end
          end
        end
        F_SETTLE: begin
          settle <= settle + 9'd1;
          if (settle == ST_SETTLE - 1) begin end_q <= 1'b1; fs <= F_DONE; end
        end
        // (12-25) LIVE: a 'P''s pushes, in order, with F_PUSH's shape (14 cycles a byte)
        F_DONE: if (lmode && live && pq_busy) begin
          pidx <= 5'd0; p_nib <= pst_byte[0][7:4]; p_tag <= (MF == 6) ? 2'd0 : pst_tag[0];
          fph <= 4'd1; fs <= F_PQ;
        end
        F_PQ: begin
          fph <= fph + 4'd1;
          case (fph)
            4'd2:  p_wr <= 1'b1;
            4'd5:  p_wr <= 1'b0;
            4'd7:  p_nib <= pst_byte[pidx[3:0]][3:0];
            4'd9:  p_wr <= 1'b1;
            4'd12: p_wr <= 1'b0;
            4'd13: npush <= npush + 16'd1;
            4'd14: begin
              if (pidx + 5'd1 >= pq_n) begin
                pq_ack <= ~pq_ack; fph <= 4'd0; fs <= F_DONE;
              end else begin
                pidx <= pidx + 5'd1; fph <= 4'd1;
                p_nib <= pst_byte[pidx[3:0] + 4'd1][7:4];
                p_tag <= (MF == 6) ? 2'd0 : pst_tag[pidx[3:0] + 4'd1];
              end
            end
            default: ;
          endcase
        end
        default: fs <= F_IDLE;
      endcase
    end
  end

  // ======================================================== status (st_or)
  reg  [7:0]  st_or;
  reg         st_err;
  reg         ovf;           // sticky: the PC FIFO overflowed (set in the FIFO below)
  always @(posedge clk) begin
    if (!rst_n || g_start) begin st_or <= 8'd0; st_err <= 1'b0; end
    else if (f_ok && f_marker && !loading) begin
      st_or <= st_or | f_data;
      if (|f_data[7:1]) st_err <= 1'b1;
    end
  end

  // ========================================== the glue's own bytes to the PC
  // ONE sequencer: a 'K' / 'E' reply (1 byte), the run's trailer ('S', st_or), the readback (15
  // bytes). A chip byte that arrives while it runs waits in `pend` (payload frames are >= 24
  // cycles apart, the longest sequence is 15 cycles, so one slot is enough).
  reg         tr_req;
  reg         rp_pend, rb_pend;
  reg  [7:0]  rp_q;
  reg         rp_escq;       // (12-25) the pending reply goes out escaped (FE first)
  // (12-25) LIVE escapes: a chip payload byte FE (sent FE FE) or a bus-reset notice (FE 01)
  reg         ev_pend;
  reg  [7:0]  ev_q, e2_q;
  wire        f_note  = f_ok && !f_marker && f_kind == 3'd5 && !loading;
  wire        lv      = lmode && live;
  wire        f_fe    = f_ok && !f_marker && f_kind <= 3'd4 && !loading && f_data == 8'hFE;
  // MF 5 (must-fire M_BENCH_LIVE_NOTICE): the notice is not forwarded
  wire        f_esc   = lv && (f_fe || (f_note && MF != 5));
  localparam [2:0] Q_IDLE = 3'd0, Q_ONE = 3'd1, Q_TR = 3'd2, Q_RB = 3'd3, Q_E2 = 3'd4;
  reg  [2:0]  sq;
  reg  [3:0]  sq_i;
  reg  [7:0]  sq_sum;
  reg         sq_push;
  reg  [7:0]  sq_byte;
  wire        sq_take_tr = (sq == Q_IDLE) && !ev_pend && !rp_pend && tr_req;
  always @(posedge clk) begin
    if (!rst_n) tr_req <= 1'b0;
    else if (end_req && live && !loop) tr_req <= 1'b1;
    else if (sq_take_tr) tr_req <= 1'b0;
  end
  wire [7:0]  runst = {feed_mark, ovf, late, img_ok, table_ok, loop, ended, live};
  reg  [7:0]  rb_byte;
  always @(*) begin
    case (sq_i)
      4'd0:  rb_byte = "K";
      4'd1:  rb_byte = {pace_on && pace_pin == 3'd0, gen_on && gen_pin == 3'd0, tbl[0]};
      4'd2:  rb_byte = {pace_on && pace_pin == 3'd1, gen_on && gen_pin == 3'd1, tbl[1]};
      4'd3:  rb_byte = {pace_on && pace_pin == 3'd2, gen_on && gen_pin == 3'd2, tbl[2]};
      4'd4:  rb_byte = {pace_on && pace_pin == 3'd3, gen_on && gen_pin == 3'd3, tbl[3]};
      4'd5:  rb_byte = {pace_on && pace_pin == 3'd4, gen_on && gen_pin == 3'd4, tbl[4]};
      4'd6:  rb_byte = {pace_on && pace_pin == 3'd5, gen_on && gen_pin == 3'd5, tbl[5]};
      4'd7:  rb_byte = {pace_on && pace_pin == 3'd6, gen_on && gen_pin == 3'd6, tbl[6]};
      4'd8:  rb_byte = {pace_on && pace_pin == 3'd7, gen_on && gen_pin == 3'd7, tbl[7]};
      4'd9:  rb_byte = feed_len[15:8];
      4'd10: rb_byte = feed_len[7:0];
      4'd11: rb_byte = img_ck;
      4'd12: rb_byte = st_or;
      4'd13: rb_byte = runst;
      default: rb_byte = 8'h00 - sq_sum;                   // 14: the checksum
    endcase
  end
  always @(posedge clk) begin
    sq_push <= 1'b0;
    if (!rst_n) begin
      sq <= Q_IDLE; rp_pend <= 1'b0; rb_pend <= 1'b0; ev_pend <= 1'b0; rp_escq <= 1'b0;
    end else begin
      if (rp_req) begin rp_pend <= 1'b1; rp_q <= rp_data; rp_escq <= rp_esc; end
      if (rb_req) rb_pend <= 1'b1;
      if (f_esc) begin ev_pend <= 1'b1; ev_q <= f_fe ? 8'hFE : 8'h01; end
      case (sq)
        Q_IDLE:
          if (ev_pend) begin                                       // the chip's order first
            sq_push <= 1'b1; sq_byte <= 8'hFE; e2_q <= ev_q; sq <= Q_E2;
            ev_pend <= f_esc;
          end else if (rp_pend) begin
            sq_push <= 1'b1; rp_pend <= rp_req;                    // a new one may land now
            if (rp_escq) begin sq_byte <= 8'hFE; e2_q <= rp_q; sq <= Q_E2; end
            else sq_byte <= rp_q;
          end else if (tr_req) begin
            sq <= Q_TR; sq_i <= 4'd0;
          end else if (rb_pend) begin
            rb_pend <= rb_req; sq <= Q_RB; sq_i <= 4'd0; sq_sum <= 8'd0;
          end
        Q_TR: begin
          sq_push <= 1'b1; sq_byte <= (sq_i == 4'd0) ? "S" : st_or; sq_i <= sq_i + 4'd1;
          if (sq_i == 4'd1) sq <= Q_IDLE;
        end
        Q_RB: begin
          sq_push <= 1'b1; sq_byte <= rb_byte; sq_i <= sq_i + 4'd1;
          if (sq_i != 4'd0) sq_sum <= sq_sum + rb_byte;
          if (sq_i == 4'd14) sq <= Q_IDLE;
        end
        Q_E2: begin sq_push <= 1'b1; sq_byte <= e2_q; sq <= Q_IDLE; end   // an escape's second byte
        default: sq <= Q_IDLE;
      endcase
    end
  end

  // ============================================================== the FIFO
  reg [7:0]  fifo [0:1023];
  reg [9:0]  wp, rp;
  // ⭐ 12-11: EVERY lane's payload (kind = the lane, 0..4), not lane 0's only: CAN receives on
  // CAN_LANE (1), RS-485's receive lane is 1. A parked lane pushes nothing, so a lane-0 program's
  // stream is unchanged. (A glue change: the switchboard needs a REBUILD.)
  // (12-25) in a LIVE run a payload byte FE goes out as an escape (the sequencer's FE FE)
  wire       f_lane  = f_ok && !f_marker && f_kind <= 3'd4 && !loading && !(lv && f_data == 8'hFE);
  wire       f_chip  = f_lane || f_rbk;
  reg        pend_v;
  reg [7:0]  pend_d;
  wire       c_push  = !sq_push && (pend_v || f_chip);
  wire [7:0] c_byte  = pend_v ? pend_d : f_data;
  wire       f_push  = sq_push || c_push;
  wire [7:0] f_in    = sq_push ? sq_byte : c_byte;
  wire       f_empty = (wp == rp);
  wire       f_full  = ((wp + 10'd1) == rp);
  reg  [7:0] f_q;
  reg        tx_go;
  wire       tx_busy;
  always @(posedge clk) begin
    tx_go <= 1'b0;
    if (!rst_n) begin
      wp <= 10'd0; rp <= 10'd0; ovf <= 1'b0; pend_v <= 1'b0;
    end else begin
      // a chip byte that loses the slot to the sequencer, or arrives behind a pending one
      if (f_chip && (sq_push || pend_v)) begin pend_v <= 1'b1; pend_d <= f_data; end
      else if (c_push && pend_v) pend_v <= 1'b0;
      if (f_push) begin
        if (f_full) ovf <= 1'b1;
        else begin fifo[wp] <= f_in; wp <= wp + 10'd1; end
      end
      if (!f_empty && !tx_busy && !tx_go) begin
        f_q <= fifo[rp]; rp <= rp + 10'd1; tx_go <= 1'b1;
      end
    end
  end

  // =============================================================== UART tx
  reg [9:0]  tsh;
  reg [3:0]  tbits;
  reg [15:0] tdiv;
  reg        tx_out;
  reg        tx_arm;
  assign tx_busy = (tbits != 4'd0) || tx_arm;
  assign uart_tx = tx_out;
  always @(posedge clk) begin
    if (!rst_n) begin
      tbits <= 4'd0; tdiv <= 16'd0; tx_out <= 1'b1; tx_arm <= 1'b0;
    end else begin
      if (tx_go) tx_arm <= 1'b1;
      if (tx_arm && tbits == 4'd0) begin
        tsh <= {1'b1, f_q, 1'b0}; tbits <= 4'd10; tdiv <= 16'd0; tx_arm <= 1'b0;
      end else if (tbits != 4'd0) begin
        if (tdiv == 16'd0) begin
          tx_out <= tsh[0]; tsh <= {1'b1, tsh[9:1]};
        end
        if (tdiv == UART_DIV - 1) begin
          tdiv <= 16'd0; tbits <= tbits - 4'd1;
        end else tdiv <= tdiv + 16'd1;
      end
    end
  end

  // ================================================================= LEDs
  reg [24:0] hb;
  reg        rx_tog;
  always @(posedge clk) begin
    if (!rst_n) begin hb <= 25'd0; rx_tog <= 1'b0; end
    else begin
      hb <= hb + 25'd1;
      if (f_push) rx_tog <= ~rx_tog;
    end
  end
  // {byte to the PC, FIFO overflow, chip status error, pads live, table accepted, heartbeat}
  assign led = {rx_tog, ovf, st_err, run_ok, table_ok, hb[24] | !run_ok};
endmodule
`default_nettype wire

// pe_bench_song -- THE GLUE'S CONTENT ENGINE (12-21, a2/glue-repeat): the bytes of SYN feed
// entries, for a melody on the I2S lane and synced light scenes on the DMX lane, from ONE loop.
//
// ⭐ WHY THE BYTES AND NOT THE TIMES: both lanes are timed by the CHIP (I2S pops one byte every 312
// cycles forever; DMX 41 bytes every 119,808 cycles forever), so the push TIMES are the recorded
// AV schedule's in every pass (pe_bench_core's LOOP replays it, unchanged). A note or a light
// change is a change of push BYTES only: no lane's cadence can move at a boundary.
//
// A SYN entry's byte field is a SELECTOR (pe_bench_core, 'F' flag bit 3):
//   0000_00ab  voice: the current sample's high (a = 0) or low (a = 1) byte; b = 1: one audio
//              frame ends after this push (the frame's R_lo) -- the ADVANCE
//   1100_0000  the DMX start code 00, and the pending scene is LATCHED for this frame
//   1000_cccc  channel c of the latched scene (0 when the scene >= sc_n)
// THE VOICE: a 24-bit phase accumulator square wave. Per frame acc += inc; the sample is
// +amp while acc[23] = 0, -amp while 1, 0 on a REST entry. The phase runs on across entries (no
// reset at a note: no click). THE SONG: entries {rest, scene[3:0], inc[23:0], dur[23:0]}, entry e
// lasts dur_e frames exactly; after the last the walk wraps to entry 0 (a seamless repeat).
// Everything resets at `start` ('G' with SEQ): entry 0, acc 0, scene 0.
//
// `byte_o` is combinational from `sel` and the state (the feeder registers it at the push's
// start); `go` (one cycle, after that) applies the push's side effect (advance / latch) from
// `go_sel`. The next push is >= PUSH_CYC (14) cycles later; an entry load takes 2.
// (in pe_bench_core.v, so every build / gate that reads the glue's one file has it)
`default_nettype none
module pe_bench_song #(
    // MUST-FIRE (fpga/sim/run_glue_song.py), 0 in every real build: 5 = the ADVANCE on every LOW
    // byte (sel bit 0) instead of the frame's last (bit 1): two frames a frame -- RED by design
    parameter integer MF = 0
) (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        start,         // pulse: 'G' -- entry 0, acc 0, scene 0
    input  wire [8:0]  song_len,      // 1..256 accepted entries
    input  wire [15:0] amp,           // the square's amplitude (two's complement sample +amp / -amp)
    input  wire [4:0]  sc_n,          // accepted scenes 0..16
    // the parser's write ports
    input  wire        sng_we,
    input  wire [7:0]  sng_wa,
    input  wire [52:0] sng_wd,        // {rest, scene[3:0], inc[23:0], dur[23:0]}
    input  wire        scr_we,
    input  wire [7:0]  scr_wa,        // {scene[3:0], channel[3:0]}
    input  wire [7:0]  scr_wd,
    // the feeder
    input  wire [7:0]  sel,           // the current entry's selector (its byte field)
    output wire [7:0]  byte_o,
    input  wire        go,            // pulse: a SYN push went out with selector go_sel
    input  wire [7:0]  go_sel
);
  // both tables are sized by their 8-bit write address ports (sng_wa, scr_wa)
  localparam integer TBL_AW = 8;
  reg  [52:0] sng [0:(1<<TBL_AW)-1];
  reg  [7:0]  scr [0:(1<<TBL_AW)-1];
  reg  [52:0] s_q;
  reg  [7:0]  s_ra;
  always @(posedge clk) begin
    if (sng_we) sng[sng_wa] <= sng_wd;
    if (scr_we) scr[scr_wa] <= scr_wd;
    s_q <= sng[s_ra];
  end

  reg  [7:0]  e_idx;
  reg  [23:0] e_inc, e_left, acc;
  reg         e_rest;
  reg  [3:0]  e_scene;          // the playing entry's scene (pending until a frame start)
  reg  [3:0]  sc_cur;           // the scene latched for the DMX frame on the wire
  reg  [1:0]  e_ld;             // entry load: 2 = s_ra set, 1 = s_q valid (latch), 0 = idle

  // ---- the byte (combinational) ----
  wire [15:0] smp = e_rest ? 16'h0000 : (acc[23] ? (16'h0000 - amp) : amp);
  wire [7:0]  scb = ({1'b0, sc_cur} < sc_n) ? scr[{sc_cur, sel[3:0]}] : 8'h00;
  assign byte_o = !sel[7] ? (sel[0] ? smp[7:0] : smp[15:8])
                : sel[6]  ? 8'h00 : scb;

  wire        adv  = go && !go_sel[7] && ((MF == 5) ? go_sel[0] : go_sel[1]);
  wire        lat  = go && go_sel[7] && go_sel[6];
  wire [7:0]  e_nx = ({1'b0, e_idx} + 9'd1 >= song_len) ? 8'd0 : e_idx + 8'd1;

  always @(posedge clk) begin
    if (!rst_n) begin
      e_idx <= 8'd0; e_inc <= 24'd0; e_left <= 24'd0; acc <= 24'd0; e_rest <= 1'b1;
      e_scene <= 4'd0; sc_cur <= 4'd0; e_ld <= 2'd0; s_ra <= 8'd0;
    end else if (start) begin
      e_idx <= 8'd0; acc <= 24'd0; sc_cur <= 4'd0; s_ra <= 8'd0; e_ld <= 2'd2;
    end else begin
      if (e_ld == 2'd2) e_ld <= 2'd1;
      else if (e_ld == 2'd1) begin
        e_rest <= s_q[52]; e_scene <= s_q[51:48]; e_inc <= s_q[47:24]; e_left <= s_q[23:0];
        e_ld <= 2'd0;
      end
      if (adv) begin
        acc <= acc + e_inc;
        if (e_left == 24'd1) begin e_idx <= e_nx; s_ra <= e_nx; e_ld <= 2'd2; end
        else e_left <= e_left - 24'd1;
      end
      if (lat) sc_cur <= e_scene;
    end
  end
endmodule
`default_nettype wire
