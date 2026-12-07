/* tb_t0.v -- Track 0: the chip against independent protocol PEERS (one bench, one peer
 * per run). The runners (test/run_swd.py, test/run_jtag.py, test/run_ps2.py) build the
 * images and judge every line below; the bench drives, records and dumps, it judges
 * nothing. Each peer is written from its protocol's standard, not from the chip's
 * program: it reacts only to the chip's PINS.
 *
 *   +IMG=<hex>    the image            +NCYC=<n>   cycles recorded after run entry
 *   +FN=<n> +F0=<hh> .. +F15=<hh>      host feed: TX queue 0 cycles through these n bytes
 *   +DUMP=<file>  one byte per cycle for sigrok (channels per peer, below)
 *   +PEER=<n>:
 *     1  SWD TARGET (ADIv5 SW-DP). SWCLK = uo_out[1], SWDIO = uio[2]. Line reset (>= 50
 *        ones), the JTAG-to-SWD sequence E79Eh after one, a second line reset, then a
 *        request (start, APnDP, RnW, A[2:3], parity, stop, park). A valid DP read of
 *        address 0 is answered: ACK OK (001) on the rise after the turnaround, DPIDR
 *        (+ID=<hex>, default 2BA01477) LSB first, its parity; SWDIO released after.
 *        Anything else locks the target out until the next line reset (no response).
 *        The target changes SWDIO AT the SWCLK rise (+TDLY=<n> cycles later).
 *        +BADPAR=1 sends the wrong parity bit. Dump: bit0 SWCLK, bit1 SWDIO.
 *     2  JTAG TAP (IEEE 1149.1). TCK = uo_out[1], TMS = uo_out[2], TDI = uo_out[3],
 *        TDO = uio[0]. The 16-state controller; TMS / TDI sampled on TCK rising, TDO
 *        changed on TCK falling, driven only in Shift-DR / Shift-IR. Test-Logic-Reset
 *        selects IDCODE (+ID=<hex>, default 4BA00477); +BYPASS=1 selects BYPASS instead
 *        (a 1-bit register capturing 0). Dump: bit0 TCK, bit1 TMS, bit2 TDI, bit3 TDO.
 *     3  PS/2 DEVICE (a keyboard). CLK = uio[4], DATA = uio[5], open-drain (pulled low
 *        or released). Sends +PN=<n> frames of +P0.. +P7 (start 0, 8 data LSB first,
 *        odd parity, stop 1), clock half period +PH=<cycles> (default 2400: 12.5 kHz),
 *        DATA changed in the middle of CLK high; frame +PBAD=<i> carries a wrong parity
 *        bit. Dump: bit0 CLK, bit1 DATA.
 *     4  MDIO PHY (IEEE 802.3 clause 22). MDC = uo_out[1], MDIO = uio[2]. A frame starts
 *        at the first 0 after >= 32 ones: ST 01, OP (10 read, 01 write), PHYAD, REGAD, TA,
 *        16 data bits, MSB first, all sampled on MDC rising. Answers PHYAD +PHYAD=<n>
 *        (default 3): a read drives TA's second bit 0 and the data, each changed AT the MDC
 *        rise (802.3 allows 0 ns), released after; a write stores the data. Registers: 2 =
 *        0141h (PHY ID), 16 = 0000h until written. Dump: bit0 MDC, bit1 MDIO.
 *     5  SPI FLASH, any mode (+SMODE=0..3: CPOL = bit 1, CPHA = bit 0). SCK = uo_out[1],
 *        MOSI = uo_out[2], CS = uo_out[3], MISO = uio[0]. CS low starts a command, sampled
 *        MSB first on the mode's sampling edge; 9Fh (READ JEDEC ID) is answered with
 *        +JID=<hex> (default EF4018, three bytes) MSB first on the shifting edge, then
 *        ones; any other command is not answered. MISO released at CS high.
 *        Dump: bit0 SCK, bit1 MOSI, bit2 MISO, bit3 CS.
 *     6  I2C TARGET (UM10204), a 24C02-style memory at 7-bit address +I2CA=<hex> (default
 *        50). SCL = uio[1], SDA = uio[2], both open-drain. START / STOP / repeated START
 *        from the bus; a write's first data byte sets the pointer; a read sends mem[ptr++]
 *        MSB first until the master NACKs. ACK only its own address. SDA changed only
 *        after SCL falls. +STRETCH=<n>: after each ACK clock it holds SCL low n cycles (a
 *        clock stretch). mem[10h..11h] = 5B E2. Dump: bit0 SCL, bit1 SDA (resolved).
 *     9  SMBus / PMBus DEVICE with PEC (SMBus 3.x), 7-bit address +SMBA=<hex> (default 40).
 *        SCL = uio[1], SDA = uio[2], open-drain. Its PEC is its own CRC-8 (x^8 + x^2 + x + 1,
 *        MSB first, init 0) over EVERY byte of the transaction since START -- addresses,
 *        the repeated START's address included. WRITE WORD (command 21h, VOUT_COMMAND): it
 *        ACKs the PEC byte only if it equals its CRC (NACK otherwise). READ WORD (command
 *        8Bh, READ_VOUT): sends 0CCCh low byte first, then its PEC (+BADPEC=1: inverted).
 *        Prints SMB <c> W <cmd> <word> <pec> <ok> / SMB <c> R <cmd> <word> <pec sent>.
 *        Dump: bit0 SCL, bit1 SDA (resolved).
 *     7  A REFERENCE 1PPS SOURCE on uio[3]: rises at cycle +XPPS=<c> (default 2000) and
 *        stays high 6000 cycles; nothing else. For the IRIG-B / 1PPS outputs (uo_out[1],
 *        uo_out[2]). Dump: bit0 uo_out[1], bit1 uo_out[2], bit2 the reference.
 *     8  NO PEER: the chip's own outputs observed. Dump: bits 0..3 = uo_out[0..3].
 *   +CRCDBG=1   print the CRC unit's state on every change (CRCST lines), for diagnosis
 *   +FEEDHEX=<file> +FN=<n>   instead of +F0..: TX queue 0 cycles through n bytes read
 *        from a $readmemh file (up to 256)
 *
 *   EV <c> <uo_out[3:0]> <uio_oe> <uio_out>    every change of the chip's drive
 *   RX <c> <data> <lane>                         every received byte
 *   CONT <c> <pin>                               chip and peer drive one uio pin to different levels
 *   SWDREQ <c> <req hex> <valid> | SWDSW <c> | SWDLR <c> | SWDRESP <c>
 *   JTAGCAP <c> <state> | PS2TX <c> <byte> <badpar> | MDIO <c> <op> <phy> <reg> <data hex>
 *   SPICMD <c> <command hex> | I2CEV <c> <S|P|ADDR hex|W hex|R hex|NACK>
 *   FLT cfg=<0|1> ovr=<0|1> | DUMPN <samples> | END
 */

`default_nettype none
`timescale 1ns / 1ps

`include "test/imgload.vh"
`include "test/imgpatch.vh"
module tb_t0;

  reg        clk = 0, rst_n = 0, ena = 1;
  reg  [7:0] ui_in = 8'h00;
  reg  [7:0] uio_drv = 8'hFF;
  reg  [7:0] uio_oe_tb = 8'h00;
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [7:0] uio_in;

  wire [7:0] ob_oe  = uio_oe_tb;
  wire [7:0] ob_val = uio_drv;
`include "test/od_bus.vh"

  `include "test/pe_clock.vh"

  always #(PE_CLK_HALF_NS) clk = ~clk;

`include "test/store_filler.vh"
  localparam integer IMG_MAX = PE_STORE_BYTES;
  reg [7:0] img [0:IMG_MAX-1];
  integer   img_bytes;
  reg [8*256-1:0] imgfile, dumpfile;

  localparam integer PIN_PROG = 7;
  localparam integer PIN_PTR  = 5;
  localparam integer PIN_WR   = 6;

  integer i, k, cyc, ncyc, peer, fn, fv, fd, nd, ncont;
  reg [19:0] prev_drv;
  reg [15:0] prev_uio;

`include "test/progress.vh"
`define HF_PAT_N 256
`include "test/host_feed.vh"

  task load_and_run;
    begin
      @(negedge clk);
      ui_in = 8'h00; uio_oe_tb = 8'h00; uio_drv = 8'h00;
      rst_n = 0;
      repeat (4) @(posedge clk);
      @(negedge clk); rst_n = 1;
      @(posedge clk);
      @(negedge clk); ui_in[PIN_PROG] = 1'b1;
      uio_oe_tb = 8'hFF;
      repeat (3) @(posedge clk); @(negedge clk); ui_in[PIN_PTR] = 1'b1; repeat (3) @(posedge clk);
      @(negedge clk); ui_in[PIN_PTR] = 1'b0; repeat (3) @(posedge clk);
      for (i = 0; i < img_bytes; i = i + 1) begin
        @(negedge clk); uio_drv = img[i];
        @(posedge clk); @(posedge clk);
        @(negedge clk); ui_in[PIN_WR] = 1'b1;
        @(posedge clk); @(posedge clk); @(posedge clk);
        @(negedge clk); ui_in[PIN_WR] = 1'b0;
        @(posedge clk);
      end
      // RUN: the peers drive only what they own; everything else is the pull-up
      @(negedge clk); ui_in[PIN_PROG] = 1'b0;
      uio_oe_tb = 8'h00;
      uio_drv   = 8'hFF;
    end
  endtask

  // ---- PEER 1: the SWD target ------------------------------------------------
  reg        sw_prev, sw_mode, sw_ready, sw_seen0, sw_badpar;
  integer    sw_ones, sw_cap, sw_reqn, sw_resp, sw_tdly, sw_pend_at;
  reg [15:0] sw_sh;
  reg [7:0]  sw_req;
  reg [31:0] sw_id;
  reg        sw_pend_oe, sw_pend_v, sw_b;
  integer    sw_ow;

  task swd_drive;               // schedule the target's SWDIO, TDLY cycles from now
    input oe, v;
    begin
      sw_pend_oe = oe; sw_pend_v = v; sw_pend_at = cyc + sw_tdly;
    end
  endtask

  task swd_step;
    reg rise;
    begin
      if (sw_pend_at >= 0 && cyc >= sw_pend_at) begin
        uio_oe_tb[2] = sw_pend_oe; uio_drv[2] = sw_pend_v; sw_pend_at = -1;
      end
      rise = uo_out[1] & ~sw_prev;
      sw_prev = uo_out[1];
      if (rise) begin
        if (sw_resp >= 0) begin
          sw_resp = sw_resp + 1;
          if (sw_resp == 1)       swd_drive(1'b1, 1'b1);           // ACK[0] (OK = 001)
          else if (sw_resp <= 3)  swd_drive(1'b1, 1'b0);           // ACK[1], ACK[2]
          else if (sw_resp <= 35) swd_drive(1'b1, sw_id[sw_resp - 4]);
          else if (sw_resp == 36) swd_drive(1'b1, (^sw_id) ^ sw_badpar);
          else begin
            swd_drive(1'b0, 1'b1);                                  // turnaround: release
            sw_resp = -1;
          end
        end else begin
          sw_b = uio_in[2];
          sw_ow = sw_ones;
          sw_ones = sw_b ? sw_ones + 1 : 0;
          if (sw_cap > 0) begin
            sw_sh = {sw_b, sw_sh[15:1]};
            sw_cap = sw_cap + 1;
            if (sw_cap == 17) begin
              if (sw_sh == 16'hE79E) begin
                sw_mode = 1'b1;
                $display("SWDSW %0d", cyc);
              end
              sw_cap = 0;
            end
          end else if (sw_ow >= 50 && !sw_b) begin
            sw_sh = {sw_b, sw_sh[15:1]};
            sw_cap = 2;
          end
          if (sw_ones == 50) begin
            $display("SWDLR %0d", cyc);
            sw_reqn = -1; sw_seen0 = 1'b0;
            if (sw_mode) sw_ready = 1'b1;
          end
          if (sw_ready && sw_ones < 50) begin
            if (sw_reqn < 0) begin
              if (!sw_b) sw_seen0 = 1'b1;
              else if (sw_seen0) begin
                sw_req = 8'h01; sw_reqn = 1;
              end
            end else begin
              sw_req[sw_reqn] = sw_b;
              sw_reqn = sw_reqn + 1;
              if (sw_reqn == 8) begin
                sw_reqn = -1; sw_seen0 = 1'b0;
                if (sw_req[0] && !sw_req[6] && sw_req[7]
                    && (sw_req[5] == (sw_req[1] ^ sw_req[2] ^ sw_req[3] ^ sw_req[4]))) begin
                  $display("SWDREQ %0d %02x 1", cyc, sw_req);
                  if (sw_req[2] && !sw_req[1] && !sw_req[3] && !sw_req[4]) begin
                    sw_resp = 0;
                    $display("SWDRESP %0d", cyc);
                  end else
                    sw_ready = 1'b0;
                end else begin
                  $display("SWDREQ %0d %02x 0", cyc, sw_req);
                  sw_ready = 1'b0;                 // protocol error: lock out
                end
              end
            end
          end
        end
      end
    end
  endtask

  // ---- PEER 2: the JTAG TAP ---------------------------------------------------
  localparam [3:0] J_TLR = 0, J_RTI = 1, J_SDR = 2, J_CDR = 3, J_SHDR = 4, J_E1DR = 5,
                   J_PDR = 6, J_E2DR = 7, J_UDR = 8, J_SIR = 9, J_CIR = 10, J_SHIR = 11,
                   J_E1IR = 12, J_PIR = 13, J_E2IR = 14, J_UIR = 15;
  reg [3:0]  jt_st;
  reg        jt_prev, jt_bypass_sel, jt_tms, jt_tdi;
  reg [31:0] jt_dr, jt_id;
  reg [3:0]  jt_ir, jt_irsh;
  integer    jt_bypass;

  function [3:0] jt_next;
    input [3:0] s;
    input tms;
    case (s)
      J_TLR:  jt_next = tms ? J_TLR  : J_RTI;
      J_RTI:  jt_next = tms ? J_SDR  : J_RTI;
      J_SDR:  jt_next = tms ? J_SIR  : J_CDR;
      J_CDR:  jt_next = tms ? J_E1DR : J_SHDR;
      J_SHDR: jt_next = tms ? J_E1DR : J_SHDR;
      J_E1DR: jt_next = tms ? J_UDR  : J_PDR;
      J_PDR:  jt_next = tms ? J_E2DR : J_PDR;
      J_E2DR: jt_next = tms ? J_UDR  : J_SHDR;
      J_UDR:  jt_next = tms ? J_SDR  : J_RTI;
      J_SIR:  jt_next = tms ? J_TLR  : J_CIR;
      J_CIR:  jt_next = tms ? J_E1IR : J_SHIR;
      J_SHIR: jt_next = tms ? J_E1IR : J_SHIR;
      J_E1IR: jt_next = tms ? J_UIR  : J_PIR;
      J_PIR:  jt_next = tms ? J_E2IR : J_PIR;
      J_E2IR: jt_next = tms ? J_UIR  : J_SHIR;
      default: jt_next = tms ? J_SDR : J_RTI;     // J_UIR
    endcase
  endfunction

  localparam [3:0] IR_IDCODE = 4'b1110, IR_BYPASS = 4'b1111;

  task jtag_step;
    reg rise, fall;
    begin
      rise = uo_out[1] & ~jt_prev;
      fall = ~uo_out[1] & jt_prev;
      jt_prev = uo_out[1];
      if (rise) begin
        jt_tms = uo_out[2]; jt_tdi = uo_out[3];
        case (jt_st)
          J_CDR: begin
            jt_dr = (jt_ir == IR_IDCODE) ? jt_id : 32'h0;
            $display("JTAGCAP %0d %0d", cyc, jt_ir == IR_IDCODE);
          end
          J_SHDR: jt_dr = (jt_ir == IR_IDCODE) ? {jt_tdi, jt_dr[31:1]} : {31'h0, jt_tdi};
          J_CIR:  jt_irsh = 4'b0001;
          J_SHIR: jt_irsh = {jt_tdi, jt_irsh[3:1]};
          J_UIR:  jt_ir = jt_irsh;
          default: ;
        endcase
        jt_st = jt_next(jt_st, jt_tms);
        if (jt_st == J_TLR) jt_ir = jt_bypass ? IR_BYPASS : IR_IDCODE;
      end
      if (fall) begin
        if (jt_st == J_SHDR) begin
          uio_oe_tb[0] = 1'b1; uio_drv[0] = jt_dr[0];
        end else if (jt_st == J_SHIR) begin
          uio_oe_tb[0] = 1'b1; uio_drv[0] = jt_irsh[0];
        end else
          uio_oe_tb[0] = 1'b0;
      end
    end
  endtask

  // ---- PEER 4: the MDIO PHY -----------------------------------------------------
  reg        md_prev;
  integer    md_ones, md_n, md_resp, md_phy;
  reg [31:0] md_sh;
  reg [15:0] md_reg2, md_reg16, md_out;
  reg [1:0]  md_op;
  reg [4:0]  md_pa, md_ra;

  task mdio_step;
    reg b;
    begin
      if (uo_out[1] & ~md_prev) begin
        b = uio_in[2];
        if (md_resp >= 0) begin                       // a read: drive at this rise
          md_resp = md_resp + 1;
          if (md_resp == 1) begin uio_oe_tb[2] = 1'b1; uio_drv[2] = 1'b0; end      // TA bit 2
          else if (md_resp <= 17) uio_drv[2] = md_out[17 - md_resp];
          else begin uio_oe_tb[2] = 1'b0; md_resp = -1; md_ones = 0; end
        end else if (md_n < 0) begin                  // preamble / idle
          if (!b && md_ones >= 32) begin md_n = 1; md_sh = 32'h0; end
          md_ones = b ? md_ones + 1 : 0;
        end else begin
          md_sh = {md_sh[30:0], b};
          md_n = md_n + 1;
          if (md_n == 14) begin                      // ST(2nd) OP PHYAD REGAD in
            md_op = md_sh[11:10]; md_pa = md_sh[9:5]; md_ra = md_sh[4:0];
            if (md_op == 2'b10 && md_pa == md_phy[4:0]) begin
              md_out = (md_ra == 5'd2) ? md_reg2 : (md_ra == 5'd16) ? md_reg16 : 16'hFFFF;
              $display("MDIO %0d R %0d %0d %04x", cyc, md_pa, md_ra, md_out);
              md_resp = 0; md_n = -1;
            end else if (md_op != 2'b01 || md_pa != md_phy[4:0]) begin
              md_n = -1; md_ones = 0;                // not ours: wait for a preamble
            end
          end else if (md_n == 32) begin              // a write: TA (2) + 16 data bits in
            if (md_ra == 5'd16) md_reg16 = md_sh[15:0];
            $display("MDIO %0d W %0d %0d %04x", cyc, md_pa, md_ra, md_sh[15:0]);
            md_n = -1; md_ones = 0;
          end
        end
      end
      md_prev = uo_out[1];
    end
  endtask

  // ---- PEER 5: the SPI flash (any mode) -----------------------------------------
  reg        sp_sck_prev, sp_cs_prev, sp_cpol, sp_cpha, sp_resp;
  integer    sp_mode, sp_n, sp_k;
  reg [7:0]  sp_cmd;
  reg [23:0] sp_id;

  task spi_step;
    reg sck, cs, lead, trail, samp, shft;
    begin
      sck = uo_out[1]; cs = uo_out[3];
      if (cs && !sp_cs_prev) uio_oe_tb[0] = 1'b0;          // deselect: MISO released
      if (!cs && sp_cs_prev) begin                         // select: a new command
        sp_n = 0; sp_k = 0; sp_cmd = 8'h00; sp_resp = 1'b0;
      end
      lead  = !cs && (sck != sp_sck_prev) && (sp_sck_prev == sp_cpol);
      trail = !cs && (sck != sp_sck_prev) && (sp_sck_prev != sp_cpol);
      samp  = sp_cpha ? trail : lead;
      shft  = sp_cpha ? lead : trail;
      if (shft && sp_resp) begin                           // the next response bit, MSB first
        uio_oe_tb[0] = 1'b1;
        uio_drv[0] = (sp_k < 24) ? sp_id[23 - sp_k] : 1'b1;
        sp_k = sp_k + 1;
      end
      if (samp) begin
        if (sp_n < 8) begin
          sp_cmd = {sp_cmd[6:0], uo_out[2]};
          sp_n = sp_n + 1;
          if (sp_n == 8) begin
            sp_resp = (sp_cmd == 8'h9F);
            $display("SPICMD %0d %02x", cyc, sp_cmd);
          end
        end
      end
      sp_sck_prev = sck; sp_cs_prev = cs;
    end
  endtask

  // ---- PEER 6: the I2C target --------------------------------------------------
  reg        ic_scl_p, ic_sda_p, ic_rd, ic_addr_ok, ic_drv;
  integer    ic_st, ic_n, ic_str, ic_hold, ic_ptr, ic_a7;
  reg [7:0]  ic_sh, ic_out;
  localparam integer IC_MEM_N = 1 << 8;         // the 24C02-style target's memory (not the store)
  reg [7:0]  ic_mem [0:IC_MEM_N-1];
  // ic_st: 0 idle, 1 address, 2 ACK after address, 3 write data, 4 ACK after data,
  //        5 read data out, 6 master's ACK/NACK
  task i2c_step;
    reg scl, sda;
    begin
      scl = (uio_in[1] !== 1'b0); sda = (uio_in[2] !== 1'b0);
      if (ic_hold > 0) begin                      // clock stretch in progress
        ic_hold = ic_hold - 1;
        if (ic_hold == 0) uio_oe_tb[1] = 1'b0;
      end
      if (scl && ic_scl_p && ic_sda_p && !sda) begin           // START (or repeated)
        ic_st = 1; ic_n = 0; ic_sh = 8'h00; uio_oe_tb[2] = 1'b0;
        $display("I2CEV %0d S", cyc);
      end else if (scl && ic_scl_p && !ic_sda_p && sda) begin  // STOP
        ic_st = 0; uio_oe_tb[2] = 1'b0;
        $display("I2CEV %0d P", cyc);
      end else if (scl && !ic_scl_p) begin                     // SCL rising: sample
        if (ic_st == 1 || ic_st == 3) begin
          ic_sh = {ic_sh[6:0], sda}; ic_n = ic_n + 1;
        end else if (ic_st == 6) begin
          if (sda) begin ic_st = 0; $display("I2CEV %0d NACK", cyc); end
          else ic_st = 7;                                       // ACK: next byte
        end
      end else if (!scl && ic_scl_p) begin                     // SCL falling: drive
        if (ic_st == 1 && ic_n == 8) begin
          ic_addr_ok = (ic_sh[7:1] == ic_a7[6:0]); ic_rd = ic_sh[0];
          $display("I2CEV %0d ADDR %02x", cyc, ic_sh);
          if (ic_addr_ok) begin uio_oe_tb[2] = 1'b1; uio_drv[2] = 1'b0; ic_st = 2; end
          else ic_st = 0;
        end else if (ic_st == 3 && ic_n == 8) begin
          $display("I2CEV %0d W %02x", cyc, ic_sh);
          if (ic_ptr < 0) ic_ptr = ic_sh; else begin ic_mem[ic_ptr] = ic_sh; ic_ptr = (ic_ptr + 1) % 256; end
          uio_oe_tb[2] = 1'b1; uio_drv[2] = 1'b0; ic_st = 4;
        end else if (ic_st == 2 || ic_st == 4) begin            // end of our ACK clock
          uio_oe_tb[2] = 1'b0;
          if (ic_str > 0) begin uio_oe_tb[1] = 1'b1; uio_drv[1] = 1'b0; ic_hold = ic_str; end
          if (ic_st == 2 && ic_rd) begin
            ic_st = 5; ic_n = 0; ic_out = ic_mem[ic_ptr];
            $display("I2CEV %0d R %02x", cyc, ic_out);
            ic_ptr = (ic_ptr + 1) % 256;
            uio_oe_tb[2] = !ic_out[7]; uio_drv[2] = 1'b0; ic_n = 1;
          end else begin
            if (ic_st == 2) ic_ptr = -1;                        // a write: the pointer next
            ic_st = 3; ic_n = 0; ic_sh = 8'h00;
          end
        end else if (ic_st == 5) begin
          if (ic_n < 8) begin uio_oe_tb[2] = !ic_out[7 - ic_n]; uio_drv[2] = 1'b0; ic_n = ic_n + 1; end
          else begin uio_oe_tb[2] = 1'b0; ic_st = 6; end        // release for the master's ACK
        end else if (ic_st == 7) begin                          // after the master's ACK
          ic_out = ic_mem[ic_ptr];
          $display("I2CEV %0d R %02x", cyc, ic_out);
          ic_ptr = (ic_ptr + 1) % 256;
          uio_oe_tb[2] = !ic_out[7]; uio_drv[2] = 1'b0; ic_n = 1; ic_st = 5;
        end
      end
      ic_scl_p = scl; ic_sda_p = sda;
    end
  endtask

  // ---- PEER 9: the SMBus / PMBus device with PEC --------------------------------
  reg        sm_scl_p, sm_sda_p, sm_rd;
  integer    sm_st, sm_n, sm_k, sm_a7, sm_badpec;
  reg [7:0]  sm_sh, sm_out, sm_pec, sm_cmd;
  reg [7:0]  sm_bytes [0:7];
  reg [15:0] sm_vout;
  function [7:0] crc8;                       // SMBus PEC: x^8 + x^2 + x + 1, MSB first
    input [7:0] c, d;
    integer b;
    reg [7:0] r;
    begin
      r = c ^ d;
      for (b = 0; b < 8; b = b + 1) r = r[7] ? ((r << 1) ^ 8'h07) : (r << 1);
      crc8 = r;
    end
  endfunction
  // sm_st: 0 idle, 1 address, 2 ACK after address, 3 written byte, 4 ACK after it,
  //        5 read byte out, 6 master's ACK / NACK, 7 next read byte
  task smb_step;
    reg scl, sda;
    begin
      scl = (uio_in[1] !== 1'b0); sda = (uio_in[2] !== 1'b0);
      if (scl && sm_scl_p && sm_sda_p && !sda) begin                   // START or Sr
        if (sm_st == 0 || !sm_rd) ; // keep the transaction's PEC across a repeated START
        sm_st = 1; sm_n = 0; sm_sh = 8'h00; uio_oe_tb[2] = 1'b0;
      end else if (scl && sm_scl_p && !sm_sda_p && sda) begin          // STOP
        sm_st = 0; sm_k = 0; sm_pec = 8'h00; uio_oe_tb[2] = 1'b0;
      end else if (scl && !sm_scl_p) begin                             // SCL rising: sample
        if (sm_st == 1 || sm_st == 3) begin
          sm_sh = {sm_sh[6:0], sda}; sm_n = sm_n + 1;
        end else if (sm_st == 6) begin
          if (sda) sm_st = 0; else sm_st = 7;
        end
      end else if (!scl && sm_scl_p) begin                             // SCL falling: drive
        if (sm_st == 1 && sm_n == 8) begin
          sm_rd = sm_sh[0];
          if (sm_sh[7:1] == sm_a7[6:0]) begin
            sm_pec = crc8(sm_pec, sm_sh); sm_bytes[sm_k] = sm_sh; sm_k = sm_k + 1;
            uio_oe_tb[2] = 1'b1; uio_drv[2] = 1'b0; sm_st = 2;
          end else sm_st = 0;
        end else if (sm_st == 3 && sm_n == 8) begin
          sm_bytes[sm_k] = sm_sh;
          if (sm_k == 4 && sm_bytes[1] == 8'h21) begin                 // the PEC byte
            $display("SMB %0d W %02x %02x%02x %02x %0d", cyc, sm_bytes[1], sm_bytes[3],
                     sm_bytes[2], sm_sh, sm_sh == sm_pec);
            if (sm_sh == sm_pec) begin
              sm_vout = {sm_bytes[3], sm_bytes[2]};
              uio_oe_tb[2] = 1'b1; uio_drv[2] = 1'b0; sm_st = 4;
            end else sm_st = 0;                                        // NACK: released
          end else begin
            if (sm_k == 1) sm_cmd = sm_sh;
            sm_pec = crc8(sm_pec, sm_sh); sm_k = sm_k + 1;
            uio_oe_tb[2] = 1'b1; uio_drv[2] = 1'b0; sm_st = 4;
          end
        end else if (sm_st == 2 || sm_st == 4) begin                    // end of our ACK clock
          uio_oe_tb[2] = 1'b0;
          if (sm_st == 2 && sm_rd) begin
            sm_out = 8'hCC; sm_n = 1; sm_st = 5;                        // READ_VOUT 0CCCh, low first
            sm_pec = crc8(sm_pec, sm_out);
            uio_oe_tb[2] = !sm_out[7]; uio_drv[2] = 1'b0;
          end else begin
            sm_st = 3; sm_n = 0; sm_sh = 8'h00;
          end
        end else if (sm_st == 5) begin
          if (sm_n < 8) begin uio_oe_tb[2] = !sm_out[7 - sm_n]; uio_drv[2] = 1'b0; sm_n = sm_n + 1; end
          else begin uio_oe_tb[2] = 1'b0; sm_st = 6; end
        end else if (sm_st == 7) begin                                 // after the master's ACK
          sm_k = sm_k + 1;
          if (sm_k == 4) begin
            sm_out = 8'h0C; sm_pec = crc8(sm_pec, sm_out);
          end else begin
            $display("SMB %0d R %02x 0ccc %02x", cyc, sm_cmd, sm_pec ^ (sm_badpec ? 8'hFF : 8'h00));
            sm_out = sm_pec ^ (sm_badpec ? 8'hFF : 8'h00);
          end
          uio_oe_tb[2] = !sm_out[7]; uio_drv[2] = 1'b0; sm_n = 1; sm_st = 5;
        end
      end
      sm_scl_p = scl; sm_sda_p = sda;
    end
  endtask

  // ---- PEER 3: the PS/2 device ------------------------------------------------
  reg [7:0] ps_byte [0:7];
  integer   ps_n, ps_h, ps_bad;

  task ps2_frames;            // runs as its own process, on negedges, counted by `cyc`
    integer f, b, t0;
    reg [10:0] fr;
    begin
      for (f = 0; f < ps_n; f = f + 1) begin
        fr = {1'b1, ~(^ps_byte[f]) ^ (f == ps_bad), ps_byte[f], 1'b0};
        $display("PS2TX %0d %0d %0d", cyc, ps_byte[f], f == ps_bad);
        for (b = 0; b < 11; b = b + 1) begin
          // DATA changes in the middle of CLK high, then CLK low for a half period
          uio_oe_tb[5] = ~fr[b]; uio_drv[5] = 1'b0;
          t0 = cyc; while (cyc < t0 + ps_h / 2) @(negedge clk);
          uio_oe_tb[4] = 1'b1; uio_drv[4] = 1'b0;            // CLK falls: host samples
          t0 = cyc; while (cyc < t0 + ps_h) @(negedge clk);
          uio_oe_tb[4] = 1'b0;                                // CLK released (rises)
          t0 = cyc; while (cyc < t0 + ps_h / 2) @(negedge clk);
        end
        uio_oe_tb[5] = 1'b0;                                  // DATA released: idle
        t0 = cyc; while (cyc < t0 + 4 * ps_h) @(negedge clk);
      end
    end
  endtask

  reg run_started = 1'b0;
  integer crcdbg;
  reg [6:0] crc_prev = 7'h7f;
  integer xpps;
  reg [7:0] fbuf [0:HF_PAT-1];
  reg [8*256-1:0] feedhex;
  initial begin : ref_pps
    wait (run_started);
    if (peer == 7) begin
      @(negedge clk);
      uio_oe_tb[3] = 1'b1; uio_drv[3] = 1'b0;          // the reference idles LOW
      while (cyc < xpps) @(negedge clk);
      uio_oe_tb[3] = 1'b1; uio_drv[3] = 1'b1;
      $display("XPPS %0d", cyc);
      while (cyc < xpps + 6000) @(negedge clk);
      uio_drv[3] = 1'b0;
    end
  end
  initial begin : ps2_proc
    wait (run_started);
    if (peer == 3) begin
      repeat (200) @(negedge clk);
      ps2_frames;
    end
  end

  initial begin
    if (!$value$plusargs("IMG=%s", imgfile)) imgfile = "none";
    if (!$value$plusargs("DUMP=%s", dumpfile)) dumpfile = "";
    if (!$value$plusargs("NCYC=%d", ncyc)) ncyc = 2000;
    if (!$value$plusargs("PEER=%d", peer)) peer = 0;
    if (!$value$plusargs("FN=%d", fn)) fn = 0;
    if (!$value$plusargs("TDLY=%d", sw_tdly)) sw_tdly = 0;
    if (!$value$plusargs("BADPAR=%d", fv)) fv = 0;
    sw_badpar = fv[0];
    if (!$value$plusargs("ID=%h", sw_id)) sw_id = (peer == 2) ? 32'h4BA00477 : 32'h2BA01477;
    jt_id = sw_id;
    if (!$value$plusargs("BYPASS=%d", jt_bypass)) jt_bypass = 0;
    if (!$value$plusargs("PHYAD=%d", md_phy)) md_phy = 3;
    if (!$value$plusargs("SMODE=%d", sp_mode)) sp_mode = 0;
    if (!$value$plusargs("I2CA=%h", ic_a7)) ic_a7 = 'h50;
    if (!$value$plusargs("SMBA=%h", sm_a7)) sm_a7 = 'h40;
    if (!$value$plusargs("BADPEC=%d", sm_badpec)) sm_badpec = 0;
    if (!$value$plusargs("STRETCH=%d", ic_str)) ic_str = 0;
    for (i = 0; i < IC_MEM_N; i = i + 1) ic_mem[i] = i[7:0] ^ 8'hA5;
    ic_mem[16] = 8'h5B; ic_mem[17] = 8'hE2;
    sp_cpol = sp_mode[1]; sp_cpha = sp_mode[0];
    if (!$value$plusargs("JID=%h", sp_id)) sp_id = 24'hEF4018;
    if (!$value$plusargs("PN=%d", ps_n)) ps_n = 0;
    if (!$value$plusargs("PH=%d", ps_h)) ps_h = 2400;
    if (!$value$plusargs("PBAD=%d", ps_bad)) ps_bad = -1;
    if (!$value$plusargs("P0=%h", fv)) fv = 0; ps_byte[0] = fv;
    if (!$value$plusargs("P1=%h", fv)) fv = 0; ps_byte[1] = fv;
    if (!$value$plusargs("P2=%h", fv)) fv = 0; ps_byte[2] = fv;
    if (!$value$plusargs("P3=%h", fv)) fv = 0; ps_byte[3] = fv;
    if (!$value$plusargs("P4=%h", fv)) fv = 0; ps_byte[4] = fv;
    if (!$value$plusargs("P5=%h", fv)) fv = 0; ps_byte[5] = fv;
    if (!$value$plusargs("P6=%h", fv)) fv = 0; ps_byte[6] = fv;
    if (!$value$plusargs("P7=%h", fv)) fv = 0; ps_byte[7] = fv;
    $readmemh(imgfile, img);
    `PE_REQUIRE_IMG_LOADED(imgfile)
    `PE_APPLY_IMG_PATCHES(img)
    img_bytes = 0;
    for (i = 0; i < IMG_MAX; i = i + 1)
      if (^img[i] !== 1'bx) img_bytes = i + 1;
    hf_init;
    if (!$value$plusargs("XPPS=%d", xpps)) xpps = 2000;
    if (!$value$plusargs("CRCDBG=%d", crcdbg)) crcdbg = 0;
    if (fn > 0 && $value$plusargs("FEEDHEX=%s", feedhex)) begin
      $readmemh(feedhex, fbuf);
      hf_n(0, fn);
      for (i = 0; i < fn; i = i + 1) hf_put(0, i, fbuf[i]);
    end else if (fn > 0) begin
      hf_n(0, fn);
      if (fn > 0  && $value$plusargs("F0=%h", fv))  hf_put(0, 0, fv);
      if (fn > 1  && $value$plusargs("F1=%h", fv))  hf_put(0, 1, fv);
      if (fn > 2  && $value$plusargs("F2=%h", fv))  hf_put(0, 2, fv);
      if (fn > 3  && $value$plusargs("F3=%h", fv))  hf_put(0, 3, fv);
      if (fn > 4  && $value$plusargs("F4=%h", fv))  hf_put(0, 4, fv);
      if (fn > 5  && $value$plusargs("F5=%h", fv))  hf_put(0, 5, fv);
      if (fn > 6  && $value$plusargs("F6=%h", fv))  hf_put(0, 6, fv);
      if (fn > 7  && $value$plusargs("F7=%h", fv))  hf_put(0, 7, fv);
    end
    load_and_run;
    if (fn > 0) hf_en = 1'b1;
    fd = 0; nd = 0; ncont = 0;
    if (dumpfile != 0) fd = $fopen(dumpfile, "wb");
    sw_prev = uo_out[1]; sw_mode = 1'b0; sw_ready = 1'b0; sw_seen0 = 1'b0;
    sw_ones = 0; sw_cap = 0; sw_reqn = -1; sw_resp = -1; sw_pend_at = -1; sw_sh = 16'h0;
    jt_prev = uo_out[1]; jt_st = J_TLR; jt_ir = jt_bypass ? IR_BYPASS : IR_IDCODE;
    jt_dr = 32'h0; jt_irsh = 4'h0;
    md_prev = uo_out[1]; md_ones = 0; md_n = -1; md_resp = -1;
    md_reg2 = 16'h0141; md_reg16 = 16'h0000;
    sp_sck_prev = uo_out[1]; sp_cs_prev = uo_out[3]; sp_n = 0; sp_k = 0; sp_resp = 1'b0;
    ic_scl_p = 1'b1; ic_sda_p = 1'b1; ic_st = 0; ic_n = 0; ic_hold = 0; ic_ptr = 0;
    sm_scl_p = 1'b1; sm_sda_p = 1'b1; sm_st = 0; sm_n = 0; sm_k = 0; sm_pec = 8'h00; sm_rd = 1'b0;
    cyc = 0;
    run_started = 1'b1;
    prev_drv = {uo_out[3:0], uio_oe, uio_out};
    for (k = 0; k < ncyc; k = k + 1) begin
      @(posedge clk); cyc = cyc + 1;
      @(negedge clk);
      if ({uo_out[3:0], uio_oe, uio_out} !== prev_drv)
        $display("EV %0d %b %b %b", cyc, uo_out[3:0], uio_oe, uio_out);
      prev_drv = {uo_out[3:0], uio_oe, uio_out};
      if (dut.u_eng.rx_push === 1'b1)
        $display("RX %0d %0d %0d", cyc, dut.u_eng.rx_data, dut.u_eng.rx_lane);
      if (crcdbg && {dut.u_eng.crc_acc, dut.u_eng.crc_chk, dut.u_eng.crc_n, dut.u_eng.crc_bad} !== crc_prev) begin
        crc_prev = {dut.u_eng.crc_acc, dut.u_eng.crc_chk, dut.u_eng.crc_n, dut.u_eng.crc_bad};
        $display("CRCST %0d acc=%0d chk=%0d n=%0d bad=%0d reg=%08x stg=%02x", cyc, dut.u_eng.crc_acc,
                 dut.u_eng.crc_chk, dut.u_eng.crc_n, dut.u_eng.crc_bad, dut.u_eng.crc_reg, dut.u_eng.crc_stg);
      end
      for (i = 0; i < 8; i = i + 1)
        // two drivers that DISAGREE (od_bus resolves them to X); two pulling an
        // open-drain line low together is the bus working (a clock stretch)
        if (uio_oe[i] === 1'b1 && uio_oe_tb[i] === 1'b1 && uio_out[i] !== uio_drv[i]) begin
          ncont = ncont + 1;
          if (ncont <= 8) $display("CONT %0d %0d", cyc, i);
        end
      // the dump: the pins AS THEY STAND before the peer reacts to this cycle
      if (fd != 0) begin
        case (peer)
          1: $fwrite(fd, "%c", {6'b0, uio_in[2] === 1'b0 ? 1'b0 : 1'b1, uo_out[1]});
          2: $fwrite(fd, "%c", {4'b0, uio_in[0] === 1'b0 ? 1'b0 : 1'b1, uo_out[3], uo_out[2], uo_out[1]});
          3: $fwrite(fd, "%c", {6'b0, uio_in[5] === 1'b0 ? 1'b0 : 1'b1, uio_in[4] === 1'b0 ? 1'b0 : 1'b1});
          4: $fwrite(fd, "%c", {6'b0, uio_in[2] === 1'b0 ? 1'b0 : 1'b1, uo_out[1]});
          5: $fwrite(fd, "%c", {4'b0, uo_out[3], uio_in[0] === 1'b0 ? 1'b0 : 1'b1, uo_out[2], uo_out[1]});
          6, 9: $fwrite(fd, "%c", {4'b0, uo_out[3], 1'b0, uio_in[2] === 1'b0 ? 1'b0 : 1'b1, uio_in[1] === 1'b0 ? 1'b0 : 1'b1});
          7: $fwrite(fd, "%c", {5'b0, uio_in[3] === 1'b1, uo_out[2], uo_out[1]});
          8: $fwrite(fd, "%c", {4'b0, uo_out[3:0]});
          default: ;
        endcase
        nd = nd + 1;
      end
      if (peer == 1) swd_step;
      else if (peer == 2) jtag_step;
      else if (peer == 4) mdio_step;
      else if (peer == 5) spi_step;
      else if (peer == 6) i2c_step;
      else if (peer == 9) smb_step;
    end
    if (fd != 0) $fclose(fd);
    $display("CONTN %0d", ncont);
    $display("DUMPN %0d", nd);
    $display("FLT cfg=%0d ovr=%0d", dut.u_eng.config_err_m, dut.u_eng.sticky_ovr_m);
    $display("END");
    $finish;
  end

  parameter integer SPL_CFG = 2;

  tt_um_protocol_emulator #(.SPL(SPL_CFG)) dut (
      .ui_in(ui_in), .uo_out(uo_out),
      .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
      .ena(ena), .clk(clk), .rst_n(rst_n)
  );

endmodule

`default_nettype wire
