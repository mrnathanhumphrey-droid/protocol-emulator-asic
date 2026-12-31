// A model of an SDHC card on the native 1-bit bus, for the simulator only.
// line[2] = CLK, line[3] = CMD, line[4] = DAT0. One stored block: number 1000000.
module part (input wire clk, input wire [7:0] line, output wire [7:0] oe, output wire [7:0] o);
  parameter NCR = 5;                 // clocks between a command's end bit and the response's start bit
  parameter NAC = 30;                 // clocks from a read command's end bit to the data's start bit
  parameter BUSYC = 3000;           // clocks of busy after a written block
  parameter FAILW = 0;               // 1: the first written block is refused with a CRC error status
  parameter INITC = 900000;         // 60 MHz cycles from the first ACMD41 to ready
  localparam [135:0] R2 = 136'h3f03534453433332478012345678016945;
  localparam [15:0] RCA = 16'hB368;
  localparam S_IDLE = 0, S_READY = 1, S_IDENT = 2, S_STBY = 3, S_TRAN = 4, S_DATA = 5, S_RCV = 6, S_PRG = 7;

  reg [2:0] ck = 3'b000, cm = 3'b111, dt = 3'b111;
  always @(posedge clk) begin
    ck <= {ck[1:0], line[2]}; cm <= {cm[1:0], line[3]}; dt <= {dt[1:0], line[4]};
  end
  wire rise = ck[1] & ~ck[2];
  wire fall = ~ck[1] & ck[2];
  wire cmd_i = cm[2];
  wire dat_i = dt[2];

  function [6:0] c7(input [6:0] c, input b);
    c7 = {c[5:0], 1'b0} ^ ((c[6] ^ b) ? 7'h09 : 7'h00);
  endfunction
  function [15:0] c16(input [15:0] c, input b);
    c16 = {c[14:0], 1'b0} ^ ((c[15] ^ b) ? 16'h1021 : 16'h0000);
  endfunction
  function [6:0] c7of40(input [39:0] d);
    integer i; reg [6:0] c;
    begin c = 0; for (i = 39; i >= 0; i = i - 1) c = c7(c, d[i]); c7of40 = c; end
  endfunction

  reg [3:0] state = S_IDLE;
  reg appcmd = 0, init_run = 0, crcerr = 0, illegal = 0;
  reg [15:0] rca = 0;
  reg [27:0] initcnt = 0;
  // command receiver
  reg [47:0] csh = 0; reg [5:0] ccnt = 0; reg crx = 0, cdone = 0; reg [6:0] ccrc = 0;
  // response
  reg [135:0] rsh = 0; reg [7:0] rlen = 0, rpos = 0; reg [6:0] rdly = 0; reg rpend = 0, rtx = 0, cmd_o = 1;
  // read data
  reg rd_pend = 0, rd_act = 0; reg [15:0] rd_dly = 0; reg [12:0] rd_pos = 0; reg [15:0] rcrc = 0; reg [31:0] raddr = 0;
  // write data
  reg w_act = 0; reg [12:0] wpos = 0; reg [15:0] wcrc = 0, wrx = 0; reg [6:0] wbyte = 0; reg [31:0] waddr = 0;
  reg st_pend = 0; reg [2:0] st_val = 0; reg [15:0] spos = 0;
  reg dat_oe = 0, dat_o = 1, failed = 0;
  reg [7:0] mem [0:511];
  wire [7:0] rbyte = mem[rd_pos[11:3]];
  wire rbit = (raddr == 32'd1000000) ? rbyte[~rd_pos[2:0]] : 1'b0;

  wire [5:0] idx = csh[45:40];
  wire [31:0] arg = csh[39:8];
  wire cmd_ok = csh[46] & csh[0] & (csh[7:1] == ccrc);
  wire ready = initcnt >= INITC;
  wire [31:0] status = {8'b0, crcerr, illegal, 9'b0, state, ~(state == S_PRG || state == S_RCV), 2'b0, appcmd, 5'b0};
  wire [39:0] r1 = {2'b00, idx, status};
  reg [39:0] rr; reg rgo, rnocrc, rlong;

  always @(posedge clk) begin
    cdone <= 0;
    if (init_run && !ready) initcnt <= initcnt + 1;
    // ---- the command line, sampled at the clock's rise
    if (rise && !rtx && !rpend) begin
      if (!crx) begin
        if (!cmd_i) begin crx <= 1; ccnt <= 1; csh <= 0; ccrc <= 0; end
      end else begin
        csh <= {csh[46:0], cmd_i}; ccnt <= ccnt + 1;
        if (ccnt < 40) ccrc <= c7(ccrc, cmd_i);
        if (ccnt == 47) begin crx <= 0; cdone <= 1; end
      end
    end
    if (cdone) begin
      rgo = 0; rnocrc = 0; rlong = 0; rr = r1;
      if (!cmd_ok) crcerr <= 1;
      else begin
        if (idx != 55) appcmd <= 0;
        case (idx)
          0: begin state <= S_IDLE; rca <= 0; init_run <= 0; initcnt <= 0; rd_pend <= 0; rd_act <= 0; w_act <= 0;
                   st_pend <= 0; dat_oe <= 0; end
          8: if (state == S_IDLE) begin rgo = 1; rr = {2'b00, 6'd8, 20'd0, arg[11:0]}; end
          55: if (arg[31:16] == rca) begin rgo = 1; appcmd <= 1; end
          41: if (appcmd && state == S_IDLE) begin
                rgo = 1; rnocrc = 1; init_run <= 1;
                rr = {2'b00, 6'h3f, ready, ready, 6'b0, 24'hFF8000};
                if (ready && arg[23:0] != 0) state <= S_READY;
              end else illegal <= 1;
          2: if (state == S_READY) begin rgo = 1; rlong = 1; state <= S_IDENT; end else illegal <= 1;
          3: if (state == S_IDENT || state == S_STBY) begin
               rgo = 1; rca <= RCA; state <= S_STBY; rr = {2'b00, 6'd3, RCA, 3'b0, state, 9'b100000000};
             end else illegal <= 1;
          7: if (state == S_STBY && arg[31:16] == rca) begin rgo = 1; state <= S_TRAN; end
             else if (state == S_TRAN && arg[31:16] != rca) state <= S_STBY;
          13: if (arg[31:16] == rca && state >= S_STBY) begin rgo = 1; crcerr <= 0; illegal <= 0; end
          16: if (state == S_TRAN) rgo = 1;
          17: if (state == S_TRAN) begin rgo = 1; state <= S_DATA; rd_pend <= 1; rd_dly <= NAC; raddr <= arg; end
              else illegal <= 1;
          24: if (state == S_TRAN) begin rgo = 1; state <= S_RCV; waddr <= arg; end else illegal <= 1;
          default: illegal <= 1;
        endcase
      end
      if (rgo) begin
        rpend <= 1; rdly <= NCR; rpos <= 0;
        if (rlong) begin rsh <= R2; rlen <= 136; end
        else begin rsh <= {rr, rnocrc ? 7'h7f : c7of40(rr), 1'b1, 88'd0}; rlen <= 48; end
      end
    end
    // ---- the card's outputs change at the clock's fall
    if (fall) begin
      if (rpend) begin
        if (rdly != 0) rdly <= rdly - 1;
        else begin rpend <= 0; rtx <= 1; cmd_o <= rsh[135]; rsh <= {rsh[134:0], 1'b1}; rpos <= 1; end
      end else if (rtx) begin
        if (rpos == rlen) rtx <= 0;
        else begin cmd_o <= rsh[135]; rsh <= {rsh[134:0], 1'b1}; rpos <= rpos + 1; end
      end
      if (rd_pend) begin
        if (rd_dly != 0) rd_dly <= rd_dly - 1;
        else begin rd_pend <= 0; rd_act <= 1; rd_pos <= 0; rcrc <= 0; dat_oe <= 1; dat_o <= 0; end
      end else if (rd_act) begin
        rd_pos <= rd_pos + 1;
        if (rd_pos < 4096) begin dat_o <= rbit; rcrc <= c16(rcrc, rbit); end
        else if (rd_pos < 4112) begin dat_o <= rcrc[15]; rcrc <= {rcrc[14:0], 1'b0}; end
        else if (rd_pos == 4112) dat_o <= 1;
        else begin dat_oe <= 0; rd_act <= 0; state <= S_TRAN; end
      end
      if (st_pend) begin
        spos <= spos + 1;
        if (spos == 1) begin dat_oe <= 1; dat_o <= 0; end
        else if (spos == 2) dat_o <= st_val[2];
        else if (spos == 3) dat_o <= st_val[1];
        else if (spos == 4) dat_o <= st_val[0];
        else if (spos == 5) dat_o <= 1;
        else if (spos == 6) dat_o <= 0;
        else if (spos == 6 + BUSYC) dat_o <= 1;
        else if (spos == 7 + BUSYC) begin dat_oe <= 0; st_pend <= 0; state <= S_TRAN; end
      end
    end
    // ---- a written block, sampled at the clock's rise
    if (rise && state == S_RCV && !rtx && !rpend && !st_pend) begin
      if (!w_act) begin
        if (!dat_i) begin w_act <= 1; wpos <= 0; wcrc <= 0; end
      end else begin
        wpos <= wpos + 1;
        if (wpos < 4096) begin
          wcrc <= c16(wcrc, dat_i); wbyte <= {wbyte[5:0], dat_i};
          if (wpos[2:0] == 7 && waddr == 32'd1000000) mem[wpos[11:3]] <= {wbyte, dat_i};
        end else if (wpos < 4112) wrx <= {wrx[14:0], dat_i};
        else begin
          w_act <= 0; st_pend <= 1; spos <= 0; state <= S_PRG;
          st_val <= (wrx == wcrc && dat_i && !(FAILW && !failed)) ? 3'b010 : 3'b101; failed <= 1;
        end
      end
    end
  end

  assign oe = {3'b0, dat_oe, rtx, 3'b0};
  assign o = {3'b0, dat_o, cmd_o, 3'b0};
endmodule
