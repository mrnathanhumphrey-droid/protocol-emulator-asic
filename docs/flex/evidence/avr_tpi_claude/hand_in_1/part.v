// A model of an ATtiny10's TPI, written from the datasheet. Board pins: 2 TPICLK, 3 TPIDATA, 4 RESET.
// RISE_DLY models the level shifter: a rising edge reaches the part that many 60 MHz cycles late.
module part (input wire clk,
             input wire [7:0] line,
             output wire [7:0] oe,
             output wire [7:0] o);
  // test variants: a new one after every session
  reg [2:0] variant = 0;
  reg [7:0] RISE_DLY;
  reg [1:0] gadj;
  always @(*) begin
    gadj = 2'd1;
    case (variant)
      3'd0: RISE_DLY = 8'd60;
      3'd1: RISE_DLY = 8'd0;
      3'd2: RISE_DLY = 8'd150;
      3'd3: RISE_DLY = 8'd210;
      3'd4: begin RISE_DLY = 8'd60; gadj = 2'd0; end
      3'd5: begin RISE_DLY = 8'd60; gadj = 2'd2; end
      default: RISE_DLY = 8'd90;
    endcase
  end

  // ---- inputs as the part sees them: falls at once, rises late
  reg [7:0] cdl = 0, ddl = 0;
  reg c_s = 1, d_s = 1, c_q = 1;
  reg [1:0] r_s = 2'b11;
  always @(posedge clk) begin
    if (!line[2]) begin cdl <= 0; c_s <= 0; end
    else if (cdl >= RISE_DLY) c_s <= 1;
    else cdl <= cdl + 8'd1;
    if (!line[3]) begin ddl <= 0; d_s <= 0; end
    else if (ddl >= RISE_DLY) d_s <= 1;
    else ddl <= ddl + 8'd1;
    c_q <= c_s;
    r_s <= {r_s[0], line[4]};
  end
  wire rise = c_s & ~c_q;
  wire fall = ~c_s & c_q;
  wire din = d_s;
  wire rstn = r_s[1];

  // ---- state
  reg        en = 0;          // TPI enabled
  reg [4:0]  encnt = 0;
  reg        nvmen = 0;
  reg [2:0]  gt = 0;
  reg [15:0] pr = 0;
  reg        err = 0;         // error state: waits for a BREAK
  reg        txm = 0;         // transmit mode
  reg [3:0]  rxn = 0;         // 0 = waiting for start; 1..11 = bits after the start bit
  reg [10:0] rxs = 0;
  reg        brkwait = 0;
  reg [2:0]  pend = 0;        // 0 none, 1 SSTCS, 2 SKEY, 3 SSTPR, 4 SST/SOUT
  reg [3:0]  pa = 0;
  reg [3:0]  keyn = 0;
  reg        keyok = 0;
  reg [7:0]  txb = 0;
  reg [8:0]  gcnt = 0;
  reg [3:0]  txn = 0;         // bit being sent, 0..11
  reg        txgo = 0;        // sending (after the guard time)
  reg        dout = 1, doe = 0, dprev = 1;

  wire [10:0] rxfull = {din, rxs[10:1]};          // after the last shift
  wire [7:0] fb = rxfull[7:0];
  wire       f_break = (rxfull == 11'd0);
  wire       f_ferr  = ~(rxfull[9] & rxfull[10]);
  wire       f_perr  = (^rxfull[8:0]) != 1'b0;

  function [8:0] guard(input [2:0] g);
    case (g)
      3'd0: guard = 9'd128; 3'd1: guard = 9'd64; 3'd2: guard = 9'd32; 3'd3: guard = 9'd16;
      3'd4: guard = 9'd8;   3'd5: guard = 9'd4;  3'd6: guard = 9'd2;  default: guard = 9'd0;
    endcase
  endfunction

  function [7:0] keybyte(input [3:0] n);
    case (n)
      4'd0: keybyte = 8'hFF; 4'd1: keybyte = 8'h88; 4'd2: keybyte = 8'hD8; 4'd3: keybyte = 8'hCD;
      4'd4: keybyte = 8'h45; 4'd5: keybyte = 8'hAB; 4'd6: keybyte = 8'h89; default: keybyte = 8'h12;
    endcase
  endfunction

  function [7:0] dsread(input [15:0] a, input nv);
    if (!nv) dsread = 8'hFF;
    else case (a)
      16'h3FC0: dsread = 8'h1E;
      16'h3FC1: dsread = 8'h90;
      16'h3FC2: dsread = 8'h03;
      default:  dsread = 8'hFF;
    endcase
  endfunction

  function [7:0] cssread(input [3:0] a, input nv, input [2:0] g);
    case (a)
      4'h0: cssread = {6'b0, nv, 1'b0};
      4'h2: cssread = {5'b0, g};
      4'hF: cssread = 8'h80;
      default: cssread = 8'h00;
    endcase
  endfunction

  wire [11:0] txframe = {2'b11, ^txb, txb, 1'b0};  // bit 0 first

  always @(posedge clk) begin
    if (rstn && !nvmen) begin
      if (en) variant <= variant + 3'd1;
      en <= 0; encnt <= 0; gt <= 0; pr <= 0; err <= 0; txm <= 0; rxn <= 0; brkwait <= 0;
      pend <= 0; txgo <= 0; doe <= 0; dout <= 1; dprev <= 1; keyn <= 0;
    end else if (!en) begin
      if (!rstn && rise) begin
        if (!din) encnt <= 0;
        else if (encnt == 5'd15) begin en <= 1; encnt <= 0; end
        else encnt <= encnt + 5'd1;
      end
    end else if (txm) begin
      // ---------------- transmit
      if (!txgo) begin
        if (rise) begin
          if (gcnt == 0) txgo <= 1; else gcnt <= gcnt - 9'd1;
        end
        txn <= 0;
      end else begin
        if (fall) begin
          if (txn == 4'd12) begin
            doe <= 0; dout <= 1; dprev <= 1; txm <= 0; txgo <= 0; rxn <= 0;
          end else begin
            dout <= txframe[txn];
            doe <= (~txframe[txn]) | (~dprev);
            dprev <= txframe[txn];
            txn <= txn + 4'd1;
          end
        end
        if (rise && !doe && txn != 0 && !din) begin   // collision
          err <= 1; txm <= 0; txgo <= 0; doe <= 0; rxn <= 0; brkwait <= 1;
        end
      end
    end else begin
      // ---------------- receive
      if (rise) begin
        if (brkwait) begin
          if (din) brkwait <= 0;
        end else if (rxn == 0) begin
          if (!din) begin rxn <= 1; rxs <= 0; end
        end else if (rxn != 4'd11) begin
          rxs <= {din, rxs[10:1]};
          rxn <= rxn + 4'd1;
        end else begin
          rxn <= 0;
          if (f_break) begin
            err <= 0; pend <= 0; brkwait <= 1;         // a BREAK: back to the default state
          end else if (f_ferr || f_perr) begin
            err <= 1; pend <= 0;
          end else if (!err) begin
            case (pend)
              3'd1: begin
                if (pa == 4'h0) nvmen <= fb[1] & nvmen;
                if (pa == 4'h2) gt <= fb[2:0];
                pend <= 0;
              end
              3'd2: begin
                if (keyn == 4'd7) begin
                  pend <= 0;
                  if (keyok && fb == keybyte(keyn)) nvmen <= 1;
                end else begin
                  if (fb != keybyte(keyn)) keyok <= 0;
                  keyn <= keyn + 4'd1;
                end
              end
              3'd3: begin
                if (pa[0]) pr[15:8] <= fb; else pr[7:0] <= fb;
                pend <= 0;
              end
              3'd4: begin
                if (pa[0]) pr <= pr + 16'd1;
                pend <= 0;
              end
              default: begin
                if (fb[7:4] == 4'h8) begin               // SLDCS
                  txb <= cssread(fb[3:0], nvmen, gt); txm <= 1; gcnt <= guard(gt) + {7'd0, gadj};
                end else if (fb[7:4] == 4'hC) begin      // SSTCS
                  pend <= 1; pa <= fb[3:0];
                end else if (fb == 8'hE0) begin          // SKEY
                  pend <= 2; keyn <= 0; keyok <= 1;
                end else if (fb[7:1] == 7'b0110100) begin // SSTPR
                  pend <= 3; pa <= {3'b0, fb[0]};
                end else if (fb == 8'h20 || fb == 8'h24) begin // SLD
                  txb <= dsread(pr, nvmen); txm <= 1; gcnt <= guard(gt) + {7'd0, gadj};
                  if (fb[2]) pr <= pr + 16'd1;
                end else if (fb == 8'h60 || fb == 8'h64) begin // SST: nothing is written here
                  pend <= 4; pa <= {3'b0, fb[2]};
                end else if (fb[4] && !fb[7]) begin      // SIN
                  txb <= 8'h00; txm <= 1; gcnt <= guard(gt) + {7'd0, gadj};
                end else if (fb[4] && fb[7]) begin       // SOUT
                  pend <= 4; pa <= 0;
                end else begin
                  err <= 1;
                end
              end
            endcase
          end
        end
      end
    end
  end

  assign oe = {4'b0, doe, 3'b0};
  assign o  = {4'b0, dout, 3'b0};
endmodule
