// A simple AM2302 model on board pin 3 (for the simulator only).
module part (input wire clk,            // 60 MHz
             input wire [7:0] line,     // the eight wires, by board pin number
             output wire [7:0] oe,      // 1 = the part drives this wire
             output wire [7:0] o);      // the level it drives
  localparam US      = 60;
  localparam T_START = 800 * US;        // shortest start pulse accepted
  localparam T_GO    = 30 * US;
  localparam T_REL   = 80 * US;
  localparam T_REH   = 80 * US;
  localparam T_LOW   = 52 * US;
  localparam T_H0    = 26 * US;
  localparam T_H1    = 70 * US;
  localparam T_EN    = 50 * US;
  localparam T_BUSY  = 32'd119_000_000; // just under 2 s between transfers

  localparam S_IDLE = 0, S_GO = 1, S_REL = 2, S_REH = 3, S_BL = 4, S_BH = 5, S_END = 6;

  reg [2:0]  st = S_IDLE;
  reg [31:0] cnt = 0;
  reg [31:0] lowcnt = 0;
  reg [31:0] busy = 0;
  reg [5:0]  bitn = 0;
  reg [39:0] sh = 0;
  reg        drv = 0;
  reg [15:0] hum = 16'd452;
  reg [15:0] tmp = 16'd235;
  reg        s1 = 1, s2 = 1;
  wire [7:0] sum = hum[15:8] + hum[7:0] + tmp[15:8] + tmp[7:0];

  assign oe = {4'b0000, drv, 3'b000};
  assign o  = 8'h00;

  always @(posedge clk) begin
    s1 <= line[3];
    s2 <= s1;
    if (busy != 0) busy <= busy - 1;
    case (st)
      S_IDLE: begin
        drv <= 0;
        if (!s2) begin
          if (lowcnt != 32'hFFFFFFFF) lowcnt <= lowcnt + 1;
        end else begin
          if (lowcnt >= T_START && busy == 0) begin
            st  <= S_GO;
            cnt <= T_GO;
            sh  <= {hum, tmp, sum};
          end
          lowcnt <= 0;
        end
      end
      S_GO:  if (cnt == 0) begin st <= S_REL; cnt <= T_REL; drv <= 1; end else cnt <= cnt - 1;
      S_REL: if (cnt == 0) begin st <= S_REH; cnt <= T_REH; drv <= 0; end else cnt <= cnt - 1;
      S_REH: if (cnt == 0) begin st <= S_BL; cnt <= T_LOW; drv <= 1; bitn <= 0; end else cnt <= cnt - 1;
      S_BL:  if (cnt == 0) begin st <= S_BH; cnt <= sh[39] ? T_H1 : T_H0; drv <= 0; end else cnt <= cnt - 1;
      S_BH:  if (cnt == 0) begin
               sh <= {sh[38:0], 1'b0};
               drv <= 1;
               if (bitn == 39) begin st <= S_END; cnt <= T_EN; end
               else begin st <= S_BL; cnt <= T_LOW; bitn <= bitn + 1; end
             end else cnt <= cnt - 1;
      S_END: if (cnt == 0) begin
               st <= S_IDLE; drv <= 0; lowcnt <= 0; busy <= T_BUSY;
               hum <= hum + 16'd57;      // the next measurement (sent at the NEXT transfer)
               tmp <= tmp + 16'd1;
             end else cnt <= cnt - 1;
      default: st <= S_IDLE;
    endcase
  end
endmodule
