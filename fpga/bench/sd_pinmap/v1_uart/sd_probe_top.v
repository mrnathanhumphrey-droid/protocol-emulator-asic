// sd_probe_top -- LISTEN-ONLY pin probe for the PA100T-EDU's micro-SD slot.
// The six SD balls are INPUTS (weak pull-down); nothing on them is ever driven,
// so a misread schematic row cannot make the FPGA fight another device.
// Each ball counts rising edges over 0.5 s windows; after each window one line
// goes out on the board UART (P15, 115200 8N1):
//   AA20:01F4 AB21:0000 AB18:0000 AA18:0000 AB22:0000 AA21:0000\r\n
// (hex counts; a 1 kHz square wave reads about 01F4).
module sd_probe_top (
    input  wire       sys_clk_p,
    input  wire       sys_clk_n,
    input  wire [5:0] sd,        // 0 AA20, 1 AB21, 2 AB18, 3 AA18, 4 AB22, 5 AA21
    output wire       uart_tx,
    output wire       led0       // heartbeat
);
    wire clk_i, clk;             // 200 MHz board oscillator
    IBUFDS u_ib (.I(sys_clk_p), .IB(sys_clk_n), .O(clk_i));
    BUFG   u_bg (.I(clk_i), .O(clk));

    // two-flop synchronisers + rising-edge detect
    reg [5:0] s1 = 0, s2 = 0, s3 = 0;
    always @(posedge clk) begin s1 <= sd; s2 <= s1; s3 <= s2; end
    wire [5:0] rise = s2 & ~s3;

    // 0.5 s window
    reg  [26:0] win = 0;
    wire tick = (win == 27'd99_999_999);
    always @(posedge clk) win <= tick ? 27'd0 : win + 27'd1;

    reg [15:0] cnt  [0:5];
    reg [15:0] snap [0:5];
    integer i;
    initial for (i = 0; i < 6; i = i + 1) begin cnt[i] = 0; snap[i] = 0; end
    always @(posedge clk)
        for (i = 0; i < 6; i = i + 1)
            if (tick) begin
                snap[i] <= cnt[i];
                cnt[i]  <= {15'd0, rise[i]};
            end else if (rise[i] && cnt[i] != 16'hFFFF)
                cnt[i] <= cnt[i] + 16'd1;

    // the line: 6 fields of 10 chars ("NAME:HHHH "), then CR LF = 62 chars
    reg  [5:0] idx = 0;
    reg  [7:0] ch;
    reg  [2:0] p;
    reg  [3:0] k;
    reg [31:0] nm;
    reg [15:0] v;
    reg  [3:0] nib;
    always @* begin
        p = idx / 10;
        k = idx % 10;
        case (p)
            3'd0: nm = "AA20";
            3'd1: nm = "AB21";
            3'd2: nm = "AB18";
            3'd3: nm = "AA18";
            3'd4: nm = "AB22";
            default: nm = "AA21";
        endcase
        v = (p < 6) ? snap[p] : 16'd0;
        case (k)
            4'd5: nib = v[15:12];
            4'd6: nib = v[11:8];
            4'd7: nib = v[7:4];
            default: nib = v[3:0];
        endcase
        if (idx == 6'd60)      ch = 8'h0D;
        else if (idx == 6'd61) ch = 8'h0A;
        else case (k)
            4'd0: ch = nm[31:24];
            4'd1: ch = nm[23:16];
            4'd2: ch = nm[15:8];
            4'd3: ch = nm[7:0];
            4'd4: ch = ":";
            4'd9: ch = " ";
            default: ch = (nib < 10) ? (8'h30 + nib) : (8'h37 + nib);
        endcase
    end

    // UART tx, 200e6 / 115200 = 1736 clocks per bit
    reg        line = 0, busy = 0;
    reg [10:0] baud = 0;
    reg  [3:0] nb = 0;
    reg  [9:0] sh = 10'h3FF;
    always @(posedge clk) begin
        if (!line) begin
            if (tick) begin line <= 1'b1; idx <= 6'd0; end
        end else if (!busy) begin
            sh <= {1'b1, ch, 1'b0}; busy <= 1'b1; baud <= 0; nb <= 0;
        end else if (baud == 11'd1735) begin
            baud <= 0;
            if (nb == 4'd9) begin
                busy <= 1'b0;
                if (idx == 6'd61) line <= 1'b0; else idx <= idx + 6'd1;
            end else begin
                sh <= {1'b1, sh[9:1]}; nb <= nb + 4'd1;
            end
        end else
            baud <= baud + 11'd1;
    end
    assign uart_tx = busy ? sh[0] : 1'b1;

    reg [25:0] hb = 0;
    always @(posedge clk) hb <= hb + 26'd1;
    assign led0 = hb[25];
endmodule
