// pa100t_bench_top.v -- Puzhi PA100T-EDU (XC7A100T-2FGG484) top for the bench switchboard,
// fpga/rtl/pe_bench_core.v (docs/BENCH_SWITCHBOARD.md). Built by build.tcl beside this file.
//
// fpga/pa100t/ is not touched: the clock, reset and UART lines below are COPIED from
// fpga/pa100t/pa100t_top.v (200 MHz differential -> MMCM -> 60 MHz, fpga/board.yaml; the reset key
// resets the MMCM and is synchronised; the UART input crosses into clkcore through 2 flops).
//
// THE 8 BOARD PINS, sw_pad[0..7] = J11 B20, J11 A20, AA20 (SD CLK), AB21 (SD CMD), AB18 (DAT0),
// AA18 (DAT1), AB22 (DAT2), AA21 (DAT3) -- measured 12-09, fpga/bench/sd_pinmap/README.md.
// ⭐ ONE IOBUF PER PIN, its T driven only by the core's registered pad_oe (inverted: T = 1 is
// high-Z). build.tcl refuses a bitstream unless the netlist shows exactly that.
`default_nettype none
module pa100t_bench_top #(
    // the board's clock, from fpga/board.yaml via build.tcl; no default
    parameter integer CLK_HZ = 0
) (
    input  wire       sys_clk_p,
    input  wire       sys_clk_n,
    input  wire       sys_rstn,
    input  wire       uart_rx,
    output wire       uart_tx,
    inout  wire [7:0] sw_pad,
    output wire [5:0] led
);
  wire clk_in, clk_fb, clkcore_u, clkcore, locked;
  IBUFDS u_ibuf (.I(sys_clk_p), .IB(sys_clk_n), .O(clk_in));
  // as fpga/pa100t/pa100t_top.v: VCO = 200 x 6 = 1200 MHz; /20 = 60 MHz
  MMCME2_BASE #(
      .CLKIN1_PERIOD(5.000), .DIVCLK_DIVIDE(1), .CLKFBOUT_MULT_F(6.000),
      .CLKOUT0_DIVIDE_F(20.000)
  ) u_mmcm (
      .CLKIN1(clk_in), .CLKFBIN(clk_fb), .CLKFBOUT(clk_fb),
      .CLKOUT0(clkcore_u), .LOCKED(locked), .RST(~sys_rstn), .PWRDWN(1'b0),
      .CLKOUT0B(), .CLKOUT1(), .CLKOUT1B(), .CLKOUT2(), .CLKOUT2B(),
      .CLKOUT3(), .CLKOUT3B(), .CLKOUT4(), .CLKOUT5(), .CLKOUT6(),
      .CLKFBOUTB()
  );
  BUFG u_bufg (.I(clkcore_u), .O(clkcore));

  // reset: locked AND key, synchronised into clkcore (3 flops)
  (* ASYNC_REG = "TRUE" *) reg [2:0] rs;
  always @(posedge clkcore or negedge locked)
    if (!locked) rs <= 3'b000;
    else         rs <= {rs[1:0], sys_rstn};
  wire rst_n = rs[2];

  // the board UART input crosses into clkcore: 2 flops
  (* ASYNC_REG = "TRUE" *) reg [1:0] rxs;
  always @(posedge clkcore) rxs <= {rxs[0], uart_rx};

  // the pads: raw into the core (the chip synchronises its own inputs, as on silicon)
  wire [7:0] pad_in, pad_oe, pad_o;
  genvar i;
  generate for (i = 0; i < 8; i = i + 1) begin : g_pad
    IOBUF u_iob (.IO(sw_pad[i]), .I(pad_o[i]), .T(~pad_oe[i]), .O(pad_in[i]));
  end endgenerate

  wire [5:0] core_led;
  pe_bench_core #(.CLK_HZ(CLK_HZ)) u_core (
      .clk(clkcore), .rst_n(rst_n), .uart_rx(rxs[1]), .uart_tx(uart_tx),
      .led(core_led), .pad_in(pad_in), .pad_oe(pad_oe), .pad_o(pad_o)
  );
  assign led = {core_led[5:2], locked, core_led[0]};
endmodule
`default_nettype wire
