################################################################################
# Puzhi PA100T-EDU (XC7A100T-2FGG484) -- the bench switchboard build
# (fpga/bench/switchboard/pa100t_bench_top.v, docs/BENCH_SWITCHBOARD.md).
#
# Clock, reset, LEDs and UART: COPIED from fpga/pa100t/pa100t_uart.xdc (its provenance block
# applies: [SCH] Puzhi PA-EDU schematic rev 1.0, [VIVADO] get_package_pins, [PUZHI] reference
# XDCs). ⚠ fpga/bench/sd_pinmap/README.md "Side finding": at least one LED ball below is wrong
# (H19 did not light); the UART is the authority, the LEDs are a convenience.
################################################################################

set_property CFGBVS VCCO        [current_design]
set_property CONFIG_VOLTAGE 3.3 [current_design]

# SYSTEM CLOCK -- 200 MHz differential, bank 34, R4 (P) / T4 (N); DIFF_SSTL135, no DIFF_TERM
set_property -dict {PACKAGE_PIN R4 IOSTANDARD DIFF_SSTL135} [get_ports sys_clk_p]
set_property -dict {PACKAGE_PIN T4 IOSTANDARD DIFF_SSTL135} [get_ports sys_clk_n]
create_clock -period 5.000 -name sys_clk -waveform {0.000 2.500} [get_ports sys_clk_p]

# RESET KEY -- active low, R14, synchronised in the top
set_property -dict {PACKAGE_PIN R14 IOSTANDARD LVCMOS33} [get_ports sys_rstn]
set_false_path -from [get_ports sys_rstn]

# LEDs -- bank 15. [PUZHI] order.
set_property -dict {PACKAGE_PIN J21 IOSTANDARD LVCMOS33} [get_ports {led[0]}]
set_property -dict {PACKAGE_PIN J19 IOSTANDARD LVCMOS33} [get_ports {led[1]}]
set_property -dict {PACKAGE_PIN H19 IOSTANDARD LVCMOS33} [get_ports {led[2]}]
set_property -dict {PACKAGE_PIN K18 IOSTANDARD LVCMOS33} [get_ports {led[3]}]
set_property -dict {PACKAGE_PIN K19 IOSTANDARD LVCMOS33} [get_ports {led[4]}]
set_property -dict {PACKAGE_PIN L19 IOSTANDARD LVCMOS33} [get_ports {led[5]}]
set_false_path -to [get_ports {led[*]}]

# UART -- CH340E: TXD -> P14 (FPGA input), RXD <- P15 (FPGA output); no flow control
set_property -dict {PACKAGE_PIN P14 IOSTANDARD LVCMOS33} [get_ports uart_rx]
set_property -dict {PACKAGE_PIN P15 IOSTANDARD LVCMOS33} [get_ports uart_tx]
set_false_path -from [get_ports uart_rx]
set_false_path -to   [get_ports uart_tx]

################################################################################
# THE 8 SWITCHBOARD PINS (docs/BENCH_SWITCHBOARD.md §1; measured 12-09,
# fpga/bench/sd_pinmap/README.md and pinmap_log.txt).
#   sw_pad[0] J11 pin 3, B20 (bank 16 at 3.3 V; no board pull-up or series R -- pa100t_j11_usb.xdc)
#   sw_pad[1] J11 pin 4, A20 (bank 16)
#   sw_pad[2] SD CLK,  AA20 (bank 14 at 3.3 V)
#   sw_pad[3] SD CMD,  AB21 (R80 4.7k pull-up on the board: the glue refuses PP here)
#   sw_pad[4] SD DAT0, AB18
#   sw_pad[5] SD DAT1, AA18
#   sw_pad[6] SD DAT2, AB22
#   sw_pad[7] SD DAT3, AA21 (the sniffer's "CD" pin)
# LVCMOS33, weak PULLDOWN (an OFF pin reads 0 and floats nowhere; on AB21 the board's 4.7k
# pull-up wins), DRIVE 8, SLEW SLOW (the bench brief, 12-09). build.tcl re-reads every one of
# these from the routed design and refuses a bitstream on any difference.
# ⚠ No IO timing is constrained (as every J11 build here: false paths). The outputs leave a
# fabric register PAD_OUT_LAT = 1 cycle after the chip's pins; the board-pin skew between pads
# is not budgeted by this file -- the bench record measures it (DSLogic).
################################################################################
set_property -dict {PACKAGE_PIN B20  IOSTANDARD LVCMOS33 PULLDOWN TRUE DRIVE 8 SLEW SLOW} [get_ports {sw_pad[0]}]
set_property -dict {PACKAGE_PIN A20  IOSTANDARD LVCMOS33 PULLDOWN TRUE DRIVE 8 SLEW SLOW} [get_ports {sw_pad[1]}]
set_property -dict {PACKAGE_PIN AA20 IOSTANDARD LVCMOS33 PULLDOWN TRUE DRIVE 8 SLEW SLOW} [get_ports {sw_pad[2]}]
set_property -dict {PACKAGE_PIN AB21 IOSTANDARD LVCMOS33 PULLDOWN TRUE DRIVE 8 SLEW SLOW} [get_ports {sw_pad[3]}]
set_property -dict {PACKAGE_PIN AB18 IOSTANDARD LVCMOS33 PULLDOWN TRUE DRIVE 8 SLEW SLOW} [get_ports {sw_pad[4]}]
set_property -dict {PACKAGE_PIN AA18 IOSTANDARD LVCMOS33 PULLDOWN TRUE DRIVE 8 SLEW SLOW} [get_ports {sw_pad[5]}]
set_property -dict {PACKAGE_PIN AB22 IOSTANDARD LVCMOS33 PULLDOWN TRUE DRIVE 8 SLEW SLOW} [get_ports {sw_pad[6]}]
set_property -dict {PACKAGE_PIN AA21 IOSTANDARD LVCMOS33 PULLDOWN TRUE DRIVE 8 SLEW SLOW} [get_ports {sw_pad[7]}]
set_false_path -from [get_ports {sw_pad[*]}]
set_false_path -to   [get_ports {sw_pad[*]}]
