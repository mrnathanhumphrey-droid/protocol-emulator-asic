set_param general.maxThreads 1
set here [file dirname [info script]]
set out  [file join $here out]
file mkdir $out
read_verilog [file join $here sd_probe2_top.v]
read_xdc     [file join $here sd_probe2.xdc]
synth_design -top sd_probe2_top -part xc7a100tfgg484-2
opt_design
place_design
route_design
report_timing_summary -file [file join $out timing.rpt]
set wns [get_property SLACK [get_timing_paths -max_paths 1 -setup]]
set whs [get_property SLACK [get_timing_paths -max_paths 1 -hold]]
puts "SD_PROBE: setup WNS = $wns ns, hold WHS = $whs ns"
if {$wns < 0 || $whs < 0} { puts "SD_PROBE: *** TIMING NOT MET -- no bitstream"; exit 1 }
# listen-only check: every sd ball must sit on an input buffer, never an output
foreach p [get_ports sd*] {
  set buf [get_cells -of_objects [get_nets -of_objects $p]]
  set ref [get_property REF_NAME $buf]
  puts "SD_PROBE: $p -> [get_property PACKAGE_PIN $p] [get_property DIRECTION $p] buffer $ref PULLTYPE=[get_property PULLTYPE $p]"
  if {[get_property DIRECTION $p] ne "IN" || $ref ne "IBUF"} { puts "SD_PROBE: *** $p is not a plain input -- no bitstream"; exit 1 }
}
write_bitstream -force [file join $out sd_probe2.bit]
puts "SD_PROBE: bitstream [file join $out sd_probe2.bit]"
