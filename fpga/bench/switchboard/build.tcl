# build.tcl -- non-project Vivado build of the BENCH SWITCHBOARD for the Puzhi PA100T-EDU
# (xc7a100tfgg484-2): fpga/bench/switchboard/pa100t_bench_top.v around fpga/rtl/pe_bench_core.v
# (docs/BENCH_SWITCHBOARD.md).
#
# Usage (from the repo root; NOT RUN YET -- the first build is Nathan's go, 1 core):
#   C:\AMDDesignTools\2026.1\Vivado\bin\vivado.bat -mode batch -source fpga/bench/switchboard/build.tcl
# Output: fpga/build/pa100t_bench/ -- pa100t_bench.bit, timing / utilisation / io reports.
#
# THE RULES OF fpga/pa100t/build.tcl, KEPT (that file is not touched):
# ⛔ THE CHIP RTL IS READ FROM src/ UNCHANGED -- the three files the TT flow hardens -- every
#    source read -sv (F1, Wilson 11-09). NO DEFINE IS SET: no `M_*` mutant macro, no store
#    define (PE_SRAM_MACRO / PE_MEM_FLOPS / PE_MEM_LATCH): the store is the chip's own sram arm.
#    The core's TEST KNOB `MF` is never passed (default 0).
# ⛔ THE BOARD'S CLOCK IS READ from fpga/board.yaml (clock_hz) and passed as CLK_HZ; the core does
#    not elaborate without it.
# ⛔ A NEGATIVE WNS OR WHS IS A FAILED BUILD: exit non-zero, no bitstream.
# ⭐ THE PAD CHECK (spec §2b, as sd_probe's IBUF check): each of the 8 pads must be on its site,
#    LVCMOS33, PULLDOWN, DRIVE 8, SLEW SLOW, on exactly one IOBUF whose T input's whole fan-in
#    cone starts at ONE register: the core's pad_oe_q bit for that pad. Anything else -- a pad
#    enable reachable from any other logic, a missing IOBUF, a wrong IO setting -- is a hard stop.

set root [file normalize [file join [file dirname [info script]] .. .. ..]]
set out  [file join $root fpga build pa100t_bench]
set bitname pa100t_bench.bit
file mkdir $out
set part xc7a100tfgg484-2
# Nathan's machine: one core (docs/BENCH_SWITCHBOARD.md §3.3: 1 core, 5 GB cap)
set_param general.maxThreads 1

foreach f {pe_engine.v pe_store.v project.v} {
  read_verilog -sv [file join $root src $f]
}
read_verilog -sv [file join $root fpga rtl pe_bench_core.v]
read_verilog -sv [file join $root fpga bench switchboard pa100t_bench_top.v]
read_xdc     [file join $root fpga bench switchboard pa100t_bench.xdc]

# ⭐ PROVENANCE (12-11, audit #6): the src tree and commit this bitstream is built from, read from
# git, into the log -- fpga/host/bench.py run --build-log copies it into every bench record and
# checks it against the worktree's HEAD:src. An uncommitted change under src/ or fpga/rtl/ is
# printed too: such a build cannot be tied to a tree.
if {[catch {
  set src_tree  [exec git -C $root rev-parse HEAD:src]
  set glue_tree [exec git -C $root rev-parse HEAD:fpga/rtl]
  set commit    [exec git -C $root rev-parse HEAD]
  set dirty     [exec git -C $root status --porcelain -- src fpga/rtl fpga/bench/switchboard]
} err]} {
  puts "PE_BENCH: *** git not readable ($err) -- the build cannot be tied to a src tree"
  set src_tree none; set glue_tree none; set commit none; set dirty "?"
}
puts "PE_BENCH: src tree $src_tree glue tree $glue_tree commit $commit"
if {$dirty ne ""} {
  puts "PE_BENCH: uncommitted under src / fpga/rtl / fpga/bench/switchboard: [string map [list "\n" "; "] $dirty]"
}

set fh [open [file join $root fpga board.yaml]]
regexp -line {^\s*clock_hz:\s*(\d+)} [read $fh] -> clk_hz
close $fh
puts "PE_BENCH: board clock $clk_hz Hz (fpga/board.yaml)"
set gen [list CLK_HZ=$clk_hz]

cd $out
synth_design -top pa100t_bench_top -part $part -include_dirs $root -generic $gen
opt_design
place_design
route_design

report_timing_summary -file [file join $out timing_summary.rpt]
report_utilization    -file [file join $out utilization.rpt]
report_io             -file [file join $out io.rpt]
set wns [get_property SLACK [get_timing_paths -max_paths 1 -nworst 1 -setup]]
set whs [get_property SLACK [get_timing_paths -max_paths 1 -nworst 1 -hold]]
puts "PE_BENCH: setup WNS = $wns ns, hold WHS = $whs ns"
if {$wns < 0 || $whs < 0} {
  puts "PE_BENCH: *** TIMING NOT MET -- no bitstream written"
  exit 1
}

# ---- the pad check ----------------------------------------------------------------------
proc pad_check {i site} {
  set port [get_ports "sw_pad\[$i\]"]
  if {[llength $port] != 1} { puts "PE_BENCH: *** sw_pad\[$i\] not found -- no bitstream written"; exit 1 }
  set pk  [get_property PACKAGE_PIN $port]
  set ios [get_property IOSTANDARD $port]
  set pt  [get_property PULLTYPE $port]
  set drv [get_property DRIVE $port]
  set slw [get_property SLEW $port]
  set bufs [get_cells -quiet -of_objects [get_nets -of_objects $port]]
  puts "PE_BENCH: sw_pad\[$i\] -> $pk $ios PULLTYPE=$pt DRIVE=$drv SLEW=$slw, buffer(s): [get_property REF_NAME $bufs]"
  if {$pk ne $site} { puts "PE_BENCH: *** sw_pad\[$i\] is on $pk, not $site -- no bitstream written"; exit 1 }
  if {$ios ne "LVCMOS33" || $pt ne "PULLDOWN" || $drv != 8 || $slw ne "SLOW"} {
    puts "PE_BENCH: *** sw_pad\[$i\] IO settings are not LVCMOS33 / PULLDOWN / DRIVE 8 / SLOW -- no bitstream written"; exit 1
  }
  set iob [get_cells -quiet $bufs -filter {REF_NAME == IOBUF}]
  if {[llength $iob] != 1 || [llength $bufs] != 1} {
    puts "PE_BENCH: *** sw_pad\[$i\] is not on exactly one IOBUF -- no bitstream written"; exit 1
  }
  # T's fan-in cone, to its timing startpoints, as cells: it must be exactly the one register
  set tpin [get_pins -of_objects $iob -filter {REF_PIN_NAME == T}]
  set src  [all_fanin -quiet -flat -startpoints_only -only_cells $tpin]
  set want "u_core/pad_oe_q_reg\\\[$i\\\]*"
  puts "PE_BENCH: sw_pad\[$i\] IOBUF $iob T <- [llength $src] startpoint cell(s): $src"
  set ok [expr {[llength $src] == 1}]
  foreach c $src {
    if {![string match $want $c] || ![get_property IS_SEQUENTIAL [get_cells $c]]} { set ok 0 }
  }
  if {!$ok} {
    puts "PE_BENCH: *** sw_pad\[$i\] enable is not driven only by u_core/pad_oe_q\[$i\] -- no bitstream written"; exit 1
  }
  puts "PE_BENCH: sw_pad\[$i\] ok: IOBUF, T only from pad_oe_q\[$i\]"
}
set sites {B20 A20 AA20 AB21 AB18 AA18 AB22 AA21}
for {set i 0} {$i < 8} {incr i} { pad_check $i [lindex $sites $i] }

write_bitstream -force [file join $out $bitname]
set bf [file join $out $bitname]
puts "PE_BENCH: bitstream $bf ([file size $bf] bytes, built [clock format [file mtime $bf] -format {%Y-%m-%d %H:%M:%S}])"
