# Project.HoldRepairPostGRT (librelane_plugin_hold_postgrt.py): a second, HOLD-ONLY repair after
# OpenROAD.ResizerTimingPostGRT, whose final global re-route grows clock skew with nothing re-checking
# hold after it (Wilson 12-04). It follows LibreLane's rsz_timing_postgrt.tcl with the setup repair
# removed: the same hold arguments and margins, then the same legalisation and re-route.
source $::env(SCRIPTS_DIR)/openroad/common/io.tcl
source $::env(SCRIPTS_DIR)/openroad/common/resizer.tcl

read_current_odb

set_propagated_clock [all_clocks]

set_dont_touch_objects

source $::env(SCRIPTS_DIR)/openroad/common/set_rc.tcl

# Parasitics from the global routes the first pass handed on (stored in the database, as STA's
# corner.tcl reads them). Do NOT re-route here: a fresh route is a different route, and the repair
# must see the skew detailed route will see. Route only if the database carries none.
if { ![grt::have_routes] } {
    puts "\[HOLD2\] input has no global routes; routing"
    source $::env(SCRIPTS_DIR)/openroad/common/grt.tcl
}
# grt.tcl's preamble (routing layers, layer adjustments, macro extension) without routing, so the
# incremental re-route below uses the same router setup.
if { ![info exists ::grt_preamble] } {
    set ::grt_preamble 1
    source $::env(SCRIPTS_DIR)/openroad/common/set_routing_layers.tcl
    source $::env(SCRIPTS_DIR)/openroad/common/set_layer_adjustments.tcl
    set_macro_extension $::env(GRT_MACRO_EXTENSION)
}
estimate_parasitics -global_routing

proc hold2_report {tag} {
    # Report only: a missing STA command must never stop the step (sta::corners is absent from
    # the OpenROAD in CI's LibreLane, which killed the 12-10 chip harden at J2).
    if { [catch {
        puts "\[HOLD2\] $tag worst hold [format %.4f [sta::worst_slack_cmd min]] ns, setup [format %.4f [sta::worst_slack_cmd max]] ns"
    } err] } {
        if { [catch {
            report_worst_slack -min
            report_worst_slack -max
        } err2] } {
            puts "\[HOLD2\] $tag worst slack: n/a ($err2)"
        }
    }
    if { [catch {set n [sta::endpoint_violation_count min]} err] } {
        puts "\[HOLD2\] $tag hold violators (slack < 0): n/a ($err)"
    } else {
        puts "\[HOLD2\] $tag hold violators (slack < 0): $n"
    }
    puts "\[HOLD2\] $tag instances [llength [[ord::get_db_block] getInsts]]"
}

set hold_args [list]
lappend hold_args -verbose
lappend hold_args -hold
lappend hold_args -setup_margin $::env(GRT_RESIZER_SETUP_SLACK_MARGIN)
lappend hold_args -hold_margin $::env(GRT_RESIZER_HOLD_SLACK_MARGIN)
lappend hold_args -max_buffer_percent $::env(GRT_RESIZER_HOLD_MAX_BUFFER_PCT)
append_if_flag hold_args GRT_RESIZER_ALLOW_SETUP_VIOS -allow_setup_violations
append_if_exists_argument hold_args GRT_RESIZER_HOLD_REPAIR_TNS_PCT -repair_tns
append_if_exists_argument hold_args GRT_RESIZER_HOLD_MAX_UTIL_PCT -max_utilization

puts "\[HOLD2\] hold margin $::env(GRT_RESIZER_HOLD_SLACK_MARGIN) ns, setup guard $::env(GRT_RESIZER_SETUP_SLACK_MARGIN) ns"
hold2_report before
set n_before [llength [[ord::get_db_block] getInsts]]

# Incremental re-route (Wilson 12-04, option 1): the router tracks every net the repair and the
# legalisation touch, and only those are re-routed at the end. A full re-route moves clock wiring
# -- the mechanism behind the original loss (local test: fast +0.1001 -> +0.0773 after a full one).
log_cmd global_route -start_incremental

log_cmd repair_timing {*}$hold_args

set n_after [llength [[ord::get_db_block] getInsts]]
puts "\[HOLD2\] inserted [expr {$n_after - $n_before}] cells"
hold2_report repaired

# Legalise, then re-route only the touched nets
source $::env(SCRIPTS_DIR)/openroad/common/dpl.tcl
unset_dont_touch_objects
log_cmd global_route -end_incremental
write_guide $::env(STEP_DIR)/after_grt.guide
estimate_parasitics -global_routing
hold2_report after

write_views
