# THE CHIP'S SDC for place-and-route AND sign-off (ruling 12-03, agent 1): hold clock uncertainty 0.15 ns.
# src/config.json names it as both PNR_SDC_FILE and SIGNOFF_SDC_FILE.
#
# It is LibreLane's base.sdc (every constraint as before: clock, IO delays, load, transition, the 5 %
# OCV derate -early 0.95 / -late 1.05 at every corner), then one change: HOLD uncertainty 0.15 ns.
# SETUP uncertainty stays at CLOCK_UNCERTAINTY_CONSTRAINT (0.25 ns).
# WHY (docs/V2_PLAN.md Decisions, 12-03): clocks are propagated after CTS, so real skew is measured
# (0.19 ns typ); jitter largely cancels on a hold path (same edge launches and captures); variation is
# covered by the 5 % derate; the 0.25 is the PDK's unvalidated placeholder ("FIXME: A bit random ...
# from sky130", libs.tech/librelane/sg13cmos5l_stdcell/config.tcl). The +0.05 ns hold sign-off line at
# every corner is unchanged.
source $::env(FALLBACK_SDC)
puts "\[INFO] Chip SDC: hold uncertainty 0.15 ns, setup $::env(CLOCK_UNCERTAINTY_CONSTRAINT) ns (ruling 12-03)"
set_clock_uncertainty -hold 0.15 [all_clocks]
