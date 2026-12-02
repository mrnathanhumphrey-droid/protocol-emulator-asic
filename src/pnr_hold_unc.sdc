# PnR-only SDC for the hold-uncertainty variant (Wilson 12-02, "hold-unc go").
# Used ONLY when a harden variant sets PNR_SDC_FILE to it through harden.yml's `cfg`
# input; src/config.json does not name it, so the chip of record is unchanged.
#
# It is LibreLane's own base.sdc (every constraint as the record has it), then one
# change: the HOLD clock uncertainty drops to 0.10 ns. SETUP stays at
# CLOCK_UNCERTAINTY_CONSTRAINT (0.25 ns). Before CTS the clock is ideal and no hold
# repair runs, so in effect the lower hold value acts after CTS.
# Sign-off is NOT affected: SIGNOFF_SDC_FILE stays unset, so sign-off STA reads
# base.sdc with 0.25 ns on both setup and hold (the full constraints).
source $::env(FALLBACK_SDC)
puts "\[INFO] PnR hold-uncertainty variant: hold 0.10 ns, setup $::env(CLOCK_UNCERTAINTY_CONSTRAINT) ns"
set_clock_uncertainty -hold 0.10 [all_clocks]
