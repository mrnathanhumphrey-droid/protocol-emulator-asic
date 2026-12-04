"""
LibreLane plugin: a second, hold-only repair pass after the post-global-route
resizer (Wilson 12-04, "second hold pass is in for the harden of record").

Why: OpenROAD.ResizerTimingPostGRT repairs setup, then hold, then legalises
and re-runs global route. That final re-route moves clock wiring and grows
clock skew by up to ~0.12 ns on a few flop-to-flop paths (the clock-recovery
registers), and nothing re-checks hold after it: the replay of the full-v2
harden showed fast-corner hold +0.100 after the repair falling to -0.006 after
the re-route (docs/V2_PLAN.md Decisions, 12-04).

What: this step runs right after OpenROAD.ResizerTimingPostGRT (the "meta"
block in src/config.json). It estimates parasitics from the global routes
the first pass stored in the database (no fresh route: a fresh route is a
different route), repairs HOLD only -- the same repair_timing arguments,
margins and corners as the first pass, no setup repair -- then legalises
(dpl) and re-routes INCREMENTALLY: only the nets the repair and the
legalisation touched, so the clock routes stay as the repair measured them
(a full re-route is the mechanism behind the original loss). It logs worst
hold and setup per corner before, after the repair and after the re-route,
the violator count and the number of cells it inserted (lines starting
"[HOLD2]").

LibreLane loads this file automatically, as it imports any librelane_plugin_*
module from the directory it runs in (the repository root).
"""
import os

from librelane.steps import Step
from librelane.steps.openroad import ResizerTimingPostGRT

HERE = os.path.dirname(os.path.abspath(__file__))


@Step.factory.register()
class HoldRepairPostGRT(ResizerTimingPostGRT):
    """Hold-only repair after the post-global-route resizer, ending with
    legalisation and a fresh global route. Same variables as
    OpenROAD.ResizerTimingPostGRT (GRT_RESIZER_HOLD_SLACK_MARGIN,
    GRT_RESIZER_SETUP_SLACK_MARGIN as the setup guard, ...), same corners
    (RSZ_CORNERS, else STA_CORNERS)."""

    id = "Project.HoldRepairPostGRT"
    name = "Second Hold Repair (Post-Global Routing)"

    def get_script_path(self):
        return os.path.join(HERE, "rsz_hold_postgrt.tcl")
