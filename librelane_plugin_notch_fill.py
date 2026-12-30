"""
LibreLane plugin: fill the one Metal2 notch the detailed router leaves in this
chip (rule M2.b), as patch metal on the net's own wire. odb_notch_fill.py says
what the flaw is, what is added and when the step refuses.

LibreLane loads this file automatically, as it imports any librelane_plugin_*
module from the directory it runs in (the repository root). The "meta" block
in src/config.json runs the step right after OpenROAD.DetailedRouting, so the
antenna, routing, disconnected-pin and wire-length checks, extraction, timing,
LVS and the GDS all see the patched wire.
"""
import os
from decimal import Decimal

import klayout
from librelane.config import Variable
from librelane.steps import Step
from librelane.steps.odb import OdbpyStep

HERE = os.path.dirname(os.path.abspath(__file__))


@Step.factory.register()
class FillWireNotch(OdbpyStep):
    id = "Project.FillWireNotch"
    name = "Fill the One Metal2 Notch Left by Detailed Routing"

    config_vars = [
        Variable("NOTCH_FILL_LAYER", str, "The routing layer whose space / notch rule is checked and repaired.", default="Metal2"),
        Variable("NOTCH_FILL_MAX_AREA", Decimal, "The most metal the step may add; more stops the build. The known flaw needs 0.007975; 0.02 is half of a minimum-width (0.2 x 0.2) square.", units="µm²", default=Decimal("0.02")),
        Variable("NOTCH_FILL_MAX_STEP", Decimal, "The largest step in a wire's side that counts as this flaw; the known flaw has 0.020 and 0.005.", units="µm", default=Decimal("0.05")),
    ]

    def get_script_path(self):
        return os.path.join(HERE, "odb_notch_fill.py")

    def get_command(self):
        return super().get_command() + [
            "--klayout-path", os.path.dirname(os.path.dirname(os.path.abspath(klayout.__file__))),
            "--layer", self.config["NOTCH_FILL_LAYER"],
            "--max-area", str(self.config["NOTCH_FILL_MAX_AREA"]),
            "--max-step", str(self.config["NOTCH_FILL_MAX_STEP"]),
        ]
