"""META-TEST: every gate's check, stubbed to always pass, must turn its gate red.

    python model/gate_meta.py [--tier fast|slow|all] [--jobs N]

⛔⛔ THE MUST-FIRE AUDIT AS A GATE (Wilson 10-21 / 10-22). A must-fire proves a
check CAN fail only if it runs the check the gate really uses. The 10-22 static
audit found 8 hollow and 20 suspect must-fires -- copies that drifted, inputs
that went empty -- and fixed them by hand. This gate keeps them fixed: for each
registered SEAM (a gate's real check function) it re-runs ONLY that gate with
the seam replaced by an always-pass stub (model/meta_stub.py: record the clean
answer, replay it to every planted defect) and requires the gate to EXIT
NON-ZERO. A gate that stays green has a check no must-fire prices.

⇒ KNOWN_GAPS holds the stubs that stay green TODAY, each with its finding id
  (probe_reports/meta_inventory.txt). A gap that goes red has been FIXED and
  its entry is STALE -- also red -- so the list can only shrink honestly.
⇒ A seam whose stub was never CALLED is a registry error (the gate does not
  use that function), red: a seam nobody calls proves nothing either way.

TIERS: `fast` gates are pure Python over tracked files or the run's own
pre-step JSONs (they need run_gates' PE_* env when they read a measurement);
`slow` gates rebuild and simulate, minutes per seam -- the CI matrix owns them
(one job per seam). The local suite runs `fast`.
"""
from __future__ import annotations

import concurrent.futures as cf
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
STUB = os.path.join(HERE, "meta_stub.py")

#: (gate, seam = module.function, tier, policy). `policy` is the seam's
#: ALWAYS-PASS answer, by its return contract (model/meta_stub.py _pass):
#: E empty problems, E0/E1 empty element 0/1, T True, Z 0, NONE None, NORAISE
#: never raise, and named shapes. An OWED policy (none since 3a, 10-24) is
#: reported by name by a run, never guessed.
SEAMS = (
    ("model/gate_bench_lint.py", "gate_bench_lint.scan", "fast", "E"),
    ("model/gate_bench_lint.py", "gate_bench_lint.narrow_names", "fast", "E"),
    ("model/gate_bench_race.py", "gate_bench_race.scan", "fast", "E"),
    ("model/gate_degenerate_fields.py", "gate_degenerate_fields.violations", "fast", "E"),
    ("test/gate_tb_elaborates.py", "gate_tb_elaborates.preprocess", "fast", "PRE"),
    ("model/gate_ruling_audit.py", "gate_ruling_audit.anchor_resolves", "fast", "T"),
    ("model/gate_mutant_arms.py", "gate_mutant_arms.audit", "fast", "Z0"),
    ("model/gate_reset_audit.py", "gate_reset_audit.stale_entries", "fast", "E"),
    ("model/gate_reset_audit.py", "gate_reset_audit.check_fix_alias", "fast", "Z"),
    ("model/gate_reset_audit.py", "gate_reset_audit.unreset_groups", "fast", "E"),
    ("model/gate_reset_audit.py", "gate_reset_audit.allowlist_problems", "fast", "E"),
    ("model/gate_share_coupling.py", "gate_share_coupling.coupling_problems", "fast", "E"),
    ("model/gate_stored_numbers.py", "gate_stored_numbers.check_sites", "fast", "E"),
    ("model/gate_stored_numbers.py", "gate_stored_numbers.readme_audit", "fast", "E"),
    ("model/gate_stored_numbers.py", "gate_stored_numbers.coverage_problems", "fast", "E"),
    ("model/gate_stored_numbers.py", "gate_stored_numbers.scrape_text", "fast", "E"),
    ("model/gate_bench_indices.py", "gate_bench_indices.check_file", "fast", "E"),
    # the claims ledger (12-26): each of its three checks priced by its own plants
    ("model/gate_claims.py", "claims.ledger_problems", "fast", "E"),
    ("model/gate_claims.py", "claims.doc_problems", "fast", "E"),
    ("model/gate_claims.py", "claims.index_problems", "fast", "E"),
    ("model/gate_j_proof_anchors.py", "gate_j_proof_anchors.check", "fast", "E"),
    ("model/gate_j_proof_anchors.py", "gate_j_proof_anchors.s7_gone", "fast", "E"),
    ("model/a2/gate_j_program.py", "gate_j_program.check_sweep_w", "fast", "E"),
    ("model/a2/gate_j_program.py", "gate_j_program.sweep_violations", "fast", "E"),
    ("model/a2/gate_j_program.py", "gate_j_program.live_violations", "fast", "E"),
    ("model/a2/gate_dmin_clocked.py", "gate_j_program.admissible", "fast", "T"),
    ("model/a2/gate_um10204.py", "gate_um10204.lane_problems", "fast", "E"),
    ("model/gate_port_demand.py", "gate_port_demand.check_premise_text", "fast", "P1NONE"),
    ("model/a2/gate_a2_program.py", "gate_a2_program.stale_rows", "fast", "E"),
    ("model/gate_gates_complete.py", "gate_gates_complete.audit", "fast", "E"),
    ("model/gate_admissible_images.py", "gate_admissible_images.audit", "fast", "E0"),
    ("model/gate_admissible_images.py", "pe_isa.flag_problems", "fast", "E"),
    ("model/gate_admissible_images.py", "nonadmissible.registry_problems", "fast", "E"),
    ("model/gate_admissible_images.py", "nonadmissible.no_rta_problems", "fast", "E"),
    ("model/gate_wire_feed.py", "gate_wire_feed.audit", "fast", "E0"),
    ("model/gate_wire_feed.py", "gate_wire_feed.v3_table_currency", "fast", "NONE"),
    ("model/gate_wire_feed.py", "gate_wire_feed.scratch_v3_problems", "fast", "E"),
    ("model/gate_wire_feed.py", "gate_wire_feed.published_problems", "fast", "E"),
    ("model/gate_image_bounds.py", "gate_image_bounds.audit", "fast", "E"),
    ("model/gate_image_bounds.py", "gate_image_bounds.class_problems", "fast", "E"),
    # the certification stamp + the poset compiler (Wilson 11-15 stamp ruling; agent 2's gates)
    ("model/gate_cert_stamp.py", "gate_cert_stamp.s1", "fast", "E"),
    ("model/gate_cert_stamp.py", "gate_cert_stamp.s2", "fast", "E0"),
    ("model/gate_cert_stamp.py", "gate_cert_stamp.s3", "fast", "E0"),
    ("model/gate_cert_stamp.py", "gate_cert_stamp.s4", "fast", "E"),
    ("model/gate_cert_stamp.py", "gate_cert_stamp.s5", "fast", "E"),
    ("host/poset/run_poset_compile.py", "run_poset_compile.judge", "fast", "E0"),
    ("model/gate_lean_anchors.py", "gate_lean_anchors.check", "fast", "E"),
    ("model/gate_live_price.py", "gate_live_price.l1", "fast", "E0"),
    ("model/gate_live_price.py", "gate_live_price.l2", "fast", "E0"),
    ("model/gate_uart_spacing.py", "gate_uart_spacing.judge", "fast", "E0"),
    ("model/gate_spi_premise.py", "gate_spi_premise.judge", "fast", "E0"),
    ("model/b6_slack.py", "b6_slack.problems", "fast", "E"),
    ("model/gate_lane_cert.py", "gate_lane_cert.check_spacing", "fast", "PRE"),
    ("model/gate_lane_cert.py", "gate_lane_cert.check_ft", "fast", "PRE"),
    ("model/gate_lane_cert.py", "gate_lane_cert.check_coresident", "fast", "PRE"),
    ("model/gate_lane_cert.py", "gate_lane_cert.check_budget", "fast", "PRE"),
    ("model/gen_op_reads.py", "gen_op_reads.extract", "fast", "E1"),
    ("model/gen_op_reads.py", "pe_isa.unread_problems", "fast", "E"),
    ("model/gate_sim_runs.py", "gate_sim_runs.scan", "fast", "E"),
    ("model/gate_sim_runs.py", "gate_sim_runs.cocotb_ok", "fast", "T"),
    ("model/gate_sim_runs.py", "gate_sim_runs.hidden_problems", "fast", "E0"),
    # ⭐ production functions main() never calls on real data -- unstubbable
    # under the first (replay) design, fine under constant-pass policies
    ("model/gate_sim_runs.py", "sim_run.trace_incomplete", "fast", "NONE"),
    ("model/gate_sim_runs.py", "sim_run.check", "fast", "NORAISE"),
    ("model/gate_sim_runs.py", "sim_run.is_scratch", "fast", "T"),
    ("model/gate_admissible_images.py", "nonadmissible.require", "fast", "NORAISE"),
    ("model/gate_i2c_hw_witness.py", "gate_i2c_hw_witness.audit", "fast", "E"),
    ("model/gate_onewire_hw_witness.py", "gate_onewire_hw_witness.audit", "fast", "E"),
    ("model/gate_onewire_hw_witness.py", "gate_onewire_hw_witness.feed_matches", "fast", "T"),
    ("model/gate_flow_config.py", "gate_flow_config.audit", "fast", "E0"),
    ("model/gate_layers_rc.py", "gate_layers_rc.judge", "fast", "E"),
    ("model/gate_flow_config.py", "gate_flow_config.env_audit", "fast", "E"),
    ("test/gen_progress_bounds.py", "gen_progress_bounds.problems", "fast", "E"),
    ("model/gate_shell_rc.py", "gate_shell_rc.audit_text", "fast", "E"),
    ("model/gate_except.py", "gate_except.audit", "fast", "E"),
    ("model/gate_tool_pinning.py", "gate_tool_pinning.audit", "fast", "E"),
    ("model/gate_tool_pinning.py", "gate_tool_pinning.audit_sh", "fast", "E"),
    ("model/gate_tool_pinning.py", "gate_tool_pinning.audit_py", "fast", "E"),
    ("model/gate_f2_local.py", "f2_flop_driven_outputs.json_verdict", "fast", "JV"),
    ("model/gate_cdc.py", "gate_cdc.check", "fast", "E"),
    # 11-10 CDC-Q: `judge` always clean -> a mutant that proves, a coverage gap,
    # a vacuous cut all read green
    ("model/gate_cdc_qual.py", "gate_cdc_qual.judge", "slow", "E"),
    # 11-10 macro inputs: `judge` always clean -> a raw pin on A_DIN reads green
    ("model/gate_macro_inputs.py", "gate_macro_inputs.judge", "slow", "E0"),
    # 11-11 hold rule: `judge` always clean -> the 4-cycle late arm reads green
    ("test/run_hold_rule.py", "run_hold_rule.judge", "slow", "E"),
    ("model/gate_slang_lint.py", "gate_slang_lint.judge", "fast", "E0"),
    ("model/gate_halt_reset.py", "gate_halt_reset.check_text", "fast", "E"),
    ("model/gate_halt_reset.py", "gate_halt_reset.check_netlist", "fast", "E0"),
    ("model/gate_runner_registry.py", "gate_runner_registry.check", "fast", "E"),
    ("model/gate_sp2_frontend.py", "gate_sp2_frontend.first_diff", "fast", "NONE"),
    ("model/gate_count_ranges.py", "pe_asm.split_counts", "fast", "NORAISE"),
    ("model/gate_count_ranges.py", "count_ranges.ranges", "fast", "NORAISE"),
    ("model/gate_ce5_freeze.py", "gate_ce5_freeze.freeze_problems", "fast", "E"),
    ("model/gate_harden_record.py", "gate_harden_record.record_problems", "fast", "E"),
    ("model/gate_phase_coverage.py", "gate_phase_coverage.world_problems", "fast", "E"),
    ("model/gate_phase_coverage.py", "gate_phase_coverage.floor_problems", "fast", "E"),
    ("model/gate_phase_coverage.py", "gate_phase_coverage.sweep_state", "fast", "E"),
    ("model/gate_ln1_record.py", "gate_ln1_record.ln1_problems", "fast", "E"),
    ("model/gate_a2_record.py", "gate_a2_record.a2_problems", "fast", "E"),
    ("model/gate_mutant_kills.py", "gate_mutant_kills.audit", "fast", "E"),
    ("model/gate_mutant_kills.py", "gate_mutant_kills.audit_scratch", "fast", "E"),
    ("model/gate_bench_races.py", "gate_bench_races.races", "fast", "E"),
    ("test/gate_manifest.py", "gate_manifest.check", "fast", "E0"),
    # the clock bundle (11-03) and the manifest closure (Wilson 11-03):
    # unregistered until the cov shard's gate_meta named them (11-04)
    ("test/gate_tracked_images.py", "gate_tracked_images.judge", "fast", "E"),
    ("model/gate_clock_literals.py", "gate_clock_literals.scan", "fast", "E"),
    ("model/gate_clock_consistency.py", "gate_clock_consistency.copies", "fast", "ALLOK"),
    ("model/gate_clock_consistency.py", "gate_clock_consistency.bench_only", "fast", "ALLOK"),
    ("model/gate_clock_consistency.py", "gate_clock_consistency.band_on", "fast", "ALLOK"),
    ("model/gate_canary_check.py", "make_canary.judge", "fast", "E"),
    ("model/gate_i2c_order.py", "gate_i2c_order.audit", "fast", "E"),
    ("model/gate_store_full.py", "gate_store_full.audit", "fast", "E0"),
    ("model/gate_program_index.py", "gate_program_index.guard_used", "fast", "NOTNONE"),
    ("model/part1_param_contract.py", "part1_param_contract.rx_lane_verdict", "fast", "RXOK"),
    ("test/gl_harness_check.py", "gl_harness_check.reachins", "fast", "E1"),
    ("test/check_vectors.py", "check_vectors.pattern_ok", "fast", "T"),
    ("test/benchset.py", "benchset.cocotb_blind_spot", "fast", "E"),
    ("test/benchset.py", "benchset.plusargs_read", "fast", "E"),
    ("test/benchset.py", "benchset.includes_file", "fast", "T"),
    ("test/gate_coverage.py", "gate_coverage.point_problems", "fast", "E"),
    ("test/gate_coverage.py", "gate_coverage.stale_problems", "fast", "E"),
    ("test/gate_coverage.py", "gate_coverage.anchor_problems", "fast", "E"),
    ("test/gate_coverage.py", "gate_coverage.reason_problems", "fast", "REASON"),
    ("test/gate_coverage.py", "gate_coverage.check_pinned_tool_quiet", "fast", "Z"),
    ("test/gate_coverage.py", "gate_coverage.false_gaps", "fast", "E"),
    ("test/gate_coverage.py", "gate_coverage.point_list_problems", "fast", "E"),
    ("model/pe_asm.py", "pe_asm.check_queue_ownership", "fast", "NORAISE"),
    ("model/pe_asm.py", "pe_asm.check_receive_pin", "fast", "NORAISE"),
    ("model/pe_asm.py", "pe_asm.check_clocked_hold_delay", "fast", "NORAISE"),
    ("model/pe_asm.py", "pe_asm.check_mode_floor", "fast", "NORAISE"),
    ("model/pe_asm.py", "pe_asm.check_queue_slot", "fast", "NORAISE"),
    ("model/pe_asm.py", "pe_asm.check_shift_clock_alias", "fast", "NORAISE"),
    ("model/pe_asm.py", "pe_asm.check_i2c_order", "fast", "NORAISE"),
    ("model/pe_asm.py", "pe_asm.check_open_drain_bank", "fast", "NORAISE"),
    ("model/pe_asm.py", "pe_asm.check_park_overlap", "fast", "NORAISE"),
    # ⚠ the SHARED zero-spacing rule, not pe_asm's wrapper: program_a2.lane_set
    # enforces it independently, so stubbing the wrapper alone left that second
    # path to raise (measured, meta run 2)
    ("model/pe_asm.py", "zero_spacing.check", "fast", "NORAISE"),
    # ---- slow: rebuild + simulate; the CI matrix owns these --------------
    ("test/gate_xsim.py", "gate_xsim.first_diff", "slow", "S"),
    ("model/gate_one_encoder.py", "gate_one_encoder.dump_iverilog", "slow", "CLEANVALS"),
    ("model/gate_one_encoder.py", "gate_one_encoder.find_second_definitions", "slow", "E"),
    ("model/gate_one_encoder.py", "gate_one_encoder.width_problems", "slow", "E"),
    ("test/gate_corpus_trace.py", "gate_corpus_trace.precondition", "slow", "PREC"),
    ("test/gate_corpus_trace.py", "gate_corpus_trace.od_violations", "slow", "E"),
    ("test/gate_corpus_trace.py", "gate_corpus_trace.pin_problem", "slow", "NONE"),
    ("model/gate_formal_miters.py", "gate_formal_miters.verdict", "slow", "OK"),
    ("model/gate_rowmux_equiv.py", "gate_rowmux_equiv.verdict", "slow", "OK"),
    # `judge` always clean -> a planted engine that proves, a goal that does not, read green
    ("model/gate_engine_proof.py", "gate_engine_proof.judge", "slow", "E"),
    ("model/gate_engine_proof.py", "gate_engine_proof.scope_problems", "slow", "E"),
    ("model/gate_rtl_lint.py", "gate_rtl_lint.judge", "slow", "E0"),
    ("model/gate_hold_offset.py", "gate_hold_offset.judge", "slow", "E0"),
    ("model/gate_replay_k6.py", "gate_replay_k6.judge", "slow", "E"),
    ("test/run_uartrx.py", "uart_rx.build", "slow", "NORAISE"),
    ("test/run_wirefeed_mf.py", "zero_spacing.find", "slow", "E"),
    ("test/run_onewire.py", "run_onewire.judge", "slow", "ALLOK"),
    ("test/run_mutants.py", "run_mutants.verdict", "slow", "NOFIRE"),
    ("test/run_lockstep.py", "run_lockstep.compare", "slow", "LOCK"),
    ("test/run_w_sweep.py", "run_w_sweep.viol", "slow", "Z"),
    ("test/run_spidelay.py", "run_spidelay.transition_problems", "slow", "E"),
    ("test/run_spim_witness.py", "run_spim_witness.judge", "slow", "DOK"),
    ("model/gate_sda_hold.py", "gate_sda_hold.run", "slow", "NOFAIL"),
    ("model/gate_sda_hold.py", "gate_sda_hold.image_problems", "slow", "E"),
    # v2 step 2: `same` always True -> the +-1 offset must-fire must MISS
    ("model/gate_v2_equiv.py", "gate_v2_equiv.same", "slow", "T"),
    # v2 primitive 1: `run_problems` always empty -> the six M_BR_* survive
    ("test/run_branch_check.py", "run_branch_check.run_problems", "slow", "E"),
    # v2 primitive 3 bundle 1: `scenario_problems` always empty -> the four M_ARM2_* survive
    ("test/run_arm2.py", "run_arm2.scenario_problems", "slow", "E"),
    # bundle 2: `tx_problems` always empty -> M_PAIR_* and M_ST_EARLY survive
    ("test/run_pair.py", "run_pair.tx_problems", "slow", "E"),
    # bundle 3: `judge` always clean -> M_NO_REANCHOR / M_UNSTUFF_KEEP /
    # M_STUFF_NOFLAG / M_REAN_NOCOMP survive (its problems are element 0)
    ("test/run_usbrx.py", "run_usbrx.judge", "slow", "E0"),
    # U7 (Wilson 11-13, D): `startup_judge` always clean -> a stall past the
    # attach debounce, and a blind probe, would both pass
    ("test/run_usbrx.py", "run_usbrx.startup_judge", "slow", "E"),
    # the USB sweep (Wilson 11-13 cond. 4): `judge` always clean -> a stall passes
    ("model/gate_usb_sweep.py", "gate_usb_sweep.judge", "slow", "E"),
    # bundle 4: `judge` always empty -> M_CRC_ALWAYS_OK / M_CRC_NO_PRIME survive
    ("test/run_usbcrc.py", "run_usbcrc.judge", "slow", "E"),
    # bundle 5: `judge` always clean -> M_READY_* / M_BUF_NO_REFUSE /
    # M_TAG3_ALWAYS_BUF survive (its problems are element 0)
    ("test/run_usbbuf.py", "run_usbbuf.judge", "slow", "E0"),
    # bundle 6: usbdev.judge always clean -> every M_ADDR_* / M_RST_* /
    # M_CRC5_OK / M_EP_NOCHECK / M_COMMIT_ON_DATA / M_CTL_AS_QUEUE survives
    ("test/run_usbaddr.py", "usbdev.judge", "slow", "E0"),
    ("test/run_usbrst.py", "usbdev.judge", "slow", "E0"),
    # v2 PIT chunk 1: `compare` always finds no problem -> the five M_PIT_* survive
    ("test/run_pit_capture.py", "run_pit_capture.compare", "slow", "E0"),
    # v2 PIT chunk 2: `table_problems` always empty -> every M_S0_* survives
    ("test/run_pit_s0.py", "run_pit_s0.table_problems", "slow", "E"),
    # 11-12 the round trip: `compare` always (no problem) -> the emitter's
    # init ^ 1 and the flipped CPOL both pass the round trip
    ("test/run_pit_rt.py", "run_pit_rt.compare", "slow", "E0"),
    # 11-12 the re-anchor floor: `judge` always clean -> the clean arm reads green
    # whatever the RTL does, and the mutant arm equals it (red: changed nothing)
    ("test/run_rean_floor.py", "run_rean_floor.judge", "slow", "E0"),
    # s12 (11-11; 12-02 the byte engine): `record_problems` always empty ->
    # M_BX_LOW / M_BX_K4's record arms survive on the CI subset
    ("test/run_pit_gcd.py", "run_pit_gcd.record_problems", "slow", "E"),
    # the clock bundle: `agree` always True -> the typed-delay I2C must-fire
    # must MISS; the pre-decode: `judge` always clean -> the planted decode
    # must STAY GREEN
    ("model/gate_clock_cross.py", "gate_clock_cross.agree", "slow", "OK"),
    ("model/gate_predecode_netlist.py", "gate_predecode_netlist.judge", "slow", "E0"),
    # ttihp27a (11-10): `audit` always clean -> the six pin mutants (a tag, a
    # branch, an abbreviated SHA, a loose version) survive
    ("model/gate_action_pins.py", "gate_action_pins.audit", "fast", "E0"),
    # 11-10: `problems` always empty -> the nine planted results (missing, 0
    # tests, one short, a failure, ...) all read green
    ("test/gate_gl_count.py", "gate_gl_count.problems", "fast", "E"),
    # F1.5 (11-09): the host's load contract -> both planted v1 phrasings survive
    ("model/gate_host_contract.py", "gate_host_contract.judge", "fast", "E"),
    # the written bit layout: `judge` always empty -> the eight planted layout / RTL / pe_isa
    # / worked-example defects all read green
    ("model/gate_encoding_doc.py", "gate_encoding_doc.judge", "fast", "E"),
    # 11-10: `problems` always empty -> a run missing its area keys, a zero
    # die, a core larger than the die all read as a valid area line
    ("model/area_line.py", "area_line.problems", "fast", "E"),
    # F1.5: no consumer types the store size -> the `rom [0:255]` plant survives
    ("model/gate_store_size_literals.py", "gate_store_size_literals.judge", "fast", "E"),
    # F1 / F1.5 board benches: every check ok -> no must-fire has a red reason
    ("fpga/sim/run_fpga_i2c.py", "run_fpga_i2c.judge", "slow", "ALLOK1"),
    ("fpga/sim/run_fpga_onewire.py", "run_fpga_onewire.judge", "slow", "ALLOK1"),
    # the loader: `verdict` always (ok, no FAIL) -> boot / magic / short survive.
    # Back from META_DEBT (11-10): its four scenarios now run in parallel,
    # 12m02s on iverilog (was 47m49s in series) -- under the 30-min seam limit
    ("fpga/sim/run_fpga_loader.py", "run_fpga_loader.verdict", "slow", "OKNF"),
    # F1: every yosys run rc 0 -> the three must-fails "pass"
    ("test/gate_fpga_synth.py", "gate_fpga_synth.run_yosys", "slow", "Z0"),
    # the Lean proofs: `judge` always clean -> M_LEAN_SORRY / AXIOM / CONST survive
    ("model/gate_lean_build.py", "gate_lean_build.judge", "slow", "E0"),
    # the CI budget (11-25): `audit` always clean -> the 11-15 fan-out, 8 jobs per push and
    # a push-started harden survive; `timeout_check` always clean -> the 3f18e0e 120-min
    # push timeout survives (B5)
    ("model/gate_ci_budget.py", "gate_ci_budget.audit", "fast", "E"),
    ("model/gate_ci_budget.py", "gate_ci_budget.timeout_check", "fast", "E"),
    # B4 dispatch (with the re-measured minutes): `dispatch_problems` always clean -> the old two
    # full-suite chunks, each past the job budget, survive
    ("model/gate_ci_budget.py", "gate_ci_budget.dispatch_problems", "fast", "E"),
    # the batch runners (registered 11-26, found by CI run 45752936005): the clean verdict and
    # every mutant arm go through ONE check, so its always-pass stub lets every arm survive
    ("test/run_flags.py", "run_flags.problems", "slow", "E"),
    ("test/run_drive_sample.py", "run_drive_sample.round_trip", "slow", "E"),
    ("test/run_symgen.py", "run_symgen.judge", "slow", "E"),
    # 12-02 (found by CI push 46855738363, cov shard): the window counter's gate -- every pass arm
    # and every M_WIN_* must-fire is judged by `judge`, so its always-pass stub (None = no problem)
    # lets every mutant arm pass: "MUST-FIRE FAILED", red. ~28 iverilog runs of 40k cycles.
    ("test/run_window.py", "run_window.judge", "slow", "NONE"),
    # the V2 plan table: `problems` is what main() and every PLANTED table go through, so its
    # always-empty stub leaves each planted bad table green ("DID NOT FIRE"), red
    ("model/gate_v2_plan.py", "gate_v2_plan.problems", "fast", "E"),
    # 5ded6c7 (12-02): the pre-synthesis yosys `check`. `judge` reads every arm's log and every
    # planted log, so its always-PASS stub lets the WN / SYN plants and the planted logs pass,
    # red. Slow tier: it runs yosys three times (WSL on the dev box).
    ("model/gate_yosys_check.py", "gate_yosys_check.judge", "slow", "VPASS"),
)

#: Gates with NO stubbable check, each with why -- every gate in
#: ci/run_gates.sh is in SEAMS or here (checked), so none is silently unaudited.
NOT_STUBBABLE = {
    "test/gate_batch_equiv.py": "verdict made inline in main() from the two builds' traces "
                                "(pins, host stream, monitors, primed cycle); priced by its "
                                "M_PRIME_NEWPRIO build and its SHA-pin must-fire",
    "test/run_v2window.py": "F4: no must-fire at all; its inside-window arm "
                            "prints and never feeds the verdict",
    "model/gate_spuri_candidates.py": "INLINE: both must-fires compare counts "
                                      "inline in main(); no check function",
    "test/run_rxfast.py": "verdict made inside tb_rxbw.v; priced by its d = 60 "
                          "must-fire arm",
    "test/run_uarttx.py": "verdict made inside tb_uarttx.v; priced by its two "
                          "mutant arms",
    "test/run_reload.py": "verdict made inside tb_reload.v; priced by its nine "
                          "mutant arms",
    "test/run_cktx.py": "verdict made inside clocked_conform.vh; priced by its "
                        "six mutant arms",
    "test/run_spitgt.py": "verdict made inside tb_spitgt.v; priced by its "
                          "eight plusarg arms",
    "test/run_rxbw.py": "verdict made inside tb_rxbw.v; priced by its "
                        "over-rate sweep arms",
    "model/gate_pin_matrix.py": "matrix() computes a coverage map, not a "
                                "verdict: there is no 'always pass' answer",
    "test/gate_store_latch.py": "verdict made in main() from tb_store_latch.v's "
                                "and tb_rowmux.v's output; priced by its six "
                                "must-fire arms",
    "test/run_i2c.py": "verdict made inline in main() (rc |= per check against "
                       "sigrok's decode); priced by its M_IGNORE_ORDER arm",
    "test/run_recert.py": "verdicts made inline by say() in main() against "
                          "sigrok's decode, per clocked image",
    "test/run_pit_s12.py": "verdicts made inline in run_case()/main() against the "
                           "golden records; priced by its six M_S12_* arms",
    "test/run_pit_clk.py": "verdicts made inline in run_case()/main() against the "
                           "golden; priced by its eight M_CK_* arms",
    "test/run_pit_emit.py": "pure-Python checks inline in main() (spec text vs the "
                            "results bytes, parser round trip); no simulation",
    "test/run_pit_s3.py": "verdicts made inline in main() (problems appended per "
                          "case: capture, stages, snapshot, record); priced by its "
                          "MUTANTS arms, each of which must turn a case red",
    "test/run_ckack.py": "verdicts made inline by say() in main() against "
                         "sigrok's decode; priced by its mut_short / mut_long / "
                         "mut_under / noalt / oldtx / nack arms",
    "model/gate_meta.py": "this gate",
    "test/run_ftflush.py": "verdict made inline in main() from the bench's ASSERT tags per "
                           "image and flip; priced by its MUTANTS arms, each of which must "
                           "fire its named tag",
    "test/run_within_mf.py": "verdict made inline in main() per scenario (the abort, the timeout, "
                             "the timeout path): its scenarios ARE the must-fires",
    "fpga/sim/run_fpga_usb.py": "verdict made inline in main() (the glue's promises GREEN and the "
                                "USB-off build killed); priced by that USB-off arm",
    "test/run_slotbuf.py": "verdict made inline in main() from the bench's ASSERT tags and "
                           "clocked_conform's R4b line; priced by its MUTANTS arms and "
                           "M_SLOT_FILE_NONE",
    "test/run_usbpri.py": "verdict made inline in main() from the monitor's USBPRI lines and "
                          "summary counts (the USB lane's priority contract); priced by its "
                          "M_USB_PRI_PASSOVER arms, one per bench, each of which must fire USBPRI",
    "test/run_contracts.py": "verdict made inline in main() from contract_mon's ASSERT tags and "
                             "CMON counts, the engine's SLOTORD and the K6 replay's divergence "
                             "(fifteen RTL contracts); priced by its plants (M_CMON_DISP_UNREL "
                             "and the S_* scratch engines) and the model-side M_RK6_PLAIN_FLUSH, "
                             "each of which must fire its own check",
    # 12-02 (CI push 46855738363): the window-top, V2E2 backstop, clock recovery and CAN gates
    "test/run_window_top.py": "its only check is run_window.judge, imported (this file only picks "
                              "the top-of-range arms) -- the run_window.judge seam prices that "
                              "function; a seam here would re-run its four multi-million-cycle "
                              "arms, past the seam time limit. Its own must-fire is M_WIN_HI_GT",
    "test/run_v2e2_backstop.py": "verdict made inline in main() from the bench's S line (live0 / "
                                 "timeout0) and pe_isa's V2E2 refusal per image; priced by its "
                                 "M_V2E2_NO_BACKSTOP arm (the pc1 lane runs on, or the run wedges) "
                                 "and its M_V2E2_WIDE arm (V2E8: the end_wrap lane runs on)",
    # Track 0 (12-06): judged by a host check AND sigrok, which is pinned in sim2 only -- a
    # stubbed run would be red for the missing decoder, not for the stub
    "test/run_swd.py": "verdicts in main() from host_judge (the chip's 40 samples), the peer's "
                       "lines and sigrok's swd decode; priced by its noswitch / highsample / "
                       "badpar must-fire arms (and noswitch against sigrok)",
    "test/run_jtag.py": "verdicts in main() from host_judge (the chip's IDCODE bits), the TAP's "
                        "lines and sigrok's jtag decode; priced by its short / bypass "
                        "must-fire arms",
    "test/run_ps2.py": "verdicts in main() from host_judge (the chip's frames vs the device's), "
                       "and sigrok's ps2 decode per frame; priced by its late must-fire arm and "
                       "the corrupted-parity frame both judges must flag",
    "test/run_mdio.py": "verdicts in main() from host_judge (the chip's reads vs the PHY's registers) and sigrok's mdio frame summaries; priced by its wrongphy / highsample must-fire arms",
    "test/run_spiflash.py": "verdicts in main() from host_judge (the chip's ID bytes vs the flash's) and sigrok's spiflash RDID decode; priced by its wrongcmd arm and the M_CKRX_HEADER_PIN build (chip vs sigrok)",
    "test/run_spimodes.py": "verdicts in main() per mode (the mode off the dump, run_spiflash.host_judge, sigrok at the mode and at the wrong CPHA); priced by its mismatch / noinv / nopark must-fire arms",
    "test/run_i2cread.py": "verdicts in main() per arm from host_judge, sigrok's i2c sequence and timing_judge (UM10204 Sm minima off the dump); priced by its wrongaddr / fast / noguard must-fire arms",
    "test/run_irig.py": "verdicts in main() per arm (the realtime spacing and lock latency, frame_judge's IRIG-B reader, sigrok's pwm duties); priced by its shortunit / badframe must-fire arms",
    "test/run_dmx.py": "verdicts in main() per arm (wire_judge: slots, BREAK, MAB, every edge on grid; sigrok's dmx512; the busy arm's worst edge); priced by its loose / shortmab / shortbreak must-fire arms",
    "test/run_i2s.py": "verdicts in main() from receiver_judge (the words and the WS placement) and sigrok's i2s; priced by its wslate / sdrise must-fire arms",
    "test/run_nec.py": "verdicts in main() from nec_judge (sigrok's ir_nec: leader, address, command, no error) and carrier_judge (period, envelope); priced by its badcmd / fastcarrier must-fire arms",
    "test/run_manch.py": "verdicts in main() from decoder_judge (an edge-interval Manchester decoder, independent of symgen_model) and sigrok's ook; priced by its thomas / skew must-fire arms",
    # a1/crc (merged into a3/track0 12-06): run_crc was in the suite but in neither table
    "test/run_crc.py": "verdicts made inline in main() per arm, each judged on the wire "
                       "against crc_model; priced by its five M_CRC_* mutant builds, each red "
                       "on exactly its predicted arms",
    "test/run_10baset.py": "verdicts in main() from frame_judge (independent decoder + zlib.crc32 FCS and residue), tpidl and nlp_judge; priced by its M_CRC_EMIT_HOST / noemit / nlpfast must-fire arms",
    "test/run_smbus.py": "verdicts in main() from the device's lines, sigrok's i2c sequences against an independent PEC CRC, the verdict pin and the Standard-mode timing judge; priced by its M_CRC_CHECK_ALWAYS_OK / noemit must-fire arms and the corrupted-PEC arm",
    "test/run_recv.py": "verdict made inline in main() (the pushed bytes == the frame, live, "
                        "config_err); priced by its M_RECV_NO_REANCHOR arm and the REC_MASK "
                        "refusal arm",
    "test/run_can.py": "verdicts made inline in main() (bytes == the destuffed frame, CRC15_OK, "
                       "STUFF_ERR, each must-fire's red_if lambda); priced by its four M_CAN_* "
                       "arms (STUFF6, STUFF_NOFLAG, CRC_STALE, NO_SJW)",
    "fpga/sim/run_fpga_loader_xsim.py": "its one judge (compare) is priced inline by its own "
                                        "must-fires on planted transcripts (a changed, missing or "
                                        "reordered line, a missing scenario), run first; a "
                                        "seam would re-run iverilog's slow leg for nothing",
}

#: ⛔⛔ A GATE LEFT UNSTUBBED FOR A REASON THAT CAN BE FIXED IS A DEBT (Wilson
#: 11-10): gate -> (the item that owns putting its row back in SEAMS, the
#: point it must be back by). Each must be in NOT_STUBBABLE, have an owner and
#: a date, and RUN IN CI (stale_records.ci_problems: the rule of 11-09 -- a
#: debt nothing in CI shows is invisible). NOT stale_records.DEBT: that table
#: owns STALE gates, and the loader PASSES. When the loader runs under the
#: 30-min seam limit (the Verilator port, its four scenarios in parallel), its
#: row goes back in SEAMS (policy: `verdict` -> (True, [])) and this entry is
#: deleted. The seam and meta-slow job limits are NOT raised for it.
#: ⇒ EMPTY since 11-10: the loader's debt is paid (its scenarios in parallel,
#:   12m02s on iverilog) and its row is back in SEAMS. The check and its
#:   must-fires stay, for the next gate that cannot be stubbed in time.
META_DEBT: dict = {}

#: (gate, seam) -> finding id: stubs that stay GREEN today. Each must go red
#: when its finding is fixed, and is then STALE (red) until removed.
KNOWN_GAPS: dict = {
    # F2 (gate_tool_pinning.audit) CLOSED 10-24: its must-fires now go
    # through audit(), the dispatcher main() uses.
    # S2 (registered 11-15, agent 2's gate): no must-fire plants a decoder
    # defect -- e.g. 57e96cf's walk that stopped at the first REARM (13 of
    # usbdev's 106 words). Owner: agent 2 (an M_CS_DECODE_SHORT must-fire).
    ("model/gate_cert_stamp.py", "gate_cert_stamp.s2"):
        "S2 has no must-fire: stubbing the image-vs-lanes decode check stays green",
    # check 5 (registered 11-15, agent 2's gate): no must-fire plants a stale
    # or wrong budget record. Owner: agent 2.
    ("model/gate_lane_cert.py", "gate_lane_cert.check_budget"):
        "check 5 has no must-fire: stubbing the budget-record currency check stays green",
}

LINE = re.compile(r"^META-STUB \S+ \S+ calls=(\d+) rc=(\S+)", re.M)


#: ⛔ WILSON 11-15 (item 6): the gates whose seams need a CI-BUILT MEASUREMENT (the same
#: inputs ci/run_gates.sh's can_run names). Off CI with the input absent, their seams report
#: SKIPPED-CI -- NOT a pass: listed in the verdict line and in the push message. IN CI
#: (GITHUB_ACTIONS=true) a missing input is never skipped: the seam runs and is red.
CI_INPUTS = {
    "test/gate_coverage.py": "PE_COVERAGE_DAT",
    "model/a2/gate_um10204.py": "PE_PHASES_JSON",
    "model/gate_port_demand.py": "PE_REFILL_JSON",
    "model/gate_f2_local.py": "PE_NETLIST_COMB_JSON",
    "model/gate_cdc.py": "PE_NETLIST_CDCRAW_JSON",
    "model/gate_halt_reset.py": "PE_NETLIST_JSON",
}
#: seams of a CI_INPUTS gate that do NOT need its input (they run, and must go red, locally)
CI_INPUTS_NOT_NEEDED = {("model/gate_halt_reset.py", "gate_halt_reset.check_text")}
#: gates whose own must-fires rewrite a SHARED repo file in place (gate_sim_runs: the "MF
#: stale probe_cov file" plant truncates and rewrites a probe_cov manifest, then restores it).
#: Two stubbed copies of such a gate at once race: one reads the manifest mid-rewrite and dies
#: on an empty file (CI 48851775204, full-1: sim_run.check, JSONDecodeError, calls=None).
#: Their seams run one after another, in ONE pool task; every other seam keeps its own task.
SELF_EXCLUSIVE = {"model/gate_sim_runs.py"}
#: THE SLOW TIER'S PER-SEAM LIMIT IS 3600 s (12-12), about twice the slowest seam ever measured. It was
#: 1800 s, and CI runners vary: meta-2's whole job ran 128 / 153 / 221 min on the same code (48752365673,
#: 48851775204, 48955810434), its slowest seam uart_rx.build 16.8 / 20.9 / 30.0 min -- the third killed at
#: the limit; run_pit_s0.table_problems went 26.6 -> >30 min the same way (48851775204 meta-1). meta-slow's
#: job limit (330 min) still bounds a part. SEAM_TIMEOUT: a seam that needs MORE than the tier's limit,
#: each with its measured time.
#: run_poset_compile.judge (fast tier, 600 s): timed out at 600 s on a CI runner (52449929313, the only red
#: of its part); alone on one local core it goes red, as it must, in 174 s (12-29).
SLOW_SEAM_S = 3600
SEAM_TIMEOUT = {"run_poset_compile.judge": 1800}


def batches(todo):
    """pool tasks: each SELF_EXCLUSIVE gate's rows as one sequential batch, every other row alone"""
    out, grouped = [], {}
    for row in todo:
        if row[0] in SELF_EXCLUSIVE:
            if row[0] not in grouped:
                grouped[row[0]] = []
                out.append(grouped[row[0]])
            grouped[row[0]].append(row)
        else:
            out.append([row])
    return out


def skipped_ci(gate, env=None, seam=None):
    """the SKIPPED-CI reason for `gate` here, or None (run it). Never skips in CI."""
    env = os.environ if env is None else env
    var = CI_INPUTS.get(gate)
    if var is None or env.get("GITHUB_ACTIONS") == "true" or             (gate, seam) in CI_INPUTS_NOT_NEEDED:
        return None
    path = env.get(var, "")
    if path and os.path.isfile(path):
        return None
    return "%s unset or missing off CI (a CI-built measurement)" % var


def one(gate, seam, policy, timeout):
    why = skipped_ci(gate, seam=seam)
    if why is not None:
        return gate, seam, "SKIPPED-CI", None, why
    if policy == "OWED":
        return gate, seam, None, None, "its always-pass policy is OWED"
    try:
        r = subprocess.run([sys.executable, STUB, gate, seam, policy], cwd=ROOT,
                           capture_output=True, text=True, encoding="utf-8",
                           errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return gate, seam, None, None, "timed out after %ds" % timeout
    out = (r.stdout or "") + (r.stderr or "")
    m = LINE.search(out)
    calls = int(m.group(1)) if m else None
    first = next((l.strip() for l in out.splitlines() if "***" in l), "")
    if calls is None:
        # ⛔ 3c (10-24): a stub run that CRASHED printed no `***` line, so CI
        # said only "did not run to its end:" with nothing after it -- the
        # traceback is in the tail, so the tail is what is reported
        tail = [l.strip() for l in out.splitlines() if l.strip()][-4:]
        return gate, seam, r.returncode, calls, (first[:110] + " || tail: "
                                                 + " | ".join(tail))[:600]
    return gate, seam, r.returncode, calls, first[:110]


def gate_list():
    """The gates ci/run_gates.sh runs (its GATES=( ... ) array)."""
    with open(os.path.join(ROOT, "ci", "run_gates.sh"), encoding="utf-8") as fh:
        txt = fh.read()
    body = txt[txt.index("GATES=("):]
    body = body[:body.index("\n)")]
    return sorted(set(re.findall(r"^\s+([a-z][\w/.-]*\.(?:py|sh))", body, re.M)))


def coverage_problems(gates, seams=None, nots=None):
    """Every suite gate is in SEAMS or NOT_STUBBABLE, never both, and neither
    table names a gate the suite does not run."""
    seams = SEAMS if seams is None else seams
    nots = NOT_STUBBABLE if nots is None else nots
    have = {g for g, _s, _t, _p in seams}
    probs = []
    for g in gates:
        if g not in have and g not in nots:
            probs.append("%s is in the suite but in neither SEAMS nor "
                         "NOT_STUBBABLE -- unaudited" % g)
        if g in have and g in nots:
            probs.append("%s is in BOTH SEAMS and NOT_STUBBABLE" % g)
    for g in sorted((have | set(nots)) - set(gates)):
        if g != "model/gate_meta.py":
            probs.append("%s is in the meta registry but not in the suite" % g)
    return probs


def meta_debt_problems(debt=None, nots=None, texts=None):
    """[problem]: a META_DEBT entry not in NOT_STUBBABLE, without an owner or
    a date, or for a gate that does not run in CI."""
    import stale_records
    debt = META_DEBT if debt is None else debt
    nots = NOT_STUBBABLE if nots is None else nots
    out = ["META_DEBT names %s, which is not in NOT_STUBBABLE" % g
           for g in sorted(set(debt) - set(nots))]
    out += ["META_DEBT for %s has an empty owner or due-by point" % g
            for g, v in sorted(debt.items()) if not (v and v[0] and v[1])]
    out += stale_records.ci_problems(declared=set(debt), shown_by={}, texts=texts)
    return out


def judge(results, gaps):
    """[problem] -- the gate and its must-fire both call this."""
    probs = []
    for gate, seam, rc, calls, first in results:
        key = (gate, seam)
        if rc == "SKIPPED-CI":
            continue        # reported in the verdict line, never counted as a pass
        if rc is None:
            probs.append("%s %s: %s" % (gate, seam, first))
        elif calls == 0:
            probs.append("%s %s: the stub was NEVER CALLED -- the registry "
                         "names a function this gate does not use" % key)
        elif calls is None:
            probs.append("%s %s: the gate did not run to its end under the "
                         "stub (rc %s): %s" % (gate, seam, rc, first))
        elif rc == 0 and key not in gaps:
            probs.append("%s %s: STAYED GREEN with its check stubbed to pass "
                         "-- no must-fire prices it" % key)
        elif rc != 0 and key in gaps:
            probs.append("%s %s: went RED, so KNOWN_GAPS[%s] is stale -- "
                         "remove it" % (gate, seam, gaps[key][:3]))
    for key in gaps:
        if key not in {(g, s) for g, s, *_r in results} and \
                key not in {(g, s) for g, s, _t, _p in SEAMS}:
            probs.append("%s %s: a KNOWN_GAPS entry for no registered seam" % key)
    return probs


def select(tier, seam=None):
    """[(gate, seam, policy)] for a tier, or every row naming `seam` (one stub can feed two runners)."""
    if seam is not None:
        return [(g, s, p) for g, s, _t, p in SEAMS if s == seam]
    return [(g, s, p) for g, s, t, p in SEAMS if tier == "all" or t == tier]


def main() -> int:
    tier = "fast"
    if "--tier" in sys.argv:
        tier = sys.argv[sys.argv.index("--tier") + 1]
    if "--list" in sys.argv:
        # ⭐ THE CI MATRIX IS READ FROM SEAMS, never typed into the workflow:
        # a seam added here is in CI, and none can drop out silently (3b)
        import json
        # one CI job per SEAM, not per row: a stub shared by two runners
        # (usbdev.judge: run_usbaddr + run_usbrst) is one job that runs both
        seen = []
        for _g, s, _p in select(sys.argv[sys.argv.index("--list") + 1]):
            if s not in seen:
                seen.append(s)
        print(json.dumps(seen))
        return 0
    seam = sys.argv[sys.argv.index("--seam") + 1] if "--seam" in sys.argv else None
    jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 4
    todo = select(tier, seam)
    if seam is not None and not todo:
        print("  *** --seam %s names no SEAMS row (it would run nothing and pass)" % seam)
        print("  GATE meta: FAILED")
        return 1
    print()
    print("=" * 78)
    print("  META-TEST -- each gate's check stubbed to always pass must turn it red")
    print("=" * 78)
    print("  %s: %d seam(s) over %d gate(s), %d job(s)"
          % ("seam " + seam if seam else "tier " + tier, len(todo), len({g for g, _s, _p in todo}), jobs))
    timeout = SLOW_SEAM_S if tier != "fast" or seam is not None else 600
    with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
        results = [r for batch in ex.map(
            lambda rows: [one(g, sm, pol, SEAM_TIMEOUT.get(sm, timeout)) for g, sm, pol in rows],
            batches(todo))
            for r in batch]
    for gate, seam, rc, calls, first in sorted(results):
        gap = (gate, seam) in KNOWN_GAPS
        verdict = ("SKIPPED-CI  (%s)" % first if rc == "SKIPPED-CI" else
                   "red  ok" if rc not in (0, None) and calls
                   else "green  (KNOWN GAP %s)" % KNOWN_GAPS[(gate, seam)][:3]
                   if gap and rc == 0 else "*** rc=%s calls=%s" % (rc, calls))
        print("    %-34s %-44s %s" % (os.path.basename(gate), seam, verdict))
    rc = 0
    probs = judge(results, {k: v for k, v in KNOWN_GAPS.items()
                            if any((g, s) == k for g, s, _p in todo)})
    probs += coverage_problems(gate_list())
    probs += meta_debt_problems()
    for p in probs:
        print("  *** %s" % p)
        rc = 1
    # ---- must-fire: the judge rejects what it claims to ------------------
    print()
    print("  --- must-fire: the judge rejects what it claims to ---")
    g = ("model/x.py", "x.f")
    for what, res, gaps in (
            ("a stub that stayed green, undeclared", [g + (0, 3, "")], {}),
            ("a stub never called", [g + (1, 0, "")], {}),
            ("a declared gap that went red (stale)", [g + (1, 3, "")],
             {g: "F0: x"}),
            ("a run that did not reach its end", [g + (1, None, "boom")], {})):
        red = bool(judge(res, gaps))
        print("    %-46s %s" % (what, "red  ok" if red else "*** MISSED"))
        if not red:
            rc = 1
    for what, gl in (("a suite gate in neither table",
                      gate_list() + ["model/gate_new.py"]),):
        red = bool(coverage_problems(gl))
        print("    %-46s %s" % (what, "red  ok" if red else "*** MISSED"))
        if not red:
            rc = 1
    lo = "fpga/sim/run_fpga_loader.py"
    for what, dbt, nts in (
            ("a debt with an empty owner", {lo: ("", "the v2 lock")},
             dict(NOT_STUBBABLE, **{lo: "x"})),
            ("a debt for a gate not in NOT_STUBBABLE",
             {"model/gate_new.py": ("x", "y")}, NOT_STUBBABLE),
            ("a debt for a gate that does not run in CI", {lo: ("x", "y")},
             dict(NOT_STUBBABLE, **{lo: "x"}))):
        txt = None
        if what.endswith("in CI"):
            import stale_records
            tok, gts, flows = stale_records._ci_text()
            txt = (tok.replace(lo, "x/gone.py"), gts.replace(lo, "x/gone.py"),
                   flows.replace(lo, "x/gone.py"))
        red = bool(meta_debt_problems(dbt, nts, txt))
        print("    %-46s %s" % (what, "red  ok" if red else "*** MISSED"))
        if not red:
            rc = 1
    # SKIPPED-CI never in CI, and never off CI when the input is present (item 6)
    gc = "model/gate_cdc.py"
    for what, env, want in (
            ("a CI-only seam missing its input IN CI runs (red)",
             {"GITHUB_ACTIONS": "true"}, None),
            ("a CI-only seam with its input present runs",
             {"PE_NETLIST_CDCRAW_JSON": os.path.abspath(__file__)}, None),
            ("a CI-only seam missing its input off CI is SKIPPED-CI", {}, "skip")):
        got = skipped_ci(gc, env)
        ok = (got is None) if want is None else (got is not None)
        print("    %-46s %s" % (what, "ok" if ok else "*** MISSED"))
        if not ok:
            rc = 1
    # a SELF_EXCLUSIVE gate's seams never share the pool: one batch, nothing else in it
    rows = select("all", None)
    bt = batches(rows)
    for g in sorted(SELF_EXCLUSIVE):
        mine = [b for b in bt if any(r[0] == g for r in b)]
        n = sum(1 for r in rows if r[0] == g)
        ok = n > 1 and len(mine) == 1 and len(mine[0]) == n and all(r[0] == g for r in mine[0])
        print("    %-46s %s" % ("%s: %d seams, one sequential batch" % (os.path.basename(g), n),
                                "ok" if ok else "*** MISSED"))
        if not ok:
            rc = 1
    flat = [r for b in bt for r in b]
    ok = sorted(flat) == sorted(rows)
    print("    %-46s %s" % ("the batches run every row exactly once", "ok" if ok else "*** MISSED"))
    if not ok:
        rc = 1
    # every SEAM_TIMEOUT key names a real seam (a typo would silently keep the 1800 s limit)
    ok = all(select("all", k) for k in SEAM_TIMEOUT)
    print("    %-46s %s" % ("every SEAM_TIMEOUT key names a SEAMS row", "ok" if ok else "*** MISSED"))
    if not ok:
        rc = 1
    # a --seam that names no row would run nothing and pass (the CI matrix job)
    red = not select("slow", "no_such.seam")
    print("    %-46s %s" % ("a --seam naming no SEAMS row",
                            "red  ok" if red else "*** MISSED"))
    if not red:
        rc = 1
    print()
    skipped = sorted({(g, s) for g, s, r, _c, _f in results if r == "SKIPPED-CI"})
    if skipped:
        print("  SKIPPED-CI (not run here, NOT passed -- CI runs them): %d seam(s): %s"
              % (len(skipped), ", ".join(s for _g, s in skipped)))
    print("  GATE meta: %s" % ("FAILED" if rc else "PASSED" if not skipped else
                               "PASSED with %d seam(s) SKIPPED-CI" % len(skipped)))
    return rc


if __name__ == "__main__":
    sys.exit(main())
