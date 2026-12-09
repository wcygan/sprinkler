import Lean
import SprinklerProofs.Bimodal
import SprinklerProofs.Correlate
import SprinklerProofs.Guardrails
import SprinklerProofs.Histogram
import SprinklerProofs.Pacer
import SprinklerProofs.RxClassify
import SprinklerProofs.Sink
import SprinklerProofs.Sweep
import SprinklerProofs.Time
import SprinklerProofs.Wire

/-!
# Compile-Time Axiom Audit

Fails `lake build` if any verified headline theorem depends on `sorryAx` or any
non-standard/custom axiom beyond Lean 4's trusted kernel axioms
(`propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
-/

namespace SprinklerProofs.Axioms

open Lean Elab Command

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

private def checkNoForbiddenAxioms (declName : Name) : CommandElabM Unit := do
  let axioms ← Lean.collectAxioms declName
  for ax in axioms do
    if ax ∉ allowedAxioms then
      throwError "Theorem `{declName}` depends on forbidden axiom `{ax}`"

run_cmd do
  let theorems : List Name := [
    `SprinklerProofs.Bimodal.classify_hold_partition,
    `SprinklerProofs.Bimodal.classify_hold_never_panics,
    `SprinklerProofs.Bimodal.should_bookmark_rejects_within_cooldown,
    `SprinklerProofs.Bimodal.should_bookmark_rejects_below_threshold,
    `SprinklerProofs.Bimodal.should_bookmark_accepts_after_cooldown,
    `SprinklerProofs.Bimodal.should_bookmark_first_event,
    `SprinklerProofs.Bimodal.should_bookmark_never_panics,
    `SprinklerProofs.Bimodal.verify_sawtooth_pair_spec,
    `SprinklerProofs.Bimodal.sawtooth_observe_bounds,
    `SprinklerProofs.Bimodal.sawtooth_drain_window_spec,
    `SprinklerProofs.Bimodal.is_zero_loss_sawtooth_sound,
    `SprinklerProofs.Bimodal.should_emit_heartbeat_spec,
    `SprinklerProofs.Bimodal.compute_observation_lag_ns_spec,
    `SprinklerProofs.Bimodal.compute_observation_lag_ms_spec,
    `SprinklerProofs.Bimodal.stream_idle_ns_spec,
    `SprinklerProofs.Bimodal.source_clock_skew_ns_spec,
    `SprinklerProofs.Bimodal.is_source_time_current_spec,
    `SprinklerProofs.Bimodal.watcher_coverage_on_connect_spec,
    `SprinklerProofs.Bimodal.watcher_coverage_on_line_spec,
    `SprinklerProofs.Bimodal.watcher_coverage_observe_event_time_monotone,
    `SprinklerProofs.Bimodal.observe_event_time_checked_spec,
    `SprinklerProofs.Bimodal.watcher_coverage_on_hold_spec,
    `SprinklerProofs.Bimodal.watcher_coverage_on_bookmark_spec,
    `SprinklerProofs.Bimodal.watcher_coverage_heartbeat_due_spec,
    `SprinklerProofs.Bimodal.watcher_coverage_lines_since_last_hb_spec,
    `SprinklerProofs.Bimodal.watcher_coverage_source_advances_since_last_hb_spec,
    `SprinklerProofs.Bimodal.watcher_coverage_source_idle_ns_spec,
    `SprinklerProofs.Bimodal.watcher_coverage_line_idle_ns_spec,
    `SprinklerProofs.Bimodal.watcher_coverage_on_heartbeat_spec,
    `SprinklerProofs.Bimodal.classify_periodic_heartbeat_spec,
    `SprinklerProofs.Bimodal.stalled_without_source_advance_never_periodic,
    `SprinklerProofs.Bimodal.stalled_after_freshness_deadline_never_periodic,
    `SprinklerProofs.Bimodal.backlog_old_source_never_periodic,
    `SprinklerProofs.Bimodal.future_skew_source_never_periodic,
    `SprinklerProofs.Bimodal.on_heartbeat_then_no_advance_forces_stalled,
    `SprinklerProofs.Bimodal.on_heartbeat_then_on_line_forces_stalled,
    `SprinklerProofs.Bimodal.on_line_without_source_advance_remains_stalled,
    `SprinklerProofs.Bimodal.observe_event_time_advance_enables_periodic,
    `SprinklerProofs.Bimodal.classify_stream_health_spec,
    `SprinklerProofs.Bimodal.connect_without_source_is_unproven,
    `SprinklerProofs.Correlate.classify_event_never_panics,
    `SprinklerProofs.Correlate.classify_rx_socket_drop_precedence,
    `SprinklerProofs.Correlate.classify_clock_step_precedence,
    `SprinklerProofs.Correlate.classify_late_tx_precedence,
    `SprinklerProofs.Correlate.classify_sender_gap_precedence,
    `SprinklerProofs.Correlate.classify_vm_read_delay_precedence,
    `SprinklerProofs.Correlate.classify_duplicate_or_reorder_precedence,
    `SprinklerProofs.Correlate.classify_unmatched_tx_blocks_wire,
    `SprinklerProofs.Correlate.classify_unconfirmed_missing_seq_blocks_wire,
    `SprinklerProofs.Correlate.classify_confirmed_send_loss_precedence,
    `SprinklerProofs.Correlate.classify_verified_path_hold_burst_precedence,
    `SprinklerProofs.Correlate.classify_verified_path_hold_gap_precedence,
    `SprinklerProofs.Correlate.classify_recovered_reorder_never_wire_loss,
    `SprinklerProofs.Correlate.classify_app_observed_burst_never_verified_path_hold,
    `SprinklerProofs.Correlate.classify_unverified_rx_gap_never_wire_burst,
    `SprinklerProofs.Correlate.classify_clean_sound,
    `SprinklerProofs.Correlate.wire_attribution_sound,
    `SprinklerProofs.Correlate.clock_step_never_wire_attributed,
    `SprinklerProofs.Correlate.sender_gap_never_wire_attributed,
    `SprinklerProofs.Correlate.duplicate_or_reorder_never_wire_attributed,
    `SprinklerProofs.Correlate.invalid_rx_adjacency_never_verified_path_hold,
    `SprinklerProofs.Correlate.no_added_rx_gap_blocks_verified_gap_hold,
    `SprinklerProofs.Correlate.unverified_burst_without_kernel_evidence_never_path_hold,
    `SprinklerProofs.Correlate.unconfirmed_missing_seq_never_wire_attributed,
    `SprinklerProofs.Correlate.unmatched_tx_never_wire_attributed,
    `SprinklerProofs.Correlate.wire_and_host_disjoint,
    `SprinklerProofs.Correlate.attribution_partition_disjoint_and_exhaustive,
    `SprinklerProofs.Correlate.compute_send_late_us_spec,
    `SprinklerProofs.Correlate.compute_gap_excess_us_spec,
    `SprinklerProofs.Correlate.compute_burst_compression_us_spec,
    `SprinklerProofs.Correlate.is_compressed_burst_sound,
    `SprinklerProofs.Correlate.compute_added_rx_gap_us_spec,
    `SprinklerProofs.Correlate.added_gap_threshold_us_spec,
    `SprinklerProofs.Correlate.is_sender_gap_spec,
    `SprinklerProofs.Correlate.has_confirmed_added_rx_gap_spec,
    `SprinklerProofs.Correlate.is_valid_rx_adjacency_spec,
    `SprinklerProofs.Correlate.equal_or_backward_seq_never_valid_adjacency,
    `SprinklerProofs.Correlate.has_verified_path_hold_spec,
    `SprinklerProofs.Correlate.is_companion_duplicate_receipt_spec,
    `SprinklerProofs.Correlate.explicit_first_arrival_never_companion_duplicate,
    `SprinklerProofs.Correlate.distinct_receipt_ids_never_companion_duplicate,
    `SprinklerProofs.Guardrails.validate_guardrails_sound,
    `SprinklerProofs.Guardrails.dscp_to_tos_spec,
    `SprinklerProofs.Guardrails.clamp_auto_spin_lead_spec,
    `SprinklerProofs.Histogram.bucket_index_in_bounds,
    `SprinklerProofs.Histogram.bucket_index_monotone,
    `SprinklerProofs.Histogram.record_ns_panic_free,
    `SprinklerProofs.Pacer.advance_normal,
    `SprinklerProofs.Pacer.advance_slipped_no_catchup_burst,
    `SprinklerProofs.Pacer.advance_never_panics,
    `SprinklerProofs.Pacer.strict_overshoot_threshold_us_spec,
    `SprinklerProofs.Pacer.warn_overshoot_threshold_us_spec,
    `SprinklerProofs.Pacer.classify_timer_overshoot_partition,
    `SprinklerProofs.Pacer.classify_timer_overshoot_never_panics,
    `SprinklerProofs.Pacer.timer_preflight_strict_ok_spec,
    `SprinklerProofs.RxClassify.rx_queue_delay_ns_spec,
    `SprinklerProofs.RxClassify.checked_rx_queue_delay_ns_spec,
    `SprinklerProofs.RxClassify.checked_kernel_rx_gap_ns_spec,
    `SprinklerProofs.RxClassify.valid_kernel_gap_spec,
    `SprinklerProofs.RxClassify.is_wall_clock_step_spec,
    `SprinklerProofs.RxClassify.detect_rx_clock_step_spec,
    `SprinklerProofs.RxClassify.rx_drop_tracker_observe_spec,
    `SprinklerProofs.RxClassify.classify_rx_event_precedence,
    `SprinklerProofs.RxClassify.evaluate_rx_packet_never_panics,
    `SprinklerProofs.RxClassify.evaluate_rx_packet_backward_kernel_never_wire_burst,
    `SprinklerProofs.RxClassify.evaluate_rx_packet_backward_dequeue_preserves_none,
    `SprinklerProofs.RxClassify.evaluate_rx_packet_stable_compression_wire_burst,
    `SprinklerProofs.Sink.missing_window_insert_spec,
    `SprinklerProofs.Sink.missing_window_clear_spec,
    `SprinklerProofs.Sink.missing_window_remove_spec,
    `SprinklerProofs.Sink.closing_ledger_insert_spec,
    `SprinklerProofs.Sink.closing_ledger_remove_spec,
    `SprinklerProofs.Sink.closing_ledger_transfer_spec,
    `SprinklerProofs.Sink.closing_ledger_overflow_exact_257,
    `SprinklerProofs.Sink.loss_accounting_provisional_spec,
    `SprinklerProofs.Sink.retired_sessions_contains_spec,
    `SprinklerProofs.Sink.retired_sessions_insert_spec,
    `SprinklerProofs.Sink.should_reset_session_v2_spec,
    `SprinklerProofs.Sink.on_invalid_magic_spec,
    `SprinklerProofs.Sink.on_stamped_first_packet,
    `SprinklerProofs.Sink.on_stamped_inorder,
    `SprinklerProofs.Sink.on_stamped_multi_session_reset,
    `SprinklerProofs.Sink.on_stamped_v2_session_switch_resets_any_seq,
    `SprinklerProofs.Sink.on_stamped_v2_session_switch_records_closing_overflow,
    `SprinklerProofs.Sink.on_stamped_v2_retired_straggler_preserves_active_session,
    `SprinklerProofs.Sink.on_stamped_v2_boundary_straggler_reconciles_closing_loss,
    `SprinklerProofs.Sink.on_stamped_v2_retired_straggler_unmatched_leaves_missing_unchanged,
    `SprinklerProofs.Sink.on_stamped_v2_same_session_never_resets,
    `SprinklerProofs.Sink.on_stamped_large_gap_skip,
    `SprinklerProofs.Sink.on_stamped_large_gap_skip_sets_provisional,
    `SprinklerProofs.Sink.on_stamped_incremental_gap_overflow_sets_provisional,
    `SprinklerProofs.Sink.burst_tracker_flush_spec,
    `SprinklerProofs.Sink.burst_tracker_observe_spec,
    `SprinklerProofs.Sweep.arm_for_block_spec,
    `SprinklerProofs.Sweep.arm_for_block_pair_covers_both_arms,
    `SprinklerProofs.Sweep.arm_for_block_alternates_adjacent_pairs,
    `SprinklerProofs.Sweep.latin_square_arm_spec,
    `SprinklerProofs.Sweep.latin_square_two_arms_eq_arm_for_block,
    `SprinklerProofs.Sweep.validate_sweep_arm_preserves_guardrails,
    `SprinklerProofs.Sweep.pacing_gate_passed_sound,
    `SprinklerProofs.Time.civil_from_days_valid_range,
    `SprinklerProofs.Time.unix_ns_to_utc_parts_valid,
    `SprinklerProofs.Wire.encode_decode_stamped_roundtrip,
    `SprinklerProofs.Wire.decode_stamped_bad_magic_returns_none,
    `SprinklerProofs.Wire.encode_stamped_short_returns_false,
    `SprinklerProofs.Wire.decode_stamped_short_returns_none,
    `SprinklerProofs.Wire.write_u32_be_spec,
    `SprinklerProofs.Wire.read_u32_be_spec,
    `SprinklerProofs.Wire.interval_ns_to_wire_us_spec,
    `SprinklerProofs.Wire.tos_to_dscp_spec,
    `SprinklerProofs.Wire.is_dscp_remarked_spec,
    `SprinklerProofs.Wire.encode_stamped_v2_short_returns_false,
    `SprinklerProofs.Wire.decode_stamped_packet_short_returns_none,
    `SprinklerProofs.Wire.decode_stamped_packet_bad_magic_returns_none,
    `SprinklerProofs.Wire.decode_stamped_packet_never_panics,
    `SprinklerProofs.Wire.encode_decode_stamped_v2_roundtrip,
    `SprinklerProofs.Wire.encode_stamped_auto_short_returns_zero,
    `SprinklerProofs.Wire.encode_stamped_auto_v1_fallback_roundtrip,
    `SprinklerProofs.Wire.encode_stamped_auto_v2_roundtrip,
    `SprinklerProofs.Wire.decode_stamped_packet_v1_zero_padded_fallback
  ]
  for thm in theorems do
    checkNoForbiddenAxioms thm

end SprinklerProofs.Axioms
