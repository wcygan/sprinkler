import Lean
import SprinklerProofs.Guardrails
import SprinklerProofs.Histogram
import SprinklerProofs.Pacer
import SprinklerProofs.RxClassify
import SprinklerProofs.Sink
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
    `SprinklerProofs.Guardrails.validate_guardrails_sound,
    `SprinklerProofs.Guardrails.dscp_to_tos_spec,
    `SprinklerProofs.Guardrails.clamp_auto_spin_lead_spec,
    `SprinklerProofs.Histogram.bucket_index_in_bounds,
    `SprinklerProofs.Histogram.bucket_index_monotone,
    `SprinklerProofs.Histogram.record_ns_panic_free,
    `SprinklerProofs.Pacer.advance_normal,
    `SprinklerProofs.Pacer.advance_slipped_no_catchup_burst,
    `SprinklerProofs.Pacer.advance_never_panics,
    `SprinklerProofs.RxClassify.rx_queue_delay_ns_spec,
    `SprinklerProofs.RxClassify.rx_drop_tracker_observe_spec,
    `SprinklerProofs.RxClassify.classify_rx_event_precedence,
    `SprinklerProofs.Sink.missing_window_insert_spec,
    `SprinklerProofs.Sink.on_invalid_magic_spec,
    `SprinklerProofs.Sink.on_stamped_first_packet,
    `SprinklerProofs.Sink.on_stamped_inorder,
    `SprinklerProofs.Sink.on_stamped_multi_session_reset,
    `SprinklerProofs.Sink.on_stamped_large_gap_skip,
    `SprinklerProofs.Sink.burst_tracker_flush_spec,
    `SprinklerProofs.Sink.burst_tracker_observe_spec,
    `SprinklerProofs.Time.civil_from_days_valid_range,
    `SprinklerProofs.Time.unix_ns_to_utc_parts_valid,
    `SprinklerProofs.Wire.encode_decode_stamped_roundtrip,
    `SprinklerProofs.Wire.decode_stamped_bad_magic_returns_none,
    `SprinklerProofs.Wire.encode_stamped_short_returns_false,
    `SprinklerProofs.Wire.decode_stamped_short_returns_none
  ]
  for thm in theorems do
    checkNoForbiddenAxioms thm

end SprinklerProofs.Axioms
