import Aeneas
import SprinklerCore

/-!
# Verified Sequence-Matched Attribution Proofs (against Aeneas-extracted `sprinkler_core::correlate`)

Proves panic-freedom, zero-overflow bounds, strict host-before-wire attribution precedence,
and wire-attribution soundness directly on the Rust MIR extracted from
`crates/sprinkler-core/src/correlate.rs`.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Correlate

@[step]
theorem classify_event_never_panics
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.classify_event sample th ⦃ _ => True ⦄ := by
  unfold correlate.classify_event
  step*

theorem classify_rx_socket_drop_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val > 0) :
    correlate.classify_event sample th ⦃ cls => cls = .RxSocketDrop ⦄ := by
  unfold correlate.classify_event
  step*

theorem classify_late_tx_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hlate : sample.send_late_us.val > th.tx_late_threshold_us.val) :
    correlate.classify_event sample th ⦃ cls => cls = .LateTx ⦄ := by
  unfold correlate.classify_event
  step*

theorem classify_vm_read_delay_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) :
    correlate.classify_event sample th ⦃ cls => cls = .VmReadDelay ⦄ := by
  unfold correlate.classify_event
  step*

theorem classify_wire_loss_h4_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hmiss : sample.missing_seq.val > 0) :
    correlate.classify_event sample th ⦃ cls => cls = .WireLossH4 ⦄ := by
  unfold correlate.classify_event
  step*

theorem classify_wire_burst_h3_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hmiss : sample.missing_seq.val = 0)
    (hgap : sample.rx_delta_us.val > th.rx_gap_threshold_us.val) :
    correlate.classify_event sample th ⦃ cls => cls = .WireBurstH3 ⦄ := by
  unfold correlate.classify_event
  step*

theorem classify_clean_sound
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.classify_event sample th ⦃ cls =>
      cls = .Clean ↔
        sample.rx_socket_drops.val = 0 ∧
        sample.send_late_us.val ≤ th.tx_late_threshold_us.val ∧
        sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val ∧
        sample.missing_seq.val = 0 ∧
        sample.rx_delta_us.val ≤ th.rx_gap_threshold_us.val ⦄ := by
  unfold correlate.classify_event
  step*

theorem wire_attribution_sound
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.classify_event sample th ⦃ cls =>
      (cls = .WireLossH4 →
        sample.rx_socket_drops.val = 0 ∧
        sample.send_late_us.val ≤ th.tx_late_threshold_us.val ∧
        sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val ∧
        sample.missing_seq.val > 0) ∧
      (cls = .WireBurstH3 →
        sample.rx_socket_drops.val = 0 ∧
        sample.send_late_us.val ≤ th.tx_late_threshold_us.val ∧
        sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val ∧
        sample.missing_seq.val = 0 ∧
        sample.rx_delta_us.val > th.rx_gap_threshold_us.val) ⦄ := by
  unfold correlate.classify_event
  step*

theorem wire_and_host_disjoint (cls : correlate.AttributionClass) :
    (do
      let w ← correlate.is_wire_attributed cls
      let h ← correlate.is_host_attributed cls
      ok (w, h)) ⦃ (w, h) => ¬(w = true ∧ h = true) ⦄ := by
  cases cls <;> simp [correlate.is_wire_attributed, correlate.is_host_attributed]

private theorem saturating_sub_val (a b : Std.U64) :
    (UScalar.saturating_sub a b).val = a.val - b.val := by
  have hlt : a.val - b.val < 2 ^ 64 := by
    have h := a.hBounds
    simp only [UScalarTy.numBits] at h
    omega
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

theorem compute_send_late_us_spec (actual_ns scheduled_ns : Std.U64) :
    correlate.compute_send_late_us actual_ns scheduled_ns ⦃ late =>
      late.val = (actual_ns.val - scheduled_ns.val) / 1000 ∧
      late.val ≤ actual_ns.val ⦄ := by
  unfold correlate.compute_send_late_us
  simp only [core.num.U64.saturating_sub, lift]
  step*
  have hsub := saturating_sub_val actual_ns scheduled_ns
  omega

theorem compute_gap_excess_us_spec (rx_delta_us expected_interval_us : Std.U64) :
    correlate.compute_gap_excess_us rx_delta_us expected_interval_us ⦃ excess =>
      excess.val = rx_delta_us.val - expected_interval_us.val ∧
      excess.val ≤ rx_delta_us.val ⦄ := by
  unfold correlate.compute_gap_excess_us
  simp only [core.num.U64.saturating_sub]
  step*
  have hsub := saturating_sub_val rx_delta_us expected_interval_us
  omega

theorem compute_burst_compression_us_spec (tx_span_us rx_span_us : Std.U64) :
    correlate.compute_burst_compression_us tx_span_us rx_span_us ⦃ comp =>
      comp.val = tx_span_us.val - rx_span_us.val ∧
      comp.val ≤ tx_span_us.val ⦄ := by
  unfold correlate.compute_burst_compression_us
  simp only [core.num.U64.saturating_sub]
  step*
  have hsub := saturating_sub_val tx_span_us rx_span_us
  omega

theorem is_compressed_burst_sound (tx_span_us rx_span_us packet_count : Std.U64) :
    correlate.is_compressed_burst tx_span_us rx_span_us packet_count ⦃ b =>
      b = true →
        packet_count.val ≥ 3 ∧
        tx_span_us.val > rx_span_us.val ∧
        rx_span_us.val * 4 ≤ tx_span_us.val ⦄ := by
  unfold correlate.is_compressed_burst
  step*

end SprinklerProofs.Correlate
