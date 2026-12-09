import Aeneas
import SprinklerCore

/-!
# Verified Sequence-Matched Attribution Proofs (against Aeneas-extracted `sprinkler_core::correlate`)

Proves panic-freedom, zero-overflow bounds, strict 10-step host-and-indeterminate-before-wire
attribution precedence, wire-attribution soundness, clock-step and unmatched-TX non-wire
corollaries, and 4-way category partitioning directly on the Rust MIR extracted from
`crates/sprinkler-core/src/correlate.rs`.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Correlate

private theorem u64_gt_iff (a b : Std.U64) : (a > b) ↔ a.val > b.val := by
  constructor <;> intro h <;> scalar_tac

private theorem u64_zero_val : (0#u64).val = 0 := rfl

private def expected_class
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.AttributionClass :=
  if sample.rx_socket_drops.val > 0 then .RxSocketDrop
  else if sample.rx_clock_step = true then .ClockStep
  else if sample.tx_matched = true ∧ sample.send_late_us.val > th.tx_late_threshold_us.val then
    .LateTx
  else if sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val then
    .VmReadDelay
  else if sample.tx_matched = false ∧
      (sample.missing_seq.val > 0 ∨ sample.rx_delta_us.val > th.rx_gap_threshold_us.val) then
    .UnmatchedTx
  else if sample.missing_seq.val > 0 then .WireLossH4
  else if sample.recovered_seq.val > 0 ∧ sample.verified_wire_timing = false then
    .RecoveredReorder
  else if sample.rx_delta_us.val > th.rx_gap_threshold_us.val then
    if sample.verified_wire_timing = true then .WireBurstH3 else .UnverifiedRxGap
  else if sample.recovered_seq.val > 0 then .RecoveredReorder
  else .Clean

private theorem classify_event_eq_expected
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.classify_event sample th = ok (expected_class sample th) := by
  unfold correlate.classify_event expected_class
  simp only [u64_gt_iff, u64_zero_val]
  by_cases hdrop : sample.rx_socket_drops.val > 0
  · simp [hdrop]
  · simp only [hdrop, ↓reduceIte]
    cases hclk : sample.rx_clock_step
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hmatch : sample.tx_matched
      · simp only [Bool.false_eq_true, false_and, true_and, ↓reduceIte]
        by_cases hvm : sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val
        · simp [hvm]
        · simp only [hvm, ↓reduceIte]
          by_cases hmiss : sample.missing_seq.val > 0
          · simp [hmiss]
          · simp only [hmiss, false_or, ↓reduceIte]
            by_cases hgap : sample.rx_delta_us.val > th.rx_gap_threshold_us.val
            · simp [hgap]
            · simp only [hgap, ↓reduceIte]
              by_cases hrec : sample.recovered_seq.val > 0
              · cases hver : sample.verified_wire_timing <;> simp [hrec]
              · simp [hrec]
      · simp only [true_and, Bool.true_eq_false, false_and, ↓reduceIte]
        by_cases hlate : sample.send_late_us.val > th.tx_late_threshold_us.val
        · simp [hlate]
        · simp only [hlate, ↓reduceIte]
          by_cases hvm : sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val
          · simp [hvm]
          · simp only [hvm, ↓reduceIte]
            by_cases hmiss : sample.missing_seq.val > 0
            · simp [hmiss]
            · simp only [hmiss, ↓reduceIte]
              by_cases hrec : sample.recovered_seq.val > 0
              · cases hver : sample.verified_wire_timing
                · simp [hrec]
                · by_cases hgap : sample.rx_delta_us.val > th.rx_gap_threshold_us.val <;>
                    simp [hrec, hgap]
              · by_cases hgap : sample.rx_delta_us.val > th.rx_gap_threshold_us.val
                · cases hver : sample.verified_wire_timing <;> simp [hrec, hgap]
                · simp [hrec, hgap]
    · simp

@[step]
theorem classify_event_never_panics
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.classify_event sample th ⦃ _ => True ⦄ := by
  rw [classify_event_eq_expected]
  simp

theorem classify_rx_socket_drop_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val > 0) :
    correlate.classify_event sample th ⦃ cls => cls = .RxSocketDrop ⦄ := by
  rw [classify_event_eq_expected]
  simp [expected_class, hdrop]

theorem classify_clock_step_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = true) :
    correlate.classify_event sample th ⦃ cls => cls = .ClockStep ⦄ := by
  rw [classify_event_eq_expected]
  simp [expected_class, hdrop, hclk]

theorem classify_late_tx_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hlate : sample.send_late_us.val > th.tx_late_threshold_us.val) :
    correlate.classify_event sample th ⦃ cls => cls = .LateTx ⦄ := by
  rw [classify_event_eq_expected]
  simp [expected_class, hdrop, hclk, hmatch, hlate]

theorem classify_vm_read_delay_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hlate : sample.tx_matched = true → sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) :
    correlate.classify_event sample th ⦃ cls => cls = .VmReadDelay ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.tx_matched = true ∧ sample.send_late_us.val > th.tx_late_threshold_us.val) := by
    intro ⟨hm, hgt⟩
    have hle := hlate hm
    omega
  simp [expected_class, hdrop, hclk, hno_late, hvm]

theorem classify_unmatched_tx_blocks_wire
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hunmatched : sample.tx_matched = false)
    (hanom : sample.missing_seq.val > 0 ∨ sample.rx_delta_us.val > th.rx_gap_threshold_us.val) :
    correlate.classify_event sample th ⦃ cls => cls = .UnmatchedTx ⦄ := by
  rw [classify_event_eq_expected]
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  simp [expected_class, hdrop, hclk, hunmatched, hno_vm, hanom]

theorem classify_wire_loss_h4_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hmiss : sample.missing_seq.val > 0) :
    correlate.classify_event sample th ⦃ cls => cls = .WireLossH4 ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.send_late_us.val > th.tx_late_threshold_us.val) := by omega
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  simp [expected_class, hdrop, hclk, hmatch, hno_late, hno_vm, hmiss]

theorem classify_recovered_reorder_never_wire_loss
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hmiss : sample.missing_seq.val = 0)
    (hrec : sample.recovered_seq.val > 0)
    (hunver : sample.verified_wire_timing = false) :
    correlate.classify_event sample th ⦃ cls => cls = .RecoveredReorder ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.send_late_us.val > th.tx_late_threshold_us.val) := by omega
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  simp [expected_class, hdrop, hclk, hmatch, hno_late, hno_vm, hmiss, hrec, hunver]

theorem classify_wire_burst_h3_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hmiss : sample.missing_seq.val = 0)
    (hgap : sample.rx_delta_us.val > th.rx_gap_threshold_us.val)
    (hver : sample.verified_wire_timing = true) :
    correlate.classify_event sample th ⦃ cls => cls = .WireBurstH3 ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.send_late_us.val > th.tx_late_threshold_us.val) := by omega
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  simp [expected_class, hdrop, hclk, hmatch, hno_late, hno_vm, hmiss, hgap, hver]

theorem classify_unverified_rx_gap_never_wire_burst
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hmiss : sample.missing_seq.val = 0)
    (hrec : sample.recovered_seq.val = 0)
    (hgap : sample.rx_delta_us.val > th.rx_gap_threshold_us.val)
    (hunver : sample.verified_wire_timing = false) :
    correlate.classify_event sample th ⦃ cls => cls = .UnverifiedRxGap ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.send_late_us.val > th.tx_late_threshold_us.val) := by omega
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  simp [expected_class, hdrop, hclk, hmatch, hno_late, hno_vm, hmiss, hrec, hgap, hunver]

theorem classify_clean_sound
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.classify_event sample th ⦃ cls =>
      cls = .Clean ↔
        sample.rx_socket_drops.val = 0 ∧
        sample.rx_clock_step = false ∧
        (sample.tx_matched = true → sample.send_late_us.val ≤ th.tx_late_threshold_us.val) ∧
        sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val ∧
        sample.missing_seq.val = 0 ∧
        sample.recovered_seq.val = 0 ∧
        sample.rx_delta_us.val ≤ th.rx_gap_threshold_us.val ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok, expected_class]
  split_ifs <;> simp_all <;> omega

theorem wire_attribution_sound
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.classify_event sample th ⦃ cls =>
      (cls = .WireLossH4 →
        sample.rx_socket_drops.val = 0 ∧
        sample.rx_clock_step = false ∧
        sample.tx_matched = true ∧
        sample.send_late_us.val ≤ th.tx_late_threshold_us.val ∧
        sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val ∧
        sample.missing_seq.val > 0) ∧
      (cls = .WireBurstH3 →
        sample.rx_socket_drops.val = 0 ∧
        sample.rx_clock_step = false ∧
        sample.tx_matched = true ∧
        sample.send_late_us.val ≤ th.tx_late_threshold_us.val ∧
        sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val ∧
        sample.missing_seq.val = 0 ∧
        sample.rx_delta_us.val > th.rx_gap_threshold_us.val ∧
        sample.verified_wire_timing = true) ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok, expected_class]
  split_ifs <;> simp_all

theorem clock_step_never_wire_attributed
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hclk : sample.rx_clock_step = true) :
    correlate.classify_event sample th ⦃ cls =>
      correlate.is_wire_attributed cls = ok false ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok, expected_class, hclk]
  split_ifs <;> simp [correlate.is_wire_attributed]

theorem unmatched_tx_never_wire_attributed
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hunmatched : sample.tx_matched = false) :
    correlate.classify_event sample th ⦃ cls =>
      correlate.is_wire_attributed cls = ok false ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok, expected_class, hunmatched]
  split_ifs <;> simp_all [correlate.is_wire_attributed]

theorem wire_and_host_disjoint (cls : correlate.AttributionClass) :
    (do
      let w ← correlate.is_wire_attributed cls
      let h ← correlate.is_host_attributed cls
      ok (w, h)) ⦃ (w, h) => ¬(w = true ∧ h = true) ⦄ := by
  cases cls <;> simp [correlate.is_wire_attributed, correlate.is_host_attributed]

theorem attribution_partition_disjoint_and_exhaustive (cls : correlate.AttributionClass) :
    (do
      let w ← correlate.is_wire_attributed cls
      let h ← correlate.is_host_attributed cls
      let i ← correlate.is_indeterminate cls
      ok (w, h, i)) ⦃ (w, h, i) =>
      (w = true ∧ h = false ∧ i = false ∧ cls ≠ .Clean) ∨
      (w = false ∧ h = true ∧ i = false ∧ cls ≠ .Clean) ∨
      (w = false ∧ h = false ∧ i = true ∧ cls ≠ .Clean) ∨
      (w = false ∧ h = false ∧ i = false ∧ cls = .Clean) ⦄ := by
  cases cls <;> simp [correlate.is_wire_attributed, correlate.is_host_attributed,
    correlate.is_indeterminate]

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
