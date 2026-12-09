import Aeneas
import SprinklerCore

/-!
# Verified Sequence-Matched Attribution Proofs (against Aeneas-extracted `sprinkler_core::correlate`)

Proves panic-freedom, zero-overflow bounds, strict 13-step host-and-indeterminate-before-wire
attribution precedence, forward same-session RX adjacency soundness, duplicate/reorder isolation,
sender-gap and added-RX-gap soundness, kernel-evidence soundness for userspace-only bursts,
unconfirmed-missing-sequence blocking, wire-attribution soundness, non-wire corollaries, and
4-way category partitioning across all 13 `AttributionClass` variants directly on the Rust MIR
extracted from `crates/sprinkler-core/src/correlate.rs`.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Correlate

private theorem u64_gt_iff (a b : Std.U64) : (a > b) ↔ a.val > b.val := by
  constructor <;> intro h <;> scalar_tac

private theorem u64_lt_iff (a b : Std.U64) : (a < b) ↔ a.val < b.val := by
  constructor <;> intro h <;> scalar_tac

private theorem u64_zero_val : (0#u64).val = 0 := rfl

private theorem saturating_sub_val (a b : Std.U64) :
    (UScalar.saturating_sub a b).val = a.val - b.val := by
  have hlt : a.val - b.val < 2 ^ 64 := by
    have h := a.hBounds
    simp only [UScalarTy.numBits] at h
    omega
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

private theorem saturating_add_val (a b : Std.U64) :
    (UScalar.saturating_add a b).val = min U64.max (a.val + b.val) := by
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max]
  have hmax : U64.max = 18446744073709551615 := by scalar_tac
  have ha : a.bv.toNat ≤ 18446744073709551615 := by have := a.bv.isLt; omega
  have hb : b.bv.toNat ≤ 18446744073709551615 := by have := b.bv.isLt; omega
  have hbits : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
  rw [hbits, hmax]
  omega

private theorem u64_gt_min_max_iff (x : Std.U64) (a b : Nat) :
    x.val > min U64.max (a + b) ↔ x.val > a + b := by
  have hx : x.val ≤ U64.max := by scalar_tac
  omega

private theorem ok_ite {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b) = ok (if c then a else b) := by
  split_ifs <;> rfl

private theorem ite_ne_of {α : Type} {c : Prop} [Decidable c] {a b x : α}
    (ha : a ≠ x) (hb : b ≠ x) : (if c then a else b) ≠ x := by
  by_cases h : c <;> simp [h, ha, hb]

private theorem ite_eq_right_of_ne {α : Type} {c : Prop} [Decidable c] {a b x : α}
    (ha : a ≠ x) : (if c then a else b) = x ↔ ¬c ∧ b = x := by
  by_cases h : c <;> simp [h, ha]

private theorem ite_eq_left_of_ne {α : Type} {c : Prop} [Decidable c] {b x : α}
    (hb : b ≠ x) : (if c then x else b) = x ↔ c := by
  by_cases h : c <;> simp [h, hb]

private abbrev expected_verified_path_hold
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) : Prop :=
  sample.tx_delta_known = true ∧
  sample.rx_adjacency_valid = true ∧
  sample.duplicate_or_reorder = false ∧
  (sample.verified_kernel_burst = true ∨
    (sample.verified_kernel_gap = true ∧
     sample.rx_delta_us.val > th.rx_gap_threshold_us.val ∧
     sample.rx_delta_us.val > sample.tx_delta_us.val ∧
     sample.rx_delta_us.val - sample.tx_delta_us.val >
       th.rx_gap_threshold_us.val - th.expected_interval_us.val))

private theorem is_sender_gap_eq
    (tx_delta_us : Std.U64) (th : correlate.CorrelateThresholds) :
    correlate.is_sender_gap tx_delta_us th =
      ok (decide (tx_delta_us.val > th.expected_interval_us.val + th.tx_late_threshold_us.val)) := by
  unfold correlate.is_sender_gap
  simp only [core.num.U64.saturating_add, lift, bind_ok]
  congr 1
  rw [decide_eq_decide, u64_gt_iff, saturating_add_val, u64_gt_min_max_iff]

private theorem has_confirmed_added_rx_gap_eq
    (rx_delta_us tx_delta_us : Std.U64) (th : correlate.CorrelateThresholds) :
    correlate.has_confirmed_added_rx_gap rx_delta_us tx_delta_us th =
      ok (decide (rx_delta_us.val > tx_delta_us.val ∧
        rx_delta_us.val - tx_delta_us.val >
          th.rx_gap_threshold_us.val - th.expected_interval_us.val)) := by
  unfold correlate.has_confirmed_added_rx_gap correlate.compute_added_rx_gap_us
    correlate.added_gap_threshold_us
  simp only [core.num.U64.saturating_sub, bind_ok]
  by_cases hgt : rx_delta_us.val > tx_delta_us.val
  · have hgt' : rx_delta_us > tx_delta_us := (u64_gt_iff _ _).mpr hgt
    simp only [hgt', ↓reduceIte, hgt, true_and]
    congr 1
    rw [decide_eq_decide, u64_gt_iff, saturating_sub_val, saturating_sub_val]
  · have hgt' : ¬(rx_delta_us > tx_delta_us) := fun h => hgt ((u64_gt_iff _ _).mp h)
    simp [hgt', hgt]

private theorem is_valid_rx_adjacency_eq
    (same_session : Bool) (prev_seq cur_seq : Std.U64)
    (clock_continuous duplicate_or_reorder : Bool) :
    correlate.is_valid_rx_adjacency same_session prev_seq cur_seq
      clock_continuous duplicate_or_reorder =
      ok (decide (same_session = true ∧ prev_seq.val < cur_seq.val ∧
        clock_continuous = true ∧ duplicate_or_reorder = false)) := by
  unfold correlate.is_valid_rx_adjacency
  simp only [u64_lt_iff]
  cases same_session <;> cases clock_continuous <;> cases duplicate_or_reorder <;>
    by_cases hlt : prev_seq.val < cur_seq.val <;> simp [hlt]

private theorem has_verified_path_hold_eq
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.has_verified_path_hold sample th =
      ok (decide (expected_verified_path_hold sample th)) := by
  unfold correlate.has_verified_path_hold expected_verified_path_hold
  simp only [has_confirmed_added_rx_gap_eq, u64_gt_iff]
  cases hknown : sample.tx_delta_known
  · simp
  · cases hadj : sample.rx_adjacency_valid
    · simp
    · cases hdup : sample.duplicate_or_reorder
      · cases hvburst : sample.verified_kernel_burst
        · cases hvgap : sample.verified_kernel_gap
          · simp
          · by_cases hgap : sample.rx_delta_us.val > th.rx_gap_threshold_us.val
            · simp [hgap]
            · simp [hgap]
        · simp
      · simp

private def expected_class
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.AttributionClass :=
  if sample.rx_socket_drops.val > 0 then .RxSocketDrop
  else if sample.rx_clock_step = true then .ClockStep
  else if sample.tx_matched = true ∧ sample.duplicate_or_reorder = false ∧
      sample.send_late_us.val > th.tx_late_threshold_us.val then
    .LateTx
  else if sample.tx_matched = true ∧ sample.duplicate_or_reorder = false ∧
      sample.tx_delta_known = true ∧
      sample.tx_delta_us.val > th.expected_interval_us.val + th.tx_late_threshold_us.val then
    .SenderGap
  else if sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val then
    .VmReadDelay
  else if sample.duplicate_or_reorder = true then
    .DuplicateOrReorder
  else if sample.unconfirmed_missing_seq.val > 0 ∨
      (sample.tx_matched = false ∧
        (sample.missing_seq.val > 0 ∨
         sample.rx_delta_us.val > th.rx_gap_threshold_us.val ∨
         sample.app_burst_observed = true ∨
         sample.verified_kernel_burst = true ∨
         sample.verified_kernel_gap = true)) then
    .UnmatchedTx
  else if sample.missing_seq.val > 0 then
    .ConfirmedSendLoss
  else if expected_verified_path_hold sample th then
    .VerifiedPathHold
  else if sample.recovered_seq.val > 0 then
    .RecoveredReorder
  else if sample.app_burst_observed = true then
    .AppObservedBurst
  else if sample.rx_delta_us.val > th.rx_gap_threshold_us.val then
    .UnverifiedRxGap
  else
    .Clean

private theorem classify_event_eq_expected
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.classify_event sample th = ok (expected_class sample th) := by
  unfold correlate.classify_event expected_class
  simp only [is_sender_gap_eq, has_verified_path_hold_eq, bind_ok, decide_eq_true_eq,
    u64_gt_iff, u64_zero_val]
  by_cases hdrop : sample.rx_socket_drops.val > 0
  · simp [hdrop]
  · simp only [hdrop, ↓reduceIte]
    rcases Bool.eq_false_or_eq_true sample.rx_clock_step with hclk | hclk
    · simp [hclk]
    · simp only [hclk, Bool.false_eq_true, ↓reduceIte]
      rcases Bool.eq_false_or_eq_true sample.duplicate_or_reorder with hdup | hdup
      · simp only [hdup, Bool.true_eq_false, false_and, and_false, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true sample.tx_matched with hmatch | hmatch <;>
          simp [hmatch, ok_ite]
      · simp only [hdup, Bool.false_eq_true, true_and, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true sample.tx_matched with hmatch | hmatch
        · simp only [hmatch, true_and, Bool.true_eq_false, false_and, or_false, ↓reduceIte]
          by_cases hlate : sample.send_late_us.val > th.tx_late_threshold_us.val
          · simp [hlate]
          · simp only [hlate, ↓reduceIte]
            by_cases hknown : sample.tx_delta_known = true
            · simp [hknown, ok_ite]
            · simp [hknown, ok_ite]
        · simp only [hmatch, Bool.false_eq_true, false_and, true_and, ↓reduceIte]
          by_cases hvm : sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val
          · simp [hvm]
          · simp only [hvm, ↓reduceIte]
            by_cases hunconf : sample.unconfirmed_missing_seq.val > 0
            · simp [hunconf]
            · simp only [hunconf, false_or, ↓reduceIte]
              by_cases hmiss : sample.missing_seq.val > 0
              · simp [hmiss]
              · simp only [hmiss, false_or, ↓reduceIte]
                by_cases hgap : sample.rx_delta_us.val > th.rx_gap_threshold_us.val
                · simp [hgap]
                · simp only [hgap, false_or, ↓reduceIte]
                  rcases Bool.eq_false_or_eq_true sample.app_burst_observed with happ | happ
                  · simp [happ]
                  · simp only [happ, Bool.false_eq_true, false_or, ↓reduceIte]
                    by_cases hvburst : sample.verified_kernel_burst = true
                    · simp [hvburst]
                    · by_cases hvgap : sample.verified_kernel_gap = true
                      · simp [hvburst, hvgap]
                      · have hno_hold : ¬expected_verified_path_hold sample th := by
                          simp [expected_verified_path_hold, hvburst, hvgap]
                        simp [hvburst, hvgap, hno_hold, ok_ite]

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
    (hno_dup : sample.duplicate_or_reorder = false)
    (hlate : sample.send_late_us.val > th.tx_late_threshold_us.val) :
    correlate.classify_event sample th ⦃ cls => cls = .LateTx ⦄ := by
  rw [classify_event_eq_expected]
  simp [expected_class, hdrop, hclk, hmatch, hno_dup, hlate]

theorem classify_sender_gap_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hno_dup : sample.duplicate_or_reorder = false)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hknown : sample.tx_delta_known = true)
    (hsgap : sample.tx_delta_us.val >
      min U64.max (th.expected_interval_us.val + th.tx_late_threshold_us.val)) :
    correlate.classify_event sample th ⦃ cls => cls = .SenderGap ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.send_late_us.val > th.tx_late_threshold_us.val) := by omega
  have hsgap' : sample.tx_delta_us.val >
      th.expected_interval_us.val + th.tx_late_threshold_us.val :=
    (u64_gt_min_max_iff sample.tx_delta_us _ _).mp hsgap
  simp [expected_class, hdrop, hclk, hmatch, hno_dup, hno_late, hknown, hsgap']

theorem classify_vm_read_delay_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hlate : sample.tx_matched = true → sample.duplicate_or_reorder = false →
      sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hno_sgap : sample.tx_matched = true → sample.duplicate_or_reorder = false →
      sample.tx_delta_known = true →
      sample.tx_delta_us.val ≤ th.expected_interval_us.val + th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) :
    correlate.classify_event sample th ⦃ cls => cls = .VmReadDelay ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.tx_matched = true ∧ sample.duplicate_or_reorder = false ∧
      sample.send_late_us.val > th.tx_late_threshold_us.val) := by
    intro ⟨hm, hd, hgt⟩
    have hle := hlate hm hd
    omega
  have hno_sg : ¬(sample.tx_matched = true ∧ sample.duplicate_or_reorder = false ∧
      sample.tx_delta_known = true ∧
      sample.tx_delta_us.val > th.expected_interval_us.val + th.tx_late_threshold_us.val) := by
    intro ⟨hm, hd, hk, hgt⟩
    have hle := hno_sgap hm hd hk
    omega
  simp [expected_class, hdrop, hclk, hno_late, hno_sg, hvm]

theorem classify_duplicate_or_reorder_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hdup : sample.duplicate_or_reorder = true) :
    correlate.classify_event sample th ⦃ cls => cls = .DuplicateOrReorder ⦄ := by
  rw [classify_event_eq_expected]
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  simp [expected_class, hdrop, hclk, hno_vm, hdup]

theorem classify_unmatched_tx_blocks_wire
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hno_dup : sample.duplicate_or_reorder = false)
    (hunmatched : sample.tx_matched = false)
    (hanom : sample.missing_seq.val > 0 ∨
      sample.rx_delta_us.val > th.rx_gap_threshold_us.val ∨
      sample.app_burst_observed = true ∨
      sample.verified_kernel_burst = true ∨
      sample.verified_kernel_gap = true) :
    correlate.classify_event sample th ⦃ cls => cls = .UnmatchedTx ⦄ := by
  rw [classify_event_eq_expected]
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  simp [expected_class, hdrop, hclk, hunmatched, hno_vm, hno_dup, hanom]

theorem classify_unconfirmed_missing_seq_blocks_wire
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hlate : sample.tx_matched = true → sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hno_sgap : sample.tx_matched = true → sample.tx_delta_known = true →
      sample.tx_delta_us.val ≤ th.expected_interval_us.val + th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hno_dup : sample.duplicate_or_reorder = false)
    (hunconf : sample.unconfirmed_missing_seq.val > 0) :
    correlate.classify_event sample th ⦃ cls => cls = .UnmatchedTx ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.tx_matched = true ∧ sample.send_late_us.val > th.tx_late_threshold_us.val) := by
    intro ⟨hm, hgt⟩
    have hle := hlate hm
    omega
  have hno_sg : ¬(sample.tx_matched = true ∧ sample.tx_delta_known = true ∧
      sample.tx_delta_us.val > th.expected_interval_us.val + th.tx_late_threshold_us.val) := by
    intro ⟨hm, hk, hgt⟩
    have hle := hno_sgap hm hk
    omega
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  simp [expected_class, hdrop, hclk, hno_dup, hno_late, hno_sg, hno_vm, hunconf]

theorem classify_confirmed_send_loss_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hno_dup : sample.duplicate_or_reorder = false)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hno_sgap : sample.tx_delta_known = true →
      sample.tx_delta_us.val ≤ th.expected_interval_us.val + th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hno_unconf : sample.unconfirmed_missing_seq.val = 0)
    (hmiss : sample.missing_seq.val > 0) :
    correlate.classify_event sample th ⦃ cls => cls = .ConfirmedSendLoss ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.send_late_us.val > th.tx_late_threshold_us.val) := by omega
  have hno_sg : ¬(sample.tx_delta_known = true ∧
      sample.tx_delta_us.val > th.expected_interval_us.val + th.tx_late_threshold_us.val) := by
    intro ⟨hk, hgt⟩
    have hle := hno_sgap hk
    omega
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  simp [expected_class, hdrop, hclk, hmatch, hno_dup, hno_late, hno_sg, hno_vm, hno_unconf, hmiss]

theorem classify_verified_path_hold_burst_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hknown : sample.tx_delta_known = true)
    (hadj : sample.rx_adjacency_valid = true)
    (hno_dup : sample.duplicate_or_reorder = false)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hno_sgap : sample.tx_delta_us.val ≤ th.expected_interval_us.val + th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hno_unconf : sample.unconfirmed_missing_seq.val = 0)
    (hmiss : sample.missing_seq.val = 0)
    (hvburst : sample.verified_kernel_burst = true) :
    correlate.classify_event sample th ⦃ cls => cls = .VerifiedPathHold ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.send_late_us.val > th.tx_late_threshold_us.val) := by omega
  have hno_sg : ¬(sample.tx_delta_us.val >
      th.expected_interval_us.val + th.tx_late_threshold_us.val) := by omega
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  have hhold : expected_verified_path_hold sample th := by
    simp [expected_verified_path_hold, hknown, hadj, hno_dup, hvburst]
  simp [expected_class, hdrop, hclk, hmatch, hknown, hno_dup, hno_late, hno_sg, hno_vm,
    hno_unconf, hmiss, hhold]

theorem classify_verified_path_hold_gap_precedence
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hknown : sample.tx_delta_known = true)
    (hadj : sample.rx_adjacency_valid = true)
    (hno_dup : sample.duplicate_or_reorder = false)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hno_sgap : sample.tx_delta_us.val ≤ th.expected_interval_us.val + th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hno_unconf : sample.unconfirmed_missing_seq.val = 0)
    (hmiss : sample.missing_seq.val = 0)
    (hvgap : sample.verified_kernel_gap = true)
    (hgap : sample.rx_delta_us.val > th.rx_gap_threshold_us.val)
    (hadded : sample.rx_delta_us.val - sample.tx_delta_us.val >
      th.rx_gap_threshold_us.val - th.expected_interval_us.val) :
    correlate.classify_event sample th ⦃ cls => cls = .VerifiedPathHold ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.send_late_us.val > th.tx_late_threshold_us.val) := by omega
  have hno_sg : ¬(sample.tx_delta_us.val >
      th.expected_interval_us.val + th.tx_late_threshold_us.val) := by omega
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  have hgt : sample.rx_delta_us.val > sample.tx_delta_us.val := by omega
  have hhold : expected_verified_path_hold sample th := by
    simp [expected_verified_path_hold, hknown, hadj, hno_dup, hvgap, hgap, hgt, hadded]
  simp [expected_class, hdrop, hclk, hmatch, hknown, hno_dup, hno_late, hno_sg, hno_vm,
    hno_unconf, hmiss, hhold]

theorem classify_recovered_reorder_never_wire_loss
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hno_dup : sample.duplicate_or_reorder = false)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hno_sgap : sample.tx_delta_known = true →
      sample.tx_delta_us.val ≤ th.expected_interval_us.val + th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hno_unconf : sample.unconfirmed_missing_seq.val = 0)
    (hmiss : sample.missing_seq.val = 0)
    (hno_vburst : sample.verified_kernel_burst = false)
    (hno_vgap : sample.verified_kernel_gap = false)
    (hrec : sample.recovered_seq.val > 0) :
    correlate.classify_event sample th ⦃ cls => cls = .RecoveredReorder ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.send_late_us.val > th.tx_late_threshold_us.val) := by omega
  have hno_sg : ¬(sample.tx_delta_known = true ∧
      sample.tx_delta_us.val > th.expected_interval_us.val + th.tx_late_threshold_us.val) := by
    intro ⟨hk, hgt⟩
    have hle := hno_sgap hk
    omega
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  have hno_hold : ¬expected_verified_path_hold sample th := by
    simp [expected_verified_path_hold, hno_vburst, hno_vgap]
  simp [expected_class, hdrop, hclk, hmatch, hno_dup, hno_late, hno_sg, hno_vm,
    hno_unconf, hmiss, hno_hold, hrec]

theorem classify_app_observed_burst_never_verified_path_hold
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hno_dup : sample.duplicate_or_reorder = false)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hno_sgap : sample.tx_delta_known = true →
      sample.tx_delta_us.val ≤ th.expected_interval_us.val + th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hno_unconf : sample.unconfirmed_missing_seq.val = 0)
    (hmiss : sample.missing_seq.val = 0)
    (hrec : sample.recovered_seq.val = 0)
    (hno_vburst : sample.verified_kernel_burst = false)
    (hno_vgap : sample.verified_kernel_gap = false)
    (happ : sample.app_burst_observed = true) :
    correlate.classify_event sample th ⦃ cls => cls = .AppObservedBurst ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.send_late_us.val > th.tx_late_threshold_us.val) := by omega
  have hno_sg : ¬(sample.tx_delta_known = true ∧
      sample.tx_delta_us.val > th.expected_interval_us.val + th.tx_late_threshold_us.val) := by
    intro ⟨hk, hgt⟩
    have hle := hno_sgap hk
    omega
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  have hno_hold : ¬expected_verified_path_hold sample th := by
    simp [expected_verified_path_hold, hno_vburst, hno_vgap]
  simp [expected_class, hdrop, hclk, hmatch, hno_dup, hno_late, hno_sg, hno_vm,
    hno_unconf, hmiss, hno_hold, hrec, happ]

theorem classify_unverified_rx_gap_never_wire_burst
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdrop : sample.rx_socket_drops.val = 0)
    (hclk : sample.rx_clock_step = false)
    (hmatch : sample.tx_matched = true)
    (hno_dup : sample.duplicate_or_reorder = false)
    (hlate : sample.send_late_us.val ≤ th.tx_late_threshold_us.val)
    (hno_sgap : sample.tx_delta_known = true →
      sample.tx_delta_us.val ≤ th.expected_interval_us.val + th.tx_late_threshold_us.val)
    (hvm : sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val)
    (hno_unconf : sample.unconfirmed_missing_seq.val = 0)
    (hmiss : sample.missing_seq.val = 0)
    (hrec : sample.recovered_seq.val = 0)
    (hno_app : sample.app_burst_observed = false)
    (hno_vburst : sample.verified_kernel_burst = false)
    (hno_vgap : sample.verified_kernel_gap = false)
    (hgap : sample.rx_delta_us.val > th.rx_gap_threshold_us.val) :
    correlate.classify_event sample th ⦃ cls => cls = .UnverifiedRxGap ⦄ := by
  rw [classify_event_eq_expected]
  have hno_late : ¬(sample.send_late_us.val > th.tx_late_threshold_us.val) := by omega
  have hno_sg : ¬(sample.tx_delta_known = true ∧
      sample.tx_delta_us.val > th.expected_interval_us.val + th.tx_late_threshold_us.val) := by
    intro ⟨hk, hgt⟩
    have hle := hno_sgap hk
    omega
  have hno_vm : ¬(sample.rx_queue_delay_us.val > th.vm_queue_threshold_us.val) := by omega
  have hno_hold : ¬expected_verified_path_hold sample th := by
    simp [expected_verified_path_hold, hno_vburst, hno_vgap]
  simp [expected_class, hdrop, hclk, hmatch, hno_dup, hno_late, hno_sg, hno_vm,
    hno_unconf, hmiss, hno_hold, hrec, hno_app, hgap]

private theorem expected_class_ne_verified_path_hold_of_not_hold
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hno_hold : ¬expected_verified_path_hold sample th) :
    expected_class sample th ≠ .VerifiedPathHold := by
  simp only [expected_class, hno_hold, ↓reduceIte]
  repeat (first | apply ite_ne_of | simp)

theorem classify_clean_sound
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.classify_event sample th ⦃ cls =>
      cls = .Clean ↔
        sample.rx_socket_drops.val = 0 ∧
        sample.rx_clock_step = false ∧
        (sample.tx_matched = true → sample.send_late_us.val ≤ th.tx_late_threshold_us.val) ∧
        (sample.tx_matched = true → sample.tx_delta_known = true →
          sample.tx_delta_us.val ≤ th.expected_interval_us.val + th.tx_late_threshold_us.val) ∧
        sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val ∧
        sample.duplicate_or_reorder = false ∧
        sample.unconfirmed_missing_seq.val = 0 ∧
        sample.missing_seq.val = 0 ∧
        sample.recovered_seq.val = 0 ∧
        sample.app_burst_observed = false ∧
        sample.rx_delta_us.val ≤ th.rx_gap_threshold_us.val ∧
        (sample.tx_delta_known = true → sample.rx_adjacency_valid = true →
          sample.verified_kernel_burst = false) ∧
        (sample.tx_matched = false →
          sample.verified_kernel_burst = false ∧ sample.verified_kernel_gap = false) ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok, expected_class]
  repeat rw [ite_eq_right_of_ne (by simp)]
  constructor
  · intro ⟨hdrop, hclk, hlate, hsgap, hvm, hdup, hunm, hmiss, hhold, hrec, happ, hgap, _⟩
    have hno_dup : sample.duplicate_or_reorder = false := by
      cases hd : sample.duplicate_or_reorder <;> simp_all
    refine ⟨by omega, ?_, ?_, ?_, by omega, hno_dup, ?_, by omega, by omega, ?_, by omega, ?_, ?_⟩
    · cases hc : sample.rx_clock_step <;> simp_all
    · intro hm; by_contra hgt; exact hlate ⟨hm, hno_dup, by omega⟩
    · intro hm hk; by_contra hgt; exact hsgap ⟨hm, hno_dup, hk, by omega⟩
    · by_contra hne; exact hunm (Or.inl (by omega))
    · cases ha : sample.app_burst_observed <;> simp_all
    · intro hk hadj
      cases hvb : sample.verified_kernel_burst
      · rfl
      · exfalso; exact hhold ⟨hk, hadj, hno_dup, Or.inl hvb⟩
    · intro hf
      constructor
      · cases hvb : sample.verified_kernel_burst
        · rfl
        · exfalso; exact hunm (Or.inr ⟨hf, Or.inr (Or.inr (Or.inr (Or.inl hvb)))⟩)
      · cases hvg : sample.verified_kernel_gap
        · rfl
        · exfalso; exact hunm (Or.inr ⟨hf, Or.inr (Or.inr (Or.inr (Or.inr hvg)))⟩)
  · intro ⟨hdrop, hclk, hlate, hsgap, hvm, hdup, hunconf, hmiss, hrec, happ, hgap, hvbf, htf⟩
    refine ⟨by omega, by simp [hclk], ?_, ?_, by omega, by simp [hdup], ?_, by omega, ?_,
      by omega, by simp [happ], by omega, rfl⟩
    · intro ⟨hm, _, hgt⟩; have := hlate hm; omega
    · intro ⟨hm, _, hk, hgt⟩; have := hsgap hm hk; omega
    · rintro (huc | ⟨hf, hms | hrg | hab | hvb | hvg⟩)
      · omega
      · omega
      · omega
      · simp [happ] at hab
      · have := (htf hf).1; simp [hvb] at this
      · have := (htf hf).2; simp [hvg] at this
    · rintro ⟨hk, hadj, _, hvb | ⟨_, hrg, _, _⟩⟩
      · have := hvbf hk hadj; simp [hvb] at this
      · omega

theorem wire_attribution_sound
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.classify_event sample th ⦃ cls =>
      (cls = .ConfirmedSendLoss →
        sample.rx_socket_drops.val = 0 ∧
        sample.rx_clock_step = false ∧
        sample.tx_matched = true ∧
        sample.duplicate_or_reorder = false ∧
        sample.send_late_us.val ≤ th.tx_late_threshold_us.val ∧
        (sample.tx_delta_known = true →
          sample.tx_delta_us.val ≤ th.expected_interval_us.val + th.tx_late_threshold_us.val) ∧
        sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val ∧
        sample.unconfirmed_missing_seq.val = 0 ∧
        sample.missing_seq.val > 0) ∧
      (cls = .VerifiedPathHold →
        sample.rx_socket_drops.val = 0 ∧
        sample.rx_clock_step = false ∧
        sample.tx_matched = true ∧
        sample.tx_delta_known = true ∧
        sample.rx_adjacency_valid = true ∧
        sample.duplicate_or_reorder = false ∧
        sample.send_late_us.val ≤ th.tx_late_threshold_us.val ∧
        sample.tx_delta_us.val ≤ th.expected_interval_us.val + th.tx_late_threshold_us.val ∧
        sample.rx_queue_delay_us.val ≤ th.vm_queue_threshold_us.val ∧
        sample.unconfirmed_missing_seq.val = 0 ∧
        sample.missing_seq.val = 0 ∧
        (sample.verified_kernel_burst = true ∨
          (sample.verified_kernel_gap = true ∧
           sample.rx_delta_us.val > th.rx_gap_threshold_us.val ∧
           sample.rx_delta_us.val > sample.tx_delta_us.val ∧
           sample.rx_delta_us.val - sample.tx_delta_us.val >
             th.rx_gap_threshold_us.val - th.expected_interval_us.val))) ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok, expected_class]
  constructor
  · iterate 7 (rw [ite_eq_right_of_ne]; on_goal 2 => simp)
    rw [ite_eq_left_of_ne]
    on_goal 2 => repeat (first | apply ite_ne_of | simp)
    intro ⟨hdrop, hclk, hlate, hsgap, hvm, hdup, hunm, hmiss⟩
    have hno_dup : sample.duplicate_or_reorder = false := by
      cases hd : sample.duplicate_or_reorder <;> simp_all
    have hmatch : sample.tx_matched = true := by
      cases hm : sample.tx_matched
      · exfalso; exact hunm (Or.inr ⟨hm, Or.inl hmiss⟩)
      · rfl
    refine ⟨by omega, ?_, hmatch, hno_dup, ?_, ?_, by omega, ?_, hmiss⟩
    · cases hc : sample.rx_clock_step <;> simp_all
    · by_contra hgt; exact hlate ⟨hmatch, hno_dup, by omega⟩
    · intro hk; by_contra hgt; exact hsgap ⟨hmatch, hno_dup, hk, by omega⟩
    · by_contra hne; exact hunm (Or.inl (by omega))
  · iterate 8 (rw [ite_eq_right_of_ne]; on_goal 2 => simp)
    rw [ite_eq_left_of_ne]
    on_goal 2 => repeat (first | apply ite_ne_of | simp)
    intro ⟨hdrop, hclk, hlate, hsgap, hvm, hdup, hunm, hmiss, hhold⟩
    rcases hhold with ⟨hknown, hadj, hno_dup, hbody⟩
    have hmatch : sample.tx_matched = true := by
      cases hm : sample.tx_matched
      · exfalso
        rcases hbody with hvb | ⟨hvg, _, _, _⟩
        · exact hunm (Or.inr ⟨hm, Or.inr (Or.inr (Or.inr (Or.inl hvb)))⟩)
        · exact hunm (Or.inr ⟨hm, Or.inr (Or.inr (Or.inr (Or.inr hvg)))⟩)
      · rfl
    refine ⟨by omega, ?_, hmatch, hknown, hadj, hno_dup, ?_, ?_, by omega, ?_, by omega, hbody⟩
    · cases hc : sample.rx_clock_step <;> simp_all
    · by_contra hgt; exact hlate ⟨hmatch, hno_dup, by omega⟩
    · by_contra hgt; exact hsgap ⟨hmatch, hno_dup, hknown, by omega⟩
    · by_contra hne; exact hunm (Or.inl (by omega))

theorem clock_step_never_wire_attributed
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hclk : sample.rx_clock_step = true) :
    correlate.classify_event sample th ⦃ cls =>
      correlate.is_wire_attributed cls = ok false ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok, expected_class, hclk]
  split_ifs <;> simp [correlate.is_wire_attributed]

theorem sender_gap_never_wire_attributed
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hmatch : sample.tx_matched = true)
    (hknown : sample.tx_delta_known = true)
    (hsgap : sample.tx_delta_us.val >
      min U64.max (th.expected_interval_us.val + th.tx_late_threshold_us.val)) :
    correlate.classify_event sample th ⦃ cls =>
      correlate.is_wire_attributed cls = ok false ⦄ := by
  rw [classify_event_eq_expected]
  have hsgap' : sample.tx_delta_us.val >
      th.expected_interval_us.val + th.tx_late_threshold_us.val :=
    (u64_gt_min_max_iff sample.tx_delta_us _ _).mp hsgap
  cases hdup : sample.duplicate_or_reorder
  · simp only [WP.spec_ok, expected_class, hmatch, hknown, hsgap', hdup, and_self, ↓reduceIte]
    split_ifs <;> simp [correlate.is_wire_attributed]
  · simp only [WP.spec_ok, expected_class, hdup, Bool.true_eq_false, false_and, and_false,
      ↓reduceIte]
    split_ifs <;> simp [correlate.is_wire_attributed]

theorem duplicate_or_reorder_never_wire_attributed
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hdup : sample.duplicate_or_reorder = true) :
    correlate.classify_event sample th ⦃ cls =>
      correlate.is_wire_attributed cls = ok false ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok, expected_class, hdup, Bool.true_eq_false, false_and, and_false,
    ↓reduceIte]
  split_ifs <;> simp [correlate.is_wire_attributed]

theorem invalid_rx_adjacency_never_verified_path_hold
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hno_adj : sample.rx_adjacency_valid = false) :
    correlate.classify_event sample th ⦃ cls => cls ≠ .VerifiedPathHold ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok]
  exact expected_class_ne_verified_path_hold_of_not_hold sample th (by
    simp [expected_verified_path_hold, hno_adj])

theorem no_added_rx_gap_blocks_verified_gap_hold
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hno_vburst : sample.verified_kernel_burst = false)
    (hno_added : sample.rx_delta_us.val ≤
      sample.tx_delta_us.val + (th.rx_gap_threshold_us.val - th.expected_interval_us.val)) :
    correlate.classify_event sample th ⦃ cls => cls ≠ .VerifiedPathHold ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok]
  refine expected_class_ne_verified_path_hold_of_not_hold sample th ?_
  intro ⟨_, _, _, hbody⟩
  rcases hbody with hvb | ⟨_, _, _, hadded⟩
  · simp [hno_vburst] at hvb
  · omega

theorem unverified_burst_without_kernel_evidence_never_path_hold
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hno_vburst : sample.verified_kernel_burst = false)
    (hno_vgap : sample.verified_kernel_gap = false) :
    correlate.classify_event sample th ⦃ cls => cls ≠ .VerifiedPathHold ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok]
  exact expected_class_ne_verified_path_hold_of_not_hold sample th (by
    simp [expected_verified_path_hold, hno_vburst, hno_vgap])

theorem unconfirmed_missing_seq_never_wire_attributed
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hunconf : sample.unconfirmed_missing_seq.val > 0) :
    correlate.classify_event sample th ⦃ cls =>
      correlate.is_wire_attributed cls = ok false ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok, expected_class, hunconf, true_or]
  split_ifs <;> simp [correlate.is_wire_attributed]

theorem unmatched_tx_never_wire_attributed
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds)
    (hunmatched : sample.tx_matched = false) :
    correlate.classify_event sample th ⦃ cls =>
      correlate.is_wire_attributed cls = ok false ⦄ := by
  rw [classify_event_eq_expected]
  simp only [WP.spec_ok, expected_class, hunmatched, Bool.false_eq_true, false_and, true_and,
    ↓reduceIte]
  split_ifs with hdrop hclk hvm hdup hunm hmiss hhold hrec happ hgap
  all_goals simp [correlate.is_wire_attributed]
  · exfalso; exact hunm (Or.inr (Or.inl hmiss))
  · exfalso
    rcases hhold with ⟨_, _, _, hvb | ⟨hvg, _, _, _⟩⟩
    · exact hunm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvb)))))
    · exact hunm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hvg)))))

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

@[step]
theorem compute_added_rx_gap_us_spec (rx_delta_us tx_delta_us : Std.U64) :
    correlate.compute_added_rx_gap_us rx_delta_us tx_delta_us ⦃ added =>
      added.val = rx_delta_us.val - tx_delta_us.val ∧
      added.val ≤ rx_delta_us.val ⦄ := by
  unfold correlate.compute_added_rx_gap_us
  simp only [core.num.U64.saturating_sub]
  step*
  have hsub := saturating_sub_val rx_delta_us tx_delta_us
  omega

@[step]
theorem added_gap_threshold_us_spec (th : correlate.CorrelateThresholds) :
    correlate.added_gap_threshold_us th ⦃ thresh =>
      thresh.val = th.rx_gap_threshold_us.val - th.expected_interval_us.val ∧
      thresh.val ≤ th.rx_gap_threshold_us.val ⦄ := by
  unfold correlate.added_gap_threshold_us
  simp only [core.num.U64.saturating_sub]
  step*
  have hsub := saturating_sub_val th.rx_gap_threshold_us th.expected_interval_us
  omega

@[step]
theorem is_sender_gap_spec (tx_delta_us : Std.U64) (th : correlate.CorrelateThresholds) :
    correlate.is_sender_gap tx_delta_us th ⦃ b =>
      (b = true ↔
        tx_delta_us.val >
          min U64.max (th.expected_interval_us.val + th.tx_late_threshold_us.val)) ∧
      (b = true ↔
        tx_delta_us.val > th.expected_interval_us.val + th.tx_late_threshold_us.val) ⦄ := by
  rw [is_sender_gap_eq]
  simp only [WP.spec_ok, decide_eq_true_eq]
  exact ⟨(u64_gt_min_max_iff tx_delta_us _ _).symm, trivial⟩

@[step]
theorem has_confirmed_added_rx_gap_spec
    (rx_delta_us tx_delta_us : Std.U64) (th : correlate.CorrelateThresholds) :
    correlate.has_confirmed_added_rx_gap rx_delta_us tx_delta_us th ⦃ b =>
      b = true ↔
        rx_delta_us.val > tx_delta_us.val ∧
        rx_delta_us.val - tx_delta_us.val >
          th.rx_gap_threshold_us.val - th.expected_interval_us.val ⦄ := by
  rw [has_confirmed_added_rx_gap_eq]
  simp

@[step]
theorem is_valid_rx_adjacency_spec
    (same_session : Bool) (prev_seq cur_seq : Std.U64)
    (clock_continuous duplicate_or_reorder : Bool) :
    correlate.is_valid_rx_adjacency same_session prev_seq cur_seq
      clock_continuous duplicate_or_reorder ⦃ b =>
      b = true ↔
        same_session = true ∧
        prev_seq.val < cur_seq.val ∧
        clock_continuous = true ∧
        duplicate_or_reorder = false ⦄ := by
  rw [is_valid_rx_adjacency_eq]
  simp

theorem equal_or_backward_seq_never_valid_adjacency
    (same_session : Bool) (prev_seq cur_seq : Std.U64)
    (clock_continuous duplicate_or_reorder : Bool)
    (hge : prev_seq.val ≥ cur_seq.val) :
    correlate.is_valid_rx_adjacency same_session prev_seq cur_seq
      clock_continuous duplicate_or_reorder ⦃ b => b = false ⦄ := by
  rw [is_valid_rx_adjacency_eq]
  have hnotlt : ¬(prev_seq.val < cur_seq.val) := by omega
  simp [hnotlt]

@[step]
theorem has_verified_path_hold_spec
    (sample : correlate.CorrelateSample) (th : correlate.CorrelateThresholds) :
    correlate.has_verified_path_hold sample th ⦃ b =>
      b = true ↔
        sample.tx_delta_known = true ∧
        sample.rx_adjacency_valid = true ∧
        sample.duplicate_or_reorder = false ∧
        (sample.verified_kernel_burst = true ∨
          (sample.verified_kernel_gap = true ∧
           sample.rx_delta_us.val > th.rx_gap_threshold_us.val ∧
           sample.rx_delta_us.val > sample.tx_delta_us.val ∧
           sample.rx_delta_us.val - sample.tx_delta_us.val >
             th.rx_gap_threshold_us.val - th.expected_interval_us.val)) ⦄ := by
  rw [has_verified_path_hold_eq]
  simp [expected_verified_path_hold]

@[step]
theorem is_companion_duplicate_receipt_spec
    (same_session_and_seq gap_is_explicit_first_arrival
     has_both_receipt_ids receipt_ids_equal has_matching_timestamp : Bool) :
    correlate.is_companion_duplicate_receipt same_session_and_seq gap_is_explicit_first_arrival
      has_both_receipt_ids receipt_ids_equal has_matching_timestamp ⦃ b =>
      b = true ↔
        same_session_and_seq = true ∧
        gap_is_explicit_first_arrival = false ∧
        ((has_both_receipt_ids = true ∧ receipt_ids_equal = true) ∨
         (has_both_receipt_ids = false ∧ has_matching_timestamp = true)) ⦄ := by
  unfold correlate.is_companion_duplicate_receipt
  cases same_session_and_seq <;> cases gap_is_explicit_first_arrival <;>
    cases has_both_receipt_ids <;> cases receipt_ids_equal <;> cases has_matching_timestamp <;>
    simp

theorem explicit_first_arrival_never_companion_duplicate
    (same_session_and_seq has_both_receipt_ids receipt_ids_equal has_matching_timestamp : Bool) :
    correlate.is_companion_duplicate_receipt same_session_and_seq true
      has_both_receipt_ids receipt_ids_equal has_matching_timestamp ⦃ b => b = false ⦄ := by
  unfold correlate.is_companion_duplicate_receipt
  cases same_session_and_seq <;> simp

theorem distinct_receipt_ids_never_companion_duplicate
    (same_session_and_seq gap_is_explicit_first_arrival has_matching_timestamp : Bool) :
    correlate.is_companion_duplicate_receipt same_session_and_seq gap_is_explicit_first_arrival
      true false has_matching_timestamp ⦃ b => b = false ⦄ := by
  unfold correlate.is_companion_duplicate_receipt
  cases same_session_and_seq <;> cases gap_is_explicit_first_arrival <;> simp

end SprinklerProofs.Correlate
