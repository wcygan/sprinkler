import Aeneas
import SprinklerCore

/-!
# Verified RX Kernel-Timestamp & Attribution Proofs (against Aeneas-extracted `sprinkler_core::rx_classify`)

Proves panic-freedom, saturating queue-delay bounds, monotonic socket-drop delta accounting,
and complete precedence/exhaustiveness of `classify_rx_event` directly on the Rust MIR
extracted from `crates/sprinkler-core/src/rx_classify.rs`.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.RxClassify

private lemma u64_saturating_sub_val (a b : Std.U64) :
    (UScalar.saturating_sub a b).val = a.val - b.val := by
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
  have ha : a.bv.toNat < 18446744073709551616 := a.bv.isLt
  rw [h2]
  exact Nat.mod_eq_of_lt (by omega)

private lemma u64_saturating_add_ge_left (a b : Std.U64) :
    (UScalar.saturating_add a b).val ≥ a.val := by
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max]
  have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
  have ha : a.bv.toNat < 18446744073709551616 := a.bv.isLt
  rw [h2]
  have hmin : min (18446744073709551616 - 1) (a.bv.toNat + b.bv.toNat) < 18446744073709551616 := by
    omega
  rw [Nat.mod_eq_of_lt hmin]
  exact le_min (by omega) (Nat.le_add_right _ _)

/-- `rx_queue_delay_ns` never panics, is bounded above by `userspace_rx_ns`, saturates to `0`
    on backward clock steps (`userspace_rx_ns ≤ kernel_rx_ns`), and equals the exact difference
    `userspace_rx_ns - kernel_rx_ns` otherwise. -/
theorem rx_queue_delay_ns_spec (kernel_rx_ns userspace_rx_ns : Std.U64) :
    rx_classify.rx_queue_delay_ns kernel_rx_ns userspace_rx_ns ⦃ delay =>
      delay.val ≤ userspace_rx_ns.val ∧
      (userspace_rx_ns.val ≤ kernel_rx_ns.val → delay = 0#u64) ∧
      (kernel_rx_ns.val ≤ userspace_rx_ns.val → delay.val = userspace_rx_ns.val - kernel_rx_ns.val) ⦄ := by
  unfold rx_classify.rx_queue_delay_ns
  simp only [core.num.U64.saturating_sub]
  have hval := u64_saturating_sub_val userspace_rx_ns kernel_rx_ns
  step*
  refine ⟨by omega, ?_, fun _ => hval⟩
  intro hle
  apply UScalar.eq_of_val_eq
  have h0 : (0#u64).val = 0 := rfl
  omega

/-- `RxDropTracker.observe` never panics, preserves monotonicity of both `last_raw_drops`
    and `total_drops`, leaves state unchanged with `delta = 0` on non-increasing readings,
    and advances `last_raw_drops` and `total_drops` by the exact delta on increases. -/
theorem rx_drop_tracker_observe_spec (st : rx_classify.RxDropTracker) (raw_drops : Std.U64) :
    rx_classify.RxDropTracker.observe st raw_drops ⦃ (delta, st') =>
      st'.last_raw_drops.val ≥ st.last_raw_drops.val ∧
      st'.total_drops.val ≥ st.total_drops.val ∧
      (raw_drops.val ≤ st.last_raw_drops.val → delta = 0#u64 ∧ st' = st) ∧
      (raw_drops.val > st.last_raw_drops.val →
        delta.val = raw_drops.val - st.last_raw_drops.val ∧
        st'.last_raw_drops = raw_drops ∧
        st'.total_drops = st.total_drops.saturating_add delta) ⦄ := by
  unfold rx_classify.RxDropTracker.observe
  simp only [core.num.U64.saturating_sub, core.num.U64.saturating_add, lift]
  have hsub_val := u64_saturating_sub_val raw_drops st.last_raw_drops
  by_cases hgt : raw_drops > st.last_raw_drops
  · simp only [hgt, ↓reduceIte]
    have hadd_ge := u64_saturating_add_ge_left st.total_drops (UScalar.saturating_sub raw_drops st.last_raw_drops)
    step*
  · simp only [hgt, ↓reduceIte]
    step*
    have hle : raw_drops.val ≤ st.last_raw_drops.val := by scalar_tac
    refine ⟨by omega, by omega, ?_, fun h => by omega⟩
    intro _
    apply UScalar.eq_of_val_eq
    have h0 : (0#u64).val = 0 := rfl
    omega

/-- Complete precedence and exhaustiveness specification for `classify_rx_event`:
    never panics, and each of the five `RxAttribution` variants holds if and only if
    its exact priority condition holds. -/
theorem classify_rx_event_precedence
    (kernel_rx_gap_ns : Option Std.U64)
    (queue_delay_ns socket_drop_delta missing_seq_count burst_gap_threshold_ns vm_delay_threshold_ns : Std.U64) :
    rx_classify.classify_rx_event kernel_rx_gap_ns queue_delay_ns socket_drop_delta
      missing_seq_count burst_gap_threshold_ns vm_delay_threshold_ns ⦃ attr =>
      (attr = .RxSocketDrop ↔ socket_drop_delta.val > 0) ∧
      (attr = .WireLoss ↔ socket_drop_delta.val = 0 ∧ missing_seq_count.val > 0) ∧
      (attr = .VmReadDelay ↔
        socket_drop_delta.val = 0 ∧
        missing_seq_count.val = 0 ∧
        vm_delay_threshold_ns.val > 0 ∧
        queue_delay_ns.val ≥ vm_delay_threshold_ns.val) ∧
      (attr = .WireBurst ↔
        socket_drop_delta.val = 0 ∧
        missing_seq_count.val = 0 ∧
        ¬(vm_delay_threshold_ns.val > 0 ∧ queue_delay_ns.val ≥ vm_delay_threshold_ns.val) ∧
        (∃ k, kernel_rx_gap_ns = some k ∧ k.val < burst_gap_threshold_ns.val)) ∧
      (attr = .OnTime ↔
        socket_drop_delta.val = 0 ∧
        missing_seq_count.val = 0 ∧
        ¬(vm_delay_threshold_ns.val > 0 ∧ queue_delay_ns.val ≥ vm_delay_threshold_ns.val) ∧
        (∀ k, kernel_rx_gap_ns = some k → k.val ≥ burst_gap_threshold_ns.val)) ⦄ := by
  unfold rx_classify.classify_rx_event
  by_cases hdrop : socket_drop_delta > 0#u64
  · simp only [hdrop, ↓reduceIte]
    step*
    have hd : socket_drop_delta.val > 0 := by scalar_tac
    have hne : socket_drop_delta.val ≠ 0 := by omega
    simp [hd, hne]
  · simp only [hdrop, ↓reduceIte]
    have hd0 : socket_drop_delta.val = 0 := by scalar_tac
    by_cases hmiss : missing_seq_count > 0#u64
    · simp only [hmiss, ↓reduceIte]
      step*
      have hm : missing_seq_count.val > 0 := by scalar_tac
      have hne : missing_seq_count.val ≠ 0 := by omega
      simp [hd0, hm, hne]
    · simp only [hmiss, ↓reduceIte]
      have hm0 : missing_seq_count.val = 0 := by scalar_tac
      by_cases hvm : vm_delay_threshold_ns > 0#u64
      · simp only [hvm, ↓reduceIte]
        have hv : vm_delay_threshold_ns.val > 0 := by scalar_tac
        by_cases hqd : queue_delay_ns ≥ vm_delay_threshold_ns
        · simp only [hqd, ↓reduceIte]
          step*
        · simp only [hqd, ↓reduceIte]
          have hq : ¬(queue_delay_ns.val ≥ vm_delay_threshold_ns.val) := by scalar_tac
          cases kernel_rx_gap_ns with
          | none =>
            step*
          | some k =>
            by_cases hk : k < burst_gap_threshold_ns
            · simp only [hk, ↓reduceIte]
              step*
              have hk' : k.val < burst_gap_threshold_ns.val := by scalar_tac
              have hnk : ¬(k.val ≥ burst_gap_threshold_ns.val) := by omega
              simp [hd0, hm0, hq, hk', hnk]
            · simp only [hk, ↓reduceIte]
              step*
              have hk' : k.val ≥ burst_gap_threshold_ns.val := by scalar_tac
              have hnk : ¬(k.val < burst_gap_threshold_ns.val) := by omega
              simp [hd0, hm0, hq, hk', hnk]
      · simp only [hvm, ↓reduceIte]
        have hv0 : ¬(vm_delay_threshold_ns.val > 0) := by scalar_tac
        cases kernel_rx_gap_ns with
        | none =>
          step*
        | some k =>
          by_cases hk : k < burst_gap_threshold_ns
          · simp only [hk, ↓reduceIte]
            step*
            have hk' : k.val < burst_gap_threshold_ns.val := by scalar_tac
            have hnk : ¬(k.val ≥ burst_gap_threshold_ns.val) := by omega
            simp [hd0, hm0, hv0, hk', hnk]
          · simp only [hk, ↓reduceIte]
            step*
            have hk' : k.val ≥ burst_gap_threshold_ns.val := by scalar_tac
            have hnk : ¬(k.val < burst_gap_threshold_ns.val) := by omega
            simp [hd0, hm0, hv0, hk', hnk]

end SprinklerProofs.RxClassify
