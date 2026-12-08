import Aeneas
import SprinklerCore

/-!
# Verified Pacer Schedule Proofs (against Aeneas-extracted `sprinkler_core::pacer`)

Proves panic-freedom, normal deadline advance, and the no-catch-up-burst slip policy
directly on the Rust MIR extracted from `crates/sprinkler-core/src/pacer.rs`.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Pacer

theorem advance_normal (sched : pacer.PacerScheduleCore) (now_ns : Std.U64)
    (hle : now_ns.val ≤ (sched.next_deadline_ns.saturating_add sched.interval_ns).val) :
    pacer.PacerScheduleCore.advance sched now_ns ⦃ (outcome, sched') =>
      outcome = .Normal ∧
      sched'.next_deadline_ns = sched.next_deadline_ns.saturating_add sched.interval_ns ∧
      sched'.slipped_slots = sched.slipped_slots ∧
      sched'.interval_ns = sched.interval_ns ⦄ := by
  unfold pacer.PacerScheduleCore.advance
  simp only [core.num.U64.saturating_add, lift]
  step*

theorem advance_slipped_no_catchup_burst (sched : pacer.PacerScheduleCore) (now_ns : Std.U64)
    (hgt : now_ns.val > (sched.next_deadline_ns.saturating_add sched.interval_ns).val) :
    pacer.PacerScheduleCore.advance sched now_ns ⦃ (outcome, sched') =>
      outcome = .Slipped ∧
      sched'.next_deadline_ns = now_ns.saturating_add sched.interval_ns ∧
      sched'.slipped_slots = sched.slipped_slots.saturating_add 1#u64 ∧
      sched'.interval_ns = sched.interval_ns ⦄ := by
  unfold pacer.PacerScheduleCore.advance
  simp only [core.num.U64.saturating_add, lift]
  step*

@[step]
theorem advance_never_panics (sched : pacer.PacerScheduleCore) (now_ns : Std.U64) :
    pacer.PacerScheduleCore.advance sched now_ns ⦃ _ => True ⦄ := by
  unfold pacer.PacerScheduleCore.advance
  simp only [core.num.U64.saturating_add, lift]
  step*

theorem wake_overshoot_zero_when_early (actual_ns target_ns : Std.U64)
    (hle : actual_ns.val ≤ target_ns.val) :
    pacer.compute_wake_overshoot_ns actual_ns target_ns ⦃ ov => ov.val = 0 ⦄ := by
  unfold pacer.compute_wake_overshoot_ns
  simp only [core.num.U64.saturating_sub]
  step*
  have hsub : actual_ns.val - target_ns.val = 0 := by omega
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat] at hsub ⊢
  rw [hsub]
  rfl

theorem is_long_gap_spec (gap_ns threshold_ns : Std.U64) :
    pacer.is_long_gap gap_ns threshold_ns ⦃ b => b = true ↔ gap_ns.val > threshold_ns.val ⦄ := by
  unfold pacer.is_long_gap
  step*

end SprinklerProofs.Pacer
