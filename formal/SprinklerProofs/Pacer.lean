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

/-- `strict_overshoot_threshold_us` never panics and always returns
    `clamp(interval_us - interval_us / 4, 1500, 3000)` within `[1500, 3000]` µs. -/
@[step]
theorem strict_overshoot_threshold_us_spec (interval_us : Std.U64) :
    pacer.strict_overshoot_threshold_us interval_us ⦃ th =>
      1500 ≤ th.val ∧
      th.val ≤ 3000 ∧
      th.val = min 3000 (max 1500 (interval_us.val - interval_us.val / 4)) ⦄ := by
  unfold pacer.strict_overshoot_threshold_us
  simp only [pacer.MIN_STRICT_OVERSHOOT_THRESHOLD_US, pacer.MAX_STRICT_OVERSHOOT_THRESHOLD_US,
    core.num.U64.saturating_sub, lift]
  step as ⟨q, hq⟩
  have hmax : interval_us.bv.toNat < 2 ^ 64 := interval_us.bv.isLt
  have hsub : interval_us.bv.toNat - q.bv.toNat < 2 ^ 64 := by omega
  have htq : (interval_us.saturating_sub q).val = interval_us.val - interval_us.val / 4 := by
    have hqv : q.bv.toNat = interval_us.bv.toNat / 4 := hq
    simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
    change (interval_us.bv.toNat - q.bv.toNat) % 2 ^ 64 =
      interval_us.bv.toNat - interval_us.bv.toNat / 4
    rw [Nat.mod_eq_of_lt hsub, hqv]
  by_cases hlo : interval_us.saturating_sub q < 1500#u64
  · simp [hlo]
    have hlt : (interval_us.saturating_sub q).val < 1500 := by scalar_tac
    have h1500 : (1500#u64).val = 1500 := by scalar_tac
    omega
  · simp only [hlo, ↓reduceIte]
    have hge : 1500 ≤ (interval_us.saturating_sub q).val := by scalar_tac
    by_cases hhi : interval_us.saturating_sub q > 3000#u64
    · simp [hhi]
      have hgt : (interval_us.saturating_sub q).val > 3000 := by scalar_tac
      have h3000 : (3000#u64).val = 3000 := by scalar_tac
      omega
    · simp [hhi]
      have hle : (interval_us.saturating_sub q).val ≤ 3000 := by scalar_tac
      omega

/-- `warn_overshoot_threshold_us` never panics, always lies in `[1000, 2000]` µs,
    and is strictly below the corresponding strict failure threshold (`fail - fail / 3 < fail`). -/
theorem warn_overshoot_threshold_us_spec (interval_us : Std.U64) :
    pacer.warn_overshoot_threshold_us interval_us ⦃ w =>
      let fail := min 3000 (max 1500 (interval_us.val - interval_us.val / 4))
      1000 ≤ w.val ∧ w.val ≤ 2000 ∧ w.val = fail - fail / 3 ∧ w.val < fail ⦄ := by
  unfold pacer.warn_overshoot_threshold_us
  simp only [core.num.U64.saturating_sub]
  step as ⟨fail1, hlo, hhi, hfail⟩
  step as ⟨third, hthird⟩
  simp
  have hmax : fail1.bv.toNat < 2 ^ 64 := fail1.bv.isLt
  have hsub : fail1.bv.toNat - third.bv.toNat < 2 ^ 64 := by omega
  have hwval : (fail1.saturating_sub third).val = fail1.val - fail1.val / 3 := by
    have htv : third.bv.toNat = fail1.bv.toNat / 3 := hthird
    simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
    change (fail1.bv.toNat - third.bv.toNat) % 2 ^ 64 = fail1.bv.toNat - fail1.bv.toNat / 3
    rw [Nat.mod_eq_of_lt hsub, htv]
  omega

/-- Three-band partitioning of `classify_timer_overshoot_us` when
    `warn_threshold_us ≤ fail_threshold_us`:
    `[0, warn]`, `(warn, fail]`, and `(fail, ∞)` are mutually disjoint and exhaustive. -/
theorem classify_timer_overshoot_partition
    (overshoot_us warn_threshold_us fail_threshold_us : Std.U64)
    (hord : warn_threshold_us.val ≤ fail_threshold_us.val) :
    pacer.classify_timer_overshoot_us overshoot_us warn_threshold_us fail_threshold_us ⦃ c =>
      (c = .Healthy ↔ overshoot_us.val ≤ warn_threshold_us.val) ∧
      (c = .Elevated ↔
        warn_threshold_us.val < overshoot_us.val ∧ overshoot_us.val ≤ fail_threshold_us.val) ∧
      (c = .Coalesced ↔ fail_threshold_us.val < overshoot_us.val) ⦄ := by
  unfold pacer.classify_timer_overshoot_us
  by_cases h1 : overshoot_us > fail_threshold_us
  · have hgt : fail_threshold_us.val < overshoot_us.val := by scalar_tac
    simp [h1]
    omega
  · have hle1 : overshoot_us.val ≤ fail_threshold_us.val := by scalar_tac
    by_cases h2 : overshoot_us > warn_threshold_us
    · have hgt2 : warn_threshold_us.val < overshoot_us.val := by scalar_tac
      simp [h1, h2]
      omega
    · have hle2 : overshoot_us.val ≤ warn_threshold_us.val := by scalar_tac
      simp [h1, h2]
      omega

/-- `classify_timer_overshoot_us` never panics for any inputs. -/
theorem classify_timer_overshoot_never_panics
    (overshoot_us warn_threshold_us fail_threshold_us : Std.U64) :
    pacer.classify_timer_overshoot_us overshoot_us warn_threshold_us fail_threshold_us ⦃ c =>
      c = .Healthy ∨ c = .Elevated ∨ c = .Coalesced ⦄ := by
  unfold pacer.classify_timer_overshoot_us
  by_cases h1 : overshoot_us > fail_threshold_us
  · simp [h1]
  · by_cases h2 : overshoot_us > warn_threshold_us
    · simp [h1, h2]
    · simp [h1, h2]

/-- Soundness and panic-freedom of `timer_preflight_strict_ok`:
    - Any `bg_throttled = true` unconditionally fails strict preflight (`false`).
    - Otherwise returns `true` iff `overshoot_us` is at or below the clamped strict threshold
      (which always implies `overshoot_us ≤ 3000`). -/
theorem timer_preflight_strict_ok_spec
    (overshoot_us interval_us : Std.U64) (bg_throttled : Bool) :
    pacer.timer_preflight_strict_ok overshoot_us interval_us bg_throttled ⦃ ok_flag =>
      (bg_throttled = true → ok_flag = false) ∧
      (ok_flag = true ↔
        bg_throttled = false ∧
        overshoot_us.val ≤ min 3000 (max 1500 (interval_us.val - interval_us.val / 4))) ∧
      (ok_flag = true → overshoot_us.val ≤ 3000) ⦄ := by
  unfold pacer.timer_preflight_strict_ok
  cases bg_throttled
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨th, hlo, hhi, hth⟩
    simp
    refine ⟨?_, ?_⟩
    · constructor
      · intro hle
        have : overshoot_us.val ≤ th.val := by scalar_tac
        omega
      · intro hle
        scalar_tac
    · intro hle
      have : overshoot_us.val ≤ th.val := by scalar_tac
      omega
  · simp

end SprinklerProofs.Pacer
