import Aeneas
import SprinklerCore
import SprinklerProofs.Guardrails

/-!
# Verified Sweep Scheduling, Guardrail Preservation & Pacing-Gate Proofs
(against Aeneas-extracted `sprinkler_core::sweep`)

Every theorem below is proven directly on the Rust MIR extracted from
`crates/sprinkler-core/src/sweep.rs` via Charon + Aeneas, with zero `sorry`s.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Sweep

@[step]
theorem arm_for_block_spec (pair_idx slot : Std.Usize) :
    sweep.arm_for_block pair_idx slot ⦃ arm =>
      arm.val = (pair_idx.val + slot.val) % 2 ∧ arm.val < 2 ⦄ := by
  unfold sweep.arm_for_block
  step*
  · refine ⟨?_, by omega⟩
    have hp : pair_idx.val % 2 = 0 := by scalar_tac
    have hs : slot.val % 2 = slot_parity.val := by scalar_tac
    omega
  · refine ⟨?_, by omega⟩
    have hp : pair_idx.val % 2 = 1 := by scalar_tac
    have hs : slot.val % 2 = slot_parity.val := by scalar_tac
    omega

/-- Counterbalance within every pair: slot 0 and slot 1 always execute both arms
    exactly once (`a0 ≠ a1` and `a0 + a1 = 1`). -/
theorem arm_for_block_pair_covers_both_arms (pair_idx : Std.Usize) :
    (do
      let a0 ← sweep.arm_for_block pair_idx 0#usize
      let a1 ← sweep.arm_for_block pair_idx 1#usize
      ok (a0, a1)) ⦃ (a0, a1) =>
        a0.val < 2 ∧ a1.val < 2 ∧ a0 ≠ a1 ∧ a0.val + a1.val = 1 ⦄ := by
  step*
  refine ⟨by omega, by omega, ?_, by omega⟩
  intro h
  have hv : a0.val = a1.val := congrArg UScalar.val h
  omega

/-- Counterbalance across adjacent pairs: incrementing `pair_idx` flips the arm
    executed in every slot (`AB` ↔ `BA`). -/
theorem arm_for_block_alternates_adjacent_pairs (pair_idx next_pair slot : Std.Usize)
    (hnext : next_pair.val = pair_idx.val + 1) :
    (do
      let a_cur ← sweep.arm_for_block pair_idx slot
      let a_next ← sweep.arm_for_block next_pair slot
      ok (a_cur, a_next)) ⦃ (a_cur, a_next) =>
        a_cur ≠ a_next ∧ a_cur.val + a_next.val = 1 ⦄ := by
  step*
  refine ⟨?_, by omega⟩
  intro h
  have hv : a_cur.val = a_next.val := congrArg UScalar.val h
  omega

/-- Panic-freedom and exact modular specification of `latin_square_arm`:
    returns `none` when `num_arms = 0`, and `some ((round_idx + slot) % num_arms)`
    without intermediate overflow whenever `num_arms > 0`. -/
@[step]
theorem latin_square_arm_spec (num_arms round_idx slot : Std.Usize) :
    sweep.latin_square_arm num_arms round_idx slot ⦃ res =>
      match res with
      | none => num_arms.val = 0
      | some idx =>
        num_arms.val > 0 ∧
        idx.val < num_arms.val ∧
        idx.val = (round_idx.val + slot.val) % num_arms.val ⦄ := by
  unfold sweep.latin_square_arm
  step*
  · have hpos : num_arms.val > 0 := by scalar_tac
    have hr : r.val < num_arms.val := by rw [r_post]; exact Nat.mod_lt _ hpos
    have hs : s.val < num_arms.val := by rw [s_post]; exact Nat.mod_lt _ hpos
    have hsum : r.val + s.val = idx.val + num_arms.val := by omega
    refine ⟨hpos, by omega, ?_⟩
    rw [Nat.add_mod, ← r_post, ← s_post, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hpos : num_arms.val > 0 := by scalar_tac
    have hr : r.val < num_arms.val := by rw [r_post]; exact Nat.mod_lt _ hpos
    have hs : s.val < num_arms.val := by rw [s_post]; exact Nat.mod_lt _ hpos
    have hlt : r.val + s.val < num_arms.val := by scalar_tac
    refine ⟨hpos, by scalar_tac, ?_⟩
    rw [Nat.add_mod, ← r_post, ← s_post, Nat.mod_eq_of_lt hlt, ← idx_post]

/-- For 2 arms, `latin_square_arm` coincides exactly with `arm_for_block` (AB/BA). -/
theorem latin_square_two_arms_eq_arm_for_block (pair_idx slot : Std.Usize) :
    (do
      let l ← sweep.latin_square_arm 2#usize pair_idx slot
      let b ← sweep.arm_for_block pair_idx slot
      ok (l, b)) ⦃ (l, b) => l = some b ⦄ := by
  step*
  cases l with
  | none => omega
  | some idx =>
    congr 1
    apply UScalar.eq_of_val_eq
    omega

set_option maxHeartbeats 1200000 in
/-- Guardrail preservation across sweep arms: `validate_sweep_arm` never panics,
    and whenever it returns `Ok v`, every core safety invariant holds for that arm. -/
theorem validate_sweep_arm_preserves_guardrails
    (base : guardrails.RawGuardrails) (arm : sweep.SweepArmParams) :
    sweep.validate_sweep_arm base arm ⦃ res =>
      match res with
      | .Err _ => True
      | .Ok v =>
        v.min_interval_ns.val ≥ 200000 ∧
        v.interval_ns.val ≥ v.min_interval_ns.val ∧
        v.interval_ns = arm.interval_ns ∧
        1 ≤ v.payload_bytes.val ∧ v.payload_bytes.val ≤ 1200 ∧
        v.payload_bytes = arm.payload_bytes ∧
        (v.payload_mode = .Stamped → v.payload_bytes.val ≥ 20) ∧
        v.spin_lead_ns.val ≤ v.interval_ns.val ∧
        v.dscp_codepoint.val ≤ 63 ∧
        v.dscp_codepoint = arm.dscp_codepoint ∧
        (∀ t, v.ttl = some t → 8 ≤ t.val ∧ t.val ≤ 255) ∧
        (v.duration_ns = none → base.allow_infinite = true) ∧
        (∀ d, v.duration_ns = some d → d.val > 0) ∧
        v.wire_bytes.val = v.payload_bytes.val + (if base.is_ipv6 then 48 else 28) ⦄ := by
  rcases base with ⟨min_iv, _iv, _pb, pm, ipv6, sl, dur, allow_inf, _dscp, ttl⟩
  rcases arm with ⟨a_iv, a_pb, a_dscp⟩
  unfold sweep.validate_sweep_arm guardrails.validate_guardrails
  simp only [guardrails.HARD_MIN_INTERVAL_NS, guardrails.MAX_PAYLOAD_BYTES,
    guardrails.MIN_TTL, guardrails.MAX_TTL, guardrails.MAX_DSCP, wire.HEADER_LEN]
  cases pm <;> cases sl <;> cases dur <;> cases allow_inf <;> cases ttl <;> step*
  all_goals
    simp_all only [reduceCtorEq, Option.some.injEq, forall_eq', IsEmpty.forall_iff,
      implies_true, true_and, and_true]
    scalar_tac

/-- Exact soundness & overflow-freedom of `pacing_gate_passed`:
    never panics on any `u64` inputs, and returns `true` iff `sent > 0`,
    `max_long_gap_bps ≤ 10000`, `long_gaps ≤ sent`, and
    `long_gaps * 10000 ≤ sent * max_long_gap_bps`. -/
@[step]
theorem pacing_gate_passed_sound (long_gaps sent max_long_gap_bps : Std.U64) :
    sweep.pacing_gate_passed long_gaps sent max_long_gap_bps ⦃ passed =>
      passed = true ↔
        (sent.val > 0 ∧
         max_long_gap_bps.val ≤ 10000 ∧
         long_gaps.val ≤ sent.val ∧
         long_gaps.val * 10000 ≤ sent.val * max_long_gap_bps.val) ⦄ := by
  unfold sweep.pacing_gate_passed
  simp only [sweep.MAX_LONG_GAP_BPS]
  step*
  constructor
  · intro h
    have hle : lhs.val ≤ rhs.val := by
      simpa [Nat.ble_eq] using h
    refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_⟩
    scalar_tac
  · intro ⟨_, _, _, hmul⟩
    change (lhs.val.ble rhs.val) = true
    rw [Nat.ble_eq]
    scalar_tac

end SprinklerProofs.Sweep
