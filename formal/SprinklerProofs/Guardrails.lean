import Aeneas
import SprinklerCore

/-!
# Verified Guardrails Proofs (against Aeneas-extracted `sprinkler_core::guardrails`)

Every theorem below is proven directly on the Rust MIR extracted from
`crates/sprinkler-core/src/guardrails.rs` via Charon + Aeneas, with zero `sorry`s.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Guardrails

@[step]
theorem dscp_to_tos_spec (cp : Std.U8) :
    guardrails.dscp_to_tos cp ⦃ tos => tos.val = (cp.val * 4) % 256 ⦄ := by
  unfold guardrails.dscp_to_tos
  step*

theorem dscp_cs1_tos :
    guardrails.dscp_to_tos 8#u8 ⦃ tos => tos = 0x20#u8 ⦄ := by
  step*

theorem dscp_le_tos :
    guardrails.dscp_to_tos 1#u8 ⦃ tos => tos = 0x04#u8 ⦄ := by
  step*

theorem dscp_cs0_tos :
    guardrails.dscp_to_tos 0#u8 ⦃ tos => tos = 0x00#u8 ⦄ := by
  step*

@[step]
theorem wire_packet_bytes_spec (payload_bytes : Std.Usize) (is_ipv6 : Bool)
    (hle : payload_bytes.val ≤ 1200) :
    guardrails.wire_packet_bytes payload_bytes is_ipv6 ⦃ wb =>
      wb.val = payload_bytes.val + (if is_ipv6 then 48 else 28) ⦄ := by
  unfold guardrails.wire_packet_bytes
  cases is_ipv6 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> step*

@[step]
theorem clamp_auto_spin_lead_spec (platform_default_ns interval_ns : Std.U64) :
    guardrails.clamp_auto_spin_lead platform_default_ns interval_ns ⦃ (lead, clamped) =>
      lead.val ≤ interval_ns.val / 2 ∧
      (clamped = true ↔ platform_default_ns.val > interval_ns.val / 2) ⦄ := by
  unfold guardrails.clamp_auto_spin_lead
  step*
  refine ⟨by scalar_tac, ?_⟩
  simp only [true_iff]
  scalar_tac

set_option maxHeartbeats 1200000 in
/-- Master soundness & panic-freedom theorem for `validate_guardrails`:
    1. `validate_guardrails` NEVER panics on ANY `RawGuardrails` input.
    2. Whenever it returns `Ok valid`, EVERY safety invariant holds simultaneously. -/
theorem validate_guardrails_sound (raw : guardrails.RawGuardrails) :
    guardrails.validate_guardrails raw ⦃ res =>
      match res with
      | .Err _ => True
      | .Ok v =>
        v.min_interval_ns.val ≥ 200000 ∧
        v.interval_ns.val ≥ v.min_interval_ns.val ∧
        1 ≤ v.payload_bytes.val ∧ v.payload_bytes.val ≤ 1200 ∧
        (v.payload_mode = .Stamped → v.payload_bytes.val ≥ 20) ∧
        v.spin_lead_ns.val ≤ v.interval_ns.val ∧
        v.dscp_codepoint.val ≤ 63 ∧
        (∀ t, v.ttl = some t → 8 ≤ t.val ∧ t.val ≤ 255) ∧
        (v.duration_ns = none → raw.allow_infinite = true) ∧
        (∀ d, v.duration_ns = some d → d.val > 0) ∧
        (∀ pd, raw.spin_lead = .Auto pd → v.spin_lead_ns.val ≤ v.interval_ns.val / 2) ∧
        v.wire_bytes.val = v.payload_bytes.val + (if raw.is_ipv6 then 48 else 28) ⦄ := by
  rcases raw with ⟨min_iv, iv, pb, pm, ipv6, sl, dur, allow_inf, dscp, ttl⟩
  unfold guardrails.validate_guardrails
  simp only [guardrails.HARD_MIN_INTERVAL_NS, guardrails.MAX_PAYLOAD_BYTES,
    guardrails.MIN_TTL, guardrails.MAX_TTL, guardrails.MAX_DSCP, wire.HEADER_LEN]
  cases pm <;> cases sl <;> cases dur <;> cases allow_inf <;> cases ttl <;> step*
  all_goals
    simp_all only [reduceCtorEq, Option.some.injEq, forall_eq', IsEmpty.forall_iff,
      implies_true, true_and, and_true]
    scalar_tac

end SprinklerProofs.Guardrails
