//! Pure deterministic counterbalanced sweep scheduling, multi-arm Latin-square rotation,
//! per-arm guardrail validation, and integer basis-point pacing-gate evaluation.

use crate::guardrails::{GuardrailError, RawGuardrails, ValidGuardrails, validate_guardrails};

/// Basis-point denominator (`10_000 bps = 100.00%`, `100 bps = 1.00%`).
pub const MAX_LONG_GAP_BPS: u64 = 10_000;

/// Per-arm parameter overrides applied on top of a shared `RawGuardrails` template.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct SweepArmParams {
    pub interval_ns: u64,
    pub payload_bytes: usize,
    pub dscp_codepoint: u8,
}

/// Deterministic counterbalanced A/B & B/A arm index for a 2-arm sweep.
///
/// - Even pairs (`pair_idx % 2 == 0`) run arm `0` in slot `0` and arm `1` in slot `1` (AB).
/// - Odd pairs (`pair_idx % 2 == 1`) run arm `1` in slot `0` and arm `0` in slot `1` (BA).
/// - `slot` is reduced modulo 2.
#[inline]
pub fn arm_for_block(pair_idx: usize, slot: usize) -> usize {
    let pair_parity = pair_idx % 2;
    let slot_parity = slot % 2;
    if pair_parity == 0 {
        slot_parity
    } else {
        1 - slot_parity
    }
}

/// Deterministic cyclic Latin-square arm index for an `num_arms`-arm sweep
/// (fixed-payload spacing sweeps, fixed-spacing payload sweeps, etc.).
///
/// Computes `(round_idx + slot) mod num_arms` without intermediate overflow.
/// Returns `None` if `num_arms == 0`.
///
/// For `num_arms == 2`, this coincides with `arm_for_block(round_idx, slot)` (AB / BA).
#[inline]
pub fn latin_square_arm(num_arms: usize, round_idx: usize, slot: usize) -> Option<usize> {
    if num_arms == 0 {
        return None;
    }
    let r = round_idx % num_arms;
    let s = slot % num_arms;
    let rem = num_arms - r;
    let idx = if s >= rem { s - rem } else { r + s };
    Some(idx)
}

/// Validates a single sweep arm by applying `arm` onto `base` and delegating to
/// `guardrails::validate_guardrails`.
pub fn validate_sweep_arm(
    base: RawGuardrails,
    arm: SweepArmParams,
) -> Result<ValidGuardrails, GuardrailError> {
    let raw = RawGuardrails {
        min_interval_ns: base.min_interval_ns,
        interval_ns: arm.interval_ns,
        payload_bytes: arm.payload_bytes,
        payload_mode: base.payload_mode,
        is_ipv6: base.is_ipv6,
        spin_lead: base.spin_lead,
        duration_ns: base.duration_ns,
        allow_infinite: base.allow_infinite,
        dscp_codepoint: arm.dscp_codepoint,
        ttl: base.ttl,
    };
    validate_guardrails(raw)
}

/// Evaluates the pacing quality gate in exact integer arithmetic (basis points).
///
/// Passes iff `sent > 0`, `max_long_gap_bps <= 10_000`, `long_gaps <= sent`, and
/// `long_gaps * 10_000 <= sent * max_long_gap_bps` (evaluated in `u128` to prevent overflow).
#[inline]
pub fn pacing_gate_passed(long_gaps: u64, sent: u64, max_long_gap_bps: u64) -> bool {
    if sent == 0 || max_long_gap_bps > MAX_LONG_GAP_BPS || long_gaps > sent {
        return false;
    }
    let lhs = (long_gaps as u128) * (MAX_LONG_GAP_BPS as u128);
    let rhs = (sent as u128) * (max_long_gap_bps as u128);
    lhs <= rhs
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::guardrails::{PayloadModeCore, SpinLeadModeCore};

    fn base_guardrails() -> RawGuardrails {
        RawGuardrails {
            min_interval_ns: 500_000,
            interval_ns: 2_500_000,
            payload_bytes: 41,
            payload_mode: PayloadModeCore::Stamped,
            is_ipv6: false,
            spin_lead: SpinLeadModeCore::Auto {
                platform_default_ns: 3_500_000,
            },
            duration_ns: Some(1_000_000_000),
            allow_infinite: false,
            dscp_codepoint: 8,
            ttl: Some(64),
        }
    }

    #[test]
    fn arm_for_block_alternates_ab_ba() {
        assert_eq!(arm_for_block(0, 0), 0);
        assert_eq!(arm_for_block(0, 1), 1);
        assert_eq!(arm_for_block(1, 0), 1);
        assert_eq!(arm_for_block(1, 1), 0);
        assert_eq!(arm_for_block(2, 0), 0);
        assert_eq!(arm_for_block(2, 1), 1);
        assert_eq!(arm_for_block(3, 0), 1);
        assert_eq!(arm_for_block(3, 1), 0);
    }

    #[test]
    fn latin_square_covers_every_arm_and_matches_ab_ba_for_two() {
        assert_eq!(latin_square_arm(0, 0, 0), None);

        for pair in 0..6 {
            for slot in 0..2 {
                assert_eq!(
                    latin_square_arm(2, pair, slot),
                    Some(arm_for_block(pair, slot))
                );
            }
        }

        // 4-arm Latin square: every round visits 0, 1, 2, 3 once; every slot visits 0, 1, 2, 3 once.
        let n = 4;
        for r in 0..n {
            let mut seen = [false; 4];
            for s in 0..n {
                let arm = latin_square_arm(n, r, s).unwrap();
                assert!(!seen[arm]);
                seen[arm] = true;
            }
            assert!(seen.iter().all(|&b| b));
        }
        for s in 0..n {
            let mut seen = [false; 4];
            for r in 0..n {
                let arm = latin_square_arm(n, r, s).unwrap();
                assert!(!seen[arm]);
                seen[arm] = true;
            }
            assert!(seen.iter().all(|&b| b));
        }

        // Large values near usize::MAX do not overflow.
        assert_eq!(
            latin_square_arm(usize::MAX, usize::MAX - 1, usize::MAX - 1),
            Some(usize::MAX - 2)
        );
    }

    #[test]
    fn validate_sweep_arm_delegates_guardrails() {
        let base = base_guardrails();
        let ok_arm = SweepArmParams {
            interval_ns: 1_667_000,
            payload_bytes: 120,
            dscp_codepoint: 0,
        };
        let valid = validate_sweep_arm(base, ok_arm).expect("valid arm");
        assert_eq!(valid.interval_ns, 1_667_000);
        assert_eq!(valid.payload_bytes, 120);
        assert_eq!(valid.dscp_codepoint, 0);
        assert_eq!(valid.tos_byte, 0x00);

        let fast_arm = SweepArmParams {
            interval_ns: 100_000,
            payload_bytes: 41,
            dscp_codepoint: 8,
        };
        assert_eq!(
            validate_sweep_arm(base, fast_arm),
            Err(GuardrailError::IntervalBelowMinInterval)
        );

        let oversized_arm = SweepArmParams {
            interval_ns: 2_500_000,
            payload_bytes: 1201,
            dscp_codepoint: 8,
        };
        assert_eq!(
            validate_sweep_arm(base, oversized_arm),
            Err(GuardrailError::PayloadBytesOutOfRange)
        );

        let bad_dscp_arm = SweepArmParams {
            interval_ns: 2_500_000,
            payload_bytes: 41,
            dscp_codepoint: 64,
        };
        assert_eq!(
            validate_sweep_arm(base, bad_dscp_arm),
            Err(GuardrailError::DscpOutOfRange)
        );
    }

    #[test]
    fn pacing_gate_exact_bps_boundary() {
        // 1.00% = 100 bps
        assert!(pacing_gate_passed(0, 1000, 100));
        assert!(pacing_gate_passed(10, 1000, 100));
        assert!(!pacing_gate_passed(11, 1000, 100));

        // Zero sent always fails
        assert!(!pacing_gate_passed(0, 0, 100));
        // Invalid bps > 10_000 always fails
        assert!(!pacing_gate_passed(0, 100, 10_001));
        // long_gaps > sent always fails
        assert!(!pacing_gate_passed(101, 100, 10_000));
        // Large u64 values do not overflow
        assert!(pacing_gate_passed(u64::MAX / 100, u64::MAX, 100));
    }
}
