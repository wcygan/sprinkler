//! Pure integer safety guardrails, DSCP encoding, wire-size calculation,
//! and `auto` `spin_lead` clamping.

use crate::wire::HEADER_LEN;

pub const HARD_MIN_INTERVAL_NS: u64 = 200_000;
pub const MAX_PAYLOAD_BYTES: usize = 1200;
pub const MIN_TTL: u32 = 8;
pub const MAX_TTL: u32 = 255;
pub const MAX_DSCP: u8 = 63;

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum PayloadModeCore {
    Stamped,
    Zero,
}

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum SpinLeadModeCore {
    Auto { platform_default_ns: u64 },
    Explicit { ns: u64 },
}

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct RawGuardrails {
    pub min_interval_ns: u64,
    pub interval_ns: u64,
    pub payload_bytes: usize,
    pub payload_mode: PayloadModeCore,
    pub is_ipv6: bool,
    pub spin_lead: SpinLeadModeCore,
    pub duration_ns: Option<u64>,
    pub allow_infinite: bool,
    pub dscp_codepoint: u8,
    pub ttl: Option<u32>,
}

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct ValidGuardrails {
    pub min_interval_ns: u64,
    pub interval_ns: u64,
    pub payload_bytes: usize,
    pub wire_bytes: usize,
    pub payload_mode: PayloadModeCore,
    pub spin_lead_ns: u64,
    pub spin_lead_clamped: bool,
    pub pure_spin: bool,
    pub duration_ns: Option<u64>,
    pub dscp_codepoint: u8,
    pub tos_byte: u8,
    pub ttl: Option<u32>,
}

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum GuardrailError {
    MinIntervalBelowHardFloor,
    IntervalBelowMinInterval,
    PayloadBytesOutOfRange,
    StampedPayloadTooShort,
    ExplicitSpinLeadExceedsInterval,
    InfiniteDurationNotAllowed,
    ZeroDuration,
    DscpOutOfRange,
    TtlOutOfRange,
}

/// Computes IP+UDP wire packet size in bytes.
/// IPv4 header = 20 B, IPv6 header = 40 B, UDP header = 8 B.
#[inline]
pub fn wire_packet_bytes(payload_bytes: usize, is_ipv6: bool) -> usize {
    let ip_hdr: usize = if is_ipv6 { 40 } else { 20 };
    payload_bytes + ip_hdr + 8
}

/// Converts a validated 6-bit DSCP codepoint (`0..=63`) into the 8-bit IPv4 TOS / IPv6 TCLASS
/// byte (`codepoint << 2`, ECN bits = 0).
#[inline]
pub fn dscp_to_tos(codepoint: u8) -> u8 {
    codepoint << 2
}

/// Clamps `spin_lead = "auto"` to at most `interval_ns / 2` so `auto` never silently
/// degenerates into pure-spinning a CPU core.
#[inline]
pub fn clamp_auto_spin_lead(platform_default_ns: u64, interval_ns: u64) -> (u64, bool) {
    let half = interval_ns / 2;
    if platform_default_ns > half {
        (half, true)
    } else {
        (platform_default_ns, false)
    }
}

/// Validates all core safety guardrails in pure integer arithmetic.
pub fn validate_guardrails(raw: RawGuardrails) -> Result<ValidGuardrails, GuardrailError> {
    if raw.min_interval_ns < HARD_MIN_INTERVAL_NS {
        return Err(GuardrailError::MinIntervalBelowHardFloor);
    }
    if raw.interval_ns == 0 || raw.interval_ns < raw.min_interval_ns {
        return Err(GuardrailError::IntervalBelowMinInterval);
    }
    if raw.payload_bytes == 0 || raw.payload_bytes > MAX_PAYLOAD_BYTES {
        return Err(GuardrailError::PayloadBytesOutOfRange);
    }
    if matches!(raw.payload_mode, PayloadModeCore::Stamped) && raw.payload_bytes < HEADER_LEN {
        return Err(GuardrailError::StampedPayloadTooShort);
    }

    let (spin_lead_ns, spin_lead_clamped) = match raw.spin_lead {
        SpinLeadModeCore::Auto {
            platform_default_ns,
        } => clamp_auto_spin_lead(platform_default_ns, raw.interval_ns),
        SpinLeadModeCore::Explicit { ns } => {
            if ns > raw.interval_ns {
                return Err(GuardrailError::ExplicitSpinLeadExceedsInterval);
            }
            (ns, false)
        }
    };
    let pure_spin = spin_lead_ns >= raw.interval_ns;

    match raw.duration_ns {
        None => {
            if !raw.allow_infinite {
                return Err(GuardrailError::InfiniteDurationNotAllowed);
            }
        }
        Some(d) => {
            if d == 0 {
                return Err(GuardrailError::ZeroDuration);
            }
        }
    }

    if raw.dscp_codepoint > MAX_DSCP {
        return Err(GuardrailError::DscpOutOfRange);
    }

    if let Some(ttl) = raw.ttl {
        if ttl < MIN_TTL || ttl > MAX_TTL {
            return Err(GuardrailError::TtlOutOfRange);
        }
    }

    let wire_bytes = wire_packet_bytes(raw.payload_bytes, raw.is_ipv6);
    let tos_byte = dscp_to_tos(raw.dscp_codepoint);

    Ok(ValidGuardrails {
        min_interval_ns: raw.min_interval_ns,
        interval_ns: raw.interval_ns,
        payload_bytes: raw.payload_bytes,
        wire_bytes,
        payload_mode: raw.payload_mode,
        spin_lead_ns,
        spin_lead_clamped,
        pure_spin,
        duration_ns: raw.duration_ns,
        dscp_codepoint: raw.dscp_codepoint,
        tos_byte,
        ttl: raw.ttl,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn valid_raw() -> RawGuardrails {
        RawGuardrails {
            min_interval_ns: 500_000,
            interval_ns: 2_500_000,
            payload_bytes: 41,
            payload_mode: PayloadModeCore::Stamped,
            is_ipv6: false,
            spin_lead: SpinLeadModeCore::Auto {
                platform_default_ns: 3_500_000,
            },
            duration_ns: Some(10_000_000_000),
            allow_infinite: false,
            dscp_codepoint: 8,
            ttl: Some(64),
        }
    }

    #[test]
    fn auto_spin_lead_clamps_to_half_interval() {
        let valid = validate_guardrails(valid_raw()).expect("valid");
        assert_eq!(valid.spin_lead_ns, 1_250_000);
        assert!(valid.spin_lead_clamped);
        assert!(!valid.pure_spin);
        assert_eq!(valid.wire_bytes, 69);
        assert_eq!(valid.tos_byte, 0x20);
    }

    #[test]
    fn rejects_guardrail_violations() {
        let mut r = valid_raw();
        r.min_interval_ns = 199_999;
        assert_eq!(
            validate_guardrails(r),
            Err(GuardrailError::MinIntervalBelowHardFloor)
        );

        let mut r = valid_raw();
        r.ttl = Some(7);
        assert_eq!(validate_guardrails(r), Err(GuardrailError::TtlOutOfRange));

        let mut r = valid_raw();
        r.dscp_codepoint = 64;
        assert_eq!(validate_guardrails(r), Err(GuardrailError::DscpOutOfRange));
    }
}
