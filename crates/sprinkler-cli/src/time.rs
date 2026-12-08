//! Pure-`std` UTC wall-clock timestamp helpers delegating Gregorian date math
//! to the Aeneas-verified `sprinkler-core` crate.

use std::time::{SystemTime, UNIX_EPOCH};

use sprinkler_core::time::unix_ns_to_utc_parts;

/// Returns the current wall-clock time as nanoseconds since `1970-01-01T00:00:00Z`.
pub fn unix_now_ns() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos().min(u64::MAX as u128) as u64)
        .unwrap_or(0)
}

/// Formats nanoseconds since `1970-01-01T00:00:00Z` as an RFC 3339 UTC string
/// with nanosecond precision (`YYYY-MM-DDTHH:MM:SS.nnnnnnnnnZ`).
pub fn format_utc_rfc3339(unix_ns: u64) -> String {
    let p = unix_ns_to_utc_parts(unix_ns);
    format!(
        "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}.{:09}Z",
        p.year, p.month, p.day, p.hour, p.minute, p.second, p.subsec_ns
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formats_known_utc_timestamps() {
        assert_eq!(format_utc_rfc3339(0), "1970-01-01T00:00:00.000000000Z");
        assert_eq!(
            format_utc_rfc3339(1_709_251_199_123_456_789),
            "2024-02-29T23:59:59.123456789Z"
        );
        assert_eq!(
            format_utc_rfc3339(1_796_688_000_000_000_000),
            "2026-12-08T00:00:00.000000000Z"
        );
        assert_eq!(
            format_utc_rfc3339(4_107_542_400_000_000_000),
            "2100-03-01T00:00:00.000000000Z"
        );
    }

    #[test]
    fn unix_now_is_plausible() {
        let now = unix_now_ns();
        assert!(now > 1_704_067_200_000_000_000);
        let formatted = format_utc_rfc3339(now);
        assert!(formatted.ends_with('Z'));
        assert_eq!(formatted.len(), 30);
    }
}
