//! Pure-`std` UTC wall-clock timestamp helpers (zero external dependencies).
//!
//! Uses Howard Hinnant's exact civil-from-days algorithm to format nanosecond
//! Unix timestamps as RFC 3339 UTC strings (`YYYY-MM-DDTHH:MM:SS.nnnnnnnnnZ`)
//! for correlating `sprinkler` gap logs with `ladder` captures and modem logs.

use std::time::{SystemTime, UNIX_EPOCH};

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
    let total_secs = unix_ns / 1_000_000_000;
    let subsec_ns = unix_ns % 1_000_000_000;

    let days = (total_secs / 86_400) as i64;
    let rem_secs = total_secs % 86_400;
    let hour = rem_secs / 3_600;
    let minute = (rem_secs % 3_600) / 60;
    let second = rem_secs % 60;

    let (year, month, day) = civil_from_days(days);
    format!("{year:04}-{month:02}-{day:02}T{hour:02}:{minute:02}:{second:02}.{subsec_ns:09}Z")
}

/// Converts days since `1970-01-01` to Gregorian `(year, month, day)`.
///
/// Reference: Howard Hinnant, "chrono-Compatible Low-Level Date Algorithms"
/// (`civil_from_days`), exact for all proleptic Gregorian dates.
fn civil_from_days(days_since_epoch: i64) -> (i64, u32, u32) {
    let z = days_since_epoch + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64; // [0, 146096]
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365; // [0, 399]
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100); // [0, 365]
    let mp = (5 * doy + 2) / 153; // [0, 11]
    let d = doy - (153 * mp + 2) / 5 + 1; // [1, 31]
    let m = if mp < 10 { mp + 3 } else { mp - 9 }; // [1, 12]
    let year = if m <= 2 { y + 1 } else { y };
    (year, m as u32, d as u32)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formats_known_utc_timestamps() {
        assert_eq!(format_utc_rfc3339(0), "1970-01-01T00:00:00.000000000Z");
        // Leap day: 2024-02-29T23:59:59.123456789Z = 1709251199s
        assert_eq!(
            format_utc_rfc3339(1_709_251_199_123_456_789),
            "2024-02-29T23:59:59.123456789Z"
        );
        // 2026-12-08T00:00:00Z = 1796688000s
        assert_eq!(
            format_utc_rfc3339(1_796_688_000_000_000_000),
            "2026-12-08T00:00:00.000000000Z"
        );
        // Non-leap century boundary: 2100-03-01T00:00:00Z = 4107542400s
        assert_eq!(
            format_utc_rfc3339(4_107_542_400_000_000_000),
            "2100-03-01T00:00:00.000000000Z"
        );
    }

    #[test]
    fn unix_now_is_plausible() {
        let now = unix_now_ns();
        // After 2024-01-01
        assert!(now > 1_704_067_200_000_000_000);
        let formatted = format_utc_rfc3339(now);
        assert!(formatted.ends_with('Z'));
        assert_eq!(formatted.len(), 30);
    }
}
