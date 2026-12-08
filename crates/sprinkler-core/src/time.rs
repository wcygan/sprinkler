//! Pure Gregorian civil-date and UTC timestamp decomposition (Howard Hinnant's algorithm).

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct CivilDate {
    pub year: i64,
    pub month: u32,
    pub day: u32,
}

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct UtcParts {
    pub year: i64,
    pub month: u32,
    pub day: u32,
    pub hour: u64,
    pub minute: u64,
    pub second: u64,
    pub subsec_ns: u64,
}

/// Converts days since `1970-01-01` to Gregorian `(year, month, day)`.
///
/// Reference: Howard Hinnant, "chrono-Compatible Low-Level Date Algorithms"
/// (`civil_from_days`).
pub fn civil_from_days(days_since_epoch: i64) -> CivilDate {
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
    CivilDate {
        year,
        month: m as u32,
        day: d as u32,
    }
}

/// Decomposes nanoseconds since `1970-01-01T00:00:00Z` into exact UTC calendar parts.
pub fn unix_ns_to_utc_parts(unix_ns: u64) -> UtcParts {
    let total_secs = unix_ns / 1_000_000_000;
    let subsec_ns = unix_ns % 1_000_000_000;
    let days = (total_secs / 86_400) as i64;
    let rem_secs = total_secs % 86_400;
    let hour = rem_secs / 3_600;
    let minute = (rem_secs % 3_600) / 60;
    let second = rem_secs % 60;
    let date = civil_from_days(days);
    UtcParts {
        year: date.year,
        month: date.month,
        day: date.day,
        hour,
        minute,
        second,
        subsec_ns,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_epoch_and_leap_dates() {
        assert_eq!(
            civil_from_days(0),
            CivilDate {
                year: 1970,
                month: 1,
                day: 1
            }
        );
        let p = unix_ns_to_utc_parts(1_709_251_199_123_456_789);
        assert_eq!(
            p,
            UtcParts {
                year: 2024,
                month: 2,
                day: 29,
                hour: 23,
                minute: 59,
                second: 59,
                subsec_ns: 123_456_789,
            }
        );
    }
}
