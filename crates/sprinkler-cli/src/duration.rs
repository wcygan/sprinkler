use std::fmt;
use std::time::Duration;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DurationParseError {
    pub input: String,
    pub reason: String,
}

impl fmt::Display for DurationParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid duration {:?}: {}", self.input, self.reason)
    }
}

impl std::error::Error for DurationParseError {}

/// Parses a human-readable duration string such as `"2.5ms"`, `"1667us"`, `"250µs"`, `"10s"`, `"2h"`, `"0s"`.
pub fn parse_duration(input: &str) -> Result<Duration, DurationParseError> {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return Err(DurationParseError {
            input: input.to_string(),
            reason: "empty string".to_string(),
        });
    }

    // Split numeric prefix from unit suffix.
    let unit_start = trimmed
        .find(|c: char| !c.is_ascii_digit() && c != '.')
        .unwrap_or(trimmed.len());

    let num_str = &trimmed[..unit_start];
    let unit_str = trimmed[unit_start..].trim();

    if num_str.is_empty() {
        return Err(DurationParseError {
            input: input.to_string(),
            reason: "missing numeric value".to_string(),
        });
    }
    if unit_str.is_empty() {
        return Err(DurationParseError {
            input: input.to_string(),
            reason: "missing unit (expected ns, us, ms, s, m, or h)".to_string(),
        });
    }

    let value: f64 = num_str.parse().map_err(|_| DurationParseError {
        input: input.to_string(),
        reason: format!("invalid number {:?}", num_str),
    })?;

    if !value.is_finite() || value < 0.0 {
        return Err(DurationParseError {
            input: input.to_string(),
            reason: "duration must be finite and non-negative".to_string(),
        });
    }

    let multiplier_ns: f64 = match unit_str {
        "ns" => 1.0,
        "us" | "µs" | "μs" => 1_000.0,
        "ms" => 1_000_000.0,
        "s" => 1_000_000_000.0,
        "m" => 60.0 * 1_000_000_000.0,
        "h" => 3600.0 * 1_000_000_000.0,
        _ => {
            return Err(DurationParseError {
                input: input.to_string(),
                reason: format!(
                    "unknown unit {:?} (expected ns, us, ms, s, m, or h)",
                    unit_str
                ),
            });
        }
    };

    let total_ns = (value * multiplier_ns).round();
    if !total_ns.is_finite() || total_ns < 0.0 || total_ns > (u64::MAX as f64) {
        return Err(DurationParseError {
            input: input.to_string(),
            reason: "duration overflow".to_string(),
        });
    }

    Ok(Duration::from_nanos(total_ns as u64))
}

/// Formats a `Duration` cleanly for display.
pub fn format_duration(d: Duration) -> String {
    let ns = d.as_nanos();
    if ns == 0 {
        return "0s".to_string();
    }
    if ns.is_multiple_of(3_600_000_000_000) {
        return format!("{}h", ns / 3_600_000_000_000);
    }
    if ns.is_multiple_of(60_000_000_000) {
        return format!("{}m", ns / 60_000_000_000);
    }
    if ns >= 1_000_000_000 {
        let secs = d.as_secs_f64();
        if (secs - secs.round()).abs() < 1e-9 {
            return format!("{}s", secs.round() as u64);
        }
        return format!("{:.3}s", secs);
    }
    if ns >= 1_000_000 {
        let ms = ns as f64 / 1_000_000.0;
        if (ms - ms.round()).abs() < 1e-9 {
            return format!("{}ms", ms.round() as u64);
        }
        // Trim trailing zeros cleanly
        let s = format!("{:.3}", ms);
        let s = s.trim_end_matches('0').trim_end_matches('.');
        return format!("{}ms", s);
    }
    if ns >= 1_000 {
        let us = ns as f64 / 1_000.0;
        if (us - us.round()).abs() < 1e-9 {
            return format!("{}us", us.round() as u64);
        }
        let s = format!("{:.3}", us);
        let s = s.trim_end_matches('0').trim_end_matches('.');
        return format!("{}us", s);
    }
    format!("{}ns", ns)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_common_durations() {
        assert_eq!(parse_duration("0s").unwrap(), Duration::ZERO);
        assert_eq!(parse_duration("500ns").unwrap(), Duration::from_nanos(500));
        assert_eq!(parse_duration("200us").unwrap(), Duration::from_micros(200));
        assert_eq!(parse_duration("250µs").unwrap(), Duration::from_micros(250));
        assert_eq!(
            parse_duration("1667us").unwrap(),
            Duration::from_micros(1667)
        );
        assert_eq!(
            parse_duration("2.5ms").unwrap(),
            Duration::from_nanos(2_500_000)
        );
        assert_eq!(
            parse_duration("3.5ms").unwrap(),
            Duration::from_nanos(3_500_000)
        );
        assert_eq!(parse_duration("10s").unwrap(), Duration::from_secs(10));
        assert_eq!(parse_duration("2h").unwrap(), Duration::from_secs(7200));
    }

    #[test]
    fn rejects_invalid_durations() {
        assert!(parse_duration("").is_err());
        assert!(parse_duration("-1ms").is_err());
        assert!(parse_duration("10").is_err());
        assert!(parse_duration("10x").is_err());
        assert!(parse_duration("abcms").is_err());
        assert!(parse_duration("ms").is_err());
    }

    #[test]
    fn formats_durations() {
        assert_eq!(format_duration(Duration::ZERO), "0s");
        assert_eq!(format_duration(Duration::from_nanos(2_500_000)), "2.5ms");
        assert_eq!(format_duration(Duration::from_micros(250)), "250us");
        assert_eq!(format_duration(Duration::from_secs(7200)), "2h");
    }
}
