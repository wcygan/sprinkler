//! Editable values and validation for the preview. Only the sender can
//! authorize a change. It revalidates against the original TOML on every save.
use serde_json::Value;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Spin {
    Auto,
    Adaptive,
    Fixed,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Values {
    pub name: String,
    pub rate: String,
    pub size: String,
    pub stamped: bool,
    pub dscp: String,
    pub spin: Spin,
    pub lead: String,
}

pub struct Preview {
    pub command: String,
    pub kbps: f64,
    pub interval_us: f64,
}

pub fn rate_label(interval_ns: u64) -> String {
    // Only the display is rounded. Retain the exact interval when changing
    // unrelated fields, including imported 1667 µs profiles.
    let rate = 1e9 / interval_ns as f64;
    if rate < 0.01 {
        return rate.to_string();
    }
    format!("{rate:.2}")
        .trim_end_matches('0')
        .trim_end_matches('.')
        .to_owned()
}

pub fn standard_rate_label(interval_ns: u64) -> String {
    format!("{:.0}", 1e9 / interval_ns as f64)
}

pub fn dscp_label(value: u64) -> String {
    match value {
        0 => "CS0".into(),
        1 => "LE".into(),
        8 => "CS1".into(),
        n => n.to_string(),
    }
}

pub fn valid_name(s: &str) -> bool {
    (1..=64).contains(&s.len())
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
}

impl Values {
    pub fn load(name: &str, cfg: &Value) -> Option<Self> {
        let spin = cfg["spin"].as_str()?;
        let interval = cfg["interval_ns"].as_u64()?;
        Some(Self {
            name: name.into(),
            rate: rate_label(interval),
            size: cfg["payload_bytes"].as_u64()?.to_string(),
            stamped: cfg["payload_mode"] == "stamped",
            dscp: dscp_label(cfg["dscp"].as_u64()?),
            spin: match spin {
                "auto" => Spin::Auto,
                "adaptive" => Spin::Adaptive,
                _ => Spin::Fixed,
            },
            lead: (spin.parse::<u64>().unwrap_or((interval / 2).min(500000)) as f64 / 1000.)
                .to_string(),
        })
    }

    pub fn preview(&self, cfg: &Value, profiles: &Value) -> Result<Preview, String> {
        let base = cfg["base"]
            .as_str()
            .filter(|name| valid_name(name))
            .ok_or("Missing profile template.")?;
        if !valid_name(&self.name) {
            return Err("Use 1–64 letters, numbers, dots, underscores or hyphens.".into());
        }
        let minimum = cfg["min_interval_ns"]
            .as_u64()
            .ok_or("Missing sender limits.")?
            .max(200000);
        let original = cfg["interval_ns"]
            .as_u64()
            .ok_or("Missing packet interval.")?;
        let rate = self.rate.trim().parse::<f64>().unwrap_or_default();
        if !rate.is_finite() || rate <= 0. || 1e9 / rate >= u64::MAX as f64 {
            return Err("Enter a positive packet rate.".into());
        }
        let interval = if self.rate.trim() == rate_label(original) {
            original
        } else {
            (1e9 / rate).round() as u64
        };
        if interval < minimum {
            return Err(format!(
                "Maximum rate is {} pps for this profile.",
                rate_label(minimum)
            ));
        }
        let bytes = self.size.trim().parse::<u64>().unwrap_or_default();
        let min = if self.stamped { 20 } else { 1 };
        if !(min..=1200).contains(&bytes) {
            return Err(format!("Payload must be {min}–1,200 bytes."));
        }
        let header = if cfg["is_ipv6"] == true { 48 } else { 28 };
        let kbps = (bytes + header) as f64 * 8e6 / interval as f64;
        let limit = cfg["max_wire_kbps"]
            .as_f64()
            .ok_or("Missing sender limits.")?;
        if kbps > limit {
            return Err(format!(
                "{kbps:.1} kbps exceeds the {limit} kbps limit. Reduce rate or size."
            ));
        }
        let dscp = match self.dscp.trim().to_ascii_lowercase().as_str() {
            "cs0" => 0,
            "le" => 1,
            "cs1" => 8,
            s => s
                .parse::<u8>()
                .ok()
                .filter(|n| *n <= 63)
                .ok_or("DSCP must be CS0, CS1, LE or 0–63.")?,
        };
        let mode = if self.stamped { "stamped" } else { "zero" };
        let spin = match self.spin {
            Spin::Auto => "auto".to_owned(),
            Spin::Adaptive => "adaptive".to_owned(),
            Spin::Fixed => {
                let lead = self
                    .lead
                    .trim()
                    .parse::<f64>()
                    .map_err(|_| "Enter a spin lead in microseconds.")?;
                let ns = (lead * 1000.).round();
                if !ns.is_finite() || lead < 0. || ns > interval as f64 {
                    return Err(format!(
                        "Spin lead must be 0–{} µs.",
                        interval as f64 / 1000.
                    ));
                }
                (ns as u64).to_string()
            }
        };
        if let Some(profiles) = profiles.as_object() {
            // Peak gaming's 1,667 µs interval reads as 600 pps in the
            // sidebar and 599.88 at editor precision. Recognize both.
            let display_rate = rate_label(interval);
            for preset in profiles.values().filter(|v| v["standard"].is_string()) {
                let Some(ns) = preset["interval_ns"].as_u64() else {
                    continue;
                };
                if (display_rate == standard_rate_label(ns) || display_rate == rate_label(ns))
                    && preset["payload_bytes"] == bytes
                    && preset["payload_mode"] == mode
                    && preset["spin"] == spin
                    && preset["dscp"] == dscp
                {
                    return Err(format!(
                        "These settings match {}. Use the standard profile.",
                        preset["standard"].as_str().unwrap()
                    ));
                }
            }
        }
        Ok(Preview {
            kbps,
            interval_us: interval as f64 / 1000.,
            command: format!(
                "save {} {base} {interval} {bytes} {mode} {dscp} {spin}",
                self.name
            ),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    fn profile() -> Value {
        json!({"base":"home","interval_ns":1667000,"payload_bytes":41,"payload_mode":"stamped",
            "dscp":8,"spin":"500000","is_ipv6":false,"min_interval_ns":500000,"max_wire_kbps":1000.0})
    }
    #[test]
    fn exact_interval_and_wire_preview() {
        let cfg = profile();
        let mut v = Values::load("home", &cfg).unwrap();
        assert_eq!(
            v.preview(&cfg, &Value::Null).unwrap().command,
            "save home home 1667000 41 stamped 8 500000"
        );
        v.rate = "400".into();
        v.spin = Spin::Adaptive;
        v.dscp = "LE".into();
        let p = v.preview(&cfg, &Value::Null).unwrap();
        assert_eq!(p.command, "save home home 2500000 41 stamped 1 adaptive");
        assert_eq!(p.kbps, 220.8);
        let mut v6 = cfg;
        v6["is_ipv6"] = json!(true);
        assert_eq!(v.preview(&v6, &Value::Null).unwrap().kbps, 284.8);
    }
    #[test]
    fn cannot_save_an_exact_copy_of_a_standard() {
        let cfg = profile();
        let mut data = cfg.clone();
        data["standard"] = json!("Peak gaming");
        let presets = json!({"original":data});
        let mut v = Values::load("my-profile", &cfg).unwrap();
        v.dscp = "8".to_owned();
        assert!(v.preview(&cfg, &presets).is_err());
        v.rate = "350".to_owned();
        assert!(v.preview(&cfg, &presets).is_ok());
    }
    #[test]
    fn new_profile_recognizes_the_displayed_peak_rate() {
        let mut peak = profile();
        peak["standard"] = json!("Peak gaming");
        let presets = json!({"gaming": peak});
        let mut cfg = profile();
        cfg["interval_ns"] = json!(2500000);
        let mut v = Values::load("custom", &cfg).unwrap();
        for rate in ["600", "600.0", "599.88"] {
            v.rate = rate.into();
            assert!(
                v.preview(&cfg, &presets)
                    .is_err_and(|e| e.contains("Peak gaming"))
            );
        }
        v.rate = "600".into();
        v.size = "42".into();
        assert!(v.preview(&cfg, &presets).is_ok());
    }
    #[test]
    fn invalid_values_never_form_a_command() {
        let cfg = profile();
        let original = Values::load("home", &cfg).unwrap();
        for bad in ["", "0", "-1", "NaN", "inf", "2001", "1e-30"] {
            assert!(
                Values {
                    rate: bad.into(),
                    ..original.clone()
                }
                .preview(&cfg, &Value::Null)
                .is_err()
            );
        }
        for v in [
            Values {
                name: "x y".into(),
                ..original.clone()
            },
            Values {
                name: "../../x".into(),
                ..original.clone()
            },
            Values {
                size: "19".into(),
                ..original.clone()
            },
            Values {
                size: "1000".into(),
                ..original.clone()
            },
            Values {
                lead: "1668".into(),
                ..original.clone()
            },
            Values {
                dscp: "64".into(),
                ..original.clone()
            },
            Values {
                dscp: "1;".into(),
                ..original.clone()
            },
        ] {
            assert!(v.preview(&cfg, &Value::Null).is_err());
        }
    }
}
