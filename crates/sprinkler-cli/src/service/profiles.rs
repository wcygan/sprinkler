//! Only the operator's TOMLs define destinations, logging, duration and limits.
//! A saved profile is a small overlay on one of those immutable templates.
use super::{BTreeMap, EffectiveConfig, PathBuf, Result, Value, json};
use serde::{Deserialize, Serialize};
use sprinkler::config::{
    PayloadMode, RawConfig, RawDscp, SpinLeadSpec, load_raw_config, resolve_and_validate,
};

pub(super) type Profiles = BTreeMap<String, EffectiveConfig>;
pub(super) type Edits = BTreeMap<String, Edit>;
const LIMIT: usize = 32;

#[derive(Serialize, Deserialize, Clone, PartialEq)]
#[serde(deny_unknown_fields)]
pub(super) struct Edit {
    base: String,
    interval_ns: u64,
    payload_bytes: usize,
    payload_mode: PayloadMode,
    dscp: u8,
    spin: String,
}

fn valid_name(name: &str) -> bool {
    (1..=64).contains(&name.len())
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
}

// Spacing from the paired uplink trials. Server-defined names are kept
// separate from operator paths. See docs/measurement.md for the evidence.
const STANDARDS: [(&str, &str, u64); 3] = [
    ("standard-peak", "Peak gaming", 1667),
    ("standard-balanced", "Balanced", 2500),
    ("standard-light", "Light", 5000),
];

fn standard(cfg: &EffectiveConfig) -> Option<&'static str> {
    if cfg.payload_bytes != 41
        || cfg.payload_mode != PayloadMode::Stamped
        || cfg.dscp.codepoint() != 8
        || cfg.spin_lead_spec != SpinLeadSpec::Explicit(std::time::Duration::from_micros(500))
    {
        return None;
    }
    STANDARDS
        .iter()
        .find(|(_, _, us)| cfg.interval.as_nanos() == u128::from(*us) * 1000)
        .map(|(_, title, _)| *title)
}

pub(super) struct Templates {
    raw: BTreeMap<String, RawConfig>,
    defaults: Profiles,
    pub(super) first: String,
}

impl Templates {
    pub(super) fn load(files: Vec<PathBuf>) -> Result<Self> {
        let mut templates = BTreeMap::new();
        let mut first = None;
        let mut defaults = Profiles::new();
        for file in files {
            let name = file
                .file_stem()
                .and_then(|s| s.to_str())
                .filter(|s| valid_name(s))
                .ok_or("invalid profile name")?
                .to_owned();
            if STANDARDS
                .iter()
                .any(|(id, _, _)| name.eq_ignore_ascii_case(id))
            {
                return Err("reserved standard profile name".into());
            }
            let (mut raw, src) = load_raw_config(Some(&file))?;
            // Pin exactly the operator-approved address for this service lifetime.
            let cfg = resolve_and_validate(raw.clone(), src, &Default::default())?;
            raw.target.address = Some(cfg.target_addr.to_string());
            first.get_or_insert(name.clone());
            if let Some(title) = standard(&cfg)
                && defaults.values().any(|other| {
                    standard(other) == Some(title)
                        && other.target_addr == cfg.target_addr
                        && other.bind_addr == cfg.bind_addr
                })
            {
                return Err("duplicate standard profile on this route".into());
            }
            defaults.insert(name.clone(), cfg);
            if templates.insert(name, raw).is_some() {
                return Err("duplicate profile".into());
            }
            if templates.len() > LIMIT {
                return Err("at most 32 profiles".into());
            }
        }
        let first = first.ok_or("missing profile")?;
        for (id, title, us) in STANDARDS {
            // Reuse an exact operator profile on this route. In particular a
            // deployed matching profile keeps its ID and existing saved intent.
            if defaults.values().any(|cfg| {
                standard(cfg) == Some(title)
                    && cfg.target_addr == defaults[&first].target_addr
                    && cfg.bind_addr == defaults[&first].bind_addr
            }) {
                continue;
            }
            let mut raw = templates[&first].clone();
            raw.pacing.interval = format!("{us}us");
            raw.pacing.payload_bytes = 41;
            raw.pacing.payload_mode = PayloadMode::Stamped;
            raw.pacing.spin_lead = "500us".into();
            raw.network.dscp = RawDscp::Int(8);
            // Never loosen a host's safety settings to admit a preset.
            if let Ok(cfg) = resolve_and_validate(raw, None, &Default::default()) {
                defaults.insert(id.into(), cfg);
            }
        }
        Ok(Self {
            raw: templates,
            defaults,
            first,
        })
    }

    pub(super) fn has_room(&self, profiles: &Profiles) -> bool {
        profiles.len() - self.defaults.len() + self.raw.len() < LIMIT
    }

    pub(super) fn modify(
        &self,
        edits: &mut Edits,
        selected: &str,
        words: &[String],
    ) -> std::result::Result<(), &'static str> {
        let name = &words[1];
        if self.defaults.get(name).and_then(standard).is_some() {
            return Err("standard profile locked");
        }
        match words[0].as_str() {
            "reset" if self.raw.contains_key(name) => {
                edits.remove(name);
            }
            "remove" if !self.raw.contains_key(name) && name != selected => {
                edits.remove(name).ok_or("unknown profile")?;
            }
            "save" => {
                let base = &words[2];
                if !valid_name(name)
                    || !self.raw.contains_key(base)
                    || (self.raw.contains_key(name) && name != base)
                    || edits.get(name).is_some_and(|edit| &edit.base != base)
                {
                    return Err("invalid profile or template");
                }
                let spin = match words[7].as_str() {
                    "auto" | "adaptive" => words[7].clone(),
                    s => s
                        .parse::<u64>()
                        .map_err(|_| "invalid spin lead")?
                        .to_string(),
                };
                let edit = Edit {
                    base: base.clone(),
                    interval_ns: words[3].parse().map_err(|_| "invalid interval")?,
                    payload_bytes: words[4].parse().map_err(|_| "invalid payload")?,
                    payload_mode: PayloadMode::parse_str(&words[5])
                        .map_err(|_| "invalid payload mode")?,
                    dscp: words[6].parse().map_err(|_| "invalid DSCP")?,
                    spin,
                };
                edits.insert(name.clone(), edit);
            }
            _ => return Err("profile protected"),
        }
        Ok(())
    }

    pub(super) fn resolve(&self, edits: &Edits) -> std::result::Result<Profiles, &'static str> {
        let mut profiles = self.defaults.clone();
        for (name, edit) in edits {
            if self.defaults.get(name).and_then(standard).is_some()
                || STANDARDS.iter().any(|(id, title, _)| {
                    name.eq_ignore_ascii_case(id)
                        || (!self.raw.contains_key(name) && name.eq_ignore_ascii_case(title))
                })
            {
                return Err("standard profile locked");
            }
            if !valid_name(name) || (self.raw.contains_key(name) && name != &edit.base) {
                return Err("invalid saved profile");
            }
            let mut raw = self.raw.get(&edit.base).ok_or("missing template")?.clone();
            raw.pacing.interval = format!("{}ns", edit.interval_ns);
            raw.pacing.payload_bytes = edit.payload_bytes;
            raw.pacing.payload_mode = edit.payload_mode;
            raw.network.dscp = RawDscp::Int(edit.dscp.into());
            raw.pacing.spin_lead = match edit.spin.as_str() {
                "auto" | "adaptive" => edit.spin.clone(),
                ns => format!("{ns}ns"),
            };
            let cfg = resolve_and_validate(raw, None, &Default::default())
                .map_err(|_| "settings outside sender limits")?;
            if standard(&cfg).is_some() {
                return Err("duplicate standard profile");
            }
            profiles.insert(name.clone(), cfg);
        }
        if profiles.len() - self.defaults.len() + self.raw.len() > LIMIT {
            return Err("profile limit reached");
        }
        Ok(profiles)
    }
}

// Send enough to preview even an inactive profile, without addresses or paths.
pub(super) fn settings(profiles: &Profiles, edits: &Edits) -> Value {
    let mut items = json!({});
    for (name, cfg) in profiles {
        let spin = match cfg.spin_lead_spec {
            SpinLeadSpec::Auto => "auto".into(),
            SpinLeadSpec::Adaptive => "adaptive".into(),
            SpinLeadSpec::Explicit(d) => d.as_nanos().to_string(),
        };
        items[name] = json!({
            "base": edits.get(name).map_or(name, |edit| &edit.base),
            "edited": edits.contains_key(name), "standard":standard(cfg),
            "interval_ns": cfg.interval.as_nanos(), "spin": spin,
            "payload_bytes": cfg.payload_bytes, "payload_mode": cfg.payload_mode,
            "dscp": cfg.dscp.codepoint(), "is_ipv6": cfg.target_addr.is_ipv6(),
            "min_interval_ns": cfg.min_interval.as_nanos(), "max_wire_kbps": cfg.max_wire_kbps,
        });
    }
    items
}
