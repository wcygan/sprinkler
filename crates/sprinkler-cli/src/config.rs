use std::fmt;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::time::Duration;

use serde::{Deserialize, Serialize};

use sprinkler_core::guardrails::{
    self as core_guardrails, GuardrailError, PayloadModeCore, RawGuardrails, SpinLeadModeCore,
};

use crate::duration::{format_duration, parse_duration};
use crate::wire::HEADER_LEN;

pub const HARD_MIN_INTERVAL: Duration = Duration::from_nanos(core_guardrails::HARD_MIN_INTERVAL_NS);
pub const MAX_PAYLOAD_BYTES: usize = core_guardrails::MAX_PAYLOAD_BYTES;
pub const MIN_TTL: u32 = core_guardrails::MIN_TTL;

/// Platform-specific default spin lead when `spin_lead = "auto"`.
pub fn auto_spin_lead() -> Duration {
    #[cfg(target_os = "linux")]
    {
        Duration::from_micros(250)
    }
    #[cfg(target_os = "macos")]
    {
        Duration::from_micros(3500)
    }
    #[cfg(target_os = "windows")]
    {
        Duration::from_micros(2000)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        Duration::from_micros(1000)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum PayloadMode {
    Stamped,
    Zero,
}

impl PayloadMode {
    pub fn parse_str(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "stamped" => Ok(PayloadMode::Stamped),
            "zero" => Ok(PayloadMode::Zero),
            other => Err(format!(
                "invalid payload_mode {:?} (expected \"stamped\" or \"zero\")",
                other
            )),
        }
    }
}

impl fmt::Display for PayloadMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PayloadMode::Stamped => write!(f, "stamped"),
            PayloadMode::Zero => write!(f, "zero"),
        }
    }
}

/// DiffServ Code Point (0..=63).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Dscp(u8);

impl Dscp {
    pub const CS0: Dscp = Dscp(0);
    pub const LE: Dscp = Dscp(1);
    pub const CS1: Dscp = Dscp(8);

    pub fn from_codepoint(cp: u8) -> Result<Self, String> {
        if cp <= 63 {
            Ok(Dscp(cp))
        } else {
            Err(format!("DSCP value {} out of range (must be 0..=63)", cp))
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, String> {
        let lower = s.trim().to_ascii_lowercase();
        match lower.as_str() {
            "cs1" => Ok(Dscp::CS1),
            "le" => Ok(Dscp::LE),
            "cs0" => Ok(Dscp::CS0),
            other => {
                let n: u8 = other.parse().map_err(|_| {
                    format!(
                        "invalid DSCP {:?} (expected \"cs1\", \"le\", \"cs0\", or integer 0..=63)",
                        s
                    )
                })?;
                Dscp::from_codepoint(n)
            }
        }
    }

    /// Returns the 6-bit DSCP codepoint (0..=63).
    pub fn codepoint(self) -> u8 {
        self.0
    }

    /// Returns the 8-bit IPv4 TOS / IPv6 TCLASS byte (`codepoint << 2`, ECN bits = 0).
    pub fn tos_byte(self) -> u8 {
        core_guardrails::dscp_to_tos(self.0)
    }

    /// Hex string representation of the TOS byte, e.g. `"0x20"`.
    pub fn tos_hex(self) -> String {
        format!("0x{:02x}", self.tos_byte())
    }

    pub fn label(self) -> String {
        match self.0 {
            8 => "cs1".to_string(),
            1 => "le".to_string(),
            0 => "cs0".to_string(),
            n => n.to_string(),
        }
    }
}

impl fmt::Display for Dscp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} (dscp={}, tos={})",
            self.label(),
            self.0,
            self.tos_hex()
        )
    }
}

#[derive(Debug, Clone, Deserialize)]
#[serde(untagged)]
pub enum RawDscp {
    Name(String),
    Int(i64),
}

impl Default for RawDscp {
    fn default() -> Self {
        RawDscp::Name("cs1".to_string())
    }
}

impl RawDscp {
    pub fn resolve(&self) -> Result<Dscp, String> {
        match self {
            RawDscp::Name(s) => Dscp::parse_str(s),
            RawDscp::Int(n) => {
                if (0..=63).contains(n) {
                    Ok(Dscp(*n as u8))
                } else {
                    Err(format!("DSCP value {} out of range (must be 0..=63)", n))
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpinLeadSpec {
    Adaptive,
    Auto,
    Explicit(Duration),
}

impl SpinLeadSpec {
    pub fn parse_str(s: &str) -> Result<Self, String> {
        let trimmed = s.trim();
        if trimmed.eq_ignore_ascii_case("adaptive") {
            Ok(Self::Adaptive)
        } else if trimmed.eq_ignore_ascii_case("auto") {
            Ok(SpinLeadSpec::Auto)
        } else {
            let d = parse_duration(trimmed).map_err(|e| format!("invalid spin_lead: {}", e))?;
            Ok(SpinLeadSpec::Explicit(d))
        }
    }

    /// Resolves the effective spin lead for `interval`.
    ///
    /// In `Auto` mode, clamps the platform default to `interval / 2` so `sprinkler`
    /// never silently busy-spins 100% of a CPU core on short intervals (e.g., macOS
    /// at `2.5ms` or `1667us`). Users who want pure-spin can pass an explicit
    /// `--spin-lead` equal to `interval`.
    pub fn resolved(self, interval: Duration) -> (Duration, bool) {
        match self {
            SpinLeadSpec::Adaptive | SpinLeadSpec::Auto => {
                let base_ns = auto_spin_lead().as_nanos().min(u64::MAX as u128) as u64;
                let interval_ns = interval.as_nanos().min(u64::MAX as u128) as u64;
                let (ns, clamped) = core_guardrails::clamp_auto_spin_lead(base_ns, interval_ns);
                (Duration::from_nanos(ns), clamped)
            }
            SpinLeadSpec::Explicit(d) => (d, false),
        }
    }
}

#[derive(Debug, Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawConfig {
    #[serde(default)]
    pub target: RawTarget,
    #[serde(default)]
    pub pacing: RawPacing,
    #[serde(default)]
    pub network: RawNetwork,
    #[serde(default)]
    pub safety: RawSafety,
    #[serde(default)]
    pub telemetry: RawTelemetry,
}

#[derive(Debug, Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawTarget {
    pub address: Option<String>,
    pub bind: Option<String>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawPacing {
    #[serde(default = "default_interval")]
    pub interval: String,
    #[serde(default = "default_payload_bytes")]
    pub payload_bytes: usize,
    #[serde(default = "default_payload_mode")]
    pub payload_mode: PayloadMode,
    #[serde(default = "default_spin_lead")]
    pub spin_lead: String,
    #[serde(default = "default_duration")]
    pub duration: String,
    #[serde(default)]
    pub allow_infinite: bool,
}

impl Default for RawPacing {
    fn default() -> Self {
        Self {
            interval: default_interval(),
            payload_bytes: default_payload_bytes(),
            payload_mode: default_payload_mode(),
            spin_lead: default_spin_lead(),
            duration: default_duration(),
            allow_infinite: false,
        }
    }
}

#[derive(Debug, Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawNetwork {
    #[serde(default)]
    pub dscp: RawDscp,
    pub ttl: Option<u32>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawSafety {
    #[serde(default = "default_min_interval")]
    pub min_interval: String,
    #[serde(default = "default_max_wire_kbps")]
    pub max_wire_kbps: f64,
}

impl Default for RawSafety {
    fn default() -> Self {
        Self {
            min_interval: default_min_interval(),
            max_wire_kbps: default_max_wire_kbps(),
        }
    }
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawTelemetry {
    #[serde(default = "default_report_interval")]
    pub report_interval: String,
    #[serde(default = "default_long_gap_multiplier")]
    pub long_gap_multiplier: f64,
    #[serde(default = "default_max_long_gap_pct")]
    pub max_long_gap_pct: f64,
    pub gap_log_path: Option<PathBuf>,
    pub tx_log_path: Option<PathBuf>,
}

impl Default for RawTelemetry {
    fn default() -> Self {
        Self {
            report_interval: default_report_interval(),
            long_gap_multiplier: default_long_gap_multiplier(),
            max_long_gap_pct: default_max_long_gap_pct(),
            gap_log_path: None,
            tx_log_path: None,
        }
    }
}

fn default_interval() -> String {
    "2.5ms".to_string()
}
fn default_payload_bytes() -> usize {
    41
}
fn default_payload_mode() -> PayloadMode {
    PayloadMode::Stamped
}
fn default_spin_lead() -> String {
    "auto".to_string()
}
fn default_duration() -> String {
    "2h".to_string()
}
fn default_min_interval() -> String {
    "500us".to_string()
}
fn default_max_wire_kbps() -> f64 {
    1000.0
}
fn default_report_interval() -> String {
    "10s".to_string()
}
fn default_long_gap_multiplier() -> f64 {
    2.0
}
fn default_max_long_gap_pct() -> f64 {
    1.0
}

/// CLI overrides that take highest precedence over `sprinkler.toml`.
#[derive(Debug, Clone, Default)]
pub struct ConfigOverrides {
    pub target: Option<String>,
    pub bind: Option<String>,
    pub interval: Option<String>,
    pub payload_bytes: Option<usize>,
    pub payload_mode: Option<PayloadMode>,
    pub spin_lead: Option<String>,
    pub duration: Option<String>,
    pub allow_infinite: bool,
    pub dscp: Option<String>,
    pub ttl: Option<u32>,
    pub report_interval: Option<String>,
    pub long_gap_multiplier: Option<f64>,
    pub max_long_gap_pct: Option<f64>,
    pub gap_log: Option<PathBuf>,
    pub tx_log: Option<PathBuf>,
}

/// Validated, resolved runtime configuration.
#[derive(Debug, Clone)]
pub struct EffectiveConfig {
    pub source_path: Option<PathBuf>,
    pub target_raw: String,
    pub target_addr: SocketAddr,
    pub bind_addr: SocketAddr,
    pub interval: Duration,
    pub payload_bytes: usize,
    pub payload_mode: PayloadMode,
    pub spin_lead_spec: SpinLeadSpec,
    pub spin_lead: Duration,
    pub spin_lead_clamped: bool,
    pub pure_spin: bool,
    pub duration: Option<Duration>,
    pub allow_infinite: bool,
    pub dscp: Dscp,
    pub ttl: Option<u32>,
    pub min_interval: Duration,
    pub max_wire_kbps: f64,
    pub report_interval: Duration,
    pub long_gap_multiplier: f64,
    pub max_long_gap_pct: f64,
    pub gap_log_path: Option<PathBuf>,
    pub tx_log_path: Option<PathBuf>,
    pub wire_bytes: usize,
    pub pps: f64,
    pub wire_kbps: f64,
}

impl EffectiveConfig {
    /// Converts this resolved configuration into a `sprinkler_core::guardrails::RawGuardrails`
    /// template suitable for `sprinkler_core::sweep::validate_sweep_arm`.
    pub fn to_core_raw_guardrails(&self) -> RawGuardrails {
        RawGuardrails {
            min_interval_ns: self.min_interval.as_nanos().min(u64::MAX as u128) as u64,
            interval_ns: self.interval.as_nanos().min(u64::MAX as u128) as u64,
            payload_bytes: self.payload_bytes,
            payload_mode: match self.payload_mode {
                PayloadMode::Stamped => PayloadModeCore::Stamped,
                PayloadMode::Zero => PayloadModeCore::Zero,
            },
            is_ipv6: self.target_addr.is_ipv6(),
            spin_lead: match self.spin_lead_spec {
                SpinLeadSpec::Adaptive | SpinLeadSpec::Auto => SpinLeadModeCore::Auto {
                    platform_default_ns: auto_spin_lead().as_nanos().min(u64::MAX as u128) as u64,
                },
                SpinLeadSpec::Explicit(d) => SpinLeadModeCore::Explicit {
                    ns: d.as_nanos().min(u64::MAX as u128) as u64,
                },
            },
            duration_ns: self
                .duration
                .map(|d| d.as_nanos().min(u64::MAX as u128) as u64),
            allow_infinite: self.allow_infinite,
            dscp_codepoint: self.dscp.codepoint(),
            ttl: self.ttl,
        }
    }

    /// Human-readable summary used by `check` and `run --dry-run`.
    pub fn format_summary(&self) -> String {
        let src = self
            .source_path
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "<built-in defaults>".to_string());
        let dur = self
            .duration
            .map(format_duration)
            .unwrap_or_else(|| "infinite".to_string());
        let spin_mode = match self.spin_lead_spec {
            SpinLeadSpec::Adaptive => "adaptive".into(),
            SpinLeadSpec::Auto if self.spin_lead_clamped => {
                format!("{} (auto, clamped to 50%)", format_duration(self.spin_lead))
            }
            SpinLeadSpec::Auto => format!("{} (auto)", format_duration(self.spin_lead)),
            SpinLeadSpec::Explicit(_) if self.pure_spin => {
                format!(
                    "{} (pure-spin: 1 CPU core)",
                    format_duration(self.spin_lead)
                )
            }
            SpinLeadSpec::Explicit(_) => format_duration(self.spin_lead),
        };
        let ttl_str = self
            .ttl
            .map(|t| t.to_string())
            .unwrap_or_else(|| "os-default".to_string());
        let gap_log = self
            .gap_log_path
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "disabled".to_string());
        let tx_log = self
            .tx_log_path
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "disabled".to_string());
        let family = if self.target_addr.is_ipv6() {
            "IPv6"
        } else {
            "IPv4"
        };

        format!(
            "config:          {src}\n\
             target:          {target_raw} -> {target_addr} ({family})\n\
             bind:            {bind_addr}\n\
             interval:        {interval} ({pps:.2} pps)\n\
             payload:         {payload_bytes} B ({mode}) -> {wire_bytes} B wire ({wire_kbps:.2} kbps)\n\
             spin_lead:       {spin_mode}\n\
             duration:        {dur}\n\
             dscp:            {dscp}\n\
             ttl:             {ttl_str}\n\
             safety:          min_interval={min_interval}, max_wire_kbps={max_wire_kbps:.1}\n\
             telemetry:       report_interval={report_interval}, long_gap_multiplier={lgm}x, max_long_gap_pct={mlgp}%, gap_log={gap_log}, tx_log={tx_log}",
            target_raw = self.target_raw,
            target_addr = self.target_addr,
            bind_addr = self.bind_addr,
            interval = format_duration(self.interval),
            pps = self.pps,
            payload_bytes = self.payload_bytes,
            mode = self.payload_mode,
            wire_bytes = self.wire_bytes,
            wire_kbps = self.wire_kbps,
            dscp = self.dscp,
            min_interval = format_duration(self.min_interval),
            max_wire_kbps = self.max_wire_kbps,
            report_interval = format_duration(self.report_interval),
            lgm = self.long_gap_multiplier,
            mlgp = self.max_long_gap_pct,
        )
    }

    /// Structured JSON summary for `sprinkler check --json` and `sprinkler run --dry-run --json`.
    pub fn to_json_summary(&self) -> EffectiveConfigSummary {
        EffectiveConfigSummary {
            source_path: self.source_path.as_ref().map(|p| p.display().to_string()),
            target_raw: self.target_raw.clone(),
            target_addr: self.target_addr,
            bind_addr: self.bind_addr,
            is_ipv6: self.target_addr.is_ipv6(),
            interval_us: self.interval.as_nanos() as f64 / 1000.0,
            pps: self.pps,
            payload_bytes: self.payload_bytes,
            payload_mode: self.payload_mode,
            wire_bytes: self.wire_bytes,
            wire_kbps: self.wire_kbps,
            spin_lead_us: self.spin_lead.as_nanos() as f64 / 1000.0,
            adaptive: self.spin_lead_spec == SpinLeadSpec::Adaptive,
            spin_lead_auto: matches!(self.spin_lead_spec, SpinLeadSpec::Auto),
            spin_lead_clamped: self.spin_lead_clamped,
            pure_spin: self.pure_spin,
            duration_secs: self.duration.map(|d| d.as_secs_f64()),
            allow_infinite: self.allow_infinite,
            dscp_label: self.dscp.label(),
            dscp_codepoint: self.dscp.codepoint(),
            dscp_tos_hex: self.dscp.tos_hex(),
            ttl: self.ttl,
            min_interval_us: self.min_interval.as_nanos() as f64 / 1000.0,
            max_wire_kbps: self.max_wire_kbps,
            report_interval_secs: self.report_interval.as_secs_f64(),
            long_gap_multiplier: self.long_gap_multiplier,
            max_long_gap_pct: self.max_long_gap_pct,
            gap_log_path: self.gap_log_path.as_ref().map(|p| p.display().to_string()),
            tx_log_path: self.tx_log_path.as_ref().map(|p| p.display().to_string()),
        }
    }
}

/// Serializable resolved configuration snapshot emitted by `--json` on `check` and `--dry-run`.
#[derive(Debug, Clone, Serialize)]
pub struct EffectiveConfigSummary {
    pub source_path: Option<String>,
    pub target_raw: String,
    pub target_addr: SocketAddr,
    pub bind_addr: SocketAddr,
    pub is_ipv6: bool,
    pub interval_us: f64,
    pub pps: f64,
    pub payload_bytes: usize,
    pub payload_mode: PayloadMode,
    pub wire_bytes: usize,
    pub wire_kbps: f64,
    pub spin_lead_us: f64,
    pub spin_lead_auto: bool,
    pub adaptive: bool,
    pub spin_lead_clamped: bool,
    pub pure_spin: bool,
    pub duration_secs: Option<f64>,
    pub allow_infinite: bool,
    pub dscp_label: String,
    pub dscp_codepoint: u8,
    pub dscp_tos_hex: String,
    pub ttl: Option<u32>,
    pub min_interval_us: f64,
    pub max_wire_kbps: f64,
    pub report_interval_secs: f64,
    pub long_gap_multiplier: f64,
    pub max_long_gap_pct: f64,
    pub gap_log_path: Option<String>,
    pub tx_log_path: Option<String>,
}

#[derive(Debug, Clone)]
pub enum ConfigError {
    Io {
        path: PathBuf,
        message: String,
    },
    Parse {
        path: Option<PathBuf>,
        message: String,
    },
    Validation(String),
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConfigError::Io { path, message } => {
                write!(f, "failed to read config {}: {}", path.display(), message)
            }
            ConfigError::Parse {
                path: Some(p),
                message,
            } => {
                write!(f, "failed to parse {}: {}", p.display(), message)
            }
            ConfigError::Parse {
                path: None,
                message,
            } => {
                write!(f, "failed to parse config: {}", message)
            }
            ConfigError::Validation(msg) => write!(f, "config validation error: {}", msg),
        }
    }
}

impl std::error::Error for ConfigError {}

/// Computes IP+UDP wire packet size in bytes via `sprinkler-core`.
/// IPv4 header = 20 B, IPv6 header = 40 B, UDP header = 8 B.
pub fn wire_packet_bytes(payload_bytes: usize, is_ipv6: bool) -> usize {
    core_guardrails::wire_packet_bytes(payload_bytes, is_ipv6)
}

/// Computes IP+UDP wire bitrate in kbps (decimal kilobits per second, 1000 bits/kb).
pub fn compute_wire_kbps(payload_bytes: usize, is_ipv6: bool, interval: Duration) -> f64 {
    let wire_bytes = wire_packet_bytes(payload_bytes, is_ipv6);
    (wire_bytes as f64 * 8.0) / (interval.as_secs_f64() * 1000.0)
}

/// Discovers the config file path according to precedence:
/// 1. Explicit `--config <path>`
/// 2. `./sprinkler.toml`
/// 3. `$XDG_CONFIG_HOME/sprinkler/sprinkler.toml` (or `$HOME/.config/sprinkler/sprinkler.toml`)
pub fn discover_config_path(explicit: Option<&Path>) -> Result<Option<PathBuf>, ConfigError> {
    if let Some(p) = explicit {
        if p.exists() {
            return Ok(Some(p.to_path_buf()));
        }
        return Err(ConfigError::Io {
            path: p.to_path_buf(),
            message: "file not found".to_string(),
        });
    }

    let cwd_path = PathBuf::from("sprinkler.toml");
    if cwd_path.is_file() {
        return Ok(Some(cwd_path));
    }

    if let Some(xdg) = std::env::var_os("XDG_CONFIG_HOME") {
        if !xdg.is_empty() {
            let p = PathBuf::from(xdg).join("sprinkler").join("sprinkler.toml");
            if p.is_file() {
                return Ok(Some(p));
            }
        }
    } else if let Some(home) = std::env::var_os("HOME") {
        let p = PathBuf::from(&home)
            .join(".config")
            .join("sprinkler")
            .join("sprinkler.toml");
        if p.is_file() {
            return Ok(Some(p));
        }
        #[cfg(target_os = "macos")]
        {
            let mac_p = PathBuf::from(home)
                .join("Library")
                .join("Application Support")
                .join("sprinkler")
                .join("sprinkler.toml");
            if mac_p.is_file() {
                return Ok(Some(mac_p));
            }
        }
    }

    Ok(None)
}

/// Loads `RawConfig` from an optional discovered path (or returns built-in defaults if `None`).
pub fn load_raw_config(
    explicit: Option<&Path>,
) -> Result<(RawConfig, Option<PathBuf>), ConfigError> {
    let path = discover_config_path(explicit)?;
    match path {
        Some(p) => {
            let content = std::fs::read_to_string(&p).map_err(|e| ConfigError::Io {
                path: p.clone(),
                message: e.to_string(),
            })?;
            let raw = parse_raw_toml(&content, Some(&p))?;
            Ok((raw, Some(p)))
        }
        None => Ok((RawConfig::default(), None)),
    }
}

pub fn parse_raw_toml(content: &str, path: Option<&Path>) -> Result<RawConfig, ConfigError> {
    toml::from_str(content).map_err(|e| ConfigError::Parse {
        path: path.map(|p| p.to_path_buf()),
        message: e.to_string(),
    })
}

/// Applies CLI overrides, resolves target/bind addresses, and validates all constraints.
pub fn resolve_and_validate(
    mut raw: RawConfig,
    source_path: Option<PathBuf>,
    overrides: &ConfigOverrides,
) -> Result<EffectiveConfig, ConfigError> {
    // 1. Apply CLI overrides (highest priority)
    if let Some(ref target) = overrides.target {
        raw.target.address = Some(target.clone());
    }
    if let Some(ref bind) = overrides.bind {
        raw.target.bind = Some(bind.clone());
    }
    if let Some(ref interval) = overrides.interval {
        raw.pacing.interval = interval.clone();
    }
    if let Some(payload_bytes) = overrides.payload_bytes {
        raw.pacing.payload_bytes = payload_bytes;
    }
    if let Some(payload_mode) = overrides.payload_mode {
        raw.pacing.payload_mode = payload_mode;
    }
    if let Some(ref spin_lead) = overrides.spin_lead {
        raw.pacing.spin_lead = spin_lead.clone();
    }
    if let Some(ref duration) = overrides.duration {
        raw.pacing.duration = duration.clone();
    }
    if overrides.allow_infinite {
        raw.pacing.allow_infinite = true;
    }
    if let Some(ref dscp) = overrides.dscp {
        raw.network.dscp = RawDscp::Name(dscp.clone());
    }
    if let Some(ttl) = overrides.ttl {
        raw.network.ttl = Some(ttl);
    }
    if let Some(ref report_interval) = overrides.report_interval {
        raw.telemetry.report_interval = report_interval.clone();
    }
    if let Some(lgm) = overrides.long_gap_multiplier {
        raw.telemetry.long_gap_multiplier = lgm;
    }
    if let Some(mlgp) = overrides.max_long_gap_pct {
        raw.telemetry.max_long_gap_pct = mlgp;
    }
    if let Some(ref gap_log) = overrides.gap_log {
        raw.telemetry.gap_log_path = Some(gap_log.clone());
    }
    if let Some(ref tx_log) = overrides.tx_log {
        raw.telemetry.tx_log_path = Some(tx_log.clone());
    }

    // 2. Parse & validate target address
    let target_raw = raw.target.address.ok_or_else(|| {
        ConfigError::Validation(
            "[target].address is required (set it in sprinkler.toml or pass --target)".to_string(),
        )
    })?;

    let target_addr = resolve_socket_addr(&target_raw).map_err(|e| {
        ConfigError::Validation(format!(
            "cannot resolve [target].address {:?}: {}",
            target_raw, e
        ))
    })?;

    let bind_addr = match raw.target.bind {
        Some(ref b) => b.parse::<SocketAddr>().map_err(|e| {
            ConfigError::Validation(format!("invalid [target].bind {:?}: {}", b, e))
        })?,
        None => {
            if target_addr.is_ipv6() {
                SocketAddr::new(IpAddr::V6(Ipv6Addr::UNSPECIFIED), 0)
            } else {
                SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), 0)
            }
        }
    };

    if bind_addr.is_ipv6() != target_addr.is_ipv6() {
        return Err(ConfigError::Validation(format!(
            "[target].bind ({}) and [target].address ({}) must use the same IP version",
            bind_addr, target_addr
        )));
    }

    // 3. Parse & validate safety + pacing intervals
    let min_interval = parse_duration(&raw.safety.min_interval)
        .map_err(|e| ConfigError::Validation(format!("invalid [safety].min_interval: {}", e)))?;
    if min_interval < HARD_MIN_INTERVAL {
        return Err(ConfigError::Validation(format!(
            "[safety].min_interval ({}) must be >= {}",
            format_duration(min_interval),
            format_duration(HARD_MIN_INTERVAL)
        )));
    }

    let interval = parse_duration(&raw.pacing.interval)
        .map_err(|e| ConfigError::Validation(format!("invalid [pacing].interval: {}", e)))?;
    if interval.is_zero() || interval < min_interval {
        return Err(ConfigError::Validation(format!(
            "[pacing].interval ({}) must be >= [safety].min_interval ({})",
            format_duration(interval),
            format_duration(min_interval)
        )));
    }

    if !raw.safety.max_wire_kbps.is_finite() || raw.safety.max_wire_kbps <= 0.0 {
        return Err(ConfigError::Validation(
            "[safety].max_wire_kbps must be finite and > 0".to_string(),
        ));
    }

    // 4. Validate payload_bytes and payload_mode
    let payload_bytes = raw.pacing.payload_bytes;
    if payload_bytes == 0 || payload_bytes > MAX_PAYLOAD_BYTES {
        return Err(ConfigError::Validation(format!(
            "[pacing].payload_bytes ({}) must be in 1..={}",
            payload_bytes, MAX_PAYLOAD_BYTES
        )));
    }
    if raw.pacing.payload_mode == PayloadMode::Stamped && payload_bytes < HEADER_LEN {
        return Err(ConfigError::Validation(format!(
            "[pacing].payload_bytes ({}) must be >= {} when payload_mode = \"stamped\"",
            payload_bytes, HEADER_LEN
        )));
    }

    // 5. Compute wire bitrate & enforce safety ceiling
    let is_ipv6 = target_addr.is_ipv6();
    let wire_bytes = wire_packet_bytes(payload_bytes, is_ipv6);
    let wire_kbps = compute_wire_kbps(payload_bytes, is_ipv6, interval);
    let pps = 1.0 / interval.as_secs_f64();

    if wire_kbps > raw.safety.max_wire_kbps {
        return Err(ConfigError::Validation(format!(
            "computed wire bitrate {:.2} kbps ({} B wire @ {:.2} pps) exceeds [safety].max_wire_kbps ({:.2} kbps)",
            wire_kbps, wire_bytes, pps, raw.safety.max_wire_kbps
        )));
    }

    // 6. Validate spin_lead
    let spin_lead_spec =
        SpinLeadSpec::parse_str(&raw.pacing.spin_lead).map_err(ConfigError::Validation)?;
    if let SpinLeadSpec::Explicit(explicit_lead) = spin_lead_spec
        && explicit_lead > interval
    {
        return Err(ConfigError::Validation(format!(
            "explicit [pacing].spin_lead ({}) must be <= [pacing].interval ({})",
            format_duration(explicit_lead),
            format_duration(interval)
        )));
    }
    let (spin_lead, spin_lead_clamped) = spin_lead_spec.resolved(interval);
    let pure_spin = spin_lead >= interval;

    // 7. Validate duration & allow_infinite
    let duration_trimmed = raw.pacing.duration.trim();
    let duration = if duration_trimmed.eq_ignore_ascii_case("none") {
        if !raw.pacing.allow_infinite {
            return Err(ConfigError::Validation(
                "[pacing].duration = \"none\" requires [pacing].allow_infinite = true".to_string(),
            ));
        }
        None
    } else {
        let d = parse_duration(duration_trimmed)
            .map_err(|e| ConfigError::Validation(format!("invalid [pacing].duration: {}", e)))?;
        if d.is_zero() {
            return Err(ConfigError::Validation(
                "[pacing].duration must be > 0 (or \"none\" with allow_infinite = true)"
                    .to_string(),
            ));
        }
        Some(d)
    };

    // 8. Validate network DSCP & TTL
    let dscp = raw
        .network
        .dscp
        .resolve()
        .map_err(ConfigError::Validation)?;

    if let Some(ttl) = raw.network.ttl
        && (!(MIN_TTL..=255).contains(&ttl))
    {
        return Err(ConfigError::Validation(format!(
            "[network].ttl ({}) must be in {}..=255",
            ttl, MIN_TTL
        )));
    }

    // Cross-check all core safety invariants through the Aeneas-verified validator.
    let core_raw = RawGuardrails {
        min_interval_ns: min_interval.as_nanos().min(u64::MAX as u128) as u64,
        interval_ns: interval.as_nanos().min(u64::MAX as u128) as u64,
        payload_bytes,
        payload_mode: match raw.pacing.payload_mode {
            PayloadMode::Stamped => PayloadModeCore::Stamped,
            PayloadMode::Zero => PayloadModeCore::Zero,
        },
        is_ipv6,
        spin_lead: match spin_lead_spec {
            SpinLeadSpec::Adaptive | SpinLeadSpec::Auto => SpinLeadModeCore::Auto {
                platform_default_ns: auto_spin_lead().as_nanos().min(u64::MAX as u128) as u64,
            },
            SpinLeadSpec::Explicit(d) => SpinLeadModeCore::Explicit {
                ns: d.as_nanos().min(u64::MAX as u128) as u64,
            },
        },
        duration_ns: duration.map(|d| d.as_nanos().min(u64::MAX as u128) as u64),
        allow_infinite: raw.pacing.allow_infinite,
        dscp_codepoint: dscp.codepoint(),
        ttl: raw.network.ttl,
    };
    let core_valid = core_guardrails::validate_guardrails(core_raw).map_err(|err| {
        let msg = match err {
            GuardrailError::MinIntervalBelowHardFloor => "min_interval below hard floor",
            GuardrailError::IntervalBelowMinInterval => "interval below min_interval",
            GuardrailError::PayloadBytesOutOfRange => "payload_bytes out of range",
            GuardrailError::StampedPayloadTooShort => "stamped payload too short",
            GuardrailError::ExplicitSpinLeadExceedsInterval => {
                "explicit spin_lead exceeds interval"
            }
            GuardrailError::InfiniteDurationNotAllowed => "infinite duration not allowed",
            GuardrailError::ZeroDuration => "duration must be > 0",
            GuardrailError::DscpOutOfRange => "dscp out of range",
            GuardrailError::TtlOutOfRange => "ttl out of range",
        };
        ConfigError::Validation(msg.to_string())
    })?;
    debug_assert_eq!(core_valid.wire_bytes, wire_bytes);
    debug_assert_eq!(core_valid.tos_byte, dscp.tos_byte());
    debug_assert_eq!(core_valid.pure_spin, pure_spin);

    // 9. Validate telemetry
    let report_interval = parse_duration(&raw.telemetry.report_interval).map_err(|e| {
        ConfigError::Validation(format!("invalid [telemetry].report_interval: {}", e))
    })?;

    if !raw.telemetry.long_gap_multiplier.is_finite() || raw.telemetry.long_gap_multiplier <= 1.0 {
        return Err(ConfigError::Validation(
            "[telemetry].long_gap_multiplier must be finite and > 1.0".to_string(),
        ));
    }
    if !raw.telemetry.max_long_gap_pct.is_finite()
        || !(0.0..=100.0).contains(&raw.telemetry.max_long_gap_pct)
    {
        return Err(ConfigError::Validation(
            "[telemetry].max_long_gap_pct must be in 0.0..=100.0".to_string(),
        ));
    }

    Ok(EffectiveConfig {
        source_path,
        target_raw,
        target_addr,
        bind_addr,
        interval,
        payload_bytes,
        payload_mode: raw.pacing.payload_mode,
        spin_lead_spec,
        spin_lead,
        spin_lead_clamped,
        pure_spin,
        duration,
        allow_infinite: raw.pacing.allow_infinite,
        dscp,
        ttl: raw.network.ttl,
        min_interval,
        max_wire_kbps: raw.safety.max_wire_kbps,
        report_interval,
        long_gap_multiplier: raw.telemetry.long_gap_multiplier,
        max_long_gap_pct: raw.telemetry.max_long_gap_pct,
        gap_log_path: raw.telemetry.gap_log_path,
        tx_log_path: raw.telemetry.tx_log_path,
        wire_bytes,
        pps,
        wire_kbps,
    })
}

fn resolve_socket_addr(addr: &str) -> Result<SocketAddr, String> {
    if let Ok(sock) = addr.parse::<SocketAddr>() {
        return Ok(sock);
    }
    let mut iter = addr.to_socket_addrs().map_err(|e| e.to_string())?;
    iter.next()
        .ok_or_else(|| "DNS lookup returned no addresses".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn valid_toml() -> &'static str {
        r#"
[target]
address = "127.0.0.1:54321"
bind = "0.0.0.0:0"

[pacing]
interval = "2.5ms"
payload_bytes = 41
payload_mode = "stamped"
spin_lead = "auto"
duration = "2h"
allow_infinite = false

[network]
dscp = "cs1"

[safety]
min_interval = "500us"
max_wire_kbps = 1000.0

[telemetry]
report_interval = "10s"
long_gap_multiplier = 2.0
max_long_gap_pct = 1.0
"#
    }

    #[test]
    fn parses_example_and_defaults() {
        let raw = parse_raw_toml(valid_toml(), None).unwrap();
        let cfg = resolve_and_validate(raw, None, &ConfigOverrides::default()).unwrap();
        assert_eq!(cfg.interval, Duration::from_nanos(2_500_000));
        assert_eq!(cfg.payload_bytes, 41);
        assert_eq!(cfg.wire_bytes, 69); // 41 + 20 + 8
        assert!((cfg.wire_kbps - 220.8).abs() < 0.01);
        assert_eq!(cfg.dscp.codepoint(), 8);
        assert_eq!(cfg.dscp.tos_byte(), 0x20);
        assert_eq!(cfg.dscp.tos_hex(), "0x20");
    }

    #[test]
    fn cli_overrides_take_precedence() {
        let raw = parse_raw_toml(valid_toml(), None).unwrap();
        let overrides = ConfigOverrides {
            target: Some("127.0.0.1:19999".to_string()),
            interval: Some("1667us".to_string()),
            payload_bytes: Some(50),
            duration: Some("5s".to_string()),
            dscp: Some("le".to_string()),
            gap_log: Some(PathBuf::from("gaps.jsonl")),
            tx_log: Some(PathBuf::from("tx.jsonl")),
            ..Default::default()
        };
        let cfg = resolve_and_validate(raw, None, &overrides).unwrap();
        assert_eq!(cfg.target_addr.port(), 19999);
        assert_eq!(cfg.interval, Duration::from_micros(1667));
        assert_eq!(cfg.payload_bytes, 50);
        assert_eq!(cfg.duration, Some(Duration::from_secs(5)));
        assert_eq!(cfg.dscp, Dscp::LE);
        assert_eq!(cfg.dscp.tos_byte(), 0x04);
        assert_eq!(cfg.gap_log_path, Some(PathBuf::from("gaps.jsonl")));
        assert_eq!(cfg.tx_log_path, Some(PathBuf::from("tx.jsonl")));
    }

    #[test]
    fn wire_bitrate_math_ipv4_and_ipv6() {
        // IPv4: 41 + 28 = 69 bytes; 69 * 8 / (0.0025 * 1000) = 220.8 kbps
        assert_eq!(wire_packet_bytes(41, false), 69);
        let v4 = compute_wire_kbps(41, false, Duration::from_nanos(2_500_000));
        assert!((v4 - 220.8).abs() < 1e-6);

        // IPv6: 41 + 48 = 89 bytes; 89 * 8 / (0.0025 * 1000) = 284.8 kbps
        assert_eq!(wire_packet_bytes(41, true), 89);
        let v6 = compute_wire_kbps(41, true, Duration::from_nanos(2_500_000));
        assert!((v6 - 284.8).abs() < 1e-6);

        // IPv6 default bind is [::]:0
        let raw = parse_raw_toml("[target]\naddress = \"[::1]:54321\"\n", None).unwrap();
        let cfg = resolve_and_validate(raw, None, &ConfigOverrides::default()).unwrap();
        assert!(cfg.target_addr.is_ipv6());
        assert_eq!(cfg.bind_addr, "[::]:0".parse::<SocketAddr>().unwrap());
        assert_eq!(cfg.wire_bytes, 89);
    }

    #[test]
    fn rejects_rate_floor_violations() {
        // interval < safety.min_interval
        let raw = parse_raw_toml(valid_toml(), None).unwrap();
        let err = resolve_and_validate(
            raw,
            None,
            &ConfigOverrides {
                interval: Some("400us".to_string()),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(err.to_string().contains("min_interval"));

        // safety.min_interval < 200us
        let toml = r#"
[target]
address = "127.0.0.1:54321"
[safety]
min_interval = "100us"
"#;
        let raw = parse_raw_toml(toml, None).unwrap();
        let err = resolve_and_validate(raw, None, &ConfigOverrides::default()).unwrap_err();
        assert!(err.to_string().contains("200us"));
    }

    #[test]
    fn rejects_bitrate_ceiling_violation() {
        let raw = parse_raw_toml(valid_toml(), None).unwrap();
        // 1000 B + 28 B = 1028 B at 1ms = 8224 kbps > 1000 kbps
        let err = resolve_and_validate(
            raw,
            None,
            &ConfigOverrides {
                interval: Some("1ms".to_string()),
                payload_bytes: Some(1000),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(err.to_string().contains("max_wire_kbps"));
    }

    #[test]
    fn rejects_low_ttl() {
        let toml = r#"
[target]
address = "127.0.0.1:54321"
[network]
ttl = 7
"#;
        let raw = parse_raw_toml(toml, None).unwrap();
        let err = resolve_and_validate(raw, None, &ConfigOverrides::default()).unwrap_err();
        assert!(err.to_string().contains("ttl"));
    }

    #[test]
    fn rejects_short_payload_in_stamped_mode_but_allows_zero_mode() {
        let toml_stamped = r#"
[target]
address = "127.0.0.1:54321"
[pacing]
payload_bytes = 19
payload_mode = "stamped"
"#;
        let raw = parse_raw_toml(toml_stamped, None).unwrap();
        let err = resolve_and_validate(raw, None, &ConfigOverrides::default()).unwrap_err();
        assert!(err.to_string().contains("stamped"));

        let toml_zero = r#"
[target]
address = "127.0.0.1:54321"
[pacing]
payload_bytes = 1
payload_mode = "zero"
"#;
        let raw = parse_raw_toml(toml_zero, None).unwrap();
        let cfg = resolve_and_validate(raw, None, &ConfigOverrides::default()).unwrap();
        assert_eq!(cfg.payload_bytes, 1);
    }

    #[test]
    fn rejects_infinite_without_allow_infinite() {
        let toml = r#"
[target]
address = "127.0.0.1:54321"
[pacing]
duration = "none"
allow_infinite = false
"#;
        let raw = parse_raw_toml(toml, None).unwrap();
        let err = resolve_and_validate(raw, None, &ConfigOverrides::default()).unwrap_err();
        assert!(err.to_string().contains("allow_infinite"));

        let toml_ok = r#"
[target]
address = "127.0.0.1:54321"
[pacing]
duration = "none"
allow_infinite = true
"#;
        let raw = parse_raw_toml(toml_ok, None).unwrap();
        let cfg = resolve_and_validate(raw, None, &ConfigOverrides::default()).unwrap();
        assert_eq!(cfg.duration, None);
    }

    #[test]
    fn rejects_explicit_spin_lead_greater_than_interval() {
        let toml = r#"
[target]
address = "127.0.0.1:54321"
[pacing]
interval = "2ms"
spin_lead = "3ms"
"#;
        let raw = parse_raw_toml(toml, None).unwrap();
        let err = resolve_and_validate(raw, None, &ConfigOverrides::default()).unwrap_err();
        assert!(err.to_string().contains("spin_lead"));
    }

    #[test]
    fn parses_integer_dscp_in_toml() {
        let toml = r#"
[target]
address = "127.0.0.1:54321"
[network]
dscp = 46
"#;
        let raw = parse_raw_toml(toml, None).unwrap();
        let cfg = resolve_and_validate(raw, None, &ConfigOverrides::default()).unwrap();
        assert_eq!(cfg.dscp.codepoint(), 46);
        assert_eq!(cfg.dscp.tos_byte(), 46 << 2);
    }

    #[test]
    fn auto_spin_lead_clamps_to_half_interval() {
        let raw = parse_raw_toml(valid_toml(), None).unwrap();
        let cfg = resolve_and_validate(
            raw,
            None,
            &ConfigOverrides {
                interval: Some("1667us".to_string()),
                ..Default::default()
            },
        )
        .unwrap();
        assert!(cfg.spin_lead <= cfg.interval / 2);
        assert!(!cfg.pure_spin);
        if auto_spin_lead() > cfg.interval / 2 {
            assert!(cfg.spin_lead_clamped);
            assert_eq!(cfg.spin_lead, cfg.interval / 2);
        }
    }

    #[test]
    fn extended_cli_overrides_apply_cleanly() {
        let raw = parse_raw_toml(valid_toml(), None).unwrap();
        let overrides = ConfigOverrides {
            bind: Some("127.0.0.1:0".to_string()),
            payload_mode: Some(PayloadMode::Zero),
            payload_bytes: Some(12),
            spin_lead: Some("500us".to_string()),
            ttl: Some(64),
            duration: Some("none".to_string()),
            allow_infinite: true,
            report_interval: Some("0s".to_string()),
            long_gap_multiplier: Some(1.5),
            max_long_gap_pct: Some(0.5),
            ..Default::default()
        };
        let cfg = resolve_and_validate(raw, None, &overrides).unwrap();
        assert_eq!(cfg.bind_addr, "127.0.0.1:0".parse::<SocketAddr>().unwrap());
        assert_eq!(cfg.payload_mode, PayloadMode::Zero);
        assert_eq!(cfg.payload_bytes, 12);
        assert_eq!(cfg.spin_lead, Duration::from_micros(500));
        assert_eq!(cfg.ttl, Some(64));
        assert_eq!(cfg.duration, None);
        assert!(cfg.allow_infinite);
        assert_eq!(cfg.report_interval, Duration::ZERO);
        assert!((cfg.long_gap_multiplier - 1.5).abs() < 1e-9);
        assert!((cfg.max_long_gap_pct - 0.5).abs() < 1e-9);
    }
}
