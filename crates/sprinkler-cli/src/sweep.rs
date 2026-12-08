use std::fmt;
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};
use sprinkler_core::guardrails::GuardrailError;
use sprinkler_core::sweep::{
    SweepArmParams, arm_for_block, latin_square_arm, pacing_gate_passed, validate_sweep_arm,
};

use crate::config::{
    ConfigError, ConfigOverrides, Dscp, EffectiveConfig, RawConfig, resolve_and_validate,
};
use crate::duration::{format_duration, parse_duration};
use crate::pacer::run_pacer;
use crate::time::{format_utc_rfc3339, unix_now_ns};

/// Built-in controlled sweep experiment templates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SweepMode {
    /// Fixed payload & DSCP, sweeping across multiple inter-packet intervals.
    Spacing,
    /// Fixed interval & DSCP, sweeping across multiple payload sizes.
    Payload,
    /// Fixed interval & payload, counterbalanced `CS0` vs `CS1` DSCP comparison.
    Dscp,
}

impl SweepMode {
    pub fn parse_str(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "spacing" => Ok(SweepMode::Spacing),
            "payload" => Ok(SweepMode::Payload),
            "dscp" => Ok(SweepMode::Dscp),
            other => Err(format!(
                "invalid sweep mode {:?} (expected \"spacing\", \"payload\", or \"dscp\")",
                other
            )),
        }
    }
}

impl fmt::Display for SweepMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SweepMode::Spacing => write!(f, "spacing"),
            SweepMode::Payload => write!(f, "payload"),
            SweepMode::Dscp => write!(f, "dscp"),
        }
    }
}

/// Specification of a validated arm in a sweep plan.
#[derive(Debug, Clone)]
pub struct ValidatedArm {
    pub arm_idx: usize,
    pub label: String,
    pub config: EffectiveConfig,
}

/// One scheduled block in a sweep plan.
#[derive(Debug, Clone, Serialize)]
pub struct PlannedBlock {
    pub block_idx: usize,
    pub pair_idx: usize,
    pub slot: usize,
    pub arm_idx: usize,
    pub arm_label: String,
    pub interval_us: f64,
    pub payload_bytes: usize,
    pub wire_bytes: usize,
    pub wire_kbps: f64,
    pub dscp_label: String,
    pub dscp_codepoint: u8,
}

/// Complete, pre-validated sweep execution plan (zero sockets opened yet).
#[derive(Debug, Clone)]
pub struct SweepPlan {
    pub mode: SweepMode,
    pub pairs: usize,
    pub block_duration: Duration,
    pub gap_between_blocks: Duration,
    pub max_long_gap_pct: f64,
    pub max_long_gap_bps: u64,
    pub out_dir: PathBuf,
    pub arms: Vec<ValidatedArm>,
    pub schedule: Vec<PlannedBlock>,
}

/// High-level inputs for building a `SweepPlan`.
#[derive(Debug, Clone)]
pub struct SweepOptions {
    pub mode: SweepMode,
    pub intervals: Vec<String>,
    pub payloads: Vec<usize>,
    pub pairs: usize,
    pub block_duration: Duration,
    pub gap_between_blocks: Duration,
    pub max_long_gap_pct: Option<f64>,
    pub out_dir: PathBuf,
    pub base_overrides: ConfigOverrides,
}

/// One line in `<out_dir>/manifest.jsonl`, emitted immediately after each block finishes.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SweepBlockRecord {
    pub block_idx: usize,
    pub pair_idx: usize,
    pub slot: usize,
    pub arm_idx: usize,
    pub arm_label: String,
    pub mode: SweepMode,
    pub started_at_utc: String,
    pub started_at_unix_ns: u64,
    pub ended_at_utc: String,
    pub ended_at_unix_ns: u64,
    pub target: SocketAddr,
    pub interval_us: f64,
    pub payload_bytes: usize,
    pub wire_bytes: usize,
    pub wire_kbps: f64,
    pub dscp_label: String,
    pub dscp_codepoint: u8,
    pub applied_tos_hex: String,
    pub sent: u64,
    pub write_errors: u64,
    pub slipped_slots: u64,
    pub long_gaps: u64,
    pub long_gap_pct: f64,
    pub tx_gap_p50_us: f64,
    pub tx_gap_p99_us: f64,
    pub tx_gap_p999_us: f64,
    pub max_gap_us: f64,
    pub max_long_gap_bps: u64,
    pub gate_passed: bool,
    pub gap_log_path: String,
}

/// Aggregate summary returned when a sweep completes or is interrupted via Ctrl-C.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SweepSummary {
    pub mode: SweepMode,
    pub started_at_utc: String,
    pub ended_at_utc: String,
    pub out_dir: String,
    pub manifest_path: String,
    pub pairs: usize,
    pub arms_count: usize,
    pub planned_blocks: usize,
    pub completed_blocks: usize,
    pub passed_blocks: usize,
    pub failed_blocks: usize,
    pub all_gates_passed: bool,
    pub aborted: bool,
    pub blocks: Vec<SweepBlockRecord>,
}

/// Dry-run JSON snapshot of a validated sweep plan.
#[derive(Debug, Clone, Serialize)]
pub struct SweepDryRunSummary {
    pub mode: SweepMode,
    pub pairs: usize,
    pub block_duration_secs: f64,
    pub gap_between_blocks_secs: f64,
    pub max_long_gap_pct: f64,
    pub max_long_gap_bps: u64,
    pub out_dir: String,
    pub arms_count: usize,
    pub planned_blocks: usize,
    pub schedule: Vec<PlannedBlock>,
}

impl SweepPlan {
    pub fn to_dry_run_summary(&self) -> SweepDryRunSummary {
        SweepDryRunSummary {
            mode: self.mode,
            pairs: self.pairs,
            block_duration_secs: self.block_duration.as_secs_f64(),
            gap_between_blocks_secs: self.gap_between_blocks.as_secs_f64(),
            max_long_gap_pct: self.max_long_gap_pct,
            max_long_gap_bps: self.max_long_gap_bps,
            out_dir: self.out_dir.display().to_string(),
            arms_count: self.arms.len(),
            planned_blocks: self.schedule.len(),
            schedule: self.schedule.clone(),
        }
    }

    pub fn format_dry_run_human(&self) -> String {
        let mut out = format!(
            "sweep plan (DRY-RUN): mode={}, pairs={}, arms={}, blocks={}, block_duration={}, gap={}, max_long_gap_pct={:.2}% ({} bps), out_dir={}\n",
            self.mode,
            self.pairs,
            self.arms.len(),
            self.schedule.len(),
            format_duration(self.block_duration),
            format_duration(self.gap_between_blocks),
            self.max_long_gap_pct,
            self.max_long_gap_bps,
            self.out_dir.display(),
        );
        for b in &self.schedule {
            out.push_str(&format!(
                "  block {:03} (pair {}, slot {}): arm={} [{}] interval={:.1}us payload={}B wire={:.1}kbps dscp={}\n",
                b.block_idx,
                b.pair_idx,
                b.slot,
                b.arm_idx,
                b.arm_label,
                b.interval_us,
                b.payload_bytes,
                b.wire_kbps,
                b.dscp_label
            ));
        }
        out.trim_end().to_string()
    }
}

impl SweepSummary {
    pub fn format_human(&self) -> String {
        let status = if self.aborted {
            "ABORTED"
        } else if self.all_gates_passed {
            "PASS"
        } else {
            "FAIL"
        };
        format!(
            "sweep summary [{}]: mode={}, completed={}/{} blocks, passed={}, failed={}, manifest={}",
            status,
            self.mode,
            self.completed_blocks,
            self.planned_blocks,
            self.passed_blocks,
            self.failed_blocks,
            self.manifest_path,
        )
    }
}

/// Converts a percentage (`0.0..=100.0`) to integer basis points (`0..=10_000`).
pub fn pct_to_bps(pct: f64) -> Result<u64, ConfigError> {
    if !pct.is_finite() || !(0.0..=100.0).contains(&pct) {
        return Err(ConfigError::Validation(format!(
            "max_long_gap_pct ({}) must be finite and in 0.0..=100.0",
            pct
        )));
    }
    Ok((pct * 100.0).round() as u64)
}

/// Parses a comma-separated list of duration strings (e.g. `"10ms,5ms,2.5ms,1.667ms"`).
pub fn parse_interval_list(spec: &str) -> Result<Vec<String>, ConfigError> {
    let mut out = Vec::new();
    for raw in spec.split(',') {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        // Validate syntax upfront so error messages are immediate and clear.
        parse_duration(trimmed).map_err(|e| {
            ConfigError::Validation(format!(
                "invalid interval {:?} in --intervals: {}",
                trimmed, e
            ))
        })?;
        out.push(trimmed.to_string());
    }
    if out.len() < 2 {
        return Err(ConfigError::Validation(
            "--intervals must specify at least 2 comma-separated intervals".to_string(),
        ));
    }
    Ok(out)
}

/// Parses a comma-separated list of payload byte counts (e.g. `"41,120,276,512"`).
pub fn parse_payload_list(spec: &str) -> Result<Vec<usize>, ConfigError> {
    let mut out = Vec::new();
    for raw in spec.split(',') {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let n: usize = trimmed.parse().map_err(|_| {
            ConfigError::Validation(format!(
                "invalid payload byte count {:?} in --payloads",
                trimmed
            ))
        })?;
        out.push(n);
    }
    if out.len() < 2 {
        return Err(ConfigError::Validation(
            "--payloads must specify at least 2 comma-separated byte sizes".to_string(),
        ));
    }
    Ok(out)
}

fn format_core_guardrail_error(err: GuardrailError) -> &'static str {
    match err {
        GuardrailError::MinIntervalBelowHardFloor => "min_interval below hard floor",
        GuardrailError::IntervalBelowMinInterval => "interval below min_interval",
        GuardrailError::PayloadBytesOutOfRange => "payload_bytes out of range",
        GuardrailError::StampedPayloadTooShort => "stamped payload too short",
        GuardrailError::ExplicitSpinLeadExceedsInterval => "explicit spin_lead exceeds interval",
        GuardrailError::InfiniteDurationNotAllowed => "infinite duration not allowed",
        GuardrailError::ZeroDuration => "duration must be > 0",
        GuardrailError::DscpOutOfRange => "dscp out of range",
        GuardrailError::TtlOutOfRange => "ttl out of range",
    }
}

fn sanitize_label(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

/// Builds and validates a `SweepPlan`, enforcing EVERY safety guardrail on EVERY arm
/// before any socket is opened or any output file is created.
pub fn build_sweep_plan(
    raw: RawConfig,
    source_path: Option<PathBuf>,
    opts: &SweepOptions,
) -> Result<SweepPlan, ConfigError> {
    if opts.pairs == 0 {
        return Err(ConfigError::Validation("--pairs must be >= 1".to_string()));
    }
    if opts.block_duration.is_zero() {
        return Err(ConfigError::Validation(
            "--block-duration must be > 0".to_string(),
        ));
    }

    let block_dur_str = format_duration(opts.block_duration);

    // Build per-arm overrides for the selected experiment template.
    let arm_specs: Vec<(String, ConfigOverrides)> = match opts.mode {
        SweepMode::Spacing => {
            if opts.intervals.len() < 2 {
                return Err(ConfigError::Validation(
                    "spacing sweep requires at least 2 intervals".to_string(),
                ));
            }
            opts.intervals
                .iter()
                .map(|iv| {
                    let mut ov = opts.base_overrides.clone();
                    ov.interval = Some(iv.clone());
                    ov.duration = Some(block_dur_str.clone());
                    ov.report_interval = Some("0s".to_string());
                    if let Some(pct) = opts.max_long_gap_pct {
                        ov.max_long_gap_pct = Some(pct);
                    }
                    (format!("spacing_{}", sanitize_label(iv)), ov)
                })
                .collect()
        }
        SweepMode::Payload => {
            if opts.payloads.len() < 2 {
                return Err(ConfigError::Validation(
                    "payload sweep requires at least 2 payload sizes".to_string(),
                ));
            }
            opts.payloads
                .iter()
                .map(|&pb| {
                    let mut ov = opts.base_overrides.clone();
                    ov.payload_bytes = Some(pb);
                    ov.duration = Some(block_dur_str.clone());
                    ov.report_interval = Some("0s".to_string());
                    if let Some(pct) = opts.max_long_gap_pct {
                        ov.max_long_gap_pct = Some(pct);
                    }
                    (format!("payload_{pb}B"), ov)
                })
                .collect()
        }
        SweepMode::Dscp => {
            let dscps = [("dscp_cs0", "cs0"), ("dscp_cs1", "cs1")];
            dscps
                .iter()
                .map(|(label, dscp)| {
                    let mut ov = opts.base_overrides.clone();
                    ov.dscp = Some((*dscp).to_string());
                    ov.duration = Some(block_dur_str.clone());
                    ov.report_interval = Some("0s".to_string());
                    if let Some(pct) = opts.max_long_gap_pct {
                        ov.max_long_gap_pct = Some(pct);
                    }
                    ((*label).to_string(), ov)
                })
                .collect()
        }
    };

    // Validate EVERY arm upfront through both `resolve_and_validate` (which enforces
    // max_wire_kbps, target/bind resolution, spin_lead, TTL, DSCP, and core guardrails)
    // and `sprinkler_core::sweep::validate_sweep_arm`.
    let mut arms = Vec::with_capacity(arm_specs.len());
    for (arm_idx, (label, ov)) in arm_specs.into_iter().enumerate() {
        let cfg = resolve_and_validate(raw.clone(), source_path.clone(), &ov).map_err(|e| {
            ConfigError::Validation(format!("sweep arm {} ({}): {}", arm_idx, label, e))
        })?;
        let base_core = cfg.to_core_raw_guardrails();
        let arm_params = SweepArmParams {
            interval_ns: base_core.interval_ns,
            payload_bytes: base_core.payload_bytes,
            dscp_codepoint: base_core.dscp_codepoint,
        };
        validate_sweep_arm(base_core, arm_params).map_err(|err| {
            ConfigError::Validation(format!(
                "sweep arm {} ({}) failed core guardrail check: {}",
                arm_idx,
                label,
                format_core_guardrail_error(err)
            ))
        })?;
        arms.push(ValidatedArm {
            arm_idx,
            label,
            config: cfg,
        });
    }

    let max_long_gap_pct = opts
        .max_long_gap_pct
        .unwrap_or(arms[0].config.max_long_gap_pct);
    let max_long_gap_bps = pct_to_bps(max_long_gap_pct)?;

    // Build deterministic counterbalanced schedule:
    // - 2 arms (including DSCP CS0 vs CS1): `arm_for_block(pair_idx, slot)` (alternating AB / BA).
    // - N arms: `latin_square_arm(num_arms, pair_idx, slot)` (cyclic Latin square).
    let num_arms = arms.len();
    let total_blocks = opts.pairs.checked_mul(num_arms).ok_or_else(|| {
        ConfigError::Validation("total scheduled blocks overflowed usize".to_string())
    })?;
    let mut schedule = Vec::with_capacity(total_blocks);
    let mut block_idx = 0usize;

    for pair_idx in 0..opts.pairs {
        for slot in 0..num_arms {
            let arm_idx = if num_arms == 2 {
                arm_for_block(pair_idx, slot)
            } else {
                latin_square_arm(num_arms, pair_idx, slot)
                    .ok_or_else(|| ConfigError::Validation("sweep has zero arms".to_string()))?
            };
            let arm = &arms[arm_idx];
            schedule.push(PlannedBlock {
                block_idx,
                pair_idx,
                slot,
                arm_idx,
                arm_label: arm.label.clone(),
                interval_us: arm.config.interval.as_nanos() as f64 / 1000.0,
                payload_bytes: arm.config.payload_bytes,
                wire_bytes: arm.config.wire_bytes,
                wire_kbps: arm.config.wire_kbps,
                dscp_label: arm.config.dscp.label(),
                dscp_codepoint: arm.config.dscp.codepoint(),
            });
            block_idx += 1;
        }
    }

    Ok(SweepPlan {
        mode: opts.mode,
        pairs: opts.pairs,
        block_duration: opts.block_duration,
        gap_between_blocks: opts.gap_between_blocks,
        max_long_gap_pct,
        max_long_gap_bps,
        out_dir: opts.out_dir.clone(),
        arms,
        schedule,
    })
}

/// Sleeps for `dur` while polling `shutdown` every 25 ms so Ctrl-C interrupts promptly.
fn interruptible_sleep(dur: Duration, shutdown: &AtomicBool) -> bool {
    if dur.is_zero() {
        return !shutdown.load(Ordering::Relaxed);
    }
    let deadline = Instant::now() + dur;
    while !shutdown.load(Ordering::Relaxed) {
        let now = Instant::now();
        if now >= deadline {
            return true;
        }
        let step = (deadline - now).min(Duration::from_millis(25));
        thread::sleep(step);
    }
    false
}

/// Executes a pre-validated `SweepPlan` synchronously, writing per-block gap logs and
/// flushing each completed block record to `<out_dir>/manifest.jsonl`.
pub fn run_sweep(
    plan: &SweepPlan,
    shutdown: Arc<AtomicBool>,
    verbose_stderr: bool,
) -> io::Result<SweepSummary> {
    fs::create_dir_all(&plan.out_dir)?;
    let manifest_path = plan.out_dir.join("manifest.jsonl");
    let manifest_file = File::create(&manifest_path)?;
    let mut manifest_writer = BufWriter::new(manifest_file);

    let sweep_started_utc = format_utc_rfc3339(unix_now_ns());
    let mut records = Vec::with_capacity(plan.schedule.len());
    let mut passed_blocks = 0usize;
    let mut failed_blocks = 0usize;
    let mut aborted = false;

    for (idx, planned) in plan.schedule.iter().enumerate() {
        if shutdown.load(Ordering::Relaxed) {
            aborted = true;
            break;
        }

        let arm = &plan.arms[planned.arm_idx];
        let gap_log_name = format!(
            "block_{:03}_p{:02}_s{}_{}_gaps.jsonl",
            planned.block_idx, planned.pair_idx, planned.slot, planned.arm_label
        );
        let gap_log_path = plan.out_dir.join(&gap_log_name);

        let mut block_cfg = arm.config.clone();
        block_cfg.gap_log_path = Some(gap_log_path.clone());

        if verbose_stderr {
            eprintln!(
                "[sweep] starting block {}/{} (pair {}, slot {}): {} interval={} payload={}B dscp={}",
                planned.block_idx + 1,
                plan.schedule.len(),
                planned.pair_idx,
                planned.slot,
                planned.arm_label,
                format_duration(block_cfg.interval),
                block_cfg.payload_bytes,
                block_cfg.dscp.label(),
            );
        }

        let summary = run_pacer(block_cfg, Arc::clone(&shutdown), false)?;
        let gate_passed = summary.write_errors == 0
            && pacing_gate_passed(
                summary.long_gaps,
                summary.packets_sent,
                plan.max_long_gap_bps,
            );
        if gate_passed {
            passed_blocks += 1;
        } else {
            failed_blocks += 1;
        }

        let record = SweepBlockRecord {
            block_idx: planned.block_idx,
            pair_idx: planned.pair_idx,
            slot: planned.slot,
            arm_idx: planned.arm_idx,
            arm_label: planned.arm_label.clone(),
            mode: plan.mode,
            started_at_utc: summary.started_at_utc,
            started_at_unix_ns: summary.started_at_unix_ns,
            ended_at_utc: summary.ended_at_utc,
            ended_at_unix_ns: summary.ended_at_unix_ns,
            target: summary.target,
            interval_us: summary.interval_us,
            payload_bytes: summary.payload_bytes,
            wire_bytes: summary.wire_bytes,
            wire_kbps: arm.config.wire_kbps,
            dscp_label: arm.config.dscp.label(),
            dscp_codepoint: arm.config.dscp.codepoint(),
            applied_tos_hex: summary.applied_tos_hex,
            sent: summary.packets_sent,
            write_errors: summary.write_errors,
            slipped_slots: summary.slipped_slots,
            long_gaps: summary.long_gaps,
            long_gap_pct: summary.long_gap_pct,
            tx_gap_p50_us: summary.tx_gap_p50_us,
            tx_gap_p99_us: summary.tx_gap_p99_us,
            tx_gap_p999_us: summary.tx_gap_p999_us,
            max_gap_us: summary.max_gap_us,
            max_long_gap_bps: plan.max_long_gap_bps,
            gate_passed,
            gap_log_path: gap_log_path.display().to_string(),
        };

        let line = serde_json::to_string(&record)
            .map_err(|e| io::Error::other(format!("manifest serialize error: {e}")))?;
        writeln!(manifest_writer, "{line}")?;
        manifest_writer.flush()?;

        if verbose_stderr {
            eprintln!(
                "[sweep] finished block {}: sent={} long_gaps={} ({:.3}%) p99={:.0}us p999={:.0}us gate={}",
                record.block_idx + 1,
                record.sent,
                record.long_gaps,
                record.long_gap_pct,
                record.tx_gap_p99_us,
                record.tx_gap_p999_us,
                if record.gate_passed { "PASS" } else { "FAIL" }
            );
        }

        records.push(record);

        if shutdown.load(Ordering::Relaxed) {
            aborted = true;
            break;
        }

        // Sleep between consecutive blocks (not after the final block).
        if idx + 1 < plan.schedule.len() && !interruptible_sleep(plan.gap_between_blocks, &shutdown)
        {
            aborted = true;
            break;
        }
    }

    manifest_writer.flush()?;
    let sweep_ended_utc = format_utc_rfc3339(unix_now_ns());

    let completed_blocks = records.len();
    let all_gates_passed =
        !aborted && failed_blocks == 0 && completed_blocks == plan.schedule.len();

    Ok(SweepSummary {
        mode: plan.mode,
        started_at_utc: sweep_started_utc,
        ended_at_utc: sweep_ended_utc,
        out_dir: plan.out_dir.display().to_string(),
        manifest_path: manifest_path.display().to_string(),
        pairs: plan.pairs,
        arms_count: plan.arms.len(),
        planned_blocks: plan.schedule.len(),
        completed_blocks,
        passed_blocks,
        failed_blocks,
        all_gates_passed,
        aborted,
        blocks: records,
    })
}

/// Convenience helper for verifying a DSCP codepoint label in tests.
pub fn dscp_codepoint_for_label(label: &str) -> Result<u8, String> {
    Dscp::parse_str(label).map(|d| d.codepoint())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::parse_raw_toml;

    fn sample_raw_config() -> RawConfig {
        parse_raw_toml(
            r#"
[target]
address = "127.0.0.1:54321"
bind = "127.0.0.1:0"

[pacing]
interval = "2.5ms"
payload_bytes = 41
payload_mode = "stamped"
spin_lead = "auto"
duration = "10s"

[network]
dscp = "cs1"

[safety]
min_interval = "500us"
max_wire_kbps = 1000.0
"#,
            None,
        )
        .expect("parse raw config")
    }

    #[test]
    fn dscp_sweep_schedule_alternates_ab_ba() {
        let opts = SweepOptions {
            mode: SweepMode::Dscp,
            intervals: vec![],
            payloads: vec![],
            pairs: 3,
            block_duration: Duration::from_secs(5),
            gap_between_blocks: Duration::from_secs(1),
            max_long_gap_pct: Some(1.0),
            out_dir: PathBuf::from("sweep-out"),
            base_overrides: ConfigOverrides::default(),
        };
        let plan = build_sweep_plan(sample_raw_config(), None, &opts).expect("plan");
        let order: Vec<&str> = plan
            .schedule
            .iter()
            .map(|b| b.dscp_label.as_str())
            .collect();
        assert_eq!(order, vec!["cs0", "cs1", "cs1", "cs0", "cs0", "cs1"]);
    }

    #[test]
    fn spacing_sweep_rejects_arm_violating_min_interval_or_bitrate() {
        // 100us violates hard 200us floor & 500us min_interval.
        let opts = SweepOptions {
            mode: SweepMode::Spacing,
            intervals: vec!["5ms".to_string(), "100us".to_string()],
            payloads: vec![],
            pairs: 1,
            block_duration: Duration::from_secs(1),
            gap_between_blocks: Duration::ZERO,
            max_long_gap_pct: Some(1.0),
            out_dir: PathBuf::from("sweep-out"),
            base_overrides: ConfigOverrides::default(),
        };
        let err = build_sweep_plan(sample_raw_config(), None, &opts).unwrap_err();
        assert!(err.to_string().contains("sweep arm 1"));

        // 512 B @ 1ms => 540 * 8 / 1.0 = 4320 kbps > 1000 kbps ceiling.
        let opts_payload = SweepOptions {
            mode: SweepMode::Payload,
            intervals: vec![],
            payloads: vec![41, 512],
            pairs: 1,
            block_duration: Duration::from_secs(1),
            gap_between_blocks: Duration::ZERO,
            max_long_gap_pct: Some(1.0),
            out_dir: PathBuf::from("sweep-out"),
            base_overrides: ConfigOverrides {
                interval: Some("1ms".to_string()),
                ..Default::default()
            },
        };
        let err = build_sweep_plan(sample_raw_config(), None, &opts_payload).unwrap_err();
        assert!(err.to_string().contains("max_wire_kbps"));
    }

    #[test]
    fn spacing_sweep_four_arm_latin_square() {
        let opts = SweepOptions {
            mode: SweepMode::Spacing,
            intervals: vec![
                "10ms".to_string(),
                "5ms".to_string(),
                "2.5ms".to_string(),
                "1.667ms".to_string(),
            ],
            payloads: vec![],
            pairs: 4,
            block_duration: Duration::from_secs(2),
            gap_between_blocks: Duration::ZERO,
            max_long_gap_pct: Some(1.0),
            out_dir: PathBuf::from("sweep-out"),
            base_overrides: ConfigOverrides::default(),
        };
        let plan = build_sweep_plan(sample_raw_config(), None, &opts).expect("plan");
        let idxs: Vec<usize> = plan.schedule.iter().map(|b| b.arm_idx).collect();
        assert_eq!(idxs, vec![0, 1, 2, 3, 1, 2, 3, 0, 2, 3, 0, 1, 3, 0, 1, 2]);
    }
}
