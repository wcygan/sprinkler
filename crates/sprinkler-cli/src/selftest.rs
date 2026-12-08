use std::io;
use std::net::SocketAddr;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use serde::Serialize;

use crate::config::{
    ConfigError, ConfigOverrides, PayloadMode, load_raw_config, resolve_and_validate,
};
use crate::pacer::{RunSummary, run_pacer};
use crate::sink::{SinkOptions, SinkSummary, bind_sink_socket, run_sink_on_socket};

#[derive(Debug, Clone, Serialize)]
pub struct SelftestReport {
    pub passed: bool,
    pub duration_secs: f64,
    pub wall_elapsed_secs: f64,
    pub shutdown_overshoot_ms: f64,
    pub expected_packets: u64,
    pub dscp_verified: bool,
    pub failures: Vec<String>,
    pub sender: RunSummary,
    pub receiver: SinkSummary,
}

impl SelftestReport {
    pub fn format_human(&self) -> String {
        let status = if self.passed { "PASS" } else { "FAIL" };
        let mut out = format!(
            "selftest [{status}] (duration={:.2}s, wall={:.3}s, overshoot={:.1}ms)\n\
             sender:   sent={} pkts, expected~={}, errors={}, long_gaps={} ({:.3}%), tx_p99={:.0}us, max_gap={:.1}us, tos={} (verified={})\n\
             receiver: recv={} pkts, missing={}, out_of_order={}, size_mismatches={}, invalid_magic={}, rx_long_gaps={} ({:.3}%), rx_p50={:.1}us, rx_p99={:.1}us, rx_p999={:.1}us, rx_max={:.1}us",
            self.duration_secs,
            self.wall_elapsed_secs,
            self.shutdown_overshoot_ms,
            self.sender.packets_sent,
            self.expected_packets,
            self.sender.write_errors,
            self.sender.long_gaps,
            self.sender.long_gap_pct,
            self.sender.tx_gap_p99_us,
            self.sender.max_gap_us,
            self.sender.applied_tos_hex,
            self.dscp_verified,
            self.receiver.received,
            self.receiver.missing,
            self.receiver.out_of_order,
            self.receiver.size_mismatches,
            self.receiver.invalid_magic,
            self.receiver.rx_long_gaps,
            self.receiver.rx_long_gap_pct,
            self.receiver.rx_gap_p50_us,
            self.receiver.rx_gap_p99_us,
            self.receiver.rx_gap_p999_us,
            self.receiver.rx_gap_max_us,
        );
        if !self.failures.is_empty() {
            out.push_str("\nfailures:");
            for f in &self.failures {
                out.push_str(&format!("\n  - {}", f));
            }
        }
        out
    }
}

#[derive(Debug)]
pub enum SelftestError {
    Config(ConfigError),
    Io(io::Error),
}

impl std::fmt::Display for SelftestError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SelftestError::Config(e) => write!(f, "{}", e),
            SelftestError::Io(e) => write!(f, "I/O error: {}", e),
        }
    }
}

impl std::error::Error for SelftestError {}

impl From<ConfigError> for SelftestError {
    fn from(e: ConfigError) -> Self {
        SelftestError::Config(e)
    }
}

impl From<io::Error> for SelftestError {
    fn from(e: io::Error) -> Self {
        SelftestError::Io(e)
    }
}

/// Runs the one-command zero-network end-to-end local verification on dedicated OS threads.
pub fn run_selftest(
    config_path: Option<&Path>,
    duration_str: &str,
    extra_overrides: &ConfigOverrides,
) -> Result<SelftestReport, SelftestError> {
    let (mut raw, src_path) = load_raw_config(config_path)?;
    raw.pacing.payload_mode = PayloadMode::Stamped;

    let loopback_bind: SocketAddr = "127.0.0.1:0".parse().unwrap();
    let (sink_socket, sink_addr) = bind_sink_socket(loopback_bind)?;

    let mut overrides = extra_overrides.clone();
    overrides.target = Some(sink_addr.to_string());
    overrides.bind = Some("127.0.0.1:0".to_string());
    overrides.duration = Some(duration_str.to_string());

    let cfg = resolve_and_validate(raw, src_path, &overrides)?;
    let duration = cfg.duration.expect("selftest always uses finite duration");

    let sink_opts = SinkOptions {
        bind: sink_addr,
        duration: None,
        expect_interval: Some(cfg.interval),
        expect_bytes: Some(cfg.payload_bytes),
        expect_stamped: true,
        long_gap_multiplier: cfg.long_gap_multiplier,
        max_long_gap_pct: cfg.max_long_gap_pct,
        max_loss_pct: 0.0,
        event_log_path: None,
        multi_session: false,
    };

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_thread = Arc::clone(&sink_stop);
    let sink_handle = thread::Builder::new()
        .name("sprinkler-selftest-sink".to_string())
        .spawn(move || run_sink_on_socket(sink_socket, sink_opts, sink_stop_thread))?;

    let pacer_stop = Arc::new(AtomicBool::new(false));
    let t0 = Instant::now();
    let sender_summary = run_pacer(cfg.clone(), pacer_stop, false)?;
    let pacer_wall = t0.elapsed();

    thread::sleep(Duration::from_millis(50));
    sink_stop.store(true, Ordering::Relaxed);

    let receiver_summary = sink_handle
        .join()
        .map_err(|_| io::Error::other("sink thread panicked"))??;

    let expected_packets = (duration.as_secs_f64() / cfg.interval.as_secs_f64()).round() as u64;
    let min_expected = ((expected_packets as f64) * 0.90).floor().max(1.0) as u64;
    let max_expected = ((expected_packets as f64) * 1.10).ceil() as u64 + 2;

    let overshoot_ms = if pacer_wall > duration {
        (pacer_wall - duration).as_secs_f64() * 1000.0
    } else {
        0.0
    };

    let dscp_verified = sender_summary.applied_tos_hex == sender_summary.dscp_hex;

    let mut failures = Vec::new();

    if receiver_summary.received == 0 {
        failures.push("receiver got 0 packets".to_string());
    } else if receiver_summary.received < min_expected || receiver_summary.received > max_expected {
        failures.push(format!(
            "received {} packets outside expected window [{}..={}] (expected ~{})",
            receiver_summary.received, min_expected, max_expected, expected_packets
        ));
    }

    if receiver_summary.missing != 0 {
        failures.push(format!("missing packets: {}", receiver_summary.missing));
    }
    if receiver_summary.out_of_order != 0 {
        failures.push(format!(
            "out-of-order packets: {}",
            receiver_summary.out_of_order
        ));
    }
    if receiver_summary.size_mismatches != 0 {
        failures.push(format!(
            "size mismatches: {}",
            receiver_summary.size_mismatches
        ));
    }
    if receiver_summary.invalid_magic != 0 {
        failures.push(format!(
            "invalid stamped header magic: {}",
            receiver_summary.invalid_magic
        ));
    }
    if sender_summary.write_errors != 0 {
        failures.push(format!("write errors: {}", sender_summary.write_errors));
    }

    if sender_summary.long_gap_pct > cfg.max_long_gap_pct {
        failures.push(format!(
            "sender long_gap_pct {:.3}% > max_long_gap_pct {:.3}%",
            sender_summary.long_gap_pct, cfg.max_long_gap_pct
        ));
    }
    if receiver_summary.rx_long_gap_pct > cfg.max_long_gap_pct {
        failures.push(format!(
            "receiver rx_long_gap_pct {:.3}% > max_long_gap_pct {:.3}%",
            receiver_summary.rx_long_gap_pct, cfg.max_long_gap_pct
        ));
    }

    if !dscp_verified {
        failures.push(format!(
            "DSCP mismatch: requested {}, socket readback {}",
            sender_summary.dscp_hex, sender_summary.applied_tos_hex
        ));
    }

    if overshoot_ms > 200.0 {
        failures.push(format!(
            "shutdown exceeded 200ms tolerance: overshoot={:.1}ms",
            overshoot_ms
        ));
    }

    Ok(SelftestReport {
        passed: failures.is_empty(),
        duration_secs: duration.as_secs_f64(),
        wall_elapsed_secs: pacer_wall.as_secs_f64(),
        shutdown_overshoot_ms: overshoot_ms,
        expected_packets,
        dscp_verified,
        failures,
        sender: sender_summary,
        receiver: receiver_summary,
    })
}
