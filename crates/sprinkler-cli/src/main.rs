use std::io::{self, IsTerminal, Write};
use std::net::SocketAddr;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;

use clap::{Args, Parser, Subcommand};

use sprinkler::config::{ConfigOverrides, PayloadMode, load_raw_config, resolve_and_validate};
use sprinkler::duration::parse_duration;
use sprinkler::pacer::{LiveStats, run_pacer_with_stats};
use sprinkler::probe::{ProbeOptions, run_probe};
use sprinkler::selftest::run_selftest;
use sprinkler::sink::{
    LiveSinkStats, SinkOptions, bind_sink_socket, run_sink_on_socket_with_stats,
};
use sprinkler::tui::{run_pacer_tui, run_sink_tui};
use sprinkler::ui::{
    format_config_pretty, format_probe_pretty, format_run_summary_pretty, format_selftest_pretty,
    format_sink_summary_pretty,
};

#[derive(Debug, Parser)]
#[command(
    name = "sprinkler",
    version,
    about = "Lightweight, constant-cadence, one-way UDP packet pacer"
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Run the one-way UDP pacer using sprinkler.toml (plus optional CLI overrides).
    Run(RunArgs),
    /// Validate sprinkler.toml, print resolved effective config and exact wire bitrate.
    Check(CheckArgs),
    /// Opt-in pre-flight check for ICMP Port Unreachable or unexpected UDP replies.
    Probe(ProbeArgs),
    /// Run the synchronous UDP test receiver for local or LAN verification.
    Sink(SinkArgs),
    /// One-command, zero-network end-to-end local verification.
    Selftest(SelftestArgs),
}

#[derive(Debug, Args)]
struct ConfigOverrideArgs {
    /// Path to sprinkler.toml
    #[arg(long)]
    config: Option<PathBuf>,
    /// Override [target].address (IP:port or hostname:port)
    #[arg(long)]
    target: Option<String>,
    /// Override [target].bind (local socket address, e.g. 0.0.0.0:0)
    #[arg(long)]
    bind: Option<String>,
    /// Override [pacing].interval (e.g. 2.5ms, 1667us)
    #[arg(long)]
    interval: Option<String>,
    /// Override [pacing].payload_bytes
    #[arg(long)]
    payload_bytes: Option<usize>,
    /// Override [pacing].payload_mode (stamped or zero)
    #[arg(long)]
    payload_mode: Option<String>,
    /// Override [pacing].spin_lead (auto or duration, e.g. 500us, 0s)
    #[arg(long)]
    spin_lead: Option<String>,
    /// Override [pacing].duration (e.g. 30s, 2h, none)
    #[arg(long)]
    duration: Option<String>,
    /// Override [pacing].allow_infinite = true (required with --duration none)
    #[arg(long)]
    allow_infinite: bool,
    /// Override [network].dscp (cs1, le, cs0, or 0..=63)
    #[arg(long)]
    dscp: Option<String>,
    /// Override [network].ttl (8..=255)
    #[arg(long)]
    ttl: Option<u32>,
    /// Override [telemetry].report_interval (e.g. 10s, 0s to disable)
    #[arg(long)]
    report_interval: Option<String>,
    /// Override [telemetry].long_gap_multiplier (> 1.0)
    #[arg(long)]
    long_gap_multiplier: Option<f64>,
    /// Override [telemetry].max_long_gap_pct (0.0..=100.0)
    #[arg(long)]
    max_long_gap_pct: Option<f64>,
    /// Override [telemetry].gap_log_path
    #[arg(long)]
    gap_log: Option<PathBuf>,
    /// Override [telemetry].tx_log_path (per-packet TX send-record JSONL)
    #[arg(long)]
    tx_log: Option<PathBuf>,
}

impl ConfigOverrideArgs {
    fn to_overrides(&self) -> Result<ConfigOverrides, String> {
        let payload_mode = match self.payload_mode {
            Some(ref s) => Some(PayloadMode::parse_str(s)?),
            None => None,
        };
        Ok(ConfigOverrides {
            target: self.target.clone(),
            bind: self.bind.clone(),
            interval: self.interval.clone(),
            payload_bytes: self.payload_bytes,
            payload_mode,
            spin_lead: self.spin_lead.clone(),
            duration: self.duration.clone(),
            allow_infinite: self.allow_infinite,
            dscp: self.dscp.clone(),
            ttl: self.ttl,
            report_interval: self.report_interval.clone(),
            long_gap_multiplier: self.long_gap_multiplier,
            max_long_gap_pct: self.max_long_gap_pct,
            gap_log: self.gap_log.clone(),
            tx_log: self.tx_log.clone(),
        })
    }
}

#[derive(Debug, Args)]
struct RunArgs {
    #[command(flatten)]
    cfg: ConfigOverrideArgs,
    /// Validate config, resolve target, print exact pps/kbps/DSCP/spin_lead, then exit 0
    #[arg(long)]
    dry_run: bool,
    /// Exit non-zero if long_gap_pct > max_long_gap_pct or write_errors > 0
    #[arg(long)]
    strict: bool,
    /// Print final run summary (or dry-run config) as a single JSON object to stdout
    #[arg(long)]
    json: bool,
    /// Disable the interactive ratatui dashboard even when attached to a TTY
    #[arg(long)]
    no_tui: bool,
}

#[derive(Debug, Args)]
struct CheckArgs {
    #[command(flatten)]
    cfg: ConfigOverrideArgs,
    /// Print resolved effective configuration as JSON
    #[arg(long)]
    json: bool,
}

#[derive(Debug, Args)]
struct ProbeArgs {
    /// Path to sprinkler.toml
    #[arg(long)]
    config: Option<PathBuf>,
    /// Override [target].address (IP:port or hostname:port)
    #[arg(long)]
    target: Option<String>,
    /// Override [target].bind (local socket address)
    #[arg(long)]
    bind: Option<String>,
    /// Override [pacing].payload_bytes
    #[arg(long)]
    payload_bytes: Option<usize>,
    /// Override [pacing].payload_mode (stamped or zero)
    #[arg(long)]
    payload_mode: Option<String>,
    /// Override [network].dscp (cs1, le, cs0, or 0..=63)
    #[arg(long)]
    dscp: Option<String>,
    /// Override [network].ttl (8..=255)
    #[arg(long)]
    ttl: Option<u32>,
    /// Number of probe datagrams to send (1..=20)
    #[arg(long, default_value_t = 3)]
    count: u32,
    /// Delay between probe datagrams
    #[arg(long, default_value = "100ms")]
    spacing: String,
    /// Final settle window waiting for delayed ICMP errors or replies
    #[arg(long, default_value = "300ms")]
    wait: String,
    /// Emit structured JSON report to stdout
    #[arg(long)]
    json: bool,
}

#[derive(Debug, Args)]
struct SinkArgs {
    /// Local UDP bind address
    #[arg(long, default_value = "127.0.0.1:54321")]
    bind: SocketAddr,
    /// Optional auto-stop duration (runs until SIGINT/SIGTERM if omitted)
    #[arg(long)]
    duration: Option<String>,
    /// Expected inter-packet interval for rx_long_gap_pct evaluation
    #[arg(long)]
    expect_interval: Option<String>,
    /// Expected UDP payload size in bytes
    #[arg(long)]
    expect_bytes: Option<usize>,
    /// Fail summary if any packet lacks valid SPRK stamped magic
    #[arg(long)]
    expect_stamped: bool,
    /// Long-gap threshold multiplier relative to --expect-interval
    #[arg(long, default_value_t = 2.0)]
    long_gap_multiplier: f64,
    /// Maximum allowed receiver long-gap percentage
    #[arg(long, default_value_t = 1.0)]
    max_long_gap_pct: f64,
    /// Maximum allowed packet loss percentage
    #[arg(long, default_value_t = 0.0)]
    max_loss_pct: f64,
    /// Optional uncapped JSONL event log recording missing_seq, late_recovery, rx_long_gap, rx_burst, and session_reset events with UTC timestamps
    #[arg(long)]
    event_log: Option<PathBuf>,
    /// Reset per-stream sequence tracking when a new sender run begins (for long-lived multi-block sinks)
    #[arg(long)]
    multi_session: bool,
    /// Emit structured summary JSON to stdout
    #[arg(long)]
    json: bool,
    /// Disable the interactive ratatui dashboard even when attached to a TTY
    #[arg(long)]
    no_tui: bool,
}

#[derive(Debug, Args)]
struct SelftestArgs {
    /// Optional path to sprinkler.toml
    #[arg(long)]
    config: Option<PathBuf>,
    /// Selftest run duration
    #[arg(long, default_value = "3s")]
    duration: String,
    /// Override [pacing].interval
    #[arg(long)]
    interval: Option<String>,
    /// Override [pacing].payload_bytes
    #[arg(long)]
    payload_bytes: Option<usize>,
    /// Override [pacing].spin_lead
    #[arg(long)]
    spin_lead: Option<String>,
    /// Override [network].dscp
    #[arg(long)]
    dscp: Option<String>,
    /// Emit structured JSON report to stdout
    #[arg(long)]
    json: bool,
}

fn write_stdout_line(s: &str) {
    let mut out = io::stdout().lock();
    if let Err(e) = writeln!(out, "{s}")
        && e.kind() != io::ErrorKind::BrokenPipe
    {
        eprintln!("error: failed writing to stdout: {e}");
    }
}

fn install_signal_flag() -> Arc<AtomicBool> {
    let shutdown = Arc::new(AtomicBool::new(false));
    let flag = Arc::clone(&shutdown);
    let _ = ctrlc::set_handler(move || {
        flag.store(true, Ordering::Relaxed);
    });
    shutdown
}

fn main() -> ExitCode {
    let cli = Cli::parse();

    match cli.command {
        Command::Check(args) => handle_check(args),
        Command::Run(args) => handle_run(args),
        Command::Probe(args) => handle_probe(args),
        Command::Sink(args) => handle_sink(args),
        Command::Selftest(args) => handle_selftest(args),
    }
}

fn handle_check(args: CheckArgs) -> ExitCode {
    let (raw, src) = match load_raw_config(args.cfg.config.as_deref()) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(2);
        }
    };
    let overrides = match args.cfg.to_overrides() {
        Ok(o) => o,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(2);
        }
    };
    match resolve_and_validate(raw, src, &overrides) {
        Ok(cfg) => {
            if args.json {
                match serde_json::to_string(&cfg.to_json_summary()) {
                    Ok(line) => write_stdout_line(&line),
                    Err(e) => {
                        eprintln!("error: failed to serialize config JSON: {}", e);
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                write_stdout_line(&format_config_pretty(&cfg, "VALID"));
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: {}", e);
            ExitCode::from(2)
        }
    }
}

fn handle_probe(args: ProbeArgs) -> ExitCode {
    if args.count == 0 || args.count > 20 {
        eprintln!("error: --count must be in 1..=20");
        return ExitCode::from(2);
    }
    let spacing = match parse_duration(&args.spacing) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("error: invalid --spacing: {}", e);
            return ExitCode::from(2);
        }
    };
    let wait_after = match parse_duration(&args.wait) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("error: invalid --wait: {}", e);
            return ExitCode::from(2);
        }
    };
    let payload_mode = match args.payload_mode {
        Some(ref s) => match PayloadMode::parse_str(s) {
            Ok(m) => Some(m),
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    let (raw, src) = match load_raw_config(args.config.as_deref()) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(2);
        }
    };
    let overrides = ConfigOverrides {
        target: args.target,
        bind: args.bind,
        payload_bytes: args.payload_bytes,
        payload_mode,
        dscp: args.dscp,
        ttl: args.ttl,
        ..Default::default()
    };
    let cfg = match resolve_and_validate(raw, src, &overrides) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(2);
        }
    };

    let opts = ProbeOptions {
        target: cfg.target_addr,
        bind: cfg.bind_addr,
        payload_bytes: cfg.payload_bytes,
        payload_mode: cfg.payload_mode,
        dscp: cfg.dscp,
        ttl: cfg.ttl,
        count: args.count,
        spacing,
        wait_after,
    };

    match run_probe(&opts) {
        Ok(report) => {
            if args.json {
                match serde_json::to_string(&report) {
                    Ok(line) => write_stdout_line(&line),
                    Err(e) => {
                        eprintln!("error: failed to serialize probe JSON: {}", e);
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                write_stdout_line(&format_probe_pretty(&report));
            }
            if report.passed {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(e) => {
            eprintln!("error: probe failed: {}", e);
            ExitCode::FAILURE
        }
    }
}

fn handle_run(args: RunArgs) -> ExitCode {
    let (raw, src) = match load_raw_config(args.cfg.config.as_deref()) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(2);
        }
    };
    let overrides = match args.cfg.to_overrides() {
        Ok(o) => o,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(2);
        }
    };
    let cfg = match resolve_and_validate(raw, src, &overrides) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(2);
        }
    };

    if args.dry_run {
        if args.json {
            match serde_json::to_string(&cfg.to_json_summary()) {
                Ok(line) => write_stdout_line(&line),
                Err(e) => {
                    eprintln!("error: failed to serialize dry-run JSON: {}", e);
                    return ExitCode::FAILURE;
                }
            }
        } else {
            write_stdout_line(&format_config_pretty(&cfg, "DRY-RUN"));
        }
        return ExitCode::SUCCESS;
    }

    let shutdown = install_signal_flag();
    let use_tui = !args.json && !args.no_tui && std::io::stdout().is_terminal();
    let max_long_gap_pct = cfg.max_long_gap_pct;

    let result = if use_tui {
        let stats = Arc::new(LiveStats::default());
        let done = Arc::new(AtomicBool::new(false));

        let tx_cfg = cfg.clone();
        let tx_shutdown = Arc::clone(&shutdown);
        let tx_stats = Arc::clone(&stats);
        let tx_done = Arc::clone(&done);

        let tx_handle = match thread::Builder::new()
            .name("sprinkler-tx".to_string())
            .spawn(move || {
                let res = run_pacer_with_stats(tx_cfg, tx_shutdown, tx_stats, false);
                tx_done.store(true, Ordering::Relaxed);
                res
            }) {
            Ok(h) => h,
            Err(e) => {
                eprintln!("error: failed to spawn TX thread: {}", e);
                return ExitCode::FAILURE;
            }
        };

        if let Err(e) = run_pacer_tui(&cfg, stats, Arc::clone(&shutdown), done) {
            eprintln!("warning: TUI exited early: {}", e);
        }

        match tx_handle.join() {
            Ok(r) => r,
            Err(_) => {
                eprintln!("error: TX thread panicked");
                return ExitCode::FAILURE;
            }
        }
    } else {
        let stats = Arc::new(LiveStats::default());
        run_pacer_with_stats(cfg, shutdown, stats, true)
    };

    match result {
        Ok(summary) => {
            if args.json {
                match serde_json::to_string(&summary) {
                    Ok(line) => write_stdout_line(&line),
                    Err(e) => {
                        eprintln!("error: failed to serialize summary JSON: {}", e);
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                write_stdout_line(&format_run_summary_pretty(&summary, max_long_gap_pct));
            }

            if args.strict && !summary.strict_passed {
                eprintln!(
                    "strict check failed: long_gap_pct={:.3}%, write_errors={}",
                    summary.long_gap_pct, summary.write_errors
                );
                ExitCode::FAILURE
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(e) => {
            eprintln!("error: pacer failed: {}", e);
            ExitCode::FAILURE
        }
    }
}

fn handle_sink(args: SinkArgs) -> ExitCode {
    if !args.long_gap_multiplier.is_finite() || args.long_gap_multiplier <= 1.0 {
        eprintln!("error: --long-gap-multiplier must be finite and > 1.0");
        return ExitCode::from(2);
    }

    let duration = match args.duration {
        Some(ref s) => match parse_duration(s) {
            Ok(d) if !d.is_zero() => Some(d),
            Ok(_) => {
                eprintln!("error: --duration must be > 0");
                return ExitCode::from(2);
            }
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    let expect_interval = match args.expect_interval {
        Some(ref s) => match parse_duration(s) {
            Ok(d) if !d.is_zero() => Some(d),
            Ok(_) => {
                eprintln!("error: --expect-interval must be > 0");
                return ExitCode::from(2);
            }
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    let opts = SinkOptions {
        bind: args.bind,
        duration,
        expect_interval,
        expect_bytes: args.expect_bytes,
        expect_stamped: args.expect_stamped,
        long_gap_multiplier: args.long_gap_multiplier,
        max_long_gap_pct: args.max_long_gap_pct,
        max_loss_pct: args.max_loss_pct,
        event_log_path: args.event_log,
        multi_session: args.multi_session,
    };

    let (socket, _) = match bind_sink_socket(opts.bind) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: failed to bind sink socket {}: {}", opts.bind, e);
            return ExitCode::FAILURE;
        }
    };

    let shutdown = install_signal_flag();
    let use_tui = !args.json && !args.no_tui && std::io::stdout().is_terminal();

    let result = if use_tui {
        let stats = Arc::new(LiveSinkStats::default());
        let done = Arc::new(AtomicBool::new(false));

        let rx_opts = opts.clone();
        let rx_shutdown = Arc::clone(&shutdown);
        let rx_stats = Arc::clone(&stats);
        let rx_done = Arc::clone(&done);

        let rx_handle = match thread::Builder::new()
            .name("sprinkler-sink".to_string())
            .spawn(move || {
                let res = run_sink_on_socket_with_stats(socket, rx_opts, rx_shutdown, rx_stats);
                rx_done.store(true, Ordering::Relaxed);
                res
            }) {
            Ok(h) => h,
            Err(e) => {
                eprintln!("error: failed to spawn sink thread: {}", e);
                return ExitCode::FAILURE;
            }
        };

        if let Err(e) = run_sink_tui(&opts, stats, Arc::clone(&shutdown), done) {
            eprintln!("warning: TUI exited early: {}", e);
        }

        match rx_handle.join() {
            Ok(r) => r,
            Err(_) => {
                eprintln!("error: sink thread panicked");
                return ExitCode::FAILURE;
            }
        }
    } else {
        let stats = Arc::new(LiveSinkStats::default());
        run_sink_on_socket_with_stats(socket, opts, shutdown, stats)
    };

    match result {
        Ok(summary) => {
            if args.json {
                match serde_json::to_string(&summary) {
                    Ok(line) => write_stdout_line(&line),
                    Err(e) => {
                        eprintln!("error: failed to serialize sink JSON: {}", e);
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                write_stdout_line(&format_sink_summary_pretty(&summary));
            }
            if summary.passed {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(e) => {
            eprintln!("error: sink failed: {}", e);
            ExitCode::FAILURE
        }
    }
}

fn handle_selftest(args: SelftestArgs) -> ExitCode {
    let overrides = ConfigOverrides {
        interval: args.interval,
        payload_bytes: args.payload_bytes,
        spin_lead: args.spin_lead,
        dscp: args.dscp,
        ..Default::default()
    };

    match run_selftest(args.config.as_deref(), &args.duration, &overrides) {
        Ok(report) => {
            if args.json {
                match serde_json::to_string(&report) {
                    Ok(line) => write_stdout_line(&line),
                    Err(e) => {
                        eprintln!("error: failed to serialize selftest JSON: {}", e);
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                write_stdout_line(&format_selftest_pretty(&report));
            }
            if report.passed {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(e) => {
            eprintln!("error: selftest failed: {}", e);
            ExitCode::FAILURE
        }
    }
}
