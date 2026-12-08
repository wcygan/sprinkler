use std::net::SocketAddr;
use std::path::PathBuf;
use std::process::ExitCode;

use clap::{Args, Parser, Subcommand};
use tokio::sync::watch;

use sprinkler::config::{ConfigOverrides, load_raw_config, resolve_and_validate};
use sprinkler::duration::parse_duration;
use sprinkler::pacer::run_pacer;
use sprinkler::selftest::run_selftest;
use sprinkler::sink::{SinkOptions, run_sink};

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
    /// Run the async Tokio UDP test receiver for local or LAN verification.
    Sink(SinkArgs),
    /// One-command, zero-network end-to-end local verification.
    Selftest(SelftestArgs),
}

#[derive(Debug, Args)]
struct RunArgs {
    /// Path to sprinkler.toml
    #[arg(long)]
    config: Option<PathBuf>,
    /// Override [target].address (IP:port or hostname:port)
    #[arg(long)]
    target: Option<String>,
    /// Override [pacing].interval (e.g. 2.5ms, 1667us)
    #[arg(long)]
    interval: Option<String>,
    /// Override [pacing].payload_bytes
    #[arg(long)]
    payload_bytes: Option<usize>,
    /// Override [pacing].duration (e.g. 30s, 2h, none)
    #[arg(long)]
    duration: Option<String>,
    /// Override [network].dscp (cs1, le, cs0, or 0..=63)
    #[arg(long)]
    dscp: Option<String>,
    /// Override [telemetry].gap_log_path
    #[arg(long)]
    gap_log: Option<PathBuf>,
    /// Validate config, resolve target, print exact pps/kbps/DSCP/spin_lead, then exit 0
    #[arg(long)]
    dry_run: bool,
    /// Exit non-zero if long_gap_pct > max_long_gap_pct or write_errors > 0
    #[arg(long)]
    strict: bool,
    /// Print final run summary as a single JSON object to stdout
    #[arg(long)]
    json: bool,
}

#[derive(Debug, Args)]
struct CheckArgs {
    /// Path to sprinkler.toml
    #[arg(long)]
    config: Option<PathBuf>,
    /// Override [target].address
    #[arg(long)]
    target: Option<String>,
    /// Override [pacing].interval
    #[arg(long)]
    interval: Option<String>,
    /// Override [pacing].payload_bytes
    #[arg(long)]
    payload_bytes: Option<usize>,
    /// Override [pacing].duration
    #[arg(long)]
    duration: Option<String>,
    /// Override [network].dscp
    #[arg(long)]
    dscp: Option<String>,
    /// Override [telemetry].gap_log_path
    #[arg(long)]
    gap_log: Option<PathBuf>,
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
    /// Maximum allowed receiver long-gap percentage
    #[arg(long, default_value_t = 1.0)]
    max_long_gap_pct: f64,
    /// Maximum allowed packet loss percentage
    #[arg(long, default_value_t = 0.0)]
    max_loss_pct: f64,
    /// Emit structured summary JSON to stdout
    #[arg(long)]
    json: bool,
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
    /// Override [network].dscp
    #[arg(long)]
    dscp: Option<String>,
    /// Emit structured JSON report to stdout
    #[arg(long)]
    json: bool,
}

fn spawn_signal_watcher() -> watch::Receiver<bool> {
    let (tx, rx) = watch::channel(false);
    tokio::spawn(async move {
        #[cfg(unix)]
        {
            use tokio::signal::unix::{SignalKind, signal};
            let mut sigterm = signal(SignalKind::terminate()).ok();
            tokio::select! {
                _ = tokio::signal::ctrl_c() => {}
                _ = async {
                    if let Some(ref mut s) = sigterm {
                        s.recv().await;
                    } else {
                        std::future::pending::<()>().await;
                    }
                } => {}
            }
        }
        #[cfg(not(unix))]
        {
            let _ = tokio::signal::ctrl_c().await;
        }
        let _ = tx.send(true);
    });
    rx
}

#[tokio::main]
async fn main() -> ExitCode {
    let cli = Cli::parse();

    match cli.command {
        Command::Check(args) => handle_check(args),
        Command::Run(args) => handle_run(args).await,
        Command::Sink(args) => handle_sink(args).await,
        Command::Selftest(args) => handle_selftest(args).await,
    }
}

fn handle_check(args: CheckArgs) -> ExitCode {
    let (raw, src) = match load_raw_config(args.config.as_deref()) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(2);
        }
    };
    let overrides = ConfigOverrides {
        target: args.target,
        bind: None,
        interval: args.interval,
        payload_bytes: args.payload_bytes,
        duration: args.duration,
        dscp: args.dscp,
        gap_log: args.gap_log,
    };
    match resolve_and_validate(raw, src, &overrides) {
        Ok(cfg) => {
            println!("{}", cfg.format_summary());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: {}", e);
            ExitCode::from(2)
        }
    }
}

async fn handle_run(args: RunArgs) -> ExitCode {
    let (raw, src) = match load_raw_config(args.config.as_deref()) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(2);
        }
    };
    let overrides = ConfigOverrides {
        target: args.target,
        bind: None,
        interval: args.interval,
        payload_bytes: args.payload_bytes,
        duration: args.duration,
        dscp: args.dscp,
        gap_log: args.gap_log,
    };
    let cfg = match resolve_and_validate(raw, src, &overrides) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(2);
        }
    };

    if args.dry_run {
        println!("{}", cfg.format_summary());
        return ExitCode::SUCCESS;
    }

    let shutdown_rx = spawn_signal_watcher();
    match run_pacer(cfg, shutdown_rx, true).await {
        Ok(summary) => {
            if args.json {
                match serde_json::to_string(&summary) {
                    Ok(line) => println!("{}", line),
                    Err(e) => {
                        eprintln!("error: failed to serialize summary JSON: {}", e);
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                println!("{}", summary.format_human());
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

async fn handle_sink(args: SinkArgs) -> ExitCode {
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
        long_gap_multiplier: 2.0,
        max_long_gap_pct: args.max_long_gap_pct,
        max_loss_pct: args.max_loss_pct,
    };

    let shutdown_rx = spawn_signal_watcher();
    match run_sink(opts, shutdown_rx).await {
        Ok(summary) => {
            if args.json {
                match serde_json::to_string(&summary) {
                    Ok(line) => println!("{}", line),
                    Err(e) => {
                        eprintln!("error: failed to serialize sink JSON: {}", e);
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                println!("{}", summary.format_human());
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

async fn handle_selftest(args: SelftestArgs) -> ExitCode {
    let overrides = ConfigOverrides {
        interval: args.interval,
        payload_bytes: args.payload_bytes,
        dscp: args.dscp,
        ..Default::default()
    };

    match run_selftest(args.config.as_deref(), &args.duration, &overrides).await {
        Ok(report) => {
            if args.json {
                match serde_json::to_string(&report) {
                    Ok(line) => println!("{}", line),
                    Err(e) => {
                        eprintln!("error: failed to serialize selftest JSON: {}", e);
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                println!("{}", report.format_human());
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
