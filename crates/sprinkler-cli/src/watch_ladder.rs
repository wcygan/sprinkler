//! Strictly passive HTTP reader for Ladder's `/ladder/live` plain-text stream.
//!
//! Connects read-only over TCP/HTTP (default `http://127.0.0.1:7070/ladder/live`),
//! never opens any UDP or ICMP socket, and adds zero WAN traffic. Parses Ladder hold
//! lines (`h <u|d> <start_ms> <length_ms> <peak_us> <servers> <p|f>`), filters them
//! with the Aeneas-verified `sprinkler_core::bimodal` classifier and cooldown logic,
//! and appends JSONL bookmarks to disk with immediate flush + `sync_data`.

use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use serde::Serialize;
use sprinkler_core::bimodal::{
    DEFAULT_HEARTBEAT_INTERVAL_SECS, DEFAULT_MAX_SOURCE_AGE_SECS, DEFAULT_STALE_TIMEOUT_SECS,
    DEFAULT_TYPE_B_THRESHOLD_US, DEFAULT_VOID_LOW_US, HoldClass, PeriodicHeartbeatKind,
    StreamHealth, WatcherCoverageCore, classify_hold_us, compute_observation_lag_ns,
    should_bookmark,
};

use crate::time::{format_utc_rfc3339, unix_now_ns};

/// Default local Ladder live-stream URL (loopback only).
pub const DEFAULT_LADDER_URL: &str = "http://127.0.0.1:7070/ladder/live";

/// Default minimum hold peak (ms) to bookmark (`250 ms` = upper edge of Type A).
pub const DEFAULT_THRESHOLD_MS: f64 = 250.0;

/// Default deduplication cooldown (seconds) between consecutive bookmarks.
pub const DEFAULT_COOLDOWN_SECS: u64 = 10;

/// Default periodic stream-progress heartbeat interval (`60s`).
pub const DEFAULT_HEARTBEAT_INTERVAL: Duration =
    Duration::from_secs(DEFAULT_HEARTBEAT_INTERVAL_SECS);

/// Default CLI string for `--heartbeat-interval`.
pub const DEFAULT_HEARTBEAT_INTERVAL_STR: &str = "60s";

/// Default stale-stream freshness deadline (`15s`).
pub const DEFAULT_STALE_TIMEOUT: Duration = Duration::from_secs(DEFAULT_STALE_TIMEOUT_SECS);

/// Default CLI string for `--freshness-deadline` / stale timeout.
pub const DEFAULT_STALE_TIMEOUT_STR: &str = "15s";

/// Default maximum wall-clock skew between Ladder source timestamps and local clock (`30s`).
pub const DEFAULT_MAX_SOURCE_AGE: Duration = Duration::from_secs(DEFAULT_MAX_SOURCE_AGE_SECS);

/// Default CLI string for `--max-source-age`.
pub const DEFAULT_MAX_SOURCE_AGE_STR: &str = "30s";

/// JSONL record `kind` value for bookmarked holds.
pub const RECORD_KIND_BOOKMARK: &str = "bookmark";

/// JSONL record `kind` value for stream-progress coverage heartbeats.
pub const RECORD_KIND_HEARTBEAT: &str = "heartbeat";

#[derive(Debug, Clone)]
pub struct WatchLadderOptions {
    pub url: String,
    pub out_path: PathBuf,
    pub threshold_ms: f64,
    pub cooldown_secs: u64,
    pub void_low_us: u64,
    pub type_b_threshold_us: u64,
    pub include_download: bool,
    pub heartbeat_interval: Duration,
    pub freshness_deadline: Duration,
    pub max_source_age: Duration,
    pub initial_backoff: Duration,
    pub max_backoff: Duration,
}

impl Default for WatchLadderOptions {
    fn default() -> Self {
        Self {
            url: DEFAULT_LADDER_URL.to_string(),
            out_path: PathBuf::from("typeb-bookmarks.jsonl"),
            threshold_ms: DEFAULT_THRESHOLD_MS,
            cooldown_secs: DEFAULT_COOLDOWN_SECS,
            void_low_us: DEFAULT_VOID_LOW_US,
            type_b_threshold_us: DEFAULT_TYPE_B_THRESHOLD_US,
            include_download: false,
            heartbeat_interval: DEFAULT_HEARTBEAT_INTERVAL,
            freshness_deadline: DEFAULT_STALE_TIMEOUT,
            max_source_age: DEFAULT_MAX_SOURCE_AGE,
            initial_backoff: Duration::from_millis(250),
            max_backoff: Duration::from_secs(30),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HoldDirection {
    Upload,
    Download,
}

impl HoldDirection {
    pub fn as_str(self) -> &'static str {
        match self {
            HoldDirection::Upload => "u",
            HoldDirection::Download => "d",
        }
    }
}

/// Parsed Ladder live-stream hold line:
/// `h <u|d> <start_ms> <length_ms> <peak_us> <servers> <p|f>`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LadderHoldEvent {
    pub direction: HoldDirection,
    pub start_ms: u64,
    pub unix_ns: u64,
    pub duration_ms: u64,
    pub peak_us: u64,
    pub servers: String,
    pub settled: bool,
    pub raw_line: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct BookmarkRecord {
    pub kind: &'static str,
    pub utc: String,
    pub unix_ns: u64,
    pub observed_utc: String,
    pub observed_unix_ns: u64,
    pub observation_lag_ms: f64,
    pub conn_gen: u64,
    pub hold_class: &'static str,
    pub peak_ms: f64,
    pub duration_ms: f64,
    pub settled: bool,
    pub direction: &'static str,
    pub servers: String,
    pub raw_line: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct HeartbeatRecord {
    pub kind: &'static str,
    pub reason: &'static str,
    pub stream_health: &'static str,
    pub observed_utc: String,
    pub observed_unix_ns: u64,
    pub conn_gen: u64,
    pub lines_read: u64,
    pub lines_since_last_heartbeat: u64,
    pub source_advances: u64,
    pub source_advances_since_last_heartbeat: u64,
    pub holds_seen: u64,
    pub bookmarks_written: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub last_event_utc: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_age_secs: Option<f64>,
    pub source_idle_secs: f64,
    pub line_idle_secs: f64,
    pub uptime_secs: f64,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct WatchSummary {
    pub url: String,
    pub out_path: String,
    pub conn_gen: u64,
    pub lines_read: u64,
    pub holds_seen: u64,
    pub bookmarks_written: u64,
    pub heartbeats_written: u64,
    pub stale_heartbeats_written: u64,
    pub backlog_heartbeats_written: u64,
    pub reconnects: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedHttpUrl {
    pub host: String,
    pub port: u16,
    pub host_header: String,
    pub path: String,
}

/// Parses an `http://host[:port][/path[?query]]` URL without external crates.
pub fn parse_http_url(url: &str) -> Result<ParsedHttpUrl, String> {
    let rest = url
        .strip_prefix("http://")
        .ok_or_else(|| format!("only http:// URLs are supported (got '{url}')"))?;
    if rest.is_empty() {
        return Err("URL missing host".to_string());
    }

    let (authority, path) = match rest.find('/') {
        Some(idx) => (&rest[..idx], &rest[idx..]),
        None => (rest, "/"),
    };
    if authority.is_empty() {
        return Err("URL missing host".to_string());
    }

    let (host, port) = if let Some(after_bracket) = authority.strip_prefix('[') {
        let end = after_bracket
            .find(']')
            .ok_or_else(|| "unterminated IPv6 literal in URL".to_string())?;
        let ipv6_host = &after_bracket[..end];
        let tail = &after_bracket[end + 1..];
        let port = if tail.is_empty() {
            80
        } else if let Some(port_str) = tail.strip_prefix(':') {
            port_str
                .parse::<u16>()
                .map_err(|_| format!("invalid port '{port_str}'"))?
        } else {
            return Err(format!("unexpected authority suffix '{tail}'"));
        };
        (ipv6_host.to_string(), port)
    } else if let Some((h, port_str)) = authority.rsplit_once(':') {
        if h.is_empty() {
            return Err("URL missing host".to_string());
        }
        let port = port_str
            .parse::<u16>()
            .map_err(|_| format!("invalid port '{port_str}'"))?;
        (h.to_string(), port)
    } else {
        (authority.to_string(), 80)
    };

    Ok(ParsedHttpUrl {
        host,
        port,
        host_header: authority.to_string(),
        path: path.to_string(),
    })
}

/// Parses a single Ladder live-stream line. Returns `Some(LadderHoldEvent)` for valid `h` lines
/// and `None` for non-hold lines (`b`, `e`, `c`, `x`, `r`, `v`, `q`, `l`, `m`, `.`, blank).
pub fn parse_ladder_hold_line(line: &str) -> Option<LadderHoldEvent> {
    let trimmed = line.trim_end_matches(['\r', '\n']).trim();
    if trimmed.is_empty() {
        return None;
    }
    let mut parts = trimmed.split_whitespace();
    if parts.next()? != "h" {
        return None;
    }
    let direction = match parts.next()? {
        "u" => HoldDirection::Upload,
        "d" => HoldDirection::Download,
        _ => return None,
    };
    let start_ms: u64 = parts.next()?.parse().ok()?;
    let duration_ms: u64 = parts.next()?.parse().ok()?;
    let peak_us: u64 = parts.next()?.parse().ok()?;
    let servers = parts.next()?.to_string();
    let settled = match parts.next()? {
        "f" => true,
        "p" => false,
        _ => return None,
    };
    if parts.next().is_some() {
        return None;
    }

    Some(LadderHoldEvent {
        direction,
        start_ms,
        unix_ns: start_ms.saturating_mul(1_000_000),
        duration_ms,
        peak_us,
        servers,
        settled,
        raw_line: trimmed.to_string(),
    })
}

/// Extracts the Ladder stream event timestamp (in Unix nanoseconds) from any timestamped
/// `/ladder/live` protocol line (`h`, `x`, `r`, `q`, `l`, `m`, `b`).
///
/// Returns `None` for non-timestamped keepalive/status lines (`.`, `v`, `e`, `c`) or malformed lines.
pub fn parse_ladder_event_unix_ns(line: &str) -> Option<u64> {
    let trimmed = line.trim_end_matches(['\r', '\n']).trim();
    if trimmed.is_empty() {
        return None;
    }
    let mut parts = trimmed.split_whitespace();
    let tag = parts.next()?;
    let ns = match tag {
        // h <u|d> <start_ms> ...  |  x <u|d> <start_ms>
        "h" | "x" => {
            let _dir = parts.next()?;
            let start_ms: u64 = parts.next()?.parse().ok()?;
            start_ms.saturating_mul(1_000_000)
        }
        // r <unix_s> <rung>=...
        "r" => {
            let unix_s: u64 = parts.next()?.parse().ok()?;
            unix_s.saturating_mul(1_000_000_000)
        }
        // q <unix_ms> <rung>=...  |  m <time_ms> <note>
        "q" | "m" => {
            let unix_ms: u64 = parts.next()?.parse().ok()?;
            unix_ms.saturating_mul(1_000_000)
        }
        // l <rung> <sent_ms> <rtt_us>
        "l" => {
            let _rung = parts.next()?;
            let sent_ms: u64 = parts.next()?.parse().ok()?;
            sent_ms.saturating_mul(1_000_000)
        }
        // b <capture> <interval_us> <start_unix_s>
        "b" => {
            let _capture = parts.next()?;
            let _interval_us = parts.next()?;
            let start_s: u64 = parts.next()?.parse().ok()?;
            start_s.saturating_mul(1_000_000_000)
        }
        _ => return None,
    };
    if ns == 0 { None } else { Some(ns) }
}

pub fn hold_class_label(class: HoldClass) -> &'static str {
    match class {
        HoldClass::TypeA => "TypeA",
        HoldClass::BimodalVoid => "BimodalVoid",
        HoldClass::TypeB => "TypeB",
    }
}

pub fn stream_health_label(health: StreamHealth) -> &'static str {
    match health {
        StreamHealth::Unproven => "unproven",
        StreamHealth::Active => "active",
        StreamHealth::Backlog => "backlog",
        StreamHealth::Stalled => "stalled",
    }
}

fn duration_to_ns_saturating(dur: Duration) -> u64 {
    dur.as_nanos().min(u64::MAX as u128) as u64
}

fn write_jsonl_record<T: Serialize>(
    out_file: &mut File,
    record: &T,
    label: &str,
) -> Result<(), String> {
    let encoded =
        serde_json::to_string(record).map_err(|e| format!("failed to serialize {label}: {e}"))?;
    writeln!(out_file, "{encoded}").map_err(|e| format!("failed writing {label}: {e}"))?;
    out_file
        .flush()
        .map_err(|e| format!("failed flushing {label}: {e}"))?;
    out_file
        .sync_data()
        .map_err(|e| format!("failed syncing {label}: {e}"))?;
    Ok(())
}

fn build_heartbeat_record(
    reason: &'static str,
    stream_health: StreamHealth,
    coverage: &WatcherCoverageCore,
    observed_unix_ns: u64,
    now_mono_ns: u64,
    uptime_secs: f64,
) -> HeartbeatRecord {
    let last_event_utc = if coverage.last_event_unix_ns > 0 {
        Some(format_utc_rfc3339(coverage.last_event_unix_ns))
    } else {
        None
    };
    let source_age_secs = if coverage.last_event_unix_ns > 0 {
        Some(
            ((observed_unix_ns as i128) - (coverage.last_event_unix_ns as i128)) as f64
                / 1_000_000_000.0,
        )
    } else {
        None
    };
    let source_idle_secs = (coverage.source_idle_ns(now_mono_ns) as f64) / 1_000_000_000.0;
    let line_idle_secs = (coverage.line_idle_ns(now_mono_ns) as f64) / 1_000_000_000.0;
    HeartbeatRecord {
        kind: RECORD_KIND_HEARTBEAT,
        reason,
        stream_health: stream_health_label(stream_health),
        observed_utc: format_utc_rfc3339(observed_unix_ns),
        observed_unix_ns,
        conn_gen: coverage.conn_gen,
        lines_read: coverage.lines_read,
        lines_since_last_heartbeat: coverage.lines_since_last_hb(),
        source_advances: coverage.source_advances,
        source_advances_since_last_heartbeat: coverage.source_advances_since_last_hb(),
        holds_seen: coverage.holds_seen,
        bookmarks_written: coverage.bookmarks_written,
        last_event_utc,
        source_age_secs,
        source_idle_secs,
        line_idle_secs,
        uptime_secs,
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_heartbeat(
    reason: &'static str,
    stream_health: StreamHealth,
    is_stalled: bool,
    is_backlog: bool,
    coverage: &mut WatcherCoverageCore,
    observed_unix_ns: u64,
    elapsed: Duration,
    out_file: &mut File,
) -> Result<(), String> {
    let now_mono_ns = duration_to_ns_saturating(elapsed);
    let record = build_heartbeat_record(
        reason,
        stream_health,
        coverage,
        observed_unix_ns,
        now_mono_ns,
        elapsed.as_secs_f64(),
    );
    write_jsonl_record(out_file, &record, "heartbeat")?;
    coverage.on_heartbeat(now_mono_ns, is_stalled, is_backlog);
    Ok(())
}

fn maybe_emit_periodic_heartbeat(
    coverage: &mut WatcherCoverageCore,
    started_at: Instant,
    heartbeat_interval_ns: u64,
    freshness_deadline_ns: u64,
    max_source_age_ns: u64,
    out_file: &mut File,
) -> Result<(), String> {
    let elapsed = started_at.elapsed();
    let now_mono_ns = duration_to_ns_saturating(elapsed);
    if coverage.heartbeat_due(now_mono_ns, heartbeat_interval_ns) {
        let observed_unix_ns = unix_now_ns();
        let (reason, stream_health, is_stalled, is_backlog) = match coverage
            .classify_periodic_heartbeat(
                now_mono_ns,
                freshness_deadline_ns,
                observed_unix_ns,
                max_source_age_ns,
            ) {
            PeriodicHeartbeatKind::Periodic => ("periodic", StreamHealth::Active, false, false),
            PeriodicHeartbeatKind::Backlog => ("backlog", StreamHealth::Backlog, false, true),
            PeriodicHeartbeatKind::Stalled => ("stalled", StreamHealth::Stalled, true, false),
        };
        emit_heartbeat(
            reason,
            stream_health,
            is_stalled,
            is_backlog,
            coverage,
            observed_unix_ns,
            elapsed,
            out_file,
        )?;
    }
    Ok(())
}

struct WatchContext<'a> {
    opts: &'a WatchLadderOptions,
    threshold_us: u64,
    cooldown_ns: u64,
    heartbeat_interval_ns: u64,
    freshness_deadline_ns: u64,
    max_source_age_ns: u64,
    started_at: Instant,
    last_bookmark_unix_ns: u64,
    coverage: WatcherCoverageCore,
    out_file: File,
}

enum StreamEvent<'a> {
    Line(&'a str),
    IdleTick,
}

/// Runs the passive Ladder watcher loop until `shutdown` is set to `true`.
pub fn run_watch_ladder(
    opts: WatchLadderOptions,
    shutdown: Arc<AtomicBool>,
) -> Result<WatchSummary, String> {
    if !opts.threshold_ms.is_finite() || opts.threshold_ms < 0.0 {
        return Err("threshold_ms must be finite and >= 0".to_string());
    }
    let parsed_url = parse_http_url(&opts.url)?;
    let threshold_us = (opts.threshold_ms * 1000.0).round() as u64;
    let cooldown_ns = opts.cooldown_secs.saturating_mul(1_000_000_000);
    let heartbeat_interval_ns = duration_to_ns_saturating(opts.heartbeat_interval);
    let freshness_deadline_ns = duration_to_ns_saturating(opts.freshness_deadline);
    let max_source_age_ns = duration_to_ns_saturating(opts.max_source_age);

    if let Some(parent) = opts.out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent).map_err(|e| {
            format!(
                "failed to create output directory {}: {e}",
                parent.display()
            )
        })?;
    }

    let out_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(&opts.out_path)
        .map_err(|e| {
            format!(
                "failed to open bookmark file {}: {e}",
                opts.out_path.display()
            )
        })?;

    let mut summary = WatchSummary {
        url: opts.url.clone(),
        out_path: opts.out_path.display().to_string(),
        ..Default::default()
    };

    let mut ctx = WatchContext {
        opts: &opts,
        threshold_us,
        cooldown_ns,
        heartbeat_interval_ns,
        freshness_deadline_ns,
        max_source_age_ns,
        started_at: Instant::now(),
        last_bookmark_unix_ns: 0,
        coverage: WatcherCoverageCore::new(),
        out_file,
    };

    let mut backoff = opts.initial_backoff.max(Duration::from_millis(50));
    let max_backoff = opts.max_backoff.max(backoff);

    while !shutdown.load(Ordering::Relaxed) {
        match connect_and_stream(&parsed_url, &mut ctx, &shutdown) {
            Ok(connected) => {
                if connected {
                    backoff = opts.initial_backoff.max(Duration::from_millis(50));
                }
            }
            Err(err) => {
                if !shutdown.load(Ordering::Relaxed) {
                    eprintln!(
                        "watch-ladder: stream error ({err}); reconnecting in {}ms",
                        backoff.as_millis()
                    );
                }
            }
        }

        if shutdown.load(Ordering::Relaxed) {
            break;
        }
        summary.reconnects = summary.reconnects.saturating_add(1);

        interruptible_sleep(backoff, &shutdown);
        backoff = backoff.saturating_mul(2).min(max_backoff);
    }

    let shutdown_elapsed = ctx.started_at.elapsed();
    let shutdown_mono_ns = duration_to_ns_saturating(shutdown_elapsed);
    let shutdown_unix_ns = unix_now_ns();
    let shutdown_health = ctx.coverage.classify_stream_health(
        shutdown_mono_ns,
        ctx.freshness_deadline_ns,
        shutdown_unix_ns,
        ctx.max_source_age_ns,
    );
    emit_heartbeat(
        "shutdown",
        shutdown_health,
        false,
        false,
        &mut ctx.coverage,
        shutdown_unix_ns,
        shutdown_elapsed,
        &mut ctx.out_file,
    )?;

    summary.conn_gen = ctx.coverage.conn_gen;
    summary.lines_read = ctx.coverage.lines_read;
    summary.holds_seen = ctx.coverage.holds_seen;
    summary.bookmarks_written = ctx.coverage.bookmarks_written;
    summary.heartbeats_written = ctx.coverage.heartbeats_written;
    summary.stale_heartbeats_written = ctx.coverage.stale_heartbeats_written;
    summary.backlog_heartbeats_written = ctx.coverage.backlog_heartbeats_written;

    Ok(summary)
}

fn connect_and_stream(
    url: &ParsedHttpUrl,
    ctx: &mut WatchContext<'_>,
    shutdown: &AtomicBool,
) -> Result<bool, String> {
    let addr = resolve_socket_addr(&url.host, url.port)?;
    let mut stream = TcpStream::connect_timeout(&addr, Duration::from_secs(3))
        .map_err(|e| format!("connect {addr}: {e}"))?;
    let mut read_timeout = Duration::from_millis(250);
    if ctx.heartbeat_interval_ns > 0 {
        read_timeout = read_timeout.min(ctx.opts.heartbeat_interval);
    }
    if ctx.freshness_deadline_ns > 0 {
        read_timeout = read_timeout.min(ctx.opts.freshness_deadline);
    }
    let read_timeout = read_timeout.max(Duration::from_millis(20));
    stream
        .set_read_timeout(Some(read_timeout))
        .map_err(|e| format!("set_read_timeout: {e}"))?;
    stream
        .set_write_timeout(Some(Duration::from_secs(3)))
        .map_err(|e| format!("set_write_timeout: {e}"))?;

    let req = format!(
        "GET {} HTTP/1.1\r\nHost: {}\r\nConnection: close\r\nUser-Agent: sprinkler-watch-ladder\r\n\r\n",
        url.path, url.host_header
    );
    stream
        .write_all(req.as_bytes())
        .map_err(|e| format!("write request: {e}"))?;
    stream.flush().map_err(|e| format!("flush request: {e}"))?;

    let mut reader = BufReader::new(stream);
    let mut status_line = String::new();
    let mut noop_tick = || Ok(());
    read_line_interruptible(&mut reader, &mut status_line, shutdown, &mut noop_tick)?;
    if shutdown.load(Ordering::Relaxed) && status_line.is_empty() {
        return Ok(false);
    }
    let status_code = parse_http_status_code(&status_line)?;
    if !(200..300).contains(&status_code) {
        return Err(format!("HTTP status {status_code}: {}", status_line.trim()));
    }

    let mut chunked = false;
    loop {
        let mut hdr = String::new();
        let n = read_line_interruptible(&mut reader, &mut hdr, shutdown, &mut noop_tick)?;
        if n == 0 {
            return Err("EOF while reading HTTP headers".to_string());
        }
        let trimmed = hdr.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("transfer-encoding")
            && v.to_ascii_lowercase().contains("chunked")
        {
            chunked = true;
        }
    }

    // Stream connected cleanly: increment monotonic connection generation and log an unproven connect heartbeat.
    let connect_elapsed = ctx.started_at.elapsed();
    let connect_mono_ns = duration_to_ns_saturating(connect_elapsed);
    let connect_unix_ns = unix_now_ns();
    ctx.coverage.on_connect(connect_mono_ns);
    emit_heartbeat(
        "connect",
        StreamHealth::Unproven,
        false,
        false,
        &mut ctx.coverage,
        connect_unix_ns,
        connect_elapsed,
        &mut ctx.out_file,
    )?;

    let mut handle_event = |event: StreamEvent<'_>| -> Result<(), String> {
        match event {
            StreamEvent::IdleTick => maybe_emit_periodic_heartbeat(
                &mut ctx.coverage,
                ctx.started_at,
                ctx.heartbeat_interval_ns,
                ctx.freshness_deadline_ns,
                ctx.max_source_age_ns,
                &mut ctx.out_file,
            ),
            StreamEvent::Line(line) => {
                let now_mono_ns = duration_to_ns_saturating(ctx.started_at.elapsed());
                ctx.coverage.on_line(now_mono_ns);
                if let Some(ev_ns) = parse_ladder_event_unix_ns(line) {
                    let observed_unix_ns = unix_now_ns();
                    ctx.coverage.observe_event_time_checked(
                        ev_ns,
                        now_mono_ns,
                        observed_unix_ns,
                        ctx.max_source_age_ns,
                    );
                }
                if let Some(ev) = parse_ladder_hold_line(line)
                    && (ctx.opts.include_download || ev.direction == HoldDirection::Upload)
                {
                    ctx.coverage.on_hold(ev.unix_ns, now_mono_ns);
                    if should_bookmark(
                        ev.unix_ns,
                        ctx.last_bookmark_unix_ns,
                        ctx.cooldown_ns,
                        ev.peak_us,
                        ctx.threshold_us,
                    ) {
                        let observed_unix_ns = unix_now_ns();
                        let lag_ns = compute_observation_lag_ns(ev.unix_ns, observed_unix_ns);
                        let class = classify_hold_us(
                            ev.peak_us,
                            ctx.opts.type_b_threshold_us,
                            ctx.opts.void_low_us,
                        );
                        let record = BookmarkRecord {
                            kind: RECORD_KIND_BOOKMARK,
                            utc: format_utc_rfc3339(ev.unix_ns),
                            unix_ns: ev.unix_ns,
                            observed_utc: format_utc_rfc3339(observed_unix_ns),
                            observed_unix_ns,
                            observation_lag_ms: (lag_ns as f64) / 1_000_000.0,
                            conn_gen: ctx.coverage.conn_gen,
                            hold_class: hold_class_label(class),
                            peak_ms: (ev.peak_us as f64) / 1000.0,
                            duration_ms: ev.duration_ms as f64,
                            settled: ev.settled,
                            direction: ev.direction.as_str(),
                            servers: ev.servers,
                            raw_line: ev.raw_line,
                        };
                        write_jsonl_record(&mut ctx.out_file, &record, "bookmark")?;
                        ctx.last_bookmark_unix_ns = ev.unix_ns;
                        ctx.coverage.on_bookmark();
                    }
                }
                maybe_emit_periodic_heartbeat(
                    &mut ctx.coverage,
                    ctx.started_at,
                    ctx.heartbeat_interval_ns,
                    ctx.freshness_deadline_ns,
                    ctx.max_source_age_ns,
                    &mut ctx.out_file,
                )
            }
        }
    };

    if chunked {
        stream_chunked_lines(&mut reader, shutdown, &mut handle_event)?;
    } else {
        stream_plain_lines(&mut reader, shutdown, &mut handle_event)?;
    }

    Ok(true)
}

fn resolve_socket_addr(host: &str, port: u16) -> Result<SocketAddr, String> {
    (host, port)
        .to_socket_addrs()
        .map_err(|e| format!("resolve {host}:{port}: {e}"))?
        .next()
        .ok_or_else(|| format!("no addresses resolved for {host}:{port}"))
}

fn parse_http_status_code(status_line: &str) -> Result<u16, String> {
    let mut parts = status_line.split_whitespace();
    let proto = parts
        .next()
        .ok_or_else(|| "empty HTTP status line".to_string())?;
    if !proto.starts_with("HTTP/") {
        return Err(format!(
            "invalid HTTP status line: '{}'",
            status_line.trim()
        ));
    }
    let code_str = parts
        .next()
        .ok_or_else(|| format!("missing HTTP status code in '{}'", status_line.trim()))?;
    code_str
        .parse::<u16>()
        .map_err(|_| format!("invalid HTTP status code '{code_str}'"))
}

fn read_line_interruptible<R: BufRead, T>(
    reader: &mut R,
    buf: &mut String,
    shutdown: &AtomicBool,
    on_tick: &mut T,
) -> Result<usize, String>
where
    T: FnMut() -> Result<(), String>,
{
    buf.clear();
    loop {
        if shutdown.load(Ordering::Relaxed) {
            return Ok(0);
        }
        match reader.read_line(buf) {
            Ok(n) => return Ok(n),
            Err(e) if e.kind() == ErrorKind::WouldBlock || e.kind() == ErrorKind::TimedOut => {
                on_tick()?;
                continue;
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("read error: {e}")),
        }
    }
}

fn read_exact_interruptible<R: Read, T>(
    reader: &mut R,
    mut buf: &mut [u8],
    shutdown: &AtomicBool,
    on_tick: &mut T,
) -> Result<bool, String>
where
    T: FnMut() -> Result<(), String>,
{
    while !buf.is_empty() {
        if shutdown.load(Ordering::Relaxed) {
            return Ok(false);
        }
        match reader.read(buf) {
            Ok(0) => return Err("unexpected EOF in HTTP chunk".to_string()),
            Ok(n) => {
                let tmp = buf;
                buf = &mut tmp[n..];
            }
            Err(e) if e.kind() == ErrorKind::WouldBlock || e.kind() == ErrorKind::TimedOut => {
                on_tick()?;
                continue;
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("read error: {e}")),
        }
    }
    Ok(true)
}

fn stream_plain_lines<R: BufRead, F>(
    reader: &mut R,
    shutdown: &AtomicBool,
    on_event: &mut F,
) -> Result<(), String>
where
    F: FnMut(StreamEvent<'_>) -> Result<(), String>,
{
    let mut line = String::new();
    loop {
        let n = read_line_interruptible(reader, &mut line, shutdown, &mut || {
            on_event(StreamEvent::IdleTick)
        })?;
        if n == 0 {
            return Ok(());
        }
        on_event(StreamEvent::Line(&line))?;
    }
}

fn stream_chunked_lines<R: BufRead, F>(
    reader: &mut R,
    shutdown: &AtomicBool,
    on_event: &mut F,
) -> Result<(), String>
where
    F: FnMut(StreamEvent<'_>) -> Result<(), String>,
{
    let mut size_line = String::new();
    let mut pending = Vec::<u8>::new();
    loop {
        let n = read_line_interruptible(reader, &mut size_line, shutdown, &mut || {
            on_event(StreamEvent::IdleTick)
        })?;
        if n == 0 {
            break;
        }
        let size_hex = size_line.trim().split(';').next().unwrap_or("").trim();
        let chunk_len = usize::from_str_radix(size_hex, 16)
            .map_err(|_| format!("invalid HTTP chunk size '{size_hex}'"))?;
        if chunk_len == 0 {
            // Drain trailing CRLF / trailers if present.
            let mut noop = || Ok(());
            let _ = read_line_interruptible(reader, &mut size_line, shutdown, &mut noop);
            break;
        }
        let mut chunk = vec![0u8; chunk_len];
        if !read_exact_interruptible(reader, &mut chunk, shutdown, &mut || {
            on_event(StreamEvent::IdleTick)
        })? {
            break;
        }
        // Consume trailing CRLF after chunk payload.
        let mut crlf = [0u8; 2];
        if !read_exact_interruptible(reader, &mut crlf, shutdown, &mut || {
            on_event(StreamEvent::IdleTick)
        })? {
            break;
        }

        pending.extend_from_slice(&chunk);
        while let Some(pos) = pending.iter().position(|&b| b == b'\n') {
            let line_bytes: Vec<u8> = pending.drain(..=pos).collect();
            let line = String::from_utf8_lossy(&line_bytes);
            on_event(StreamEvent::Line(&line))?;
        }
    }
    if !pending.is_empty() && !shutdown.load(Ordering::Relaxed) {
        let line = String::from_utf8_lossy(&pending);
        on_event(StreamEvent::Line(&line))?;
    }
    Ok(())
}

fn interruptible_sleep(dur: Duration, shutdown: &AtomicBool) {
    let deadline = Instant::now() + dur;
    while !shutdown.load(Ordering::Relaxed) {
        let now = Instant::now();
        if now >= deadline {
            break;
        }
        let step = (deadline - now).min(Duration::from_millis(50));
        thread::sleep(step);
    }
}

/// Formats a concise human-readable summary of a completed `watch-ladder` session.
pub fn format_watch_summary_pretty(summary: &WatchSummary) -> String {
    format!(
        "watch-ladder stopped: url={} out={} conn_gen={} lines={} holds={} bookmarks={} heartbeats={} stale_heartbeats={} backlog_heartbeats={} reconnects={}",
        summary.url,
        summary.out_path,
        summary.conn_gen,
        summary.lines_read,
        summary.holds_seen,
        summary.bookmarks_written,
        summary.heartbeats_written,
        summary.stale_heartbeats_written,
        summary.backlog_heartbeats_written,
        summary.reconnects
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_http_urls() {
        let u = parse_http_url("http://127.0.0.1:7070/ladder/live").unwrap();
        assert_eq!(u.host, "127.0.0.1");
        assert_eq!(u.port, 7070);
        assert_eq!(u.path, "/ladder/live");

        let u2 = parse_http_url("http://[::1]:8080/ladder/live?detail=100").unwrap();
        assert_eq!(u2.host, "::1");
        assert_eq!(u2.port, 8080);
        assert_eq!(u2.path, "/ladder/live?detail=100");

        assert!(parse_http_url("https://127.0.0.1:7070/ladder/live").is_err());
    }

    #[test]
    fn parses_authentic_ladder_lines() {
        let line = "h u 1795215707250 834 834511 chi,iowa,va f\n";
        let ev = parse_ladder_hold_line(line).expect("should parse final upload hold");
        assert_eq!(ev.direction, HoldDirection::Upload);
        assert_eq!(ev.start_ms, 1_795_215_707_250);
        assert_eq!(ev.unix_ns, 1_795_215_707_250_000_000);
        assert_eq!(ev.duration_ms, 834);
        assert_eq!(ev.peak_us, 834_511);
        assert_eq!(ev.servers, "chi,iowa,va");
        assert!(ev.settled);

        let prov = parse_ladder_hold_line("h u 1795215707250 55 55000 chi,va p").unwrap();
        assert!(!prov.settled);
        assert_eq!(prov.peak_us, 55_000);

        // Non-hold Ladder protocol lines are ignored cleanly
        assert!(parse_ladder_hold_line("b live-20261208-1900 20000 1796756400").is_none());
        assert!(parse_ladder_hold_line("r 1796756401 gw=1020 modem=3100").is_none());
        assert!(parse_ladder_hold_line("c 0 0 0 1200").is_none());
        assert!(parse_ladder_hold_line(".").is_none());
        assert!(parse_ladder_hold_line("x u 1795215707250").is_none());
    }

    #[test]
    fn decodes_chunked_http_stream() {
        let raw = concat!(
            "2b\r\n",
            "h u 1795215707250 834 834511 chi,iowa,va f\n",
            "\r\n",
            "2\r\n",
            ".\n",
            "\r\n",
            "0\r\n",
            "\r\n"
        );
        let mut cursor = std::io::Cursor::new(raw.as_bytes());
        let shutdown = AtomicBool::new(false);
        let mut lines = Vec::new();
        stream_chunked_lines(&mut cursor, &shutdown, &mut |ev| {
            if let StreamEvent::Line(l) = ev {
                lines.push(l.trim_end().to_string());
            }
            Ok(())
        })
        .unwrap();
        assert_eq!(
            lines,
            vec![
                "h u 1795215707250 834 834511 chi,iowa,va f".to_string(),
                ".".to_string()
            ]
        );
    }

    #[test]
    fn parses_ladder_event_timestamps() {
        assert_eq!(
            parse_ladder_event_unix_ns("h u 1795215707250 834 834511 chi,iowa,va f"),
            Some(1_795_215_707_250_000_000)
        );
        assert_eq!(
            parse_ladder_event_unix_ns("x u 1795215707250"),
            Some(1_795_215_707_250_000_000)
        );
        assert_eq!(
            parse_ladder_event_unix_ns("r 1795215712 gw=1010 modem=3100"),
            Some(1_795_215_712_000_000_000)
        );
        assert_eq!(
            parse_ladder_event_unix_ns("q 1795215712300 gw=1010"),
            Some(1_795_215_712_300_000_000)
        );
        assert_eq!(
            parse_ladder_event_unix_ns("l hop2 1795215712400 22500"),
            Some(1_795_215_712_400_000_000)
        );
        assert_eq!(
            parse_ladder_event_unix_ns("m 1795215712500 felt stutter"),
            Some(1_795_215_712_500_000_000)
        );
        assert_eq!(
            parse_ladder_event_unix_ns("b live-20261120-2300 20000 1795215600"),
            Some(1_795_215_600_000_000_000)
        );
        assert_eq!(parse_ladder_event_unix_ns("."), None);
        assert_eq!(parse_ladder_event_unix_ns("v 100"), None);
        assert_eq!(parse_ladder_event_unix_ns("c 0 0 0 1200"), None);
        assert_eq!(parse_ladder_event_unix_ns(""), None);
    }

    #[test]
    fn serializes_bookmark_and_heartbeat_schemas_cleanly() {
        let bm = BookmarkRecord {
            kind: RECORD_KIND_BOOKMARK,
            utc: format_utc_rfc3339(1_795_215_707_250_000_000),
            unix_ns: 1_795_215_707_250_000_000,
            observed_utc: format_utc_rfc3339(1_795_215_714_500_000_000),
            observed_unix_ns: 1_795_215_714_500_000_000,
            observation_lag_ms: 7_250.0,
            conn_gen: 2,
            hold_class: "TypeB",
            peak_ms: 834.511,
            duration_ms: 834.0,
            settled: true,
            direction: "u",
            servers: "chi,iowa,va".to_string(),
            raw_line: "h u 1795215707250 834 834511 chi,iowa,va f".to_string(),
        };
        let bm_val: serde_json::Value = serde_json::to_value(&bm).unwrap();
        assert_eq!(bm_val["kind"].as_str(), Some("bookmark"));
        assert_eq!(bm_val["conn_gen"].as_u64(), Some(2));
        assert_eq!(bm_val["observation_lag_ms"].as_f64(), Some(7_250.0));
        assert_eq!(
            bm_val["observed_unix_ns"].as_u64(),
            Some(1_795_215_714_500_000_000)
        );
        assert!(bm_val["observed_utc"].as_str().unwrap().ends_with('Z'));
        // Legacy fields preserved
        assert_eq!(bm_val["unix_ns"].as_u64(), Some(1_795_215_707_250_000_000));
        assert_eq!(bm_val["hold_class"].as_str(), Some("TypeB"));

        let mut cov = WatcherCoverageCore::new();
        cov.on_connect(50_000_000);
        let hb_empty = build_heartbeat_record(
            "connect",
            StreamHealth::Unproven,
            &cov,
            1_795_215_700_000_000_000,
            50_000_000,
            0.05,
        );
        let hb_empty_val: serde_json::Value = serde_json::to_value(&hb_empty).unwrap();
        assert_eq!(hb_empty_val["kind"].as_str(), Some("heartbeat"));
        assert_eq!(hb_empty_val["reason"].as_str(), Some("connect"));
        assert_eq!(hb_empty_val["stream_health"].as_str(), Some("unproven"));
        assert_eq!(hb_empty_val["conn_gen"].as_u64(), Some(1));
        assert_eq!(hb_empty_val["lines_since_last_heartbeat"].as_u64(), Some(0));
        assert_eq!(hb_empty_val["source_advances"].as_u64(), Some(0));
        assert_eq!(
            hb_empty_val["source_advances_since_last_heartbeat"].as_u64(),
            Some(0)
        );
        assert_eq!(hb_empty_val["source_idle_secs"].as_f64(), Some(0.0));
        assert_eq!(hb_empty_val["line_idle_secs"].as_f64(), Some(0.0));
        assert!(hb_empty_val.get("last_event_utc").is_none());
        assert!(hb_empty_val.get("source_age_secs").is_none());
        cov.on_heartbeat(50_000_000, false, false);

        cov.on_line(58_000_000_000);
        cov.observe_event_time(1_795_215_712_000_000_000, 58_000_000_000);
        let hb_with_ev = build_heartbeat_record(
            "periodic",
            StreamHealth::Active,
            &cov,
            1_795_215_714_000_000_000,
            60_000_000_000,
            60.0,
        );
        let hb_ev_val: serde_json::Value = serde_json::to_value(&hb_with_ev).unwrap();
        assert_eq!(hb_ev_val["stream_health"].as_str(), Some("active"));
        assert_eq!(hb_ev_val["lines_read"].as_u64(), Some(1));
        assert_eq!(hb_ev_val["lines_since_last_heartbeat"].as_u64(), Some(1));
        assert_eq!(hb_ev_val["source_advances"].as_u64(), Some(1));
        assert_eq!(
            hb_ev_val["source_advances_since_last_heartbeat"].as_u64(),
            Some(1)
        );
        assert_eq!(hb_ev_val["source_idle_secs"].as_f64(), Some(2.0));
        assert_eq!(hb_ev_val["line_idle_secs"].as_f64(), Some(2.0));
        assert_eq!(hb_ev_val["source_age_secs"].as_f64(), Some(2.0));
        assert_eq!(
            hb_ev_val["last_event_utc"].as_str(),
            Some("2026-11-20T23:01:52.000000000Z")
        );
        assert_eq!(hb_ev_val["uptime_secs"].as_f64(), Some(60.0));

        // Future-skewed backlog record carries negative source_age_secs
        let hb_future = build_heartbeat_record(
            "backlog",
            StreamHealth::Backlog,
            &cov,
            1_795_212_112_000_000_000,
            60_000_000_000,
            60.0,
        );
        let hb_future_val: serde_json::Value = serde_json::to_value(&hb_future).unwrap();
        assert_eq!(hb_future_val["reason"].as_str(), Some("backlog"));
        assert_eq!(hb_future_val["stream_health"].as_str(), Some("backlog"));
        assert_eq!(hb_future_val["source_age_secs"].as_f64(), Some(-3600.0));

        let pretty = format_watch_summary_pretty(&WatchSummary {
            url: DEFAULT_LADDER_URL.to_string(),
            out_path: "out.jsonl".to_string(),
            conn_gen: 1,
            lines_read: 2,
            holds_seen: 0,
            bookmarks_written: 0,
            heartbeats_written: 5,
            stale_heartbeats_written: 2,
            backlog_heartbeats_written: 1,
            reconnects: 0,
        });
        assert!(pretty.contains("stale_heartbeats=2"));
        assert!(pretty.contains("backlog_heartbeats=1"));
    }

    fn read_jsonl_records(path: &std::path::Path) -> Vec<serde_json::Value> {
        let Ok(raw) = std::fs::read_to_string(path) else {
            return Vec::new();
        };
        raw.lines()
            .filter(|l| !l.trim().is_empty())
            .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
            .collect()
    }

    fn wait_for_records<F>(path: &std::path::Path, timeout: Duration, predicate: F) -> bool
    where
        F: Fn(&[serde_json::Value]) -> bool,
    {
        let deadline = Instant::now() + timeout;
        while Instant::now() < deadline {
            let recs = read_jsonl_records(path);
            if predicate(&recs) {
                return true;
            }
            thread::sleep(Duration::from_millis(20));
        }
        false
    }

    #[test]
    fn silent_stream_after_two_lines_flags_stalled_heartbeats() {
        use std::net::TcpListener;

        let dir = tempfile::TempDir::new().expect("tempdir");
        let out_path = dir.path().join("silent-stream.jsonl");
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock server");
        let addr = listener.local_addr().expect("local_addr");
        let server_stop = Arc::new(AtomicBool::new(false));
        let server_stop_bg = Arc::clone(&server_stop);

        listener
            .set_nonblocking(true)
            .expect("set_nonblocking listener");

        let base_s = unix_now_ns() / 1_000_000_000;
        let line1_s = base_s.saturating_sub(1);
        let line2_s = base_s;

        // Adversarial repro: emit HTTP 200 + 2 valid current Ladder lines, then stay open silently forever.
        let server = thread::spawn(move || {
            while !server_stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut conn, _)) => {
                        let _ = conn.set_read_timeout(Some(Duration::from_millis(500)));
                        let mut req = [0u8; 512];
                        let _ = conn.read(&mut req);
                        let resp = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n\
                             r {line1_s} gw=1010 modem=3100\n\
                             r {line2_s} gw=1015 modem=3120\n"
                        );
                        let _ = conn.write_all(resp.as_bytes());
                        let _ = conn.flush();
                        while !server_stop_bg.load(Ordering::Relaxed) {
                            thread::sleep(Duration::from_millis(20));
                        }
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        let shutdown = Arc::new(AtomicBool::new(false));
        let shutdown_bg = Arc::clone(&shutdown);
        let opts = WatchLadderOptions {
            url: format!("http://{addr}/ladder/live"),
            out_path: out_path.clone(),
            heartbeat_interval: Duration::from_millis(100),
            freshness_deadline: Duration::from_millis(150),
            ..Default::default()
        };
        let watcher = thread::spawn(move || run_watch_ladder(opts, shutdown_bg));

        assert!(
            wait_for_records(&out_path, Duration::from_secs(5), |recs| {
                recs.iter()
                    .filter(|r| {
                        r["reason"].as_str() == Some("stalled")
                            && r["lines_since_last_heartbeat"].as_u64() == Some(0)
                    })
                    .count()
                    >= 2
            }),
            "expected >=2 silent stalled heartbeats"
        );

        shutdown.store(true, Ordering::Relaxed);
        let summary = watcher.join().expect("join watcher").expect("watcher ok");
        server_stop.store(true, Ordering::Relaxed);
        server.join().expect("join server");

        assert_eq!(summary.conn_gen, 1);
        assert_eq!(summary.lines_read, 2);
        assert!(summary.stale_heartbeats_written >= 2);
        assert_eq!(summary.backlog_heartbeats_written, 0);

        let records = read_jsonl_records(&out_path);
        assert_eq!(records.len() as u64, summary.heartbeats_written);
        assert_eq!(records[0]["reason"].as_str(), Some("connect"));
        assert_eq!(records[0]["stream_health"].as_str(), Some("unproven"));

        let first_stalled_idx = records
            .iter()
            .position(|r| r["reason"].as_str() == Some("stalled"))
            .expect("must emit stalled heartbeats");

        // Zero "periodic" records may appear once the stream goes silent.
        assert!(
            records[first_stalled_idx..]
                .iter()
                .all(|r| r["reason"].as_str() != Some("periodic")),
            "found periodic heartbeat after stream went silent: {records:?}"
        );

        // No "periodic" record anywhere may claim active coverage with zero source advances.
        for r in &records {
            if r["reason"].as_str() == Some("periodic") {
                assert_eq!(r["stream_health"].as_str(), Some("active"));
                assert!(
                    r["source_advances_since_last_heartbeat"]
                        .as_u64()
                        .unwrap_or(0)
                        > 0
                );
            }
        }

        let silent_stalled: Vec<&serde_json::Value> = records
            .iter()
            .filter(|r| {
                r["reason"].as_str() == Some("stalled")
                    && r["lines_since_last_heartbeat"].as_u64() == Some(0)
            })
            .collect();
        assert!(silent_stalled.len() >= 2);
        for r in &silent_stalled {
            assert_eq!(r["stream_health"].as_str(), Some("stalled"));
            assert_eq!(r["lines_read"].as_u64(), Some(2));
            assert_eq!(r["lines_since_last_heartbeat"].as_u64(), Some(0));
            assert_eq!(r["source_advances"].as_u64(), Some(2));
            assert_eq!(r["source_advances_since_last_heartbeat"].as_u64(), Some(0));
            assert_eq!(
                r["last_event_utc"].as_str(),
                Some(format_utc_rfc3339(line2_s * 1_000_000_000).as_str())
            );
        }

        let shutdown_rec = records.last().unwrap();
        assert_eq!(shutdown_rec["reason"].as_str(), Some("shutdown"));
        assert_eq!(shutdown_rec["stream_health"].as_str(), Some("stalled"));
    }

    #[test]
    fn keepalive_dots_without_advancing_timestamps_flag_stalled() {
        use std::net::TcpListener;

        let dir = tempfile::TempDir::new().expect("tempdir");
        let out_path = dir.path().join("dot-only-stall.jsonl");
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock server");
        let addr = listener.local_addr().expect("local_addr");
        let server_stop = Arc::new(AtomicBool::new(false));
        let server_stop_bg = Arc::clone(&server_stop);

        listener
            .set_nonblocking(true)
            .expect("set_nonblocking listener");

        let base_s = unix_now_ns() / 1_000_000_000;
        let line1_s = base_s.saturating_sub(1);
        let line2_s = base_s;

        let server = thread::spawn(move || {
            while !server_stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut conn, _)) => {
                        let _ = conn.set_read_timeout(Some(Duration::from_millis(500)));
                        let mut req = [0u8; 512];
                        let _ = conn.read(&mut req);
                        let resp = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n\
                             r {line1_s} gw=1010 modem=3100\n\
                             r {line2_s} gw=1015 modem=3120\n"
                        );
                        let _ = conn.write_all(resp.as_bytes());
                        let _ = conn.flush();
                        while !server_stop_bg.load(Ordering::Relaxed) {
                            thread::sleep(Duration::from_millis(15));
                            if conn.write_all(b".\n").is_err() || conn.flush().is_err() {
                                break;
                            }
                        }
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        let shutdown = Arc::new(AtomicBool::new(false));
        let shutdown_bg = Arc::clone(&shutdown);
        let opts = WatchLadderOptions {
            url: format!("http://{addr}/ladder/live"),
            out_path: out_path.clone(),
            heartbeat_interval: Duration::from_millis(100),
            freshness_deadline: DEFAULT_STALE_TIMEOUT,
            ..Default::default()
        };
        let watcher = thread::spawn(move || run_watch_ladder(opts, shutdown_bg));

        assert!(
            wait_for_records(&out_path, Duration::from_secs(5), |recs| {
                recs.iter()
                    .filter(|r| {
                        r["reason"].as_str() == Some("stalled")
                            && r["lines_since_last_heartbeat"].as_u64().unwrap_or(0) > 0
                    })
                    .count()
                    >= 2
            }),
            "expected >=2 stalled heartbeats during keepalive-dot-only stream"
        );

        shutdown.store(true, Ordering::Relaxed);
        let summary = watcher.join().expect("join watcher").expect("watcher ok");
        server_stop.store(true, Ordering::Relaxed);
        server.join().expect("join server");

        assert!(summary.stale_heartbeats_written >= 2);
        assert_eq!(summary.backlog_heartbeats_written, 0);
        let records = read_jsonl_records(&out_path);
        assert_eq!(records[0]["reason"].as_str(), Some("connect"));
        assert_eq!(records[0]["stream_health"].as_str(), Some("unproven"));

        let stalled: Vec<&serde_json::Value> = records
            .iter()
            .filter(|r| r["reason"].as_str() == Some("stalled"))
            .collect();
        assert!(stalled.len() >= 2);
        let mut stalled_with_dots = 0usize;
        for r in &stalled {
            assert_eq!(r["stream_health"].as_str(), Some("stalled"));
            assert_eq!(r["source_advances_since_last_heartbeat"].as_u64(), Some(0));
            if r["lines_since_last_heartbeat"].as_u64().unwrap_or(0) > 0 {
                stalled_with_dots += 1;
            }
        }
        assert!(
            stalled_with_dots >= 2,
            "expected >=2 stalled heartbeats with dot keepalives incrementing lines_since_last_heartbeat (got {stalled_with_dots}): {stalled:?}"
        );

        let first_stalled_idx = records
            .iter()
            .position(|r| r["reason"].as_str() == Some("stalled"))
            .unwrap();
        assert!(
            records[first_stalled_idx..]
                .iter()
                .all(|r| r["reason"].as_str() != Some("periodic")),
            "dot-only keepalives must never emit periodic heartbeats: {records:?}"
        );
    }

    #[test]
    fn healthy_advancing_stream_emits_only_active_periodic_heartbeats() {
        use std::net::TcpListener;

        let dir = tempfile::TempDir::new().expect("tempdir");
        let out_path = dir.path().join("healthy-stream.jsonl");
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock server");
        let addr = listener.local_addr().expect("local_addr");
        let server_stop = Arc::new(AtomicBool::new(false));
        let server_stop_bg = Arc::clone(&server_stop);

        listener
            .set_nonblocking(true)
            .expect("set_nonblocking listener");

        let server = thread::spawn(move || {
            while !server_stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut conn, _)) => {
                        let _ = conn.set_read_timeout(Some(Duration::from_millis(500)));
                        let mut req = [0u8; 512];
                        let _ = conn.read(&mut req);
                        let _ = conn.write_all(
                            b"HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n",
                        );
                        let _ = conn.flush();
                        let mut last_ms = 0u64;
                        while !server_stop_bg.load(Ordering::Relaxed) {
                            let now_ms = (unix_now_ns() / 1_000_000).max(last_ms.saturating_add(1));
                            last_ms = now_ms;
                            let line = format!("q {now_ms} gw=1010 modem=3100\n");
                            if conn.write_all(line.as_bytes()).is_err() || conn.flush().is_err() {
                                break;
                            }
                            thread::sleep(Duration::from_millis(15));
                        }
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        let shutdown = Arc::new(AtomicBool::new(false));
        let shutdown_bg = Arc::clone(&shutdown);
        let opts = WatchLadderOptions {
            url: format!("http://{addr}/ladder/live"),
            out_path: out_path.clone(),
            heartbeat_interval: Duration::from_millis(250),
            freshness_deadline: Duration::from_millis(1500),
            ..Default::default()
        };
        let watcher = thread::spawn(move || run_watch_ladder(opts, shutdown_bg));

        assert!(
            wait_for_records(&out_path, Duration::from_secs(5), |recs| {
                recs.iter()
                    .filter(|r| r["reason"].as_str() == Some("periodic"))
                    .count()
                    >= 3
            }),
            "expected >=3 periodic heartbeats on healthy advancing stream"
        );

        shutdown.store(true, Ordering::Relaxed);
        let summary = watcher.join().expect("join watcher").expect("watcher ok");
        server_stop.store(true, Ordering::Relaxed);
        server.join().expect("join server");

        assert_eq!(summary.stale_heartbeats_written, 0);
        assert_eq!(summary.backlog_heartbeats_written, 0);
        let records = read_jsonl_records(&out_path);
        assert_eq!(records[0]["reason"].as_str(), Some("connect"));
        assert_eq!(records[0]["stream_health"].as_str(), Some("unproven"));
        assert!(
            records.iter().all(|r| {
                r["reason"].as_str() != Some("stalled") && r["reason"].as_str() != Some("backlog")
            }),
            "healthy stream must not emit stalled or backlog heartbeats: {records:?}"
        );
        let periodic: Vec<&serde_json::Value> = records
            .iter()
            .filter(|r| r["reason"].as_str() == Some("periodic"))
            .collect();
        assert!(periodic.len() >= 3);
        for r in &periodic {
            assert_eq!(r["stream_health"].as_str(), Some("active"));
            assert!(
                r["source_advances_since_last_heartbeat"]
                    .as_u64()
                    .unwrap_or(0)
                    >= 1
            );
            assert!(r["lines_since_last_heartbeat"].as_u64().unwrap_or(0) >= 1);
            assert!(
                r["source_age_secs"]
                    .as_f64()
                    .is_some_and(|age| age.abs() <= 30.0)
            );
        }
        assert_eq!(
            records.last().unwrap()["stream_health"].as_str(),
            Some("active")
        );
    }

    #[test]
    fn stream_recovers_from_stalled_to_periodic_when_markers_resume() {
        use std::net::TcpListener;

        let dir = tempfile::TempDir::new().expect("tempdir");
        let out_path = dir.path().join("recovery-stream.jsonl");
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock server");
        let addr = listener.local_addr().expect("local_addr");
        let server_stop = Arc::new(AtomicBool::new(false));
        let server_stop_bg = Arc::clone(&server_stop);
        let resume_stream = Arc::new(AtomicBool::new(false));
        let resume_stream_bg = Arc::clone(&resume_stream);

        listener
            .set_nonblocking(true)
            .expect("set_nonblocking listener");

        let server = thread::spawn(move || {
            while !server_stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut conn, _)) => {
                        let _ = conn.set_read_timeout(Some(Duration::from_millis(500)));
                        let mut req = [0u8; 512];
                        let _ = conn.read(&mut req);
                        let start_ms = unix_now_ns() / 1_000_000;
                        let init_resp = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n\
                             q {start_ms} gw=1010 modem=3100\n"
                        );
                        let _ = conn.write_all(init_resp.as_bytes());
                        let _ = conn.flush();

                        // Hold silently until test observes stalled heartbeats.
                        while !resume_stream_bg.load(Ordering::Relaxed)
                            && !server_stop_bg.load(Ordering::Relaxed)
                        {
                            thread::sleep(Duration::from_millis(15));
                        }

                        // Resume emitting advancing current markers on the same connection.
                        let mut last_ms = start_ms;
                        while !server_stop_bg.load(Ordering::Relaxed) {
                            let now_ms = (unix_now_ns() / 1_000_000).max(last_ms.saturating_add(1));
                            last_ms = now_ms;
                            let line = format!("q {now_ms} gw=1010 modem=3100\n");
                            if conn.write_all(line.as_bytes()).is_err() || conn.flush().is_err() {
                                break;
                            }
                            thread::sleep(Duration::from_millis(15));
                        }
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        let shutdown = Arc::new(AtomicBool::new(false));
        let shutdown_bg = Arc::clone(&shutdown);
        let opts = WatchLadderOptions {
            url: format!("http://{addr}/ladder/live"),
            out_path: out_path.clone(),
            heartbeat_interval: Duration::from_millis(150),
            freshness_deadline: Duration::from_millis(220),
            ..Default::default()
        };
        let watcher = thread::spawn(move || run_watch_ladder(opts, shutdown_bg));

        // Phase 1: wait for stalled heartbeats during silence.
        assert!(
            wait_for_records(&out_path, Duration::from_secs(5), |recs| {
                recs.iter()
                    .filter(|r| r["reason"].as_str() == Some("stalled"))
                    .count()
                    >= 2
            }),
            "expected >=2 stalled heartbeats before resuming stream"
        );

        // Phase 2: resume advancing markers and wait for a recovered "periodic" heartbeat.
        resume_stream.store(true, Ordering::Relaxed);
        assert!(
            wait_for_records(&out_path, Duration::from_secs(5), |recs| {
                if let Some(first_stalled) = recs
                    .iter()
                    .position(|r| r["reason"].as_str() == Some("stalled"))
                {
                    recs[first_stalled + 1..]
                        .iter()
                        .any(|r| r["reason"].as_str() == Some("periodic"))
                } else {
                    false
                }
            }),
            "expected periodic heartbeat recovery after markers resumed"
        );

        shutdown.store(true, Ordering::Relaxed);
        let summary = watcher.join().expect("join watcher").expect("watcher ok");
        server_stop.store(true, Ordering::Relaxed);
        server.join().expect("join server");

        assert_eq!(summary.conn_gen, 1);
        assert!(summary.stale_heartbeats_written >= 2);
        assert_eq!(summary.backlog_heartbeats_written, 0);

        let records = read_jsonl_records(&out_path);
        assert_eq!(records[0]["reason"].as_str(), Some("connect"));
        assert_eq!(records[0]["stream_health"].as_str(), Some("unproven"));
        let first_stalled_idx = records
            .iter()
            .position(|r| r["reason"].as_str() == Some("stalled"))
            .expect("stalled record");
        let recovered = records[first_stalled_idx + 1..]
            .iter()
            .find(|r| r["reason"].as_str() == Some("periodic"))
            .expect("recovered periodic record after stall");
        assert_eq!(recovered["stream_health"].as_str(), Some("active"));
        assert!(
            recovered["source_advances_since_last_heartbeat"]
                .as_u64()
                .unwrap_or(0)
                >= 1
        );
        assert_eq!(
            records.last().unwrap()["stream_health"].as_str(),
            Some("active")
        );
    }

    #[test]
    fn old_backlog_advancing_timestamps_flag_backlog_not_periodic() {
        use std::net::TcpListener;

        let dir = tempfile::TempDir::new().expect("tempdir");
        let out_path = dir.path().join("old-backlog.jsonl");
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock server");
        let addr = listener.local_addr().expect("local_addr");
        let server_stop = Arc::new(AtomicBool::new(false));
        let server_stop_bg = Arc::clone(&server_stop);

        listener
            .set_nonblocking(true)
            .expect("set_nonblocking listener");

        let server = thread::spawn(move || {
            while !server_stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut conn, _)) => {
                        let _ = conn.set_read_timeout(Some(Duration::from_millis(500)));
                        let mut req = [0u8; 512];
                        let _ = conn.read(&mut req);
                        let _ = conn.write_all(
                            b"HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n",
                        );
                        let _ = conn.flush();
                        let base_s = (unix_now_ns() / 1_000_000_000).saturating_sub(3600);
                        let mut i = 0u64;
                        while !server_stop_bg.load(Ordering::Relaxed) {
                            let ts = base_s + i;
                            let line = format!("r {ts} gw=1010 modem=3100\n");
                            if conn.write_all(line.as_bytes()).is_err() || conn.flush().is_err() {
                                break;
                            }
                            i += 1;
                            thread::sleep(Duration::from_millis(40));
                        }
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        let shutdown = Arc::new(AtomicBool::new(false));
        let shutdown_bg = Arc::clone(&shutdown);
        let opts = WatchLadderOptions {
            url: format!("http://{addr}/ladder/live"),
            out_path: out_path.clone(),
            heartbeat_interval: Duration::from_millis(100),
            freshness_deadline: Duration::from_millis(150),
            max_source_age: Duration::from_secs(30),
            ..Default::default()
        };
        let watcher = thread::spawn(move || run_watch_ladder(opts, shutdown_bg));

        assert!(
            wait_for_records(&out_path, Duration::from_secs(5), |recs| {
                recs.iter()
                    .filter(|r| r["reason"].as_str() == Some("backlog"))
                    .count()
                    >= 2
            }),
            "expected >=2 backlog heartbeats for ~1h-old advancing stream"
        );

        shutdown.store(true, Ordering::Relaxed);
        let summary = watcher.join().expect("join watcher").expect("watcher ok");
        server_stop.store(true, Ordering::Relaxed);
        server.join().expect("join server");

        assert_eq!(summary.conn_gen, 1);
        assert!(summary.backlog_heartbeats_written >= 2);

        let records = read_jsonl_records(&out_path);
        assert_eq!(records[0]["reason"].as_str(), Some("connect"));
        assert_eq!(records[0]["stream_health"].as_str(), Some("unproven"));
        assert!(records[0].get("source_age_secs").is_none());

        // ZERO "periodic" records may appear while timestamps are ~1h behind wall clock.
        assert!(
            records
                .iter()
                .all(|r| r["reason"].as_str() != Some("periodic")),
            "old backlog stream must never emit periodic heartbeats: {records:?}"
        );

        let backlog: Vec<&serde_json::Value> = records
            .iter()
            .filter(|r| r["reason"].as_str() == Some("backlog"))
            .collect();
        assert!(backlog.len() >= 2);
        assert_eq!(backlog.len() as u64, summary.backlog_heartbeats_written);
        for r in &backlog {
            assert_eq!(r["stream_health"].as_str(), Some("backlog"));
            assert!(
                r["source_advances_since_last_heartbeat"]
                    .as_u64()
                    .unwrap_or(0)
                    >= 1
            );
            assert!(
                r["source_age_secs"]
                    .as_f64()
                    .is_some_and(|age| age >= 3500.0),
                "expected source_age_secs >= 3500.0, got {r:?}"
            );
        }

        let shutdown_rec = records.last().unwrap();
        assert_eq!(shutdown_rec["reason"].as_str(), Some("shutdown"));
        assert_ne!(shutdown_rec["stream_health"].as_str(), Some("active"));
    }

    #[test]
    fn future_skew_and_catchup_transition_from_backlog_to_periodic() {
        use std::net::TcpListener;

        let dir = tempfile::TempDir::new().expect("tempdir");
        let out_path = dir.path().join("future-skew-catchup.jsonl");
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock server");
        let addr = listener.local_addr().expect("local_addr");
        let server_stop = Arc::new(AtomicBool::new(false));
        let server_stop_bg = Arc::clone(&server_stop);
        let switch_to_current = Arc::new(AtomicBool::new(false));
        let switch_to_current_bg = Arc::clone(&switch_to_current);

        listener
            .set_nonblocking(true)
            .expect("set_nonblocking listener");

        let server = thread::spawn(move || {
            while !server_stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut conn, _)) => {
                        let _ = conn.set_read_timeout(Some(Duration::from_millis(500)));
                        let mut req = [0u8; 512];
                        let _ = conn.read(&mut req);
                        let _ = conn.write_all(
                            b"HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n",
                        );
                        let _ = conn.flush();

                        // Phase 1: future-skewed `r` timestamps (~1 hour ahead of local wall clock).
                        let base_future_s = (unix_now_ns() / 1_000_000_000) + 3600;
                        let mut i = 0u64;
                        while !switch_to_current_bg.load(Ordering::Relaxed)
                            && !server_stop_bg.load(Ordering::Relaxed)
                        {
                            let ts = base_future_s + i;
                            let line = format!("r {ts} gw=1010 modem=3100\n");
                            if conn.write_all(line.as_bytes()).is_err() || conn.flush().is_err() {
                                break;
                            }
                            i += 1;
                            thread::sleep(Duration::from_millis(15));
                        }

                        // Phase 2: switch to current `q` millisecond UTC timestamps.
                        let mut last_ms = 0u64;
                        while !server_stop_bg.load(Ordering::Relaxed) {
                            let now_ms = (unix_now_ns() / 1_000_000).max(last_ms.saturating_add(1));
                            last_ms = now_ms;
                            let line = format!("q {now_ms} gw=1010 modem=3100\n");
                            if conn.write_all(line.as_bytes()).is_err() || conn.flush().is_err() {
                                break;
                            }
                            thread::sleep(Duration::from_millis(15));
                        }
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        let shutdown = Arc::new(AtomicBool::new(false));
        let shutdown_bg = Arc::clone(&shutdown);
        let opts = WatchLadderOptions {
            url: format!("http://{addr}/ladder/live"),
            out_path: out_path.clone(),
            heartbeat_interval: Duration::from_millis(150),
            freshness_deadline: Duration::from_millis(1000),
            max_source_age: Duration::from_secs(30),
            ..Default::default()
        };
        let watcher = thread::spawn(move || run_watch_ladder(opts, shutdown_bg));

        // Phase 1: wait for >=2 future-skewed "backlog" heartbeats.
        assert!(
            wait_for_records(&out_path, Duration::from_secs(5), |recs| {
                recs.iter()
                    .filter(|r| r["reason"].as_str() == Some("backlog"))
                    .count()
                    >= 2
            }),
            "expected >=2 backlog heartbeats during future-skewed phase"
        );

        // Phase 2: switch mock to current millisecond timestamps and wait for "periodic" recovery.
        switch_to_current.store(true, Ordering::Relaxed);
        assert!(
            wait_for_records(&out_path, Duration::from_secs(5), |recs| {
                if let Some(first_backlog) = recs
                    .iter()
                    .position(|r| r["reason"].as_str() == Some("backlog"))
                {
                    recs[first_backlog + 1..]
                        .iter()
                        .filter(|r| r["reason"].as_str() == Some("periodic"))
                        .count()
                        >= 2
                } else {
                    false
                }
            }),
            "expected clean transition from backlog to periodic after switching to current timestamps"
        );

        shutdown.store(true, Ordering::Relaxed);
        let summary = watcher.join().expect("join watcher").expect("watcher ok");
        server_stop.store(true, Ordering::Relaxed);
        server.join().expect("join server");

        assert_eq!(summary.conn_gen, 1);
        assert!(summary.backlog_heartbeats_written >= 2);

        let records = read_jsonl_records(&out_path);
        assert_eq!(records[0]["reason"].as_str(), Some("connect"));
        assert_eq!(records[0]["stream_health"].as_str(), Some("unproven"));

        let first_backlog_idx = records
            .iter()
            .position(|r| r["reason"].as_str() == Some("backlog"))
            .expect("backlog record");
        assert!(
            records[..first_backlog_idx]
                .iter()
                .all(|r| r["reason"].as_str() != Some("periodic")),
            "no periodic record may appear before future-skew backlog resolves: {records:?}"
        );

        let backlog: Vec<&serde_json::Value> = records
            .iter()
            .filter(|r| r["reason"].as_str() == Some("backlog"))
            .collect();
        assert!(backlog.len() >= 2);
        for r in &backlog {
            assert_eq!(r["stream_health"].as_str(), Some("backlog"));
            assert!(
                r["source_age_secs"]
                    .as_f64()
                    .is_some_and(|age| age <= -3500.0),
                "expected negative future-skew source_age_secs <= -3500.0, got {r:?}"
            );
        }

        let recovered_periodic: Vec<&serde_json::Value> = records[first_backlog_idx + 1..]
            .iter()
            .filter(|r| r["reason"].as_str() == Some("periodic"))
            .collect();
        assert!(recovered_periodic.len() >= 2);
        for r in &recovered_periodic {
            assert_eq!(r["stream_health"].as_str(), Some("active"));
            assert!(
                r["source_advances_since_last_heartbeat"]
                    .as_u64()
                    .unwrap_or(0)
                    >= 1
            );
            assert!(
                r["source_age_secs"]
                    .as_f64()
                    .is_some_and(|age| age.abs() <= 30.0),
                "expected current source_age_secs within +-30s, got {r:?}"
            );
        }

        let shutdown_rec = records.last().unwrap();
        assert_eq!(shutdown_rec["reason"].as_str(), Some("shutdown"));
        assert_eq!(shutdown_rec["stream_health"].as_str(), Some("active"));
    }
}
