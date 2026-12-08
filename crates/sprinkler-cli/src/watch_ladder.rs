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
    DEFAULT_TYPE_B_THRESHOLD_US, DEFAULT_VOID_LOW_US, HoldClass, classify_hold_us, should_bookmark,
};

use crate::time::format_utc_rfc3339;

/// Default local Ladder live-stream URL (loopback only).
pub const DEFAULT_LADDER_URL: &str = "http://127.0.0.1:7070/ladder/live";

/// Default minimum hold peak (ms) to bookmark (`250 ms` = upper edge of Type A).
pub const DEFAULT_THRESHOLD_MS: f64 = 250.0;

/// Default deduplication cooldown (seconds) between consecutive bookmarks.
pub const DEFAULT_COOLDOWN_SECS: u64 = 10;

#[derive(Debug, Clone)]
pub struct WatchLadderOptions {
    pub url: String,
    pub out_path: PathBuf,
    pub threshold_ms: f64,
    pub cooldown_secs: u64,
    pub void_low_us: u64,
    pub type_b_threshold_us: u64,
    pub include_download: bool,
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
    pub utc: String,
    pub unix_ns: u64,
    pub hold_class: &'static str,
    pub peak_ms: f64,
    pub duration_ms: f64,
    pub settled: bool,
    pub direction: &'static str,
    pub servers: String,
    pub raw_line: String,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct WatchSummary {
    pub url: String,
    pub out_path: String,
    pub lines_read: u64,
    pub holds_seen: u64,
    pub bookmarks_written: u64,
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

pub fn hold_class_label(class: HoldClass) -> &'static str {
    match class {
        HoldClass::TypeA => "TypeA",
        HoldClass::BimodalVoid => "BimodalVoid",
        HoldClass::TypeB => "TypeB",
    }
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

    let mut out_file = OpenOptions::new()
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

    let mut last_bookmark_unix_ns: u64 = 0;
    let mut backoff = opts.initial_backoff.max(Duration::from_millis(50));
    let max_backoff = opts.max_backoff.max(backoff);

    while !shutdown.load(Ordering::Relaxed) {
        match connect_and_stream(
            &parsed_url,
            &opts,
            threshold_us,
            cooldown_ns,
            &mut last_bookmark_unix_ns,
            &mut out_file,
            &mut summary,
            &shutdown,
        ) {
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

    out_file
        .flush()
        .map_err(|e| format!("failed flushing bookmark file: {e}"))?;
    out_file
        .sync_data()
        .map_err(|e| format!("failed syncing bookmark file: {e}"))?;

    Ok(summary)
}

#[allow(clippy::too_many_arguments)]
fn connect_and_stream(
    url: &ParsedHttpUrl,
    opts: &WatchLadderOptions,
    threshold_us: u64,
    cooldown_ns: u64,
    last_bookmark_unix_ns: &mut u64,
    out_file: &mut File,
    summary: &mut WatchSummary,
    shutdown: &AtomicBool,
) -> Result<bool, String> {
    let addr = resolve_socket_addr(&url.host, url.port)?;
    let mut stream = TcpStream::connect_timeout(&addr, Duration::from_secs(3))
        .map_err(|e| format!("connect {addr}: {e}"))?;
    stream
        .set_read_timeout(Some(Duration::from_millis(250)))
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
    read_line_interruptible(&mut reader, &mut status_line, shutdown)?;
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
        let n = read_line_interruptible(&mut reader, &mut hdr, shutdown)?;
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

    let mut handle_line = |line: &str| -> Result<(), String> {
        summary.lines_read = summary.lines_read.saturating_add(1);
        let Some(ev) = parse_ladder_hold_line(line) else {
            return Ok(());
        };
        if !opts.include_download && ev.direction != HoldDirection::Upload {
            return Ok(());
        }
        summary.holds_seen = summary.holds_seen.saturating_add(1);
        if !should_bookmark(
            ev.unix_ns,
            *last_bookmark_unix_ns,
            cooldown_ns,
            ev.peak_us,
            threshold_us,
        ) {
            return Ok(());
        }

        let class = classify_hold_us(ev.peak_us, opts.type_b_threshold_us, opts.void_low_us);
        let record = BookmarkRecord {
            utc: format_utc_rfc3339(ev.unix_ns),
            unix_ns: ev.unix_ns,
            hold_class: hold_class_label(class),
            peak_ms: (ev.peak_us as f64) / 1000.0,
            duration_ms: ev.duration_ms as f64,
            settled: ev.settled,
            direction: ev.direction.as_str(),
            servers: ev.servers,
            raw_line: ev.raw_line,
        };
        let encoded = serde_json::to_string(&record)
            .map_err(|e| format!("failed to serialize bookmark: {e}"))?;
        writeln!(out_file, "{encoded}").map_err(|e| format!("failed writing bookmark: {e}"))?;
        out_file
            .flush()
            .map_err(|e| format!("failed flushing bookmark: {e}"))?;
        out_file
            .sync_data()
            .map_err(|e| format!("failed syncing bookmark: {e}"))?;
        *last_bookmark_unix_ns = ev.unix_ns;
        summary.bookmarks_written = summary.bookmarks_written.saturating_add(1);
        Ok(())
    };

    if chunked {
        stream_chunked_lines(&mut reader, shutdown, &mut handle_line)?;
    } else {
        stream_plain_lines(&mut reader, shutdown, &mut handle_line)?;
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

fn read_line_interruptible<R: BufRead>(
    reader: &mut R,
    buf: &mut String,
    shutdown: &AtomicBool,
) -> Result<usize, String> {
    buf.clear();
    loop {
        if shutdown.load(Ordering::Relaxed) {
            return Ok(0);
        }
        match reader.read_line(buf) {
            Ok(n) => return Ok(n),
            Err(e) if e.kind() == ErrorKind::WouldBlock || e.kind() == ErrorKind::TimedOut => {
                continue;
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("read error: {e}")),
        }
    }
}

fn read_exact_interruptible<R: Read>(
    reader: &mut R,
    mut buf: &mut [u8],
    shutdown: &AtomicBool,
) -> Result<bool, String> {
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
    on_line: &mut F,
) -> Result<(), String>
where
    F: FnMut(&str) -> Result<(), String>,
{
    let mut line = String::new();
    loop {
        let n = read_line_interruptible(reader, &mut line, shutdown)?;
        if n == 0 {
            return Ok(());
        }
        on_line(&line)?;
    }
}

fn stream_chunked_lines<R: BufRead, F>(
    reader: &mut R,
    shutdown: &AtomicBool,
    on_line: &mut F,
) -> Result<(), String>
where
    F: FnMut(&str) -> Result<(), String>,
{
    let mut size_line = String::new();
    let mut pending = Vec::<u8>::new();
    loop {
        let n = read_line_interruptible(reader, &mut size_line, shutdown)?;
        if n == 0 {
            break;
        }
        let size_hex = size_line.trim().split(';').next().unwrap_or("").trim();
        let chunk_len = usize::from_str_radix(size_hex, 16)
            .map_err(|_| format!("invalid HTTP chunk size '{size_hex}'"))?;
        if chunk_len == 0 {
            // Drain trailing CRLF / trailers if present.
            let _ = read_line_interruptible(reader, &mut size_line, shutdown);
            break;
        }
        let mut chunk = vec![0u8; chunk_len];
        if !read_exact_interruptible(reader, &mut chunk, shutdown)? {
            break;
        }
        // Consume trailing CRLF after chunk payload.
        let mut crlf = [0u8; 2];
        if !read_exact_interruptible(reader, &mut crlf, shutdown)? {
            break;
        }

        pending.extend_from_slice(&chunk);
        while let Some(pos) = pending.iter().position(|&b| b == b'\n') {
            let line_bytes: Vec<u8> = pending.drain(..=pos).collect();
            let line = String::from_utf8_lossy(&line_bytes);
            on_line(&line)?;
        }
    }
    if !pending.is_empty() && !shutdown.load(Ordering::Relaxed) {
        let line = String::from_utf8_lossy(&pending);
        on_line(&line)?;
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
        "watch-ladder stopped: url={} out={} lines={} holds={} bookmarks={} reconnects={}",
        summary.url,
        summary.out_path,
        summary.lines_read,
        summary.holds_seen,
        summary.bookmarks_written,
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
        stream_chunked_lines(&mut cursor, &shutdown, &mut |l| {
            lines.push(l.trim_end().to_string());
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
}
