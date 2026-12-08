use std::collections::HashSet;
use std::fs::File;
use std::io::{self, BufWriter, Write};
use std::net::{SocketAddr, UdpSocket};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use serde::Serialize;

use crate::pacer::{GapHistogram, GapRing};
use crate::qos::{compute_cpu_pct, elevate_thread_qos, thread_cpu_time_ns};
use crate::time::{format_utc_rfc3339, unix_now_ns};
use crate::wire::decode_stamped;

/// Lock-free live counters updated by the sink RX thread for live TUI dashboards.
#[derive(Debug, Default)]
pub struct LiveSinkStats {
    pub received: AtomicU64,
    pub missing: AtomicU64,
    pub out_of_order: AtomicU64,
    pub size_mismatches: AtomicU64,
    pub invalid_magic: AtomicU64,
    pub rx_long_gaps: AtomicU64,
    pub max_rx_gap_ns: AtomicU64,
    pub last_rx_gap_ns: AtomicU64,
    pub recent_rx_gaps_us: GapRing,
}

impl LiveSinkStats {
    #[inline]
    pub fn update_max_rx_gap(&self, gap_ns: u64) {
        let mut current = self.max_rx_gap_ns.load(Ordering::Relaxed);
        while gap_ns > current {
            match self.max_rx_gap_ns.compare_exchange_weak(
                current,
                gap_ns,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => break,
                Err(actual) => current = actual,
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct SinkOptions {
    pub bind: SocketAddr,
    pub duration: Option<Duration>,
    pub expect_interval: Option<Duration>,
    pub expect_bytes: Option<usize>,
    pub expect_stamped: bool,
    pub long_gap_multiplier: f64,
    pub max_long_gap_pct: f64,
    pub max_loss_pct: f64,
    pub event_log_path: Option<PathBuf>,
    pub multi_session: bool,
}

impl Default for SinkOptions {
    fn default() -> Self {
        Self {
            bind: "127.0.0.1:54321".parse().unwrap(),
            duration: None,
            expect_interval: None,
            expect_bytes: None,
            expect_stamped: false,
            long_gap_multiplier: 2.0,
            max_long_gap_pct: 1.0,
            max_loss_pct: 0.0,
            event_log_path: None,
            multi_session: false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SinkEventKind {
    SessionReset,
    MissingSeq,
    LateRecovery,
    RxLongGap,
    RxBurst,
}

/// Zero-allocation event passed from the RX hot loop to the background event logger.
#[derive(Debug, Clone, Copy)]
struct SinkEventRaw {
    kind: SinkEventKind,
    t_ns: u64,
    unix_ns: u64,
    seq: Option<u64>,
    tx_ns: Option<u64>,
    from_seq: Option<u64>,
    to_seq: Option<u64>,
    missing_count: Option<u64>,
    recovered_missing: Option<bool>,
    rx_gap_us: Option<f64>,
    tx_gap_us: Option<f64>,
    burst_count: Option<u64>,
    burst_span_us: Option<f64>,
    tx_span_us: Option<f64>,
}

/// Structured JSONL event written by `sprinkler sink --event-log`.
#[derive(Debug, Clone, Serialize)]
pub struct SinkEventRecord {
    pub event: SinkEventKind,
    pub t_ns: u64,
    pub unix_ns: u64,
    pub utc: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub seq: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tx_ns: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub from_seq: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub to_seq: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub missing_count: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub recovered_missing: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rx_gap_us: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tx_gap_us: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub burst_count: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub burst_span_us: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tx_span_us: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct SinkSummary {
    pub started_at_utc: String,
    pub started_at_unix_ns: u64,
    pub ended_at_utc: String,
    pub ended_at_unix_ns: u64,
    pub bind: SocketAddr,
    pub qos_elevated: bool,
    pub rx_cpu_pct: Option<f64>,
    pub received: u64,
    pub missing: u64,
    pub out_of_order: u64,
    pub size_mismatches: u64,
    pub invalid_magic: u64,
    pub tx_gap_p50_us: f64,
    pub tx_gap_p99_us: f64,
    pub tx_gap_p999_us: f64,
    pub tx_gap_max_us: f64,
    pub rx_gap_p50_us: f64,
    pub rx_gap_p99_us: f64,
    pub rx_gap_p999_us: f64,
    pub rx_gap_max_us: f64,
    pub rx_long_gaps: u64,
    pub rx_long_gap_pct: f64,
    pub loss_pct: f64,
    pub session_resets: u64,
    pub event_log_entries: Option<u64>,
    pub passed: bool,
    pub failures: Vec<String>,
}

impl SinkSummary {
    pub fn format_human(&self) -> String {
        let status = if self.passed { "PASS" } else { "FAIL" };
        let mut out = format!(
            "sink [{status}] bind={bind} started={started}: received={recv}, missing={miss} ({loss:.3}%), out_of_order={ooo}, size_mismatches={sm}, invalid_magic={im}\n\
             tx_gap_us: p50={tx50:.1}, p99={tx99:.1}, p999={tx999:.1}, max={txmax:.1}\n\
             rx_gap_us: p50={rx50:.1}, p99={rx99:.1}, p999={rx999:.1}, max={rxmax:.1}, rx_long_gaps={rxl} ({rxlp:.3}%)",
            bind = self.bind,
            started = self.started_at_utc,
            recv = self.received,
            miss = self.missing,
            loss = self.loss_pct,
            ooo = self.out_of_order,
            sm = self.size_mismatches,
            im = self.invalid_magic,
            tx50 = self.tx_gap_p50_us,
            tx99 = self.tx_gap_p99_us,
            tx999 = self.tx_gap_p999_us,
            txmax = self.tx_gap_max_us,
            rx50 = self.rx_gap_p50_us,
            rx99 = self.rx_gap_p99_us,
            rx999 = self.rx_gap_p999_us,
            rxmax = self.rx_gap_max_us,
            rxl = self.rx_long_gaps,
            rxlp = self.rx_long_gap_pct,
        );
        if let Some(entries) = self.event_log_entries {
            out.push_str(&format!("\nevent_log: {} entries flushed", entries));
        }
        if !self.failures.is_empty() {
            out.push_str("\nfailures:");
            for f in &self.failures {
                out.push_str(&format!("\n  - {}", f));
            }
        }
        out
    }
}

#[derive(Debug, Serialize)]
struct SinkEventSummaryLine<'a> {
    summary: &'a SinkSummary,
}

struct EventLoggerHandle {
    tx: mpsc::Sender<SinkEventRaw>,
    summary_tx: mpsc::SyncSender<SinkSummary>,
    join: thread::JoinHandle<io::Result<u64>>,
}

fn spawn_event_logger(path: PathBuf) -> io::Result<EventLoggerHandle> {
    let file = File::create(&path)?;
    let (tx, rx) = mpsc::channel::<SinkEventRaw>();
    let (summary_tx, summary_rx) = mpsc::sync_channel::<SinkSummary>(1);

    let join = thread::Builder::new()
        .name("sprinkler-sink-log".to_string())
        .spawn(move || -> io::Result<u64> {
            let mut writer = BufWriter::new(file);
            let mut count: u64 = 0;
            let mut dirty = false;
            loop {
                match rx.recv_timeout(Duration::from_secs(1)) {
                    Ok(raw) => {
                        let rec = SinkEventRecord {
                            event: raw.kind,
                            t_ns: raw.t_ns,
                            unix_ns: raw.unix_ns,
                            utc: format_utc_rfc3339(raw.unix_ns),
                            seq: raw.seq,
                            tx_ns: raw.tx_ns,
                            from_seq: raw.from_seq,
                            to_seq: raw.to_seq,
                            missing_count: raw.missing_count,
                            recovered_missing: raw.recovered_missing,
                            rx_gap_us: raw.rx_gap_us,
                            tx_gap_us: raw.tx_gap_us,
                            burst_count: raw.burst_count,
                            burst_span_us: raw.burst_span_us,
                            tx_span_us: raw.tx_span_us,
                        };
                        serde_json::to_writer(&mut writer, &rec)
                            .map_err(|e| io::Error::other(e.to_string()))?;
                        writer.write_all(b"\n")?;
                        count += 1;
                        dirty = true;
                        if raw.kind == SinkEventKind::SessionReset {
                            writer.flush()?;
                            dirty = false;
                        }
                    }
                    Err(mpsc::RecvTimeoutError::Timeout) => {
                        if dirty {
                            writer.flush()?;
                            dirty = false;
                        }
                    }
                    Err(mpsc::RecvTimeoutError::Disconnected) => break,
                }
            }
            if let Ok(summary) = summary_rx.recv() {
                let line = SinkEventSummaryLine { summary: &summary };
                serde_json::to_writer(&mut writer, &line)
                    .map_err(|e| io::Error::other(e.to_string()))?;
                writer.write_all(b"\n")?;
            }
            writer.flush()?;
            Ok(count)
        })?;

    Ok(EventLoggerHandle {
        tx,
        summary_tx,
        join,
    })
}

/// Binds a synchronous `std::net::UdpSocket` for `sink` with a short read timeout
/// so shutdown signals and finite durations terminate promptly.
pub fn bind_sink_socket(bind: SocketAddr) -> io::Result<(UdpSocket, SocketAddr)> {
    let socket = UdpSocket::bind(bind)?;
    socket.set_read_timeout(Some(Duration::from_millis(20)))?;
    let local = socket.local_addr()?;
    Ok((socket, local))
}

/// Zero-allocation tracker for compressed release bursts (`rx_gap < 0.25 * expect_interval`).
#[derive(Debug, Default)]
struct BurstTracker {
    active: bool,
    from_seq: Option<u64>,
    to_seq: Option<u64>,
    count: u64,
    first_t_ns: u64,
    last_t_ns: u64,
    first_unix_ns: u64,
    first_tx_ns: Option<u64>,
    last_tx_ns: Option<u64>,
}

impl BurstTracker {
    fn flush(
        &mut self,
        etx: &Option<mpsc::Sender<SinkEventRaw>>,
        expected_events: &mut u64,
        event_send_failed: &mut bool,
    ) {
        if self.active
            && self.count >= 3
            && let Some(tx_ch) = etx
        {
            *expected_events += 1;
            let tx_span_us = match (self.first_tx_ns, self.last_tx_ns) {
                (Some(a), Some(b)) => Some(b.saturating_sub(a) as f64 / 1000.0),
                _ => None,
            };
            if tx_ch
                .send(SinkEventRaw {
                    kind: SinkEventKind::RxBurst,
                    t_ns: self.first_t_ns,
                    unix_ns: self.first_unix_ns,
                    seq: self.from_seq,
                    tx_ns: self.first_tx_ns,
                    from_seq: self.from_seq,
                    to_seq: self.to_seq,
                    missing_count: None,
                    recovered_missing: None,
                    rx_gap_us: None,
                    tx_gap_us: None,
                    burst_count: Some(self.count),
                    burst_span_us: Some(
                        self.last_t_ns.saturating_sub(self.first_t_ns) as f64 / 1000.0,
                    ),
                    tx_span_us,
                })
                .is_err()
            {
                *event_send_failed = true;
            }
        }
        *self = Self::default();
    }
}

/// Runs the synchronous UDP sink on an already-bound `UdpSocket`, updating `stats` lock-free.
///
/// Uses bounded stack `GapHistogram`s (zero per-packet heap allocations) so multi-hour
/// high-rate captures run in constant memory.
pub fn run_sink_on_socket_with_stats(
    socket: UdpSocket,
    opts: SinkOptions,
    shutdown: Arc<AtomicBool>,
    stats: Arc<LiveSinkStats>,
) -> io::Result<SinkSummary> {
    let qos_elevated = elevate_thread_qos();
    let local_addr = socket.local_addr()?;
    let event_logger = match &opts.event_log_path {
        Some(path) => Some(spawn_event_logger(path.clone())?),
        None => None,
    };
    let (event_tx, event_summary_tx, event_join) = match event_logger {
        Some(h) => (Some(h.tx), Some(h.summary_tx), Some(h.join)),
        None => (None, None, None),
    };

    let mut buf = [0u8; 2048];

    let mut received: u64 = 0;
    let mut missing: u64 = 0;
    let mut out_of_order: u64 = 0;
    let mut size_mismatches: u64 = 0;
    let mut invalid_magic: u64 = 0;

    let mut highest_seq: Option<u64> = None;
    let mut missing_seqs: HashSet<u64> = HashSet::new();
    let mut last_tx_ns: Option<u64> = None;
    let mut last_rx_time: Option<Instant> = None;

    let mut tx_gap_hist = GapHistogram::default();
    let mut rx_gap_hist = GapHistogram::default();
    let mut max_tx_gap_ns: u64 = 0;
    let mut max_rx_gap_ns: u64 = 0;
    let mut total_rx_gaps: u64 = 0;
    let mut rx_long_gaps: u64 = 0;
    let mut session_resets: u64 = 0;
    let mut expected_events: u64 = 0;
    let mut event_send_failed = false;

    let rx_long_gap_threshold_us = opts
        .expect_interval
        .map(|d| (d.as_nanos() as f64 / 1000.0) * opts.long_gap_multiplier);
    // Consecutive packets arriving closer than 25% of expected interval indicate compressed release bunching.
    let burst_gap_threshold_ns = opts
        .expect_interval
        .map(|d| ((d.as_nanos() as u64) / 4).max(1));

    let mut prev_pkt_seq: Option<u64> = None;
    let mut prev_pkt_tx_ns: Option<u64> = None;
    let mut prev_pkt_t_ns: u64 = 0;
    let mut prev_pkt_unix_ns: u64 = 0;
    let mut burst = BurstTracker::default();

    let started_at_unix_ns = unix_now_ns();
    let started_at_utc = format_utc_rfc3339(started_at_unix_ns);
    let cpu_start_ns = thread_cpu_time_ns();
    let start = Instant::now();
    let deadline = opts.duration.map(|d| start + d);

    loop {
        if shutdown.load(Ordering::Relaxed) {
            break;
        }
        if let Some(dl) = deadline
            && Instant::now() >= dl
        {
            break;
        }

        let (n, _peer) = match socket.recv_from(&mut buf) {
            Ok(v) => v,
            Err(e)
                if e.kind() == io::ErrorKind::WouldBlock
                    || e.kind() == io::ErrorKind::TimedOut
                    || e.kind() == io::ErrorKind::Interrupted =>
            {
                continue;
            }
            Err(e) => return Err(e),
        };

        let now = Instant::now();
        let t_ns = now.duration_since(start).as_nanos().min(u64::MAX as u128) as u64;
        let pkt_unix_ns = started_at_unix_ns.saturating_add(t_ns);
        received += 1;
        stats.received.store(received, Ordering::Relaxed);

        if let Some(expected) = opts.expect_bytes
            && n != expected
        {
            size_mismatches += 1;
            stats
                .size_mismatches
                .store(size_mismatches, Ordering::Relaxed);
        }

        let decoded = decode_stamped(&buf[..n]);
        let raw_rx_gap_ns = last_rx_time
            .map(|prev_rx| now.duration_since(prev_rx).as_nanos().min(u64::MAX as u128) as u64);
        let raw_rx_gap_us = raw_rx_gap_ns.map(|g| g as f64 / 1000.0);

        let is_session_reset = opts.multi_session
            && matches!(
                (decoded, highest_seq),
                (Some(hdr), Some(hi))
                    if (hdr.seq == 0 && (hi >= 64 || raw_rx_gap_ns.is_some_and(|g| g >= 2_000_000_000)))
                        || (raw_rx_gap_ns.is_some_and(|g| g >= 2_000_000_000)
                            && hdr.seq < hi
                            && last_tx_ns.is_some_and(|pt| hdr.tx_ns < pt))
            );

        if is_session_reset && let (Some(hdr), Some(hi)) = (decoded, highest_seq) {
            if burst.active {
                burst.flush(&event_tx, &mut expected_events, &mut event_send_failed);
            }
            session_resets += 1;
            highest_seq = Some(hdr.seq);
            missing_seqs.clear();
            last_tx_ns = Some(hdr.tx_ns);
            last_rx_time = Some(now);
            prev_pkt_seq = Some(hdr.seq);
            prev_pkt_tx_ns = Some(hdr.tx_ns);
            prev_pkt_t_ns = t_ns;
            prev_pkt_unix_ns = pkt_unix_ns;
            if let Some(ref etx) = event_tx {
                expected_events += 1;
                if etx
                    .send(SinkEventRaw {
                        kind: SinkEventKind::SessionReset,
                        t_ns,
                        unix_ns: pkt_unix_ns,
                        seq: Some(hdr.seq),
                        tx_ns: Some(hdr.tx_ns),
                        from_seq: Some(hi),
                        to_seq: None,
                        missing_count: None,
                        recovered_missing: None,
                        rx_gap_us: raw_rx_gap_us,
                        tx_gap_us: None,
                        burst_count: None,
                        burst_span_us: None,
                        tx_span_us: None,
                    })
                    .is_err()
                {
                    event_send_failed = true;
                }
            }
            continue;
        }

        let mut cur_rx_gap_ns: Option<u64> = None;
        let mut cur_rx_gap_us: Option<f64> = None;
        let mut is_rx_long_gap = false;
        if let Some(rx_gap_ns) = raw_rx_gap_ns {
            let rx_gap_us = rx_gap_ns as f64 / 1000.0;
            cur_rx_gap_ns = Some(rx_gap_ns);
            cur_rx_gap_us = Some(rx_gap_us);
            total_rx_gaps += 1;
            rx_gap_hist.record_ns(rx_gap_ns);
            if rx_gap_ns > max_rx_gap_ns {
                max_rx_gap_ns = rx_gap_ns;
            }
            stats.last_rx_gap_ns.store(rx_gap_ns, Ordering::Relaxed);
            stats.update_max_rx_gap(rx_gap_ns);
            stats.recent_rx_gaps_us.push(rx_gap_ns / 1000);
            if let Some(thresh) = rx_long_gap_threshold_us
                && rx_gap_us > thresh
            {
                rx_long_gaps += 1;
                is_rx_long_gap = true;
                stats.rx_long_gaps.store(rx_long_gaps, Ordering::Relaxed);
            }
        }
        last_rx_time = Some(now);

        let mut cur_seq: Option<u64> = None;
        let mut cur_tx_ns: Option<u64> = None;
        let mut cur_tx_gap_us: Option<f64> = None;

        if let Some(hdr) = decoded {
            cur_seq = Some(hdr.seq);
            cur_tx_ns = Some(hdr.tx_ns);
            match highest_seq {
                None => {
                    highest_seq = Some(hdr.seq);
                    last_tx_ns = Some(hdr.tx_ns);
                }
                Some(hi) => {
                    if hdr.seq == hi + 1 {
                        if let Some(prev_tx) = last_tx_ns {
                            let tx_gap_ns = hdr.tx_ns.saturating_sub(prev_tx);
                            tx_gap_hist.record_ns(tx_gap_ns);
                            if tx_gap_ns > max_tx_gap_ns {
                                max_tx_gap_ns = tx_gap_ns;
                            }
                            cur_tx_gap_us = Some(tx_gap_ns as f64 / 1000.0);
                        }
                        highest_seq = Some(hdr.seq);
                        last_tx_ns = Some(hdr.tx_ns);
                    } else if hdr.seq > hi + 1 {
                        let gap = hdr.seq - hi - 1;
                        missing += gap;
                        stats.missing.store(missing, Ordering::Relaxed);
                        if gap <= 1024 && missing_seqs.len() < 10_000 {
                            for s in (hi + 1)..hdr.seq {
                                missing_seqs.insert(s);
                            }
                        }
                        if let Some(prev_tx) = last_tx_ns {
                            let tx_gap_ns = hdr.tx_ns.saturating_sub(prev_tx);
                            tx_gap_hist.record_ns(tx_gap_ns);
                            if tx_gap_ns > max_tx_gap_ns {
                                max_tx_gap_ns = tx_gap_ns;
                            }
                            cur_tx_gap_us = Some(tx_gap_ns as f64 / 1000.0);
                        }
                        if let Some(ref etx) = event_tx {
                            expected_events += 1;
                            if etx
                                .send(SinkEventRaw {
                                    kind: SinkEventKind::MissingSeq,
                                    t_ns,
                                    unix_ns: pkt_unix_ns,
                                    seq: Some(hdr.seq),
                                    tx_ns: Some(hdr.tx_ns),
                                    from_seq: Some(hi + 1),
                                    to_seq: Some(hdr.seq - 1),
                                    missing_count: Some(gap),
                                    recovered_missing: None,
                                    rx_gap_us: cur_rx_gap_us,
                                    tx_gap_us: cur_tx_gap_us,
                                    burst_count: None,
                                    burst_span_us: None,
                                    tx_span_us: None,
                                })
                                .is_err()
                            {
                                event_send_failed = true;
                            }
                        }
                        highest_seq = Some(hdr.seq);
                        last_tx_ns = Some(hdr.tx_ns);
                    } else {
                        out_of_order += 1;
                        stats.out_of_order.store(out_of_order, Ordering::Relaxed);
                        let recovered = missing_seqs.remove(&hdr.seq);
                        if recovered {
                            missing = missing.saturating_sub(1);
                            stats.missing.store(missing, Ordering::Relaxed);
                        }
                        if let Some(ref etx) = event_tx {
                            expected_events += 1;
                            if etx
                                .send(SinkEventRaw {
                                    kind: SinkEventKind::LateRecovery,
                                    t_ns,
                                    unix_ns: pkt_unix_ns,
                                    seq: Some(hdr.seq),
                                    tx_ns: Some(hdr.tx_ns),
                                    from_seq: None,
                                    to_seq: None,
                                    missing_count: None,
                                    recovered_missing: Some(recovered),
                                    rx_gap_us: cur_rx_gap_us,
                                    tx_gap_us: None,
                                    burst_count: None,
                                    burst_span_us: None,
                                    tx_span_us: None,
                                })
                                .is_err()
                            {
                                event_send_failed = true;
                            }
                        }
                    }
                }
            }
        } else {
            invalid_magic += 1;
            stats.invalid_magic.store(invalid_magic, Ordering::Relaxed);
        }

        if let (Some(b_thresh), Some(gap_ns)) = (burst_gap_threshold_ns, cur_rx_gap_ns) {
            if gap_ns < b_thresh {
                if !burst.active {
                    burst = BurstTracker {
                        active: true,
                        from_seq: prev_pkt_seq,
                        to_seq: cur_seq,
                        count: 2,
                        first_t_ns: prev_pkt_t_ns,
                        last_t_ns: t_ns,
                        first_unix_ns: prev_pkt_unix_ns,
                        first_tx_ns: prev_pkt_tx_ns,
                        last_tx_ns: cur_tx_ns,
                    };
                } else {
                    burst.count += 1;
                    burst.to_seq = cur_seq;
                    burst.last_t_ns = t_ns;
                    burst.last_tx_ns = cur_tx_ns;
                }
            } else if burst.active {
                burst.flush(&event_tx, &mut expected_events, &mut event_send_failed);
            }
        }

        prev_pkt_seq = cur_seq;
        prev_pkt_tx_ns = cur_tx_ns;
        prev_pkt_t_ns = t_ns;
        prev_pkt_unix_ns = pkt_unix_ns;

        if is_rx_long_gap && let Some(ref etx) = event_tx {
            expected_events += 1;
            if etx
                .send(SinkEventRaw {
                    kind: SinkEventKind::RxLongGap,
                    t_ns,
                    unix_ns: pkt_unix_ns,
                    seq: cur_seq,
                    tx_ns: cur_tx_ns,
                    from_seq: None,
                    to_seq: None,
                    missing_count: None,
                    recovered_missing: None,
                    rx_gap_us: cur_rx_gap_us,
                    tx_gap_us: cur_tx_gap_us,
                    burst_count: None,
                    burst_span_us: None,
                    tx_span_us: None,
                })
                .is_err()
            {
                event_send_failed = true;
            }
        }
    }

    if burst.active {
        burst.flush(&event_tx, &mut expected_events, &mut event_send_failed);
    }

    drop(event_tx);

    let cpu_end_ns = thread_cpu_time_ns();
    let elapsed = start.elapsed();
    let elapsed_ns = elapsed.as_nanos().min(u64::MAX as u128) as u64;
    let rx_cpu_pct = compute_cpu_pct(cpu_start_ns, cpu_end_ns, elapsed.as_secs_f64().max(1e-9));
    let ended_at_unix_ns = started_at_unix_ns.saturating_add(elapsed_ns);
    let ended_at_utc = format_utc_rfc3339(ended_at_unix_ns);

    let tx_gap_max_us = max_tx_gap_ns as f64 / 1000.0;
    let tx_gap_p50_us = tx_gap_hist.percentile_us(0.50, tx_gap_max_us);
    let tx_gap_p99_us = tx_gap_hist.percentile_us(0.99, tx_gap_max_us);
    let tx_gap_p999_us = tx_gap_hist.percentile_us(0.999, tx_gap_max_us);

    let rx_gap_max_us = max_rx_gap_ns as f64 / 1000.0;
    let rx_gap_p50_us = rx_gap_hist.percentile_us(0.50, rx_gap_max_us);
    let rx_gap_p99_us = rx_gap_hist.percentile_us(0.99, rx_gap_max_us);
    let rx_gap_p999_us = rx_gap_hist.percentile_us(0.999, rx_gap_max_us);

    let rx_long_gap_pct = if total_rx_gaps == 0 {
        0.0
    } else {
        (rx_long_gaps as f64 / total_rx_gaps as f64) * 100.0
    };

    let total_expected_seq = received + missing;
    let loss_pct = if total_expected_seq == 0 {
        0.0
    } else {
        (missing as f64 / total_expected_seq as f64) * 100.0
    };

    let mut failures = Vec::new();
    if received == 0 {
        failures.push("received 0 packets".to_string());
    }
    if opts.expect_bytes.is_some() && size_mismatches > 0 {
        failures.push(format!("{} packet(s) had unexpected size", size_mismatches));
    }
    if opts.expect_stamped && invalid_magic > 0 {
        failures.push(format!(
            "{} packet(s) had invalid stamped header magic",
            invalid_magic
        ));
    }
    if loss_pct > opts.max_loss_pct {
        failures.push(format!(
            "packet loss {:.3}% exceeds max_loss_pct {:.3}% (missing={})",
            loss_pct, opts.max_loss_pct, missing
        ));
    }
    if out_of_order > 0 && opts.max_loss_pct == 0.0 {
        failures.push(format!("{} out-of-order packet(s) detected", out_of_order));
    }
    if opts.expect_interval.is_some() && rx_long_gap_pct > opts.max_long_gap_pct {
        failures.push(format!(
            "rx_long_gap_pct {:.3}% exceeds max_long_gap_pct {:.3}% (rx_long_gaps={})",
            rx_long_gap_pct, opts.max_long_gap_pct, rx_long_gaps
        ));
    }

    let mut summary = SinkSummary {
        started_at_utc,
        started_at_unix_ns,
        ended_at_utc,
        ended_at_unix_ns,
        bind: local_addr,
        qos_elevated,
        rx_cpu_pct,
        received,
        missing,
        out_of_order,
        size_mismatches,
        invalid_magic,
        tx_gap_p50_us,
        tx_gap_p99_us,
        tx_gap_p999_us,
        tx_gap_max_us,
        rx_gap_p50_us,
        rx_gap_p99_us,
        rx_gap_p999_us,
        rx_gap_max_us,
        rx_long_gaps,
        rx_long_gap_pct,
        loss_pct,
        session_resets,
        event_log_entries: None,
        passed: failures.is_empty(),
        failures,
    };

    if let (Some(stx), Some(join)) = (event_summary_tx, event_join) {
        let _ = stx.send(summary.clone());
        let logged_events = join
            .join()
            .map_err(|_| io::Error::other("sink event logger thread panicked"))??;
        if event_send_failed || logged_events != expected_events {
            return Err(io::Error::other(format!(
                "sink event log count mismatch: logged {} entries but expected {}",
                logged_events, expected_events
            )));
        }
        summary.event_log_entries = Some(logged_events);
    }

    Ok(summary)
}

pub fn run_sink_on_socket(
    socket: UdpSocket,
    opts: SinkOptions,
    shutdown: Arc<AtomicBool>,
) -> io::Result<SinkSummary> {
    let stats = Arc::new(LiveSinkStats::default());
    run_sink_on_socket_with_stats(socket, opts, shutdown, stats)
}

pub fn run_sink(opts: SinkOptions, shutdown: Arc<AtomicBool>) -> io::Result<SinkSummary> {
    let (socket, _) = bind_sink_socket(opts.bind)?;
    run_sink_on_socket(socket, opts, shutdown)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn histogram_percentiles_are_bounded_and_accurate() {
        let mut h = GapHistogram::default();
        for n in 1..=1000u64 {
            h.record_ns(n * 10_000); // 10us..10_000us
        }
        let max_us = 10_000.0;
        let p50 = h.percentile_us(0.50, max_us);
        let p99 = h.percentile_us(0.99, max_us);
        let p999 = h.percentile_us(0.999, max_us);
        assert!((5_000.0..=5_100.0).contains(&p50));
        assert!((9_900.0..=10_000.0).contains(&p99));
        assert!((9_900.0..=10_000.0).contains(&p999));
    }
}
