use std::fs::File;
use std::io::{self, BufWriter, Write};
use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use serde::Serialize;
use sprinkler_core::correlate::compute_send_late_us;
use sprinkler_core::histogram::GapHistogram as CoreGapHistogram;
pub use sprinkler_core::pacer::AdvanceOutcome;
use sprinkler_core::pacer::{
    PacerScheduleCore, TimerCoalescingClass, classify_timer_overshoot_us,
    compute_wake_overshoot_ns, is_long_gap, strict_overshoot_threshold_us,
    timer_preflight_strict_ok, warn_overshoot_threshold_us,
};

use crate::config::{EffectiveConfig, MAX_PAYLOAD_BYTES, PayloadMode};
use crate::net::create_tx_socket;
use crate::qos::{
    calibrate_timer_overshoot_us, compute_cpu_pct, current_thread_qos_class, elevate_thread_qos,
    is_darwin_bg_throttled, qos_class_label, sleep_precise, thread_cpu_time_ns,
};
use crate::time::{format_utc_rfc3339, unix_now_ns};
use crate::wire::{encode_stamped_auto, interval_ns_to_wire_us};

pub const SPARKLINE_LEN: usize = 128;

/// Fixed-size, zero-heap-allocation microsecond gap histogram backed by `sprinkler-core`.
#[derive(Debug, Clone, Default)]
pub struct GapHistogram {
    inner: CoreGapHistogram,
}

impl GapHistogram {
    #[inline]
    pub fn record_ns(&mut self, gap_ns: u64) {
        self.inner.record_ns(gap_ns);
    }

    /// Returns the upper bound (in microseconds) of the bucket containing percentile `p` (`0.0..=1.0`).
    pub fn percentile_us(&self, p: f64, exact_max_us: f64) -> f64 {
        if self.inner.total == 0 {
            return 0.0;
        }
        let target = ((self.inner.total as f64) * p.clamp(0.0, 1.0))
            .ceil()
            .max(1.0) as u64;
        match self.inner.percentile_upper_us(target) {
            Some(upper) => (upper as f64).min(exact_max_us),
            None => exact_max_us,
        }
    }
}

/// Lock-free atomic ring buffer storing recent inter-packet gaps (in microseconds)
/// for live TUI sparklines with zero allocations or locks in the TX/RX hot loop.
#[derive(Debug)]
pub struct GapRing {
    buf: [AtomicU64; SPARKLINE_LEN],
    head: AtomicU64,
}

impl Default for GapRing {
    fn default() -> Self {
        Self {
            buf: std::array::from_fn(|_| AtomicU64::new(0)),
            head: AtomicU64::new(0),
        }
    }
}

impl GapRing {
    #[inline]
    pub fn push(&self, val_us: u64) {
        let idx = self.head.fetch_add(1, Ordering::Relaxed);
        self.buf[(idx as usize) % SPARKLINE_LEN].store(val_us, Ordering::Relaxed);
    }

    /// Returns up to `SPARKLINE_LEN` most recent samples in chronological order.
    pub fn snapshot(&self) -> Vec<u64> {
        let total = self.head.load(Ordering::Relaxed);
        let count = (total as usize).min(SPARKLINE_LEN);
        let start = total.saturating_sub(count as u64);
        let mut out = Vec::with_capacity(count);
        for i in 0..count {
            let slot = ((start + i as u64) as usize) % SPARKLINE_LEN;
            out.push(self.buf[slot].load(Ordering::Relaxed));
        }
        out
    }
}

/// Pure pacing schedule implementing the no-catch-up-burst slip policy,
/// delegating nanosecond slip math to `sprinkler-core`.
#[derive(Debug, Clone)]
pub struct PacerSchedule {
    start: Instant,
    core: PacerScheduleCore,
}

impl PacerSchedule {
    pub fn new(start: Instant, interval: Duration) -> Self {
        let interval_ns = interval.as_nanos().min(u64::MAX as u128) as u64;
        Self {
            start,
            core: PacerScheduleCore::new(0, interval_ns),
        }
    }

    pub fn next_deadline(&self) -> Instant {
        self.start + Duration::from_nanos(self.core.next_deadline_ns)
    }

    pub fn slipped_slots(&self) -> u64 {
        self.core.slipped_slots
    }

    pub fn advance(&mut self, now: Instant) -> AdvanceOutcome {
        let now_ns = now
            .saturating_duration_since(self.start)
            .as_nanos()
            .min(u64::MAX as u128) as u64;
        self.core.advance(now_ns)
    }
}

/// Lock-free live counters updated by the dedicated TX thread and read by the reporter or TUI.
#[derive(Debug, Default)]
pub struct LiveStats {
    pub effective_spin_ns: AtomicU64,
    pub packets_sent: AtomicU64,
    pub bytes_sent: AtomicU64,
    pub write_errors: AtomicU64,
    pub long_gaps: AtomicU64,
    pub slipped_slots: AtomicU64,
    pub max_gap_ns: AtomicU64,
    pub last_gap_ns: AtomicU64,
    pub recent_gaps_us: GapRing,
}

impl LiveStats {
    #[inline]
    pub fn update_max_gap(&self, gap_ns: u64) {
        let mut current = self.max_gap_ns.load(Ordering::Relaxed);
        while gap_ns > current {
            match self.max_gap_ns.compare_exchange_weak(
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

/// Zero-allocation message passed from the TX hot loop to the background gap logger.
#[derive(Debug, Clone, Copy)]
struct GapRecordRaw {
    seq: u64,
    t_ns: u64,
    unix_ns: u64,
    gap_us: f64,
    wake_overshoot_us: f64,
    send_us: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct GapRecord {
    pub seq: u64,
    pub t_ns: u64,
    pub unix_ns: u64,
    pub utc: String,
    pub gap_us: f64,
    pub wake_overshoot_us: f64,
    pub send_us: f64,
}

/// Zero-allocation per-packet send record passed from the TX hot loop to the background TX logger.
#[derive(Debug, Clone, Copy)]
struct TxRecordRaw {
    seq: u64,
    session_id: u64,
    scheduled_unix_ns: u64,
    actual_unix_ns: u64,
    send_late_us: u64,
    payload_bytes: u16,
    dscp: u8,
}

#[derive(Debug, Clone, Serialize)]
pub struct RunSummary {
    pub session_id: u64,
    pub started_at_utc: String,
    pub started_at_unix_ns: u64,
    pub ended_at_utc: String,
    pub ended_at_unix_ns: u64,
    pub target: SocketAddr,
    pub interval_us: f64,
    pub payload_bytes: usize,
    pub payload_mode: PayloadMode,
    pub wire_bytes: usize,
    pub dscp_hex: String,
    pub applied_tos_hex: String,
    pub spin_lead_us: f64,
    pub adaptive_fallback: bool,
    pub max_sleep_late_us: f64,
    pub max_send_us: f64,
    pub qos_elevated: bool,
    pub bg_throttled: bool,
    pub timer_calibration_overshoot_us: u64,
    pub tx_cpu_pct: Option<f64>,
    pub long_gap_threshold_us: f64,
    pub packets_sent: u64,
    pub bytes_sent: u64,
    pub write_errors: u64,
    pub slipped_slots: u64,
    pub long_gaps: u64,
    pub long_gap_pct: f64,
    pub tx_gap_p50_us: f64,
    pub tx_gap_p99_us: f64,
    pub tx_gap_p999_us: f64,
    pub max_gap_us: f64,
    pub max_wake_overshoot_us: f64,
    pub elapsed_secs: f64,
    pub actual_pps: f64,
    pub actual_wire_kbps: f64,
    pub gap_log_entries: Option<u64>,
    pub tx_log_entries: Option<u64>,
    pub strict_passed: bool,
}

impl RunSummary {
    pub fn format_human(&self) -> String {
        format!(
            "run summary: started={} sent={} pkts ({} B), errors={}, slipped={}, long_gaps={} ({:.3}%), p50={:.0}us, p99={:.0}us, p999={:.0}us, max_gap={:.1}us, cal_overshoot={}us, bg_throttled={}, elapsed={:.3}s, rate={:.1} pps ({:.1} kbps), tos={}",
            self.started_at_utc,
            self.packets_sent,
            self.bytes_sent,
            self.write_errors,
            self.slipped_slots,
            self.long_gaps,
            self.long_gap_pct,
            self.tx_gap_p50_us,
            self.tx_gap_p99_us,
            self.tx_gap_p999_us,
            self.max_gap_us,
            self.timer_calibration_overshoot_us,
            self.bg_throttled,
            self.elapsed_secs,
            self.actual_pps,
            self.actual_wire_kbps,
            self.applied_tos_hex,
        )
    }
}

#[derive(Debug, Serialize)]
struct GapLogSummaryLine<'a> {
    summary: &'a RunSummary,
}

struct GapLoggerHandle {
    tx: mpsc::Sender<GapRecordRaw>,
    summary_tx: mpsc::SyncSender<RunSummary>,
    join: thread::JoinHandle<io::Result<u64>>,
}

fn spawn_gap_logger(path: PathBuf) -> io::Result<GapLoggerHandle> {
    let file = File::create(&path)?;
    let (tx, rx) = mpsc::channel::<GapRecordRaw>();
    let (summary_tx, summary_rx) = mpsc::sync_channel::<RunSummary>(1);

    let join = thread::Builder::new()
        .name("sprinkler-gap-log".to_string())
        .spawn(move || -> io::Result<u64> {
            let mut writer = BufWriter::new(file);
            let mut count: u64 = 0;
            while let Ok(raw) = rx.recv() {
                let rec = GapRecord {
                    seq: raw.seq,
                    t_ns: raw.t_ns,
                    unix_ns: raw.unix_ns,
                    utc: format_utc_rfc3339(raw.unix_ns),
                    gap_us: raw.gap_us,
                    wake_overshoot_us: raw.wake_overshoot_us,
                    send_us: raw.send_us,
                };
                serde_json::to_writer(&mut writer, &rec)
                    .map_err(|e| io::Error::other(e.to_string()))?;
                writer.write_all(b"\n")?;
                count += 1;
            }
            if let Ok(summary) = summary_rx.recv() {
                let line = GapLogSummaryLine { summary: &summary };
                serde_json::to_writer(&mut writer, &line)
                    .map_err(|e| io::Error::other(e.to_string()))?;
                writer.write_all(b"\n")?;
            }
            writer.flush()?;
            Ok(count)
        })?;

    Ok(GapLoggerHandle {
        tx,
        summary_tx,
        join,
    })
}

const TX_LOG_CHANNEL_CAPACITY: usize = 65_536;

struct TxLoggerHandle {
    tx: mpsc::SyncSender<TxRecordRaw>,
    summary_tx: mpsc::SyncSender<RunSummary>,
    join: thread::JoinHandle<io::Result<u64>>,
}

fn spawn_tx_logger(path: PathBuf) -> io::Result<TxLoggerHandle> {
    let file = File::create(&path)?;
    let (tx, rx) = mpsc::sync_channel::<TxRecordRaw>(TX_LOG_CHANNEL_CAPACITY);
    let (summary_tx, summary_rx) = mpsc::sync_channel::<RunSummary>(1);

    let join = thread::Builder::new()
        .name("sprinkler-tx-log".to_string())
        .spawn(move || -> io::Result<u64> {
            let mut writer = BufWriter::with_capacity(64 * 1024, file);
            let mut count: u64 = 0;
            while let Ok(raw) = rx.recv() {
                writeln!(
                    writer,
                    "{{\"seq\":{},\"session_id\":{},\"scheduled_unix_ns\":{},\"actual_unix_ns\":{},\"send_late_us\":{},\"payload_bytes\":{},\"dscp\":{}}}",
                    raw.seq,
                    raw.session_id,
                    raw.scheduled_unix_ns,
                    raw.actual_unix_ns,
                    raw.send_late_us,
                    raw.payload_bytes,
                    raw.dscp,
                )?;
                count += 1;
            }
            if let Ok(summary) = summary_rx.recv() {
                let line = GapLogSummaryLine { summary: &summary };
                serde_json::to_writer(&mut writer, &line)
                    .map_err(|e| io::Error::other(e.to_string()))?;
                writer.write_all(b"\n")?;
            }
            writer.flush()?;
            Ok(count)
        })?;

    Ok(TxLoggerHandle {
        tx,
        summary_tx,
        join,
    })
}

// Track the worst sleep overshoot per 64 sleeps, leaving 50 us for
// scheduling jitter. A persistent budget violation latches auto until exit.
struct Adaptive {
    ceiling: Duration,
    peak: Duration,
    count: u32,
    misses: u32,
    fallback: bool,
}
impl Adaptive {
    fn new(ceiling: Duration, calibrated: bool) -> Self {
        Self {
            ceiling,
            peak: Duration::ZERO,
            count: 0,
            misses: 0,
            fallback: !calibrated,
        }
    }
    fn observe(&mut self, current: Duration, late: Duration) -> Duration {
        if self.fallback {
            return self.ceiling;
        }
        self.peak = self.peak.max(late);
        self.count += 1;
        if late >= self.ceiling {
            self.misses += 1;
        }
        if self.misses >= 3 {
            self.fallback = true;
            return self.ceiling;
        }
        if self.count < 64 {
            return current;
        }
        let desired = (self.peak + Duration::from_micros(50)).min(self.ceiling);
        self.count = 0;
        self.misses = 0;
        self.peak = Duration::ZERO;
        desired.clamp(
            current.saturating_sub(Duration::from_micros(25)),
            current + Duration::from_micros(100),
        )
    }
}

#[test]
fn adaptive_bounds_and_fallback() {
    let ceiling = Duration::from_micros(500);
    let mut policy = Adaptive::new(ceiling, true);
    let mut spin = ceiling;
    for _ in 0..2048 {
        spin = policy.observe(spin, Duration::ZERO);
        assert!(spin <= ceiling)
    }
    assert_eq!(spin, Duration::from_micros(50));
    for _ in 0..3 {
        spin = policy.observe(spin, ceiling)
    }
    assert_eq!(spin, ceiling);
    assert!(policy.fallback);
    assert!(Adaptive::new(ceiling, false).fallback);
}

/// Runs the dedicated TX pacer on the current (or dedicated) OS thread, updating `stats`
/// lock-free and stopping cleanly on `shutdown` or `cfg.duration`.
pub fn run_pacer_with_stats(
    cfg: EffectiveConfig,
    shutdown: Arc<AtomicBool>,
    stats: Arc<LiveStats>,
    enable_progress: bool,
) -> io::Result<RunSummary> {
    run_pacer_with_stats_strict(cfg, shutdown, stats, enable_progress, false)
}

/// Runs the dedicated TX pacer with optional fail-fast `--strict` startup timer-coalescing
/// preflight before opening sockets or log files.
pub fn run_pacer_with_stats_strict(
    cfg: EffectiveConfig,
    shutdown: Arc<AtomicBool>,
    stats: Arc<LiveStats>,
    enable_progress: bool,
    strict_timer_preflight: bool,
) -> io::Result<RunSummary> {
    let qos_elevated = elevate_thread_qos();
    let bg_throttled = is_darwin_bg_throttled();
    let qos_class = current_thread_qos_class();
    let timer_calibration_overshoot_us = calibrate_timer_overshoot_us();
    let interval_us = (cfg.interval.as_nanos() / 1_000).min(u64::MAX as u128) as u64;
    let warn_threshold_us = warn_overshoot_threshold_us(interval_us);
    let fail_threshold_us = strict_overshoot_threshold_us(interval_us);
    let coalescing_class = classify_timer_overshoot_us(
        timer_calibration_overshoot_us,
        warn_threshold_us,
        fail_threshold_us,
    );
    let timer_preflight_ok =
        timer_preflight_strict_ok(timer_calibration_overshoot_us, interval_us, bg_throttled);

    if strict_timer_preflight && !timer_preflight_ok {
        return Err(io::Error::other(format!(
            "strict timer preflight failed before opening socket: calibration_overshoot={}us (max_allowed={}us, interval={}us, bg_throttled={}, qos_elevated={}, qos_class={}); on macOS launchd jobs set ProcessType=Interactive and LegacyTimers=true",
            timer_calibration_overshoot_us,
            fail_threshold_us,
            interval_us,
            bg_throttled,
            qos_elevated,
            qos_class_label(qos_class),
        )));
    }

    if bg_throttled || coalescing_class != TimerCoalescingClass::Healthy {
        eprintln!(
            "[sprinkler] WARNING: OS timer coalescing or background throttling detected (class={:?}, calibration_overshoot={}us, warn_threshold={}us, fail_threshold={}us, interval={}us, bg_throttled={}, qos_elevated={}, qos_class={}). On macOS launchd jobs, set ProcessType=Interactive and LegacyTimers=true.",
            coalescing_class,
            timer_calibration_overshoot_us,
            warn_threshold_us,
            fail_threshold_us,
            interval_us,
            bg_throttled,
            qos_elevated,
            qos_class_label(qos_class),
        );
    }

    let (socket, applied_tos) = create_tx_socket(cfg.bind_addr, cfg.dscp, cfg.ttl)?;

    let gap_logger = match &cfg.gap_log_path {
        Some(path) => Some(spawn_gap_logger(path.clone())?),
        None => None,
    };
    let tx_logger = match &cfg.tx_log_path {
        Some(path) => Some(spawn_tx_logger(path.clone())?),
        None => None,
    };

    let progress_done = Arc::new(AtomicBool::new(false));
    let start_wall = Instant::now();

    let progress_handle = if enable_progress && !cfg.report_interval.is_zero() {
        let stats_clone = Arc::clone(&stats);
        let done_clone = Arc::clone(&progress_done);
        let shutdown_clone = Arc::clone(&shutdown);
        let report_interval = cfg.report_interval;
        let wire_bytes = cfg.wire_bytes;
        Some(
            thread::Builder::new()
                .name("sprinkler-progress".to_string())
                .spawn(move || {
                    let mut next_tick = Instant::now() + report_interval;
                    while !done_clone.load(Ordering::Relaxed)
                        && !shutdown_clone.load(Ordering::Relaxed)
                    {
                        let now = Instant::now();
                        if now >= next_tick {
                            let sent = stats_clone.packets_sent.load(Ordering::Relaxed);
                            let errs = stats_clone.write_errors.load(Ordering::Relaxed);
                            let lg = stats_clone.long_gaps.load(Ordering::Relaxed);
                            let max_us =
                                stats_clone.max_gap_ns.load(Ordering::Relaxed) as f64 / 1000.0;
                            let elapsed = start_wall.elapsed().as_secs_f64().max(1e-9);
                            let pps = sent as f64 / elapsed;
                            let kbps =
                                (sent as f64 * wire_bytes as f64 * 8.0) / (elapsed * 1000.0);
                            let lg_pct = if sent > 1 {
                                (lg as f64 / (sent - 1) as f64) * 100.0
                            } else {
                                0.0
                            };
                            eprintln!(
                                "[sprinkler] t={:.1}s sent={} pps={:.1} wire={:.1}kbps long_gaps={} ({:.2}%) max_gap={:.1}us errs={}",
                                elapsed, sent, pps, kbps, lg, lg_pct, max_us, errs
                            );
                            next_tick += report_interval;
                        } else {
                            let rem = next_tick.saturating_duration_since(now);
                            thread::sleep(rem.min(Duration::from_millis(50)));
                        }
                    }
                })?,
        )
    } else {
        None
    };

    let (gap_tx, gap_summary_tx, gap_join) = match gap_logger {
        Some(h) => (Some(h.tx), Some(h.summary_tx), Some(h.join)),
        None => (None, None, None),
    };
    let (tx_log_tx, tx_summary_tx, tx_join) = match tx_logger {
        Some(h) => (Some(h.tx), Some(h.summary_tx), Some(h.join)),
        None => (None, None, None),
    };

    let mut buf = [0u8; MAX_PAYLOAD_BYTES];
    let payload = &mut buf[..cfg.payload_bytes];
    let target = cfg.target_addr;
    let interval = cfg.interval;
    let mut spin_lead = cfg.spin_lead;
    let mut adaptive = (cfg.spin_lead_spec == crate::config::SpinLeadSpec::Adaptive).then(|| {
        Adaptive::new(
            spin_lead,
            timer_preflight_ok && timer_calibration_overshoot_us < spin_lead.as_micros() as u64,
        )
    });
    let mut max_late = Duration::ZERO;
    let mut max_send_ns = 0;
    stats
        .effective_spin_ns
        .store(spin_lead.as_nanos() as u64, Ordering::Relaxed);
    let payload_mode = cfg.payload_mode;
    let long_gap_threshold_ns =
        ((interval.as_nanos() as f64) * cfg.long_gap_multiplier).min(u64::MAX as f64) as u64;

    let started_at_unix_ns = unix_now_ns();
    let session_id = started_at_unix_ns;
    let started_at_utc = format_utc_rfc3339(started_at_unix_ns);
    let dscp_codepoint = cfg.dscp.codepoint();
    let wire_interval_us = interval_ns_to_wire_us(interval.as_nanos().min(u64::MAX as u128) as u64);
    let cpu_start_ns = thread_cpu_time_ns();
    let start = Instant::now();
    let stop_at = cfg.duration.map(|d| start + d);
    let mut schedule = PacerSchedule::new(start, interval);

    let mut seq: u64 = 0;
    let mut prev_tx_ns: Option<u64> = None;
    let mut local_sent: u64 = 0;
    let mut local_bytes: u64 = 0;
    let mut local_errors: u64 = 0;
    let mut local_long_gaps: u64 = 0;
    let mut local_max_gap_ns: u64 = 0;
    let mut local_max_wake_overshoot_ns: u64 = 0;
    let mut gap_hist = GapHistogram::default();
    let mut gap_send_failed = false;
    let mut tx_log_dropped: u64 = 0;

    'send_loop: loop {
        if shutdown.load(Ordering::Relaxed) {
            break;
        }
        if let Some(deadline_stop) = stop_at
            && Instant::now() >= deadline_stop
        {
            break;
        }

        let target_time = schedule.next_deadline();
        loop {
            let now = Instant::now();
            if now >= target_time {
                break;
            }
            if shutdown.load(Ordering::Relaxed) {
                break 'send_loop;
            }
            if let Some(deadline_stop) = stop_at
                && now >= deadline_stop
            {
                break 'send_loop;
            }

            let remaining = target_time.duration_since(now);
            if remaining > spin_lead {
                let mut sleep_dur = remaining - spin_lead;
                if let Some(deadline_stop) = stop_at {
                    let until_stop = deadline_stop.saturating_duration_since(now);
                    if until_stop < sleep_dur {
                        sleep_dur = until_stop;
                    }
                }
                let sleep = sleep_dur.min(Duration::from_millis(25));
                sleep_precise(sleep);
                let late = now.elapsed().saturating_sub(sleep);
                max_late = max_late.max(late);
                if let Some(policy) = &mut adaptive {
                    spin_lead = policy.observe(spin_lead, late);
                    stats
                        .effective_spin_ns
                        .store(spin_lead.as_nanos() as u64, Ordering::Relaxed);
                }
            } else {
                std::hint::spin_loop();
            }
        }

        let send_now = Instant::now();
        if shutdown.load(Ordering::Relaxed) {
            break;
        }
        if let Some(deadline_stop) = stop_at
            && send_now >= deadline_stop
        {
            break;
        }

        let target_ns = target_time
            .saturating_duration_since(start)
            .as_nanos()
            .min(u64::MAX as u128) as u64;
        let tx_ns = send_now
            .duration_since(start)
            .as_nanos()
            .min(u64::MAX as u128) as u64;
        let wake_overshoot_ns = compute_wake_overshoot_ns(tx_ns, target_ns);
        if wake_overshoot_ns > local_max_wake_overshoot_ns {
            local_max_wake_overshoot_ns = wake_overshoot_ns;
        }

        if payload_mode == PayloadMode::Stamped {
            let _ = encode_stamped_auto(
                payload,
                seq,
                tx_ns,
                session_id,
                wire_interval_us,
                dscp_codepoint,
            );
        }

        let send_res = socket.send_to(payload, target);
        let after_send = Instant::now();
        let send_ns = after_send
            .saturating_duration_since(send_now)
            .as_nanos()
            .min(u64::MAX as u128) as u64;

        max_send_ns = max_send_ns.max(send_ns);
        match send_res {
            Ok(n) => {
                local_sent += 1;
                local_bytes += n as u64;
                stats.packets_sent.store(local_sent, Ordering::Relaxed);
                stats.bytes_sent.store(local_bytes, Ordering::Relaxed);

                if let Some(ref ttx) = tx_log_tx {
                    let scheduled_unix_ns = started_at_unix_ns.saturating_add(target_ns);
                    let actual_unix_ns = started_at_unix_ns.saturating_add(tx_ns);
                    let send_late_us = compute_send_late_us(actual_unix_ns, scheduled_unix_ns);
                    if ttx
                        .try_send(TxRecordRaw {
                            seq,
                            session_id,
                            scheduled_unix_ns,
                            actual_unix_ns,
                            send_late_us,
                            payload_bytes: n.min(u16::MAX as usize) as u16,
                            dscp: dscp_codepoint,
                        })
                        .is_err()
                    {
                        tx_log_dropped = tx_log_dropped.saturating_add(1);
                    }
                }

                if let Some(prev) = prev_tx_ns {
                    let gap_ns = tx_ns.saturating_sub(prev);
                    gap_hist.record_ns(gap_ns);
                    stats.last_gap_ns.store(gap_ns, Ordering::Relaxed);
                    stats.recent_gaps_us.push(gap_ns / 1000);
                    if gap_ns > local_max_gap_ns {
                        local_max_gap_ns = gap_ns;
                        stats.update_max_gap(gap_ns);
                    }
                    if is_long_gap(gap_ns, long_gap_threshold_ns) {
                        local_long_gaps += 1;
                        stats.long_gaps.store(local_long_gaps, Ordering::Relaxed);
                        if let Some(ref gtx) = gap_tx
                            && gtx
                                .send(GapRecordRaw {
                                    seq,
                                    t_ns: tx_ns,
                                    unix_ns: started_at_unix_ns.saturating_add(tx_ns),
                                    gap_us: gap_ns as f64 / 1000.0,
                                    wake_overshoot_us: wake_overshoot_ns as f64 / 1000.0,
                                    send_us: send_ns as f64 / 1000.0,
                                })
                                .is_err()
                        {
                            gap_send_failed = true;
                        }
                    }
                }
                prev_tx_ns = Some(tx_ns);
                seq += 1;
            }
            Err(_) => {
                local_errors += 1;
                stats.write_errors.store(local_errors, Ordering::Relaxed);
            }
        }

        if schedule.advance(after_send) == AdvanceOutcome::Slipped {
            stats
                .slipped_slots
                .store(schedule.slipped_slots(), Ordering::Relaxed);
        }
    }

    drop(gap_tx);
    drop(tx_log_tx);
    progress_done.store(true, Ordering::Relaxed);
    if let Some(h) = progress_handle {
        let _ = h.join();
    }

    let cpu_end_ns = thread_cpu_time_ns();
    let elapsed = start.elapsed();
    let elapsed_secs = elapsed.as_secs_f64().max(1e-9);
    let tx_cpu_pct = compute_cpu_pct(cpu_start_ns, cpu_end_ns, elapsed_secs);
    let ended_at_unix_ns =
        started_at_unix_ns.saturating_add(elapsed.as_nanos().min(u64::MAX as u128) as u64);
    let ended_at_utc = format_utc_rfc3339(ended_at_unix_ns);
    let total_gaps = local_sent.saturating_sub(1);
    let long_gap_pct = if total_gaps == 0 {
        0.0
    } else {
        (local_long_gaps as f64 / total_gaps as f64) * 100.0
    };
    let actual_pps = local_sent as f64 / elapsed_secs;
    let actual_wire_kbps =
        (local_sent as f64 * cfg.wire_bytes as f64 * 8.0) / (elapsed_secs * 1000.0);
    let max_gap_us = local_max_gap_ns as f64 / 1000.0;
    let max_wake_overshoot_us = local_max_wake_overshoot_ns as f64 / 1000.0;
    let tx_gap_p50_us = gap_hist.percentile_us(0.50, max_gap_us);
    let tx_gap_p99_us = gap_hist.percentile_us(0.99, max_gap_us);
    let tx_gap_p999_us = gap_hist.percentile_us(0.999, max_gap_us);
    let strict_passed =
        long_gap_pct <= cfg.max_long_gap_pct && local_errors == 0 && timer_preflight_ok;

    let mut summary = RunSummary {
        session_id,
        started_at_utc,
        started_at_unix_ns,
        ended_at_utc,
        ended_at_unix_ns,
        target,
        interval_us: interval.as_nanos() as f64 / 1000.0,
        payload_bytes: cfg.payload_bytes,
        payload_mode,
        wire_bytes: cfg.wire_bytes,
        dscp_hex: cfg.dscp.tos_hex(),
        applied_tos_hex: format!("0x{:02x}", applied_tos),
        adaptive_fallback: adaptive.is_some_and(|p| p.fallback),
        max_sleep_late_us: max_late.as_secs_f64() * 1e6,
        max_send_us: max_send_ns as f64 / 1000.,
        spin_lead_us: spin_lead.as_nanos() as f64 / 1000.0,
        qos_elevated,
        bg_throttled,
        timer_calibration_overshoot_us,
        tx_cpu_pct,
        long_gap_threshold_us: long_gap_threshold_ns as f64 / 1000.0,
        packets_sent: local_sent,
        bytes_sent: local_bytes,
        write_errors: local_errors,
        slipped_slots: schedule.slipped_slots(),
        long_gaps: local_long_gaps,
        long_gap_pct,
        tx_gap_p50_us,
        tx_gap_p99_us,
        tx_gap_p999_us,
        max_gap_us,
        max_wake_overshoot_us,
        elapsed_secs,
        actual_pps,
        actual_wire_kbps,
        gap_log_entries: None,
        tx_log_entries: None,
        strict_passed,
    };

    if let (Some(stx), Some(join)) = (gap_summary_tx, gap_join) {
        let _ = stx.send(summary.clone());
        let logged_entries = join
            .join()
            .map_err(|_| io::Error::other("gap logger thread panicked"))??;
        if gap_send_failed || logged_entries != summary.long_gaps {
            return Err(io::Error::other(format!(
                "gap log count mismatch: logged {} entries but summary recorded {} long gaps",
                logged_entries, summary.long_gaps
            )));
        }
        summary.gap_log_entries = Some(logged_entries);
    }

    if let (Some(stx), Some(join)) = (tx_summary_tx, tx_join) {
        let _ = stx.send(summary.clone());
        let logged_entries = join
            .join()
            .map_err(|_| io::Error::other("tx logger thread panicked"))??;
        if tx_log_dropped > 0 || logged_entries != summary.packets_sent {
            return Err(io::Error::other(format!(
                "tx log count mismatch: logged {} entries (dropped {}) but summary recorded {} packets sent",
                logged_entries, tx_log_dropped, summary.packets_sent
            )));
        }
        summary.tx_log_entries = Some(logged_entries);
    }

    Ok(summary)
}

/// Convenience wrapper that allocates `LiveStats` internally and runs the pacer synchronously.
pub fn run_pacer(
    cfg: EffectiveConfig,
    shutdown: Arc<AtomicBool>,
    enable_progress: bool,
) -> io::Result<RunSummary> {
    let stats = Arc::new(LiveStats::default());
    run_pacer_with_stats(cfg, shutdown, stats, enable_progress)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normal_advance_increments_deadline_steadily() {
        let start = Instant::now();
        let interval = Duration::from_millis(2);
        let mut sched = PacerSchedule::new(start, interval);

        assert_eq!(sched.next_deadline(), start);
        assert_eq!(
            sched.advance(start + Duration::from_micros(100)),
            AdvanceOutcome::Normal
        );
        assert_eq!(sched.next_deadline(), start + interval);
        assert_eq!(sched.slipped_slots(), 0);

        assert_eq!(
            sched.advance(start + interval + Duration::from_micros(50)),
            AdvanceOutcome::Normal
        );
        assert_eq!(sched.next_deadline(), start + interval * 2);
        assert_eq!(sched.slipped_slots(), 0);
    }

    #[test]
    fn simulated_os_stall_resets_deadline_without_catchup_burst() {
        let start = Instant::now();
        let interval = Duration::from_millis(2);
        let mut sched = PacerSchedule::new(start, interval);

        let stalled_now = start + Duration::from_millis(25);
        let outcome = sched.advance(stalled_now);
        assert_eq!(outcome, AdvanceOutcome::Slipped);
        assert_eq!(sched.slipped_slots(), 1);
        assert_eq!(sched.next_deadline(), stalled_now + interval);
        assert!(sched.next_deadline() > stalled_now);

        let next_tick = stalled_now + interval + Duration::from_micros(10);
        assert_eq!(sched.advance(next_tick), AdvanceOutcome::Normal);
        assert_eq!(sched.next_deadline(), stalled_now + interval * 2);
        assert_eq!(sched.slipped_slots(), 1);
    }

    #[test]
    fn gap_histogram_tracks_p50_p99_p999_without_allocs() {
        let mut h = GapHistogram::default();
        for _ in 0..990 {
            h.record_ns(2_500_000); // 2500 us
        }
        for _ in 0..9 {
            h.record_ns(6_000_000); // 6000 us
        }
        h.record_ns(42_000_000); // 42000 us
        assert!((2500.0..=2510.0).contains(&h.percentile_us(0.50, 42_000.0)));
        assert!((2500.0..=6100.0).contains(&h.percentile_us(0.99, 42_000.0)));
        assert!((41_000.0..=42_000.0).contains(&h.percentile_us(0.9999, 42_000.0)));
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn strict_timer_preflight_fails_fast_under_darwin_bg_before_sending() {
        use std::net::UdpSocket;

        use tempfile::TempDir;

        use crate::config::{ConfigOverrides, RawConfig, resolve_and_validate};

        const PRIO_DARWIN_THREAD: libc::c_int = 3;
        const PRIO_DARWIN_BG: libc::c_int = 0x1000;

        let dir = TempDir::new().expect("tempdir");
        let gap_log_path = dir.path().join("should-not-exist.jsonl");
        let rx_sock = UdpSocket::bind("127.0.0.1:0").expect("bind loopback rx");
        rx_sock.set_nonblocking(true).expect("set_nonblocking");
        let rx_addr = rx_sock.local_addr().expect("local_addr");

        let overrides = ConfigOverrides {
            target: Some(rx_addr.to_string()),
            bind: Some("127.0.0.1:0".to_string()),
            interval: Some("2.5ms".to_string()),
            duration: Some("200ms".to_string()),
            report_interval: Some("0s".to_string()),
            gap_log: Some(gap_log_path.clone()),
            ..Default::default()
        };
        let cfg = resolve_and_validate(RawConfig::default(), None, &overrides).expect("validate");

        let handle = thread::spawn(move || {
            let rc_set = unsafe { libc::setpriority(PRIO_DARWIN_THREAD, 0, PRIO_DARWIN_BG) };
            assert_eq!(rc_set, 0, "setpriority(PRIO_DARWIN_THREAD, BG) should work");
            let res = run_pacer_with_stats_strict(
                cfg,
                Arc::new(AtomicBool::new(false)),
                Arc::new(LiveStats::default()),
                false,
                true,
            );
            let _ = unsafe { libc::setpriority(PRIO_DARWIN_THREAD, 0, 0) };
            res
        });

        let err = handle
            .join()
            .expect("join strict preflight thread")
            .expect_err("strict preflight must fail fast when PRIO_DARWIN_BG is active");
        let msg = err.to_string();
        assert!(
            msg.contains("strict timer preflight failed before opening socket"),
            "unexpected error message: {msg}"
        );
        assert!(
            msg.contains("bg_throttled=true"),
            "error should report bg_throttled=true: {msg}"
        );

        let mut buf = [0u8; 64];
        assert!(
            rx_sock.recv_from(&mut buf).is_err(),
            "zero packets must be sent when strict preflight fails"
        );
        assert!(
            !gap_log_path.exists(),
            "gap log file must not be created when strict preflight fails"
        );
    }
}
