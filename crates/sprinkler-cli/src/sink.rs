use std::collections::BTreeMap;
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
use sprinkler_core::rx_classify::{
    DEFAULT_CLOCK_STEP_TOLERANCE_NS, RxAttribution, RxDropTracker, classify_rx_event,
    evaluate_rx_packet,
};
use sprinkler_core::sink::{BurstRecordCore, BurstTrackerCore, SeqOutcome, SinkSeqState};

use crate::net::{KernelTsSource, configure_sink_rx_metadata, recv_with_metadata};
use crate::pacer::{GapHistogram, GapRing};
use crate::qos::{compute_cpu_pct, elevate_thread_qos, thread_cpu_time_ns};
use crate::time::{format_utc_rfc3339, unix_now_ns};
use crate::wire::{decode_stamped_packet, is_dscp_remarked};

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
    pub rx_socket_drops: AtomicU64,
    pub max_rx_queue_delay_ns: AtomicU64,
    pub clock_steps: AtomicU64,
    pub stale_session_packets: AtomicU64,
    pub v2_packets: AtomicU64,
    pub dscp_mismatches: AtomicU64,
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

    #[inline]
    pub fn update_max_rx_queue_delay(&self, delay_ns: u64) {
        let mut current = self.max_rx_queue_delay_ns.load(Ordering::Relaxed);
        while delay_ns > current {
            match self.max_rx_queue_delay_ns.compare_exchange_weak(
                current,
                delay_ns,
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
    StaleSessionPacket,
    MissingSeq,
    LateRecovery,
    RxLongGap,
    RxBurst,
}

/// JSON-serializable mirror of `sprinkler_core::rx_classify::RxAttribution`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RxAttributionJson {
    OnTime,
    WireBurst,
    VmReadDelay,
    ClockStep,
    RxSocketDrop,
    WireLoss,
}

impl From<RxAttribution> for RxAttributionJson {
    #[inline]
    fn from(a: RxAttribution) -> Self {
        match a {
            RxAttribution::OnTime => RxAttributionJson::OnTime,
            RxAttribution::WireBurst => RxAttributionJson::WireBurst,
            RxAttribution::VmReadDelay => RxAttributionJson::VmReadDelay,
            RxAttribution::ClockStep => RxAttributionJson::ClockStep,
            RxAttribution::RxSocketDrop => RxAttributionJson::RxSocketDrop,
            RxAttribution::WireLoss => RxAttributionJson::WireLoss,
        }
    }
}

/// Sequence-frontier packet kind recorded on sink events.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RxPacketKindJson {
    InOrder,
    GapSkipped,
    Duplicate,
    LateRecovery,
}

/// Per-category packet attribution totals in `SinkSummary`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
pub struct AttributionCounts {
    pub on_time: u64,
    pub wire_burst: u64,
    pub vm_read_delay: u64,
    pub clock_step: u64,
    pub rx_socket_drop: u64,
    pub wire_loss: u64,
}

impl AttributionCounts {
    #[inline]
    pub fn record(&mut self, attr: RxAttribution) {
        match attr {
            RxAttribution::OnTime => self.on_time = self.on_time.saturating_add(1),
            RxAttribution::WireBurst => self.wire_burst = self.wire_burst.saturating_add(1),
            RxAttribution::VmReadDelay => self.vm_read_delay = self.vm_read_delay.saturating_add(1),
            RxAttribution::ClockStep => self.clock_step = self.clock_step.saturating_add(1),
            RxAttribution::RxSocketDrop => {
                self.rx_socket_drop = self.rx_socket_drop.saturating_add(1)
            }
            RxAttribution::WireLoss => self.wire_loss = self.wire_loss.saturating_add(1),
        }
    }
}

/// Zero-allocation event passed from the RX hot loop to the background event logger.
#[derive(Debug, Clone, Copy)]
struct SinkEventRaw {
    kind: SinkEventKind,
    rx_receipt_id: Option<u64>,
    t_ns: u64,
    unix_ns: u64,
    kernel_rx_unix_ns: Option<u64>,
    last_kernel_rx_unix_ns: Option<u64>,
    userspace_rx_unix_ns: u64,
    rx_queue_delay_us: Option<f64>,
    rx_socket_drops: u64,
    attribution: RxAttributionJson,
    seq: Option<u64>,
    prev_seq: Option<u64>,
    prev_wire_session_id: Option<u64>,
    rx_packet_kind: Option<RxPacketKindJson>,
    clock_continuity: Option<bool>,
    tx_ns: Option<u64>,
    from_seq: Option<u64>,
    to_seq: Option<u64>,
    missing_count: Option<u64>,
    recovered_missing: Option<bool>,
    rx_gap_us: Option<f64>,
    kernel_rx_gap_us: Option<f64>,
    tx_gap_us: Option<f64>,
    burst_count: Option<u64>,
    burst_span_us: Option<f64>,
    kernel_burst_span_us: Option<f64>,
    kernel_ts_count: Option<u64>,
    tx_span_us: Option<f64>,
    wire_session_id: Option<u64>,
    wire_interval_us: Option<u32>,
    intended_dscp: Option<u8>,
    received_dscp: Option<u8>,
    received_tos: Option<u8>,
}

/// Structured JSONL event written by `sprinkler sink --event-log`.
#[derive(Debug, Clone, Serialize)]
pub struct SinkEventRecord {
    pub event: SinkEventKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rx_receipt_id: Option<u64>,
    pub t_ns: u64,
    pub unix_ns: u64,
    pub utc: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kernel_rx_unix_ns: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub last_kernel_rx_unix_ns: Option<u64>,
    pub userspace_rx_unix_ns: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rx_queue_delay_us: Option<f64>,
    pub rx_socket_drops: u64,
    pub attribution: RxAttributionJson,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub seq: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub prev_seq: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub prev_wire_session_id: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rx_packet_kind: Option<RxPacketKindJson>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub clock_continuity: Option<bool>,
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
    pub kernel_rx_gap_us: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tx_gap_us: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub burst_count: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub burst_span_us: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kernel_burst_span_us: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kernel_ts_count: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tx_span_us: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub wire_session_id: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub wire_interval_us: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub intended_dscp: Option<u8>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub received_dscp: Option<u8>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub received_tos: Option<u8>,
}

#[derive(Debug, Clone, Serialize)]
pub struct SinkSummary {
    pub started_at_utc: String,
    pub started_at_unix_ns: u64,
    pub ended_at_utc: String,
    pub ended_at_unix_ns: u64,
    pub bind: SocketAddr,
    pub kernel_ts_source: KernelTsSource,
    pub kernel_ts_packets: u64,
    pub recv_tos_enabled: bool,
    pub received_tos_packets: u64,
    pub v2_packets: u64,
    pub wire_session_id: Option<u64>,
    pub wire_interval_us: Option<u32>,
    pub intended_dscp: Option<u8>,
    pub received_dscp: Option<u8>,
    pub dscp_mismatches: u64,
    pub received_dscp_counts: BTreeMap<u8, u64>,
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
    pub rx_queue_delay_p50_us: f64,
    pub rx_queue_delay_p99_us: f64,
    pub rx_queue_delay_p999_us: f64,
    pub rx_queue_delay_max_us: f64,
    pub rx_socket_drops: u64,
    pub attribution: AttributionCounts,
    pub rx_long_gaps: u64,
    pub rx_long_gap_pct: f64,
    pub loss_pct: f64,
    pub session_resets: u64,
    pub stale_session_packets: u64,
    pub missing_window_overflow: u64,
    pub closing_ledger_overflow: u64,
    pub loss_accounting_provisional: bool,
    pub event_log_entries: Option<u64>,
    pub passed: bool,
    pub failures: Vec<String>,
}

impl SinkSummary {
    pub fn format_human(&self) -> String {
        let status = if self.passed { "PASS" } else { "FAIL" };
        let provisional_note = if self.loss_accounting_provisional {
            format!(
                " [provisional: missing_window_overflow={}, closing_ledger_overflow={}]",
                self.missing_window_overflow, self.closing_ledger_overflow
            )
        } else {
            String::new()
        };
        let mut out = format!(
            "sink [{status}] bind={bind} started={started}: received={recv}, missing={miss} ({loss:.3}%){prov}, out_of_order={ooo}, size_mismatches={sm}, invalid_magic={im}, stale_session_packets={ssp}\n\
             tx_gap_us: p50={tx50:.1}, p99={tx99:.1}, p999={tx999:.1}, max={txmax:.1}\n\
             rx_gap_us: p50={rx50:.1}, p99={rx99:.1}, p999={rx999:.1}, max={rxmax:.1}, rx_long_gaps={rxl} ({rxlp:.3}%)\n\
             rx_queue_delay_us ({kts}, {ktp}/{recv} pkts): p50={qd50:.1}, p99={qd99:.1}, p999={qd999:.1}, max={qdmax:.1}, rx_socket_drops={drops}\n\
             attribution: on_time={ot}, wire_burst={wb}, vm_read_delay={vd}, clock_step={cs}, rx_socket_drop={sd}, wire_loss={wl}",
            bind = self.bind,
            started = self.started_at_utc,
            recv = self.received,
            miss = self.missing,
            loss = self.loss_pct,
            prov = provisional_note,
            ooo = self.out_of_order,
            sm = self.size_mismatches,
            im = self.invalid_magic,
            ssp = self.stale_session_packets,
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
            kts = self.kernel_ts_source.as_str(),
            ktp = self.kernel_ts_packets,
            qd50 = self.rx_queue_delay_p50_us,
            qd99 = self.rx_queue_delay_p99_us,
            qd999 = self.rx_queue_delay_p999_us,
            qdmax = self.rx_queue_delay_max_us,
            drops = self.rx_socket_drops,
            ot = self.attribution.on_time,
            wb = self.attribution.wire_burst,
            vd = self.attribution.vm_read_delay,
            cs = self.attribution.clock_step,
            sd = self.attribution.rx_socket_drop,
            wl = self.attribution.wire_loss,
        );
        let int_dscp = self
            .intended_dscp
            .map(|d| d.to_string())
            .unwrap_or_else(|| "n/a".to_string());
        let rx_dscp = self
            .received_dscp
            .map(|d| d.to_string())
            .unwrap_or_else(|| "n/a".to_string());
        out.push_str(&format!(
            "\nwire_dscp: v2_pkts={}/{}, recv_tos={} ({}/{}), intended_dscp={}, received_dscp={}, dscp_mismatches={}",
            self.v2_packets,
            self.received,
            self.recv_tos_enabled,
            self.received_tos_packets,
            self.received,
            int_dscp,
            rx_dscp,
            self.dscp_mismatches,
        ));
        if let Some(sid) = self.wire_session_id {
            out.push_str(&format!(", wire_session_id={sid}"));
        }
        if let Some(ius) = self.wire_interval_us {
            out.push_str(&format!(", wire_interval_us={ius}"));
        }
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
                            rx_receipt_id: raw.rx_receipt_id,
                            t_ns: raw.t_ns,
                            unix_ns: raw.unix_ns,
                            utc: format_utc_rfc3339(raw.unix_ns),
                            kernel_rx_unix_ns: raw.kernel_rx_unix_ns,
                            last_kernel_rx_unix_ns: raw.last_kernel_rx_unix_ns,
                            userspace_rx_unix_ns: raw.userspace_rx_unix_ns,
                            rx_queue_delay_us: raw.rx_queue_delay_us,
                            rx_socket_drops: raw.rx_socket_drops,
                            attribution: raw.attribution,
                            seq: raw.seq,
                            prev_seq: raw.prev_seq,
                            prev_wire_session_id: raw.prev_wire_session_id,
                            rx_packet_kind: raw.rx_packet_kind,
                            clock_continuity: raw.clock_continuity,
                            tx_ns: raw.tx_ns,
                            from_seq: raw.from_seq,
                            to_seq: raw.to_seq,
                            missing_count: raw.missing_count,
                            recovered_missing: raw.recovered_missing,
                            rx_gap_us: raw.rx_gap_us,
                            kernel_rx_gap_us: raw.kernel_rx_gap_us,
                            tx_gap_us: raw.tx_gap_us,
                            burst_count: raw.burst_count,
                            burst_span_us: raw.burst_span_us,
                            kernel_burst_span_us: raw.kernel_burst_span_us,
                            kernel_ts_count: raw.kernel_ts_count,
                            tx_span_us: raw.tx_span_us,
                            wire_session_id: raw.wire_session_id,
                            wire_interval_us: raw.wire_interval_us,
                            intended_dscp: raw.intended_dscp,
                            received_dscp: raw.received_dscp,
                            received_tos: raw.received_tos,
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
/// so shutdown signals and finite durations terminate promptly, and enables kernel
/// RX timestamps (plus `SO_RXQ_OVFL` on Linux).
pub fn bind_sink_socket(bind: SocketAddr) -> io::Result<(UdpSocket, SocketAddr)> {
    let socket = UdpSocket::bind(bind)?;
    socket.set_read_timeout(Some(Duration::from_millis(20)))?;
    let _ = configure_sink_rx_metadata(&socket);
    let local = socket.local_addr()?;
    Ok((socket, local))
}

#[derive(Debug, Clone, Copy, Default)]
struct BurstMeta {
    first_kernel_rx_ns: Option<u64>,
    last_kernel_rx_ns: Option<u64>,
    first_userspace_rx_ns: u64,
    has_kernel_ts: bool,
    kernel_ts_count: u64,
    clock_step: bool,
    max_queue_delay_ns: u64,
    min_kernel_gap_ns: Option<u64>,
    max_kernel_gap_ns: Option<u64>,
    socket_drops: u64,
    wire_session_id: Option<u64>,
    wire_interval_us: Option<u32>,
    intended_dscp: Option<u8>,
    received_dscp: Option<u8>,
    received_tos: Option<u8>,
}

/// Computes conservative `RxLongGap` attribution and clock continuity across the
/// `[prev_pkt, cur_pkt]` pair so a gap immediately following a clock step never
/// reports `on_time` or `wire_burst`.
#[inline]
fn classify_rx_long_gap_attribution(
    pkt_attr: RxAttribution,
    prev_pkt_clock_step: bool,
    pkt_clock_step: bool,
    socket_drop_delta: u64,
) -> (RxAttribution, bool) {
    let gap_clock_step = prev_pkt_clock_step || pkt_clock_step;
    let attr = if gap_clock_step && socket_drop_delta == 0 {
        RxAttribution::ClockStep
    } else {
        pkt_attr
    };
    (attr, !gap_clock_step)
}

fn emit_burst(
    rec: BurstRecordCore,
    meta: BurstMeta,
    burst_gap_threshold_ns: u64,
    vm_delay_threshold_ns: u64,
    etx: &Option<mpsc::Sender<SinkEventRaw>>,
    expected_events: &mut u64,
    event_send_failed: &mut bool,
) {
    if let Some(tx_ch) = etx {
        *expected_events += 1;
        let tx_span_ns = match (rec.first_tx_ns, rec.last_tx_ns) {
            (Some(a), Some(b)) => Some(b.saturating_sub(a)),
            _ => None,
        };
        let tx_span_us = tx_span_ns.map(|ns| ns as f64 / 1000.0);
        let kernel_burst_span_ns = if !meta.clock_step && meta.kernel_ts_count == rec.count {
            match (meta.first_kernel_rx_ns, meta.last_kernel_rx_ns) {
                (Some(first_k), Some(last_k)) if last_k >= first_k => Some(last_k - first_k),
                _ => None,
            }
        } else {
            None
        };
        let any_stamped = rec.first_tx_ns.is_some() || rec.last_tx_ns.is_some();
        let full_range_kernel_verified = match kernel_burst_span_ns {
            Some(k_span_ns) => {
                if let Some(t_span_ns) = tx_span_ns {
                    sprinkler_core::correlate::is_compressed_burst(
                        t_span_ns / 1000,
                        k_span_ns / 1000,
                        rec.count,
                    )
                } else {
                    !any_stamped
                        && rec.count >= 3
                        && meta
                            .max_kernel_gap_ns
                            .is_some_and(|g| g < burst_gap_threshold_ns)
                }
            }
            None => false,
        };
        let burst_kernel_gap = if full_range_kernel_verified {
            meta.max_kernel_gap_ns.or(meta.min_kernel_gap_ns)
        } else {
            None
        };
        let attribution = RxAttributionJson::from(classify_rx_event(
            burst_kernel_gap,
            meta.max_queue_delay_ns,
            meta.socket_drops,
            0,
            burst_gap_threshold_ns,
            vm_delay_threshold_ns,
            meta.clock_step,
        ));
        if tx_ch
            .send(SinkEventRaw {
                kind: SinkEventKind::RxBurst,
                rx_receipt_id: None,
                t_ns: rec.first_t_ns,
                unix_ns: rec.first_unix_ns,
                kernel_rx_unix_ns: meta.first_kernel_rx_ns,
                last_kernel_rx_unix_ns: meta.last_kernel_rx_ns,
                userspace_rx_unix_ns: meta.first_userspace_rx_ns,
                rx_queue_delay_us: meta
                    .has_kernel_ts
                    .then(|| meta.max_queue_delay_ns as f64 / 1000.0),
                rx_socket_drops: meta.socket_drops,
                attribution,
                seq: rec.from_seq,
                prev_seq: None,
                prev_wire_session_id: None,
                rx_packet_kind: None,
                clock_continuity: Some(!meta.clock_step),
                tx_ns: rec.first_tx_ns,
                from_seq: rec.from_seq,
                to_seq: rec.to_seq,
                missing_count: None,
                recovered_missing: None,
                rx_gap_us: None,
                kernel_rx_gap_us: meta.min_kernel_gap_ns.map(|g| g as f64 / 1000.0),
                tx_gap_us: None,
                burst_count: Some(rec.count),
                burst_span_us: Some(rec.last_t_ns.saturating_sub(rec.first_t_ns) as f64 / 1000.0),
                kernel_burst_span_us: kernel_burst_span_ns.map(|ns| ns as f64 / 1000.0),
                kernel_ts_count: Some(meta.kernel_ts_count),
                tx_span_us,
                wire_session_id: meta.wire_session_id,
                wire_interval_us: meta.wire_interval_us,
                intended_dscp: meta.intended_dscp,
                received_dscp: meta.received_dscp,
                received_tos: meta.received_tos,
            })
            .is_err()
        {
            *event_send_failed = true;
        }
    }
}

/// Runs the synchronous UDP sink on an already-bound `UdpSocket`, updating `stats` lock-free.
///
/// Uses bounded stack `GapHistogram`s and `sprinkler-core`'s fixed-capacity `SinkSeqState`
/// (zero per-packet heap allocations) so multi-hour high-rate captures run in constant memory.
pub fn run_sink_on_socket_with_stats(
    socket: UdpSocket,
    opts: SinkOptions,
    shutdown: Arc<AtomicBool>,
    stats: Arc<LiveSinkStats>,
) -> io::Result<SinkSummary> {
    let qos_elevated = elevate_thread_qos();
    let local_addr = socket.local_addr()?;
    let caps = configure_sink_rx_metadata(&socket);
    let event_logger = match &opts.event_log_path {
        Some(path) => Some(spawn_event_logger(path.clone())?),
        None => None,
    };
    let (event_tx, event_summary_tx, event_join) = match event_logger {
        Some(h) => (Some(h.tx), Some(h.summary_tx), Some(h.join)),
        None => (None, None, None),
    };

    let mut buf = [0u8; 2048];

    let mut seq_state = SinkSeqState::new();
    let mut drop_tracker = RxDropTracker::new();
    let mut attribution_counts = AttributionCounts::default();
    let mut size_mismatches: u64 = 0;
    let mut last_rx_time: Option<Instant> = None;
    let mut last_kernel_rx_ns: Option<u64> = None;
    let mut last_userspace_rx_ns: Option<u64> = None;
    let mut kernel_ts_packets: u64 = 0;
    let mut received_tos_packets: u64 = 0;
    let mut v2_packets: u64 = 0;
    let mut dscp_mismatches: u64 = 0;
    let mut received_dscp_buckets = [0u64; 64];
    let mut last_wire_session_id: Option<u64> = None;
    let mut last_wire_interval_us: Option<u32> = None;
    let mut last_intended_dscp: Option<u8> = None;
    let mut last_received_dscp: Option<u8> = None;

    let mut tx_gap_hist = GapHistogram::default();
    let mut rx_gap_hist = GapHistogram::default();
    let mut rx_queue_delay_hist = GapHistogram::default();
    let mut max_tx_gap_ns: u64 = 0;
    let mut max_rx_gap_ns: u64 = 0;
    let mut max_rx_queue_delay_ns: u64 = 0;
    let mut total_rx_gaps: u64 = 0;
    let mut rx_long_gaps: u64 = 0;
    let mut expected_events: u64 = 0;
    let mut event_send_failed = false;

    let rx_long_gap_threshold_us = opts
        .expect_interval
        .map(|d| (d.as_nanos() as f64 / 1000.0) * opts.long_gap_multiplier);
    // Consecutive packets arriving closer than 25% of expected interval indicate compressed release bunching.
    let burst_gap_threshold_ns = opts
        .expect_interval
        .map(|d| ((d.as_nanos() as u64) / 4).max(1));
    let burst_thresh_for_classify = burst_gap_threshold_ns.unwrap_or(0);
    // Dequeue delay >= max(expect_interval / 2, 1 ms) (or 2 ms when interval unspecified)
    // indicates the datagram waited in the local kernel RX buffer before userspace recvmsg.
    let vm_delay_threshold_ns = opts
        .expect_interval
        .map(|d| ((d.as_nanos() as u64) / 2).max(1_000_000))
        .unwrap_or(2_000_000);

    let mut prev_pkt_seq: Option<u64> = None;
    let mut prev_pkt_tx_ns: Option<u64> = None;
    let mut prev_pkt_t_ns: u64 = 0;
    let mut prev_pkt_unix_ns: u64 = 0;
    let mut prev_pkt_kernel_rx_ns: Option<u64> = None;
    let mut prev_pkt_queue_delay_ns: u64 = 0;
    let mut prev_pkt_clock_step: bool = false;
    let mut prev_pkt_socket_drop_delta: u64 = 0;
    let mut prev_pkt_wire_session_id: Option<u64> = None;
    let mut prev_pkt_wire_interval_us: Option<u32> = None;
    let mut prev_pkt_intended_dscp: Option<u8> = None;
    let mut prev_pkt_received_dscp: Option<u8> = None;
    let mut prev_pkt_received_tos: Option<u8> = None;
    let mut burst = BurstTrackerCore::new();
    let mut burst_meta = BurstMeta::default();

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

        let meta = match recv_with_metadata(&socket, &mut buf) {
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
        let n = meta.bytes_read;

        // Capture userspace dequeue timestamp immediately after recvmsg returns.
        let now = Instant::now();
        let userspace_rx_unix_ns = unix_now_ns();
        let t_ns = now.duration_since(start).as_nanos().min(u64::MAX as u128) as u64;
        let pkt_unix_ns = userspace_rx_unix_ns;

        let kernel_rx_unix_ns = meta.kernel_rx_unix_ns;
        if kernel_rx_unix_ns.is_some() {
            kernel_ts_packets = kernel_ts_packets.saturating_add(1);
        }

        let socket_drop_delta = meta
            .rx_socket_drops_raw
            .map(|raw| drop_tracker.observe(raw))
            .unwrap_or(0);
        if socket_drop_delta > 0 {
            stats
                .rx_socket_drops
                .store(drop_tracker.total_drops, Ordering::Relaxed);
        }

        if let Some(expected) = opts.expect_bytes
            && n != expected
        {
            size_mismatches += 1;
            stats
                .size_mismatches
                .store(size_mismatches, Ordering::Relaxed);
        }

        let received_tos = meta.received_tos;
        let received_dscp = meta.received_dscp;
        if let Some(rx_dscp) = received_dscp {
            received_tos_packets = received_tos_packets.saturating_add(1);
            last_received_dscp = Some(rx_dscp);
            let idx = (rx_dscp & 0x3f) as usize;
            received_dscp_buckets[idx] = received_dscp_buckets[idx].saturating_add(1);
        }

        let decoded = decode_stamped_packet(&buf[..n]);
        let raw_rx_gap_ns = last_rx_time
            .map(|prev_rx| now.duration_since(prev_rx).as_nanos().min(u64::MAX as u128) as u64);
        let raw_rx_gap_us = raw_rx_gap_ns.map(|g| g as f64 / 1000.0);

        let rx_timing = evaluate_rx_packet(
            last_kernel_rx_ns,
            kernel_rx_unix_ns,
            last_userspace_rx_ns,
            userspace_rx_unix_ns,
            raw_rx_gap_ns,
            socket_drop_delta,
            0,
            burst_thresh_for_classify,
            vm_delay_threshold_ns,
            DEFAULT_CLOCK_STEP_TOLERANCE_NS,
        );
        let kernel_rx_gap_ns = rx_timing.kernel_rx_gap_ns;
        let kernel_rx_gap_us = kernel_rx_gap_ns.map(|g| g as f64 / 1000.0);
        let queue_delay_ns = rx_timing.queue_delay_ns;
        let rx_queue_delay_us = queue_delay_ns.map(|d| d as f64 / 1000.0);
        let pkt_clock_step = rx_timing.clock_step;

        let mut cur_seq: Option<u64> = None;
        let mut cur_tx_ns: Option<u64> = None;
        let mut cur_tx_gap_us: Option<f64> = None;
        let mut cur_wire_session_id: Option<u64> = None;
        let mut cur_wire_interval_us: Option<u32> = None;
        let mut cur_intended_dscp: Option<u8> = None;
        let mut cur_rx_packet_kind: Option<RxPacketKindJson> = None;
        let mut missing_seq_count: u64 = 0;

        if let Some(hdr) = decoded {
            cur_seq = Some(hdr.seq);
            cur_tx_ns = Some(hdr.tx_ns);
            if let Some(v2) = hdr.v2 {
                v2_packets = v2_packets.saturating_add(1);
                stats.v2_packets.store(v2_packets, Ordering::Relaxed);
                cur_wire_session_id = Some(v2.session_id);
                cur_wire_interval_us = Some(v2.interval_us);
                cur_intended_dscp = Some(v2.intended_dscp);
                if let Some(rx_dscp) = received_dscp
                    && is_dscp_remarked(v2.intended_dscp, rx_dscp)
                {
                    dscp_mismatches = dscp_mismatches.saturating_add(1);
                    stats
                        .dscp_mismatches
                        .store(dscp_mismatches, Ordering::Relaxed);
                }
            }
            let (outcome, tx_gap_ns_opt) = seq_state.on_stamped(
                hdr.seq,
                hdr.tx_ns,
                opts.multi_session,
                raw_rx_gap_ns,
                cur_wire_session_id,
            );
            stats.received.store(seq_state.received, Ordering::Relaxed);

            if let SeqOutcome::StaleSessionPacket {
                recovered_missing, ..
            } = outcome
            {
                stats
                    .stale_session_packets
                    .store(seq_state.stale_session_packets, Ordering::Relaxed);
                if recovered_missing {
                    stats.missing.store(seq_state.missing, Ordering::Relaxed);
                }
                // Delayed straggler from a retired session: check only dequeue-local clock
                // step and leave the active session's timing, burst, and metadata untouched.
                let stale_timing = evaluate_rx_packet(
                    None,
                    kernel_rx_unix_ns,
                    None,
                    userspace_rx_unix_ns,
                    None,
                    socket_drop_delta,
                    0,
                    burst_thresh_for_classify,
                    vm_delay_threshold_ns,
                    DEFAULT_CLOCK_STEP_TOLERANCE_NS,
                );
                if stale_timing.clock_step {
                    stats.clock_steps.fetch_add(1, Ordering::Relaxed);
                } else if let Some(qd) = stale_timing.queue_delay_ns {
                    rx_queue_delay_hist.record_ns(qd);
                    if qd > max_rx_queue_delay_ns {
                        max_rx_queue_delay_ns = qd;
                    }
                    stats.update_max_rx_queue_delay(qd);
                }
                attribution_counts.record(stale_timing.attribution);
                if let Some(ref etx) = event_tx {
                    expected_events += 1;
                    if etx
                        .send(SinkEventRaw {
                            kind: SinkEventKind::StaleSessionPacket,
                            rx_receipt_id: Some(seq_state.received),
                            t_ns,
                            unix_ns: pkt_unix_ns,
                            kernel_rx_unix_ns,
                            last_kernel_rx_unix_ns: None,
                            userspace_rx_unix_ns,
                            rx_queue_delay_us: stale_timing
                                .queue_delay_ns
                                .map(|d| d as f64 / 1000.0),
                            rx_socket_drops: socket_drop_delta,
                            attribution: RxAttributionJson::from(stale_timing.attribution),
                            seq: Some(hdr.seq),
                            prev_seq: None,
                            prev_wire_session_id: None,
                            rx_packet_kind: None,
                            clock_continuity: None,
                            tx_ns: Some(hdr.tx_ns),
                            from_seq: None,
                            to_seq: None,
                            missing_count: None,
                            recovered_missing: Some(recovered_missing),
                            rx_gap_us: None,
                            kernel_rx_gap_us: None,
                            tx_gap_us: None,
                            burst_count: None,
                            burst_span_us: None,
                            kernel_burst_span_us: None,
                            kernel_ts_count: None,
                            tx_span_us: None,
                            wire_session_id: cur_wire_session_id,
                            wire_interval_us: cur_wire_interval_us,
                            intended_dscp: cur_intended_dscp,
                            received_dscp,
                            received_tos,
                        })
                        .is_err()
                    {
                        event_send_failed = true;
                    }
                }
                continue;
            }

            if hdr.v2.is_some() {
                last_wire_session_id = cur_wire_session_id;
                last_wire_interval_us = cur_wire_interval_us;
                last_intended_dscp = cur_intended_dscp;
            } else if matches!(outcome, SeqOutcome::SessionReset { .. }) {
                last_wire_session_id = None;
                last_wire_interval_us = None;
                last_intended_dscp = None;
            }

            if let SeqOutcome::SessionReset { prev_highest_seq } = outcome {
                if let Some(rec) = burst.flush() {
                    let b_meta = std::mem::take(&mut burst_meta);
                    emit_burst(
                        rec,
                        b_meta,
                        burst_thresh_for_classify,
                        vm_delay_threshold_ns,
                        &event_tx,
                        &mut expected_events,
                        &mut event_send_failed,
                    );
                } else {
                    burst_meta = BurstMeta::default();
                }
                // Session reset starts a fresh timing epoch; check dequeue-local clock step
                // without comparing against the previous session's timestamps.
                let reset_timing = evaluate_rx_packet(
                    None,
                    kernel_rx_unix_ns,
                    None,
                    userspace_rx_unix_ns,
                    None,
                    socket_drop_delta,
                    0,
                    burst_thresh_for_classify,
                    vm_delay_threshold_ns,
                    DEFAULT_CLOCK_STEP_TOLERANCE_NS,
                );
                if reset_timing.clock_step {
                    stats.clock_steps.fetch_add(1, Ordering::Relaxed);
                } else if let Some(qd) = reset_timing.queue_delay_ns {
                    rx_queue_delay_hist.record_ns(qd);
                    if qd > max_rx_queue_delay_ns {
                        max_rx_queue_delay_ns = qd;
                    }
                    stats.update_max_rx_queue_delay(qd);
                }
                attribution_counts.record(reset_timing.attribution);
                last_rx_time = Some(now);
                last_kernel_rx_ns = kernel_rx_unix_ns;
                last_userspace_rx_ns = Some(userspace_rx_unix_ns);
                prev_pkt_seq = cur_seq;
                prev_pkt_tx_ns = cur_tx_ns;
                prev_pkt_t_ns = t_ns;
                prev_pkt_unix_ns = pkt_unix_ns;
                prev_pkt_kernel_rx_ns = kernel_rx_unix_ns;
                prev_pkt_queue_delay_ns = reset_timing.queue_delay_ns.unwrap_or(0);
                prev_pkt_clock_step = reset_timing.clock_step;
                prev_pkt_socket_drop_delta = socket_drop_delta;
                prev_pkt_wire_session_id = cur_wire_session_id;
                prev_pkt_wire_interval_us = cur_wire_interval_us;
                prev_pkt_intended_dscp = cur_intended_dscp;
                prev_pkt_received_dscp = received_dscp;
                prev_pkt_received_tos = received_tos;
                if let Some(ref etx) = event_tx {
                    expected_events += 1;
                    if etx
                        .send(SinkEventRaw {
                            kind: SinkEventKind::SessionReset,
                            rx_receipt_id: Some(seq_state.received),
                            t_ns,
                            unix_ns: pkt_unix_ns,
                            kernel_rx_unix_ns,
                            last_kernel_rx_unix_ns: None,
                            userspace_rx_unix_ns,
                            rx_queue_delay_us: reset_timing
                                .queue_delay_ns
                                .map(|d| d as f64 / 1000.0),
                            rx_socket_drops: socket_drop_delta,
                            attribution: RxAttributionJson::from(reset_timing.attribution),
                            seq: Some(hdr.seq),
                            prev_seq: None,
                            prev_wire_session_id: None,
                            rx_packet_kind: None,
                            clock_continuity: None,
                            tx_ns: Some(hdr.tx_ns),
                            from_seq: Some(prev_highest_seq),
                            to_seq: None,
                            missing_count: None,
                            recovered_missing: None,
                            rx_gap_us: raw_rx_gap_us,
                            kernel_rx_gap_us: None,
                            tx_gap_us: None,
                            burst_count: None,
                            burst_span_us: None,
                            kernel_burst_span_us: None,
                            kernel_ts_count: None,
                            tx_span_us: None,
                            wire_session_id: cur_wire_session_id,
                            wire_interval_us: cur_wire_interval_us,
                            intended_dscp: cur_intended_dscp,
                            received_dscp,
                            received_tos,
                        })
                        .is_err()
                    {
                        event_send_failed = true;
                    }
                }
                continue;
            }

            if let Some(tx_gap_ns) = tx_gap_ns_opt {
                tx_gap_hist.record_ns(tx_gap_ns);
                if tx_gap_ns > max_tx_gap_ns {
                    max_tx_gap_ns = tx_gap_ns;
                }
                cur_tx_gap_us = Some(tx_gap_ns as f64 / 1000.0);
            }

            match outcome {
                SeqOutcome::FirstPacket
                | SeqOutcome::SessionReset { .. }
                | SeqOutcome::StaleSessionPacket { .. } => {}
                SeqOutcome::InOrder => {
                    cur_rx_packet_kind = Some(RxPacketKindJson::InOrder);
                }
                SeqOutcome::GapSkipped {
                    from_seq,
                    to_seq,
                    gap,
                } => {
                    cur_rx_packet_kind = Some(RxPacketKindJson::GapSkipped);
                    missing_seq_count = gap;
                    stats.missing.store(seq_state.missing, Ordering::Relaxed);
                    if let Some(ref etx) = event_tx {
                        let pkt_attr = classify_rx_event(
                            kernel_rx_gap_ns,
                            queue_delay_ns.unwrap_or(0),
                            socket_drop_delta,
                            missing_seq_count,
                            burst_thresh_for_classify,
                            vm_delay_threshold_ns,
                            pkt_clock_step,
                        );
                        expected_events += 1;
                        if etx
                            .send(SinkEventRaw {
                                kind: SinkEventKind::MissingSeq,
                                rx_receipt_id: Some(seq_state.received),
                                t_ns,
                                unix_ns: pkt_unix_ns,
                                kernel_rx_unix_ns,
                                last_kernel_rx_unix_ns: None,
                                userspace_rx_unix_ns,
                                rx_queue_delay_us,
                                rx_socket_drops: socket_drop_delta,
                                attribution: RxAttributionJson::from(pkt_attr),
                                seq: Some(hdr.seq),
                                prev_seq: prev_pkt_seq,
                                prev_wire_session_id: prev_pkt_wire_session_id,
                                rx_packet_kind: Some(RxPacketKindJson::GapSkipped),
                                clock_continuity: Some(!prev_pkt_clock_step && !pkt_clock_step),
                                tx_ns: Some(hdr.tx_ns),
                                from_seq: Some(from_seq),
                                to_seq: Some(to_seq),
                                missing_count: Some(gap),
                                recovered_missing: None,
                                rx_gap_us: raw_rx_gap_us,
                                kernel_rx_gap_us,
                                tx_gap_us: cur_tx_gap_us,
                                burst_count: None,
                                burst_span_us: None,
                                kernel_burst_span_us: None,
                                kernel_ts_count: None,
                                tx_span_us: None,
                                wire_session_id: cur_wire_session_id,
                                wire_interval_us: cur_wire_interval_us,
                                intended_dscp: cur_intended_dscp,
                                received_dscp,
                                received_tos,
                            })
                            .is_err()
                        {
                            event_send_failed = true;
                        }
                    }
                }
                SeqOutcome::LatePacket { recovered_missing } => {
                    stats
                        .out_of_order
                        .store(seq_state.out_of_order, Ordering::Relaxed);
                    if recovered_missing {
                        stats.missing.store(seq_state.missing, Ordering::Relaxed);
                    }
                    // Duplicate or out-of-order late arrival is not a new frontier packet:
                    // evaluate only dequeue-local timing so its arrival gap never counts as
                    // wire_burst, never emits a spurious rx_long_gap, and never mutates the
                    // active frontier (rx_gap_hist, last_* timestamps, burst tracker, prev_pkt_*).
                    let late_timing = evaluate_rx_packet(
                        None,
                        kernel_rx_unix_ns,
                        None,
                        userspace_rx_unix_ns,
                        None,
                        socket_drop_delta,
                        0,
                        burst_thresh_for_classify,
                        vm_delay_threshold_ns,
                        DEFAULT_CLOCK_STEP_TOLERANCE_NS,
                    );
                    if late_timing.clock_step {
                        stats.clock_steps.fetch_add(1, Ordering::Relaxed);
                    } else if let Some(qd) = late_timing.queue_delay_ns {
                        rx_queue_delay_hist.record_ns(qd);
                        if qd > max_rx_queue_delay_ns {
                            max_rx_queue_delay_ns = qd;
                        }
                        stats.update_max_rx_queue_delay(qd);
                    }
                    attribution_counts.record(late_timing.attribution);
                    if let Some(ref etx) = event_tx {
                        expected_events += 1;
                        let packet_kind = if recovered_missing {
                            RxPacketKindJson::LateRecovery
                        } else {
                            RxPacketKindJson::Duplicate
                        };
                        if etx
                            .send(SinkEventRaw {
                                kind: SinkEventKind::LateRecovery,
                                rx_receipt_id: Some(seq_state.received),
                                t_ns,
                                unix_ns: pkt_unix_ns,
                                kernel_rx_unix_ns,
                                last_kernel_rx_unix_ns: None,
                                userspace_rx_unix_ns,
                                rx_queue_delay_us: late_timing
                                    .queue_delay_ns
                                    .map(|d| d as f64 / 1000.0),
                                rx_socket_drops: socket_drop_delta,
                                attribution: RxAttributionJson::from(late_timing.attribution),
                                seq: Some(hdr.seq),
                                prev_seq: prev_pkt_seq,
                                prev_wire_session_id: prev_pkt_wire_session_id,
                                rx_packet_kind: Some(packet_kind),
                                clock_continuity: Some(!prev_pkt_clock_step && !pkt_clock_step),
                                tx_ns: Some(hdr.tx_ns),
                                from_seq: None,
                                to_seq: None,
                                missing_count: None,
                                recovered_missing: Some(recovered_missing),
                                rx_gap_us: raw_rx_gap_us,
                                kernel_rx_gap_us,
                                tx_gap_us: None,
                                burst_count: None,
                                burst_span_us: None,
                                kernel_burst_span_us: None,
                                kernel_ts_count: None,
                                tx_span_us: None,
                                wire_session_id: cur_wire_session_id,
                                wire_interval_us: cur_wire_interval_us,
                                intended_dscp: cur_intended_dscp,
                                received_dscp,
                                received_tos,
                            })
                            .is_err()
                        {
                            event_send_failed = true;
                        }
                    }
                    continue;
                }
            }
        } else {
            seq_state.on_invalid_magic();
            stats.received.store(seq_state.received, Ordering::Relaxed);
            stats
                .invalid_magic
                .store(seq_state.invalid_magic, Ordering::Relaxed);
        }

        if pkt_clock_step {
            stats.clock_steps.fetch_add(1, Ordering::Relaxed);
        } else if let Some(qd) = queue_delay_ns {
            rx_queue_delay_hist.record_ns(qd);
            if qd > max_rx_queue_delay_ns {
                max_rx_queue_delay_ns = qd;
            }
            stats.update_max_rx_queue_delay(qd);
        }

        let pkt_attr = classify_rx_event(
            kernel_rx_gap_ns,
            queue_delay_ns.unwrap_or(0),
            socket_drop_delta,
            missing_seq_count,
            burst_thresh_for_classify,
            vm_delay_threshold_ns,
            pkt_clock_step,
        );
        attribution_counts.record(pkt_attr);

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
        last_kernel_rx_ns = kernel_rx_unix_ns;
        last_userspace_rx_ns = Some(userspace_rx_unix_ns);

        if let (Some(b_thresh), Some(gap_ns)) = (burst_gap_threshold_ns, cur_rx_gap_ns) {
            let was_active = burst.active;
            if gap_ns < b_thresh {
                if !was_active {
                    burst_meta = BurstMeta {
                        first_kernel_rx_ns: prev_pkt_kernel_rx_ns,
                        last_kernel_rx_ns: kernel_rx_unix_ns,
                        first_userspace_rx_ns: prev_pkt_unix_ns,
                        has_kernel_ts: prev_pkt_kernel_rx_ns.is_some()
                            || kernel_rx_unix_ns.is_some(),
                        kernel_ts_count: (prev_pkt_kernel_rx_ns.is_some() as u64)
                            + (kernel_rx_unix_ns.is_some() as u64),
                        clock_step: prev_pkt_clock_step || pkt_clock_step,
                        max_queue_delay_ns: prev_pkt_queue_delay_ns
                            .max(queue_delay_ns.unwrap_or(0)),
                        min_kernel_gap_ns: kernel_rx_gap_ns,
                        max_kernel_gap_ns: kernel_rx_gap_ns,
                        socket_drops: prev_pkt_socket_drop_delta.saturating_add(socket_drop_delta),
                        wire_session_id: prev_pkt_wire_session_id.or(cur_wire_session_id),
                        wire_interval_us: prev_pkt_wire_interval_us.or(cur_wire_interval_us),
                        intended_dscp: prev_pkt_intended_dscp.or(cur_intended_dscp),
                        received_dscp: prev_pkt_received_dscp.or(received_dscp),
                        received_tos: prev_pkt_received_tos.or(received_tos),
                    };
                } else {
                    burst_meta.has_kernel_ts =
                        burst_meta.has_kernel_ts || kernel_rx_unix_ns.is_some();
                    if kernel_rx_unix_ns.is_some() {
                        burst_meta.last_kernel_rx_ns = kernel_rx_unix_ns;
                        burst_meta.kernel_ts_count = burst_meta.kernel_ts_count.saturating_add(1);
                    }
                    burst_meta.clock_step = burst_meta.clock_step || pkt_clock_step;
                    burst_meta.max_queue_delay_ns = burst_meta
                        .max_queue_delay_ns
                        .max(queue_delay_ns.unwrap_or(0));
                    if let Some(kg) = kernel_rx_gap_ns {
                        burst_meta.min_kernel_gap_ns = Some(
                            burst_meta
                                .min_kernel_gap_ns
                                .map_or(kg, |cur_min| cur_min.min(kg)),
                        );
                        burst_meta.max_kernel_gap_ns = Some(
                            burst_meta
                                .max_kernel_gap_ns
                                .map_or(kg, |cur_max| cur_max.max(kg)),
                        );
                    }
                    burst_meta.socket_drops =
                        burst_meta.socket_drops.saturating_add(socket_drop_delta);
                }
            }
            if let Some(rec) = burst.observe(
                gap_ns,
                b_thresh,
                prev_pkt_seq,
                cur_seq,
                prev_pkt_t_ns,
                t_ns,
                prev_pkt_unix_ns,
                prev_pkt_tx_ns,
                cur_tx_ns,
            ) {
                let b_meta = std::mem::take(&mut burst_meta);
                emit_burst(
                    rec,
                    b_meta,
                    burst_thresh_for_classify,
                    vm_delay_threshold_ns,
                    &event_tx,
                    &mut expected_events,
                    &mut event_send_failed,
                );
            } else if gap_ns >= b_thresh && was_active {
                burst_meta = BurstMeta::default();
            }
        }

        let gap_prev_seq = prev_pkt_seq;
        let gap_prev_wire_session_id = prev_pkt_wire_session_id;
        let (gap_attr, gap_clock_continuous) = classify_rx_long_gap_attribution(
            pkt_attr,
            prev_pkt_clock_step,
            pkt_clock_step,
            socket_drop_delta,
        );
        let gap_clock_continuity = Some(gap_clock_continuous);

        prev_pkt_seq = cur_seq;
        prev_pkt_tx_ns = cur_tx_ns;
        prev_pkt_t_ns = t_ns;
        prev_pkt_unix_ns = pkt_unix_ns;
        prev_pkt_kernel_rx_ns = kernel_rx_unix_ns;
        prev_pkt_queue_delay_ns = queue_delay_ns.unwrap_or(0);
        prev_pkt_clock_step = pkt_clock_step;
        prev_pkt_socket_drop_delta = socket_drop_delta;
        prev_pkt_wire_session_id = cur_wire_session_id;
        prev_pkt_wire_interval_us = cur_wire_interval_us;
        prev_pkt_intended_dscp = cur_intended_dscp;
        prev_pkt_received_dscp = received_dscp;
        prev_pkt_received_tos = received_tos;

        if is_rx_long_gap && let Some(ref etx) = event_tx {
            expected_events += 1;
            if etx
                .send(SinkEventRaw {
                    kind: SinkEventKind::RxLongGap,
                    rx_receipt_id: Some(seq_state.received),
                    t_ns,
                    unix_ns: pkt_unix_ns,
                    kernel_rx_unix_ns,
                    last_kernel_rx_unix_ns: None,
                    userspace_rx_unix_ns,
                    rx_queue_delay_us,
                    rx_socket_drops: socket_drop_delta,
                    attribution: RxAttributionJson::from(gap_attr),
                    seq: cur_seq,
                    prev_seq: gap_prev_seq,
                    prev_wire_session_id: gap_prev_wire_session_id,
                    rx_packet_kind: cur_rx_packet_kind,
                    clock_continuity: gap_clock_continuity,
                    tx_ns: cur_tx_ns,
                    from_seq: None,
                    to_seq: None,
                    missing_count: None,
                    recovered_missing: None,
                    rx_gap_us: cur_rx_gap_us,
                    kernel_rx_gap_us,
                    tx_gap_us: cur_tx_gap_us,
                    burst_count: None,
                    burst_span_us: None,
                    kernel_burst_span_us: None,
                    kernel_ts_count: None,
                    tx_span_us: None,
                    wire_session_id: cur_wire_session_id,
                    wire_interval_us: cur_wire_interval_us,
                    intended_dscp: cur_intended_dscp,
                    received_dscp,
                    received_tos,
                })
                .is_err()
            {
                event_send_failed = true;
            }
        }
    }

    if let Some(rec) = burst.flush() {
        let b_meta = std::mem::take(&mut burst_meta);
        emit_burst(
            rec,
            b_meta,
            burst_thresh_for_classify,
            vm_delay_threshold_ns,
            &event_tx,
            &mut expected_events,
            &mut event_send_failed,
        );
    }

    drop(event_tx);

    let received = seq_state.received;
    let missing = seq_state.missing;
    let out_of_order = seq_state.out_of_order;
    let invalid_magic = seq_state.invalid_magic;
    let session_resets = seq_state.session_resets;
    let stale_session_packets = seq_state.stale_session_packets;
    let missing_window_overflow = seq_state.missing_window_overflow;
    let closing_ledger_overflow = seq_state.closing_ledger_overflow;
    let loss_accounting_provisional = seq_state.loss_accounting_provisional();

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

    let rx_queue_delay_max_us = max_rx_queue_delay_ns as f64 / 1000.0;
    let rx_queue_delay_p50_us = rx_queue_delay_hist.percentile_us(0.50, rx_queue_delay_max_us);
    let rx_queue_delay_p99_us = rx_queue_delay_hist.percentile_us(0.99, rx_queue_delay_max_us);
    let rx_queue_delay_p999_us = rx_queue_delay_hist.percentile_us(0.999, rx_queue_delay_max_us);
    let rx_socket_drops = drop_tracker.total_drops;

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

    let mut received_dscp_counts = BTreeMap::new();
    for (cp, &count) in received_dscp_buckets.iter().enumerate() {
        if count > 0 {
            received_dscp_counts.insert(cp as u8, count);
        }
    }

    let mut summary = SinkSummary {
        started_at_utc,
        started_at_unix_ns,
        ended_at_utc,
        ended_at_unix_ns,
        bind: local_addr,
        kernel_ts_source: caps.kernel_ts_source,
        kernel_ts_packets,
        recv_tos_enabled: caps.recv_tos_enabled,
        received_tos_packets,
        v2_packets,
        wire_session_id: last_wire_session_id,
        wire_interval_us: last_wire_interval_us,
        intended_dscp: last_intended_dscp,
        received_dscp: last_received_dscp,
        dscp_mismatches,
        received_dscp_counts,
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
        rx_queue_delay_p50_us,
        rx_queue_delay_p99_us,
        rx_queue_delay_p999_us,
        rx_queue_delay_max_us,
        rx_socket_drops,
        attribution: attribution_counts,
        rx_long_gaps,
        rx_long_gap_pct,
        loss_pct,
        session_resets,
        stale_session_packets,
        missing_window_overflow,
        closing_ledger_overflow,
        loss_accounting_provisional,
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

    fn emit_burst_once(
        rec: BurstRecordCore,
        meta: BurstMeta,
        burst_gap_threshold_ns: u64,
        vm_delay_threshold_ns: u64,
    ) -> SinkEventRaw {
        let (tx, rx) = mpsc::channel();
        let etx = Some(tx);
        let mut expected = 0u64;
        let mut failed = false;
        emit_burst(
            rec,
            meta,
            burst_gap_threshold_ns,
            vm_delay_threshold_ns,
            &etx,
            &mut expected,
            &mut failed,
        );
        assert_eq!(expected, 1);
        assert!(!failed);
        rx.recv().expect("expected burst event")
    }

    #[test]
    fn emit_burst_requires_full_range_kernel_compression_for_wire_burst() {
        let burst_thresh = 625_000; // 2.5ms / 4
        let vm_thresh = 1_250_000;
        let base_rec = BurstRecordCore {
            from_seq: Some(10),
            to_seq: Some(12),
            count: 3,
            first_t_ns: 100_000_000,
            last_t_ns: 100_400_000,
            first_unix_ns: 1_700_000_000_000_000_000,
            first_tx_ns: Some(25_000_000),
            last_tx_ns: Some(30_000_000), // 5000 us TX span across 3 packets
        };

        // 1. Full-range verified kernel compression: 3/3 kernel timestamps, 400us kernel span,
        //    all kernel gaps < 625us -> WireBurst with kernel_burst_span_us populated.
        let verified_meta = BurstMeta {
            first_kernel_rx_ns: Some(1_700_000_000_000_000_000),
            last_kernel_rx_ns: Some(1_700_000_000_000_400_000),
            first_userspace_rx_ns: 1_700_000_000_000_050_000,
            has_kernel_ts: true,
            kernel_ts_count: 3,
            clock_step: false,
            max_queue_delay_ns: 50_000,
            min_kernel_gap_ns: Some(150_000),
            max_kernel_gap_ns: Some(250_000),
            ..BurstMeta::default()
        };
        let ev = emit_burst_once(base_rec, verified_meta, burst_thresh, vm_thresh);
        assert_eq!(ev.attribution, RxAttributionJson::WireBurst);
        assert_eq!(ev.last_kernel_rx_unix_ns, Some(1_700_000_000_000_400_000));
        assert_eq!(ev.kernel_burst_span_us, Some(400.0));
        assert_eq!(ev.kernel_ts_count, Some(3));

        // 2. Userspace-only bunching (no kernel timestamps) -> OnTime, never WireBurst.
        let no_kts_meta = BurstMeta {
            first_userspace_rx_ns: 1_700_000_000_000_050_000,
            ..BurstMeta::default()
        };
        let ev_no_kts = emit_burst_once(base_rec, no_kts_meta, burst_thresh, vm_thresh);
        assert_eq!(ev_no_kts.attribution, RxAttributionJson::OnTime);
        assert_eq!(ev_no_kts.kernel_burst_span_us, None);
        assert_eq!(ev_no_kts.kernel_ts_count, Some(0));

        // 3. Partial kernel timestamps (2 of 3) -> kernel_burst_span_us=None, OnTime (never WireBurst).
        let partial_kts_meta = BurstMeta {
            kernel_ts_count: 2,
            ..verified_meta
        };
        let ev_partial = emit_burst_once(base_rec, partial_kts_meta, burst_thresh, vm_thresh);
        assert_eq!(ev_partial.attribution, RxAttributionJson::OnTime);
        assert_eq!(ev_partial.kernel_burst_span_us, None);
        assert_eq!(ev_partial.kernel_ts_count, Some(2));

        // 4. Single short kernel interval inside an uncompressed full-range kernel span
        //    (min_kernel_gap=100us, max_kernel_gap=2500us, span=2600us vs 5000us TX) -> OnTime.
        let single_short_meta = BurstMeta {
            last_kernel_rx_ns: Some(1_700_000_000_002_600_000),
            min_kernel_gap_ns: Some(100_000),
            max_kernel_gap_ns: Some(2_500_000),
            ..verified_meta
        };
        let ev_single = emit_burst_once(base_rec, single_short_meta, burst_thresh, vm_thresh);
        assert_eq!(ev_single.attribution, RxAttributionJson::OnTime);
        assert_eq!(ev_single.kernel_burst_span_us, Some(2_600.0));
        assert_eq!(ev_single.kernel_ts_count, Some(3));

        // 5. Clock step invalidates kernel_burst_span_us and classifies ClockStep.
        let clock_step_meta = BurstMeta {
            clock_step: true,
            ..verified_meta
        };
        let ev_step = emit_burst_once(base_rec, clock_step_meta, burst_thresh, vm_thresh);
        assert_eq!(ev_step.attribution, RxAttributionJson::ClockStep);
        assert_eq!(ev_step.kernel_burst_span_us, None);

        // 6. Unstamped burst requires full kernel_ts_count and max_kernel_gap_ns < threshold.
        let unstamped_rec = BurstRecordCore {
            first_tx_ns: None,
            last_tx_ns: None,
            ..base_rec
        };
        let ev_unstamped_ok =
            emit_burst_once(unstamped_rec, verified_meta, burst_thresh, vm_thresh);
        assert_eq!(ev_unstamped_ok.attribution, RxAttributionJson::WireBurst);
        assert_eq!(ev_unstamped_ok.kernel_burst_span_us, Some(400.0));

        let ev_unstamped_wide =
            emit_burst_once(unstamped_rec, single_short_meta, burst_thresh, vm_thresh);
        assert_eq!(ev_unstamped_wide.attribution, RxAttributionJson::OnTime);
    }

    #[test]
    fn classify_rx_long_gap_attribution_handles_predecessor_clock_step() {
        // Neither predecessor nor current packet had a clock step -> preserve pkt_attr, continuity=true.
        assert_eq!(
            classify_rx_long_gap_attribution(RxAttribution::OnTime, false, false, 0),
            (RxAttribution::OnTime, true)
        );
        assert_eq!(
            classify_rx_long_gap_attribution(RxAttribution::WireBurst, false, false, 0),
            (RxAttribution::WireBurst, true)
        );

        // Predecessor clock step conservatively marks gap ClockStep when socket drops == 0.
        assert_eq!(
            classify_rx_long_gap_attribution(RxAttribution::OnTime, true, false, 0),
            (RxAttribution::ClockStep, false)
        );
        assert_eq!(
            classify_rx_long_gap_attribution(RxAttribution::WireBurst, true, false, 0),
            (RxAttribution::ClockStep, false)
        );
        assert_eq!(
            classify_rx_long_gap_attribution(RxAttribution::WireLoss, true, false, 0),
            (RxAttribution::ClockStep, false)
        );

        // Current-packet clock step also marks ClockStep with continuity=false.
        assert_eq!(
            classify_rx_long_gap_attribution(RxAttribution::OnTime, false, true, 0),
            (RxAttribution::ClockStep, false)
        );

        // Socket drops still outrank ClockStep while reporting broken clock continuity.
        assert_eq!(
            classify_rx_long_gap_attribution(RxAttribution::RxSocketDrop, true, false, 3),
            (RxAttribution::RxSocketDrop, false)
        );
    }

    #[test]
    fn delayed_duplicate_isolated_from_frontier_and_rx_long_gap_emits_predecessor() {
        use crate::wire::{V2_HEADER_LEN, encode_stamped_v2};

        let dir = tempfile::tempdir().expect("tempdir");

        // 1. Delayed duplicate arrives 25 ms after seq 1 (long-gap threshold = 10 ms):
        //    must emit LateRecovery (rx_packet_kind=duplicate), never RxLongGap,
        //    never increment rx_long_gaps, and never count as wire_burst.
        let dup_log = dir.path().join("dup.jsonl");
        let (sink_sock, sink_addr) =
            bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");
        let stop = Arc::new(AtomicBool::new(false));
        let stop_rx = Arc::clone(&stop);
        let dup_log_rx = dup_log.clone();
        let handle = thread::spawn(move || {
            run_sink_on_socket(
                sink_sock,
                SinkOptions {
                    bind: sink_addr,
                    duration: None,
                    expect_interval: Some(Duration::from_millis(5)),
                    expect_bytes: Some(V2_HEADER_LEN),
                    expect_stamped: true,
                    long_gap_multiplier: 2.0,
                    max_long_gap_pct: 100.0,
                    max_loss_pct: 100.0,
                    event_log_path: Some(dup_log_rx),
                    multi_session: true,
                },
                stop_rx,
            )
        });

        let tx = UdpSocket::bind("127.0.0.1:0").expect("bind tx");
        let mut pkt = [0u8; V2_HEADER_LEN];
        let sid = 0x1234_5678u64;
        assert!(encode_stamped_v2(&mut pkt, 0, 0, sid, 5_000, 0));
        tx.send_to(&pkt, sink_addr).unwrap();
        thread::sleep(Duration::from_millis(2));
        assert!(encode_stamped_v2(&mut pkt, 1, 5_000_000, sid, 5_000, 0));
        tx.send_to(&pkt, sink_addr).unwrap();
        thread::sleep(Duration::from_millis(25));
        // Duplicate seq 1 after 25 ms pause.
        tx.send_to(&pkt, sink_addr).unwrap();
        thread::sleep(Duration::from_millis(30));

        stop.store(true, Ordering::Relaxed);
        let summary = handle.join().expect("join").expect("sink ok");
        assert_eq!(summary.received, 3);
        assert_eq!(summary.out_of_order, 1);
        assert_eq!(summary.rx_long_gaps, 0);
        assert_eq!(summary.attribution.wire_burst, 0);
        let attr_total = summary.attribution.on_time
            + summary.attribution.wire_burst
            + summary.attribution.vm_read_delay
            + summary.attribution.clock_step
            + summary.attribution.rx_socket_drop
            + summary.attribution.wire_loss;
        assert_eq!(attr_total, summary.received);

        let lines: Vec<serde_json::Value> = std::fs::read_to_string(&dup_log)
            .expect("read dup log")
            .lines()
            .map(|l| serde_json::from_str(l).expect("valid json"))
            .collect();
        assert!(
            !lines
                .iter()
                .any(|v| v["event"].as_str() == Some("rx_long_gap")),
            "delayed duplicate must not emit rx_long_gap"
        );
        let dup_ev = lines
            .iter()
            .find(|v| v["event"].as_str() == Some("late_recovery"))
            .expect("late_recovery event for duplicate");
        assert_eq!(dup_ev["seq"].as_u64(), Some(1));
        assert_eq!(dup_ev["prev_seq"].as_u64(), Some(1));
        assert_eq!(dup_ev["wire_session_id"].as_u64(), Some(sid));
        assert_eq!(dup_ev["prev_wire_session_id"].as_u64(), Some(sid));
        assert_eq!(dup_ev["rx_packet_kind"].as_str(), Some("duplicate"));
        assert_eq!(dup_ev["recovered_missing"].as_bool(), Some(false));
        assert_eq!(dup_ev["clock_continuity"].as_bool(), Some(true));

        // 2. Late recovery (seq 2 after seq 4) preserves frontier prev_seq=4 for seq 5,
        //    and subsequent InOrder & GapSkipped RxLongGaps emit full predecessor identity.
        let frontier_log = dir.path().join("frontier.jsonl");
        let (sink_sock2, sink_addr2) =
            bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink2");
        let stop2 = Arc::new(AtomicBool::new(false));
        let stop2_rx = Arc::clone(&stop2);
        let frontier_log_rx = frontier_log.clone();
        let handle2 = thread::spawn(move || {
            run_sink_on_socket(
                sink_sock2,
                SinkOptions {
                    bind: sink_addr2,
                    duration: None,
                    expect_interval: Some(Duration::from_millis(5)),
                    expect_bytes: Some(V2_HEADER_LEN),
                    expect_stamped: true,
                    long_gap_multiplier: 2.0,
                    max_long_gap_pct: 100.0,
                    max_loss_pct: 100.0,
                    event_log_path: Some(frontier_log_rx),
                    multi_session: true,
                },
                stop2_rx,
            )
        });

        let sid2 = 0xCAFE_BABEu64;
        assert!(encode_stamped_v2(&mut pkt, 0, 0, sid2, 5_000, 0));
        tx.send_to(&pkt, sink_addr2).unwrap();
        thread::sleep(Duration::from_millis(2));
        assert!(encode_stamped_v2(&mut pkt, 1, 5_000_000, sid2, 5_000, 0));
        tx.send_to(&pkt, sink_addr2).unwrap();
        thread::sleep(Duration::from_millis(2));
        // Skip seq 2, 3 -> send seq 4.
        assert!(encode_stamped_v2(&mut pkt, 4, 20_000_000, sid2, 5_000, 0));
        tx.send_to(&pkt, sink_addr2).unwrap();
        thread::sleep(Duration::from_millis(2));
        // Late recovery of seq 2 must NOT overwrite frontier prev_pkt_seq (4).
        assert!(encode_stamped_v2(&mut pkt, 2, 10_000_000, sid2, 5_000, 0));
        tx.send_to(&pkt, sink_addr2).unwrap();
        // Long gap -> InOrder seq 5 (must report prev_seq=4, rx_packet_kind=in_order).
        thread::sleep(Duration::from_millis(25));
        assert!(encode_stamped_v2(&mut pkt, 5, 25_000_000, sid2, 5_000, 0));
        tx.send_to(&pkt, sink_addr2).unwrap();
        // Long gap -> GapSkipped seq 8 (must report prev_seq=5, rx_packet_kind=gap_skipped).
        thread::sleep(Duration::from_millis(25));
        assert!(encode_stamped_v2(&mut pkt, 8, 40_000_000, sid2, 5_000, 0));
        tx.send_to(&pkt, sink_addr2).unwrap();
        thread::sleep(Duration::from_millis(30));

        stop2.store(true, Ordering::Relaxed);
        let summary2 = handle2.join().expect("join2").expect("sink2 ok");
        assert_eq!(summary2.received, 6);
        assert_eq!(summary2.out_of_order, 1);
        assert_eq!(summary2.missing, 3); // (2,3) - 2 + (6,7) = 3
        assert!(summary2.rx_long_gaps >= 2);
        let attr_total2 = summary2.attribution.on_time
            + summary2.attribution.wire_burst
            + summary2.attribution.vm_read_delay
            + summary2.attribution.clock_step
            + summary2.attribution.rx_socket_drop
            + summary2.attribution.wire_loss;
        assert_eq!(attr_total2, summary2.received);

        let lines2: Vec<serde_json::Value> = std::fs::read_to_string(&frontier_log)
            .expect("read frontier log")
            .lines()
            .map(|l| serde_json::from_str(l).expect("valid json"))
            .collect();

        let rec_ev = lines2
            .iter()
            .find(|v| v["event"].as_str() == Some("late_recovery"))
            .expect("late_recovery event for seq 2");
        assert_eq!(rec_ev["seq"].as_u64(), Some(2));
        assert_eq!(rec_ev["prev_seq"].as_u64(), Some(4));
        assert_eq!(rec_ev["prev_wire_session_id"].as_u64(), Some(sid2));
        assert_eq!(rec_ev["rx_packet_kind"].as_str(), Some("late_recovery"));
        assert_eq!(rec_ev["recovered_missing"].as_bool(), Some(true));
        assert_eq!(rec_ev["clock_continuity"].as_bool(), Some(true));

        let gap_in_order = lines2
            .iter()
            .find(|v| v["event"].as_str() == Some("rx_long_gap") && v["seq"].as_u64() == Some(5))
            .expect("rx_long_gap on seq 5");
        assert_eq!(gap_in_order["prev_seq"].as_u64(), Some(4));
        assert_eq!(gap_in_order["prev_wire_session_id"].as_u64(), Some(sid2));
        assert_eq!(gap_in_order["wire_session_id"].as_u64(), Some(sid2));
        assert_eq!(gap_in_order["rx_packet_kind"].as_str(), Some("in_order"));
        assert_eq!(gap_in_order["clock_continuity"].as_bool(), Some(true));

        let gap_skipped = lines2
            .iter()
            .find(|v| v["event"].as_str() == Some("rx_long_gap") && v["seq"].as_u64() == Some(8))
            .expect("rx_long_gap on seq 8");
        assert_eq!(gap_skipped["prev_seq"].as_u64(), Some(5));
        assert_eq!(gap_skipped["prev_wire_session_id"].as_u64(), Some(sid2));
        assert_eq!(gap_skipped["wire_session_id"].as_u64(), Some(sid2));
        assert_eq!(gap_skipped["rx_packet_kind"].as_str(), Some("gap_skipped"));
        assert_eq!(gap_skipped["clock_continuity"].as_bool(), Some(true));
    }
}
