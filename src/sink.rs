use std::collections::HashSet;
use std::io;
use std::net::{SocketAddr, UdpSocket};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{Duration, Instant};

use serde::Serialize;

use crate::pacer::GapRing;
use crate::wire::decode_stamped;

/// Lock-free live counters updated by the sink RX thread for live TUI dashboards.
#[derive(Debug, Default)]
pub struct LiveSinkStats {
    pub received: AtomicU64,
    pub missing: AtomicU64,
    pub out_of_order: AtomicU64,
    pub size_mismatches: AtomicU64,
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
    pub long_gap_multiplier: f64,
    pub max_long_gap_pct: f64,
    pub max_loss_pct: f64,
}

impl Default for SinkOptions {
    fn default() -> Self {
        Self {
            bind: "127.0.0.1:54321".parse().unwrap(),
            duration: None,
            expect_interval: None,
            expect_bytes: None,
            long_gap_multiplier: 2.0,
            max_long_gap_pct: 1.0,
            max_loss_pct: 0.0,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct SinkSummary {
    pub bind: SocketAddr,
    pub received: u64,
    pub missing: u64,
    pub out_of_order: u64,
    pub size_mismatches: u64,
    pub invalid_magic: u64,
    pub tx_gap_p50_us: f64,
    pub tx_gap_p99_us: f64,
    pub tx_gap_max_us: f64,
    pub rx_gap_p50_us: f64,
    pub rx_gap_p99_us: f64,
    pub rx_gap_max_us: f64,
    pub rx_long_gaps: u64,
    pub rx_long_gap_pct: f64,
    pub loss_pct: f64,
    pub passed: bool,
    pub failures: Vec<String>,
}

impl SinkSummary {
    pub fn format_human(&self) -> String {
        let status = if self.passed { "PASS" } else { "FAIL" };
        let mut out = format!(
            "sink [{status}] bind={bind}: received={recv}, missing={miss} ({loss:.3}%), out_of_order={ooo}, size_mismatches={sm}\n\
             tx_gap_us: p50={tx50:.1}, p99={tx99:.1}, max={txmax:.1}\n\
             rx_gap_us: p50={rx50:.1}, p99={rx99:.1}, max={rxmax:.1}, rx_long_gaps={rxl} ({rxlp:.3}%)",
            bind = self.bind,
            recv = self.received,
            miss = self.missing,
            loss = self.loss_pct,
            ooo = self.out_of_order,
            sm = self.size_mismatches,
            tx50 = self.tx_gap_p50_us,
            tx99 = self.tx_gap_p99_us,
            txmax = self.tx_gap_max_us,
            rx50 = self.rx_gap_p50_us,
            rx99 = self.rx_gap_p99_us,
            rxmax = self.rx_gap_max_us,
            rxl = self.rx_long_gaps,
            rxlp = self.rx_long_gap_pct,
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

/// Binds a synchronous `std::net::UdpSocket` for `sink` with a short read timeout
/// so shutdown signals and finite durations terminate promptly.
pub fn bind_sink_socket(bind: SocketAddr) -> io::Result<(UdpSocket, SocketAddr)> {
    let socket = UdpSocket::bind(bind)?;
    socket.set_read_timeout(Some(Duration::from_millis(20)))?;
    let local = socket.local_addr()?;
    Ok((socket, local))
}

/// Runs the synchronous UDP sink on an already-bound `UdpSocket`, updating `stats` lock-free.
pub fn run_sink_on_socket_with_stats(
    socket: UdpSocket,
    opts: SinkOptions,
    shutdown: Arc<AtomicBool>,
    stats: Arc<LiveSinkStats>,
) -> io::Result<SinkSummary> {
    let local_addr = socket.local_addr()?;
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

    let mut tx_gaps_us: Vec<f64> = Vec::new();
    let mut rx_gaps_us: Vec<f64> = Vec::new();
    let mut rx_long_gaps: u64 = 0;

    let rx_long_gap_threshold_us = opts
        .expect_interval
        .map(|d| (d.as_nanos() as f64 / 1000.0) * opts.long_gap_multiplier);

    let deadline = opts.duration.map(|d| Instant::now() + d);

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

        if let Some(prev_rx) = last_rx_time {
            let rx_gap_ns = now.duration_since(prev_rx).as_nanos() as u64;
            let rx_gap_us = rx_gap_ns as f64 / 1000.0;
            stats.last_rx_gap_ns.store(rx_gap_ns, Ordering::Relaxed);
            stats.update_max_rx_gap(rx_gap_ns);
            stats.recent_rx_gaps_us.push(rx_gap_ns / 1000);
            rx_gaps_us.push(rx_gap_us);
            if let Some(thresh) = rx_long_gap_threshold_us
                && rx_gap_us > thresh
            {
                rx_long_gaps += 1;
                stats.rx_long_gaps.store(rx_long_gaps, Ordering::Relaxed);
            }
        }
        last_rx_time = Some(now);

        if let Some(hdr) = decode_stamped(&buf[..n]) {
            match highest_seq {
                None => {
                    highest_seq = Some(hdr.seq);
                    last_tx_ns = Some(hdr.tx_ns);
                }
                Some(hi) => {
                    if hdr.seq == hi + 1 {
                        if let Some(prev_tx) = last_tx_ns {
                            let tx_gap_us = hdr.tx_ns.saturating_sub(prev_tx) as f64 / 1000.0;
                            tx_gaps_us.push(tx_gap_us);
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
                            let tx_gap_us = hdr.tx_ns.saturating_sub(prev_tx) as f64 / 1000.0;
                            tx_gaps_us.push(tx_gap_us);
                        }
                        highest_seq = Some(hdr.seq);
                        last_tx_ns = Some(hdr.tx_ns);
                    } else {
                        out_of_order += 1;
                        stats.out_of_order.store(out_of_order, Ordering::Relaxed);
                        if missing_seqs.remove(&hdr.seq) {
                            missing = missing.saturating_sub(1);
                            stats.missing.store(missing, Ordering::Relaxed);
                        }
                    }
                }
            }
        } else {
            invalid_magic += 1;
        }
    }

    let (tx_gap_p50_us, tx_gap_p99_us, tx_gap_max_us) = percentiles(&mut tx_gaps_us);
    let (rx_gap_p50_us, rx_gap_p99_us, rx_gap_max_us) = percentiles(&mut rx_gaps_us);

    let total_rx_gaps = rx_gaps_us.len() as u64;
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

    Ok(SinkSummary {
        bind: local_addr,
        received,
        missing,
        out_of_order,
        size_mismatches,
        invalid_magic,
        tx_gap_p50_us,
        tx_gap_p99_us,
        tx_gap_max_us,
        rx_gap_p50_us,
        rx_gap_p99_us,
        rx_gap_max_us,
        rx_long_gaps,
        rx_long_gap_pct,
        loss_pct,
        passed: failures.is_empty(),
        failures,
    })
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

fn percentiles(values: &mut [f64]) -> (f64, f64, f64) {
    if values.is_empty() {
        return (0.0, 0.0, 0.0);
    }
    values.sort_by(|a, b| a.total_cmp(b));
    let p50 = percentile_sorted(values, 0.50);
    let p99 = percentile_sorted(values, 0.99);
    let max = *values.last().unwrap_or(&0.0);
    (p50, p99, max)
}

fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    let idx = ((sorted.len() - 1) as f64 * p).round() as usize;
    sorted[idx.min(sorted.len() - 1)]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn computes_percentiles() {
        let mut vals = vec![10.0, 2.0, 5.0, 1.0, 8.0, 3.0, 4.0, 6.0, 7.0, 9.0];
        let (p50, p99, max) = percentiles(&mut vals);
        assert_eq!(max, 10.0);
        assert!((5.0..=6.0).contains(&p50));
        assert!((9.0..=10.0).contains(&p99));
    }
}
