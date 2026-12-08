//! Pure, zero-allocation RX kernel-timestamp & burst-attribution logic:
//! - Kernel-to-userspace queue delay (`userspace_rx_ns - kernel_rx_ns`, saturating)
//! - Monotonic socket receive-queue drop counter (`SO_RXQ_OVFL` delta tracking)
//! - Total, panic-free attribution classifying each RX burst/gap into
//!   `RxSocketDrop`, `WireLoss`, `VmReadDelay`, `WireBurst`, or `OnTime`.

/// Computes the saturating kernel-to-userspace dequeue delay in nanoseconds.
///
/// Returns `0` if `userspace_rx_ns <= kernel_rx_ns` (for example, after a
/// backward wall-clock step).
#[inline]
pub fn rx_queue_delay_ns(kernel_rx_ns: u64, userspace_rx_ns: u64) -> u64 {
    userspace_rx_ns.saturating_sub(kernel_rx_ns)
}

/// Monotonic tracker for cumulative kernel socket receive-queue drops (`SO_RXQ_OVFL`).
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct RxDropTracker {
    pub last_raw_drops: u64,
    pub total_drops: u64,
}

impl RxDropTracker {
    pub fn new() -> Self {
        Self {
            last_raw_drops: 0,
            total_drops: 0,
        }
    }

    /// Observes a cumulative kernel drop counter reading and returns the
    /// non-negative delta since the previous highest reading.
    #[inline]
    pub fn observe(&mut self, raw_drops: u64) -> u64 {
        let delta = raw_drops.saturating_sub(self.last_raw_drops);
        if raw_drops > self.last_raw_drops {
            self.last_raw_drops = raw_drops;
            self.total_drops = self.total_drops.saturating_add(delta);
        }
        delta
    }
}

impl Default for RxDropTracker {
    fn default() -> Self {
        Self::new()
    }
}

/// Attribution class for a received packet, gap, or burst event.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum RxAttribution {
    /// No socket drops, no missing sequence numbers, low dequeue delay, and
    /// kernel inter-arrival gap is not compressed.
    OnTime,
    /// Compressed arrival observed in kernel RX timestamps with low dequeue
    /// delay and zero drops/loss (e.g. upstream hold-and-release).
    WireBurst,
    /// Packet waited in the local kernel receive buffer for at least
    /// `vm_delay_threshold_ns` before userspace `recvmsg` dequeued it.
    VmReadDelay,
    /// Kernel reported a non-zero `SO_RXQ_OVFL` socket receive-queue overflow
    /// delta on this observation.
    RxSocketDrop,
    /// One or more sequence numbers were skipped while local kernel socket
    /// drops remained zero.
    WireLoss,
}

/// Pure, panic-free attribution classifier with deterministic precedence:
///
/// 1. `socket_drop_delta > 0` => `RxAttribution::RxSocketDrop`
/// 2. `missing_seq_count > 0` => `RxAttribution::WireLoss`
/// 3. `vm_delay_threshold_ns > 0 && queue_delay_ns >= vm_delay_threshold_ns`
///    => `RxAttribution::VmReadDelay`
/// 4. `kernel_rx_gap_ns == Some(g)` with `g < burst_gap_threshold_ns`
///    => `RxAttribution::WireBurst`
/// 5. Otherwise => `RxAttribution::OnTime`
#[inline]
pub fn classify_rx_event(
    kernel_rx_gap_ns: Option<u64>,
    queue_delay_ns: u64,
    socket_drop_delta: u64,
    missing_seq_count: u64,
    burst_gap_threshold_ns: u64,
    vm_delay_threshold_ns: u64,
) -> RxAttribution {
    if socket_drop_delta > 0 {
        return RxAttribution::RxSocketDrop;
    }
    if missing_seq_count > 0 {
        return RxAttribution::WireLoss;
    }
    if vm_delay_threshold_ns > 0 && queue_delay_ns >= vm_delay_threshold_ns {
        return RxAttribution::VmReadDelay;
    }
    if let Some(k_gap) = kernel_rx_gap_ns {
        if k_gap < burst_gap_threshold_ns {
            return RxAttribution::WireBurst;
        }
    }
    RxAttribution::OnTime
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn queue_delay_saturates_on_backward_clock() {
        assert_eq!(rx_queue_delay_ns(1_000, 1_250), 250);
        assert_eq!(rx_queue_delay_ns(1_000, 1_000), 0);
        assert_eq!(rx_queue_delay_ns(1_500, 1_000), 0);
    }

    #[test]
    fn drop_tracker_is_monotonic() {
        let mut t = RxDropTracker::new();
        assert_eq!(t.observe(0), 0);
        assert_eq!(t.total_drops, 0);
        assert_eq!(t.observe(3), 3);
        assert_eq!(t.total_drops, 3);
        assert_eq!(t.observe(3), 0);
        assert_eq!(t.observe(2), 0);
        assert_eq!(t.last_raw_drops, 3);
        assert_eq!(t.total_drops, 3);
        assert_eq!(t.observe(10), 7);
        assert_eq!(t.last_raw_drops, 10);
        assert_eq!(t.total_drops, 10);
    }

    #[test]
    fn classification_precedence() {
        let burst_thresh = 625_000; // 0.625 ms
        let vm_thresh = 2_000_000; // 2.0 ms

        // Socket drop wins over missing_seq, vm_delay, and wire_burst.
        assert_eq!(
            classify_rx_event(Some(10_000), 5_000_000, 1, 3, burst_thresh, vm_thresh),
            RxAttribution::RxSocketDrop
        );
        // Wire loss wins over vm_delay and wire_burst when socket_drop_delta == 0.
        assert_eq!(
            classify_rx_event(Some(10_000), 5_000_000, 0, 2, burst_thresh, vm_thresh),
            RxAttribution::WireLoss
        );
        // VM read delay wins over wire_burst when no drops/loss.
        assert_eq!(
            classify_rx_event(Some(10_000), 2_000_000, 0, 0, burst_thresh, vm_thresh),
            RxAttribution::VmReadDelay
        );
        // Wire burst when kernel gap is compressed and dequeue delay is low.
        assert_eq!(
            classify_rx_event(Some(100_000), 50_000, 0, 0, burst_thresh, vm_thresh),
            RxAttribution::WireBurst
        );
        // OnTime when kernel gap is normal or None.
        assert_eq!(
            classify_rx_event(Some(2_500_000), 50_000, 0, 0, burst_thresh, vm_thresh),
            RxAttribution::OnTime
        );
        assert_eq!(
            classify_rx_event(None, 50_000, 0, 0, burst_thresh, vm_thresh),
            RxAttribution::OnTime
        );
    }
}
