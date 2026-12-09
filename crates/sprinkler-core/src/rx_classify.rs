//! Pure, zero-allocation RX kernel-timestamp, clock-step detection & burst-attribution logic:
//! - Checked and saturating kernel-to-userspace queue delay (`userspace_rx_ns - kernel_rx_ns`)
//! - Checked kernel RX inter-arrival gap (`KernelGap`) distinguishing valid deltas,
//!   backward `CLOCK_REALTIME` steps, and unavailable timestamps
//! - Wall-clock vs monotonic-clock step detection
//! - Monotonic socket receive-queue drop counter (`SO_RXQ_OVFL` delta tracking)
//! - Total, panic-free attribution classifying each RX event into
//!   `RxSocketDrop`, `WireLoss`, `ClockStep`, `VmReadDelay`, `WireBurst`, or `OnTime`.

/// Default tolerance (5 ms) for wall-clock vs monotonic-clock gap divergence
/// before flagging a forward or backward wall-clock step.
pub const DEFAULT_CLOCK_STEP_TOLERANCE_NS: u64 = 5_000_000;

/// Result of comparing consecutive kernel `SO_TIMESTAMPNS` (`CLOCK_REALTIME`) readings.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum KernelGap {
    /// Non-negative inter-arrival delta (`cur - prev`) in nanoseconds.
    Valid(u64),
    /// Both kernel timestamps were present, but `cur < prev` (backward wall-clock step).
    BackwardStep,
    /// At least one kernel timestamp was absent (e.g. first packet or unsupported OS).
    Unavailable,
}

/// Computes the saturating kernel-to-userspace dequeue delay in nanoseconds.
///
/// Returns `0` if `userspace_rx_ns <= kernel_rx_ns` (for example, after a
/// backward wall-clock step). Prefer [`checked_rx_queue_delay_ns`] when callers
/// must distinguish a genuine `0 ns` delay from a backward clock step.
#[inline]
pub fn rx_queue_delay_ns(kernel_rx_ns: u64, userspace_rx_ns: u64) -> u64 {
    userspace_rx_ns.saturating_sub(kernel_rx_ns)
}

/// Computes the checked kernel-to-userspace dequeue delay in nanoseconds.
///
/// Returns `Some(userspace_rx_ns - kernel_rx_ns)` iff `userspace_rx_ns >= kernel_rx_ns`,
/// and `None` when `userspace_rx_ns < kernel_rx_ns` (indicating a backward clock step
/// between kernel timestamping and userspace dequeue).
#[inline]
pub fn checked_rx_queue_delay_ns(kernel_rx_ns: u64, userspace_rx_ns: u64) -> Option<u64> {
    if userspace_rx_ns >= kernel_rx_ns {
        Some(userspace_rx_ns - kernel_rx_ns)
    } else {
        None
    }
}

/// Computes the checked inter-arrival gap between consecutive kernel RX timestamps.
///
/// - Returns `KernelGap::Valid(cur - prev)` when both timestamps are `Some` and `cur >= prev`.
/// - Returns `KernelGap::BackwardStep` when both timestamps are `Some` and `cur < prev`.
/// - Returns `KernelGap::Unavailable` when either timestamp is `None`.
#[inline]
pub fn checked_kernel_rx_gap_ns(
    prev_kernel_rx_ns: Option<u64>,
    cur_kernel_rx_ns: Option<u64>,
) -> KernelGap {
    match prev_kernel_rx_ns {
        Some(prev) => match cur_kernel_rx_ns {
            Some(cur) => {
                if cur >= prev {
                    KernelGap::Valid(cur - prev)
                } else {
                    KernelGap::BackwardStep
                }
            }
            None => KernelGap::Unavailable,
        },
        None => KernelGap::Unavailable,
    }
}

/// Extracts the nanosecond delta from [`KernelGap::Valid`], returning `None` for
/// [`KernelGap::BackwardStep`] or [`KernelGap::Unavailable`].
#[inline]
pub fn valid_kernel_gap(gap: &KernelGap) -> Option<u64> {
    match *gap {
        KernelGap::Valid(g) => Some(g),
        KernelGap::BackwardStep => None,
        KernelGap::Unavailable => None,
    }
}

/// Detects whether the userspace wall clock stepped backward or diverged from the
/// monotonic inter-packet gap by more than `tolerance_ns`.
///
/// - If `prev_userspace_rx_ns` is `Some(prev)`:
///   - Returns `true` if `cur_userspace_rx_ns < prev`.
///   - Otherwise, if `mono_gap_ns` is `Some(mono)` and `tolerance_ns > 0`, returns
///     `|(cur_userspace_rx_ns - prev) - mono| > tolerance_ns`.
///   - Otherwise returns `false`.
/// - If `prev_userspace_rx_ns` is `None`, returns `false`.
#[inline]
pub fn is_wall_clock_step(
    prev_userspace_rx_ns: Option<u64>,
    cur_userspace_rx_ns: u64,
    mono_gap_ns: Option<u64>,
    tolerance_ns: u64,
) -> bool {
    let prev = match prev_userspace_rx_ns {
        Some(p) => p,
        None => return false,
    };
    if cur_userspace_rx_ns < prev {
        return true;
    }
    if tolerance_ns == 0 {
        return false;
    }
    match mono_gap_ns {
        Some(mono) => {
            let wall_gap = cur_userspace_rx_ns - prev;
            let diff = if wall_gap >= mono {
                wall_gap - mono
            } else {
                mono - wall_gap
            };
            diff > tolerance_ns
        }
        None => false,
    }
}

/// Returns `true` if any wall-clock discontinuity is observed on this RX packet:
///
/// 1. Consecutive kernel timestamps stepped backward (`KernelGap::BackwardStep`),
/// 2. The userspace dequeue timestamp precedes the kernel RX timestamp
///    (`kernel_rx_ns == Some(k)` and `userspace_rx_ns < k`), OR
/// 3. The userspace wall clock stepped backward or diverged from `mono_gap_ns`
///    by more than `tolerance_ns` ([`is_wall_clock_step`]).
#[inline]
pub fn detect_rx_clock_step(
    kernel_gap: &KernelGap,
    kernel_rx_ns: Option<u64>,
    userspace_rx_ns: u64,
    prev_userspace_rx_ns: Option<u64>,
    mono_gap_ns: Option<u64>,
    tolerance_ns: u64,
) -> bool {
    match *kernel_gap {
        KernelGap::BackwardStep => return true,
        KernelGap::Valid(_) => {}
        KernelGap::Unavailable => {}
    }
    if let Some(k) = kernel_rx_ns {
        if userspace_rx_ns < k {
            return true;
        }
    }
    is_wall_clock_step(
        prev_userspace_rx_ns,
        userspace_rx_ns,
        mono_gap_ns,
        tolerance_ns,
    )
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
    /// No socket drops, no missing sequence numbers, no clock step, low dequeue
    /// delay, and kernel inter-arrival gap is not compressed.
    OnTime,
    /// Compressed arrival observed in kernel RX timestamps with low dequeue
    /// delay, steady clock, and zero drops/loss (e.g. upstream hold-and-release).
    WireBurst,
    /// Packet waited in the local kernel receive buffer for at least
    /// `vm_delay_threshold_ns` before userspace `recvmsg` dequeued it.
    VmReadDelay,
    /// Wall-clock step or kernel-vs-userspace timestamp inversion invalidated
    /// `SO_TIMESTAMPNS` / `CLOCK_REALTIME` timing on this observation.
    ClockStep,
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
/// 3. `clock_step` => `RxAttribution::ClockStep`
/// 4. `vm_delay_threshold_ns > 0 && queue_delay_ns >= vm_delay_threshold_ns`
///    => `RxAttribution::VmReadDelay`
/// 5. `kernel_rx_gap_ns == Some(k)` with `k < burst_gap_threshold_ns`
///    => `RxAttribution::WireBurst`
/// 6. Otherwise => `RxAttribution::OnTime`
#[inline]
pub fn classify_rx_event(
    kernel_rx_gap_ns: Option<u64>,
    queue_delay_ns: u64,
    socket_drop_delta: u64,
    missing_seq_count: u64,
    burst_gap_threshold_ns: u64,
    vm_delay_threshold_ns: u64,
    clock_step: bool,
) -> RxAttribution {
    if socket_drop_delta > 0 {
        return RxAttribution::RxSocketDrop;
    }
    if missing_seq_count > 0 {
        return RxAttribution::WireLoss;
    }
    if clock_step {
        return RxAttribution::ClockStep;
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

/// Combined per-packet timing and attribution result computed from kernel,
/// userspace wall-clock, and monotonic RX observations.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct RxPacketTiming {
    /// Checked inter-arrival gap between consecutive kernel RX timestamps.
    pub kernel_gap: KernelGap,
    /// Valid non-negative kernel RX inter-arrival gap, or `None` on backward step
    /// or unavailable timestamp.
    pub kernel_rx_gap_ns: Option<u64>,
    /// Checked kernel-to-userspace dequeue delay, or `None` when the kernel timestamp
    /// is absent or `userspace_rx_ns < cur_kernel_rx_ns`.
    pub queue_delay_ns: Option<u64>,
    /// `true` iff any kernel or userspace wall-clock step was detected.
    pub clock_step: bool,
    /// Final deterministic RX attribution for this packet.
    pub attribution: RxAttribution,
}

/// Evaluates checked kernel gap, checked dequeue delay, clock-step detection,
/// and deterministic attribution for a single received packet in one pure pass.
#[inline]
#[allow(clippy::too_many_arguments)]
pub fn evaluate_rx_packet(
    prev_kernel_rx_ns: Option<u64>,
    cur_kernel_rx_ns: Option<u64>,
    prev_userspace_rx_ns: Option<u64>,
    userspace_rx_ns: u64,
    mono_gap_ns: Option<u64>,
    socket_drop_delta: u64,
    missing_seq_count: u64,
    burst_gap_threshold_ns: u64,
    vm_delay_threshold_ns: u64,
    clock_step_tolerance_ns: u64,
) -> RxPacketTiming {
    let kernel_gap = checked_kernel_rx_gap_ns(prev_kernel_rx_ns, cur_kernel_rx_ns);
    let kernel_rx_gap_ns = valid_kernel_gap(&kernel_gap);
    let queue_delay_ns = match cur_kernel_rx_ns {
        Some(k) => checked_rx_queue_delay_ns(k, userspace_rx_ns),
        None => None,
    };
    let clock_step = detect_rx_clock_step(
        &kernel_gap,
        cur_kernel_rx_ns,
        userspace_rx_ns,
        prev_userspace_rx_ns,
        mono_gap_ns,
        clock_step_tolerance_ns,
    );
    let attribution = classify_rx_event(
        kernel_rx_gap_ns,
        queue_delay_ns.unwrap_or(0),
        socket_drop_delta,
        missing_seq_count,
        burst_gap_threshold_ns,
        vm_delay_threshold_ns,
        clock_step,
    );
    RxPacketTiming {
        kernel_gap,
        kernel_rx_gap_ns,
        queue_delay_ns,
        clock_step,
        attribution,
    }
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
    fn checked_queue_delay_distinguishes_zero_from_backward_step() {
        assert_eq!(checked_rx_queue_delay_ns(1_000, 1_250), Some(250));
        assert_eq!(checked_rx_queue_delay_ns(1_000, 1_000), Some(0));
        assert_eq!(checked_rx_queue_delay_ns(8_000_000, 7_950_000), None);
        assert_eq!(checked_rx_queue_delay_ns(0, u64::MAX), Some(u64::MAX));
        assert_eq!(checked_rx_queue_delay_ns(u64::MAX, 0), None);
    }

    #[test]
    fn checked_kernel_gap_and_extraction() {
        assert_eq!(
            checked_kernel_rx_gap_ns(Some(10_000_000), Some(10_100_000)),
            KernelGap::Valid(100_000)
        );
        assert_eq!(
            checked_kernel_rx_gap_ns(Some(10_000_000), Some(10_000_000)),
            KernelGap::Valid(0)
        );
        assert_eq!(
            checked_kernel_rx_gap_ns(Some(10_000_000), Some(8_000_000)),
            KernelGap::BackwardStep
        );
        assert_eq!(
            checked_kernel_rx_gap_ns(None, Some(8_000_000)),
            KernelGap::Unavailable
        );
        assert_eq!(
            checked_kernel_rx_gap_ns(Some(8_000_000), None),
            KernelGap::Unavailable
        );
        assert_eq!(checked_kernel_rx_gap_ns(None, None), KernelGap::Unavailable);

        assert_eq!(valid_kernel_gap(&KernelGap::Valid(42)), Some(42));
        assert_eq!(valid_kernel_gap(&KernelGap::BackwardStep), None);
        assert_eq!(valid_kernel_gap(&KernelGap::Unavailable), None);
    }

    #[test]
    fn wall_clock_step_detection_boundaries() {
        let tol = DEFAULT_CLOCK_STEP_TOLERANCE_NS;
        // No previous timestamp -> cannot detect step.
        assert!(!is_wall_clock_step(None, 10_000_000, Some(2_500_000), tol));
        // Backward wall-clock jump -> always true, even without mono_gap or with tol == 0.
        assert!(is_wall_clock_step(Some(10_000_000), 9_999_999, None, 0));
        assert!(is_wall_clock_step(
            Some(10_000_000),
            8_100_000,
            Some(2_500_000),
            tol
        ));
        // Steady clock within tolerance (exact boundary diff == tol -> false).
        assert!(!is_wall_clock_step(
            Some(10_000_000),
            17_500_000,
            Some(2_500_000),
            tol
        ));
        // Forward jump by 1 ns past tolerance -> true.
        assert!(is_wall_clock_step(
            Some(10_000_000),
            17_500_001,
            Some(2_500_000),
            tol
        ));
        // Wall gap significantly smaller than monotonic gap (masked backward step) -> true.
        assert!(is_wall_clock_step(
            Some(10_000_000),
            12_000_000,
            Some(10_000_000),
            tol
        ));
        // Forward divergence ignored when tolerance_ns == 0 or mono_gap_ns == None.
        assert!(!is_wall_clock_step(
            Some(10_000_000),
            90_000_000,
            Some(2_500_000),
            0
        ));
        assert!(!is_wall_clock_step(Some(10_000_000), 90_000_000, None, tol));
        // Extreme u64 boundaries never overflow.
        assert!(is_wall_clock_step(Some(0), u64::MAX, Some(0), tol));
        assert!(is_wall_clock_step(Some(0), 0, Some(u64::MAX), tol));
        assert!(!is_wall_clock_step(Some(0), u64::MAX, Some(u64::MAX), tol));
    }

    #[test]
    fn detect_clock_step_covers_all_three_triggers() {
        let tol = DEFAULT_CLOCK_STEP_TOLERANCE_NS;
        // Clean steady packet.
        assert!(!detect_rx_clock_step(
            &KernelGap::Valid(2_500_000),
            Some(12_500_000),
            12_550_000,
            Some(10_050_000),
            Some(2_500_000),
            tol,
        ));
        // Trigger 1: KernelGap::BackwardStep alone.
        assert!(detect_rx_clock_step(
            &KernelGap::BackwardStep,
            Some(8_000_000),
            8_100_000,
            None,
            None,
            tol,
        ));
        // Trigger 2: userspace_rx_ns < kernel_rx_ns alone.
        assert!(detect_rx_clock_step(
            &KernelGap::Unavailable,
            Some(8_000_000),
            7_950_000,
            None,
            None,
            tol,
        ));
        // Trigger 3: wall-clock divergence alone (even when kernel timestamps are absent).
        assert!(detect_rx_clock_step(
            &KernelGap::Unavailable,
            None,
            30_050_000,
            Some(10_050_000),
            Some(2_500_000),
            tol,
        ));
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

        // 1. Socket drop wins over missing_seq, clock_step, vm_delay, and wire_burst.
        assert_eq!(
            classify_rx_event(Some(10_000), 5_000_000, 1, 3, burst_thresh, vm_thresh, true),
            RxAttribution::RxSocketDrop
        );
        // 2. Wire loss wins over clock_step, vm_delay, and wire_burst when socket_drop_delta == 0.
        assert_eq!(
            classify_rx_event(Some(10_000), 5_000_000, 0, 2, burst_thresh, vm_thresh, true),
            RxAttribution::WireLoss
        );
        // 3. ClockStep wins over vm_delay and wire_burst when drops/loss are zero.
        assert_eq!(
            classify_rx_event(Some(10_000), 5_000_000, 0, 0, burst_thresh, vm_thresh, true),
            RxAttribution::ClockStep
        );
        assert_eq!(
            classify_rx_event(Some(10_000), 50_000, 0, 0, burst_thresh, vm_thresh, true),
            RxAttribution::ClockStep
        );
        // 4. VM read delay wins over wire_burst when no drops/loss/clock_step.
        assert_eq!(
            classify_rx_event(
                Some(10_000),
                2_000_000,
                0,
                0,
                burst_thresh,
                vm_thresh,
                false
            ),
            RxAttribution::VmReadDelay
        );
        // 5. Wire burst when kernel gap is compressed, clock is steady, and dequeue delay is low.
        assert_eq!(
            classify_rx_event(Some(100_000), 50_000, 0, 0, burst_thresh, vm_thresh, false),
            RxAttribution::WireBurst
        );
        // 6. OnTime when kernel gap is normal or None and clock is steady.
        assert_eq!(
            classify_rx_event(
                Some(2_500_000),
                50_000,
                0,
                0,
                burst_thresh,
                vm_thresh,
                false
            ),
            RxAttribution::OnTime
        );
        assert_eq!(
            classify_rx_event(None, 50_000, 0, 0, burst_thresh, vm_thresh, false),
            RxAttribution::OnTime
        );
    }

    #[test]
    fn backward_kernel_timestamp_repro_is_clock_step_never_wire_burst() {
        let burst_thresh = 416_000;
        let vm_thresh = 2_000_000;
        let timing = evaluate_rx_packet(
            Some(10_000_000),
            Some(8_000_000),
            Some(10_050_000),
            8_100_000,
            Some(2_500_000),
            0,
            0,
            burst_thresh,
            vm_thresh,
            DEFAULT_CLOCK_STEP_TOLERANCE_NS,
        );
        assert_eq!(timing.kernel_gap, KernelGap::BackwardStep);
        assert_eq!(timing.kernel_rx_gap_ns, None);
        assert_eq!(timing.queue_delay_ns, Some(100_000));
        assert!(timing.clock_step);
        assert_eq!(timing.attribution, RxAttribution::ClockStep);

        // Even without previous userspace/monotonic readings, kernel backward step still classifies ClockStep.
        let timing_no_prev_user = evaluate_rx_packet(
            Some(10_000_000),
            Some(8_000_000),
            None,
            8_100_000,
            None,
            0,
            0,
            burst_thresh,
            vm_thresh,
            DEFAULT_CLOCK_STEP_TOLERANCE_NS,
        );
        assert_eq!(timing_no_prev_user.kernel_gap, KernelGap::BackwardStep);
        assert_eq!(timing_no_prev_user.kernel_rx_gap_ns, None);
        assert!(timing_no_prev_user.clock_step);
        assert_eq!(timing_no_prev_user.attribution, RxAttribution::ClockStep);
    }

    #[test]
    fn backward_dequeue_repro_preserves_none_and_flags_clock_step() {
        let burst_thresh = 416_000;
        let vm_thresh = 2_000_000;
        let timing = evaluate_rx_packet(
            Some(5_500_000),
            Some(8_000_000),
            Some(5_550_000),
            7_950_000,
            Some(2_500_000),
            0,
            0,
            burst_thresh,
            vm_thresh,
            DEFAULT_CLOCK_STEP_TOLERANCE_NS,
        );
        assert_eq!(timing.kernel_gap, KernelGap::Valid(2_500_000));
        assert_eq!(timing.kernel_rx_gap_ns, Some(2_500_000));
        assert_eq!(timing.queue_delay_ns, None);
        assert!(timing.clock_step);
        assert_eq!(timing.attribution, RxAttribution::ClockStep);

        // Also overrides compressed kernel gap when dequeue precedes kernel timestamp.
        let timing_compressed = evaluate_rx_packet(
            Some(7_900_000),
            Some(8_000_000),
            None,
            7_950_000,
            None,
            0,
            0,
            burst_thresh,
            vm_thresh,
            DEFAULT_CLOCK_STEP_TOLERANCE_NS,
        );
        assert_eq!(timing_compressed.queue_delay_ns, None);
        assert!(timing_compressed.clock_step);
        assert_eq!(timing_compressed.attribution, RxAttribution::ClockStep);
    }

    #[test]
    fn absent_kernel_timestamp_with_steady_wall_clock_is_on_time() {
        let timing = evaluate_rx_packet(
            None,
            None,
            Some(10_000_000),
            12_500_000,
            Some(2_500_000),
            0,
            0,
            416_000,
            2_000_000,
            DEFAULT_CLOCK_STEP_TOLERANCE_NS,
        );
        assert_eq!(timing.kernel_gap, KernelGap::Unavailable);
        assert_eq!(timing.kernel_rx_gap_ns, None);
        assert_eq!(timing.queue_delay_ns, None);
        assert!(!timing.clock_step);
        assert_eq!(timing.attribution, RxAttribution::OnTime);
    }

    #[test]
    fn real_stable_clock_compression_classifies_wire_burst() {
        let timing = evaluate_rx_packet(
            Some(10_000_000),
            Some(10_100_000),
            Some(10_050_000),
            10_150_000,
            Some(100_000),
            0,
            0,
            416_000,
            2_000_000,
            DEFAULT_CLOCK_STEP_TOLERANCE_NS,
        );
        assert_eq!(timing.kernel_gap, KernelGap::Valid(100_000));
        assert_eq!(timing.kernel_rx_gap_ns, Some(100_000));
        assert_eq!(timing.queue_delay_ns, Some(50_000));
        assert!(!timing.clock_step);
        assert_eq!(timing.attribution, RxAttribution::WireBurst);
    }

    #[test]
    fn forward_wall_clock_jump_vs_monotonic_gap_classifies_clock_step() {
        // Wall clock jumps forward +20 ms while monotonic elapsed time is only 2.5 ms.
        let timing = evaluate_rx_packet(
            Some(10_000_000),
            Some(30_000_000),
            Some(10_050_000),
            30_050_000,
            Some(2_500_000),
            0,
            0,
            416_000,
            2_000_000,
            DEFAULT_CLOCK_STEP_TOLERANCE_NS,
        );
        assert_eq!(timing.kernel_gap, KernelGap::Valid(20_000_000));
        assert_eq!(timing.kernel_rx_gap_ns, Some(20_000_000));
        assert_eq!(timing.queue_delay_ns, Some(50_000));
        assert!(timing.clock_step);
        assert_eq!(timing.attribution, RxAttribution::ClockStep);
    }

    #[test]
    fn new_epoch_recovery_after_backward_step() {
        let burst_thresh = 416_000;
        let vm_thresh = 2_000_000;
        let tol = DEFAULT_CLOCK_STEP_TOLERANCE_NS;

        // Packet 1: backward step from 10 ms epoch into 8 ms epoch.
        let step_pkt = evaluate_rx_packet(
            Some(10_000_000),
            Some(8_000_000),
            Some(10_050_000),
            8_100_000,
            Some(2_500_000),
            0,
            0,
            burst_thresh,
            vm_thresh,
            tol,
        );
        assert!(step_pkt.clock_step);
        assert_eq!(step_pkt.attribution, RxAttribution::ClockStep);

        // Packet 2: steady packet in the new 8 ms epoch -> OnTime.
        let steady_pkt = evaluate_rx_packet(
            Some(8_000_000),
            Some(10_500_000),
            Some(8_100_000),
            10_550_000,
            Some(2_500_000),
            0,
            0,
            burst_thresh,
            vm_thresh,
            tol,
        );
        assert_eq!(steady_pkt.kernel_gap, KernelGap::Valid(2_500_000));
        assert_eq!(steady_pkt.kernel_rx_gap_ns, Some(2_500_000));
        assert_eq!(steady_pkt.queue_delay_ns, Some(50_000));
        assert!(!steady_pkt.clock_step);
        assert_eq!(steady_pkt.attribution, RxAttribution::OnTime);

        // Packet 3: genuine compressed release in the new epoch -> WireBurst.
        let burst_pkt = evaluate_rx_packet(
            Some(10_500_000),
            Some(10_600_000),
            Some(10_550_000),
            10_650_000,
            Some(100_000),
            0,
            0,
            burst_thresh,
            vm_thresh,
            tol,
        );
        assert_eq!(burst_pkt.kernel_gap, KernelGap::Valid(100_000));
        assert_eq!(burst_pkt.kernel_rx_gap_ns, Some(100_000));
        assert_eq!(burst_pkt.queue_delay_ns, Some(50_000));
        assert!(!burst_pkt.clock_step);
        assert_eq!(burst_pkt.attribution, RxAttribution::WireBurst);
    }

    #[test]
    fn evaluate_rx_packet_precedence_with_clock_step() {
        let burst_thresh = 416_000;
        let vm_thresh = 2_000_000;
        let tol = DEFAULT_CLOCK_STEP_TOLERANCE_NS;

        // RxSocketDrop wins over ClockStep (backward kernel + backward dequeue + huge delay).
        let drop_pkt = evaluate_rx_packet(
            Some(10_000_000),
            Some(8_000_000),
            Some(10_050_000),
            7_950_000,
            Some(2_500_000),
            1,
            2,
            burst_thresh,
            vm_thresh,
            tol,
        );
        assert!(drop_pkt.clock_step);
        assert_eq!(drop_pkt.attribution, RxAttribution::RxSocketDrop);

        // WireLoss wins over ClockStep when socket_drop_delta == 0.
        let loss_pkt = evaluate_rx_packet(
            Some(10_000_000),
            Some(8_000_000),
            Some(10_050_000),
            7_950_000,
            Some(2_500_000),
            0,
            2,
            burst_thresh,
            vm_thresh,
            tol,
        );
        assert!(loss_pkt.clock_step);
        assert_eq!(loss_pkt.attribution, RxAttribution::WireLoss);

        // ClockStep wins over VmReadDelay (large positive dequeue delay during backward kernel step).
        let step_over_vm = evaluate_rx_packet(
            Some(10_000_000),
            Some(8_000_000),
            Some(10_050_000),
            12_000_000,
            Some(2_500_000),
            0,
            0,
            burst_thresh,
            vm_thresh,
            tol,
        );
        assert_eq!(step_over_vm.queue_delay_ns, Some(4_000_000));
        assert!(step_over_vm.clock_step);
        assert_eq!(step_over_vm.attribution, RxAttribution::ClockStep);
    }
}
