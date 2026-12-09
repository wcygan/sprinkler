//! Pure sequence-matched TX-vs-RX burst attribution and gap/burst delta math.
//!
//! Designed for Charon + Aeneas extraction to Lean 4: `#![no_std]`, zero dependencies,
//! integer microsecond/nanosecond arithmetic with saturating operations, and no closures
//! or iterators.

/// Deterministic attribution class for a sequence-matched TX/RX observation.
///
/// Precedence (highest to lowest) eliminates local/host measurement confounds and
/// indeterminate/unverified observations before attributing an event to the network path:
/// 1. `RxSocketDrop`: receiver kernel UDP socket buffer overflow (`rx_socket_drops > 0`)
/// 2. `ClockStep`: receiver wall-clock step or kernel-vs-userspace timestamp inversion
///    (`rx_clock_step == true`)
/// 3. `LateTx`: matched sender host paused/slipped past deadline
///    (`tx_matched && send_late_us > tx_late_threshold_us`)
/// 4. `VmReadDelay`: receiver host stalled between kernel timestamp and userspace read
///    (`rx_queue_delay_us > vm_queue_threshold_us`)
/// 5. `UnmatchedTx`: anomalous RX gap or missing sequence with no matching TX record
///    (`!tx_matched && (missing_seq > 0 || rx_delta_us > rx_gap_threshold_us)`)
/// 6. `WireLossH4`: clean matched TX & clean RX host, with unrecovered missing sequences
///    after drain (`missing_seq > 0`)
/// 7. `RecoveredReorder`: apparent hole fully recovered after drain without a verified
///    compressed burst (`recovered_seq > 0 && !verified_wire_timing`)
/// 8. `WireBurstH3` / `UnverifiedRxGap`: clean matched TX, clean RX host, zero unrecovered
///    loss, and `rx_delta_us > rx_gap_threshold_us` -> `WireBurstH3` iff
///    `verified_wire_timing`, else `UnverifiedRxGap`
/// 9. `RecoveredReorder`: remaining recovered hole with within-threshold RX delta
///    (`recovered_seq > 0`)
/// 10. `Clean`: all measurements within thresholds
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum AttributionClass {
    Clean,
    LateTx,
    VmReadDelay,
    ClockStep,
    RxSocketDrop,
    UnmatchedTx,
    RecoveredReorder,
    UnverifiedRxGap,
    WireBurstH3,
    WireLossH4,
}

/// Thresholds (in microseconds) governing sequence-matched attribution.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct CorrelateThresholds {
    /// Expected TX pacing interval in microseconds (e.g. `2500` for `2.5ms`).
    pub expected_interval_us: u64,
    /// Maximum clean TX send lateness (`send_late_us > tx_late_threshold_us` -> `LateTx`).
    pub tx_late_threshold_us: u64,
    /// Minimum RX inter-arrival delta treated as an anomalous hold
    /// (`rx_delta_us > rx_gap_threshold_us` -> `WireBurstH3` when verified and no host/loss fault).
    pub rx_gap_threshold_us: u64,
    /// Maximum clean receiver kernel-to-userspace queue delay
    /// (`rx_queue_delay_us > vm_queue_threshold_us` -> `VmReadDelay`).
    pub vm_queue_threshold_us: u64,
}

/// Sequence-matched TX and RX measurements for a single packet or burst event.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct CorrelateSample {
    /// Sender lateness relative to scheduled deadline (`(actual - scheduled) / 1000`, us).
    pub send_late_us: u64,
    /// Receiver inter-arrival delta in microseconds.
    pub rx_delta_us: u64,
    /// Receiver kernel-to-userspace queue delay in microseconds (`0` if unavailable).
    pub rx_queue_delay_us: u64,
    /// Number of unrecovered missing sequence numbers immediately preceding/at this event.
    pub missing_seq: u64,
    /// Number of previously missing sequence numbers fully recovered after drain.
    pub recovered_seq: u64,
    /// Receiver kernel socket drop counter delta (`SO_RXQ_OVFL`, `0` if unavailable).
    pub rx_socket_drops: u64,
    /// Receiver wall-clock step or kernel-vs-userspace timestamp inversion detected.
    pub rx_clock_step: bool,
    /// Whether this RX observation matched a TX log record by `(session_id, seq)`.
    pub tx_matched: bool,
    /// Whether wire timing was independently verified (compressed burst or valid kernel RX gap).
    pub verified_wire_timing: bool,
}

/// Classifies a sequence-matched TX/RX sample into a deterministic attribution class.
#[inline]
pub fn classify_event(
    sample: &CorrelateSample,
    thresholds: &CorrelateThresholds,
) -> AttributionClass {
    if sample.rx_socket_drops > 0 {
        AttributionClass::RxSocketDrop
    } else if sample.rx_clock_step {
        AttributionClass::ClockStep
    } else if sample.tx_matched && sample.send_late_us > thresholds.tx_late_threshold_us {
        AttributionClass::LateTx
    } else if sample.rx_queue_delay_us > thresholds.vm_queue_threshold_us {
        AttributionClass::VmReadDelay
    } else if !sample.tx_matched
        && (sample.missing_seq > 0 || sample.rx_delta_us > thresholds.rx_gap_threshold_us)
    {
        AttributionClass::UnmatchedTx
    } else if sample.missing_seq > 0 {
        AttributionClass::WireLossH4
    } else if sample.recovered_seq > 0 && !sample.verified_wire_timing {
        AttributionClass::RecoveredReorder
    } else if sample.rx_delta_us > thresholds.rx_gap_threshold_us {
        if sample.verified_wire_timing {
            AttributionClass::WireBurstH3
        } else {
            AttributionClass::UnverifiedRxGap
        }
    } else if sample.recovered_seq > 0 {
        AttributionClass::RecoveredReorder
    } else {
        AttributionClass::Clean
    }
}

/// Computes TX send lateness in microseconds from actual and scheduled nanosecond timestamps,
/// saturating at `0` when the packet was sent on or before its scheduled deadline.
#[inline]
pub fn compute_send_late_us(actual_ns: u64, scheduled_ns: u64) -> u64 {
    actual_ns.saturating_sub(scheduled_ns) / 1_000
}

/// Computes excess RX gap above `expected_interval_us`, saturating at `0`.
#[inline]
pub fn compute_gap_excess_us(rx_delta_us: u64, expected_interval_us: u64) -> u64 {
    rx_delta_us.saturating_sub(expected_interval_us)
}

/// Computes burst arrival compression (`tx_span_us - rx_span_us`), saturating at `0`.
#[inline]
pub fn compute_burst_compression_us(tx_span_us: u64, rx_span_us: u64) -> u64 {
    tx_span_us.saturating_sub(rx_span_us)
}

/// Returns `true` when `packet_count >= 3` packets were compressed on arrival to at most
/// one quarter of their original TX span (`rx_span_us * 4 <= tx_span_us` and `tx_span_us > rx_span_us`).
#[inline]
pub fn is_compressed_burst(tx_span_us: u64, rx_span_us: u64, packet_count: u64) -> bool {
    if packet_count < 3 {
        return false;
    }
    if tx_span_us <= rx_span_us {
        return false;
    }
    rx_span_us <= tx_span_us / 4
}

/// Returns `true` if the attribution class implicates the network path
/// (`WireBurstH3` or `WireLossH4`).
#[inline]
pub fn is_wire_attributed(class: AttributionClass) -> bool {
    match class {
        AttributionClass::WireBurstH3 => true,
        AttributionClass::WireLossH4 => true,
        AttributionClass::Clean => false,
        AttributionClass::LateTx => false,
        AttributionClass::VmReadDelay => false,
        AttributionClass::ClockStep => false,
        AttributionClass::RxSocketDrop => false,
        AttributionClass::UnmatchedTx => false,
        AttributionClass::RecoveredReorder => false,
        AttributionClass::UnverifiedRxGap => false,
    }
}

/// Returns `true` if the attribution class implicates a local host/endpoint artifact
/// (`LateTx`, `VmReadDelay`, `ClockStep`, or `RxSocketDrop`).
#[inline]
pub fn is_host_attributed(class: AttributionClass) -> bool {
    match class {
        AttributionClass::LateTx => true,
        AttributionClass::VmReadDelay => true,
        AttributionClass::ClockStep => true,
        AttributionClass::RxSocketDrop => true,
        AttributionClass::Clean => false,
        AttributionClass::UnmatchedTx => false,
        AttributionClass::RecoveredReorder => false,
        AttributionClass::UnverifiedRxGap => false,
        AttributionClass::WireBurstH3 => false,
        AttributionClass::WireLossH4 => false,
    }
}

/// Returns `true` if the attribution class is indeterminate / non-wire-conclusive
/// (`UnmatchedTx`, `RecoveredReorder`, or `UnverifiedRxGap`).
#[inline]
pub fn is_indeterminate(class: AttributionClass) -> bool {
    match class {
        AttributionClass::UnmatchedTx => true,
        AttributionClass::RecoveredReorder => true,
        AttributionClass::UnverifiedRxGap => true,
        AttributionClass::Clean => false,
        AttributionClass::LateTx => false,
        AttributionClass::VmReadDelay => false,
        AttributionClass::ClockStep => false,
        AttributionClass::RxSocketDrop => false,
        AttributionClass::WireBurstH3 => false,
        AttributionClass::WireLossH4 => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn default_thresholds() -> CorrelateThresholds {
        CorrelateThresholds {
            expected_interval_us: 2_500,
            tx_late_threshold_us: 2_500,
            rx_gap_threshold_us: 5_000,
            vm_queue_threshold_us: 2_500,
        }
    }

    fn clean_sample() -> CorrelateSample {
        CorrelateSample {
            send_late_us: 40,
            rx_delta_us: 2_510,
            rx_queue_delay_us: 15,
            missing_seq: 0,
            recovered_seq: 0,
            rx_socket_drops: 0,
            rx_clock_step: false,
            tx_matched: true,
            verified_wire_timing: false,
        }
    }

    #[test]
    fn classifies_all_ten_attribution_classes() {
        let th = default_thresholds();

        let clean = clean_sample();
        assert_eq!(classify_event(&clean, &th), AttributionClass::Clean);
        assert!(!is_wire_attributed(AttributionClass::Clean));
        assert!(!is_host_attributed(AttributionClass::Clean));
        assert!(!is_indeterminate(AttributionClass::Clean));

        let late_tx = CorrelateSample {
            send_late_us: 8_000,
            rx_delta_us: 10_500,
            rx_queue_delay_us: 10,
            verified_wire_timing: true,
            ..clean
        };
        assert_eq!(classify_event(&late_tx, &th), AttributionClass::LateTx);
        assert!(is_host_attributed(AttributionClass::LateTx));

        let vm_delay = CorrelateSample {
            send_late_us: 25,
            rx_delta_us: 12_000,
            rx_queue_delay_us: 9_500,
            verified_wire_timing: true,
            ..clean
        };
        assert_eq!(
            classify_event(&vm_delay, &th),
            AttributionClass::VmReadDelay
        );
        assert!(is_host_attributed(AttributionClass::VmReadDelay));

        let clock_step = CorrelateSample {
            send_late_us: 20,
            rx_delta_us: 50_000,
            rx_queue_delay_us: 1_000,
            rx_clock_step: true,
            verified_wire_timing: false,
            ..clean
        };
        assert_eq!(
            classify_event(&clock_step, &th),
            AttributionClass::ClockStep
        );
        assert!(is_host_attributed(AttributionClass::ClockStep));
        assert!(!is_wire_attributed(AttributionClass::ClockStep));

        let rx_drop = CorrelateSample {
            send_late_us: 10,
            rx_delta_us: 15_000,
            rx_queue_delay_us: 50,
            missing_seq: 3,
            rx_socket_drops: 1,
            rx_clock_step: true,
            verified_wire_timing: true,
            ..clean
        };
        assert_eq!(
            classify_event(&rx_drop, &th),
            AttributionClass::RxSocketDrop
        );
        assert!(is_host_attributed(AttributionClass::RxSocketDrop));

        let unmatched_gap = CorrelateSample {
            send_late_us: 0,
            rx_delta_us: 50_000,
            tx_matched: false,
            verified_wire_timing: true,
            ..clean
        };
        assert_eq!(
            classify_event(&unmatched_gap, &th),
            AttributionClass::UnmatchedTx
        );
        assert!(is_indeterminate(AttributionClass::UnmatchedTx));
        assert!(!is_wire_attributed(AttributionClass::UnmatchedTx));

        let unmatched_loss = CorrelateSample {
            send_late_us: 0,
            rx_delta_us: 2_500,
            missing_seq: 2,
            tx_matched: false,
            ..clean
        };
        assert_eq!(
            classify_event(&unmatched_loss, &th),
            AttributionClass::UnmatchedTx
        );

        let recovered_only = CorrelateSample {
            rx_delta_us: 50_000,
            missing_seq: 0,
            recovered_seq: 2,
            verified_wire_timing: false,
            ..clean
        };
        assert_eq!(
            classify_event(&recovered_only, &th),
            AttributionClass::RecoveredReorder
        );
        assert!(is_indeterminate(AttributionClass::RecoveredReorder));
        assert!(!is_wire_attributed(AttributionClass::RecoveredReorder));

        let recovered_small_gap = CorrelateSample {
            rx_delta_us: 2_500,
            missing_seq: 0,
            recovered_seq: 1,
            verified_wire_timing: true,
            ..clean
        };
        assert_eq!(
            classify_event(&recovered_small_gap, &th),
            AttributionClass::RecoveredReorder
        );

        let unverified_gap = CorrelateSample {
            send_late_us: 30,
            rx_delta_us: 50_000,
            rx_queue_delay_us: 1_000,
            verified_wire_timing: false,
            ..clean
        };
        assert_eq!(
            classify_event(&unverified_gap, &th),
            AttributionClass::UnverifiedRxGap
        );
        assert!(is_indeterminate(AttributionClass::UnverifiedRxGap));
        assert!(!is_wire_attributed(AttributionClass::UnverifiedRxGap));

        let h3 = CorrelateSample {
            send_late_us: 30,
            rx_delta_us: 45_000,
            rx_queue_delay_us: 20,
            verified_wire_timing: true,
            ..clean
        };
        assert_eq!(classify_event(&h3, &th), AttributionClass::WireBurstH3);
        assert!(is_wire_attributed(AttributionClass::WireBurstH3));

        let h4 = CorrelateSample {
            send_late_us: 30,
            rx_delta_us: 45_000,
            rx_queue_delay_us: 20,
            missing_seq: 2,
            verified_wire_timing: false,
            ..clean
        };
        assert_eq!(classify_event(&h4, &th), AttributionClass::WireLossH4);
        assert!(is_wire_attributed(AttributionClass::WireLossH4));
    }

    #[test]
    fn precedence_eliminates_host_and_indeterminate_confounds_before_wire() {
        let th = default_thresholds();
        // All faults present simultaneously -> RxSocketDrop wins.
        let all = CorrelateSample {
            send_late_us: 10_000,
            rx_delta_us: 50_000,
            rx_queue_delay_us: 10_000,
            missing_seq: 5,
            recovered_seq: 3,
            rx_socket_drops: 2,
            rx_clock_step: true,
            tx_matched: true,
            verified_wire_timing: true,
        };
        assert_eq!(classify_event(&all, &th), AttributionClass::RxSocketDrop);

        // Without socket drops, ClockStep beats LateTx / VmReadDelay / WireLossH4 / WireBurstH3.
        let no_drop = CorrelateSample {
            rx_socket_drops: 0,
            ..all
        };
        assert_eq!(classify_event(&no_drop, &th), AttributionClass::ClockStep);

        // Without socket drops or ClockStep, LateTx beats VmReadDelay / WireLossH4 / WireBurstH3.
        let no_clock = CorrelateSample {
            rx_clock_step: false,
            ..no_drop
        };
        assert_eq!(classify_event(&no_clock, &th), AttributionClass::LateTx);

        // Without tx_matched, large send_late_us does NOT trigger LateTx; VmReadDelay still wins.
        let unmatched_vm = CorrelateSample {
            tx_matched: false,
            ..no_clock
        };
        assert_eq!(
            classify_event(&unmatched_vm, &th),
            AttributionClass::VmReadDelay
        );

        // Without socket drops, ClockStep, or LateTx, VmReadDelay beats UnmatchedTx / WireLossH4 / WireBurstH3.
        let no_late_tx = CorrelateSample {
            send_late_us: th.tx_late_threshold_us,
            ..no_clock
        };
        assert_eq!(
            classify_event(&no_late_tx, &th),
            AttributionClass::VmReadDelay
        );

        // Without host artifacts, UnmatchedTx blocks WireLossH4 and WireBurstH3.
        let unmatched_blocks_wire = CorrelateSample {
            rx_queue_delay_us: th.vm_queue_threshold_us,
            tx_matched: false,
            ..no_late_tx
        };
        assert_eq!(
            classify_event(&unmatched_blocks_wire, &th),
            AttributionClass::UnmatchedTx
        );

        // With matched clean TX & clean RX host, WireLossH4 beats RecoveredReorder / WireBurstH3.
        let no_vm_delay = CorrelateSample {
            rx_queue_delay_us: th.vm_queue_threshold_us,
            ..no_late_tx
        };
        assert_eq!(
            classify_event(&no_vm_delay, &th),
            AttributionClass::WireLossH4
        );

        // With 0 unrecovered missing_seq, verified compressed burst beats recovered_seq -> WireBurstH3.
        let verified_burst_after_recovery = CorrelateSample {
            missing_seq: 0,
            verified_wire_timing: true,
            ..no_vm_delay
        };
        assert_eq!(
            classify_event(&verified_burst_after_recovery, &th),
            AttributionClass::WireBurstH3
        );

        // With 0 unrecovered missing_seq and unverified timing, recovered_seq -> RecoveredReorder.
        let unverified_after_recovery = CorrelateSample {
            missing_seq: 0,
            verified_wire_timing: false,
            ..no_vm_delay
        };
        assert_eq!(
            classify_event(&unverified_after_recovery, &th),
            AttributionClass::RecoveredReorder
        );

        // With 0 missing/recovered and unverified timing, large rx_delta_us -> UnverifiedRxGap.
        let unverified_only = CorrelateSample {
            missing_seq: 0,
            recovered_seq: 0,
            verified_wire_timing: false,
            ..no_vm_delay
        };
        assert_eq!(
            classify_event(&unverified_only, &th),
            AttributionClass::UnverifiedRxGap
        );
    }

    #[test]
    fn attribution_categories_form_disjoint_partition() {
        let all_classes = [
            AttributionClass::Clean,
            AttributionClass::LateTx,
            AttributionClass::VmReadDelay,
            AttributionClass::ClockStep,
            AttributionClass::RxSocketDrop,
            AttributionClass::UnmatchedTx,
            AttributionClass::RecoveredReorder,
            AttributionClass::UnverifiedRxGap,
            AttributionClass::WireBurstH3,
            AttributionClass::WireLossH4,
        ];
        for cls in all_classes {
            let w = is_wire_attributed(cls);
            let h = is_host_attributed(cls);
            let i = is_indeterminate(cls);
            let count = (w as u8) + (h as u8) + (i as u8);
            if cls == AttributionClass::Clean {
                assert_eq!(count, 0);
            } else {
                assert_eq!(count, 1);
            }
        }
    }

    #[test]
    fn delta_and_burst_compression_math_is_overflow_safe() {
        assert_eq!(compute_send_late_us(1_000_000, 1_005_000), 0);
        assert_eq!(compute_send_late_us(1_042_999, 1_000_000), 42);
        assert_eq!(compute_gap_excess_us(2_000, 2_500), 0);
        assert_eq!(compute_gap_excess_us(42_500, 2_500), 40_000);
        assert_eq!(compute_burst_compression_us(10_000, 1_200), 8_800);
        assert_eq!(compute_burst_compression_us(1_000, 2_000), 0);

        assert!(is_compressed_burst(10_000, 2_500, 5));
        assert!(!is_compressed_burst(10_000, 2_501, 5));
        assert!(!is_compressed_burst(10_000, 1_000, 2));
        assert!(!is_compressed_burst(0, 0, 5));
        assert!(!is_compressed_burst(u64::MAX, u64::MAX, 5));
    }
}
