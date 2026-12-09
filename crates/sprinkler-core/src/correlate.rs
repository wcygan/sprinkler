//! Pure sequence-matched TX-vs-RX burst attribution and gap/burst delta math.
//!
//! Designed for Charon + Aeneas extraction to Lean 4: `#![no_std]`, zero dependencies,
//! integer microsecond/nanosecond arithmetic with saturating operations, and no closures
//! or iterators.

/// Strictly observational deterministic attribution class for a sequence-matched
/// TX/RX observation.
///
/// Precedence (highest to lowest) eliminates local/host measurement confounds and
/// indeterminate/unverified observations before attributing an event to the network path:
/// 1. `RxSocketDrop`: receiver kernel UDP socket buffer overflow (`rx_socket_drops > 0`)
/// 2. `ClockStep`: receiver wall-clock step or kernel-vs-userspace timestamp inversion
///    (`rx_clock_step == true`)
/// 3. `LateTx`: matched non-duplicate/non-reorder sender host paused/slipped past deadline
///    (`tx_matched && !duplicate_or_reorder && send_late_us > tx_late_threshold_us`)
/// 4. `SenderGap`: matched non-duplicate/non-reorder consecutive sender inter-send spacing
///    exceeded threshold
///    (`tx_matched && !duplicate_or_reorder && tx_delta_known && is_sender_gap(tx_delta_us, thresholds)`)
/// 5. `VmReadDelay`: receiver host stalled between kernel timestamp and userspace read
///    (`rx_queue_delay_us > vm_queue_threshold_us`)
/// 6. `DuplicateOrReorder`: unrecovered duplicate or backward out-of-order receipt
///    (`duplicate_or_reorder == true`)
/// 7. `UnmatchedTx`: missing sequences without confirmed TX send records, or anomalous RX
///    observation with no matching TX record
/// 8. `ConfirmedSendLoss`: clean matched TX & clean RX host with unrecovered missing
///    sequences that all have confirmed TX send records (`missing_seq > 0`)
/// 9. `VerifiedPathHold`: clean matched TX with known TX spacing, valid forward same-session
///    RX adjacency, clean RX host, zero unrecovered loss, and either full-range kernel burst
///    compression or a verified kernel RX gap with confirmed added delay beyond sender spacing
/// 10. `RecoveredReorder`: apparent hole fully recovered after drain (`recovered_seq > 0`)
/// 11. `AppObservedBurst`: userspace-observed compressed arrival without full-range kernel
///     verification (`app_burst_observed == true`)
/// 12. `UnverifiedRxGap`: elevated RX inter-arrival delta without verified path-hold proof
///     (`rx_delta_us > rx_gap_threshold_us`)
/// 13. `Clean`: all measurements within thresholds
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum AttributionClass {
    Clean,
    RxSocketDrop,
    ClockStep,
    LateTx,
    SenderGap,
    VmReadDelay,
    DuplicateOrReorder,
    UnmatchedTx,
    RecoveredReorder,
    AppObservedBurst,
    UnverifiedRxGap,
    ConfirmedSendLoss,
    VerifiedPathHold,
}

/// Thresholds (in microseconds) governing sequence-matched attribution.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct CorrelateThresholds {
    /// Expected TX pacing interval in microseconds (e.g. `2500` for `2.5ms`).
    pub expected_interval_us: u64,
    /// Maximum clean TX send lateness (`send_late_us > tx_late_threshold_us` -> `LateTx`,
    /// and `tx_delta_us > expected_interval_us + tx_late_threshold_us` -> `SenderGap`).
    pub tx_late_threshold_us: u64,
    /// Minimum RX inter-arrival delta treated as an anomalous hold
    /// (`rx_delta_us > rx_gap_threshold_us`).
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
    /// Matched consecutive sender inter-send spacing in microseconds.
    pub tx_delta_us: u64,
    /// `true` iff `tx_delta_us` is backed by matched TX records spanning the event.
    pub tx_delta_known: bool,
    /// Receiver inter-arrival delta in microseconds.
    pub rx_delta_us: u64,
    /// Receiver kernel-to-userspace queue delay in microseconds (`0` if unavailable).
    pub rx_queue_delay_us: u64,
    /// Unrecovered missing sequence numbers with confirmed TX send records.
    pub missing_seq: u64,
    /// Unrecovered missing sequence numbers without confirmed TX send records.
    pub unconfirmed_missing_seq: u64,
    /// Number of previously missing sequence numbers fully recovered after drain.
    pub recovered_seq: u64,
    /// Receiver kernel socket drop counter delta (`SO_RXQ_OVFL`, `0` if unavailable).
    pub rx_socket_drops: u64,
    /// Receiver wall-clock step or kernel-vs-userspace timestamp inversion detected.
    pub rx_clock_step: bool,
    /// Whether this RX observation matched a TX log record by `(session_id, seq)`.
    pub tx_matched: bool,
    /// Valid kernel RX gap confirmed on a gap event, with no clock step.
    pub verified_kernel_gap: bool,
    /// Valid full-range kernel burst compression across all `burst_count >= 3` packets,
    /// with no clock step.
    pub verified_kernel_burst: bool,
    /// Userspace-observed compressed arrival without full-range kernel verification.
    pub app_burst_observed: bool,
    /// `true` iff the gap's RX predecessor and current packet are explicitly known in the
    /// same session with strictly increasing `prev_seq < cur_seq`, intact clock continuity
    /// across both endpoints, no duplicate/reorder, and matched TX endpoints `(sid, prev_seq)`
    /// and `(sid, cur_seq)` (or full matched `[from_seq..=to_seq]` range for bursts).
    pub rx_adjacency_valid: bool,
    /// `true` iff the RX event is an unrecovered duplicate (`prev_seq == cur_seq`, repeated
    /// `(sid, seq)`, or `duplicate` packet kind) or backward out-of-order receipt
    /// (`prev_seq > cur_seq`).
    pub duplicate_or_reorder: bool,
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

/// Computes additional inter-arrival spacing introduced beyond matched sender spacing
/// (`rx_delta_us - tx_delta_us`), saturating at `0`.
#[inline]
pub fn compute_added_rx_gap_us(rx_delta_us: u64, tx_delta_us: u64) -> u64 {
    rx_delta_us.saturating_sub(tx_delta_us)
}

/// Computes the minimum added delay above sender spacing required to confirm an added RX gap
/// (`rx_gap_threshold_us - expected_interval_us`), saturating at `0`.
#[inline]
pub fn added_gap_threshold_us(thresholds: &CorrelateThresholds) -> u64 {
    thresholds
        .rx_gap_threshold_us
        .saturating_sub(thresholds.expected_interval_us)
}

/// Returns `true` when matched sender inter-send spacing exceeds the expected pacing interval
/// plus the TX lateness allowance (`tx_delta_us > expected_interval_us + tx_late_threshold_us`).
#[inline]
pub fn is_sender_gap(tx_delta_us: u64, thresholds: &CorrelateThresholds) -> bool {
    tx_delta_us
        > thresholds
            .expected_interval_us
            .saturating_add(thresholds.tx_late_threshold_us)
}

/// Returns `true` when receiver spacing strictly exceeds sender spacing by more than
/// `added_gap_threshold_us(thresholds)`.
#[inline]
pub fn has_confirmed_added_rx_gap(
    rx_delta_us: u64,
    tx_delta_us: u64,
    thresholds: &CorrelateThresholds,
) -> bool {
    rx_delta_us > tx_delta_us
        && compute_added_rx_gap_us(rx_delta_us, tx_delta_us) > added_gap_threshold_us(thresholds)
}

/// Returns `true` when RX predecessor and current packet establish valid forward
/// same-session adjacency with intact clock continuity and no duplicate/reorder.
#[inline]
pub fn is_valid_rx_adjacency(
    same_session: bool,
    prev_seq: u64,
    cur_seq: u64,
    clock_continuous: bool,
    duplicate_or_reorder: bool,
) -> bool {
    same_session && prev_seq < cur_seq && clock_continuous && !duplicate_or_reorder
}

/// Returns `true` when an `rx_long_gap` event and an unrecovered duplicate `late_recovery`
/// event belong to the same individual packet receipt rather than two distinct receipts
/// sharing `(session_id, seq)`.
///
/// An explicit first-arrival gap (`gap_is_explicit_first_arrival == true`, e.g.
/// `rx_packet_kind` is `in_order` or `gap_skipped` with forward `prev_seq < seq`) never
/// binds to a duplicate receipt. Otherwise, receipts pair only when they share the same
/// `(session_id, seq)` and match on explicit `rx_receipt_id` (when both carry one) or on
/// receipt timestamps (for legacy logs lacking receipt IDs).
#[inline]
pub fn is_companion_duplicate_receipt(
    same_session_and_seq: bool,
    gap_is_explicit_first_arrival: bool,
    has_both_receipt_ids: bool,
    receipt_ids_equal: bool,
    has_matching_timestamp: bool,
) -> bool {
    if !same_session_and_seq || gap_is_explicit_first_arrival {
        return false;
    }
    if has_both_receipt_ids {
        receipt_ids_equal
    } else {
        has_matching_timestamp
    }
}

/// Returns `true` when the observation carries verified kernel timing, valid forward
/// same-session RX adjacency (with no duplicate/reorder), plus known matched TX spacing
/// proving an in-path hold (either full-range kernel burst compression or a verified
/// kernel RX gap exceeding both the RX gap threshold and the added-delay threshold).
#[inline]
pub fn has_verified_path_hold(sample: &CorrelateSample, thresholds: &CorrelateThresholds) -> bool {
    if !sample.tx_delta_known || !sample.rx_adjacency_valid || sample.duplicate_or_reorder {
        return false;
    }
    if sample.verified_kernel_burst {
        return true;
    }
    sample.verified_kernel_gap
        && sample.rx_delta_us > thresholds.rx_gap_threshold_us
        && has_confirmed_added_rx_gap(sample.rx_delta_us, sample.tx_delta_us, thresholds)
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
    } else if sample.tx_matched
        && !sample.duplicate_or_reorder
        && sample.send_late_us > thresholds.tx_late_threshold_us
    {
        AttributionClass::LateTx
    } else if sample.tx_matched
        && !sample.duplicate_or_reorder
        && sample.tx_delta_known
        && is_sender_gap(sample.tx_delta_us, thresholds)
    {
        AttributionClass::SenderGap
    } else if sample.rx_queue_delay_us > thresholds.vm_queue_threshold_us {
        AttributionClass::VmReadDelay
    } else if sample.duplicate_or_reorder {
        AttributionClass::DuplicateOrReorder
    } else if sample.unconfirmed_missing_seq > 0
        || (!sample.tx_matched
            && (sample.missing_seq > 0
                || sample.rx_delta_us > thresholds.rx_gap_threshold_us
                || sample.app_burst_observed
                || sample.verified_kernel_burst
                || sample.verified_kernel_gap))
    {
        AttributionClass::UnmatchedTx
    } else if sample.missing_seq > 0 {
        AttributionClass::ConfirmedSendLoss
    } else if has_verified_path_hold(sample, thresholds) {
        AttributionClass::VerifiedPathHold
    } else if sample.recovered_seq > 0 {
        AttributionClass::RecoveredReorder
    } else if sample.app_burst_observed {
        AttributionClass::AppObservedBurst
    } else if sample.rx_delta_us > thresholds.rx_gap_threshold_us {
        AttributionClass::UnverifiedRxGap
    } else {
        AttributionClass::Clean
    }
}

/// Returns `true` if the attribution class implicates the network path
/// (`VerifiedPathHold` or `ConfirmedSendLoss`).
#[inline]
pub fn is_wire_attributed(class: AttributionClass) -> bool {
    match class {
        AttributionClass::VerifiedPathHold => true,
        AttributionClass::ConfirmedSendLoss => true,
        AttributionClass::Clean => false,
        AttributionClass::RxSocketDrop => false,
        AttributionClass::ClockStep => false,
        AttributionClass::LateTx => false,
        AttributionClass::SenderGap => false,
        AttributionClass::VmReadDelay => false,
        AttributionClass::DuplicateOrReorder => false,
        AttributionClass::UnmatchedTx => false,
        AttributionClass::RecoveredReorder => false,
        AttributionClass::AppObservedBurst => false,
        AttributionClass::UnverifiedRxGap => false,
    }
}

/// Returns `true` if the attribution class implicates a local host/endpoint artifact
/// (`RxSocketDrop`, `ClockStep`, `LateTx`, `SenderGap`, or `VmReadDelay`).
#[inline]
pub fn is_host_attributed(class: AttributionClass) -> bool {
    match class {
        AttributionClass::RxSocketDrop => true,
        AttributionClass::ClockStep => true,
        AttributionClass::LateTx => true,
        AttributionClass::SenderGap => true,
        AttributionClass::VmReadDelay => true,
        AttributionClass::Clean => false,
        AttributionClass::DuplicateOrReorder => false,
        AttributionClass::UnmatchedTx => false,
        AttributionClass::RecoveredReorder => false,
        AttributionClass::AppObservedBurst => false,
        AttributionClass::UnverifiedRxGap => false,
        AttributionClass::ConfirmedSendLoss => false,
        AttributionClass::VerifiedPathHold => false,
    }
}

/// Returns `true` if the attribution class is indeterminate / non-wire-conclusive
/// (`DuplicateOrReorder`, `UnmatchedTx`, `RecoveredReorder`, `AppObservedBurst`,
/// or `UnverifiedRxGap`).
#[inline]
pub fn is_indeterminate(class: AttributionClass) -> bool {
    match class {
        AttributionClass::DuplicateOrReorder => true,
        AttributionClass::UnmatchedTx => true,
        AttributionClass::RecoveredReorder => true,
        AttributionClass::AppObservedBurst => true,
        AttributionClass::UnverifiedRxGap => true,
        AttributionClass::Clean => false,
        AttributionClass::RxSocketDrop => false,
        AttributionClass::ClockStep => false,
        AttributionClass::LateTx => false,
        AttributionClass::SenderGap => false,
        AttributionClass::VmReadDelay => false,
        AttributionClass::ConfirmedSendLoss => false,
        AttributionClass::VerifiedPathHold => false,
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
            tx_delta_us: 2_500,
            tx_delta_known: true,
            rx_delta_us: 2_510,
            rx_queue_delay_us: 15,
            missing_seq: 0,
            unconfirmed_missing_seq: 0,
            recovered_seq: 0,
            rx_socket_drops: 0,
            rx_clock_step: false,
            tx_matched: true,
            verified_kernel_gap: false,
            verified_kernel_burst: false,
            app_burst_observed: false,
            rx_adjacency_valid: true,
            duplicate_or_reorder: false,
        }
    }

    #[test]
    fn classifies_all_thirteen_attribution_classes() {
        let th = default_thresholds();
        let clean = clean_sample();

        // 1. Clean
        assert_eq!(classify_event(&clean, &th), AttributionClass::Clean);
        assert!(!is_wire_attributed(AttributionClass::Clean));
        assert!(!is_host_attributed(AttributionClass::Clean));
        assert!(!is_indeterminate(AttributionClass::Clean));

        // 2. RxSocketDrop
        let rx_drop = CorrelateSample {
            send_late_us: 10,
            rx_delta_us: 15_000,
            rx_queue_delay_us: 50,
            missing_seq: 3,
            rx_socket_drops: 1,
            rx_clock_step: true,
            verified_kernel_gap: true,
            ..clean
        };
        assert_eq!(
            classify_event(&rx_drop, &th),
            AttributionClass::RxSocketDrop
        );
        assert!(is_host_attributed(AttributionClass::RxSocketDrop));

        // 3. ClockStep
        let clock_step = CorrelateSample {
            send_late_us: 20,
            rx_delta_us: 50_000,
            rx_queue_delay_us: 1_000,
            rx_clock_step: true,
            ..clean
        };
        assert_eq!(
            classify_event(&clock_step, &th),
            AttributionClass::ClockStep
        );
        assert!(is_host_attributed(AttributionClass::ClockStep));
        assert!(!is_wire_attributed(AttributionClass::ClockStep));

        // 4. LateTx
        let late_tx = CorrelateSample {
            send_late_us: 8_000,
            rx_delta_us: 10_500,
            rx_queue_delay_us: 10,
            verified_kernel_gap: true,
            ..clean
        };
        assert_eq!(classify_event(&late_tx, &th), AttributionClass::LateTx);
        assert!(is_host_attributed(AttributionClass::LateTx));

        // 5. SenderGap
        let sender_gap = CorrelateSample {
            send_late_us: 0,
            tx_delta_us: 50_000,
            tx_delta_known: true,
            rx_delta_us: 50_000,
            verified_kernel_gap: true,
            ..clean
        };
        assert_eq!(
            classify_event(&sender_gap, &th),
            AttributionClass::SenderGap
        );
        assert!(is_host_attributed(AttributionClass::SenderGap));
        assert!(!is_wire_attributed(AttributionClass::SenderGap));

        // 6. VmReadDelay
        let vm_delay = CorrelateSample {
            send_late_us: 25,
            rx_delta_us: 12_000,
            rx_queue_delay_us: 9_500,
            verified_kernel_gap: true,
            ..clean
        };
        assert_eq!(
            classify_event(&vm_delay, &th),
            AttributionClass::VmReadDelay
        );
        assert!(is_host_attributed(AttributionClass::VmReadDelay));

        // 7. DuplicateOrReorder
        let dup_reorder = CorrelateSample {
            send_late_us: 10,
            rx_delta_us: 50_000,
            verified_kernel_gap: true,
            rx_adjacency_valid: false,
            duplicate_or_reorder: true,
            ..clean
        };
        assert_eq!(
            classify_event(&dup_reorder, &th),
            AttributionClass::DuplicateOrReorder
        );
        assert!(is_indeterminate(AttributionClass::DuplicateOrReorder));
        assert!(!is_wire_attributed(AttributionClass::DuplicateOrReorder));
        assert!(!is_host_attributed(AttributionClass::DuplicateOrReorder));

        // 8. UnmatchedTx (via !tx_matched on each anomalous trigger and via unconfirmed_missing_seq)
        let unmatched_gap = CorrelateSample {
            send_late_us: 0,
            rx_delta_us: 50_000,
            tx_matched: false,
            verified_kernel_gap: true,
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

        let unmatched_app_burst = CorrelateSample {
            tx_matched: false,
            app_burst_observed: true,
            ..clean
        };
        assert_eq!(
            classify_event(&unmatched_app_burst, &th),
            AttributionClass::UnmatchedTx
        );

        let unmatched_kernel_burst = CorrelateSample {
            tx_matched: false,
            verified_kernel_burst: true,
            ..clean
        };
        assert_eq!(
            classify_event(&unmatched_kernel_burst, &th),
            AttributionClass::UnmatchedTx
        );

        let unmatched_kernel_gap = CorrelateSample {
            tx_matched: false,
            verified_kernel_gap: true,
            ..clean
        };
        assert_eq!(
            classify_event(&unmatched_kernel_gap, &th),
            AttributionClass::UnmatchedTx
        );

        // 9. ConfirmedSendLoss
        let confirmed_loss = CorrelateSample {
            send_late_us: 30,
            rx_delta_us: 45_000,
            rx_queue_delay_us: 20,
            missing_seq: 2,
            ..clean
        };
        assert_eq!(
            classify_event(&confirmed_loss, &th),
            AttributionClass::ConfirmedSendLoss
        );
        assert!(is_wire_attributed(AttributionClass::ConfirmedSendLoss));

        // 10. VerifiedPathHold (verified kernel gap & verified kernel burst)
        let verified_gap = CorrelateSample {
            send_late_us: 30,
            tx_delta_us: 2_500,
            tx_delta_known: true,
            rx_delta_us: 45_000,
            rx_queue_delay_us: 20,
            verified_kernel_gap: true,
            ..clean
        };
        assert_eq!(
            classify_event(&verified_gap, &th),
            AttributionClass::VerifiedPathHold
        );
        assert!(is_wire_attributed(AttributionClass::VerifiedPathHold));

        let verified_burst = CorrelateSample {
            send_late_us: 30,
            tx_delta_us: 2_500,
            tx_delta_known: true,
            rx_delta_us: 400,
            rx_queue_delay_us: 20,
            verified_kernel_burst: true,
            ..clean
        };
        assert_eq!(
            classify_event(&verified_burst, &th),
            AttributionClass::VerifiedPathHold
        );

        // 11. RecoveredReorder
        let recovered_only = CorrelateSample {
            rx_delta_us: 50_000,
            missing_seq: 0,
            recovered_seq: 2,
            verified_kernel_gap: false,
            ..clean
        };
        assert_eq!(
            classify_event(&recovered_only, &th),
            AttributionClass::RecoveredReorder
        );
        assert!(is_indeterminate(AttributionClass::RecoveredReorder));
        assert!(!is_wire_attributed(AttributionClass::RecoveredReorder));

        // 12. AppObservedBurst
        let app_burst = CorrelateSample {
            rx_delta_us: 400,
            app_burst_observed: true,
            verified_kernel_burst: false,
            ..clean
        };
        assert_eq!(
            classify_event(&app_burst, &th),
            AttributionClass::AppObservedBurst
        );
        assert!(is_indeterminate(AttributionClass::AppObservedBurst));
        assert!(!is_wire_attributed(AttributionClass::AppObservedBurst));

        // 13. UnverifiedRxGap
        let unverified_gap = CorrelateSample {
            send_late_us: 30,
            rx_delta_us: 50_000,
            rx_queue_delay_us: 1_000,
            verified_kernel_gap: false,
            ..clean
        };
        assert_eq!(
            classify_event(&unverified_gap, &th),
            AttributionClass::UnverifiedRxGap
        );
        assert!(is_indeterminate(AttributionClass::UnverifiedRxGap));
        assert!(!is_wire_attributed(AttributionClass::UnverifiedRxGap));
    }

    #[test]
    fn precedence_eliminates_host_and_indeterminate_confounds_before_wire() {
        let th = default_thresholds();

        // Step 1: All faults present simultaneously -> RxSocketDrop wins.
        let all = CorrelateSample {
            send_late_us: 10_000,
            tx_delta_us: 50_000,
            tx_delta_known: true,
            rx_delta_us: 90_000,
            rx_queue_delay_us: 10_000,
            missing_seq: 5,
            unconfirmed_missing_seq: 1,
            recovered_seq: 3,
            rx_socket_drops: 2,
            rx_clock_step: true,
            tx_matched: true,
            verified_kernel_gap: true,
            verified_kernel_burst: true,
            app_burst_observed: true,
            rx_adjacency_valid: true,
            duplicate_or_reorder: false,
        };
        assert_eq!(classify_event(&all, &th), AttributionClass::RxSocketDrop);

        // Step 2: Without socket drops -> ClockStep wins.
        let step2 = CorrelateSample {
            rx_socket_drops: 0,
            ..all
        };
        assert_eq!(classify_event(&step2, &th), AttributionClass::ClockStep);

        // Step 3: Without ClockStep -> LateTx wins.
        let step3 = CorrelateSample {
            rx_clock_step: false,
            ..step2
        };
        assert_eq!(classify_event(&step3, &th), AttributionClass::LateTx);

        // Without tx_matched, large send_late_us and tx_delta_us do NOT trigger LateTx/SenderGap.
        let unmatched_vm = CorrelateSample {
            tx_matched: false,
            ..step3
        };
        assert_eq!(
            classify_event(&unmatched_vm, &th),
            AttributionClass::VmReadDelay
        );

        // With duplicate_or_reorder == true, LateTx and SenderGap are bypassed so VmReadDelay wins.
        let dup_vm = CorrelateSample {
            duplicate_or_reorder: true,
            ..step3
        };
        assert_eq!(classify_event(&dup_vm, &th), AttributionClass::VmReadDelay);

        // Step 4: Without LateTx -> SenderGap wins over VmReadDelay / UnmatchedTx / wire classes.
        let step4 = CorrelateSample {
            send_late_us: th.tx_late_threshold_us,
            ..step3
        };
        assert_eq!(classify_event(&step4, &th), AttributionClass::SenderGap);

        // Without tx_delta_known, large tx_delta_us does NOT trigger SenderGap; VmReadDelay wins.
        let unknown_tx_delta_vm = CorrelateSample {
            tx_delta_known: false,
            ..step4
        };
        assert_eq!(
            classify_event(&unknown_tx_delta_vm, &th),
            AttributionClass::VmReadDelay
        );

        // Step 5: Without SenderGap -> VmReadDelay wins.
        let step5 = CorrelateSample {
            tx_delta_us: th.expected_interval_us,
            ..step4
        };
        assert_eq!(classify_event(&step5, &th), AttributionClass::VmReadDelay);

        // Step 6: Without VmReadDelay -> DuplicateOrReorder beats UnmatchedTx / wire classes.
        let step6_dup = CorrelateSample {
            rx_queue_delay_us: th.vm_queue_threshold_us,
            duplicate_or_reorder: true,
            ..step5
        };
        assert_eq!(
            classify_event(&step6_dup, &th),
            AttributionClass::DuplicateOrReorder
        );

        // Step 7: Without DuplicateOrReorder -> UnmatchedTx (from unconfirmed_missing_seq > 0) blocks wire.
        let step7_partial = CorrelateSample {
            duplicate_or_reorder: false,
            ..step6_dup
        };
        assert_eq!(
            classify_event(&step7_partial, &th),
            AttributionClass::UnmatchedTx
        );

        // Step 7 (alternate): With unconfirmed_missing_seq == 0 and !tx_matched -> UnmatchedTx.
        let step7_unmatched = CorrelateSample {
            unconfirmed_missing_seq: 0,
            tx_matched: false,
            ..step7_partial
        };
        assert_eq!(
            classify_event(&step7_unmatched, &th),
            AttributionClass::UnmatchedTx
        );

        // Step 8: With matched clean TX & clean RX host and 0 unconfirmed missing -> ConfirmedSendLoss.
        let step8 = CorrelateSample {
            unconfirmed_missing_seq: 0,
            ..step7_partial
        };
        assert_eq!(
            classify_event(&step8, &th),
            AttributionClass::ConfirmedSendLoss
        );

        // Step 9a: With 0 unrecovered loss -> VerifiedPathHold (burst) beats RecoveredReorder.
        let step9_burst = CorrelateSample {
            missing_seq: 0,
            ..step8
        };
        assert_eq!(
            classify_event(&step9_burst, &th),
            AttributionClass::VerifiedPathHold
        );

        // Step 9b: Without verified burst -> VerifiedPathHold (gap) beats RecoveredReorder.
        let step9_gap = CorrelateSample {
            verified_kernel_burst: false,
            ..step9_burst
        };
        assert_eq!(
            classify_event(&step9_gap, &th),
            AttributionClass::VerifiedPathHold
        );

        // Step 10: Without verified path hold -> RecoveredReorder beats AppObservedBurst & UnverifiedRxGap.
        let step10 = CorrelateSample {
            verified_kernel_gap: false,
            ..step9_gap
        };
        assert_eq!(
            classify_event(&step10, &th),
            AttributionClass::RecoveredReorder
        );

        // Step 11: Without recovered_seq -> AppObservedBurst beats UnverifiedRxGap.
        let step11 = CorrelateSample {
            recovered_seq: 0,
            ..step10
        };
        assert_eq!(
            classify_event(&step11, &th),
            AttributionClass::AppObservedBurst
        );

        // Step 12: Without app_burst_observed -> UnverifiedRxGap.
        let step12 = CorrelateSample {
            app_burst_observed: false,
            ..step11
        };
        assert_eq!(
            classify_event(&step12, &th),
            AttributionClass::UnverifiedRxGap
        );

        // Step 13: Within rx_gap_threshold_us -> Clean.
        let step13 = CorrelateSample {
            rx_delta_us: th.rx_gap_threshold_us,
            ..step12
        };
        assert_eq!(classify_event(&step13, &th), AttributionClass::Clean);
    }

    #[test]
    fn attribution_categories_form_four_way_disjoint_partition() {
        let all_classes = [
            AttributionClass::Clean,
            AttributionClass::RxSocketDrop,
            AttributionClass::ClockStep,
            AttributionClass::LateTx,
            AttributionClass::SenderGap,
            AttributionClass::VmReadDelay,
            AttributionClass::DuplicateOrReorder,
            AttributionClass::UnmatchedTx,
            AttributionClass::RecoveredReorder,
            AttributionClass::AppObservedBurst,
            AttributionClass::UnverifiedRxGap,
            AttributionClass::ConfirmedSendLoss,
            AttributionClass::VerifiedPathHold,
        ];
        let mut wire_count = 0u8;
        let mut host_count = 0u8;
        let mut indet_count = 0u8;
        let mut clean_count = 0u8;

        for cls in all_classes {
            let w = is_wire_attributed(cls);
            let h = is_host_attributed(cls);
            let i = is_indeterminate(cls);
            let count = (w as u8) + (h as u8) + (i as u8);
            if cls == AttributionClass::Clean {
                assert_eq!(count, 0);
                clean_count += 1;
            } else {
                assert_eq!(count, 1);
            }
            wire_count += w as u8;
            host_count += h as u8;
            indet_count += i as u8;
        }

        assert_eq!(clean_count, 1);
        assert_eq!(wire_count, 2);
        assert_eq!(host_count, 5);
        assert_eq!(indet_count, 5);
    }

    #[test]
    fn sender_gap_50ms_50ms_repro_never_attributes_wire() {
        let th = default_thresholds();
        // Sender experienced a 50ms inter-send gap (send_late_us=0, e.g. reset baseline)
        // and receiver saw an identical 50ms verified kernel RX gap.
        let repro = CorrelateSample {
            send_late_us: 0,
            tx_delta_us: 50_000,
            tx_delta_known: true,
            rx_delta_us: 50_000,
            verified_kernel_gap: true,
            ..clean_sample()
        };
        assert_eq!(classify_event(&repro, &th), AttributionClass::SenderGap);
        assert!(is_host_attributed(AttributionClass::SenderGap));
        assert!(!is_wire_attributed(classify_event(&repro, &th)));
        assert!(!has_verified_path_hold(&repro, &th));

        // Even if tx_late_threshold_us is wide enough that is_sender_gap is false,
        // zero added RX gap (50ms - 50ms == 0) still cannot verify a path hold.
        let wide_tx_th = CorrelateThresholds {
            tx_late_threshold_us: 60_000,
            ..th
        };
        assert!(!is_sender_gap(repro.tx_delta_us, &wide_tx_th));
        assert!(!has_confirmed_added_rx_gap(
            repro.rx_delta_us,
            repro.tx_delta_us,
            &wide_tx_th
        ));
        assert!(!has_verified_path_hold(&repro, &wide_tx_th));
        assert_eq!(
            classify_event(&repro, &wide_tx_th),
            AttributionClass::UnverifiedRxGap
        );
    }

    #[test]
    fn userspace_only_burst_classifies_app_observed_burst() {
        let th = default_thresholds();
        let sample = CorrelateSample {
            tx_delta_us: 2_500,
            tx_delta_known: true,
            rx_delta_us: 300,
            verified_kernel_burst: false,
            verified_kernel_gap: false,
            app_burst_observed: true,
            ..clean_sample()
        };
        assert_eq!(
            classify_event(&sample, &th),
            AttributionClass::AppObservedBurst
        );
        assert!(is_indeterminate(AttributionClass::AppObservedBurst));
        assert!(!is_wire_attributed(AttributionClass::AppObservedBurst));

        // Even if verified_kernel_burst is set, unknown tx_delta prevents VerifiedPathHold.
        let unknown_tx_burst = CorrelateSample {
            tx_delta_known: false,
            verified_kernel_burst: true,
            app_burst_observed: true,
            ..clean_sample()
        };
        assert!(!has_verified_path_hold(&unknown_tx_burst, &th));
        assert_eq!(
            classify_event(&unknown_tx_burst, &th),
            AttributionClass::AppObservedBurst
        );
    }

    #[test]
    fn partial_tx_coverage_missing_seq_classifies_unmatched_tx() {
        let th = default_thresholds();
        // One missing sequence has a confirmed TX record, another does not -> UnmatchedTx.
        let sample = CorrelateSample {
            tx_matched: true,
            missing_seq: 1,
            unconfirmed_missing_seq: 1,
            rx_delta_us: 20_000,
            verified_kernel_gap: true,
            ..clean_sample()
        };
        assert_eq!(classify_event(&sample, &th), AttributionClass::UnmatchedTx);
        assert!(!is_wire_attributed(classify_event(&sample, &th)));
        assert!(is_indeterminate(classify_event(&sample, &th)));
    }

    #[test]
    fn three_packet_verified_kernel_burst_and_verified_kernel_gap_classify_verified_path_hold() {
        let th = default_thresholds();

        // 3 packets paced at 2.5ms (tx_span=5000us) arriving over 1200us in kernel timestamps.
        assert!(is_compressed_burst(5_000, 1_200, 3));
        let burst_sample = CorrelateSample {
            tx_delta_us: 2_500,
            tx_delta_known: true,
            rx_delta_us: 600,
            verified_kernel_burst: true,
            app_burst_observed: true,
            ..clean_sample()
        };
        assert!(has_verified_path_hold(&burst_sample, &th));
        assert_eq!(
            classify_event(&burst_sample, &th),
            AttributionClass::VerifiedPathHold
        );
        assert!(is_wire_attributed(AttributionClass::VerifiedPathHold));

        // Verified kernel gap with matched 2.5ms TX spacing and 45ms kernel RX spacing.
        let gap_sample = CorrelateSample {
            tx_delta_us: 2_500,
            tx_delta_known: true,
            rx_delta_us: 45_000,
            verified_kernel_gap: true,
            ..clean_sample()
        };
        assert!(has_confirmed_added_rx_gap(45_000, 2_500, &th));
        assert!(has_verified_path_hold(&gap_sample, &th));
        assert_eq!(
            classify_event(&gap_sample, &th),
            AttributionClass::VerifiedPathHold
        );

        // Verified kernel gap with unknown TX spacing must NOT verify a path hold.
        let unknown_tx_gap = CorrelateSample {
            tx_delta_known: false,
            ..gap_sample
        };
        assert!(!has_verified_path_hold(&unknown_tx_gap, &th));
        assert_eq!(
            classify_event(&unknown_tx_gap, &th),
            AttributionClass::UnverifiedRxGap
        );
    }

    #[test]
    fn delta_and_burst_compression_math_is_overflow_safe() {
        let th = default_thresholds();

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

        assert_eq!(compute_added_rx_gap_us(2_000, 2_500), 0);
        assert_eq!(compute_added_rx_gap_us(45_000, 2_500), 42_500);
        assert_eq!(compute_added_rx_gap_us(0, u64::MAX), 0);

        assert_eq!(added_gap_threshold_us(&th), 2_500);
        let inverted_th = CorrelateThresholds {
            expected_interval_us: 10_000,
            rx_gap_threshold_us: 5_000,
            ..th
        };
        assert_eq!(added_gap_threshold_us(&inverted_th), 0);

        // Exact boundary checks for is_sender_gap and has_confirmed_added_rx_gap.
        assert!(!is_sender_gap(5_000, &th));
        assert!(is_sender_gap(5_001, &th));
        let max_th = CorrelateThresholds {
            expected_interval_us: u64::MAX,
            tx_late_threshold_us: u64::MAX,
            ..th
        };
        assert!(!is_sender_gap(u64::MAX, &max_th));

        assert!(!has_confirmed_added_rx_gap(5_000, 2_500, &th));
        assert!(has_confirmed_added_rx_gap(5_001, 2_500, &th));
        assert!(!has_confirmed_added_rx_gap(2_500, 2_500, &inverted_th));
        assert!(has_confirmed_added_rx_gap(2_501, 2_500, &inverted_th));
    }

    #[test]
    fn valid_rx_adjacency_checks_session_order_clock_and_duplicate() {
        // Same session, strictly forward seq, continuous clock, not duplicate/reorder -> true.
        assert!(is_valid_rx_adjacency(true, 10, 11, true, false));
        assert!(is_valid_rx_adjacency(true, 10, 15, true, false));
        assert!(is_valid_rx_adjacency(true, 0, u64::MAX, true, false));

        // Duplicate (prev_seq == cur_seq) -> false.
        assert!(!is_valid_rx_adjacency(true, 10, 10, true, false));

        // Backward reorder (prev_seq > cur_seq) -> false.
        assert!(!is_valid_rx_adjacency(true, 11, 10, true, false));

        // Cross-session -> false.
        assert!(!is_valid_rx_adjacency(false, 10, 11, true, false));

        // Broken clock continuity -> false.
        assert!(!is_valid_rx_adjacency(true, 10, 11, false, false));

        // Explicit duplicate/reorder flag -> false.
        assert!(!is_valid_rx_adjacency(true, 10, 11, true, true));
    }

    #[test]
    fn delayed_duplicate_classifies_duplicate_or_reorder_never_verified_path_hold() {
        let th = default_thresholds();
        let dup_gap = CorrelateSample {
            tx_delta_us: 2_500,
            tx_delta_known: true,
            rx_delta_us: 50_000,
            verified_kernel_gap: true,
            rx_adjacency_valid: true,
            duplicate_or_reorder: true,
            ..clean_sample()
        };
        assert!(!has_verified_path_hold(&dup_gap, &th));
        assert_eq!(
            classify_event(&dup_gap, &th),
            AttributionClass::DuplicateOrReorder
        );
        assert!(is_indeterminate(classify_event(&dup_gap, &th)));
        assert!(!is_wire_attributed(classify_event(&dup_gap, &th)));

        // Even with verified_kernel_burst or high TX lateness/gap, duplicate_or_reorder
        // stays DuplicateOrReorder (never VerifiedPathHold, LateTx, or SenderGap).
        let dup_with_tx_noise = CorrelateSample {
            send_late_us: 20_000,
            tx_delta_us: 50_000,
            verified_kernel_burst: true,
            ..dup_gap
        };
        assert!(!has_verified_path_hold(&dup_with_tx_noise, &th));
        assert_eq!(
            classify_event(&dup_with_tx_noise, &th),
            AttributionClass::DuplicateOrReorder
        );
    }

    #[test]
    fn unknown_rx_adjacency_classifies_unverified_rx_gap_never_verified_path_hold() {
        let th = default_thresholds();
        let unknown_adj_gap = CorrelateSample {
            tx_delta_us: 2_500,
            tx_delta_known: true,
            rx_delta_us: 50_000,
            verified_kernel_gap: true,
            rx_adjacency_valid: false,
            duplicate_or_reorder: false,
            ..clean_sample()
        };
        assert!(!has_verified_path_hold(&unknown_adj_gap, &th));
        assert_eq!(
            classify_event(&unknown_adj_gap, &th),
            AttributionClass::UnverifiedRxGap
        );
        assert!(is_indeterminate(classify_event(&unknown_adj_gap, &th)));
        assert!(!is_wire_attributed(classify_event(&unknown_adj_gap, &th)));

        // Unknown adjacency also blocks verified_kernel_burst from claiming VerifiedPathHold.
        let unknown_adj_burst = CorrelateSample {
            rx_delta_us: 400,
            verified_kernel_gap: false,
            verified_kernel_burst: true,
            app_burst_observed: true,
            rx_adjacency_valid: false,
            duplicate_or_reorder: false,
            ..clean_sample()
        };
        assert!(!has_verified_path_hold(&unknown_adj_burst, &th));
        assert_eq!(
            classify_event(&unknown_adj_burst, &th),
            AttributionClass::AppObservedBurst
        );
    }

    #[test]
    fn companion_duplicate_receipt_never_masks_explicit_first_arrival_or_distinct_receipt() {
        // Explicit first-arrival rx_long_gap (in_order, prev_seq < seq) NEVER pairs with a later duplicate.
        assert!(!is_companion_duplicate_receipt(
            true, true, true, true, true
        ));
        assert!(!is_companion_duplicate_receipt(
            true, true, false, false, true
        ));
        // Distinct receipt IDs on the same (session, seq) NEVER pair even if timestamps collide.
        assert!(!is_companion_duplicate_receipt(
            true, false, true, false, true
        ));
        // Equal receipt IDs on the same (session, seq) pair cleanly.
        assert!(is_companion_duplicate_receipt(
            true, false, true, true, false
        ));
        // Legacy log without receipt IDs pairs strictly on matching receipt timestamp.
        assert!(is_companion_duplicate_receipt(
            true, false, false, false, true
        ));
        assert!(!is_companion_duplicate_receipt(
            true, false, false, false, false
        ));
        // Different (session, seq) never pairs.
        assert!(!is_companion_duplicate_receipt(
            false, false, true, true, true
        ));
    }
}
