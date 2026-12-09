//! Pure nanosecond pacing schedule implementing the no-catch-up-burst slip policy,
//! plus integer-safe OS timer-coalescing / sleep-overshoot classification.

/// Startup calibration probe sleep target (2 ms in microseconds).
pub const CALIBRATION_SLEEP_US: u64 = 2_000;

/// Minimum strict-mode calibration wake-overshoot ceiling (1.5 ms in microseconds).
///
/// Healthy interactive macOS `mach_wait_until(2 ms)` sleeps carry ~25% (~500 us)
/// XNU timer leeway. Flooring the strict ceiling at 1.5 ms avoids false positives
/// on short intervals while catching XNU `UTILITY` (~3.5–8 ms) and `BACKGROUND`
/// (~50–62 ms) timer coalescing cleanly.
pub const MIN_STRICT_OVERSHOOT_THRESHOLD_US: u64 = 1_500;

/// Maximum strict-mode calibration wake-overshoot ceiling (3 ms in microseconds).
///
/// Capping at 3 ms ensures severe OS timer coalescing is still flagged even when
/// pacing at longer intervals (e.g. 5–20 ms).
pub const MAX_STRICT_OVERSHOOT_THRESHOLD_US: u64 = 3_000;

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum AdvanceOutcome {
    Normal,
    Slipped,
}

/// Classification of measured startup sleep-wakeup overshoot against pacing thresholds.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum TimerCoalescingClass {
    /// Wakeup overshoot stays within the warning threshold (`overshoot_us <= warn_threshold_us`).
    Healthy,
    /// Elevated jitter above the warning threshold but within the strict fail ceiling
    /// (`warn_threshold_us < overshoot_us <= fail_threshold_us`).
    Elevated,
    /// Severe OS timer coalescing exceeding the strict fail ceiling
    /// (`overshoot_us > fail_threshold_us`).
    Coalesced,
}

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct PacerScheduleCore {
    pub interval_ns: u64,
    pub next_deadline_ns: u64,
    pub slipped_slots: u64,
}

impl PacerScheduleCore {
    #[inline]
    pub fn new(start_ns: u64, interval_ns: u64) -> Self {
        Self {
            interval_ns,
            next_deadline_ns: start_ns,
            slipped_slots: 0,
        }
    }

    /// Advances the schedule after sending a packet at `now_ns`.
    ///
    /// - Normal tick: `next_deadline_ns += interval_ns`.
    /// - Slip policy: if `now_ns > next_deadline_ns + interval_ns`, do NOT fire catch-up
    ///   bursts; reset `next_deadline_ns = now_ns + interval_ns` and record a slipped slot.
    #[inline]
    pub fn advance(&mut self, now_ns: u64) -> AdvanceOutcome {
        let normal_next = self.next_deadline_ns.saturating_add(self.interval_ns);
        if now_ns > normal_next {
            self.next_deadline_ns = now_ns.saturating_add(self.interval_ns);
            self.slipped_slots = self.slipped_slots.saturating_add(1);
            AdvanceOutcome::Slipped
        } else {
            self.next_deadline_ns = normal_next;
            AdvanceOutcome::Normal
        }
    }
}

/// Computes wake overshoot in nanoseconds (`actual_ns - target_ns`, saturated at 0).
#[inline]
pub fn compute_wake_overshoot_ns(actual_ns: u64, target_ns: u64) -> u64 {
    actual_ns.saturating_sub(target_ns)
}

/// Returns `true` if `gap_ns` strictly exceeds `threshold_ns`.
#[inline]
pub fn is_long_gap(gap_ns: u64, threshold_ns: u64) -> bool {
    gap_ns > threshold_ns
}

/// Computes the strict-mode calibration wake-overshoot ceiling (in microseconds) for `interval_us`.
///
/// Uses 75% of `interval_us` (`interval_us - interval_us / 4`), clamped to
/// `[MIN_STRICT_OVERSHOOT_THRESHOLD_US, MAX_STRICT_OVERSHOOT_THRESHOLD_US]` (`[1500, 3000]` us).
/// Panic-free and overflow-free for all `u64` inputs.
#[inline]
#[allow(clippy::manual_clamp)] // Keep MIR free of Ord::clamp panic branch for Charon/Aeneas.
pub fn strict_overshoot_threshold_us(interval_us: u64) -> u64 {
    let three_quarters = interval_us.saturating_sub(interval_us / 4);
    if three_quarters < MIN_STRICT_OVERSHOOT_THRESHOLD_US {
        MIN_STRICT_OVERSHOOT_THRESHOLD_US
    } else if three_quarters > MAX_STRICT_OVERSHOOT_THRESHOLD_US {
        MAX_STRICT_OVERSHOOT_THRESHOLD_US
    } else {
        three_quarters
    }
}

/// Computes the warning-level calibration wake-overshoot threshold (in microseconds) for `interval_us`.
///
/// Uses two-thirds of `strict_overshoot_threshold_us(interval_us)` (`fail - fail / 3`),
/// yielding `[1000, 2000]` us (1250 us at the default 2.5 ms interval, matching macOS auto `spin_lead`).
/// Strictly less than `strict_overshoot_threshold_us(interval_us)` for every `u64` input.
#[inline]
pub fn warn_overshoot_threshold_us(interval_us: u64) -> u64 {
    let fail = strict_overshoot_threshold_us(interval_us);
    fail.saturating_sub(fail / 3)
}

/// Classifies a measured calibration wake overshoot (`overshoot_us`) against warning
/// (`warn_threshold_us`) and strict-fail (`fail_threshold_us`) thresholds.
///
/// When `warn_threshold_us <= fail_threshold_us`, partitions `u64` into three disjoint bands:
/// - `overshoot_us > fail_threshold_us` -> `TimerCoalescingClass::Coalesced`
/// - `warn_threshold_us < overshoot_us <= fail_threshold_us` -> `TimerCoalescingClass::Elevated`
/// - `overshoot_us <= warn_threshold_us` -> `TimerCoalescingClass::Healthy`
#[inline]
pub fn classify_timer_overshoot_us(
    overshoot_us: u64,
    warn_threshold_us: u64,
    fail_threshold_us: u64,
) -> TimerCoalescingClass {
    if overshoot_us > fail_threshold_us {
        TimerCoalescingClass::Coalesced
    } else if overshoot_us > warn_threshold_us {
        TimerCoalescingClass::Elevated
    } else {
        TimerCoalescingClass::Healthy
    }
}

/// Evaluates whether the startup timer/QoS preflight check passes for `--strict` mode.
///
/// Returns `true` if and only if the process/thread is not background-throttled (`!bg_throttled`)
/// and `overshoot_us <= strict_overshoot_threshold_us(interval_us)`.
#[inline]
pub fn timer_preflight_strict_ok(overshoot_us: u64, interval_us: u64, bg_throttled: bool) -> bool {
    if bg_throttled {
        return false;
    }
    let fail_threshold_us = strict_overshoot_threshold_us(interval_us);
    overshoot_us <= fail_threshold_us
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normal_advance_and_slip_policy() {
        let mut sched = PacerScheduleCore::new(0, 2_500_000);
        assert_eq!(sched.advance(100_000), AdvanceOutcome::Normal);
        assert_eq!(sched.next_deadline_ns, 2_500_000);
        assert_eq!(sched.slipped_slots, 0);

        // Simulated 20 ms OS pause
        assert_eq!(sched.advance(20_000_000), AdvanceOutcome::Slipped);
        assert_eq!(sched.next_deadline_ns, 22_500_000);
        assert_eq!(sched.slipped_slots, 1);
    }

    #[test]
    fn overshoot_thresholds_stay_within_bounds_and_order() {
        // Short intervals clamp to [1000, 1500] us
        assert_eq!(strict_overshoot_threshold_us(0), 1_500);
        assert_eq!(warn_overshoot_threshold_us(0), 1_000);
        assert_eq!(strict_overshoot_threshold_us(500), 1_500);
        assert_eq!(warn_overshoot_threshold_us(500), 1_000);
        assert_eq!(strict_overshoot_threshold_us(1_667), 1_500);
        assert_eq!(warn_overshoot_threshold_us(1_667), 1_000);

        // Default 2.5 ms interval: warn = 1250 us (auto spin_lead), fail = 1875 us (75%)
        assert_eq!(strict_overshoot_threshold_us(2_500), 1_875);
        assert_eq!(warn_overshoot_threshold_us(2_500), 1_250);

        // Longer intervals clamp to [2000, 3000] us
        assert_eq!(strict_overshoot_threshold_us(4_000), 3_000);
        assert_eq!(warn_overshoot_threshold_us(4_000), 2_000);
        assert_eq!(strict_overshoot_threshold_us(10_000), 3_000);
        assert_eq!(warn_overshoot_threshold_us(10_000), 2_000);
        assert_eq!(strict_overshoot_threshold_us(u64::MAX), 3_000);
        assert_eq!(warn_overshoot_threshold_us(u64::MAX), 2_000);

        for iv in [
            0,
            200,
            500,
            1_667,
            2_000,
            2_500,
            3_333,
            5_000,
            10_000,
            u64::MAX,
        ] {
            let warn = warn_overshoot_threshold_us(iv);
            let fail = strict_overshoot_threshold_us(iv);
            assert!(fail >= MIN_STRICT_OVERSHOOT_THRESHOLD_US);
            assert!(fail <= MAX_STRICT_OVERSHOOT_THRESHOLD_US);
            assert!(warn < fail);
        }
    }

    #[test]
    fn classify_timer_overshoot_partitions_bands_and_strict_preflight() {
        let warn = warn_overshoot_threshold_us(2_500);
        let fail = strict_overshoot_threshold_us(2_500);
        assert_eq!(warn, 1_250);
        assert_eq!(fail, 1_875);

        // Healthy interactive macOS (~510 us) and Linux (~100 us)
        assert_eq!(
            classify_timer_overshoot_us(0, warn, fail),
            TimerCoalescingClass::Healthy
        );
        assert_eq!(
            classify_timer_overshoot_us(510, warn, fail),
            TimerCoalescingClass::Healthy
        );
        assert_eq!(
            classify_timer_overshoot_us(1_250, warn, fail),
            TimerCoalescingClass::Healthy
        );

        // Elevated band: strictly above warn, up to fail
        assert_eq!(
            classify_timer_overshoot_us(1_251, warn, fail),
            TimerCoalescingClass::Elevated
        );
        assert_eq!(
            classify_timer_overshoot_us(1_875, warn, fail),
            TimerCoalescingClass::Elevated
        );

        // Coalesced band: strictly above fail (e.g. XNU UTILITY ~4000-8000 us)
        assert_eq!(
            classify_timer_overshoot_us(1_876, warn, fail),
            TimerCoalescingClass::Coalesced
        );
        assert_eq!(
            classify_timer_overshoot_us(7_900, warn, fail),
            TimerCoalescingClass::Coalesced
        );

        // Strict preflight gate
        assert!(timer_preflight_strict_ok(510, 2_500, false));
        assert!(timer_preflight_strict_ok(1_875, 2_500, false));
        assert!(!timer_preflight_strict_ok(1_876, 2_500, false));
        assert!(!timer_preflight_strict_ok(7_900, 2_500, false));
        // Background throttling always fails strict preflight regardless of overshoot
        assert!(!timer_preflight_strict_ok(0, 2_500, true));
        assert!(!timer_preflight_strict_ok(100, 10_000, true));
    }
}
