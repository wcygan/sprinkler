//! Pure nanosecond pacing schedule implementing the no-catch-up-burst slip policy.

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum AdvanceOutcome {
    Normal,
    Slipped,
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
}
