//! Pure `#![no_std]` bimodal hold classification, passive-watcher cooldown deduplication,
//! and integer-safe `-1.000 ms/ms` sawtooth buffering verification.
//!
//! Kept free of closures, iterators, floating point, and heap allocations so Charon + Aeneas
//! extracts it cleanly to Lean 4 with zero external axioms.

/// Default lower boundary of the bimodal void (250 ms in microseconds).
pub const DEFAULT_VOID_LOW_US: u64 = 250_000;

/// Default Type B silent-freeze threshold (800 ms in microseconds).
pub const DEFAULT_TYPE_B_THRESHOLD_US: u64 = 800_000;

/// Bimodal hold classification across the three delay bands.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum HoldClass {
    /// Frequent diurnal contention/grant stalls below `void_low_us` (e.g. `< 250 ms`).
    TypeA,
    /// Sparse transition / void band (`void_low_us <= peak_us < type_b_threshold_us`).
    BimodalVoid,
    /// Discrete silent freeze (`peak_us >= type_b_threshold_us`, e.g. `>= 800 ms`).
    TypeB,
}

/// Classifies a hold peak delay (in microseconds) into `TypeA`, `BimodalVoid`, or `TypeB`.
///
/// Band partitioning when `void_low_us <= type_b_threshold_us`:
/// - `peak_us < void_low_us` -> `HoldClass::TypeA`
/// - `void_low_us <= peak_us < type_b_threshold_us` -> `HoldClass::BimodalVoid`
/// - `peak_us >= type_b_threshold_us` -> `HoldClass::TypeB`
#[inline]
pub fn classify_hold_us(peak_us: u64, type_b_threshold_us: u64, void_low_us: u64) -> HoldClass {
    if peak_us >= type_b_threshold_us {
        HoldClass::TypeB
    } else if peak_us >= void_low_us {
        HoldClass::BimodalVoid
    } else {
        HoldClass::TypeA
    }
}

/// Passive watcher deduplication and cooldown filter.
///
/// Returns `true` if and only if:
/// - `peak_us >= threshold_us`, AND
/// - either no prior bookmark exists (`last_bookmark_unix_ns == 0`), OR
///   `event_unix_ns >= last_bookmark_unix_ns` and
///   `event_unix_ns - last_bookmark_unix_ns >= cooldown_ns`.
#[inline]
pub fn should_bookmark(
    event_unix_ns: u64,
    last_bookmark_unix_ns: u64,
    cooldown_ns: u64,
    peak_us: u64,
    threshold_us: u64,
) -> bool {
    if peak_us < threshold_us {
        return false;
    }
    if last_bookmark_unix_ns == 0 {
        return true;
    }
    if event_unix_ns < last_bookmark_unix_ns {
        return false;
    }
    (event_unix_ns - last_bookmark_unix_ns) >= cooldown_ns
}

/// Checks whether two held packets `(send_a_us, delay_a_us)` and `(send_b_us, delay_b_us)`
/// are consistent with a `-1.000 ms/ms` linear sawtooth draining inside `max_drain_window_us`.
///
/// Because a hold-and-release buffer releases all queued packets around a common drain instant
/// `R = send_us + delay_us`, linear decay with slope `-1.000` is equivalent to
/// `|(send_a_us + delay_a_us) - (send_b_us + delay_b_us)| <= max_drain_window_us`.
#[inline]
pub fn verify_sawtooth_pair_us(
    send_a_us: u64,
    delay_a_us: u64,
    send_b_us: u64,
    delay_b_us: u64,
    max_drain_window_us: u64,
) -> bool {
    let ra = send_a_us.saturating_add(delay_a_us);
    let rb = send_b_us.saturating_add(delay_b_us);
    let diff = if ra >= rb { ra - rb } else { rb - ra };
    diff <= max_drain_window_us
}

/// Streaming integer-safe verifier for a `-1.000 ms/ms` zero-loss sawtooth buffering event.
///
/// For each held probe observed with `(send_us, delay_us)`, tracks the implied release instant
/// `release_us = send_us + delay_us` across the event, along with sample count, peak delay,
/// and packet loss count.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct SawtoothVerifierCore {
    pub sample_count: u64,
    pub lost_count: u64,
    pub first_send_us: u64,
    pub last_send_us: u64,
    pub min_release_us: u64,
    pub max_release_us: u64,
    pub peak_delay_us: u64,
}

impl SawtoothVerifierCore {
    #[inline]
    pub fn new() -> Self {
        Self {
            sample_count: 0,
            lost_count: 0,
            first_send_us: 0,
            last_send_us: 0,
            min_release_us: 0,
            max_release_us: 0,
            peak_delay_us: 0,
        }
    }

    /// Observes a received held probe with send timestamp `send_us` and excess delay `delay_us`.
    #[inline]
    pub fn observe(&mut self, send_us: u64, delay_us: u64) {
        let release_us = send_us.saturating_add(delay_us);
        if self.sample_count == 0 {
            self.first_send_us = send_us;
            self.last_send_us = send_us;
            self.min_release_us = release_us;
            self.max_release_us = release_us;
            self.peak_delay_us = delay_us;
            self.sample_count = 1;
        } else {
            if send_us < self.first_send_us {
                self.first_send_us = send_us;
            }
            if send_us > self.last_send_us {
                self.last_send_us = send_us;
            }
            if release_us < self.min_release_us {
                self.min_release_us = release_us;
            }
            if release_us > self.max_release_us {
                self.max_release_us = release_us;
            }
            if delay_us > self.peak_delay_us {
                self.peak_delay_us = delay_us;
            }
            self.sample_count = self.sample_count.saturating_add(1);
        }
    }

    /// Records a missing/lost probe during the hold window.
    #[inline]
    pub fn observe_loss(&mut self) {
        self.lost_count = self.lost_count.saturating_add(1);
    }

    /// Returns the observed release/drain window width in microseconds
    /// (`max_release_us - min_release_us`), or `0` when no samples have been observed.
    #[inline]
    pub fn drain_window_us(&self) -> u64 {
        if self.sample_count == 0 {
            0
        } else {
            self.max_release_us.saturating_sub(self.min_release_us)
        }
    }

    /// Returns `true` if the observed probes form a zero-loss sawtooth draining within
    /// `max_drain_window_us` and containing at least `min_samples` probes.
    #[inline]
    pub fn is_zero_loss_sawtooth(&self, min_samples: u64, max_drain_window_us: u64) -> bool {
        self.sample_count >= min_samples
            && self.lost_count == 0
            && self.drain_window_us() <= max_drain_window_us
    }
}

#[cfg(not(aeneas))]
impl Default for SawtoothVerifierCore {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classify_hold_bands() {
        assert_eq!(
            classify_hold_us(0, DEFAULT_TYPE_B_THRESHOLD_US, DEFAULT_VOID_LOW_US),
            HoldClass::TypeA
        );
        assert_eq!(
            classify_hold_us(55_000, DEFAULT_TYPE_B_THRESHOLD_US, DEFAULT_VOID_LOW_US),
            HoldClass::TypeA
        );
        assert_eq!(
            classify_hold_us(249_999, DEFAULT_TYPE_B_THRESHOLD_US, DEFAULT_VOID_LOW_US),
            HoldClass::TypeA
        );
        assert_eq!(
            classify_hold_us(250_000, DEFAULT_TYPE_B_THRESHOLD_US, DEFAULT_VOID_LOW_US),
            HoldClass::BimodalVoid
        );
        assert_eq!(
            classify_hold_us(799_999, DEFAULT_TYPE_B_THRESHOLD_US, DEFAULT_VOID_LOW_US),
            HoldClass::BimodalVoid
        );
        assert_eq!(
            classify_hold_us(800_000, DEFAULT_TYPE_B_THRESHOLD_US, DEFAULT_VOID_LOW_US),
            HoldClass::TypeB
        );
        assert_eq!(
            classify_hold_us(834_511, DEFAULT_TYPE_B_THRESHOLD_US, DEFAULT_VOID_LOW_US),
            HoldClass::TypeB
        );
    }

    #[test]
    fn should_bookmark_cooldown_and_threshold() {
        let cooldown = 10_000_000_000; // 10s
        let threshold = 250_000; // 250ms

        // Below threshold never bookmarks
        assert!(!should_bookmark(
            1_000_000_000,
            0,
            cooldown,
            55_000,
            threshold
        ));

        // First qualifying event bookmarks
        assert!(should_bookmark(
            1_000_000_000,
            0,
            cooldown,
            834_511,
            threshold
        ));

        // Duplicate within cooldown is suppressed
        assert!(!should_bookmark(
            1_000_000_000 + 5_000_000_000,
            1_000_000_000,
            cooldown,
            834_511,
            threshold
        ));
        assert!(!should_bookmark(
            1_000_000_000 + cooldown - 1,
            1_000_000_000,
            cooldown,
            834_511,
            threshold
        ));

        // Backward timestamp is suppressed
        assert!(!should_bookmark(
            900_000_000,
            1_000_000_000,
            cooldown,
            834_511,
            threshold
        ));

        // Exactly at cooldown boundary is accepted
        assert!(should_bookmark(
            1_000_000_000 + cooldown,
            1_000_000_000,
            cooldown,
            834_511,
            threshold
        ));
    }

    #[test]
    fn sawtooth_verifier_tracks_linear_decay_and_loss() {
        let mut v = SawtoothVerifierCore::new();
        assert_eq!(v.drain_window_us(), 0);
        assert!(!v.is_zero_loss_sawtooth(3, 5_000));

        // Event #7 style -1.000 ms/ms sawtooth draining within ~2 ms
        v.observe(0, 834_511);
        v.observe(20_000, 814_510);
        v.observe(40_000, 794_510);
        v.observe(819_996, 16_481);

        assert_eq!(v.sample_count, 4);
        assert_eq!(v.peak_delay_us, 834_511);
        assert_eq!(v.drain_window_us(), 1_967);
        assert!(v.is_zero_loss_sawtooth(3, 5_000));
        assert!(verify_sawtooth_pair_us(0, 834_511, 819_996, 16_481, 5_000));

        // Adding a lost packet disqualifies zero-loss sawtooth
        v.observe_loss();
        assert!(!v.is_zero_loss_sawtooth(3, 5_000));
    }
}
