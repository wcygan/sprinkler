//! Pure `#![no_std]` bimodal hold classification, passive-watcher cooldown deduplication,
//! heartbeat/coverage scheduling, observation-lag math, and integer-safe `-1.000 ms/ms`
//! sawtooth buffering verification.
//!
//! Kept free of closures, iterators, floating point, and heap allocations so Charon + Aeneas
//! extracts it cleanly to Lean 4 with zero external axioms.

/// Default lower boundary of the bimodal void (250 ms in microseconds).
pub const DEFAULT_VOID_LOW_US: u64 = 250_000;

/// Default Type B silent-freeze threshold (800 ms in microseconds).
pub const DEFAULT_TYPE_B_THRESHOLD_US: u64 = 800_000;

/// Default periodic stream-progress heartbeat interval (60 seconds).
pub const DEFAULT_HEARTBEAT_INTERVAL_SECS: u64 = 60;

/// Default periodic stream-progress heartbeat interval in nanoseconds (60 seconds).
pub const DEFAULT_HEARTBEAT_INTERVAL_NS: u64 = 60_000_000_000;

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

/// Periodic stream-progress heartbeat scheduling predicate.
///
/// Returns `true` if and only if:
/// - `interval_ns > 0` (periodic heartbeats enabled), AND
/// - `now_ns >= last_hb_ns` (non-decreasing clock), AND
/// - `now_ns - last_hb_ns >= interval_ns`.
#[inline]
pub fn should_emit_heartbeat(last_hb_ns: u64, now_ns: u64, interval_ns: u64) -> bool {
    if interval_ns == 0 {
        return false;
    }
    if now_ns < last_hb_ns {
        return false;
    }
    (now_ns - last_hb_ns) >= interval_ns
}

/// Computes observation lag in nanoseconds (`observed_unix_ns - event_unix_ns`),
/// saturating at `0` when `observed_unix_ns <= event_unix_ns`.
#[inline]
pub fn compute_observation_lag_ns(event_unix_ns: u64, observed_unix_ns: u64) -> u64 {
    observed_unix_ns.saturating_sub(event_unix_ns)
}

/// Computes observation lag in whole milliseconds
/// (`(observed_unix_ns - event_unix_ns) / 1_000_000`),
/// saturating at `0` when `observed_unix_ns <= event_unix_ns`.
#[inline]
pub fn compute_observation_lag_ms(event_unix_ns: u64, observed_unix_ns: u64) -> u64 {
    observed_unix_ns.saturating_sub(event_unix_ns) / 1_000_000
}

/// Monotonic connection-generation and stream-coverage state for the passive Ladder watcher.
///
/// Tracks connection generation (`conn_gen`), cumulative line/hold/bookmark/heartbeat counts,
/// the high-water Ladder event timestamp (`last_event_unix_ns`), and the monotonic timestamp
/// of the most recent heartbeat (`last_hb_mono_ns`) so downstream analysis can prove continuous
/// stream coverage even when zero Type B bookmarks fire.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct WatcherCoverageCore {
    pub conn_gen: u64,
    pub lines_read: u64,
    pub holds_seen: u64,
    pub bookmarks_written: u64,
    pub heartbeats_written: u64,
    pub last_event_unix_ns: u64,
    pub last_hb_mono_ns: u64,
    pub has_heartbeat: bool,
}

impl WatcherCoverageCore {
    #[inline]
    pub fn new() -> Self {
        Self {
            conn_gen: 0,
            lines_read: 0,
            holds_seen: 0,
            bookmarks_written: 0,
            heartbeats_written: 0,
            last_event_unix_ns: 0,
            last_hb_mono_ns: 0,
            has_heartbeat: false,
        }
    }

    /// Advances the monotonic connection generation upon establishing a live HTTP stream.
    #[inline]
    pub fn on_connect(&mut self) -> u64 {
        self.conn_gen = self.conn_gen.saturating_add(1);
        self.conn_gen
    }

    /// Records a line read from the Ladder live stream.
    #[inline]
    pub fn on_line(&mut self) {
        self.lines_read = self.lines_read.saturating_add(1);
    }

    /// Updates the high-water Ladder stream event timestamp if `event_unix_ns` is newer.
    #[inline]
    pub fn observe_event_time(&mut self, event_unix_ns: u64) {
        if event_unix_ns > self.last_event_unix_ns {
            self.last_event_unix_ns = event_unix_ns;
        }
    }

    /// Records a hold event matching the configured direction filter and updates the
    /// high-water event timestamp.
    #[inline]
    pub fn on_hold(&mut self, event_unix_ns: u64) {
        self.holds_seen = self.holds_seen.saturating_add(1);
        if event_unix_ns > self.last_event_unix_ns {
            self.last_event_unix_ns = event_unix_ns;
        }
    }

    /// Records a persisted bookmark record.
    #[inline]
    pub fn on_bookmark(&mut self) {
        self.bookmarks_written = self.bookmarks_written.saturating_add(1);
    }

    /// Returns `true` when a periodic heartbeat is due at monotonic time `now_mono_ns`.
    #[inline]
    pub fn heartbeat_due(&self, now_mono_ns: u64, interval_ns: u64) -> bool {
        if interval_ns == 0 {
            return false;
        }
        if !self.has_heartbeat {
            return true;
        }
        should_emit_heartbeat(self.last_hb_mono_ns, now_mono_ns, interval_ns)
    }

    /// Records a persisted heartbeat record emitted at monotonic time `now_mono_ns`.
    #[inline]
    pub fn on_heartbeat(&mut self, now_mono_ns: u64) {
        self.heartbeats_written = self.heartbeats_written.saturating_add(1);
        self.last_hb_mono_ns = now_mono_ns;
        self.has_heartbeat = true;
    }
}

#[cfg(not(aeneas))]
impl Default for WatcherCoverageCore {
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

    #[test]
    fn heartbeat_scheduling_bounds_and_disable() {
        let interval = DEFAULT_HEARTBEAT_INTERVAL_NS;

        // interval == 0 disables periodic heartbeats completely
        assert!(!should_emit_heartbeat(0, 0, 0));
        assert!(!should_emit_heartbeat(0, 1_000_000_000_000, 0));

        // Before interval elapses -> false
        assert!(!should_emit_heartbeat(0, 0, interval));
        assert!(!should_emit_heartbeat(
            1_000,
            1_000 + interval - 1,
            interval
        ));

        // Backward clock -> false (panic-free)
        assert!(!should_emit_heartbeat(10_000_000_000, 5_000_000_000, 1_000));

        // Exact boundary and after boundary -> true
        assert!(should_emit_heartbeat(1_000, 1_000 + interval, interval));
        assert!(should_emit_heartbeat(
            1_000,
            1_000 + interval + 5_000,
            interval
        ));

        // Overflow-safe near u64::MAX
        assert!(!should_emit_heartbeat(u64::MAX - 10, u64::MAX, 20));
        assert!(should_emit_heartbeat(u64::MAX - 10, u64::MAX, 10));
    }

    #[test]
    fn observation_lag_saturates_and_scales_cleanly() {
        let ev = 1_795_215_707_250_000_000u64;
        let obs = ev + 7_243_999_999u64;

        assert_eq!(compute_observation_lag_ns(ev, obs), 7_243_999_999);
        assert_eq!(compute_observation_lag_ms(ev, obs), 7_243);

        // Zero lag when equal
        assert_eq!(compute_observation_lag_ns(ev, ev), 0);
        assert_eq!(compute_observation_lag_ms(ev, ev), 0);

        // Saturates at 0 when observed clock precedes event timestamp
        assert_eq!(compute_observation_lag_ns(obs, ev), 0);
        assert_eq!(compute_observation_lag_ms(obs, ev), 0);

        // Extreme boundary values stay overflow-free
        assert_eq!(compute_observation_lag_ns(0, u64::MAX), u64::MAX);
        assert_eq!(
            compute_observation_lag_ms(0, u64::MAX),
            u64::MAX / 1_000_000
        );
    }

    #[test]
    fn watcher_coverage_core_tracks_monotonic_state() {
        let mut cov = WatcherCoverageCore::new();
        assert_eq!(cov.conn_gen, 0);
        assert_eq!(cov.last_event_unix_ns, 0);
        assert!(!cov.has_heartbeat);

        // Before first heartbeat, heartbeat_due is true iff interval > 0
        assert!(!cov.heartbeat_due(0, 0));
        assert!(cov.heartbeat_due(0, 1_000_000_000));

        // Connect increments conn_gen monotonically
        assert_eq!(cov.on_connect(), 1);
        cov.on_heartbeat(100);
        assert_eq!(cov.heartbeats_written, 1);
        assert!(cov.has_heartbeat);
        assert!(!cov.heartbeat_due(100 + 999_999_999, 1_000_000_000));
        assert!(cov.heartbeat_due(100 + 1_000_000_000, 1_000_000_000));

        // High-water event time never moves backward on out-of-order replays
        cov.on_line();
        cov.observe_event_time(1_795_215_712_000_000_000);
        cov.on_hold(1_795_215_707_250_000_000);
        assert_eq!(cov.lines_read, 1);
        assert_eq!(cov.holds_seen, 1);
        assert_eq!(cov.last_event_unix_ns, 1_795_215_712_000_000_000);

        cov.on_hold(1_795_215_720_000_000_000);
        cov.on_bookmark();
        assert_eq!(cov.holds_seen, 2);
        assert_eq!(cov.bookmarks_written, 1);
        assert_eq!(cov.last_event_unix_ns, 1_795_215_720_000_000_000);

        // Reconnect increments conn_gen again
        assert_eq!(cov.on_connect(), 2);
        assert_eq!(cov.conn_gen, 2);
    }
}
