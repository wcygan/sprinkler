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

/// Default stale-stream freshness deadline (15 seconds).
pub const DEFAULT_STALE_TIMEOUT_SECS: u64 = 15;

/// Default stale-stream freshness deadline in nanoseconds (15 seconds).
pub const DEFAULT_STALE_TIMEOUT_NS: u64 = 15_000_000_000;

/// Liveness status of the passive Ladder live stream.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum StreamHealth {
    /// Stream has advancing timestamped source markers within the freshness deadline.
    Active,
    /// Stream stopped delivering advancing source markers or exceeded its freshness deadline.
    Stalled,
}

/// Classification of a due periodic heartbeat tick.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum PeriodicHeartbeatKind {
    /// Source markers advanced since the last heartbeat and remain within the freshness deadline.
    Periodic,
    /// No advancing source markers arrived since the last heartbeat, or freshness deadline elapsed.
    Stalled,
}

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

/// Computes monotonic idle duration (`now_mono_ns - last_activity_mono_ns`),
/// saturating at `0` when `now_mono_ns <= last_activity_mono_ns`.
#[inline]
pub fn stream_idle_ns(last_activity_mono_ns: u64, now_mono_ns: u64) -> u64 {
    now_mono_ns.saturating_sub(last_activity_mono_ns)
}

/// Monotonic connection-generation and stream-coverage state for the passive Ladder watcher.
///
/// Tracks connection generation (`conn_gen`), cumulative line/hold/bookmark/heartbeat counts,
/// advancing source-marker counts, monotonic activity anchors, the high-water Ladder event
/// timestamp (`last_event_unix_ns`), and heartbeat snapshots so downstream analysis can prove
/// active stream coverage and explicitly flag silent or non-advancing streams.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct WatcherCoverageCore {
    pub conn_gen: u64,
    pub lines_read: u64,
    pub holds_seen: u64,
    pub bookmarks_written: u64,
    pub heartbeats_written: u64,
    pub stale_heartbeats_written: u64,
    pub source_advances: u64,
    pub last_event_unix_ns: u64,
    pub connected_mono_ns: u64,
    pub last_line_mono_ns: u64,
    pub has_line: bool,
    pub last_source_advance_mono_ns: u64,
    pub has_source_advance: bool,
    pub last_hb_mono_ns: u64,
    pub has_heartbeat: bool,
    pub lines_at_last_hb: u64,
    pub source_advances_at_last_hb: u64,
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
            stale_heartbeats_written: 0,
            source_advances: 0,
            last_event_unix_ns: 0,
            connected_mono_ns: 0,
            last_line_mono_ns: 0,
            has_line: false,
            last_source_advance_mono_ns: 0,
            has_source_advance: false,
            last_hb_mono_ns: 0,
            has_heartbeat: false,
            lines_at_last_hb: 0,
            source_advances_at_last_hb: 0,
        }
    }

    /// Advances the monotonic connection generation upon establishing a live HTTP stream.
    #[inline]
    pub fn on_connect(&mut self, now_mono_ns: u64) -> u64 {
        self.conn_gen = self.conn_gen.saturating_add(1);
        self.connected_mono_ns = now_mono_ns;
        self.conn_gen
    }

    /// Records a line read from the Ladder live stream at monotonic time `now_mono_ns`.
    #[inline]
    pub fn on_line(&mut self, now_mono_ns: u64) {
        self.lines_read = self.lines_read.saturating_add(1);
        self.last_line_mono_ns = now_mono_ns;
        self.has_line = true;
    }

    /// Updates the high-water Ladder stream event timestamp if `event_unix_ns` is strictly newer.
    ///
    /// Returns `true` iff `event_unix_ns` advanced `last_event_unix_ns`.
    #[inline]
    pub fn observe_event_time(&mut self, event_unix_ns: u64, now_mono_ns: u64) -> bool {
        if event_unix_ns > self.last_event_unix_ns {
            self.last_event_unix_ns = event_unix_ns;
            self.last_source_advance_mono_ns = now_mono_ns;
            self.has_source_advance = true;
            self.source_advances = self.source_advances.saturating_add(1);
            true
        } else {
            false
        }
    }

    /// Records a hold event matching the configured direction filter and updates the
    /// high-water event timestamp and advancing source-marker state if strictly newer.
    #[inline]
    pub fn on_hold(&mut self, event_unix_ns: u64, now_mono_ns: u64) {
        self.holds_seen = self.holds_seen.saturating_add(1);
        if event_unix_ns > self.last_event_unix_ns {
            self.last_event_unix_ns = event_unix_ns;
            self.last_source_advance_mono_ns = now_mono_ns;
            self.has_source_advance = true;
            self.source_advances = self.source_advances.saturating_add(1);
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

    /// Returns lines read since the previous emitted heartbeat.
    #[inline]
    pub fn lines_since_last_hb(&self) -> u64 {
        self.lines_read.saturating_sub(self.lines_at_last_hb)
    }

    /// Returns strictly advancing timestamped source markers seen since the previous heartbeat.
    #[inline]
    pub fn source_advances_since_last_hb(&self) -> u64 {
        self.source_advances
            .saturating_sub(self.source_advances_at_last_hb)
    }

    /// Returns monotonic nanoseconds elapsed since the latest advancing source marker
    /// on the current connection (or since `connected_mono_ns` if none has arrived yet).
    #[inline]
    pub fn source_idle_ns(&self, now_mono_ns: u64) -> u64 {
        let anchor = if self.has_source_advance
            && self.last_source_advance_mono_ns >= self.connected_mono_ns
        {
            self.last_source_advance_mono_ns
        } else {
            self.connected_mono_ns
        };
        stream_idle_ns(anchor, now_mono_ns)
    }

    /// Returns monotonic nanoseconds elapsed since the latest line read on the current
    /// connection (or since `connected_mono_ns` if none has arrived yet).
    #[inline]
    pub fn line_idle_ns(&self, now_mono_ns: u64) -> u64 {
        let anchor = if self.has_line && self.last_line_mono_ns >= self.connected_mono_ns {
            self.last_line_mono_ns
        } else {
            self.connected_mono_ns
        };
        stream_idle_ns(anchor, now_mono_ns)
    }

    /// Classifies overall stream health at monotonic time `now_mono_ns` against
    /// `freshness_deadline_ns`.
    #[inline]
    pub fn classify_stream_health(
        &self,
        now_mono_ns: u64,
        freshness_deadline_ns: u64,
    ) -> StreamHealth {
        if freshness_deadline_ns > 0 && self.source_idle_ns(now_mono_ns) >= freshness_deadline_ns {
            return StreamHealth::Stalled;
        }
        if !self.has_source_advance
            && self.has_heartbeat
            && self.source_advances == self.source_advances_at_last_hb
        {
            return StreamHealth::Stalled;
        }
        StreamHealth::Active
    }

    /// Classifies a due periodic heartbeat tick at monotonic time `now_mono_ns` against
    /// `freshness_deadline_ns`.
    ///
    /// Returns `PeriodicHeartbeatKind::Stalled` whenever:
    /// 1. zero advancing source markers arrived since the last heartbeat
    ///    (`source_advances <= source_advances_at_last_hb`), OR
    /// 2. `freshness_deadline_ns > 0` and the latest advancing source marker exceeded
    ///    `freshness_deadline_ns` (`source_idle_ns(now_mono_ns) >= freshness_deadline_ns`).
    #[inline]
    pub fn classify_periodic_heartbeat(
        &self,
        now_mono_ns: u64,
        freshness_deadline_ns: u64,
    ) -> PeriodicHeartbeatKind {
        if self.source_advances <= self.source_advances_at_last_hb {
            return PeriodicHeartbeatKind::Stalled;
        }
        if freshness_deadline_ns > 0 && self.source_idle_ns(now_mono_ns) >= freshness_deadline_ns {
            return PeriodicHeartbeatKind::Stalled;
        }
        PeriodicHeartbeatKind::Periodic
    }

    /// Records a persisted heartbeat record emitted at monotonic time `now_mono_ns`.
    #[inline]
    pub fn on_heartbeat(&mut self, now_mono_ns: u64, is_stalled: bool) {
        self.heartbeats_written = self.heartbeats_written.saturating_add(1);
        if is_stalled {
            self.stale_heartbeats_written = self.stale_heartbeats_written.saturating_add(1);
        }
        self.last_hb_mono_ns = now_mono_ns;
        self.has_heartbeat = true;
        self.lines_at_last_hb = self.lines_read;
        self.source_advances_at_last_hb = self.source_advances;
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
        assert_eq!(cov.stale_heartbeats_written, 0);
        assert_eq!(cov.source_advances, 0);
        assert!(!cov.has_heartbeat);
        assert!(!cov.has_line);
        assert!(!cov.has_source_advance);

        // Before first heartbeat, heartbeat_due is true iff interval > 0
        assert!(!cov.heartbeat_due(0, 0));
        assert!(cov.heartbeat_due(0, 1_000_000_000));

        // Connect increments conn_gen monotonically and sets connected_mono_ns
        assert_eq!(cov.on_connect(100), 1);
        assert_eq!(cov.connected_mono_ns, 100);
        cov.on_heartbeat(100, false);
        assert_eq!(cov.heartbeats_written, 1);
        assert_eq!(cov.stale_heartbeats_written, 0);
        assert!(cov.has_heartbeat);
        assert!(!cov.heartbeat_due(100 + 999_999_999, 1_000_000_000));
        assert!(cov.heartbeat_due(100 + 1_000_000_000, 1_000_000_000));

        // High-water event time never moves backward on out-of-order replays
        cov.on_line(200);
        assert!(cov.observe_event_time(1_795_215_712_000_000_000, 200));
        // Duplicate/older timestamp returns false and does not increment source_advances
        assert!(!cov.observe_event_time(1_795_215_712_000_000_000, 250));
        cov.on_hold(1_795_215_707_250_000_000, 260);
        assert_eq!(cov.lines_read, 1);
        assert_eq!(cov.holds_seen, 1);
        assert_eq!(cov.source_advances, 1);
        assert_eq!(cov.last_event_unix_ns, 1_795_215_712_000_000_000);
        assert_eq!(cov.last_source_advance_mono_ns, 200);

        cov.on_hold(1_795_215_720_000_000_000, 300);
        cov.on_bookmark();
        assert_eq!(cov.holds_seen, 2);
        assert_eq!(cov.bookmarks_written, 1);
        assert_eq!(cov.source_advances, 2);
        assert_eq!(cov.last_event_unix_ns, 1_795_215_720_000_000_000);
        assert_eq!(cov.last_source_advance_mono_ns, 300);

        // Reconnect increments conn_gen again and resets connection idle anchor
        assert_eq!(cov.on_connect(500), 2);
        assert_eq!(cov.conn_gen, 2);
        assert_eq!(cov.connected_mono_ns, 500);
        assert_eq!(cov.source_idle_ns(550), 50);
        assert_eq!(cov.line_idle_ns(550), 50);
    }

    #[test]
    fn stream_idle_and_stale_vs_active_periodic_classification() {
        assert_eq!(stream_idle_ns(100, 250), 150);
        assert_eq!(stream_idle_ns(250, 100), 0);

        let deadline = 150_000_000u64; // 150 ms
        let mut cov = WatcherCoverageCore::new();

        // Connect at t=0, emit connect heartbeat
        assert_eq!(cov.on_connect(0), 1);
        cov.on_heartbeat(0, false);

        // Before any advancing source marker arrives, periodic heartbeat is Stalled
        assert_eq!(
            cov.classify_periodic_heartbeat(50_000_000, deadline),
            PeriodicHeartbeatKind::Stalled
        );
        assert_eq!(
            cov.classify_stream_health(50_000_000, deadline),
            StreamHealth::Stalled
        );

        // Two valid advancing markers arrive at t=10ms, 20ms
        cov.on_line(10_000_000);
        assert!(cov.observe_event_time(1_796_756_401_000_000_000, 10_000_000));
        cov.on_line(20_000_000);
        assert!(cov.observe_event_time(1_796_756_402_000_000_000, 20_000_000));
        assert_eq!(cov.lines_since_last_hb(), 2);
        assert_eq!(cov.source_advances_since_last_hb(), 2);

        // At t=100ms: source advanced since last heartbeat & idle (80ms) < deadline (150ms) -> Periodic
        assert_eq!(cov.source_idle_ns(100_000_000), 80_000_000);
        assert_eq!(
            cov.classify_periodic_heartbeat(100_000_000, deadline),
            PeriodicHeartbeatKind::Periodic
        );
        assert_eq!(
            cov.classify_stream_health(100_000_000, deadline),
            StreamHealth::Active
        );
        cov.on_heartbeat(100_000_000, false);
        assert_eq!(cov.lines_since_last_hb(), 0);
        assert_eq!(cov.source_advances_since_last_hb(), 0);

        // Socket goes silent -> at t=200ms: zero source advances since last hb & idle (180ms) >= 150ms -> Stalled
        assert_eq!(
            cov.classify_periodic_heartbeat(200_000_000, deadline),
            PeriodicHeartbeatKind::Stalled
        );
        assert_eq!(
            cov.classify_stream_health(200_000_000, deadline),
            StreamHealth::Stalled
        );
        cov.on_heartbeat(200_000_000, true);
        assert_eq!(cov.heartbeats_written, 3);
        assert_eq!(cov.stale_heartbeats_written, 1);
    }

    #[test]
    fn dot_only_keepalive_lines_without_source_advance_are_stalled() {
        let deadline = DEFAULT_STALE_TIMEOUT_NS; // 15s
        let mut cov = WatcherCoverageCore::new();

        cov.on_connect(0);
        cov.on_heartbeat(0, false);

        // Initial advancing marker at t=10ms, then periodic heartbeat at t=100ms
        cov.on_line(10_000_000);
        assert!(cov.observe_event_time(1_796_756_401_000_000_000, 10_000_000));
        assert_eq!(
            cov.classify_periodic_heartbeat(100_000_000, deadline),
            PeriodicHeartbeatKind::Periodic
        );
        cov.on_heartbeat(100_000_000, false);

        // Next interval receives only '.' keepalives (lines advance, source does NOT)
        cov.on_line(130_000_000);
        cov.on_line(160_000_000);
        cov.on_line(190_000_000);
        assert_eq!(cov.lines_since_last_hb(), 3);
        assert_eq!(cov.source_advances_since_last_hb(), 0);
        assert_eq!(cov.line_idle_ns(200_000_000), 10_000_000);
        assert_eq!(cov.source_idle_ns(200_000_000), 190_000_000);

        // Even though source_idle (190ms) < deadline (15s) and lines arrived, zero source advances => Stalled!
        assert_eq!(
            cov.classify_periodic_heartbeat(200_000_000, deadline),
            PeriodicHeartbeatKind::Stalled
        );
        cov.on_heartbeat(200_000_000, true);
        assert_eq!(cov.stale_heartbeats_written, 1);
    }

    #[test]
    fn freshness_deadline_exceeded_marks_stalled_even_after_earlier_advance_and_recovers() {
        let deadline = 15_000_000_000u64; // 15s
        let mut cov = WatcherCoverageCore::new();

        cov.on_connect(0);
        cov.on_heartbeat(0, false);

        // Source advances early in a 60s window (at t=1s), then goes silent for 59s
        cov.on_line(1_000_000_000);
        assert!(cov.observe_event_time(1_796_756_401_000_000_000, 1_000_000_000));
        assert_eq!(cov.source_advances_since_last_hb(), 1);

        // At t=16s (exactly 15s idle == deadline): freshness deadline tripped -> Stalled!
        assert_eq!(cov.source_idle_ns(16_000_000_000), deadline);
        assert_eq!(
            cov.classify_periodic_heartbeat(16_000_000_000, deadline),
            PeriodicHeartbeatKind::Stalled
        );
        assert_eq!(
            cov.classify_stream_health(16_000_000_000, deadline),
            StreamHealth::Stalled
        );

        // At t=60s: still Stalled despite source_advances_since_last_hb == 1
        assert_eq!(
            cov.classify_periodic_heartbeat(60_000_000_000, deadline),
            PeriodicHeartbeatKind::Stalled
        );
        cov.on_heartbeat(60_000_000_000, true);
        assert_eq!(cov.stale_heartbeats_written, 1);

        // Duplicate / non-advancing timestamp at t=119s does NOT recover the stream
        cov.on_line(119_000_000_000);
        assert!(!cov.observe_event_time(1_796_756_401_000_000_000, 119_000_000_000));
        assert_eq!(
            cov.classify_periodic_heartbeat(120_000_000_000, deadline),
            PeriodicHeartbeatKind::Stalled
        );
        cov.on_heartbeat(120_000_000_000, true);
        assert_eq!(cov.stale_heartbeats_written, 2);

        // Fresh advancing marker arrives at t=175s -> recovers to Active/Periodic at t=180s (idle=5s < 15s)
        cov.on_line(175_000_000_000);
        assert!(cov.observe_event_time(1_796_756_575_000_000_000, 175_000_000_000));
        assert_eq!(cov.source_advances_since_last_hb(), 1);
        assert_eq!(cov.source_idle_ns(180_000_000_000), 5_000_000_000);
        assert_eq!(
            cov.classify_periodic_heartbeat(180_000_000_000, deadline),
            PeriodicHeartbeatKind::Periodic
        );
        assert_eq!(
            cov.classify_stream_health(180_000_000_000, deadline),
            StreamHealth::Active
        );
        cov.on_heartbeat(180_000_000_000, false);
        assert_eq!(cov.stale_heartbeats_written, 2);
        assert_eq!(cov.heartbeats_written, 4);
    }
}
