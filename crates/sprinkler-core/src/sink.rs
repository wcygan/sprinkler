//! Pure, zero-allocation Sans-I/O sink state machine:
//! - Sequence tracking (`received`, `missing`, `out_of_order`, `invalid_magic`, `highest_seq`)
//! - Fixed-capacity `MissingWindow` (`[u64; 1024]`, O(1) bounded memory, no `HashSet`)
//! - Fixed-capacity `ClosingMissingLedger` (`[u64; 256]`) for cross-boundary missing-seq recovery
//! - Fixed-capacity `RetiredSessions` ring buffer (`[u64; 16]`) for v2 straggler immunity
//! - Multi-session reset detection (v2 explicit `wire_session_id` + legacy v1 heuristic)
//! - Compressed-release `BurstTrackerCore`

pub const MISSING_WINDOW_CAP: usize = 1024;
pub const CLOSING_LEDGER_CAP: usize = 256;
pub const RETIRED_SESSIONS_CAP: usize = 16;
pub const SESSION_RESET_IDLE_NS: u64 = 2_000_000_000;
pub const SESSION_RESET_MIN_HI: u64 = 64;

/// Fixed-capacity missing-sequence tracker with zero heap allocations.
#[cfg_attr(not(aeneas), derive(Debug, Clone))]
pub struct MissingWindow {
    pub seqs: [u64; MISSING_WINDOW_CAP],
    pub len: usize,
}

impl MissingWindow {
    pub fn new() -> Self {
        Self {
            seqs: [0u64; MISSING_WINDOW_CAP],
            len: 0,
        }
    }

    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// Inserts a missing sequence number if capacity permits.
    #[inline]
    pub fn insert(&mut self, seq: u64) -> bool {
        if self.len < MISSING_WINDOW_CAP {
            self.seqs[self.len] = seq;
            self.len += 1;
            true
        } else {
            false
        }
    }

    /// Removes `seq` if present (swap-remove) and returns `true` if recovered.
    pub fn remove(&mut self, seq: u64) -> bool {
        let mut i: usize = 0;
        while i < self.len {
            if self.seqs[i] == seq {
                let last = self.len - 1;
                self.seqs[i] = self.seqs[last];
                self.len = last;
                return true;
            }
            i += 1;
        }
        false
    }
}

impl Default for MissingWindow {
    fn default() -> Self {
        Self::new()
    }
}

/// Fixed-capacity ledger of unrecovered `(session_id, seq)` gaps carried over from
/// recently closed v2 sessions (zero heap allocations).
#[cfg_attr(not(aeneas), derive(Debug, Clone))]
pub struct ClosingMissingLedger {
    pub sids: [u64; CLOSING_LEDGER_CAP],
    pub seqs: [u64; CLOSING_LEDGER_CAP],
    pub len: usize,
}

impl ClosingMissingLedger {
    pub fn new() -> Self {
        Self {
            sids: [0u64; CLOSING_LEDGER_CAP],
            seqs: [0u64; CLOSING_LEDGER_CAP],
            len: 0,
        }
    }

    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// Inserts a closing-session `(sid, seq)` entry if capacity permits.
    #[inline]
    pub fn insert(&mut self, sid: u64, seq: u64) -> bool {
        if self.len < CLOSING_LEDGER_CAP {
            self.sids[self.len] = sid;
            self.seqs[self.len] = seq;
            self.len += 1;
            true
        } else {
            false
        }
    }

    /// Removes `(sid, seq)` if present (swap-remove) and returns `true` if recovered.
    pub fn remove(&mut self, sid: u64, seq: u64) -> bool {
        let mut i: usize = 0;
        while i < self.len {
            if self.sids[i] == sid && self.seqs[i] == seq {
                let last = self.len - 1;
                self.sids[i] = self.sids[last];
                self.seqs[i] = self.seqs[last];
                self.len = last;
                return true;
            }
            i += 1;
        }
        false
    }

    /// Transfers pending missing sequences from `window` into this ledger under `sid`,
    /// returning the count of entries that could not be inserted due to capacity limits.
    pub fn transfer_from_window(&mut self, sid: u64, window: &MissingWindow) -> u64 {
        let mut i: usize = 0;
        let mut overflow: u64 = 0;
        while i < window.len && i < MISSING_WINDOW_CAP {
            if !self.insert(sid, window.seqs[i]) {
                overflow = overflow.saturating_add(1);
            }
            i += 1;
        }
        overflow
    }
}

impl Default for ClosingMissingLedger {
    fn default() -> Self {
        Self::new()
    }
}

/// Fixed-capacity ring buffer of recently retired v2 session IDs (zero heap allocations).
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct RetiredSessions {
    pub ids: [u64; RETIRED_SESSIONS_CAP],
    pub len: usize,
    pub next_slot: usize,
}

impl RetiredSessions {
    pub fn new() -> Self {
        Self {
            ids: [0u64; RETIRED_SESSIONS_CAP],
            len: 0,
            next_slot: 0,
        }
    }

    pub fn clear(&mut self) {
        self.len = 0;
        self.next_slot = 0;
    }

    /// Returns `true` if `sid` is currently recorded as a retired session ID.
    pub fn contains(&self, sid: u64) -> bool {
        let mut i: usize = 0;
        while i < self.len {
            if self.ids[i] == sid {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Inserts `sid` into the ring buffer, deduplicating existing entries and evicting
    /// the oldest slot once full.
    pub fn insert(&mut self, sid: u64) {
        if self.contains(sid) {
            return;
        }
        if self.len < RETIRED_SESSIONS_CAP {
            self.ids[self.len] = sid;
            self.len += 1;
        } else {
            self.ids[self.next_slot] = sid;
            if self.next_slot + 1 < RETIRED_SESSIONS_CAP {
                self.next_slot += 1;
            } else {
                self.next_slot = 0;
            }
        }
    }
}

impl Default for RetiredSessions {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum SeqOutcome {
    FirstPacket,
    InOrder,
    GapSkipped {
        from_seq: u64,
        to_seq: u64,
        gap: u64,
    },
    LatePacket {
        recovered_missing: bool,
    },
    SessionReset {
        prev_highest_seq: u64,
    },
    StaleSessionPacket {
        packet_session_id: u64,
        active_session_id: u64,
        recovered_missing: bool,
    },
}

/// Pure predicate deciding whether an incoming stamped packet starts a fresh session
/// under `--multi-session` mode.
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn should_reset_session(
    multi_session: bool,
    seq: u64,
    tx_ns: u64,
    highest_seq: Option<u64>,
    last_tx_ns: Option<u64>,
    raw_rx_gap_ns: Option<u64>,
    active_session_id: Option<u64>,
    wire_session_id: Option<u64>,
) -> bool {
    if !multi_session {
        return false;
    }
    let hi = match highest_seq {
        Some(h) => h,
        None => return false,
    };
    match (active_session_id, wire_session_id) {
        (Some(active), Some(incoming)) => active != incoming,
        (None, Some(_)) | (Some(_), None) => true,
        (None, None) => {
            let idle_enough = match raw_rx_gap_ns {
                Some(g) => g >= SESSION_RESET_IDLE_NS,
                None => false,
            };
            if seq == 0 && (hi >= SESSION_RESET_MIN_HI || idle_enough) {
                return true;
            }
            if idle_enough && seq < hi {
                if let Some(prev_tx) = last_tx_ns {
                    return tx_ns < prev_tx;
                }
            }
            false
        }
    }
}

/// Pure sequence-tracking state machine for stamped packets.
#[cfg_attr(not(aeneas), derive(Debug, Clone))]
pub struct SinkSeqState {
    pub received: u64,
    pub missing: u64,
    pub out_of_order: u64,
    pub invalid_magic: u64,
    pub session_resets: u64,
    pub stale_session_packets: u64,
    pub missing_window_overflow: u64,
    pub closing_ledger_overflow: u64,
    pub highest_seq: Option<u64>,
    pub last_tx_ns: Option<u64>,
    pub active_session_id: Option<u64>,
    pub missing_window: MissingWindow,
    pub retired_sessions: RetiredSessions,
    pub closing_ledger: ClosingMissingLedger,
}

impl SinkSeqState {
    pub fn new() -> Self {
        Self {
            received: 0,
            missing: 0,
            out_of_order: 0,
            invalid_magic: 0,
            session_resets: 0,
            stale_session_packets: 0,
            missing_window_overflow: 0,
            closing_ledger_overflow: 0,
            highest_seq: None,
            last_tx_ns: None,
            active_session_id: None,
            missing_window: MissingWindow::new(),
            retired_sessions: RetiredSessions::new(),
            closing_ledger: ClosingMissingLedger::new(),
        }
    }

    /// Returns `true` when either bounded missing-sequence ledger overflowed, making live
    /// `missing` / `loss_pct` accounting provisional.
    #[inline]
    pub fn loss_accounting_provisional(&self) -> bool {
        self.missing_window_overflow > 0 || self.closing_ledger_overflow > 0
    }

    /// Records a datagram whose magic header failed validation.
    #[inline]
    pub fn on_invalid_magic(&mut self) {
        self.received = self.received.saturating_add(1);
        self.invalid_magic = self.invalid_magic.saturating_add(1);
    }

    /// Processes a valid stamped `(seq, tx_ns)` pair, updating counters and returning
    /// the exact classification plus optional `tx_gap_ns`.
    pub fn on_stamped(
        &mut self,
        seq: u64,
        tx_ns: u64,
        multi_session: bool,
        raw_rx_gap_ns: Option<u64>,
        wire_session_id: Option<u64>,
    ) -> (SeqOutcome, Option<u64>) {
        self.received = self.received.saturating_add(1);

        if multi_session {
            if let (Some(_), Some(active_sid), Some(in_sid)) =
                (self.highest_seq, self.active_session_id, wire_session_id)
            {
                if in_sid != active_sid && self.retired_sessions.contains(in_sid) {
                    self.stale_session_packets = self.stale_session_packets.saturating_add(1);
                    let recovered = self.closing_ledger.remove(in_sid, seq);
                    if recovered {
                        self.missing = self.missing.saturating_sub(1);
                    }
                    return (
                        SeqOutcome::StaleSessionPacket {
                            packet_session_id: in_sid,
                            active_session_id: active_sid,
                            recovered_missing: recovered,
                        },
                        None,
                    );
                }
            }
        }

        if should_reset_session(
            multi_session,
            seq,
            tx_ns,
            self.highest_seq,
            self.last_tx_ns,
            raw_rx_gap_ns,
            self.active_session_id,
            wire_session_id,
        ) {
            if let Some(old_sid) = self.active_session_id {
                let retire = match wire_session_id {
                    Some(in_sid) => in_sid != old_sid,
                    None => true,
                };
                if retire {
                    self.retired_sessions.insert(old_sid);
                    let dropped = self
                        .closing_ledger
                        .transfer_from_window(old_sid, &self.missing_window);
                    self.closing_ledger_overflow =
                        self.closing_ledger_overflow.saturating_add(dropped);
                }
            }
            let prev_hi = self.highest_seq.unwrap_or(0);
            self.session_resets = self.session_resets.saturating_add(1);
            self.highest_seq = Some(seq);
            self.last_tx_ns = Some(tx_ns);
            self.active_session_id = wire_session_id;
            self.missing_window.clear();
            return (
                SeqOutcome::SessionReset {
                    prev_highest_seq: prev_hi,
                },
                None,
            );
        }

        match self.highest_seq {
            None => {
                self.highest_seq = Some(seq);
                self.last_tx_ns = Some(tx_ns);
                self.active_session_id = wire_session_id;
                (SeqOutcome::FirstPacket, None)
            }
            Some(hi) => {
                if seq == hi.saturating_add(1) && hi < u64::MAX {
                    let tx_gap_ns = match self.last_tx_ns {
                        Some(prev_tx) => Some(tx_ns.saturating_sub(prev_tx)),
                        None => None,
                    };
                    self.highest_seq = Some(seq);
                    self.last_tx_ns = Some(tx_ns);
                    (SeqOutcome::InOrder, tx_gap_ns)
                } else if seq > hi {
                    let gap = seq - hi - 1;
                    self.missing = self.missing.saturating_add(gap);
                    if gap <= MISSING_WINDOW_CAP as u64 {
                        let mut k: u64 = 0;
                        while k < gap {
                            if !self.missing_window.insert(hi + 1 + k) {
                                self.missing_window_overflow =
                                    self.missing_window_overflow.saturating_add(1);
                            }
                            k += 1;
                        }
                    } else {
                        self.missing_window_overflow =
                            self.missing_window_overflow.saturating_add(gap);
                    }
                    let tx_gap_ns = match self.last_tx_ns {
                        Some(prev_tx) => Some(tx_ns.saturating_sub(prev_tx)),
                        None => None,
                    };
                    self.highest_seq = Some(seq);
                    self.last_tx_ns = Some(tx_ns);
                    (
                        SeqOutcome::GapSkipped {
                            from_seq: hi + 1,
                            to_seq: seq - 1,
                            gap,
                        },
                        tx_gap_ns,
                    )
                } else {
                    self.out_of_order = self.out_of_order.saturating_add(1);
                    let recovered = self.missing_window.remove(seq);
                    if recovered {
                        self.missing = self.missing.saturating_sub(1);
                    }
                    (
                        SeqOutcome::LatePacket {
                            recovered_missing: recovered,
                        },
                        None,
                    )
                }
            }
        }
    }
}

impl Default for SinkSeqState {
    fn default() -> Self {
        Self::new()
    }
}

/// Completed compressed-release burst ready to emit.
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct BurstRecordCore {
    pub from_seq: Option<u64>,
    pub to_seq: Option<u64>,
    pub count: u64,
    pub first_t_ns: u64,
    pub last_t_ns: u64,
    pub first_unix_ns: u64,
    pub first_tx_ns: Option<u64>,
    pub last_tx_ns: Option<u64>,
}

/// Pure zero-allocation tracker for compressed release bursts (`rx_gap < 0.25 * expect_interval`).
#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct BurstTrackerCore {
    pub active: bool,
    pub from_seq: Option<u64>,
    pub to_seq: Option<u64>,
    pub count: u64,
    pub first_t_ns: u64,
    pub last_t_ns: u64,
    pub first_unix_ns: u64,
    pub first_tx_ns: Option<u64>,
    pub last_tx_ns: Option<u64>,
}

impl BurstTrackerCore {
    pub fn new() -> Self {
        Self {
            active: false,
            from_seq: None,
            to_seq: None,
            count: 0,
            first_t_ns: 0,
            last_t_ns: 0,
            first_unix_ns: 0,
            first_tx_ns: None,
            last_tx_ns: None,
        }
    }

    /// Flushes and resets the tracker, returning `Some(BurstRecordCore)` iff `count >= 3`.
    pub fn flush(&mut self) -> Option<BurstRecordCore> {
        let out = if self.active && self.count >= 3 {
            Some(BurstRecordCore {
                from_seq: self.from_seq,
                to_seq: self.to_seq,
                count: self.count,
                first_t_ns: self.first_t_ns,
                last_t_ns: self.last_t_ns,
                first_unix_ns: self.first_unix_ns,
                first_tx_ns: self.first_tx_ns,
                last_tx_ns: self.last_tx_ns,
            })
        } else {
            None
        };
        *self = Self::new();
        out
    }

    /// Feeds one packet's arrival gap; returns a completed burst if an active burst just ended.
    #[allow(clippy::too_many_arguments)]
    pub fn observe(
        &mut self,
        gap_ns: u64,
        threshold_ns: u64,
        prev_seq: Option<u64>,
        cur_seq: Option<u64>,
        prev_t_ns: u64,
        cur_t_ns: u64,
        prev_unix_ns: u64,
        prev_tx_ns: Option<u64>,
        cur_tx_ns: Option<u64>,
    ) -> Option<BurstRecordCore> {
        if gap_ns < threshold_ns {
            if !self.active {
                self.active = true;
                self.from_seq = prev_seq;
                self.to_seq = cur_seq;
                self.count = 2;
                self.first_t_ns = prev_t_ns;
                self.last_t_ns = cur_t_ns;
                self.first_unix_ns = prev_unix_ns;
                self.first_tx_ns = prev_tx_ns;
                self.last_tx_ns = cur_tx_ns;
            } else {
                self.count = self.count.saturating_add(1);
                self.to_seq = cur_seq;
                self.last_t_ns = cur_t_ns;
                self.last_tx_ns = cur_tx_ns;
            }
            None
        } else if self.active {
            self.flush()
        } else {
            None
        }
    }
}

impl Default for BurstTrackerCore {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_window_insert_and_recover() {
        let mut st = SinkSeqState::new();
        assert_eq!(
            st.on_stamped(0, 0, false, None, None).0,
            SeqOutcome::FirstPacket
        );
        assert_eq!(
            st.on_stamped(4, 10_000, false, Some(2_500), None).0,
            SeqOutcome::GapSkipped {
                from_seq: 1,
                to_seq: 3,
                gap: 3
            }
        );
        assert_eq!(st.received, 2);
        assert_eq!(st.missing, 3);
        assert_eq!(
            st.on_stamped(2, 5_000, false, Some(1_000), None).0,
            SeqOutcome::LatePacket {
                recovered_missing: true
            }
        );
        assert_eq!(st.received, 3);
        assert_eq!(st.missing, 2);
        assert_eq!(st.out_of_order, 1);
    }

    #[test]
    fn v2_session_switch_omitting_seq0_after_3ms_repro() {
        let mut st = SinkSeqState::new();
        for seq in 0u64..=63 {
            let gap = if seq == 0 { None } else { Some(2_500_000) };
            let (outcome, _) = st.on_stamped(seq, seq * 2_500_000, true, gap, Some(101));
            if seq == 0 {
                assert_eq!(outcome, SeqOutcome::FirstPacket);
            } else {
                assert_eq!(outcome, SeqOutcome::InOrder);
            }
        }
        assert_eq!(st.active_session_id, Some(101));
        assert_eq!(st.highest_seq, Some(63));

        // 3 ms later, new v2 session 202 starts at seq 1 (omitting seq 0).
        let (reset_outcome, reset_tx_gap) =
            st.on_stamped(1, 2_500_000, true, Some(3_000_000), Some(202));
        assert_eq!(
            reset_outcome,
            SeqOutcome::SessionReset {
                prev_highest_seq: 63
            }
        );
        assert_eq!(reset_tx_gap, None);

        for seq in 2u64..=5 {
            let (outcome, tx_gap) =
                st.on_stamped(seq, seq * 2_500_000, true, Some(2_500_000), Some(202));
            assert_eq!(outcome, SeqOutcome::InOrder);
            assert_eq!(tx_gap, Some(2_500_000));
        }

        assert_eq!(st.session_resets, 1);
        assert_eq!(st.received, 69);
        assert_eq!(st.missing, 0);
        assert_eq!(st.out_of_order, 0);
        assert_eq!(st.stale_session_packets, 0);
        assert_eq!(st.active_session_id, Some(202));
        assert_eq!(st.highest_seq, Some(5));
        assert!(st.retired_sessions.contains(101));
    }

    #[test]
    fn v2_session_switch_missing_seq0_when_prev_hi_below_64() {
        let mut st = SinkSeqState::new();
        for seq in 0u64..=5 {
            let gap = if seq == 0 { None } else { Some(2_500_000) };
            let (outcome, _) = st.on_stamped(seq, seq * 2_500_000, true, gap, Some(101));
            if seq == 0 {
                assert_eq!(outcome, SeqOutcome::FirstPacket);
            } else {
                assert_eq!(outcome, SeqOutcome::InOrder);
            }
        }
        assert_eq!(st.highest_seq, Some(5));

        // Short gap (< 2s) and previous hi < 64, omitting seq 0 on session 202.
        let (outcome, tx_gap) = st.on_stamped(1, 100_000, true, Some(3_000_000), Some(202));
        assert_eq!(
            outcome,
            SeqOutcome::SessionReset {
                prev_highest_seq: 5
            }
        );
        assert_eq!(tx_gap, None);

        let (next_outcome, next_gap) =
            st.on_stamped(2, 2_600_000, true, Some(2_500_000), Some(202));
        assert_eq!(next_outcome, SeqOutcome::InOrder);
        assert_eq!(next_gap, Some(2_500_000));
        assert_eq!(st.session_resets, 1);
        assert_eq!(st.missing, 0);
        assert_eq!(st.out_of_order, 0);
        assert_eq!(st.stale_session_packets, 0);
        assert_eq!(st.active_session_id, Some(202));
        assert!(st.retired_sessions.contains(101));
    }

    #[test]
    fn delayed_previous_session_straggler_does_not_corrupt_active_session() {
        let mut st = SinkSeqState::new();
        for seq in 0u64..=63 {
            let gap = if seq == 0 { None } else { Some(2_500_000) };
            st.on_stamped(seq, seq * 2_500_000, true, gap, Some(101));
        }
        for seq in 1u64..=5 {
            let gap = if seq == 1 {
                Some(3_000_000)
            } else {
                Some(2_500_000)
            };
            st.on_stamped(seq, seq * 2_500_000, true, gap, Some(202));
        }
        assert_eq!(st.session_resets, 1);
        assert_eq!(st.highest_seq, Some(5));
        assert_eq!(st.last_tx_ns, Some(5 * 2_500_000));

        // Delayed straggler from retired session 101 arrives while session 202 is active.
        let (straggler_outcome, straggler_gap) =
            st.on_stamped(62, 62 * 2_500_000, true, Some(500_000), Some(101));
        assert_eq!(
            straggler_outcome,
            SeqOutcome::StaleSessionPacket {
                packet_session_id: 101,
                active_session_id: 202,
                recovered_missing: false,
            }
        );
        assert_eq!(straggler_gap, None);
        assert_eq!(st.stale_session_packets, 1);
        assert_eq!(st.session_resets, 1);
        assert_eq!(st.out_of_order, 0);
        assert_eq!(st.missing, 0);
        assert_eq!(st.highest_seq, Some(5));
        assert_eq!(st.last_tx_ns, Some(5 * 2_500_000));
        assert_eq!(st.active_session_id, Some(202));

        // Next session 202 packet stays InOrder with uncorrupted tx_gap_ns.
        let (next_outcome, next_gap) =
            st.on_stamped(6, 6 * 2_500_000, true, Some(2_000_000), Some(202));
        assert_eq!(next_outcome, SeqOutcome::InOrder);
        assert_eq!(next_gap, Some(2_500_000));
        assert_eq!(st.session_resets, 1);
        assert_eq!(st.stale_session_packets, 1);
        assert_eq!(st.out_of_order, 0);
        assert_eq!(st.highest_seq, Some(6));
    }

    #[test]
    fn same_active_v2_session_after_idle_seq0_does_not_false_reset() {
        let mut st = SinkSeqState::new();
        for seq in 0u64..=80 {
            let gap = if seq == 0 { None } else { Some(2_500_000) };
            st.on_stamped(seq, seq * 2_500_000, true, gap, Some(101));
        }
        assert_eq!(st.session_resets, 0);

        // Same v2 session_id after >= 2s idle with seq == 0 and smaller tx_ns must NOT reset.
        let (outcome, tx_gap) = st.on_stamped(
            0,
            0,
            true,
            Some(SESSION_RESET_IDLE_NS + 500_000_000),
            Some(101),
        );
        assert_eq!(
            outcome,
            SeqOutcome::LatePacket {
                recovered_missing: false
            }
        );
        assert_eq!(tx_gap, None);
        assert_eq!(st.session_resets, 0);
        assert_eq!(st.out_of_order, 1);
        assert_eq!(st.stale_session_packets, 0);
        assert_eq!(st.active_session_id, Some(101));
        assert_eq!(st.highest_seq, Some(80));
    }

    #[test]
    fn legacy_v1_fallback_and_v1_v2_transitions_and_single_session_mode() {
        // Legacy v1 -> v1 heuristic (wire_session_id == None)
        let mut v1 = SinkSeqState::new();
        for seq in 0u64..=5 {
            let gap = if seq == 0 { None } else { Some(1_000_000) };
            v1.on_stamped(seq, seq * 1_000_000, true, gap, None);
        }
        // hi < 64 and not idle -> seq 0 is LatePacket, not reset.
        assert_eq!(
            v1.on_stamped(0, 0, true, Some(1_000_000), None).0,
            SeqOutcome::LatePacket {
                recovered_missing: false
            }
        );
        assert_eq!(v1.session_resets, 0);

        // hi < 64 and idle >= 2s -> seq 0 resets.
        assert_eq!(
            v1.on_stamped(0, 0, true, Some(SESSION_RESET_IDLE_NS), None)
                .0,
            SeqOutcome::SessionReset {
                prev_highest_seq: 5
            }
        );
        assert_eq!(v1.session_resets, 1);

        // Reach hi == 64 -> seq 0 resets even with small gap.
        for seq in 1u64..=64 {
            v1.on_stamped(seq, seq * 1_000_000, true, Some(1_000_000), None);
        }
        assert_eq!(
            v1.on_stamped(0, 0, true, Some(1_000_000), None).0,
            SeqOutcome::SessionReset {
                prev_highest_seq: 64
            }
        );
        assert_eq!(v1.session_resets, 2);

        // Idle >= 2s, seq < hi, tx_ns < prev_tx -> resets even when seq != 0.
        for seq in 1u64..=10 {
            v1.on_stamped(seq, (seq + 100) * 1_000_000, true, Some(1_000_000), None);
        }
        assert_eq!(
            v1.on_stamped(2, 2_000_000, true, Some(SESSION_RESET_IDLE_NS), None)
                .0,
            SeqOutcome::SessionReset {
                prev_highest_seq: 10
            }
        );
        assert_eq!(v1.session_resets, 3);
        assert_eq!(v1.active_session_id, None);

        // v1 -> v2 transition under multi_session
        assert_eq!(
            v1.on_stamped(1, 5_000_000, true, Some(1_000_000), Some(777))
                .0,
            SeqOutcome::SessionReset {
                prev_highest_seq: 2
            }
        );
        assert_eq!(v1.session_resets, 4);
        assert_eq!(v1.active_session_id, Some(777));
        assert_eq!(v1.retired_sessions.len, 0);

        // v2 -> v1 transition under multi_session retires 777
        assert_eq!(
            v1.on_stamped(0, 0, true, Some(1_000_000), None).0,
            SeqOutcome::SessionReset {
                prev_highest_seq: 1
            }
        );
        assert_eq!(v1.session_resets, 5);
        assert_eq!(v1.active_session_id, None);
        assert!(v1.retired_sessions.contains(777));

        // multi_session == false ignores wire_session_id changes
        let mut single = SinkSeqState::new();
        assert_eq!(
            single.on_stamped(0, 0, false, None, Some(101)).0,
            SeqOutcome::FirstPacket
        );
        assert_eq!(
            single
                .on_stamped(1, 2_500_000, false, Some(2_500_000), Some(202))
                .0,
            SeqOutcome::InOrder
        );
        assert_eq!(
            single
                .on_stamped(0, 0, false, Some(SESSION_RESET_IDLE_NS), Some(303))
                .0,
            SeqOutcome::LatePacket {
                recovered_missing: false
            }
        );
        assert_eq!(single.session_resets, 0);
        assert_eq!(single.stale_session_packets, 0);
        assert_eq!(single.out_of_order, 1);
    }

    #[test]
    fn retired_sessions_ring_wraps_beyond_capacity() {
        let mut ring = RetiredSessions::new();
        assert_eq!(ring.len, 0);
        assert_eq!(ring.next_slot, 0);
        assert!(!ring.contains(0));

        // Fill up to exact capacity (including sid == 0).
        for sid in 0u64..(RETIRED_SESSIONS_CAP as u64) {
            ring.insert(sid);
        }
        assert_eq!(ring.len, RETIRED_SESSIONS_CAP);
        assert_eq!(ring.next_slot, 0);
        for sid in 0u64..(RETIRED_SESSIONS_CAP as u64) {
            assert!(ring.contains(sid));
        }

        // Duplicate insert must be a no-op.
        ring.insert(5);
        assert_eq!(ring.len, RETIRED_SESSIONS_CAP);
        assert_eq!(ring.next_slot, 0);

        // Insert well beyond 2x capacity to exercise multiple wrap-arounds.
        let total: u64 = (RETIRED_SESSIONS_CAP as u64) * 3 + 5;
        for sid in (RETIRED_SESSIONS_CAP as u64)..total {
            ring.insert(sid);
            assert_eq!(ring.len, RETIRED_SESSIONS_CAP);
            assert!(ring.next_slot < RETIRED_SESSIONS_CAP);
        }

        let oldest_kept = total - (RETIRED_SESSIONS_CAP as u64);
        for sid in 0..oldest_kept {
            assert!(!ring.contains(sid));
        }
        for sid in oldest_kept..total {
            assert!(ring.contains(sid));
        }

        ring.clear();
        assert_eq!(ring.len, 0);
        assert_eq!(ring.next_slot, 0);
        assert!(!ring.contains(oldest_kept));
        assert!(!ring.contains(0));

        // End-to-end SinkSeqState wrap-around across > RETIRED_SESSIONS_CAP transitions.
        let mut st = SinkSeqState::new();
        for sid in 1u64..=25 {
            let (outcome, _) = st.on_stamped(1, 1_000, true, Some(1_000), Some(sid));
            if sid == 1 {
                assert_eq!(outcome, SeqOutcome::FirstPacket);
            } else {
                assert_eq!(
                    outcome,
                    SeqOutcome::SessionReset {
                        prev_highest_seq: 1
                    }
                );
            }
        }
        assert_eq!(st.session_resets, 24);
        assert_eq!(st.active_session_id, Some(25));
        assert_eq!(st.retired_sessions.len, RETIRED_SESSIONS_CAP);
        // Most recent 16 retired sessions (9..=24) are tracked; 1..=8 evicted.
        for sid in 1u64..=8 {
            assert!(!st.retired_sessions.contains(sid));
        }
        for sid in 9u64..=24 {
            assert!(st.retired_sessions.contains(sid));
        }
    }

    #[test]
    fn closing_session_reconciles_delayed_boundary_packet_and_ignores_duplicate() {
        let mut st = SinkSeqState::new();

        // A0
        assert_eq!(
            st.on_stamped(0, 0, true, None, Some(101)),
            (SeqOutcome::FirstPacket, None)
        );
        // A2 -> seq 1 missing in session 101
        assert_eq!(
            st.on_stamped(2, 8_000_000, true, Some(4_000_000), Some(101)),
            (
                SeqOutcome::GapSkipped {
                    from_seq: 1,
                    to_seq: 1,
                    gap: 1,
                },
                Some(8_000_000),
            )
        );
        assert_eq!(st.missing, 1);
        assert_eq!(st.missing_window.len, 1);

        // B0 -> switches to session 202, retires 101, transfers (101, 1) to closing_ledger
        assert_eq!(
            st.on_stamped(0, 0, true, Some(4_000_000), Some(202)),
            (
                SeqOutcome::SessionReset {
                    prev_highest_seq: 2,
                },
                None,
            )
        );
        assert_eq!(st.missing, 1);
        assert_eq!(st.missing_window.len, 0);
        assert_eq!(st.closing_ledger.len, 1);
        assert!(st.retired_sessions.contains(101));

        // A1 arrives late after switch -> reconciles missing back to 0 without disturbing 202
        assert_eq!(
            st.on_stamped(1, 4_000_000, true, Some(4_000_000), Some(101)),
            (
                SeqOutcome::StaleSessionPacket {
                    packet_session_id: 101,
                    active_session_id: 202,
                    recovered_missing: true,
                },
                None,
            )
        );
        assert_eq!(st.missing, 0);
        assert_eq!(st.closing_ledger.len, 0);
        assert_eq!(st.active_session_id, Some(202));
        assert_eq!(st.highest_seq, Some(0));
        assert_eq!(st.last_tx_ns, Some(0));

        // B1 continues session 202 cleanly
        assert_eq!(
            st.on_stamped(1, 4_000_000, true, Some(4_000_000), Some(202)),
            (SeqOutcome::InOrder, Some(4_000_000))
        );

        assert_eq!(st.received, 5);
        assert_eq!(st.missing, 0);
        assert_eq!(st.session_resets, 1);
        assert_eq!(st.stale_session_packets, 1);
        assert_eq!(st.out_of_order, 0);
        assert_eq!(st.active_session_id, Some(202));
        assert_eq!(st.highest_seq, Some(1));

        // Duplicate second A1 must return recovered_missing: false and not underflow missing
        assert_eq!(
            st.on_stamped(1, 4_000_000, true, Some(1_000_000), Some(101)),
            (
                SeqOutcome::StaleSessionPacket {
                    packet_session_id: 101,
                    active_session_id: 202,
                    recovered_missing: false,
                },
                None,
            )
        );
        assert_eq!(st.received, 6);
        assert_eq!(st.missing, 0);
        assert_eq!(st.stale_session_packets, 2);
        assert_eq!(st.out_of_order, 0);
        assert_eq!(st.active_session_id, Some(202));
        assert_eq!(st.highest_seq, Some(1));
    }

    #[test]
    fn closing_session_reconciles_across_multiple_session_switches() {
        let mut st = SinkSeqState::new();

        // A0, A2 -> (101, 1) missing
        assert_eq!(
            st.on_stamped(0, 0, true, None, Some(101)).0,
            SeqOutcome::FirstPacket
        );
        assert_eq!(
            st.on_stamped(2, 8_000_000, true, Some(4_000_000), Some(101))
                .0,
            SeqOutcome::GapSkipped {
                from_seq: 1,
                to_seq: 1,
                gap: 1,
            }
        );
        // B0 -> switch 101 -> 202
        assert_eq!(
            st.on_stamped(0, 0, true, Some(4_000_000), Some(202)).0,
            SeqOutcome::SessionReset {
                prev_highest_seq: 2,
            }
        );
        // C0 -> switch 202 -> 303
        assert_eq!(
            st.on_stamped(0, 0, true, Some(4_000_000), Some(303)).0,
            SeqOutcome::SessionReset {
                prev_highest_seq: 0,
            }
        );
        assert_eq!(st.missing, 1);
        assert_eq!(st.closing_ledger.len, 1);

        // A1 arrives after two session switches -> still reconciles missing back to 0
        assert_eq!(
            st.on_stamped(1, 4_000_000, true, Some(4_000_000), Some(101)),
            (
                SeqOutcome::StaleSessionPacket {
                    packet_session_id: 101,
                    active_session_id: 303,
                    recovered_missing: true,
                },
                None,
            )
        );
        assert_eq!(st.received, 5);
        assert_eq!(st.missing, 0);
        assert_eq!(st.session_resets, 2);
        assert_eq!(st.stale_session_packets, 1);
        assert_eq!(st.out_of_order, 0);
        assert_eq!(st.active_session_id, Some(303));
        assert_eq!(st.highest_seq, Some(0));
        assert_eq!(st.closing_ledger.len, 0);
    }

    #[test]
    fn closing_session_wrong_session_id_cannot_clear_another_sessions_missing_seq() {
        let mut st = SinkSeqState::new();

        // A0, A2 -> (101, 1) missing
        assert_eq!(
            st.on_stamped(0, 0, true, None, Some(101)).0,
            SeqOutcome::FirstPacket
        );
        assert_eq!(
            st.on_stamped(2, 8_000_000, true, Some(4_000_000), Some(101))
                .0,
            SeqOutcome::GapSkipped {
                from_seq: 1,
                to_seq: 1,
                gap: 1,
            }
        );
        // B0 -> switch 101 -> 202
        assert_eq!(
            st.on_stamped(0, 0, true, Some(4_000_000), Some(202)).0,
            SeqOutcome::SessionReset {
                prev_highest_seq: 2,
            }
        );
        // C0 -> switch 202 -> 303
        assert_eq!(
            st.on_stamped(0, 0, true, Some(4_000_000), Some(303)).0,
            SeqOutcome::SessionReset {
                prev_highest_seq: 0,
            }
        );

        // B1 (session 202, seq 1) must NOT clear session 101's missing seq 1
        assert_eq!(
            st.on_stamped(1, 4_000_000, true, Some(4_000_000), Some(202)),
            (
                SeqOutcome::StaleSessionPacket {
                    packet_session_id: 202,
                    active_session_id: 303,
                    recovered_missing: false,
                },
                None,
            )
        );
        assert_eq!(st.missing, 1);
        assert_eq!(st.closing_ledger.len, 1);
        assert_eq!(st.stale_session_packets, 1);
        assert_eq!(st.active_session_id, Some(303));

        // A1 (session 101, seq 1) then arrives and clears (101, 1)
        assert_eq!(
            st.on_stamped(1, 4_000_000, true, Some(4_000_000), Some(101)),
            (
                SeqOutcome::StaleSessionPacket {
                    packet_session_id: 101,
                    active_session_id: 303,
                    recovered_missing: true,
                },
                None,
            )
        );
        assert_eq!(st.missing, 0);
        assert_eq!(st.closing_ledger.len, 0);
        assert_eq!(st.stale_session_packets, 2);
    }

    #[test]
    fn closing_missing_ledger_capacity_transfer_and_clear() {
        let mut ledger = ClosingMissingLedger::default();
        assert_eq!(ledger.len, 0);
        assert!(!ledger.remove(101, 0));

        // Transfer more entries than CLOSING_LEDGER_CAP from a MissingWindow.
        let mut window = MissingWindow::new();
        for seq in 0u64..((CLOSING_LEDGER_CAP as u64) + 32) {
            assert!(window.insert(seq));
        }
        let dropped = ledger.transfer_from_window(101, &window);
        assert_eq!(dropped, 32);
        assert_eq!(ledger.len, CLOSING_LEDGER_CAP);
        assert!(!ledger.insert(101, 9999));

        // Remove middle entry and verify swap-remove preserves remaining entries.
        assert!(ledger.remove(101, 10));
        assert_eq!(ledger.len, CLOSING_LEDGER_CAP - 1);
        assert!(!ledger.remove(101, 10));
        assert!(ledger.remove(101, (CLOSING_LEDGER_CAP - 1) as u64));
        assert_eq!(ledger.len, CLOSING_LEDGER_CAP - 2);

        // Freed slot accepts a new entry under a different session ID.
        assert!(ledger.insert(202, 7));
        assert!(ledger.remove(202, 7));

        ledger.clear();
        assert_eq!(ledger.len, 0);
        assert!(!ledger.remove(101, 0));
    }

    #[test]
    fn closing_ledger_overflow_repro_261_packets_marks_loss_provisional() {
        let mut st = SinkSeqState::new();

        // A0
        assert_eq!(
            st.on_stamped(0, 0, true, None, Some(101)).0,
            SeqOutcome::FirstPacket
        );
        // A258 -> 257 missing seqs (1..=257), fits in MissingWindow (cap 1024)
        assert_eq!(
            st.on_stamped(258, 258 * 2_500_000, true, Some(2_500_000), Some(101))
                .0,
            SeqOutcome::GapSkipped {
                from_seq: 1,
                to_seq: 257,
                gap: 257,
            }
        );
        assert_eq!(st.missing, 257);
        assert_eq!(st.missing_window.len, 257);
        assert_eq!(st.missing_window_overflow, 0);
        assert_eq!(st.closing_ledger_overflow, 0);
        assert!(!st.loss_accounting_provisional());

        // B0 -> switches to session 202; transfers 256 of 257 entries, overflowing by 1
        assert_eq!(
            st.on_stamped(0, 0, true, Some(2_500_000), Some(202)).0,
            SeqOutcome::SessionReset {
                prev_highest_seq: 258,
            }
        );
        assert_eq!(st.closing_ledger.len, CLOSING_LEDGER_CAP);
        assert_eq!(st.closing_ledger_overflow, 1);
        assert_eq!(st.missing_window_overflow, 0);
        assert!(st.loss_accounting_provisional());

        // A1..=A257 arrive delayed after the session switch
        for seq in 1u64..=257 {
            let (outcome, tx_gap) =
                st.on_stamped(seq, seq * 2_500_000, true, Some(500_000), Some(101));
            assert_eq!(tx_gap, None);
            assert_eq!(
                outcome,
                SeqOutcome::StaleSessionPacket {
                    packet_session_id: 101,
                    active_session_id: 202,
                    recovered_missing: seq <= 256,
                }
            );
        }

        // B1 continues session 202 cleanly
        assert_eq!(
            st.on_stamped(1, 2_500_000, true, Some(2_500_000), Some(202)),
            (SeqOutcome::InOrder, Some(2_500_000))
        );

        assert_eq!(st.received, 261);
        assert_eq!(st.missing, 1);
        assert_eq!(st.closing_ledger_overflow, 1);
        assert_eq!(st.missing_window_overflow, 0);
        assert!(st.loss_accounting_provisional());
        assert_eq!(st.stale_session_packets, 257);
        assert_eq!(st.session_resets, 1);
        assert_eq!(st.out_of_order, 0);
        assert_eq!(st.closing_ledger.len, 0);
    }

    #[test]
    fn gap_exceeding_missing_window_capacity_records_overflow_and_provisional() {
        let mut st = SinkSeqState::new();
        assert_eq!(
            st.on_stamped(0, 0, true, None, Some(101)).0,
            SeqOutcome::FirstPacket
        );
        let gap: u64 = (MISSING_WINDOW_CAP as u64) + 17;
        assert_eq!(
            st.on_stamped(
                gap + 1,
                (gap + 1) * 1_000_000,
                true,
                Some(1_000_000),
                Some(101)
            )
            .0,
            SeqOutcome::GapSkipped {
                from_seq: 1,
                to_seq: gap,
                gap,
            }
        );
        assert_eq!(st.missing, gap);
        assert_eq!(st.missing_window.len, 0);
        assert_eq!(st.missing_window_overflow, gap);
        assert_eq!(st.closing_ledger_overflow, 0);
        assert!(st.loss_accounting_provisional());

        // Incremental gaps that collectively exceed MISSING_WINDOW_CAP also track exact overflow.
        let mut inc = SinkSeqState::new();
        assert_eq!(
            inc.on_stamped(0, 0, false, None, None).0,
            SeqOutcome::FirstPacket
        );
        // First gap of 600 fits in MissingWindow (len = 600).
        assert_eq!(
            inc.on_stamped(601, 601_000, false, Some(1_000), None).0,
            SeqOutcome::GapSkipped {
                from_seq: 1,
                to_seq: 600,
                gap: 600,
            }
        );
        assert_eq!(inc.missing_window.len, 600);
        assert_eq!(inc.missing_window_overflow, 0);
        assert!(!inc.loss_accounting_provisional());

        // Second gap of 500 overflows capacity (1024) by 600 + 500 - 1024 = 76.
        assert_eq!(
            inc.on_stamped(1102, 1_102_000, false, Some(1_000), None).0,
            SeqOutcome::GapSkipped {
                from_seq: 602,
                to_seq: 1101,
                gap: 500,
            }
        );
        assert_eq!(inc.missing_window.len, MISSING_WINDOW_CAP);
        assert_eq!(inc.missing_window_overflow, 76);
        assert_eq!(inc.closing_ledger_overflow, 0);
        assert!(inc.loss_accounting_provisional());
    }

    #[test]
    fn clean_recovery_within_capacity_stays_non_provisional() {
        let mut st = SinkSeqState::new();

        // A0, A257 -> 256 missing seqs (exact CLOSING_LEDGER_CAP)
        assert_eq!(
            st.on_stamped(0, 0, true, None, Some(101)).0,
            SeqOutcome::FirstPacket
        );
        assert_eq!(
            st.on_stamped(257, 257 * 2_500_000, true, Some(2_500_000), Some(101))
                .0,
            SeqOutcome::GapSkipped {
                from_seq: 1,
                to_seq: 256,
                gap: 256,
            }
        );
        assert_eq!(st.missing_window_overflow, 0);
        assert_eq!(st.closing_ledger_overflow, 0);
        assert!(!st.loss_accounting_provisional());

        // B0 -> transfers all 256 entries with zero overflow
        assert_eq!(
            st.on_stamped(0, 0, true, Some(2_500_000), Some(202)).0,
            SeqOutcome::SessionReset {
                prev_highest_seq: 257,
            }
        );
        assert_eq!(st.closing_ledger.len, CLOSING_LEDGER_CAP);
        assert_eq!(st.closing_ledger_overflow, 0);
        assert_eq!(st.missing_window_overflow, 0);
        assert!(!st.loss_accounting_provisional());

        // All A1..=A256 recover cleanly
        for seq in 1u64..=256 {
            let (outcome, _) = st.on_stamped(seq, seq * 2_500_000, true, Some(500_000), Some(101));
            assert_eq!(
                outcome,
                SeqOutcome::StaleSessionPacket {
                    packet_session_id: 101,
                    active_session_id: 202,
                    recovered_missing: true,
                }
            );
        }
        assert_eq!(
            st.on_stamped(1, 2_500_000, true, Some(2_500_000), Some(202)),
            (SeqOutcome::InOrder, Some(2_500_000))
        );

        assert_eq!(st.received, 260);
        assert_eq!(st.missing, 0);
        assert_eq!(st.closing_ledger.len, 0);
        assert_eq!(st.closing_ledger_overflow, 0);
        assert_eq!(st.missing_window_overflow, 0);
        assert!(!st.loss_accounting_provisional());
    }
}
