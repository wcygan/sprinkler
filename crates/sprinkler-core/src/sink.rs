//! Pure, zero-allocation Sans-I/O sink state machine:
//! - Sequence tracking (`received`, `missing`, `out_of_order`, `invalid_magic`, `highest_seq`)
//! - Fixed-capacity `MissingWindow` (`[u64; 1024]`, O(1) bounded memory, no `HashSet`)
//! - Multi-session reset detection
//! - Compressed-release `BurstTrackerCore`

pub const MISSING_WINDOW_CAP: usize = 1024;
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
}

/// Pure predicate deciding whether an incoming stamped packet starts a fresh session
/// under `--multi-session` mode.
#[inline]
pub fn should_reset_session(
    multi_session: bool,
    seq: u64,
    tx_ns: u64,
    highest_seq: Option<u64>,
    last_tx_ns: Option<u64>,
    raw_rx_gap_ns: Option<u64>,
) -> bool {
    if !multi_session {
        return false;
    }
    let hi = match highest_seq {
        Some(h) => h,
        None => return false,
    };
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

/// Pure sequence-tracking state machine for stamped packets.
#[cfg_attr(not(aeneas), derive(Debug, Clone))]
pub struct SinkSeqState {
    pub received: u64,
    pub missing: u64,
    pub out_of_order: u64,
    pub invalid_magic: u64,
    pub session_resets: u64,
    pub highest_seq: Option<u64>,
    pub last_tx_ns: Option<u64>,
    pub missing_window: MissingWindow,
}

impl SinkSeqState {
    pub fn new() -> Self {
        Self {
            received: 0,
            missing: 0,
            out_of_order: 0,
            invalid_magic: 0,
            session_resets: 0,
            highest_seq: None,
            last_tx_ns: None,
            missing_window: MissingWindow::new(),
        }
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
    ) -> (SeqOutcome, Option<u64>) {
        self.received = self.received.saturating_add(1);

        if should_reset_session(
            multi_session,
            seq,
            tx_ns,
            self.highest_seq,
            self.last_tx_ns,
            raw_rx_gap_ns,
        ) {
            let prev_hi = self.highest_seq.unwrap_or(0);
            self.session_resets = self.session_resets.saturating_add(1);
            self.highest_seq = Some(seq);
            self.last_tx_ns = Some(tx_ns);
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
                            self.missing_window.insert(hi + 1 + k);
                            k += 1;
                        }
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
        assert_eq!(st.on_stamped(0, 0, false, None).0, SeqOutcome::FirstPacket);
        assert_eq!(
            st.on_stamped(4, 10_000, false, Some(2_500)).0,
            SeqOutcome::GapSkipped {
                from_seq: 1,
                to_seq: 3,
                gap: 3
            }
        );
        assert_eq!(st.received, 2);
        assert_eq!(st.missing, 3);
        assert_eq!(
            st.on_stamped(2, 5_000, false, Some(1_000)).0,
            SeqOutcome::LatePacket {
                recovered_missing: true
            }
        );
        assert_eq!(st.received, 3);
        assert_eq!(st.missing, 2);
        assert_eq!(st.out_of_order, 1);
    }
}
