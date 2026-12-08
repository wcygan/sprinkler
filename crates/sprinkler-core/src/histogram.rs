//! Fixed-size, zero-heap-allocation microsecond gap histogram.
//!
//! Bucket layout (`HIST_LEN = 770`):
//! - `0..500`:   `0..5,000 us` (`10 us` step)
//! - `500..650`: `5,000..20,000 us` (`100 us` step)
//! - `650..730`: `20,000..100,000 us` (`1,000 us` = `1 ms` step)
//! - `730..769`: `100,000..4,000,000 us` (`100,000 us` = `100 ms` step)
//! - `769`:      `>= 4,000,000 us` (`>= 4 s`) overflow

pub const HIST_LEN: usize = 770;

#[cfg_attr(not(aeneas), derive(Debug, Clone))]
pub struct GapHistogram {
    pub buckets: [u64; HIST_LEN],
    pub total: u64,
}

/// Maps a microsecond gap into its exact bucket index (`0..770`).
#[inline]
pub fn bucket_index(us: u64) -> usize {
    if us < 5_000 {
        (us / 10) as usize
    } else if us < 20_000 {
        500 + ((us - 5_000) / 100) as usize
    } else if us < 100_000 {
        650 + ((us - 20_000) / 1_000) as usize
    } else if us < 4_000_000 {
        730 + ((us - 100_000) / 100_000) as usize
    } else {
        HIST_LEN - 1
    }
}

/// Returns the upper bound (in microseconds) of bucket `idx`, or `None` for the overflow bucket (`>= 769`).
#[inline]
pub fn bucket_upper_us(idx: usize) -> Option<u64> {
    if idx < 500 {
        Some(((idx + 1) * 10) as u64)
    } else if idx < 650 {
        Some((5_000 + (idx - 500 + 1) * 100) as u64)
    } else if idx < 730 {
        Some((20_000 + (idx - 650 + 1) * 1_000) as u64)
    } else if idx < HIST_LEN - 1 {
        Some((100_000 + (idx - 730 + 1) * 100_000) as u64)
    } else {
        None
    }
}

impl GapHistogram {
    pub fn new() -> Self {
        Self {
            buckets: [0u64; HIST_LEN],
            total: 0,
        }
    }

    #[inline]
    pub fn record_ns(&mut self, gap_ns: u64) {
        let us = gap_ns / 1_000;
        let idx = bucket_index(us);
        self.buckets[idx] = self.buckets[idx].saturating_add(1);
        self.total = self.total.saturating_add(1);
    }

    /// Scans buckets to find the upper bound (in us) of the bucket reaching `target_count`.
    /// Returns `None` if `self.total == 0` or if `target_count` falls in the overflow bucket.
    pub fn percentile_upper_us(&self, target_count: u64) -> Option<u64> {
        if self.total == 0 {
            return None;
        }
        let mut seen: u64 = 0;
        let mut i: usize = 0;
        while i < HIST_LEN {
            seen = seen.saturating_add(self.buckets[i]);
            if seen >= target_count {
                return bucket_upper_us(i);
            }
            i += 1;
        }
        None
    }
}

impl Default for GapHistogram {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bucket_index_stays_in_bounds() {
        for &us in &[
            0u64,
            9,
            10,
            4_999,
            5_000,
            19_999,
            20_000,
            99_999,
            100_000,
            3_999_999,
            4_000_000,
            u64::MAX,
        ] {
            let idx = bucket_index(us);
            assert!(idx < HIST_LEN);
        }
    }

    #[test]
    fn record_and_percentile_scan() {
        let mut h = GapHistogram::new();
        for n in 1..=1000u64 {
            h.record_ns(n * 10_000);
        }
        assert_eq!(h.total, 1000);
        assert_eq!(h.percentile_upper_us(500), Some(5_100));
        assert_eq!(h.percentile_upper_us(990), Some(10_000));
    }
}
