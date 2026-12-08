//! Wire format for `payload_mode = "stamped"`.
//!
//! Big-endian (network byte order):
//! - `0..4`:  `b"SPRK"` (`0x53 0x50 0x52 0x4B`)
//! - `4..12`: `seq` (`u64`, monotonic 0-based packet sequence number)
//! - `12..20`: `tx_ns` (`u64`, sender monotonic nanoseconds since run start)
//! - `20..N`: zero-byte padding up to `payload_bytes`

pub const MAGIC: [u8; 4] = *b"SPRK";
pub const HEADER_LEN: usize = 20;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StampedHeader {
    pub seq: u64,
    pub tx_ns: u64,
}

/// Encodes the 20-byte stamped header into `buf[0..20]`.
///
/// Panics if `buf.len() < HEADER_LEN`. Caller is expected to pre-zero `buf`
/// once before entering the hot transmit loop so `buf[20..]` stays zero.
#[inline]
pub fn encode_stamped(buf: &mut [u8], seq: u64, tx_ns: u64) {
    debug_assert!(buf.len() >= HEADER_LEN);
    buf[0..4].copy_from_slice(&MAGIC);
    buf[4..12].copy_from_slice(&seq.to_be_bytes());
    buf[12..20].copy_from_slice(&tx_ns.to_be_bytes());
}

/// Decodes a stamped header from `buf`, returning `None` if `buf` is shorter
/// than 20 bytes or does not begin with `b"SPRK"`.
#[inline]
pub fn decode_stamped(buf: &[u8]) -> Option<StampedHeader> {
    if buf.len() < HEADER_LEN || buf[0..4] != MAGIC {
        return None;
    }
    let seq = u64::from_be_bytes(buf[4..12].try_into().ok()?);
    let tx_ns = u64::from_be_bytes(buf[12..20].try_into().ok()?);
    Some(StampedHeader { seq, tx_ns })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stamped_header_round_trip() {
        let mut buf = [0u8; 41];
        encode_stamped(&mut buf, 42, 123_456_789_012);

        assert_eq!(&buf[0..4], &[0x53, 0x50, 0x52, 0x4B]);
        assert!(buf[20..].iter().all(|&b| b == 0));

        let decoded = decode_stamped(&buf).expect("valid header");
        assert_eq!(
            decoded,
            StampedHeader {
                seq: 42,
                tx_ns: 123_456_789_012
            }
        );
    }

    #[test]
    fn decode_rejects_short_or_bad_magic() {
        assert_eq!(decode_stamped(&[0u8; 19]), None);
        let mut bad = [0u8; 20];
        bad[0..4].copy_from_slice(b"NOPE");
        assert_eq!(decode_stamped(&bad), None);
    }
}
