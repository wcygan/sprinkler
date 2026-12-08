//! Wire format for `payload_mode = "stamped"`.
//!
//! Big-endian (network byte order):
//! - `0..4`:  `b"SPRK"` (`0x53 0x50 0x52 0x4B`)
//! - `4..12`: `seq` (`u64`, monotonic 0-based packet sequence number)
//! - `12..20`: `tx_ns` (`u64`, sender monotonic nanoseconds since run start)
//! - `20..N`: zero-byte padding up to `payload_bytes`

pub const MAGIC: [u8; 4] = [0x53, 0x50, 0x52, 0x4B];
pub const HEADER_LEN: usize = 20;

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct StampedHeader {
    pub seq: u64,
    pub tx_ns: u64,
}

#[inline]
fn write_u64_be(buf: &mut [u8], offset: usize, val: u64) {
    buf[offset] = ((val >> 56) & 0xff) as u8;
    buf[offset + 1] = ((val >> 48) & 0xff) as u8;
    buf[offset + 2] = ((val >> 40) & 0xff) as u8;
    buf[offset + 3] = ((val >> 32) & 0xff) as u8;
    buf[offset + 4] = ((val >> 24) & 0xff) as u8;
    buf[offset + 5] = ((val >> 16) & 0xff) as u8;
    buf[offset + 6] = ((val >> 8) & 0xff) as u8;
    buf[offset + 7] = (val & 0xff) as u8;
}

#[inline]
fn read_u64_be(buf: &[u8], offset: usize) -> u64 {
    ((buf[offset] as u64) << 56)
        | ((buf[offset + 1] as u64) << 48)
        | ((buf[offset + 2] as u64) << 40)
        | ((buf[offset + 3] as u64) << 32)
        | ((buf[offset + 4] as u64) << 24)
        | ((buf[offset + 5] as u64) << 16)
        | ((buf[offset + 6] as u64) << 8)
        | (buf[offset + 7] as u64)
}

/// Encodes the 20-byte stamped header into `buf[0..20]`.
///
/// Returns `false` without panicking if `buf.len() < HEADER_LEN`.
/// Caller is expected to pre-zero `buf` once before entering the hot transmit loop
/// so `buf[20..]` stays zero.
#[inline]
pub fn encode_stamped(buf: &mut [u8], seq: u64, tx_ns: u64) -> bool {
    if buf.len() < HEADER_LEN {
        return false;
    }
    buf[0] = 0x53;
    buf[1] = 0x50;
    buf[2] = 0x52;
    buf[3] = 0x4B;
    write_u64_be(buf, 4, seq);
    write_u64_be(buf, 12, tx_ns);
    true
}

/// Decodes a stamped header from `buf`, returning `None` if `buf` is shorter
/// than 20 bytes or does not begin with `b"SPRK"`.
#[inline]
pub fn decode_stamped(buf: &[u8]) -> Option<StampedHeader> {
    if buf.len() < HEADER_LEN {
        return None;
    }
    if buf[0] != 0x53 || buf[1] != 0x50 || buf[2] != 0x52 || buf[3] != 0x4B {
        return None;
    }
    let seq = read_u64_be(buf, 4);
    let tx_ns = read_u64_be(buf, 12);
    Some(StampedHeader { seq, tx_ns })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stamped_header_round_trip() {
        let mut buf = [0u8; 41];
        assert!(encode_stamped(&mut buf, 42, 123_456_789_012));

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
        let mut short = [0u8; 19];
        assert!(!encode_stamped(&mut short, 1, 2));
        assert_eq!(decode_stamped(&short), None);
        let mut bad = [0u8; 20];
        bad[0] = b'N';
        bad[1] = b'O';
        bad[2] = b'P';
        bad[3] = b'E';
        assert_eq!(decode_stamped(&bad), None);
    }
}
