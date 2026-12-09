//! Wire format for `payload_mode = "stamped"`.
//!
//! Big-endian (network byte order), backward-compatible across v1 and v2:
//!
//! **v1 (`HEADER_LEN = 20` bytes, used when `20 <= payload_bytes < 34` or legacy senders):**
//! - `0..4`:   `b"SPRK"` (`0x53 0x50 0x52 0x4B`)
//! - `4..12`:  `seq` (`u64`, monotonic 0-based packet sequence number)
//! - `12..20`: `tx_ns` (`u64`, sender monotonic nanoseconds since run start)
//! - `20..N`:  zero-byte padding (`buf[20] == 0x00`)
//!
//! **v2 (`V2_HEADER_LEN = 34` bytes, fits inside the 41-byte default payload):**
//! - `0..4`:   `b"SPRK"` (`0x53 0x50 0x52 0x4B`) — legacy v1 decoders still parse `seq`/`tx_ns`
//! - `4..12`:  `seq` (`u64`, monotonic 0-based packet sequence number)
//! - `12..20`: `tx_ns` (`u64`, sender monotonic nanoseconds since run start)
//! - `20`:     `version_flags` (`u8`: high nibble = wire version `2`, low nibble = flags `0`, i.e. `0x20`)
//! - `21..29`: `session_id` (`u64`, sender run session ID)
//! - `29..33`: `interval_us` (`u32`, configured pacing interval in microseconds)
//! - `33`:     `intended_dscp` (`u8`, sender's intended 6-bit DSCP codepoint `0..=63`)
//! - `34..N`:  zero-byte padding up to `payload_bytes`

pub const MAGIC: [u8; 4] = [0x53, 0x50, 0x52, 0x4B];
pub const HEADER_LEN: usize = 20;
pub const V2_HEADER_LEN: usize = 34;
pub const WIRE_VERSION_V1: u8 = 1;
pub const WIRE_VERSION_V2: u8 = 2;
pub const V2_FLAGS_NONE: u8 = 0;
/// Encoded byte 20 for v2 packets: version `2` in bits `[7:4]`, flags `0` in bits `[3:0]`.
pub const V2_VERSION_FLAGS: u8 = 0x20;

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct StampedHeader {
    pub seq: u64,
    pub tx_ns: u64,
}

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct StampedV2Meta {
    pub flags: u8,
    pub session_id: u64,
    pub interval_us: u32,
    pub intended_dscp: u8,
}

#[cfg_attr(not(aeneas), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub struct DecodedStampedHeader {
    pub version: u8,
    pub seq: u64,
    pub tx_ns: u64,
    pub v2: Option<StampedV2Meta>,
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

#[inline]
fn write_u32_be(buf: &mut [u8], offset: usize, val: u32) {
    buf[offset] = ((val >> 24) & 0xff) as u8;
    buf[offset + 1] = ((val >> 16) & 0xff) as u8;
    buf[offset + 2] = ((val >> 8) & 0xff) as u8;
    buf[offset + 3] = (val & 0xff) as u8;
}

#[inline]
fn read_u32_be(buf: &[u8], offset: usize) -> u32 {
    ((buf[offset] as u32) << 24)
        | ((buf[offset + 1] as u32) << 16)
        | ((buf[offset + 2] as u32) << 8)
        | (buf[offset + 3] as u32)
}

/// Converts a pacing interval in nanoseconds into a rounded `u32` microsecond value
/// for the v2 wire header, saturating at `u32::MAX`.
#[inline]
pub fn interval_ns_to_wire_us(interval_ns: u64) -> u32 {
    let us = interval_ns.saturating_add(500) / 1_000;
    if us > u32::MAX as u64 {
        u32::MAX
    } else {
        us as u32
    }
}

/// Extracts the 6-bit DSCP codepoint (`0..=63`) from an IPv4 TOS or IPv6 TCLASS byte,
/// stripping the low 2 ECN bits.
#[inline]
pub fn tos_to_dscp(tos: u8) -> u8 {
    tos >> 2
}

/// Returns `true` when the received DSCP codepoint differs from the sender's intended DSCP,
/// indicating in-path DSCP remarking or bleaching.
#[inline]
pub fn is_dscp_remarked(intended_dscp: u8, received_dscp: u8) -> bool {
    intended_dscp != received_dscp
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

/// Encodes the 34-byte v2 stamped header into `buf[0..34]`.
///
/// Returns `false` without panicking if `buf.len() < V2_HEADER_LEN`.
/// Caller is expected to pre-zero `buf` once before entering the hot transmit loop
/// so `buf[34..]` stays zero.
#[inline]
pub fn encode_stamped_v2(
    buf: &mut [u8],
    seq: u64,
    tx_ns: u64,
    session_id: u64,
    interval_us: u32,
    intended_dscp: u8,
) -> bool {
    if buf.len() < V2_HEADER_LEN {
        return false;
    }
    buf[0] = 0x53;
    buf[1] = 0x50;
    buf[2] = 0x52;
    buf[3] = 0x4B;
    write_u64_be(buf, 4, seq);
    write_u64_be(buf, 12, tx_ns);
    buf[20] = V2_VERSION_FLAGS;
    write_u64_be(buf, 21, session_id);
    write_u32_be(buf, 29, interval_us);
    buf[33] = intended_dscp;
    true
}

/// Encodes a v2 header when `buf.len() >= V2_HEADER_LEN`, falling back cleanly to a
/// legacy v1 header when `HEADER_LEN <= buf.len() < V2_HEADER_LEN`.
///
/// Returns `WIRE_VERSION_V2` (`2`), `WIRE_VERSION_V1` (`1`), or `0` if `buf.len() < HEADER_LEN`.
#[inline]
pub fn encode_stamped_auto(
    buf: &mut [u8],
    seq: u64,
    tx_ns: u64,
    session_id: u64,
    interval_us: u32,
    intended_dscp: u8,
) -> u8 {
    if encode_stamped_v2(buf, seq, tx_ns, session_id, interval_us, intended_dscp) {
        WIRE_VERSION_V2
    } else if encode_stamped(buf, seq, tx_ns) {
        WIRE_VERSION_V1
    } else {
        0
    }
}

/// Decodes either a legacy v1 (`>= 20` B) or v2 (`>= 34` B with v2 marker at byte 20)
/// stamped packet header from `buf`.
///
/// Returns `None` if `buf.len() < HEADER_LEN` or magic does not match `b"SPRK"`.
#[inline]
pub fn decode_stamped_packet(buf: &[u8]) -> Option<DecodedStampedHeader> {
    if buf.len() < HEADER_LEN {
        return None;
    }
    if buf[0] != 0x53 || buf[1] != 0x50 || buf[2] != 0x52 || buf[3] != 0x4B {
        return None;
    }
    let seq = read_u64_be(buf, 4);
    let tx_ns = read_u64_be(buf, 12);
    if buf.len() >= V2_HEADER_LEN {
        let marker = buf[20];
        if (marker >> 4) == WIRE_VERSION_V2 {
            let flags = marker & 0x0f;
            let session_id = read_u64_be(buf, 21);
            let interval_us = read_u32_be(buf, 29);
            let intended_dscp = buf[33];
            return Some(DecodedStampedHeader {
                version: WIRE_VERSION_V2,
                seq,
                tx_ns,
                v2: Some(StampedV2Meta {
                    flags,
                    session_id,
                    interval_us,
                    intended_dscp,
                }),
            });
        }
    }
    Some(DecodedStampedHeader {
        version: WIRE_VERSION_V1,
        seq,
        tx_ns,
        v2: None,
    })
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

        // Legacy 41-byte zero-padded v1 packet must decode unambiguously as v1 in v2 decoder.
        let pkt = decode_stamped_packet(&buf).expect("valid v1 packet");
        assert_eq!(
            pkt,
            DecodedStampedHeader {
                version: WIRE_VERSION_V1,
                seq: 42,
                tx_ns: 123_456_789_012,
                v2: None,
            }
        );
    }

    #[test]
    fn decode_rejects_short_or_bad_magic() {
        let mut short = [0u8; 19];
        assert!(!encode_stamped(&mut short, 1, 2));
        assert!(!encode_stamped_v2(&mut short, 1, 2, 3, 2500, 8));
        assert_eq!(encode_stamped_auto(&mut short, 1, 2, 3, 2500, 8), 0);
        assert_eq!(decode_stamped(&short), None);
        assert_eq!(decode_stamped_packet(&short), None);

        let mut bad = [0u8; 41];
        bad[0] = b'N';
        bad[1] = b'O';
        bad[2] = b'P';
        bad[3] = b'E';
        bad[20] = V2_VERSION_FLAGS;
        assert_eq!(decode_stamped(&bad), None);
        assert_eq!(decode_stamped_packet(&bad), None);
    }

    #[test]
    fn stamped_v2_round_trip_inside_default_41b_payload() {
        let mut buf = [0u8; 41];
        let sid: u64 = 1_796_700_123_456_789_012;
        assert!(encode_stamped_v2(
            &mut buf,
            987_654_321,
            42_000_000_000,
            sid,
            2_500,
            8
        ));

        assert_eq!(&buf[0..4], &MAGIC);
        assert_eq!(buf[20], V2_VERSION_FLAGS);
        assert!(buf[V2_HEADER_LEN..].iter().all(|&b| b == 0));

        // Legacy v1 decoder still extracts seq and tx_ns cleanly.
        assert_eq!(
            decode_stamped(&buf),
            Some(StampedHeader {
                seq: 987_654_321,
                tx_ns: 42_000_000_000,
            })
        );

        // v2 decoder recovers full metadata.
        assert_eq!(
            decode_stamped_packet(&buf),
            Some(DecodedStampedHeader {
                version: WIRE_VERSION_V2,
                seq: 987_654_321,
                tx_ns: 42_000_000_000,
                v2: Some(StampedV2Meta {
                    flags: V2_FLAGS_NONE,
                    session_id: sid,
                    interval_us: 2_500,
                    intended_dscp: 8,
                }),
            })
        );
    }

    #[test]
    fn stamped_v2_exact_34b_and_short_v1_fallback() {
        let mut exact = [0u8; V2_HEADER_LEN];
        assert_eq!(
            encode_stamped_auto(&mut exact, 7, 1_000, 0x0102_0304_0506_0708, 1_667, 1),
            WIRE_VERSION_V2
        );
        assert_eq!(
            decode_stamped_packet(&exact),
            Some(DecodedStampedHeader {
                version: WIRE_VERSION_V2,
                seq: 7,
                tx_ns: 1_000,
                v2: Some(StampedV2Meta {
                    flags: 0,
                    session_id: 0x0102_0304_0506_0708,
                    interval_us: 1_667,
                    intended_dscp: 1,
                }),
            })
        );

        // 33-byte buffer is too short for v2: encode_stamped_v2 rejects without panicking,
        // while encode_stamped_auto falls back cleanly to v1.
        let mut buf33 = [0u8; V2_HEADER_LEN - 1];
        assert!(!encode_stamped_v2(&mut buf33, 9, 2_000, 99, 2_500, 8));
        assert_eq!(
            encode_stamped_auto(&mut buf33, 9, 2_000, 99, 2_500, 8),
            WIRE_VERSION_V1
        );
        assert_eq!(
            decode_stamped_packet(&buf33),
            Some(DecodedStampedHeader {
                version: WIRE_VERSION_V1,
                seq: 9,
                tx_ns: 2_000,
                v2: None,
            })
        );

        // 20-byte legacy minimum buffer falls back cleanly to v1.
        let mut buf20 = [0u8; HEADER_LEN];
        assert_eq!(
            encode_stamped_auto(&mut buf20, 10, 3_000, 99, 2_500, 8),
            WIRE_VERSION_V1
        );
        assert_eq!(
            decode_stamped_packet(&buf20),
            Some(DecodedStampedHeader {
                version: WIRE_VERSION_V1,
                seq: 10,
                tx_ns: 3_000,
                v2: None,
            })
        );
    }

    #[test]
    fn tos_dscp_and_interval_helpers_cover_bounds() {
        assert_eq!(tos_to_dscp(0x00), 0); // CS0
        assert_eq!(tos_to_dscp(0x04), 1); // LE
        assert_eq!(tos_to_dscp(0x20), 8); // CS1
        assert_eq!(tos_to_dscp(0x23), 8); // CS1 + ECN CE bits stripped
        assert_eq!(tos_to_dscp(0xff), 63); // max 6-bit DSCP

        assert!(!is_dscp_remarked(8, 8));
        assert!(is_dscp_remarked(8, 0));

        assert_eq!(interval_ns_to_wire_us(2_500_000), 2_500);
        assert_eq!(interval_ns_to_wire_us(1_666_667), 1_667);
        assert_eq!(interval_ns_to_wire_us(200_000), 200);
        assert_eq!(interval_ns_to_wire_us(u64::MAX), u32::MAX);
    }
}
