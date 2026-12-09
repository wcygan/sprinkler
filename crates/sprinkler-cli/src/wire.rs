//! Wire format re-exports from the Aeneas-verified `sprinkler-core` crate.

pub use sprinkler_core::wire::{
    DecodedStampedHeader, HEADER_LEN, MAGIC, StampedHeader, StampedV2Meta, V2_FLAGS_NONE,
    V2_HEADER_LEN, V2_VERSION_FLAGS, WIRE_VERSION_V1, WIRE_VERSION_V2, decode_stamped,
    decode_stamped_packet, encode_stamped, encode_stamped_auto, encode_stamped_v2,
    interval_ns_to_wire_us, is_dscp_remarked, tos_to_dscp,
};
