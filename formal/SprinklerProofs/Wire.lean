import Std.Tactic.BVDecide

/-!
# Wire Format Verification (`src/wire.rs`)

Formalizes the 20-byte big-endian stamped UDP payload header:
- `0..4`:  `b"SPRK"` (`0x53 0x50 0x52 0x4B`)
- `4..12`: `seq` (`u64`, big-endian)
- `12..20`: `tx_ns` (`u64`, big-endian)
- `20..N`: padding bytes preserved verbatim
-/

namespace Sprinkler.Wire

abbrev magic0 : UInt8 := 0x53 -- 'S'
abbrev magic1 : UInt8 := 0x50 -- 'P'
abbrev magic2 : UInt8 := 0x52 -- 'R'
abbrev magic3 : UInt8 := 0x4B -- 'K'

abbrev headerLen : Nat := 20

structure StampedHeader where
  seq : UInt64
  txNs : UInt64
  deriving DecidableEq, Repr

/-- Extract byte `idx` (0 = most significant, 7 = least significant) of a big-endian `UInt64`. -/
def beByte (x : UInt64) : Fin 8 → UInt8
  | ⟨0, _⟩ => ((x >>> 56) &&& 0xFF).toUInt8
  | ⟨1, _⟩ => ((x >>> 48) &&& 0xFF).toUInt8
  | ⟨2, _⟩ => ((x >>> 40) &&& 0xFF).toUInt8
  | ⟨3, _⟩ => ((x >>> 32) &&& 0xFF).toUInt8
  | ⟨4, _⟩ => ((x >>> 24) &&& 0xFF).toUInt8
  | ⟨5, _⟩ => ((x >>> 16) &&& 0xFF).toUInt8
  | ⟨6, _⟩ => ((x >>> 8)  &&& 0xFF).toUInt8
  | ⟨7, _⟩ => (x          &&& 0xFF).toUInt8

/-- Reconstruct a `UInt64` from 8 big-endian bytes `(b0, ..., b7)`. -/
def fromBeBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  (b0.toUInt64 <<< 56) |||
  (b1.toUInt64 <<< 48) |||
  (b2.toUInt64 <<< 40) |||
  (b3.toUInt64 <<< 32) |||
  (b4.toUInt64 <<< 24) |||
  (b5.toUInt64 <<< 16) |||
  (b6.toUInt64 <<< 8)  |||
  b7.toUInt64

/-- Bit-exact round-trip for 64-bit big-endian serialization. -/
theorem fromBeBytes_beByte (x : UInt64) :
    fromBeBytes
      (beByte x 0) (beByte x 1) (beByte x 2) (beByte x 3)
      (beByte x 4) (beByte x 5) (beByte x 6) (beByte x 7) = x := by
  unfold fromBeBytes beByte
  bv_decide

/-- Encode a stamped header into a buffer of bytes (mirrors `wire::encode_stamped`). -/
def encodeStamped (buf : Array UInt8) (seq txNs : UInt64) : Array UInt8 :=
  Array.ofFn (n := buf.size) fun i =>
    match i.val with
    | 0 => magic0
    | 1 => magic1
    | 2 => magic2
    | 3 => magic3
    | 4 => beByte seq 0
    | 5 => beByte seq 1
    | 6 => beByte seq 2
    | 7 => beByte seq 3
    | 8 => beByte seq 4
    | 9 => beByte seq 5
    | 10 => beByte seq 6
    | 11 => beByte seq 7
    | 12 => beByte txNs 0
    | 13 => beByte txNs 1
    | 14 => beByte txNs 2
    | 15 => beByte txNs 3
    | 16 => beByte txNs 4
    | 17 => beByte txNs 5
    | 18 => beByte txNs 6
    | 19 => beByte txNs 7
    | _ => buf[i]

/-- Decode a stamped header from a buffer of bytes (mirrors `wire::decode_stamped`). -/
def decodeStamped (buf : Array UInt8) : Option StampedHeader :=
  if h : 20 ≤ buf.size then
    if buf[0] == magic0 && buf[1] == magic1 && buf[2] == magic2 && buf[3] == magic3 then
      let seq := fromBeBytes
        buf[4] buf[5] buf[6] buf[7] buf[8] buf[9] buf[10] buf[11]
      let txNs := fromBeBytes
        buf[12] buf[13] buf[14] buf[15] buf[16] buf[17] buf[18] buf[19]
      some { seq, txNs }
    else
      none
  else
    none

/-- Encoding preserves buffer length. -/
theorem encodeStamped_size (buf : Array UInt8) (seq txNs : UInt64) :
    (encodeStamped buf seq txNs).size = buf.size := by
  simp [encodeStamped]

/-- Encoding preserves all padding bytes at offsets `>= 20`. -/
theorem encodeStamped_preserves_padding (buf : Array UInt8) (seq txNs : UInt64)
    (i : Nat) (hi : i < buf.size) (hpad : 20 ≤ i) :
    (encodeStamped buf seq txNs)[i]'(by rw [encodeStamped_size]; exact hi) = buf[i] := by
  simp only [encodeStamped, Array.getElem_ofFn]
  match i, hpad with
  | n + 20, _ => rfl

/-- Exact round-trip: encoding then decoding recovers `(seq, txNs)` for any buffer of size `>= 20`. -/
theorem decode_encode_roundtrip (buf : Array UInt8) (seq txNs : UInt64)
    (hsize : 20 ≤ buf.size) :
    decodeStamped (encodeStamped buf seq txNs) = some { seq, txNs } := by
  unfold decodeStamped
  have hsize' : 20 ≤ (encodeStamped buf seq txNs).size := by
    rw [encodeStamped_size]; exact hsize
  simp only [hsize', ↓reduceDIte]
  simp only [encodeStamped, Array.getElem_ofFn, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [fromBeBytes_beByte, fromBeBytes_beByte]

/-- Buffers shorter than 20 bytes are always rejected by `decodeStamped`. -/
theorem decodeStamped_short_none (buf : Array UInt8) (hshort : buf.size < 20) :
    decodeStamped buf = none := by
  unfold decodeStamped
  have hnot : ¬ (20 ≤ buf.size) := by omega
  simp [hnot]

/-- Buffers with wrong magic bytes are always rejected by `decodeStamped`. -/
theorem decodeStamped_bad_magic_none (buf : Array UInt8) (hsize : 20 ≤ buf.size)
    (hbad : (buf[0] == magic0 && buf[1] == magic1 && buf[2] == magic2 && buf[3] == magic3) = false) :
    decodeStamped buf = none := by
  unfold decodeStamped
  simp [hsize, hbad]

end Sprinkler.Wire
