import Aeneas
import SprinklerCore

/-!
# Verified Wire Codec Proofs (against Aeneas-extracted `sprinkler_core::wire`)

Proves panic-freedom, magic/length rejection, and byte-level `decode(encode(buf, seq, tx_ns))`
round-trip directly on the Rust MIR extracted from `crates/sprinkler-core/src/wire.rs`.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Wire

private theorem bv64_be_roundtrip (bv : BitVec 64) :
    let b0 : BitVec 8 := (bv >>> 56 &&& 255#64).setWidth 8
    let b1 : BitVec 8 := (bv >>> 48 &&& 255#64).setWidth 8
    let b2 : BitVec 8 := (bv >>> 40 &&& 255#64).setWidth 8
    let b3 : BitVec 8 := (bv >>> 32 &&& 255#64).setWidth 8
    let b4 : BitVec 8 := (bv >>> 24 &&& 255#64).setWidth 8
    let b5 : BitVec 8 := (bv >>> 16 &&& 255#64).setWidth 8
    let b6 : BitVec 8 := (bv >>> 8 &&& 255#64).setWidth 8
    let b7 : BitVec 8 := (bv &&& 255#64).setWidth 8
    ((b0.setWidth 64 <<< 56) |||
     (b1.setWidth 64 <<< 48) |||
     (b2.setWidth 64 <<< 40) |||
     (b3.setWidth 64 <<< 32) |||
     (b4.setWidth 64 <<< 24) |||
     (b5.setWidth 64 <<< 16) |||
     (b6.setWidth 64 <<< 8) |||
     b7.setWidth 64) = bv := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  have h255 : ∀ k : Nat, k < 8 → (255#64).getLsbD k = true := by decide
  have hlsb : bv.getLsbD i = bv[i] := BitVec.getLsbD_eq_getElem hi
  by_cases h8 : i < 8
  · simp [h8, h255 i h8, hlsb, show i < 16 by omega, show i < 24 by omega,
      show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, h255 (i - 8) (by omega), hlsb, show i - 8 < 8 by omega,
        show i < 24 by omega, show i < 32 by omega, show i < 40 by omega,
        show i < 48 by omega, show i < 56 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, h255 (i - 16) (by omega), hlsb, show i - 16 < 8 by omega,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
          show ¬(i - 8 < 8) by omega, show 16 + (i - 16) = i by omega]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, h255 (i - 24) (by omega), hlsb, show i - 24 < 8 by omega,
            show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
            show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega, show 24 + (i - 24) = i by omega]
        · by_cases h40 : i < 40
          · simp [h8, h16, h24, h32, h40, h255 (i - 32) (by omega), hlsb, show i - 32 < 8 by omega,
              show i < 48 by omega, show i < 56 by omega, show ¬(i - 8 < 8) by omega,
              show ¬(i - 16 < 8) by omega, show ¬(i - 24 < 8) by omega, show 32 + (i - 32) = i by omega]
          · by_cases h48 : i < 48
            · simp [h8, h16, h24, h32, h40, h48, h255 (i - 40) (by omega), hlsb,
                show i - 40 < 8 by omega, show i < 56 by omega, show ¬(i - 8 < 8) by omega,
                show ¬(i - 16 < 8) by omega, show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega,
                show 40 + (i - 40) = i by omega]
            · by_cases h56 : i < 56
              · simp [h8, h16, h24, h32, h40, h48, h56, h255 (i - 48) (by omega), hlsb,
                  show i - 48 < 8 by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                  show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
                  show 48 + (i - 48) = i by omega]
              · simp [h8, h16, h24, h32, h40, h48, h56, h255 (i - 56) (by omega), hlsb,
                  show i - 56 < 8 by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                  show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega,
                  show ¬(i - 40 < 8) by omega, show ¬(i - 48 < 8) by omega,
                  show 56 + (i - 56) = i by omega]

private theorem u8_cast_and_255_bv (x : Std.U64) :
    (UScalar.cast .U8 (x &&& 255#u64)).bv = (x.bv &&& 255#64).setWidth 8 := by
  rfl

@[local simp]
private theorem slice_set_len {α : Type} (s : Slice α) (i : Std.Usize) (v : α) :
    (s.set i v).length = s.length := by
  simp [Slice.set, Slice.length]

private theorem slice_getElem_eq (s : Slice Std.U8) (i : Nat) (h : i < s.length) :
    s.val[i] = s.val[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

@[step]
theorem write_u64_be_spec (buf : Slice Std.U8) (off : Std.Usize) (val : Std.U64)
    (hbound : off.val + 8 ≤ buf.length) :
    wire.write_u64_be buf off val ⦃ buf' =>
      buf'.length = buf.length ∧
      (∀ j : Nat, j < buf.length → (j < off.val ∨ j ≥ off.val + 8) → buf'.val[j]! = buf.val[j]!) ∧
      buf'.val[off.val]!.bv     = (val.bv >>> 56 &&& 255#64).setWidth 8 ∧
      buf'.val[off.val + 1]!.bv = (val.bv >>> 48 &&& 255#64).setWidth 8 ∧
      buf'.val[off.val + 2]!.bv = (val.bv >>> 40 &&& 255#64).setWidth 8 ∧
      buf'.val[off.val + 3]!.bv = (val.bv >>> 32 &&& 255#64).setWidth 8 ∧
      buf'.val[off.val + 4]!.bv = (val.bv >>> 24 &&& 255#64).setWidth 8 ∧
      buf'.val[off.val + 5]!.bv = (val.bv >>> 16 &&& 255#64).setWidth 8 ∧
      buf'.val[off.val + 6]!.bv = (val.bv >>> 8  &&& 255#64).setWidth 8 ∧
      buf'.val[off.val + 7]!.bv = (val.bv        &&& 255#64).setWidth 8 ⦄ := by
  unfold wire.write_u64_be
  simp only [lift]
  step*
  any_goals (simp_all; scalar_tac)
  refine ⟨by simp_all, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hne
    subst_vars
    simp only [Slice.set_val_eq, i5_post, i9_post, i13_post, i17_post, i21_post, i25_post, i28_post,
      List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
  all_goals
    subst_vars
    simp only [Slice.set_val_eq, i5_post, i9_post, i13_post, i17_post, i21_post, i25_post, i28_post,
      List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hbound ⊢; omega)]
    simp_all only [Option.getD_some, u8_cast_and_255_bv]

@[step]
theorem read_u64_be_spec (buf : Slice Std.U8) (off : Std.Usize)
    (hbound : off.val + 8 ≤ buf.length) :
    wire.read_u64_be buf off ⦃ val =>
      val.bv = ((buf.val[off.val]!.bv.setWidth 64 <<< 56) |||
                (buf.val[off.val + 1]!.bv.setWidth 64 <<< 48) |||
                (buf.val[off.val + 2]!.bv.setWidth 64 <<< 40) |||
                (buf.val[off.val + 3]!.bv.setWidth 64 <<< 32) |||
                (buf.val[off.val + 4]!.bv.setWidth 64 <<< 24) |||
                (buf.val[off.val + 5]!.bv.setWidth 64 <<< 16) |||
                (buf.val[off.val + 6]!.bv.setWidth 64 <<< 8) |||
                buf.val[off.val + 7]!.bv.setWidth 64) ⦄ := by
  unfold wire.read_u64_be
  simp only [lift]
  step*
  simp_all [slice_getElem_eq]

theorem encode_stamped_short_returns_false (buf : Slice Std.U8) (seq tx_ns : Std.U64)
    (hshort : buf.length < 20) :
    wire.encode_stamped buf seq tx_ns ⦃ (ok_flag, buf') => ok_flag = false ∧ buf' = buf ⦄ := by
  unfold wire.encode_stamped
  simp only [wire.HEADER_LEN]
  step*

theorem decode_stamped_short_returns_none (buf : Slice Std.U8) (hshort : buf.length < 20) :
    wire.decode_stamped buf ⦃ res => res = none ⦄ := by
  unfold wire.decode_stamped
  simp only [wire.HEADER_LEN]
  step*

/-- Any buffer with length `≥ 20` whose first 4 bytes do not match `"SPRK"`
    is rejected cleanly with `none` (and never panics). -/
theorem decode_stamped_bad_magic_returns_none (buf : Slice Std.U8)
    (hlen : 20 ≤ buf.length)
    (hbad : buf.val[0]! ≠ 83#u8 ∨ buf.val[1]! ≠ 80#u8 ∨ buf.val[2]! ≠ 82#u8 ∨ buf.val[3]! ≠ 75#u8) :
    wire.decode_stamped buf ⦃ res => res = none ⦄ := by
  unfold wire.decode_stamped
  simp only [wire.HEADER_LEN]
  have hnotlt : ¬ (Slice.len buf < 20#usize) := by scalar_tac
  simp only [hnotlt, ↓reduceIte]
  step as ⟨i1, hi1⟩
  have hi1_eq : i1 = buf.val[0]! := by rw [hi1, slice_getElem_eq buf 0 (by omega)]
  by_cases h0 : i1 = 83#u8
  · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨i2, hi2⟩
    have hi2_eq : i2 = buf.val[1]! := by rw [hi2, slice_getElem_eq buf 1 (by omega)]
    by_cases h1 : i2 = 80#u8
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i3, hi3⟩
      have hi3_eq : i3 = buf.val[2]! := by rw [hi3, slice_getElem_eq buf 2 (by omega)]
      by_cases h2 : i3 = 82#u8
      · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        step as ⟨i4, hi4⟩
        have hi4_eq : i4 = buf.val[3]! := by rw [hi4, slice_getElem_eq buf 3 (by omega)]
        have h3 : (i4 != 75#u8) = true := by
          rw [bne_iff_ne]
          rcases hbad with hb | hb | hb | hb
          · exact absurd (hi1_eq.symm.trans h0) hb
          · exact absurd (hi2_eq.symm.trans h1) hb
          · exact absurd (hi3_eq.symm.trans h2) hb
          · rw [hi4_eq]; exact hb
        simp only [h3, ↓reduceIte]
        step*
      · have h2b : (i3 != 82#u8) = true := bne_iff_ne.mpr h2
        simp only [h2b, ↓reduceIte]
        step*
    · have h1b : (i2 != 80#u8) = true := bne_iff_ne.mpr h1
      simp only [h1b, ↓reduceIte]
      step*
  · have h0b : (i1 != 83#u8) = true := bne_iff_ne.mpr h0
    simp only [h0b, ↓reduceIte]
    step*

/-- End-to-end byte-level wire round-trip theorem on real Rust MIR:
    for ANY buffer with `buf.length ≥ 20` and ANY `seq, tx_ns : U64`,
    `encode_stamped` succeeds without panicking, preserves slice length, and
    `decode_stamped` recovers `{ seq, tx_ns }` identically. -/
theorem encode_decode_stamped_roundtrip (buf : Slice Std.U8) (seq tx_ns : Std.U64)
    (hlen : 20 ≤ buf.length) :
    (do
      let (ok_flag, buf') ← wire.encode_stamped buf seq tx_ns
      let decoded ← wire.decode_stamped buf'
      ok (ok_flag, buf'.length, decoded)) ⦃ (ok_flag, len', decoded) =>
      ok_flag = true ∧ len' = buf.length ∧ decoded = some { seq := seq, tx_ns := tx_ns } ⦄ := by
  unfold wire.encode_stamped wire.decode_stamped
  simp only [wire.HEADER_LEN]
  have hnotlt : ¬ (Slice.len buf < 20#usize) := by scalar_tac
  simp only [hnotlt, ↓reduceIte]
  step as ⟨buf1, hbuf1⟩
  step as ⟨buf2, hbuf2⟩
  step as ⟨buf3, hbuf3⟩
  have hbuf3_len : buf3.length = buf.length := by simp [hbuf3, hbuf2, hbuf1]
  step as ⟨buf4, hbuf4⟩
  have hbuf4_len : buf4.length = buf.length := by simp [hbuf4, hbuf3_len]
  step as ⟨buf5, hbuf5_len, hbuf5_pres, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5, hb5_6, hb5_7⟩
  step as ⟨buf6, hbuf6_len, hbuf6_pres, hb6_0, hb6_1, hb6_2, hb6_3, hb6_4, hb6_5, hb6_6, hb6_7⟩
  have hbuf6_len' : buf6.length = buf.length := by omega
  have hnotlt6 : ¬ (Slice.len buf6 < 20#usize) := by scalar_tac
  simp only [hnotlt6, ↓reduceIte]
  have h0v : (0#usize).val = 0 := by scalar_tac
  have h1v : (1#usize).val = 1 := by scalar_tac
  have h2v : (2#usize).val = 2 := by scalar_tac
  have h3v : (3#usize).val = 3 := by scalar_tac
  have hm0 : buf6.val[0]! = 83#u8 := by
    rw [hbuf6_pres 0 (by omega) (by left; scalar_tac),
        hbuf5_pres 0 (by omega) (by left; scalar_tac)]
    subst hbuf4 hbuf3 hbuf2 hbuf1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [Slice.length] at hlen ⊢; omega)]
    rfl
  have hm1 : buf6.val[1]! = 80#u8 := by
    rw [hbuf6_pres 1 (by omega) (by left; scalar_tac),
        hbuf5_pres 1 (by omega) (by left; scalar_tac)]
    subst hbuf4 hbuf3 hbuf2 hbuf1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlen ⊢; omega)]
    rfl
  have hm2 : buf6.val[2]! = 82#u8 := by
    rw [hbuf6_pres 2 (by omega) (by left; scalar_tac),
        hbuf5_pres 2 (by omega) (by left; scalar_tac)]
    subst hbuf4 hbuf3 hbuf2 hbuf1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlen ⊢; omega)]
    rfl
  have hm3 : buf6.val[3]! = 75#u8 := by
    rw [hbuf6_pres 3 (by omega) (by left; scalar_tac),
        hbuf5_pres 3 (by omega) (by left; scalar_tac)]
    subst hbuf4 hbuf3 hbuf2 hbuf1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlen ⊢; omega)]
    rfl
  step as ⟨i1, hi1⟩
  have hi1_eq : i1 = 83#u8 := by rw [hi1, slice_getElem_eq buf6 0 (by omega)]; exact hm0
  simp only [hi1_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨i2, hi2⟩
  have hi2_eq : i2 = 80#u8 := by rw [hi2, slice_getElem_eq buf6 1 (by omega)]; exact hm1
  simp only [hi2_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨i3, hi3⟩
  have hi3_eq : i3 = 82#u8 := by rw [hi3, slice_getElem_eq buf6 2 (by omega)]; exact hm2
  simp only [hi3_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨i4, hi4⟩
  have hi4_eq : i4 = 75#u8 := by rw [hi4, slice_getElem_eq buf6 3 (by omega)]; exact hm3
  simp only [hi4_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨seq', hseq'⟩
  step as ⟨tx_ns', htx_ns'⟩
  refine ⟨hbuf6_len', ?_⟩
  congr 1
  have hs_eq : seq' = seq := by
    have hbv : seq'.bv = seq.bv := by
      rw [hseq']
      have h4  : buf6.val[4]!  = buf5.val[4]!  := hbuf6_pres 4  (by omega) (by left; scalar_tac)
      have h5  : buf6.val[5]!  = buf5.val[5]!  := hbuf6_pres 5  (by omega) (by left; scalar_tac)
      have h6  : buf6.val[6]!  = buf5.val[6]!  := hbuf6_pres 6  (by omega) (by left; scalar_tac)
      have h7  : buf6.val[7]!  = buf5.val[7]!  := hbuf6_pres 7  (by omega) (by left; scalar_tac)
      have h8  : buf6.val[8]!  = buf5.val[8]!  := hbuf6_pres 8  (by omega) (by left; scalar_tac)
      have h9  : buf6.val[9]!  = buf5.val[9]!  := hbuf6_pres 9  (by omega) (by left; scalar_tac)
      have h10 : buf6.val[10]! = buf5.val[10]! := hbuf6_pres 10 (by omega) (by left; scalar_tac)
      have h11 : buf6.val[11]! = buf5.val[11]! := hbuf6_pres 11 (by omega) (by left; scalar_tac)
      rw [h4, h5, h6, h7, h8, h9, h10, h11, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5, hb5_6, hb5_7]
      exact bv64_be_roundtrip seq.bv
    cases seq'; cases seq; congr 1
  have ht_eq : tx_ns' = tx_ns := by
    have hbv : tx_ns'.bv = tx_ns.bv := by
      rw [htx_ns', hb6_0, hb6_1, hb6_2, hb6_3, hb6_4, hb6_5, hb6_6, hb6_7]
      exact bv64_be_roundtrip tx_ns.bv
    cases tx_ns'; cases tx_ns; congr 1
  rw [hs_eq, ht_eq]

private theorem bv32_be_roundtrip (bv : BitVec 32) :
    let b0 : BitVec 8 := (bv >>> 24 &&& 255#32).setWidth 8
    let b1 : BitVec 8 := (bv >>> 16 &&& 255#32).setWidth 8
    let b2 : BitVec 8 := (bv >>> 8 &&& 255#32).setWidth 8
    let b3 : BitVec 8 := (bv &&& 255#32).setWidth 8
    ((b0.setWidth 32 <<< 24) |||
     (b1.setWidth 32 <<< 16) |||
     (b2.setWidth 32 <<< 8) |||
     b3.setWidth 32) = bv := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  have h255 : ∀ k : Nat, k < 8 → (255#32).getLsbD k = true := by decide
  have hlsb : bv.getLsbD i = bv[i] := BitVec.getLsbD_eq_getElem hi
  by_cases h8 : i < 8
  · simp [h8, h255 i h8, hlsb, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, h255 (i - 8) (by omega), hlsb, show i - 8 < 8 by omega,
        show i < 24 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, h255 (i - 16) (by omega), hlsb, show i - 16 < 8 by omega,
          show ¬(i - 8 < 8) by omega, show 16 + (i - 16) = i by omega]
      · simp [h8, h16, h24, h255 (i - 24) (by omega), hlsb, show i - 24 < 8 by omega,
          show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega, show 24 + (i - 24) = i by omega]

private theorem u8_cast_and_255_u32_bv (x : Std.U32) :
    (UScalar.cast .U8 (x &&& 255#u32)).bv = (x.bv &&& 255#32).setWidth 8 := by
  rfl

@[step]
theorem write_u32_be_spec (buf : Slice Std.U8) (off : Std.Usize) (val : Std.U32)
    (hbound : off.val + 4 ≤ buf.length) :
    wire.write_u32_be buf off val ⦃ buf' =>
      buf'.length = buf.length ∧
      (∀ j : Nat, j < buf.length → (j < off.val ∨ j ≥ off.val + 4) → buf'.val[j]! = buf.val[j]!) ∧
      buf'.val[off.val]!.bv     = (val.bv >>> 24 &&& 255#32).setWidth 8 ∧
      buf'.val[off.val + 1]!.bv = (val.bv >>> 16 &&& 255#32).setWidth 8 ∧
      buf'.val[off.val + 2]!.bv = (val.bv >>> 8  &&& 255#32).setWidth 8 ∧
      buf'.val[off.val + 3]!.bv = (val.bv        &&& 255#32).setWidth 8 ⦄ := by
  unfold wire.write_u32_be
  simp only [lift]
  step*
  on_goal 1 => (simp_all; scalar_tac)
  refine ⟨by simp_all, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hne
    subst_vars
    simp only [Slice.set_val_eq, i5_post, i9_post, i12_post,
      List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
  all_goals
    subst_vars
    simp only [Slice.set_val_eq, i5_post, i9_post, i12_post,
      List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hbound ⊢; omega)]
    simp_all only [Option.getD_some, u8_cast_and_255_u32_bv]

@[step]
theorem read_u32_be_spec (buf : Slice Std.U8) (off : Std.Usize)
    (hbound : off.val + 4 ≤ buf.length) :
    wire.read_u32_be buf off ⦃ val =>
      val.bv = ((buf.val[off.val]!.bv.setWidth 32 <<< 24) |||
                (buf.val[off.val + 1]!.bv.setWidth 32 <<< 16) |||
                (buf.val[off.val + 2]!.bv.setWidth 32 <<< 8) |||
                buf.val[off.val + 3]!.bv.setWidth 32) ⦄ := by
  unfold wire.read_u32_be
  simp only [lift]
  step*
  simp_all [slice_getElem_eq]

/-- `interval_ns_to_wire_us` never panics and returns the exact rounded microsecond value
    clamped to `u32::MAX`. -/
theorem interval_ns_to_wire_us_spec (interval_ns : Std.U64) :
    wire.interval_ns_to_wire_us interval_ns ⦃ res =>
      res.val = min (2 ^ 32 - 1) ((min (2 ^ 64 - 1) (interval_ns.val + 500)) / 1000) ⦄ := by
  have hmax64 : (UScalar.cast .U64 core.num.U32.MAX).val = 2 ^ 32 - 1 := by
    simp only [core.num.U32.MAX]; decide
  have hm32 : (core.num.U32.MAX).val = 2 ^ 32 - 1 := by
    simp only [core.num.U32.MAX]; decide
  unfold wire.interval_ns_to_wire_us
  simp only [core.num.U64.saturating_add, lift]
  step as ⟨us, hus⟩
  have hadd : (interval_ns.saturating_add 500#u64).val = min (2 ^ 64 - 1) (interval_ns.val + 500) := by
    simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max]
    have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
    have h500 : (500#u64).bv.toNat = 500 := rfl
    have hx : interval_ns.bv.toNat < 18446744073709551616 := interval_ns.bv.isLt
    rw [h2, h500]
    omega
  have hus_val : us.val = min (2 ^ 64 - 1) (interval_ns.val + 500) / 1000 := by
    have : us.val = (interval_ns.saturating_add 500#u64).val / 1000 := by scalar_tac
    rw [this, hadd]
  split_ifs with hgt
  · simp
    have hm32' : U32.rMax = 2 ^ 32 - 1 := by decide
    have hgtv : us.val > 2 ^ 32 - 1 := by
      have : us.val > (UScalar.cast .U64 core.num.U32.MAX).val := by scalar_tac
      omega
    omega
  · simp
    have hlev : us.val ≤ 2 ^ 32 - 1 := by
      have : us.val ≤ (UScalar.cast .U64 core.num.U32.MAX).val := by scalar_tac
      omega
    have hcast : (UScalar.cast .U32 us).val = us.val := by scalar_tac
    omega

/-- `tos_to_dscp` never panics, strips the low 2 ECN bits (`tos / 4`), and always
    produces a valid 6-bit DSCP codepoint in `[0, 63]`. -/
theorem tos_to_dscp_spec (tos : Std.U8) :
    wire.tos_to_dscp tos ⦃ dscp =>
      dscp.val = tos.val / 4 ∧ dscp.val ≤ 63 ⦄ := by
  unfold wire.tos_to_dscp
  step as ⟨dscp, hdscp⟩
  have hmax : tos.val < 256 := tos.bv.isLt
  have hdiv : dscp.val = tos.val / 4 := by
    rw [hdscp, Nat.shiftRight_eq_div_pow]
  omega

/-- `is_dscp_remarked` never panics and returns `true` iff `intended_dscp ≠ received_dscp`. -/
theorem is_dscp_remarked_spec (intended_dscp received_dscp : Std.U8) :
    wire.is_dscp_remarked intended_dscp received_dscp ⦃ b =>
      b = true ↔ intended_dscp ≠ received_dscp ⦄ := by
  unfold wire.is_dscp_remarked
  simp [bne_iff_ne]

/-- `encode_stamped_v2` rejects buffers shorter than 34 bytes without mutating or panicking. -/
theorem encode_stamped_v2_short_returns_false
    (buf : Slice Std.U8) (seq tx_ns session_id : Std.U64)
    (interval_us : Std.U32) (intended_dscp : Std.U8)
    (hshort : buf.length < 34) :
    wire.encode_stamped_v2 buf seq tx_ns session_id interval_us intended_dscp
      ⦃ (ok_flag, buf') => ok_flag = false ∧ buf' = buf ⦄ := by
  unfold wire.encode_stamped_v2
  simp only [wire.V2_HEADER_LEN]
  step*

/-- `decode_stamped_packet` rejects buffers shorter than 20 bytes without panicking. -/
theorem decode_stamped_packet_short_returns_none
    (buf : Slice Std.U8) (hshort : buf.length < 20) :
    wire.decode_stamped_packet buf ⦃ res => res = none ⦄ := by
  unfold wire.decode_stamped_packet
  simp only [wire.HEADER_LEN]
  step*

/-- `decode_stamped_packet` rejects any buffer of length `≥ 20` with invalid magic. -/
theorem decode_stamped_packet_bad_magic_returns_none (buf : Slice Std.U8)
    (hlen : 20 ≤ buf.length)
    (hbad : buf.val[0]! ≠ 83#u8 ∨ buf.val[1]! ≠ 80#u8 ∨ buf.val[2]! ≠ 82#u8 ∨ buf.val[3]! ≠ 75#u8) :
    wire.decode_stamped_packet buf ⦃ res => res = none ⦄ := by
  unfold wire.decode_stamped_packet
  simp only [wire.HEADER_LEN]
  have hnotlt : ¬ (Slice.len buf < 20#usize) := by scalar_tac
  simp only [hnotlt, ↓reduceIte]
  step as ⟨i1, hi1⟩
  have hi1_eq : i1 = buf.val[0]! := by rw [hi1, slice_getElem_eq buf 0 (by omega)]
  by_cases h0 : i1 = 83#u8
  · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨i2, hi2⟩
    have hi2_eq : i2 = buf.val[1]! := by rw [hi2, slice_getElem_eq buf 1 (by omega)]
    by_cases h1 : i2 = 80#u8
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i3, hi3⟩
      have hi3_eq : i3 = buf.val[2]! := by rw [hi3, slice_getElem_eq buf 2 (by omega)]
      by_cases h2 : i3 = 82#u8
      · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        step as ⟨i4, hi4⟩
        have hi4_eq : i4 = buf.val[3]! := by rw [hi4, slice_getElem_eq buf 3 (by omega)]
        have h3 : (i4 != 75#u8) = true := by
          rw [bne_iff_ne]
          rcases hbad with hb | hb | hb | hb
          · exact absurd (hi1_eq.symm.trans h0) hb
          · exact absurd (hi2_eq.symm.trans h1) hb
          · exact absurd (hi3_eq.symm.trans h2) hb
          · rw [hi4_eq]; exact hb
        simp only [h3, ↓reduceIte]
        step*
      · have h2b : (i3 != 82#u8) = true := bne_iff_ne.mpr h2
        simp only [h2b, ↓reduceIte]
        step*
    · have h1b : (i2 != 80#u8) = true := bne_iff_ne.mpr h1
      simp only [h1b, ↓reduceIte]
      step*
  · have h0b : (i1 != 83#u8) = true := bne_iff_ne.mpr h0
    simp only [h0b, ↓reduceIte]
    step*

/-- `decode_stamped_packet` never panics on ANY arbitrary byte slice. -/
theorem decode_stamped_packet_never_panics (buf : Slice Std.U8) :
    wire.decode_stamped_packet buf ⦃ _ => True ⦄ := by
  unfold wire.decode_stamped_packet
  simp only [wire.HEADER_LEN, wire.V2_HEADER_LEN, wire.WIRE_VERSION_V1, wire.WIRE_VERSION_V2, lift]
  by_cases hlt : Slice.len buf < 20#usize
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    step as ⟨i1, _⟩
    by_cases h1 : i1 = 83#u8
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i2, _⟩
      by_cases h2 : i2 = 80#u8
      · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        step as ⟨i3, _⟩
        by_cases h3 : i3 = 82#u8
        · simp only [h3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          step as ⟨i4, _⟩
          by_cases h4 : i4 = 75#u8
          · simp only [h4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            step as ⟨seq, _⟩
            step as ⟨tx_ns, _⟩
            by_cases hv2 : Slice.len buf >= 34#usize
            · simp only [hv2, ↓reduceIte]
              step as ⟨marker, _⟩
              step as ⟨ver, _⟩
              by_cases hveq : ver = 2#u8
              · simp only [hveq, ↓reduceIte]
                step*
              · simp [hveq]
            · simp [hv2]
          · have h4b : (i4 != 75#u8) = true := bne_iff_ne.mpr h4
            simp [h4b]
        · have h3b : (i3 != 82#u8) = true := bne_iff_ne.mpr h3
          simp [h3b]
      · have h2b : (i2 != 80#u8) = true := bne_iff_ne.mpr h2
        simp [h2b]
    · have h1b : (i1 != 83#u8) = true := bne_iff_ne.mpr h1
      simp [h1b]

set_option maxHeartbeats 800000 in
/-- Internal helper spec for `encode_stamped_v2` on buffers `≥ 34` bytes, recording exact
    recovered headers for both `decode_stamped_packet` and legacy `decode_stamped`. -/
private theorem encode_stamped_v2_roundtrip_core
    (buf : Slice Std.U8) (seq tx_ns session_id : Std.U64)
    (interval_us : Std.U32) (intended_dscp : Std.U8)
    (hlen : 34 ≤ buf.length) :
    wire.encode_stamped_v2 buf seq tx_ns session_id interval_us intended_dscp
      ⦃ (ok_flag, buf') =>
        ok_flag = true ∧
        buf'.length = buf.length ∧
        (wire.decode_stamped_packet buf' ⦃ decoded =>
          decoded = some {
            version := wire.WIRE_VERSION_V2,
            seq := seq,
            tx_ns := tx_ns,
            v2 := some {
              flags := wire.V2_FLAGS_NONE,
              session_id := session_id,
              interval_us := interval_us,
              intended_dscp := intended_dscp
            }
          } ⦄) ∧
        (wire.decode_stamped buf' ⦃ legacy =>
          legacy = some { seq := seq, tx_ns := tx_ns } ⦄) ⦄ := by
  unfold wire.encode_stamped_v2
  simp only [wire.V2_HEADER_LEN, wire.V2_VERSION_FLAGS]
  have hnotlt34 : ¬ (Slice.len buf < 34#usize) := by scalar_tac
  simp only [hnotlt34, ↓reduceIte]
  step as ⟨buf1, hbuf1⟩
  step as ⟨buf2, hbuf2⟩
  step as ⟨buf3, hbuf3⟩
  have hbuf3_len : buf3.length = buf.length := by simp [hbuf3, hbuf2, hbuf1]
  step as ⟨buf4, hbuf4⟩
  have hbuf4_len : buf4.length = buf.length := by simp [hbuf4, hbuf3_len]
  step as ⟨buf5, hbuf5_len, hbuf5_pres, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5, hb5_6, hb5_7⟩
  step as ⟨buf6, hbuf6_len, hbuf6_pres, hb6_0, hb6_1, hb6_2, hb6_3, hb6_4, hb6_5, hb6_6, hb6_7⟩
  step as ⟨buf7, hbuf7⟩
  have hbuf7_len : buf7.length = buf.length := by simp [hbuf7, hbuf6_len, hbuf5_len, hbuf4_len]
  step as ⟨buf8, hbuf8_len, hbuf8_pres, hb8_0, hb8_1, hb8_2, hb8_3, hb8_4, hb8_5, hb8_6, hb8_7⟩
  step as ⟨buf9, hbuf9_len, hbuf9_pres, hb9_0, hb9_1, hb9_2, hb9_3⟩
  step as ⟨buf10, hbuf10⟩
  have hbuf10_len : buf10.length = buf.length := by
    simp only [hbuf10, slice_set_len]; omega
  have h0v : (0#usize).val = 0 := by scalar_tac
  have h1v : (1#usize).val = 1 := by scalar_tac
  have h2v : (2#usize).val = 2 := by scalar_tac
  have h3v : (3#usize).val = 3 := by scalar_tac
  have h20v : (20#usize).val = 20 := by scalar_tac
  have h33v : (33#usize).val = 33 := by scalar_tac
  have hbuf10_pres : ∀ j : Nat, j < 33 → buf10.val[j]! = buf9.val[j]! := by
    intro j hj
    rw [hbuf10]
    simp only [Slice.set_val_eq, h33v, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega)]
  have hbuf7_pres : ∀ j : Nat, j < 20 → buf7.val[j]! = buf6.val[j]! := by
    intro j hj
    rw [hbuf7]
    simp only [Slice.set_val_eq, h20v, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega)]
  have hpres_low : ∀ j : Nat, j < 20 → buf10.val[j]! = buf6.val[j]! := by
    intro j hj
    rw [hbuf10_pres j (by omega),
        hbuf9_pres j (by omega) (by left; scalar_tac),
        hbuf8_pres j (by omega) (by left; scalar_tac),
        hbuf7_pres j hj]
  have hm0 : buf10.val[0]! = 83#u8 := by
    rw [hpres_low 0 (by omega),
        hbuf6_pres 0 (by omega) (by left; scalar_tac),
        hbuf5_pres 0 (by omega) (by left; scalar_tac)]
    subst hbuf4 hbuf3 hbuf2 hbuf1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [Slice.length] at hlen ⊢; omega)]
    rfl
  have hm1 : buf10.val[1]! = 80#u8 := by
    rw [hpres_low 1 (by omega),
        hbuf6_pres 1 (by omega) (by left; scalar_tac),
        hbuf5_pres 1 (by omega) (by left; scalar_tac)]
    subst hbuf4 hbuf3 hbuf2 hbuf1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlen ⊢; omega)]
    rfl
  have hm2 : buf10.val[2]! = 82#u8 := by
    rw [hpres_low 2 (by omega),
        hbuf6_pres 2 (by omega) (by left; scalar_tac),
        hbuf5_pres 2 (by omega) (by left; scalar_tac)]
    subst hbuf4 hbuf3 hbuf2 hbuf1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlen ⊢; omega)]
    rfl
  have hm3 : buf10.val[3]! = 75#u8 := by
    rw [hpres_low 3 (by omega),
        hbuf6_pres 3 (by omega) (by left; scalar_tac),
        hbuf5_pres 3 (by omega) (by left; scalar_tac)]
    subst hbuf4 hbuf3 hbuf2 hbuf1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlen ⊢; omega)]
    rfl
  have hm20 : buf10.val[20]! = 32#u8 := by
    rw [hbuf10_pres 20 (by omega),
        hbuf9_pres 20 (by omega) (by left; scalar_tac),
        hbuf8_pres 20 (by omega) (by left; scalar_tac),
        hbuf7]
    simp only [Slice.set_val_eq, h20v, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_set_self (by simp only [Slice.length] at hbuf6_len hbuf5_len hbuf4_len hlen ⊢; omega)]
    rfl
  have hm33 : buf10.val[33]! = intended_dscp := by
    rw [hbuf10]
    simp only [Slice.set_val_eq, h33v, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_set_self (by simp only [Slice.length] at hbuf9_len hbuf8_len hbuf7_len hlen ⊢; omega)]
    rfl
  simp
  refine ⟨hbuf10_len, ?_, ?_⟩
  · unfold wire.decode_stamped_packet
    simp only [wire.HEADER_LEN, wire.V2_HEADER_LEN, wire.WIRE_VERSION_V1, wire.WIRE_VERSION_V2,
      wire.V2_FLAGS_NONE, lift]
    have hnotlt20 : ¬ (Slice.len buf10 < 20#usize) := by scalar_tac
    have hge34 : Slice.len buf10 >= 34#usize := by scalar_tac
    simp only [hnotlt20, ↓reduceIte]
    step as ⟨i1, hi1⟩
    have hi1_eq : i1 = 83#u8 := by rw [hi1, slice_getElem_eq buf10 0 (by omega)]; exact hm0
    simp only [hi1_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨i2, hi2⟩
    have hi2_eq : i2 = 80#u8 := by rw [hi2, slice_getElem_eq buf10 1 (by omega)]; exact hm1
    simp only [hi2_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨i3, hi3⟩
    have hi3_eq : i3 = 82#u8 := by rw [hi3, slice_getElem_eq buf10 2 (by omega)]; exact hm2
    simp only [hi3_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨i4, hi4⟩
    have hi4_eq : i4 = 75#u8 := by rw [hi4, slice_getElem_eq buf10 3 (by omega)]; exact hm3
    simp only [hi4_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨seq', hseq'⟩
    step as ⟨tx_ns', htx_ns'⟩
    simp only [hge34, ↓reduceIte]
    step as ⟨marker, hmarker⟩
    have hmarker_eq : marker = 32#u8 := by rw [hmarker, slice_getElem_eq buf10 20 (by omega)]; exact hm20
    rw [hmarker_eq]
    step as ⟨ver, hver⟩
    have hver_eq : ver = 2#u8 := by scalar_tac
    simp only [hver_eq, ↓reduceIte]
    step as ⟨sid', hsid'⟩
    step as ⟨int', hint'⟩
    step as ⟨dscp', hdscp'⟩
    have hdscp_eq : dscp' = intended_dscp := by
      rw [hdscp', slice_getElem_eq buf10 33 (by omega)]; exact hm33
    have hflags32 : (32#u8 &&& 15#u8) = 0#u8 := by decide
    have hs_eq : seq' = seq := by
      have hbv : seq'.bv = seq.bv := by
        rw [hseq']
        have h4  : buf10.val[4]!  = buf5.val[4]!  := by rw [hpres_low 4  (by omega), hbuf6_pres 4  (by omega) (by left; scalar_tac)]
        have h5  : buf10.val[5]!  = buf5.val[5]!  := by rw [hpres_low 5  (by omega), hbuf6_pres 5  (by omega) (by left; scalar_tac)]
        have h6  : buf10.val[6]!  = buf5.val[6]!  := by rw [hpres_low 6  (by omega), hbuf6_pres 6  (by omega) (by left; scalar_tac)]
        have h7  : buf10.val[7]!  = buf5.val[7]!  := by rw [hpres_low 7  (by omega), hbuf6_pres 7  (by omega) (by left; scalar_tac)]
        have h8  : buf10.val[8]!  = buf5.val[8]!  := by rw [hpres_low 8  (by omega), hbuf6_pres 8  (by omega) (by left; scalar_tac)]
        have h9  : buf10.val[9]!  = buf5.val[9]!  := by rw [hpres_low 9  (by omega), hbuf6_pres 9  (by omega) (by left; scalar_tac)]
        have h10 : buf10.val[10]! = buf5.val[10]! := by rw [hpres_low 10 (by omega), hbuf6_pres 10 (by omega) (by left; scalar_tac)]
        have h11 : buf10.val[11]! = buf5.val[11]! := by rw [hpres_low 11 (by omega), hbuf6_pres 11 (by omega) (by left; scalar_tac)]
        rw [h4, h5, h6, h7, h8, h9, h10, h11, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5, hb5_6, hb5_7]
        exact bv64_be_roundtrip seq.bv
      cases seq'; cases seq; congr 1
    have ht_eq : tx_ns' = tx_ns := by
      have hbv : tx_ns'.bv = tx_ns.bv := by
        rw [htx_ns']
        have h12 : buf10.val[12]! = buf6.val[12]! := hpres_low 12 (by omega)
        have h13 : buf10.val[13]! = buf6.val[13]! := hpres_low 13 (by omega)
        have h14 : buf10.val[14]! = buf6.val[14]! := hpres_low 14 (by omega)
        have h15 : buf10.val[15]! = buf6.val[15]! := hpres_low 15 (by omega)
        have h16 : buf10.val[16]! = buf6.val[16]! := hpres_low 16 (by omega)
        have h17 : buf10.val[17]! = buf6.val[17]! := hpres_low 17 (by omega)
        have h18 : buf10.val[18]! = buf6.val[18]! := hpres_low 18 (by omega)
        have h19 : buf10.val[19]! = buf6.val[19]! := hpres_low 19 (by omega)
        rw [h12, h13, h14, h15, h16, h17, h18, h19, hb6_0, hb6_1, hb6_2, hb6_3, hb6_4, hb6_5, hb6_6, hb6_7]
        exact bv64_be_roundtrip tx_ns.bv
      cases tx_ns'; cases tx_ns; congr 1
    have hsid_eq : sid' = session_id := by
      have hbv : sid'.bv = session_id.bv := by
        rw [hsid']
        have h21 : buf10.val[21]! = buf8.val[21]! := by rw [hbuf10_pres 21 (by omega), hbuf9_pres 21 (by omega) (by left; scalar_tac)]
        have h22 : buf10.val[22]! = buf8.val[22]! := by rw [hbuf10_pres 22 (by omega), hbuf9_pres 22 (by omega) (by left; scalar_tac)]
        have h23 : buf10.val[23]! = buf8.val[23]! := by rw [hbuf10_pres 23 (by omega), hbuf9_pres 23 (by omega) (by left; scalar_tac)]
        have h24 : buf10.val[24]! = buf8.val[24]! := by rw [hbuf10_pres 24 (by omega), hbuf9_pres 24 (by omega) (by left; scalar_tac)]
        have h25 : buf10.val[25]! = buf8.val[25]! := by rw [hbuf10_pres 25 (by omega), hbuf9_pres 25 (by omega) (by left; scalar_tac)]
        have h26 : buf10.val[26]! = buf8.val[26]! := by rw [hbuf10_pres 26 (by omega), hbuf9_pres 26 (by omega) (by left; scalar_tac)]
        have h27 : buf10.val[27]! = buf8.val[27]! := by rw [hbuf10_pres 27 (by omega), hbuf9_pres 27 (by omega) (by left; scalar_tac)]
        have h28 : buf10.val[28]! = buf8.val[28]! := by rw [hbuf10_pres 28 (by omega), hbuf9_pres 28 (by omega) (by left; scalar_tac)]
        rw [h21, h22, h23, h24, h25, h26, h27, h28, hb8_0, hb8_1, hb8_2, hb8_3, hb8_4, hb8_5, hb8_6, hb8_7]
        exact bv64_be_roundtrip session_id.bv
      cases sid'; cases session_id; congr 1
    have hint_eq : int' = interval_us := by
      have hbv : int'.bv = interval_us.bv := by
        rw [hint']
        have h29 : buf10.val[29]! = buf9.val[29]! := hbuf10_pres 29 (by omega)
        have h30 : buf10.val[30]! = buf9.val[30]! := hbuf10_pres 30 (by omega)
        have h31 : buf10.val[31]! = buf9.val[31]! := hbuf10_pres 31 (by omega)
        have h32 : buf10.val[32]! = buf9.val[32]! := hbuf10_pres 32 (by omega)
        rw [h29, h30, h31, h32, hb9_0, hb9_1, hb9_2, hb9_3]
        exact bv32_be_roundtrip interval_us.bv
      cases int'; cases interval_us; congr 1
    simp [hflags32, hs_eq, ht_eq, hsid_eq, hint_eq, hdscp_eq]
  · unfold wire.decode_stamped
    simp only [wire.HEADER_LEN]
    have hnotlt20 : ¬ (Slice.len buf10 < 20#usize) := by scalar_tac
    simp only [hnotlt20, ↓reduceIte]
    step as ⟨l1, hl1⟩
    have hl1_eq : l1 = 83#u8 := by rw [hl1, slice_getElem_eq buf10 0 (by omega)]; exact hm0
    simp only [hl1_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨l2, hl2⟩
    have hl2_eq : l2 = 80#u8 := by rw [hl2, slice_getElem_eq buf10 1 (by omega)]; exact hm1
    simp only [hl2_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨l3, hl3⟩
    have hl3_eq : l3 = 82#u8 := by rw [hl3, slice_getElem_eq buf10 2 (by omega)]; exact hm2
    simp only [hl3_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨l4, hl4⟩
    have hl4_eq : l4 = 75#u8 := by rw [hl4, slice_getElem_eq buf10 3 (by omega)]; exact hm3
    simp only [hl4_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨lseq, hlseq⟩
    step as ⟨ltx, hltx⟩
    have hlseq_eq : lseq = seq := by
      have hbv : lseq.bv = seq.bv := by
        rw [hlseq]
        have h4  : buf10.val[4]!  = buf5.val[4]!  := by rw [hpres_low 4  (by omega), hbuf6_pres 4  (by omega) (by left; scalar_tac)]
        have h5  : buf10.val[5]!  = buf5.val[5]!  := by rw [hpres_low 5  (by omega), hbuf6_pres 5  (by omega) (by left; scalar_tac)]
        have h6  : buf10.val[6]!  = buf5.val[6]!  := by rw [hpres_low 6  (by omega), hbuf6_pres 6  (by omega) (by left; scalar_tac)]
        have h7  : buf10.val[7]!  = buf5.val[7]!  := by rw [hpres_low 7  (by omega), hbuf6_pres 7  (by omega) (by left; scalar_tac)]
        have h8  : buf10.val[8]!  = buf5.val[8]!  := by rw [hpres_low 8  (by omega), hbuf6_pres 8  (by omega) (by left; scalar_tac)]
        have h9  : buf10.val[9]!  = buf5.val[9]!  := by rw [hpres_low 9  (by omega), hbuf6_pres 9  (by omega) (by left; scalar_tac)]
        have h10 : buf10.val[10]! = buf5.val[10]! := by rw [hpres_low 10 (by omega), hbuf6_pres 10 (by omega) (by left; scalar_tac)]
        have h11 : buf10.val[11]! = buf5.val[11]! := by rw [hpres_low 11 (by omega), hbuf6_pres 11 (by omega) (by left; scalar_tac)]
        rw [h4, h5, h6, h7, h8, h9, h10, h11, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5, hb5_6, hb5_7]
        exact bv64_be_roundtrip seq.bv
      cases lseq; cases seq; congr 1
    have hltx_eq : ltx = tx_ns := by
      have hbv : ltx.bv = tx_ns.bv := by
        rw [hltx]
        have h12 : buf10.val[12]! = buf6.val[12]! := hpres_low 12 (by omega)
        have h13 : buf10.val[13]! = buf6.val[13]! := hpres_low 13 (by omega)
        have h14 : buf10.val[14]! = buf6.val[14]! := hpres_low 14 (by omega)
        have h15 : buf10.val[15]! = buf6.val[15]! := hpres_low 15 (by omega)
        have h16 : buf10.val[16]! = buf6.val[16]! := hpres_low 16 (by omega)
        have h17 : buf10.val[17]! = buf6.val[17]! := hpres_low 17 (by omega)
        have h18 : buf10.val[18]! = buf6.val[18]! := hpres_low 18 (by omega)
        have h19 : buf10.val[19]! = buf6.val[19]! := hpres_low 19 (by omega)
        rw [h12, h13, h14, h15, h16, h17, h18, h19, hb6_0, hb6_1, hb6_2, hb6_3, hb6_4, hb6_5, hb6_6, hb6_7]
        exact bv64_be_roundtrip tx_ns.bv
      cases ltx; cases tx_ns; congr 1
    simp [hlseq_eq, hltx_eq]

/-- End-to-end byte-level v2 wire round-trip and v1 backward-compatibility theorem:
    for ANY buffer with `buf.length ≥ 34` and ANY `seq, tx_ns, session_id : U64`,
    `interval_us : U32`, `intended_dscp : U8`:
    1. `encode_stamped_v2` succeeds without panicking and preserves slice length.
    2. `decode_stamped_packet` recovers the exact v2 header and metadata (`flags = 0`).
    3. Legacy `decode_stamped` simultaneously recovers `{ seq, tx_ns }` identically. -/
theorem encode_decode_stamped_v2_roundtrip
    (buf : Slice Std.U8) (seq tx_ns session_id : Std.U64)
    (interval_us : Std.U32) (intended_dscp : Std.U8)
    (hlen : 34 ≤ buf.length) :
    (do
      let (ok_flag, buf') ←
        wire.encode_stamped_v2 buf seq tx_ns session_id interval_us intended_dscp
      let decoded ← wire.decode_stamped_packet buf'
      let legacy ← wire.decode_stamped buf'
      ok (ok_flag, buf'.length, decoded, legacy))
    ⦃ (ok_flag, len', decoded, legacy) =>
      ok_flag = true ∧
      len' = buf.length ∧
      decoded = some {
        version := wire.WIRE_VERSION_V2,
        seq := seq,
        tx_ns := tx_ns,
        v2 := some {
          flags := wire.V2_FLAGS_NONE,
          session_id := session_id,
          interval_us := interval_us,
          intended_dscp := intended_dscp
        }
      } ∧
      legacy = some { seq := seq, tx_ns := tx_ns } ⦄ := by
  have hcore := encode_stamped_v2_roundtrip_core buf seq tx_ns session_id interval_us intended_dscp hlen
  step with hcore as ⟨ok_flag, buf', hok, hlen', hdec, hleg⟩
  step with hdec as ⟨decoded, hdecoded⟩
  step with hleg as ⟨legacy, hlegacy⟩
  simp [hok, hlen', hdecoded, hlegacy]

/-- `encode_stamped_auto` on a short buffer (`< 20` bytes) returns `(0, buf)` without mutating. -/
theorem encode_stamped_auto_short_returns_zero
    (buf : Slice Std.U8) (seq tx_ns session_id : Std.U64)
    (interval_us : Std.U32) (intended_dscp : Std.U8)
    (hshort : buf.length < 20) :
    wire.encode_stamped_auto buf seq tx_ns session_id interval_us intended_dscp
      ⦃ (ver, buf') => ver = 0#u8 ∧ buf' = buf ⦄ := by
  unfold wire.encode_stamped_auto
  have hv2 := encode_stamped_v2_short_returns_false buf seq tx_ns session_id interval_us intended_dscp (by omega)
  step with hv2 as ⟨ok2, buf1, hok2, hbuf1⟩
  rw [hok2, hbuf1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hv1 := encode_stamped_short_returns_false buf seq tx_ns hshort
  step with hv1 as ⟨ok1, buf2, hok1, hbuf2⟩
  rw [hok1, hbuf2]
  simp

private theorem encode_stamped_auto_v1_core
    (buf : Slice Std.U8) (seq tx_ns session_id : Std.U64)
    (interval_us : Std.U32) (intended_dscp : Std.U8)
    (hlo : 20 ≤ buf.length) (hhi : buf.length < 34) :
    wire.encode_stamped_auto buf seq tx_ns session_id interval_us intended_dscp
      ⦃ (ver, buf') =>
        ver = wire.WIRE_VERSION_V1 ∧
        buf'.length = buf.length ∧
        wire.decode_stamped_packet buf' ⦃ decoded =>
          decoded = some {
            version := wire.WIRE_VERSION_V1,
            seq := seq,
            tx_ns := tx_ns,
            v2 := none
          } ⦄ ⦄ := by
  unfold wire.encode_stamped_auto
  have hv2 := encode_stamped_v2_short_returns_false buf seq tx_ns session_id interval_us intended_dscp hhi
  step with hv2 as ⟨ok2, buf1, hok2, hbuf1⟩
  rw [hok2, hbuf1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold wire.encode_stamped
  simp only [wire.HEADER_LEN]
  have hnotlt : ¬ (Slice.len buf < 20#usize) := by scalar_tac
  simp only [hnotlt, ↓reduceIte]
  step as ⟨b1, hb1⟩
  step as ⟨b2, hb2⟩
  step as ⟨b3, hb3⟩
  have hb3_len : b3.length = buf.length := by simp [hb3, hb2, hb1]
  step as ⟨b4, hb4⟩
  have hb4_len : b4.length = buf.length := by simp [hb4, hb3_len]
  step as ⟨b5, hb5_len, hb5_pres, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5, hb5_6, hb5_7⟩
  step as ⟨b6, hb6_len, hb6_pres, hb6_0, hb6_1, hb6_2, hb6_3, hb6_4, hb6_5, hb6_6, hb6_7⟩
  have hb6_len' : b6.length = buf.length := by omega
  simp
  refine ⟨hb6_len', ?_⟩
  unfold wire.decode_stamped_packet
  simp only [wire.HEADER_LEN, wire.V2_HEADER_LEN, wire.WIRE_VERSION_V1]
  have hnotlt6 : ¬ (Slice.len b6 < 20#usize) := by scalar_tac
  have hnotge34 : ¬ (Slice.len b6 >= 34#usize) := by scalar_tac
  simp only [hnotlt6, ↓reduceIte]
  have h0v : (0#usize).val = 0 := by scalar_tac
  have h1v : (1#usize).val = 1 := by scalar_tac
  have h2v : (2#usize).val = 2 := by scalar_tac
  have h3v : (3#usize).val = 3 := by scalar_tac
  have hm0 : b6.val[0]! = 83#u8 := by
    rw [hb6_pres 0 (by omega) (by left; scalar_tac),
        hb5_pres 0 (by omega) (by left; scalar_tac)]
    subst hb4 hb3 hb2 hb1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [Slice.length] at hlo ⊢; omega)]
    rfl
  have hm1 : b6.val[1]! = 80#u8 := by
    rw [hb6_pres 1 (by omega) (by left; scalar_tac),
        hb5_pres 1 (by omega) (by left; scalar_tac)]
    subst hb4 hb3 hb2 hb1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlo ⊢; omega)]
    rfl
  have hm2 : b6.val[2]! = 82#u8 := by
    rw [hb6_pres 2 (by omega) (by left; scalar_tac),
        hb5_pres 2 (by omega) (by left; scalar_tac)]
    subst hb4 hb3 hb2 hb1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlo ⊢; omega)]
    rfl
  have hm3 : b6.val[3]! = 75#u8 := by
    rw [hb6_pres 3 (by omega) (by left; scalar_tac),
        hb5_pres 3 (by omega) (by left; scalar_tac)]
    subst hb4 hb3 hb2 hb1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlo ⊢; omega)]
    rfl
  step as ⟨i1, hi1⟩
  have hi1_eq : i1 = 83#u8 := by rw [hi1, slice_getElem_eq b6 0 (by omega)]; exact hm0
  simp only [hi1_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨i2, hi2⟩
  have hi2_eq : i2 = 80#u8 := by rw [hi2, slice_getElem_eq b6 1 (by omega)]; exact hm1
  simp only [hi2_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨i3, hi3⟩
  have hi3_eq : i3 = 82#u8 := by rw [hi3, slice_getElem_eq b6 2 (by omega)]; exact hm2
  simp only [hi3_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨i4, hi4⟩
  have hi4_eq : i4 = 75#u8 := by rw [hi4, slice_getElem_eq b6 3 (by omega)]; exact hm3
  simp only [hi4_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨seq', hseq'⟩
  step as ⟨tx_ns', htx_ns'⟩
  simp [hnotge34]
  have hs_eq : seq' = seq := by
    have hbv : seq'.bv = seq.bv := by
      rw [hseq']
      have h4  : b6.val[4]!  = b5.val[4]!  := hb6_pres 4  (by omega) (by left; scalar_tac)
      have h5  : b6.val[5]!  = b5.val[5]!  := hb6_pres 5  (by omega) (by left; scalar_tac)
      have h6  : b6.val[6]!  = b5.val[6]!  := hb6_pres 6  (by omega) (by left; scalar_tac)
      have h7  : b6.val[7]!  = b5.val[7]!  := hb6_pres 7  (by omega) (by left; scalar_tac)
      have h8  : b6.val[8]!  = b5.val[8]!  := hb6_pres 8  (by omega) (by left; scalar_tac)
      have h9  : b6.val[9]!  = b5.val[9]!  := hb6_pres 9  (by omega) (by left; scalar_tac)
      have h10 : b6.val[10]! = b5.val[10]! := hb6_pres 10 (by omega) (by left; scalar_tac)
      have h11 : b6.val[11]! = b5.val[11]! := hb6_pres 11 (by omega) (by left; scalar_tac)
      rw [h4, h5, h6, h7, h8, h9, h10, h11, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5, hb5_6, hb5_7]
      exact bv64_be_roundtrip seq.bv
    cases seq'; cases seq; congr 1
  have ht_eq : tx_ns' = tx_ns := by
    have hbv : tx_ns'.bv = tx_ns.bv := by
      rw [htx_ns', hb6_0, hb6_1, hb6_2, hb6_3, hb6_4, hb6_5, hb6_6, hb6_7]
      exact bv64_be_roundtrip tx_ns.bv
    cases tx_ns'; cases tx_ns; congr 1
  exact ⟨hs_eq, ht_eq⟩

/-- `encode_stamped_auto` on a `20..33`-byte buffer falls back cleanly to v1 (`WIRE_VERSION_V1`)
    and round-trips through `decode_stamped_packet` with `v2 = none`. -/
theorem encode_stamped_auto_v1_fallback_roundtrip
    (buf : Slice Std.U8) (seq tx_ns session_id : Std.U64)
    (interval_us : Std.U32) (intended_dscp : Std.U8)
    (hlo : 20 ≤ buf.length) (hhi : buf.length < 34) :
    (do
      let (ver, buf') ←
        wire.encode_stamped_auto buf seq tx_ns session_id interval_us intended_dscp
      let decoded ← wire.decode_stamped_packet buf'
      ok (ver, buf'.length, decoded))
    ⦃ (ver, len', decoded) =>
      ver = wire.WIRE_VERSION_V1 ∧
      len' = buf.length ∧
      decoded = some {
        version := wire.WIRE_VERSION_V1,
        seq := seq,
        tx_ns := tx_ns,
        v2 := none
      } ⦄ := by
  have hcore := encode_stamped_auto_v1_core buf seq tx_ns session_id interval_us intended_dscp hlo hhi
  step with hcore as ⟨ver, buf', hver, hlen', hdec⟩
  step with hdec as ⟨decoded, hdecoded⟩
  simp [hver, hlen', hdecoded]

private theorem encode_stamped_auto_v2_core
    (buf : Slice Std.U8) (seq tx_ns session_id : Std.U64)
    (interval_us : Std.U32) (intended_dscp : Std.U8)
    (hlen : 34 ≤ buf.length) :
    wire.encode_stamped_auto buf seq tx_ns session_id interval_us intended_dscp
      ⦃ (ver, buf') =>
        ver = wire.WIRE_VERSION_V2 ∧
        buf'.length = buf.length ∧
        wire.decode_stamped_packet buf' ⦃ decoded =>
          decoded = some {
            version := wire.WIRE_VERSION_V2,
            seq := seq,
            tx_ns := tx_ns,
            v2 := some {
              flags := wire.V2_FLAGS_NONE,
              session_id := session_id,
              interval_us := interval_us,
              intended_dscp := intended_dscp
            }
          } ⦄ ⦄ := by
  unfold wire.encode_stamped_auto
  have hcore := encode_stamped_v2_roundtrip_core buf seq tx_ns session_id interval_us intended_dscp hlen
  step with hcore as ⟨ok_flag, buf', hok, hlen', hdec, _⟩
  rw [hok]
  simp [hlen', hdec]

/-- `encode_stamped_auto` on a `≥ 34`-byte buffer selects v2 (`WIRE_VERSION_V2`) and
    round-trips identically through `decode_stamped_packet`. -/
theorem encode_stamped_auto_v2_roundtrip
    (buf : Slice Std.U8) (seq tx_ns session_id : Std.U64)
    (interval_us : Std.U32) (intended_dscp : Std.U8)
    (hlen : 34 ≤ buf.length) :
    (do
      let (ver, buf') ←
        wire.encode_stamped_auto buf seq tx_ns session_id interval_us intended_dscp
      let decoded ← wire.decode_stamped_packet buf'
      ok (ver, buf'.length, decoded))
    ⦃ (ver, len', decoded) =>
      ver = wire.WIRE_VERSION_V2 ∧
      len' = buf.length ∧
      decoded = some {
        version := wire.WIRE_VERSION_V2,
        seq := seq,
        tx_ns := tx_ns,
        v2 := some {
          flags := wire.V2_FLAGS_NONE,
          session_id := session_id,
          interval_us := interval_us,
          intended_dscp := intended_dscp
        }
      } ⦄ := by
  have hcore := encode_stamped_auto_v2_core buf seq tx_ns session_id interval_us intended_dscp hlen
  step with hcore as ⟨ver, buf', hver, hlen', hdec⟩
  step with hdec as ⟨decoded, hdecoded⟩
  simp [hver, hlen', hdecoded]

/-- Legacy 41-byte (or any `≥ 34`-byte) v1 packets with zero padding at byte 20 decode
    unambiguously as v1 (`version = 1`, `v2 = none`) via `decode_stamped_packet`. -/
theorem decode_stamped_packet_v1_zero_padded_fallback
    (buf : Slice Std.U8) (seq tx_ns : Std.U64)
    (hlen : 34 ≤ buf.length) (hpad20 : buf.val[20]! = 0#u8) :
    (do
      let (ok_flag, buf') ← wire.encode_stamped buf seq tx_ns
      let decoded ← wire.decode_stamped_packet buf'
      ok (ok_flag, decoded))
    ⦃ (ok_flag, decoded) =>
      ok_flag = true ∧
      decoded = some {
        version := wire.WIRE_VERSION_V1,
        seq := seq,
        tx_ns := tx_ns,
        v2 := none
      } ⦄ := by
  unfold wire.encode_stamped wire.decode_stamped_packet
  simp only [wire.HEADER_LEN, wire.V2_HEADER_LEN, wire.WIRE_VERSION_V1, wire.WIRE_VERSION_V2]
  have hnotlt : ¬ (Slice.len buf < 20#usize) := by scalar_tac
  simp only [hnotlt, ↓reduceIte]
  step as ⟨b1, hb1⟩
  step as ⟨b2, hb2⟩
  step as ⟨b3, hb3⟩
  have hb3_len : b3.length = buf.length := by simp [hb3, hb2, hb1]
  step as ⟨b4, hb4⟩
  have hb4_len : b4.length = buf.length := by simp [hb4, hb3_len]
  step as ⟨b5, hb5_len, hb5_pres, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5, hb5_6, hb5_7⟩
  step as ⟨b6, hb6_len, hb6_pres, hb6_0, hb6_1, hb6_2, hb6_3, hb6_4, hb6_5, hb6_6, hb6_7⟩
  have hb6_len' : b6.length = buf.length := by omega
  have hnotlt6 : ¬ (Slice.len b6 < 20#usize) := by scalar_tac
  have hge34 : Slice.len b6 >= 34#usize := by scalar_tac
  simp only [hnotlt6, ↓reduceIte]
  have h0v : (0#usize).val = 0 := by scalar_tac
  have h1v : (1#usize).val = 1 := by scalar_tac
  have h2v : (2#usize).val = 2 := by scalar_tac
  have h3v : (3#usize).val = 3 := by scalar_tac
  have hm0 : b6.val[0]! = 83#u8 := by
    rw [hb6_pres 0 (by omega) (by left; scalar_tac),
        hb5_pres 0 (by omega) (by left; scalar_tac)]
    subst hb4 hb3 hb2 hb1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [Slice.length] at hlen ⊢; omega)]
    rfl
  have hm1 : b6.val[1]! = 80#u8 := by
    rw [hb6_pres 1 (by omega) (by left; scalar_tac),
        hb5_pres 1 (by omega) (by left; scalar_tac)]
    subst hb4 hb3 hb2 hb1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlen ⊢; omega)]
    rfl
  have hm2 : b6.val[2]! = 82#u8 := by
    rw [hb6_pres 2 (by omega) (by left; scalar_tac),
        hb5_pres 2 (by omega) (by left; scalar_tac)]
    subst hb4 hb3 hb2 hb1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlen ⊢; omega)]
    rfl
  have hm3 : b6.val[3]! = 75#u8 := by
    rw [hb6_pres 3 (by omega) (by left; scalar_tac),
        hb5_pres 3 (by omega) (by left; scalar_tac)]
    subst hb4 hb3 hb2 hb1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_set_self (by simp only [List.length_set, Slice.length] at hlen ⊢; omega)]
    rfl
  have hm20 : b6.val[20]! = 0#u8 := by
    rw [hb6_pres 20 (by omega) (by right; scalar_tac),
        hb5_pres 20 (by omega) (by right; scalar_tac)]
    subst hb4 hb3 hb2 hb1
    simp only [Slice.set_val_eq, h0v, h1v, h2v, h3v, List.getElem!_eq_getElem?_getD]
    repeat rw [List.getElem?_set_ne (by omega)]
    simpa [List.getElem!_eq_getElem?_getD] using hpad20
  step as ⟨i1, hi1⟩
  have hi1_eq : i1 = 83#u8 := by rw [hi1, slice_getElem_eq b6 0 (by omega)]; exact hm0
  simp only [hi1_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨i2, hi2⟩
  have hi2_eq : i2 = 80#u8 := by rw [hi2, slice_getElem_eq b6 1 (by omega)]; exact hm1
  simp only [hi2_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨i3, hi3⟩
  have hi3_eq : i3 = 82#u8 := by rw [hi3, slice_getElem_eq b6 2 (by omega)]; exact hm2
  simp only [hi3_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨i4, hi4⟩
  have hi4_eq : i4 = 75#u8 := by rw [hi4, slice_getElem_eq b6 3 (by omega)]; exact hm3
  simp only [hi4_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨seq', hseq'⟩
  step as ⟨tx_ns', htx_ns'⟩
  simp only [hge34, ↓reduceIte]
  step as ⟨marker, hmarker⟩
  have hmarker_eq : marker = 0#u8 := by rw [hmarker, slice_getElem_eq b6 20 (by omega)]; exact hm20
  rw [hmarker_eq]
  step as ⟨ver, hver⟩
  have hne : ¬ (ver = 2#u8) := by scalar_tac
  simp [hne]
  have hs_eq : seq' = seq := by
    have hbv : seq'.bv = seq.bv := by
      rw [hseq']
      have h4  : b6.val[4]!  = b5.val[4]!  := hb6_pres 4  (by omega) (by left; scalar_tac)
      have h5  : b6.val[5]!  = b5.val[5]!  := hb6_pres 5  (by omega) (by left; scalar_tac)
      have h6  : b6.val[6]!  = b5.val[6]!  := hb6_pres 6  (by omega) (by left; scalar_tac)
      have h7  : b6.val[7]!  = b5.val[7]!  := hb6_pres 7  (by omega) (by left; scalar_tac)
      have h8  : b6.val[8]!  = b5.val[8]!  := hb6_pres 8  (by omega) (by left; scalar_tac)
      have h9  : b6.val[9]!  = b5.val[9]!  := hb6_pres 9  (by omega) (by left; scalar_tac)
      have h10 : b6.val[10]! = b5.val[10]! := hb6_pres 10 (by omega) (by left; scalar_tac)
      have h11 : b6.val[11]! = b5.val[11]! := hb6_pres 11 (by omega) (by left; scalar_tac)
      rw [h4, h5, h6, h7, h8, h9, h10, h11, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5, hb5_6, hb5_7]
      exact bv64_be_roundtrip seq.bv
    cases seq'; cases seq; congr 1
  have ht_eq : tx_ns' = tx_ns := by
    have hbv : tx_ns'.bv = tx_ns.bv := by
      rw [htx_ns', hb6_0, hb6_1, hb6_2, hb6_3, hb6_4, hb6_5, hb6_6, hb6_7]
      exact bv64_be_roundtrip tx_ns.bv
    cases tx_ns'; cases tx_ns; congr 1
  rw [hs_eq, ht_eq]
  exact ⟨rfl, rfl⟩

end SprinklerProofs.Wire
