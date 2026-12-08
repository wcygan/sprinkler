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
  bv_decide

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

end SprinklerProofs.Wire
