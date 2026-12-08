import Aeneas
import SprinklerCore

/-!
# Verified Histogram Proofs (against Aeneas-extracted `sprinkler_core::histogram`)

Proves panic-freedom and strict array-bounds safety (`bucket_index us < 770` for ALL `u64` inputs,
and `GapHistogram.record_ns` never panics or overflows) directly on the Rust MIR extracted
from `crates/sprinkler-core/src/histogram.rs`.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Histogram

private theorem cast_usize_val_le (x : Std.U64) :
    (UScalar.cast UScalarTy.Usize x).val ≤ x.val := by
  simp only [UScalar.cast, UScalar.val, BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_le _ _

@[step]
theorem bucket_index_in_bounds (us : Std.U64) :
    histogram.bucket_index us ⦃ idx => idx.val < 770 ⦄ := by
  unfold histogram.bucket_index
  simp only [histogram.HIST_LEN]
  step*
  all_goals
    have := cast_usize_val_le ‹Std.U64›
    scalar_tac

@[step]
theorem record_ns_panic_free (h : histogram.GapHistogram) (gap_ns : Std.U64) :
    histogram.GapHistogram.record_ns h gap_ns ⦃ h' =>
      h'.total = h.total.saturating_add 1#u64 ⦄ := by
  unfold histogram.GapHistogram.record_ns
  simp only [core.num.U64.saturating_add, lift]
  step*

private theorem cast_usize_val_eq (x : Std.U64) (hlt : x.val < 770) :
    (UScalar.cast UScalarTy.Usize x).val = x.val := by
  simp only [UScalar.cast, UScalar.val, BitVec.zeroExtend, BitVec.toNat_setWidth] at hlt ⊢
  apply Nat.mod_eq_of_lt
  have hbits : 32 ≤ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) hbits
  omega

/-- Exact piecewise-linear formula for `bucket_index`. -/
theorem bucket_index_spec (us : Std.U64) :
    histogram.bucket_index us ⦃ idx =>
      idx.val =
        if us.val < 5000 then us.val / 10
        else if us.val < 20000 then 500 + (us.val - 5000) / 100
        else if us.val < 100000 then 650 + (us.val - 20000) / 1000
        else if us.val < 4000000 then 730 + (us.val - 100000) / 100000
        else 769 ⦄ := by
  unfold histogram.bucket_index
  simp only [histogram.HIST_LEN]
  step*
  all_goals
    have hcast := cast_usize_val_eq ‹Std.U64› (by scalar_tac)
    try split_ifs
    all_goals scalar_tac

/-- `bucket_index` is monotonically non-decreasing across all `u64` microsecond values. -/
theorem bucket_index_monotone (a b : Std.U64) (hle : a.val ≤ b.val) :
    (do
      let ia ← histogram.bucket_index a
      let ib ← histogram.bucket_index b
      ok (ia, ib)) ⦃ (ia, ib) => ia.val ≤ ib.val ⦄ := by
  step with bucket_index_spec as ⟨ia, hia⟩
  step with bucket_index_spec as ⟨ib, hib⟩
  rw [hia, hib]
  split_ifs <;> omega

theorem bucket_upper_us_overflow_none (idx : Std.Usize) (hge : idx.val ≥ 769) :
    histogram.bucket_upper_us idx ⦃ res => res = none ⦄ := by
  unfold histogram.bucket_upper_us
  simp only [histogram.HIST_LEN]
  step*

end SprinklerProofs.Histogram
