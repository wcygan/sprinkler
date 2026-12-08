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

theorem bucket_upper_us_overflow_none (idx : Std.Usize) (hge : idx.val ≥ 769) :
    histogram.bucket_upper_us idx ⦃ res => res = none ⦄ := by
  unfold histogram.bucket_upper_us
  simp only [histogram.HIST_LEN]
  step*

end SprinklerProofs.Histogram
