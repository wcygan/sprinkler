import Aeneas
import SprinklerCore

/-!
# Verified UTC Calendar Proofs (against Aeneas-extracted `sprinkler_core::time`)

Verifies Howard Hinnant's `civil_from_days` and `unix_ns_to_utc_parts`
directly on the Rust MIR extracted from `crates/sprinkler-core/src/time.rs`.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Time

private theorem i64_to_u64_hcast_val (x : Std.I64) (hnn : 0 ≤ x.val) :
    (IScalar.hcast UScalarTy.U64 x).val = x.val.toNat := by
  have hlt : x.val < 2 ^ 63 := x.hBounds.2
  simp only [IScalar.hcast, IScalar.val, UScalar.val, BitVec.signExtend, UScalarTy.numBits] at hnn hlt ⊢
  rw [BitVec.toNat_ofInt]
  omega

private theorem u64_to_i64_hcast_val (x : Std.U64) (hlt : x.val < 2 ^ 63) :
    (UScalar.hcast IScalarTy.I64 x).val = (x.val : Int) := by
  have hlt' : x.bv.toNat < 2 ^ 63 := hlt
  simp only [UScalar.hcast, IScalar.val, UScalar.val, BitVec.zeroExtend, IScalarTy.numBits]
  rw [BitVec.toInt_eq_toNat_of_lt]
  · simp
  · simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.bv.toNat < 2 ^ 64)]
    omega

private theorem u64_to_u32_cast_val (x : Std.U64) (hlt : x.val < 2 ^ 32) :
    (UScalar.cast UScalarTy.U32 x).val = x.val := by
  simp only [UScalar.cast, UScalar.val, BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt hlt

private theorem hinnant_yoe_doy_bounds (doe : Nat) (hdoe : doe ≤ 146096) :
    let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
    let ydays := 365 * yoe + yoe / 4 - yoe / 100
    yoe ≤ 399 ∧ ydays ≤ doe ∧ doe - ydays ≤ 365 := by
  dsimp only
  set yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  have hyoe_le : yoe ≤ 399 := by omega
  have h1 : yoe / 4 - yoe / 100 ≤ doe / 1460 - doe / 36524 + doe / 146096 := by
    by_cases hc1 : doe < 36524
    · have : yoe ≤ 99 := by omega
      have : 1460 * (yoe / 4) ≤ doe := by omega
      omega
    · by_cases hc2 : doe < 73048
      · have : yoe ≤ 199 := by omega
        have : 100 ≤ yoe := by omega
        have : 1460 * (yoe / 4) ≤ doe := by omega
        omega
      · by_cases hc3 : doe < 109572
        · have : yoe ≤ 299 := by omega
          have : 200 ≤ yoe := by omega
          have : 1460 * (yoe / 4) ≤ doe := by omega
          omega
        · by_cases hc4 : doe < 146096
          · have : 300 ≤ yoe := by omega
            have : 1460 * (yoe / 4) ≤ doe := by omega
            omega
          · have : doe = 146096 := by omega
            subst this; decide
  have h2 : doe / 1460 - doe / 36524 + doe / 146096 ≤ yoe / 4 - yoe / 100 + 1 := by
    by_cases hc1 : doe < 36524
    · have : yoe ≤ 99 := by omega
      have : doe / 1460 ≤ 25 := by omega
      have : doe < 1460 * (yoe / 4 + 2) := by omega
      omega
    · by_cases hc2 : doe < 73048
      · have : 100 ≤ yoe ∧ yoe ≤ 199 := by omega
        have : doe / 1460 ≤ 50 := by omega
        have : doe < 1460 * (yoe / 4 + 2) := by omega
        omega
      · by_cases hc3 : doe < 109572
        · have : 200 ≤ yoe ∧ yoe ≤ 299 := by omega
          have : doe / 1460 ≤ 75 := by omega
          have : doe < 1460 * (yoe / 4 + 2) := by omega
          omega
        · by_cases hc4 : doe < 146096
          · have : 300 ≤ yoe := by omega
            have : doe / 1460 ≤ 100 := by omega
            have : doe < 1460 * (yoe / 4 + 2) := by omega
            omega
          · have : doe = 146096 := by omega
            subst this; decide
  omega

/-- `civil_from_days` never panics for any non-negative day count up to 3,000,000 (~year 10,183)
    and always produces a valid month (`1..=12`) and day (`1..=31`). -/
@[step]
theorem civil_from_days_valid_range (days : Std.I64)
    (hlo : 0 ≤ days.val) (hhi : days.val ≤ 3_000_000) :
    time.civil_from_days days ⦃ d => 1 ≤ d.month.val ∧ d.month.val ≤ 12 ∧ 1 ≤ d.day.val ∧ d.day.val ≤ 31 ⦄ := by
  unfold time.civil_from_days
  simp only [lift]
  step as ⟨z, hz⟩
  have hznn : z ≥ 0#i64 := by scalar_tac
  simp only [hznn, ↓reduceIte]
  step as ⟨era, hera⟩
  have hera_ediv : era.val = z.val / 146097 := by
    rw [hera, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1_nn : 0 ≤ i1.val := by omega
  have hdoe_val : (IScalar.hcast UScalarTy.U64 i1).val = i1.val.toNat :=
    i64_to_u64_hcast_val i1 hi1_nn
  have hdoe_le : (IScalar.hcast UScalarTy.U64 i1).val ≤ 146096 := by omega
  generalize IScalar.hcast UScalarTy.U64 i1 = doe at hdoe_val hdoe_le ⊢
  have hhin := hinnant_yoe_doy_bounds doe.val hdoe_le
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨yoe, hyoe⟩
  have hyoe_eq : yoe.val = (doe.val - doe.val / 1460 + doe.val / 36524 - doe.val / 146096) / 365 := by omega
  have hyoe_le : yoe.val ≤ 399 := by rw [hyoe_eq]; exact hhin.1
  have hi8_val : (UScalar.hcast IScalarTy.I64 yoe).val = (yoe.val : Int) :=
    u64_to_i64_hcast_val yoe (by omega)
  step as ⟨i9, hi9⟩
  step as ⟨y, hy⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  have hi14_eq : i14.val = 365 * yoe.val + yoe.val / 4 - yoe.val / 100 := by omega
  have hdoy_ge : i14.val ≤ doe.val := by rw [hi14_eq, hyoe_eq]; exact hhin.2.1
  step as ⟨doy, hdoy⟩
  have hdoy_le : doy.val ≤ 365 := by
    have := hhin.2.2
    rw [← hyoe_eq, ← hi14_eq] at this
    omega
  step as ⟨i15, hi15⟩
  step as ⟨i16, hi16⟩
  step as ⟨mp, hmp⟩
  have hmp_le : mp.val ≤ 11 := by omega
  step as ⟨i17, hi17⟩
  step as ⟨i18, hi18⟩
  step as ⟨i19, hi19⟩
  step as ⟨i20, hi20⟩
  step as ⟨d, hd⟩
  have hd_lo : 1 ≤ d.val := by omega
  have hd_hi : d.val ≤ 31 := by omega
  by_cases hmp_lt : mp < 10#u64
  · have hmp_lt' : mp.val < 10 := by scalar_tac
    simp only [hmp_lt, ↓reduceIte]
    step as ⟨m, hm⟩
    have hm_gt : ¬ (m ≤ 2#u64) := by scalar_tac
    simp only [hm_gt, ↓reduceIte]
    step*
    rw [u64_to_u32_cast_val m (by omega), u64_to_u32_cast_val d (by omega)]
    omega
  · have hmp_ge' : 10 ≤ mp.val := by scalar_tac
    simp only [hmp_lt, ↓reduceIte]
    step as ⟨m, hm⟩
    have hm_le : m ≤ 2#u64 := by scalar_tac
    simp only [hm_le, ↓reduceIte]
    step as ⟨year, hyear⟩
    rw [u64_to_u32_cast_val m (by omega), u64_to_u32_cast_val d (by omega)]
    omega

/-- `unix_ns_to_utc_parts` never panics for ANY `u64` nanosecond timestamp
    and always produces valid calendar and wall-clock fields. -/
theorem unix_ns_to_utc_parts_valid (unix_ns : Std.U64) :
    time.unix_ns_to_utc_parts unix_ns ⦃ u =>
      1 ≤ u.month.val ∧ u.month.val ≤ 12 ∧
      1 ≤ u.day.val ∧ u.day.val ≤ 31 ∧
      u.hour.val < 24 ∧ u.minute.val < 60 ∧ u.second.val < 60 ∧
      u.subsec_ns.val < 1_000_000_000 ⦄ := by
  unfold time.unix_ns_to_utc_parts
  simp only [lift]
  step as ⟨total_secs, hts⟩
  step as ⟨subsec_ns, hsub⟩
  step as ⟨days_u64, hdu⟩
  have hdu_le : days_u64.val ≤ 3_000_000 := by
    have hmax : unix_ns.val < 2 ^ 64 := unix_ns.hBounds
    omega
  have hdays_val : (UScalar.hcast IScalarTy.I64 days_u64).val = (days_u64.val : Int) :=
    u64_to_i64_hcast_val days_u64 (by omega)
  step as ⟨rem_secs, hrem⟩
  step as ⟨hour, hhr⟩
  step as ⟨i1, hi1⟩
  step as ⟨minute, hmin⟩
  step as ⟨second, hsec⟩
  step as ⟨date, hdate⟩
  omega

end SprinklerProofs.Time
