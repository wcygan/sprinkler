import Aeneas
import SprinklerCore

/-!
# Verified Bimodal Classifier, Cooldown Deduplication & Sawtooth Verifier Proofs
(against Aeneas-extracted `sprinkler_core::bimodal`)

Proves:
1. Bimodal band partitioning (disjointness & exhaustiveness of `classify_hold_us`).
2. Passive-watcher dedup cooldown monotonicity (`should_bookmark` never double-bookmarks
   within the cooldown window and rejects holds below threshold).
3. Sawtooth buffering drain-window bounds (`verify_sawtooth_pair_us`,
   `SawtoothVerifierCore::observe`, `drain_window_us`, `is_zero_loss_sawtooth`).
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Bimodal

/-- Band partitioning of `classify_hold_us` when `void_low_us ≤ type_b_threshold_us`:
    the three delay bands `[0, void_low_us)`, `[void_low_us, type_b_threshold_us)`, and
    `[type_b_threshold_us, ∞)` are mutually disjoint and exhaustive. -/
theorem classify_hold_partition
    (peak_us type_b_threshold_us void_low_us : Std.U64)
    (hord : void_low_us.val ≤ type_b_threshold_us.val) :
    bimodal.classify_hold_us peak_us type_b_threshold_us void_low_us ⦃ c =>
      (c = .TypeA ↔ peak_us.val < void_low_us.val) ∧
      (c = .BimodalVoid ↔ void_low_us.val ≤ peak_us.val ∧ peak_us.val < type_b_threshold_us.val) ∧
      (c = .TypeB ↔ type_b_threshold_us.val ≤ peak_us.val) ⦄ := by
  unfold bimodal.classify_hold_us
  by_cases h1 : peak_us >= type_b_threshold_us
  · have hge : type_b_threshold_us.val ≤ peak_us.val := by scalar_tac
    simp [h1]
    omega
  · have hlt1 : peak_us.val < type_b_threshold_us.val := by scalar_tac
    by_cases h2 : peak_us >= void_low_us
    · have hge2 : void_low_us.val ≤ peak_us.val := by scalar_tac
      simp [h1, h2]
      omega
    · have hlt2 : peak_us.val < void_low_us.val := by scalar_tac
      simp [h1, h2]
      omega

/-- `classify_hold_us` never panics and always produces one of the three classes. -/
theorem classify_hold_never_panics
    (peak_us type_b_threshold_us void_low_us : Std.U64) :
    bimodal.classify_hold_us peak_us type_b_threshold_us void_low_us ⦃ c =>
      c = .TypeA ∨ c = .BimodalVoid ∨ c = .TypeB ⦄ := by
  unfold bimodal.classify_hold_us
  by_cases h1 : peak_us >= type_b_threshold_us
  · simp [h1]
  · by_cases h2 : peak_us >= void_low_us
    · simp [h1, h2]
    · simp [h1, h2]

/-- Cooldown monotonicity: once a bookmark has been recorded (`last_bookmark_unix_ns > 0`),
    `should_bookmark` never double-bookmarks any event before
    `last_bookmark_unix_ns + cooldown_ns`. -/
theorem should_bookmark_rejects_within_cooldown
    (event_unix_ns last_bookmark_unix_ns cooldown_ns peak_us threshold_us : Std.U64)
    (hlast : last_bookmark_unix_ns.val > 0)
    (hwithin : event_unix_ns.val < last_bookmark_unix_ns.val + cooldown_ns.val) :
    bimodal.should_bookmark event_unix_ns last_bookmark_unix_ns cooldown_ns peak_us threshold_us
      ⦃ b => b = false ⦄ := by
  unfold bimodal.should_bookmark
  by_cases hp : peak_us < threshold_us
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    have hne : ¬ (last_bookmark_unix_ns = 0#u64) := by scalar_tac
    simp only [hne, ↓reduceIte]
    by_cases hlt : event_unix_ns < last_bookmark_unix_ns
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      step as ⟨diff, hdiff⟩
      have : ¬ (diff >= cooldown_ns) := by scalar_tac
      simp [this]

/-- Threshold filter: holds strictly below `threshold_us` are never bookmarked. -/
theorem should_bookmark_rejects_below_threshold
    (event_unix_ns last_bookmark_unix_ns cooldown_ns peak_us threshold_us : Std.U64)
    (hbelow : peak_us.val < threshold_us.val) :
    bimodal.should_bookmark event_unix_ns last_bookmark_unix_ns cooldown_ns peak_us threshold_us
      ⦃ b => b = false ⦄ := by
  unfold bimodal.should_bookmark
  have hp : peak_us < threshold_us := by scalar_tac
  simp [hp]

/-- After the cooldown elapses (`event_unix_ns ≥ last_bookmark_unix_ns + cooldown_ns`),
    a qualifying hold (`peak_us ≥ threshold_us`) is accepted. -/
theorem should_bookmark_accepts_after_cooldown
    (event_unix_ns last_bookmark_unix_ns cooldown_ns peak_us threshold_us : Std.U64)
    (hlast : last_bookmark_unix_ns.val > 0)
    (hqual : peak_us.val ≥ threshold_us.val)
    (hafter : event_unix_ns.val ≥ last_bookmark_unix_ns.val + cooldown_ns.val) :
    bimodal.should_bookmark event_unix_ns last_bookmark_unix_ns cooldown_ns peak_us threshold_us
      ⦃ b => b = true ⦄ := by
  unfold bimodal.should_bookmark
  have hp : ¬ (peak_us < threshold_us) := by scalar_tac
  have hne : ¬ (last_bookmark_unix_ns = 0#u64) := by scalar_tac
  have hge : ¬ (event_unix_ns < last_bookmark_unix_ns) := by scalar_tac
  simp only [hp, hne, hge, ↓reduceIte]
  step as ⟨diff, hdiff⟩
  have : diff >= cooldown_ns := by scalar_tac
  simp [this]

/-- First qualifying event (`last_bookmark_unix_ns = 0`) is accepted iff `peak_us ≥ threshold_us`. -/
theorem should_bookmark_first_event
    (event_unix_ns cooldown_ns peak_us threshold_us : Std.U64) :
    bimodal.should_bookmark event_unix_ns 0#u64 cooldown_ns peak_us threshold_us
      ⦃ b => b = true ↔ peak_us.val ≥ threshold_us.val ⦄ := by
  unfold bimodal.should_bookmark
  by_cases hp : peak_us < threshold_us
  · simp [hp]
    scalar_tac
  · simp [hp]
    scalar_tac

/-- `should_bookmark` never panics for any inputs. -/
theorem should_bookmark_never_panics
    (event_unix_ns last_bookmark_unix_ns cooldown_ns peak_us threshold_us : Std.U64) :
    bimodal.should_bookmark event_unix_ns last_bookmark_unix_ns cooldown_ns peak_us threshold_us
      ⦃ _ => True ⦄ := by
  unfold bimodal.should_bookmark
  by_cases hp : peak_us < threshold_us
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases h0 : last_bookmark_unix_ns = 0#u64
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases hlt : event_unix_ns < last_bookmark_unix_ns
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        step*

/-- Pairwise sawtooth verifier soundness: returns `true` iff the implied release instants
    `ra = send_a + delay_a` and `rb = send_b + delay_b` (saturating) lie within
    `max_drain_window_us` of each other. -/
theorem verify_sawtooth_pair_spec
    (send_a_us delay_a_us send_b_us delay_b_us max_drain_window_us : Std.U64) :
    bimodal.verify_sawtooth_pair_us send_a_us delay_a_us send_b_us delay_b_us max_drain_window_us
      ⦃ b =>
        let ra := (send_a_us.saturating_add delay_a_us).val
        let rb := (send_b_us.saturating_add delay_b_us).val
        b = true ↔ (if ra ≥ rb then ra - rb else rb - ra) ≤ max_drain_window_us.val ⦄ := by
  unfold bimodal.verify_sawtooth_pair_us
  simp only [core.num.U64.saturating_add, lift]
  step*
  split_ifs
  · step*
  · exfalso; scalar_tac
  · exfalso; scalar_tac
  · step*

private theorem saturating_add_one_pos (x : Std.U64) :
    (x.saturating_add 1#u64).val ≥ 1 := by
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max]
  have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
  have h1 : (1#u64).bv.toNat = 1 := rfl
  have hx : x.bv.toNat < 18446744073709551616 := x.bv.isLt
  rw [h2, h1]
  omega

private theorem ite_ok {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (ok a : Result α) else ok b) = ok (if c then a else b) := by
  split_ifs <;> rfl

/-- Observing a probe preserves the release-interval invariant `min_release_us ≤ max_release_us`,
    encloses the new probe's release instant `send_us + delay_us`, increments `sample_count`
    (saturating at `u64::MAX`), and leaves `lost_count` unchanged. -/
theorem sawtooth_observe_bounds
    (self : bimodal.SawtoothVerifierCore) (send_us delay_us : Std.U64)
    (hinv : self.sample_count.val = 0 ∨ self.min_release_us.val ≤ self.max_release_us.val) :
    bimodal.SawtoothVerifierCore.observe self send_us delay_us ⦃ self' =>
      self'.sample_count.val ≥ 1 ∧
      self'.min_release_us.val ≤ self'.max_release_us.val ∧
      self'.min_release_us.val ≤ (send_us.saturating_add delay_us).val ∧
      (send_us.saturating_add delay_us).val ≤ self'.max_release_us.val ∧
      self'.lost_count = self.lost_count ⦄ := by
  unfold bimodal.SawtoothVerifierCore.observe
  simp only [core.num.U64.saturating_add, lift]
  have hinc := saturating_add_one_pos self.sample_count
  by_cases h0 : self.sample_count = 0#u64
  · simp [h0]
  · have hpos : self.sample_count.val > 0 := by scalar_tac
    have hle : self.min_release_us.val ≤ self.max_release_us.val := by
      rcases hinv with hz | hok
      · omega
      · exact hok
    simp only [h0, ↓reduceIte, ite_ok]
    step*
    split_ifs <;> scalar_tac

/-- `drain_window_us` returns `0` when empty and `max_release_us - min_release_us`
    whenever at least one probe has been observed with `min_release_us ≤ max_release_us`. -/
theorem sawtooth_drain_window_spec
    (self : bimodal.SawtoothVerifierCore)
    (hinv : self.sample_count.val = 0 ∨ self.min_release_us.val ≤ self.max_release_us.val) :
    bimodal.SawtoothVerifierCore.drain_window_us self ⦃ w =>
      (self.sample_count.val = 0 → w.val = 0) ∧
      (self.sample_count.val > 0 → w.val = self.max_release_us.val - self.min_release_us.val) ⦄ := by
  unfold bimodal.SawtoothVerifierCore.drain_window_us
  simp only [core.num.U64.saturating_sub]
  by_cases h0 : self.sample_count = 0#u64
  · simp [h0]
  · have hpos : self.sample_count.val > 0 := by scalar_tac
    have hle : self.min_release_us.val ≤ self.max_release_us.val := by
      rcases hinv with hz | hok
      · omega
      · exact hok
    simp only [h0, ↓reduceIte]
    simp
    constructor
    · intro hz; omega
    · intro _
      have hmax : self.max_release_us.bv.toNat < 2 ^ 64 := self.max_release_us.bv.isLt
      have hsub : self.max_release_us.bv.toNat - self.min_release_us.bv.toNat < 2 ^ 64 := by omega
      simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
      change (self.max_release_us.bv.toNat - self.min_release_us.bv.toNat) % 2 ^ 64 =
        self.max_release_us.bv.toNat - self.min_release_us.bv.toNat
      exact Nat.mod_eq_of_lt hsub

/-- Soundness of `is_zero_loss_sawtooth`: if it returns `true` under the invariant
    `sample_count = 0 ∨ min_release_us ≤ max_release_us`, then the event has at least
    `min_samples` probes, zero packet loss, and a drain window `≤ max_drain_window_us`. -/
theorem is_zero_loss_sawtooth_sound
    (self : bimodal.SawtoothVerifierCore) (min_samples max_drain_window_us : Std.U64)
    (hinv : self.sample_count.val = 0 ∨ self.min_release_us.val ≤ self.max_release_us.val) :
    bimodal.SawtoothVerifierCore.is_zero_loss_sawtooth self min_samples max_drain_window_us ⦃ b =>
      b = true →
        self.sample_count.val ≥ min_samples.val ∧
        self.lost_count.val = 0 ∧
        (self.sample_count.val > 0 →
          self.max_release_us.val - self.min_release_us.val ≤ max_drain_window_us.val) ⦄ := by
  unfold bimodal.SawtoothVerifierCore.is_zero_loss_sawtooth
  by_cases hc : self.sample_count >= min_samples
  · simp only [hc, ↓reduceIte]
    by_cases hl : self.lost_count = 0#u64
    · simp only [hl, ↓reduceIte]
      have hdw := sawtooth_drain_window_spec self hinv
      step with hdw as ⟨w, hw0, hwpos⟩
      intro hok
      have hwle : w.val ≤ max_drain_window_us.val := by scalar_tac
      refine ⟨?_, ?_, ?_⟩
      · scalar_tac
      · scalar_tac
      · intro hpos
        have := hwpos hpos
        omega
    · simp [hl]
  · simp [hc]

end SprinklerProofs.Bimodal
