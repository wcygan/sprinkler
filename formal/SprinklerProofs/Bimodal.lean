import Aeneas
import SprinklerCore

/-!
# Verified Bimodal Classifier, Cooldown Deduplication, Sawtooth Verifier & Watcher Coverage Proofs
(against Aeneas-extracted `sprinkler_core::bimodal`)

Proves:
1. Bimodal band partitioning (disjointness & exhaustiveness of `classify_hold_us`).
2. Passive-watcher dedup cooldown monotonicity (`should_bookmark` never double-bookmarks
   within the cooldown window and rejects holds below threshold).
3. Sawtooth buffering drain-window bounds (`verify_sawtooth_pair_us`,
   `SawtoothVerifierCore::observe`, `drain_window_us`, `is_zero_loss_sawtooth`).
4. Passive-watcher heartbeat cadence, monotonic source-idle tracking, stale-stream
   classification (`classify_periodic_heartbeat`, `classify_stream_health`), and
   compositional anti-spoofing / recovery theorems (`WatcherCoverageCore`).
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

/-- Exact characterization and panic-freedom of `should_emit_heartbeat`:
    returns `true` iff `interval_ns > 0`, `now_ns ≥ last_hb_ns`, and
    `now_ns - last_hb_ns ≥ interval_ns`. -/
@[step]
theorem should_emit_heartbeat_spec
    (last_hb_ns now_ns interval_ns : Std.U64) :
    bimodal.should_emit_heartbeat last_hb_ns now_ns interval_ns ⦃ b =>
      b = true ↔
        interval_ns.val > 0 ∧
        last_hb_ns.val ≤ now_ns.val ∧
        now_ns.val - last_hb_ns.val ≥ interval_ns.val ⦄ := by
  unfold bimodal.should_emit_heartbeat
  by_cases h0 : interval_ns = 0#u64
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hlt : now_ns < last_hb_ns
    · simp [hlt]
      scalar_tac
    · simp only [hlt, ↓reduceIte]
      step as ⟨diff, hdiff⟩
      scalar_tac

/-- Exact saturating-difference specification and panic-freedom of
    `compute_observation_lag_ns` (in Nat arithmetic, `observed - event`
    saturates at `0` when `observed ≤ event`). -/
theorem compute_observation_lag_ns_spec
    (event_unix_ns observed_unix_ns : Std.U64) :
    bimodal.compute_observation_lag_ns event_unix_ns observed_unix_ns ⦃ lag =>
      lag.val = observed_unix_ns.val - event_unix_ns.val ∧
      (observed_unix_ns.val ≤ event_unix_ns.val → lag.val = 0) ⦄ := by
  unfold bimodal.compute_observation_lag_ns
  simp only [core.num.U64.saturating_sub]
  simp
  have hmax : observed_unix_ns.bv.toNat < 2 ^ 64 := observed_unix_ns.bv.isLt
  have hsub : observed_unix_ns.bv.toNat - event_unix_ns.bv.toNat < 2 ^ 64 := by omega
  have hval : (observed_unix_ns.saturating_sub event_unix_ns).val =
      observed_unix_ns.val - event_unix_ns.val := by
    simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
    change (observed_unix_ns.bv.toNat - event_unix_ns.bv.toNat) % 2 ^ 64 =
      observed_unix_ns.bv.toNat - event_unix_ns.bv.toNat
    exact Nat.mod_eq_of_lt hsub
  omega

/-- Exact specification, panic-freedom, and unit scaling bound of
    `compute_observation_lag_ms`. -/
theorem compute_observation_lag_ms_spec
    (event_unix_ns observed_unix_ns : Std.U64) :
    bimodal.compute_observation_lag_ms event_unix_ns observed_unix_ns ⦃ lag_ms =>
      lag_ms.val = (observed_unix_ns.val - event_unix_ns.val) / 1000000 ∧
      lag_ms.val * 1000000 ≤ observed_unix_ns.val - event_unix_ns.val ⦄ := by
  unfold bimodal.compute_observation_lag_ms
  simp only [core.num.U64.saturating_sub, lift]
  step as ⟨q, hq⟩
  have hmax : observed_unix_ns.bv.toNat < 2 ^ 64 := observed_unix_ns.bv.isLt
  have hsub : observed_unix_ns.bv.toNat - event_unix_ns.bv.toNat < 2 ^ 64 := by omega
  have hval : (observed_unix_ns.saturating_sub event_unix_ns).val =
      observed_unix_ns.val - event_unix_ns.val := by
    simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
    change (observed_unix_ns.bv.toNat - event_unix_ns.bv.toNat) % 2 ^ 64 =
      observed_unix_ns.bv.toNat - event_unix_ns.bv.toNat
    exact Nat.mod_eq_of_lt hsub
  rw [hval] at hq
  omega

private theorem u64_saturating_sub_val (a b : Std.U64) :
    (a.saturating_sub b).val = a.val - b.val := by
  have hmax : a.bv.toNat < 2 ^ 64 := a.bv.isLt
  have hsub : a.bv.toNat - b.bv.toNat < 2 ^ 64 := by omega
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  change (a.bv.toNat - b.bv.toNat) % 2 ^ 64 = a.bv.toNat - b.bv.toNat
  exact Nat.mod_eq_of_lt hsub

private theorem saturating_add_one_ge (x : Std.U64) :
    (x.saturating_add 1#u64).val ≥ x.val ∧ (x.saturating_add 1#u64).val ≥ 1 := by
  have hpos := saturating_add_one_pos x
  refine ⟨?_, hpos⟩
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max]
  have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
  have h1 : (1#u64).bv.toNat = 1 := rfl
  have hx : x.bv.toNat < 18446744073709551616 := x.bv.isLt
  rw [h2, h1]
  omega

private theorem saturating_add_one_eq (x : Std.U64)
    (hlt : x.val < 18446744073709551615) :
    (x.saturating_add 1#u64).val = x.val + 1 := by
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max] at hlt ⊢
  have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
  have h1 : (1#u64).bv.toNat = 1 := rfl
  rw [h2, h1]
  omega

/-- Exact saturating-difference specification and panic-freedom of `stream_idle_ns`:
    returns `now_mono_ns - last_activity_mono_ns` (`0` when
    `now_mono_ns ≤ last_activity_mono_ns`). -/
@[step]
theorem stream_idle_ns_spec
    (last_activity_mono_ns now_mono_ns : Std.U64) :
    bimodal.stream_idle_ns last_activity_mono_ns now_mono_ns ⦃ idle =>
      idle.val = now_mono_ns.val - last_activity_mono_ns.val ∧
      (now_mono_ns.val ≤ last_activity_mono_ns.val → idle.val = 0) ⦄ := by
  unfold bimodal.stream_idle_ns
  simp only [core.num.U64.saturating_sub]
  simp
  have hval := u64_saturating_sub_val now_mono_ns last_activity_mono_ns
  omega

/-- Monotonic source-activity anchor (in ns) for `WatcherCoverageCore::source_idle_ns`:
    uses `last_source_advance_mono_ns` when `has_source_advance = true` and
    `last_source_advance_mono_ns ≥ connected_mono_ns`, otherwise `connected_mono_ns`. -/
abbrev sourceAnchorVal (self : bimodal.WatcherCoverageCore) : Nat :=
  if self.has_source_advance = true ∧
      self.last_source_advance_mono_ns.val ≥ self.connected_mono_ns.val then
    self.last_source_advance_mono_ns.val
  else
    self.connected_mono_ns.val

/-- Exact monotonic source-idle duration (in ns) computed by
    `WatcherCoverageCore::source_idle_ns`: `now_mono_ns - sourceAnchorVal self`. -/
abbrev sourceIdleVal (self : bimodal.WatcherCoverageCore) (now_mono_ns : Std.U64) : Nat :=
  now_mono_ns.val - sourceAnchorVal self

/-- Monotonic line-activity anchor (in ns) for `WatcherCoverageCore::line_idle_ns`:
    uses `last_line_mono_ns` when `has_line = true` and
    `last_line_mono_ns ≥ connected_mono_ns`, otherwise `connected_mono_ns`. -/
abbrev lineAnchorVal (self : bimodal.WatcherCoverageCore) : Nat :=
  if self.has_line = true ∧
      self.last_line_mono_ns.val ≥ self.connected_mono_ns.val then
    self.last_line_mono_ns.val
  else
    self.connected_mono_ns.val

/-- `WatcherCoverageCore::on_connect` never panics, advances `conn_gen` monotonically
    (`≥ prev` and `≥ 1`), records `connected_mono_ns = now_mono_ns`, returns the updated
    generation, and preserves all other fields. -/
theorem watcher_coverage_on_connect_spec
    (self : bimodal.WatcherCoverageCore) (now_mono_ns : Std.U64) :
    bimodal.WatcherCoverageCore.on_connect self now_mono_ns ⦃ (g, self') =>
      g = self'.conn_gen ∧
      self'.conn_gen.val ≥ self.conn_gen.val ∧
      self'.conn_gen.val ≥ 1 ∧
      self'.connected_mono_ns = now_mono_ns ∧
      self'.lines_read = self.lines_read ∧
      self'.holds_seen = self.holds_seen ∧
      self'.bookmarks_written = self.bookmarks_written ∧
      self'.heartbeats_written = self.heartbeats_written ∧
      self'.stale_heartbeats_written = self.stale_heartbeats_written ∧
      self'.source_advances = self.source_advances ∧
      self'.last_event_unix_ns = self.last_event_unix_ns ∧
      self'.last_line_mono_ns = self.last_line_mono_ns ∧
      self'.has_line = self.has_line ∧
      self'.last_source_advance_mono_ns = self.last_source_advance_mono_ns ∧
      self'.has_source_advance = self.has_source_advance ∧
      self'.last_hb_mono_ns = self.last_hb_mono_ns ∧
      self'.has_heartbeat = self.has_heartbeat ∧
      self'.lines_at_last_hb = self.lines_at_last_hb ∧
      self'.source_advances_at_last_hb = self.source_advances_at_last_hb ⦄ := by
  unfold bimodal.WatcherCoverageCore.on_connect
  simp only [core.num.U64.saturating_add, lift]
  have ⟨hge, hpos⟩ := saturating_add_one_ge self.conn_gen
  step*

/-- `WatcherCoverageCore::on_line` never panics, monotonically increments `lines_read`,
    records `last_line_mono_ns = now_mono_ns` and `has_line = true`, and leaves
    source-advance coverage state completely unchanged. -/
@[step]
theorem watcher_coverage_on_line_spec
    (self : bimodal.WatcherCoverageCore) (now_mono_ns : Std.U64) :
    bimodal.WatcherCoverageCore.on_line self now_mono_ns ⦃ self' =>
      self'.lines_read.val ≥ self.lines_read.val ∧
      self'.lines_read.val ≥ 1 ∧
      self'.last_line_mono_ns = now_mono_ns ∧
      self'.has_line = true ∧
      self'.conn_gen = self.conn_gen ∧
      self'.source_advances = self.source_advances ∧
      self'.source_advances_at_last_hb = self.source_advances_at_last_hb ∧
      self'.last_source_advance_mono_ns = self.last_source_advance_mono_ns ∧
      self'.has_source_advance = self.has_source_advance ∧
      self'.connected_mono_ns = self.connected_mono_ns ∧
      self'.last_event_unix_ns = self.last_event_unix_ns ⦄ := by
  unfold bimodal.WatcherCoverageCore.on_line
  simp only [core.num.U64.saturating_add, lift]
  have ⟨hge, hpos⟩ := saturating_add_one_ge self.lines_read
  step*

/-- `WatcherCoverageCore::observe_event_time` never panics, reports `advanced = true` iff
    `event_unix_ns > last_event_unix_ns`, maintains a monotonic high-water mark
    `last_event_unix_ns' = max last_event_unix_ns event_unix_ns`, and updates source-advance
    state strictly when `event_unix_ns` advances. -/
@[step]
theorem watcher_coverage_observe_event_time_monotone
    (self : bimodal.WatcherCoverageCore) (event_unix_ns now_mono_ns : Std.U64) :
    bimodal.WatcherCoverageCore.observe_event_time self event_unix_ns now_mono_ns
      ⦃ (advanced, self') =>
        (advanced = true ↔ event_unix_ns.val > self.last_event_unix_ns.val) ∧
        self'.last_event_unix_ns.val = max self.last_event_unix_ns.val event_unix_ns.val ∧
        self'.last_event_unix_ns.val ≥ self.last_event_unix_ns.val ∧
        self'.last_event_unix_ns.val ≥ event_unix_ns.val ∧
        self'.source_advances.val ≥ self.source_advances.val ∧
        (advanced = true →
          self'.source_advances = self.source_advances.saturating_add 1#u64 ∧
          self'.last_source_advance_mono_ns = now_mono_ns ∧
          self'.has_source_advance = true) ∧
        (advanced = false → self' = self) ∧
        self'.conn_gen = self.conn_gen ∧
        self'.connected_mono_ns = self.connected_mono_ns ∧
        self'.source_advances_at_last_hb = self.source_advances_at_last_hb ⦄ := by
  unfold bimodal.WatcherCoverageCore.observe_event_time
  simp only [core.num.U64.saturating_add, lift]
  have ⟨hge, _⟩ := saturating_add_one_ge self.source_advances
  by_cases hgt : event_unix_ns > self.last_event_unix_ns
  · have hgt' : event_unix_ns.val > self.last_event_unix_ns.val := by scalar_tac
    simp [hgt]
    omega
  · have hle' : event_unix_ns.val ≤ self.last_event_unix_ns.val := by scalar_tac
    simp [hgt]
    omega

/-- `WatcherCoverageCore::on_hold` never panics, increments `holds_seen` monotonically,
    maintains the high-water mark `last_event_unix_ns`, and advances source-marker tracking
    iff `event_unix_ns > last_event_unix_ns`. -/
theorem watcher_coverage_on_hold_spec
    (self : bimodal.WatcherCoverageCore) (event_unix_ns now_mono_ns : Std.U64) :
    bimodal.WatcherCoverageCore.on_hold self event_unix_ns now_mono_ns ⦃ self' =>
      self'.holds_seen.val ≥ self.holds_seen.val ∧
      self'.holds_seen.val ≥ 1 ∧
      self'.last_event_unix_ns.val = max self.last_event_unix_ns.val event_unix_ns.val ∧
      self'.source_advances.val ≥ self.source_advances.val ∧
      (event_unix_ns.val > self.last_event_unix_ns.val →
        self'.source_advances = self.source_advances.saturating_add 1#u64 ∧
        self'.last_source_advance_mono_ns = now_mono_ns ∧
        self'.has_source_advance = true) ∧
      (event_unix_ns.val ≤ self.last_event_unix_ns.val →
        self'.source_advances = self.source_advances ∧
        self'.last_source_advance_mono_ns = self.last_source_advance_mono_ns ∧
        self'.has_source_advance = self.has_source_advance) ∧
      self'.conn_gen = self.conn_gen ⦄ := by
  unfold bimodal.WatcherCoverageCore.on_hold
  simp only [core.num.U64.saturating_add, lift]
  have ⟨hge, hpos⟩ := saturating_add_one_ge self.holds_seen
  have ⟨hsge, _⟩ := saturating_add_one_ge self.source_advances
  by_cases hgt : event_unix_ns > self.last_event_unix_ns
  · have hgt' : event_unix_ns.val > self.last_event_unix_ns.val := by scalar_tac
    simp [hgt]
    refine ⟨hge, hpos, by omega, hsge, fun hle => by omega⟩
  · have hle' : event_unix_ns.val ≤ self.last_event_unix_ns.val := by scalar_tac
    simp [hgt]
    refine ⟨hge, hpos, by omega, fun h => by omega⟩

/-- `WatcherCoverageCore::on_bookmark` never panics and increments `bookmarks_written`
    monotonically. -/
theorem watcher_coverage_on_bookmark_spec (self : bimodal.WatcherCoverageCore) :
    bimodal.WatcherCoverageCore.on_bookmark self ⦃ self' =>
      self'.bookmarks_written.val ≥ self.bookmarks_written.val ∧
      self'.bookmarks_written.val ≥ 1 ∧
      self'.conn_gen = self.conn_gen ⦄ := by
  unfold bimodal.WatcherCoverageCore.on_bookmark
  simp only [core.num.U64.saturating_add, lift]
  have ⟨hge, hpos⟩ := saturating_add_one_ge self.bookmarks_written
  step*

/-- Exact characterization and panic-freedom of `WatcherCoverageCore::heartbeat_due`. -/
theorem watcher_coverage_heartbeat_due_spec
    (self : bimodal.WatcherCoverageCore) (now_mono_ns interval_ns : Std.U64) :
    bimodal.WatcherCoverageCore.heartbeat_due self now_mono_ns interval_ns ⦃ b =>
      b = true ↔
        interval_ns.val > 0 ∧
        (self.has_heartbeat = false ∨
          (self.last_hb_mono_ns.val ≤ now_mono_ns.val ∧
           now_mono_ns.val - self.last_hb_mono_ns.val ≥ interval_ns.val)) ⦄ := by
  unfold bimodal.WatcherCoverageCore.heartbeat_due
  by_cases h0 : interval_ns = 0#u64
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    cases hhb : self.has_heartbeat
    · simp
      scalar_tac
    · simp only [↓reduceIte]
      step as ⟨b, hb⟩
      simp only [hb, Bool.true_eq_false, false_or]

/-- `WatcherCoverageCore::lines_since_last_hb` never panics and returns the exact
    saturating delta `lines_read - lines_at_last_hb`. -/
theorem watcher_coverage_lines_since_last_hb_spec (self : bimodal.WatcherCoverageCore) :
    bimodal.WatcherCoverageCore.lines_since_last_hb self ⦃ d =>
      d.val = self.lines_read.val - self.lines_at_last_hb.val ⦄ := by
  unfold bimodal.WatcherCoverageCore.lines_since_last_hb
  simp only [core.num.U64.saturating_sub]
  simp
  exact u64_saturating_sub_val self.lines_read self.lines_at_last_hb

/-- `WatcherCoverageCore::source_advances_since_last_hb` never panics and returns the exact
    saturating delta `source_advances - source_advances_at_last_hb`. -/
theorem watcher_coverage_source_advances_since_last_hb_spec
    (self : bimodal.WatcherCoverageCore) :
    bimodal.WatcherCoverageCore.source_advances_since_last_hb self ⦃ d =>
      d.val = self.source_advances.val - self.source_advances_at_last_hb.val ⦄ := by
  unfold bimodal.WatcherCoverageCore.source_advances_since_last_hb
  simp only [core.num.U64.saturating_sub]
  simp
  exact u64_saturating_sub_val self.source_advances self.source_advances_at_last_hb

/-- `WatcherCoverageCore::source_idle_ns` never panics and measures monotonic elapsed time
    since `last_source_advance_mono_ns` when `has_source_advance = true` and
    `last_source_advance_mono_ns ≥ connected_mono_ns`, otherwise since `connected_mono_ns`. -/
@[step]
theorem watcher_coverage_source_idle_ns_spec
    (self : bimodal.WatcherCoverageCore) (now_mono_ns : Std.U64) :
    bimodal.WatcherCoverageCore.source_idle_ns self now_mono_ns ⦃ idle =>
      idle.val = sourceIdleVal self now_mono_ns ∧
      (self.has_source_advance = true ∧
          self.last_source_advance_mono_ns.val ≥ self.connected_mono_ns.val →
        idle.val = now_mono_ns.val - self.last_source_advance_mono_ns.val) ∧
      (self.has_source_advance = false ∨
          self.last_source_advance_mono_ns.val < self.connected_mono_ns.val →
        idle.val = now_mono_ns.val - self.connected_mono_ns.val) ⦄ := by
  unfold bimodal.WatcherCoverageCore.source_idle_ns
  cases hsa : self.has_source_advance
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨idle, hidle, _⟩
    simp only [sourceIdleVal, sourceAnchorVal, hsa, Bool.false_eq_true, false_and, ↓reduceIte,
      false_implies, true_or, true_implies, true_and]
    exact ⟨hidle, hidle⟩
  · simp only [↓reduceIte]
    by_cases hge : self.last_source_advance_mono_ns >= self.connected_mono_ns
    · have hge' : self.last_source_advance_mono_ns.val ≥ self.connected_mono_ns.val := by
        scalar_tac
      simp only [hge, ↓reduceIte]
      step as ⟨idle, hidle, _⟩
      simp only [sourceIdleVal, sourceAnchorVal, hsa, hge', and_self, ↓reduceIte, true_implies]
      refine ⟨hidle, hidle, fun h => ?_⟩
      rcases h with hf | hlt
      · exact Bool.noConfusion hf
      · omega
    · have hlt' : self.last_source_advance_mono_ns.val < self.connected_mono_ns.val := by
        scalar_tac
      simp only [hge, ↓reduceIte]
      step as ⟨idle, hidle, _⟩
      have hnot : ¬ (self.last_source_advance_mono_ns.val ≥ self.connected_mono_ns.val) := by
        omega
      simp only [sourceIdleVal, sourceAnchorVal, hsa, true_and, hnot, ↓reduceIte, false_implies]
      exact ⟨hidle, fun _ => hidle⟩

/-- `WatcherCoverageCore::line_idle_ns` never panics and measures monotonic elapsed time
    since `last_line_mono_ns` when `has_line = true` and
    `last_line_mono_ns ≥ connected_mono_ns`, otherwise since `connected_mono_ns`. -/
theorem watcher_coverage_line_idle_ns_spec
    (self : bimodal.WatcherCoverageCore) (now_mono_ns : Std.U64) :
    bimodal.WatcherCoverageCore.line_idle_ns self now_mono_ns ⦃ idle =>
      idle.val = now_mono_ns.val - lineAnchorVal self ∧
      (self.has_line = true ∧
          self.last_line_mono_ns.val ≥ self.connected_mono_ns.val →
        idle.val = now_mono_ns.val - self.last_line_mono_ns.val) ∧
      (self.has_line = false ∨
          self.last_line_mono_ns.val < self.connected_mono_ns.val →
        idle.val = now_mono_ns.val - self.connected_mono_ns.val) ⦄ := by
  unfold bimodal.WatcherCoverageCore.line_idle_ns
  cases hl : self.has_line
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨idle, hidle, _⟩
    simp only [lineAnchorVal, hl, Bool.false_eq_true, false_and, ↓reduceIte,
      false_implies, true_or, true_implies, true_and]
    exact ⟨hidle, hidle⟩
  · simp only [↓reduceIte]
    by_cases hge : self.last_line_mono_ns >= self.connected_mono_ns
    · have hge' : self.last_line_mono_ns.val ≥ self.connected_mono_ns.val := by scalar_tac
      simp only [hge, ↓reduceIte]
      step as ⟨idle, hidle, _⟩
      simp only [lineAnchorVal, hl, hge', and_self, ↓reduceIte, true_implies]
      refine ⟨hidle, hidle, fun h => ?_⟩
      rcases h with hf | hlt
      · exact Bool.noConfusion hf
      · omega
    · have hlt' : self.last_line_mono_ns.val < self.connected_mono_ns.val := by scalar_tac
      simp only [hge, ↓reduceIte]
      step as ⟨idle, hidle, _⟩
      have hnot : ¬ (self.last_line_mono_ns.val ≥ self.connected_mono_ns.val) := by omega
      simp only [lineAnchorVal, hl, true_and, hnot, ↓reduceIte, false_implies]
      exact ⟨hidle, fun _ => hidle⟩

/-- `WatcherCoverageCore::on_heartbeat` never panics, increments `heartbeats_written`
    monotonically, increments `stale_heartbeats_written` iff `is_stalled = true`, records
    `last_hb_mono_ns = now_mono_ns` and `has_heartbeat = true`, and snapshots
    `lines_at_last_hb := lines_read` and `source_advances_at_last_hb := source_advances`. -/
@[step]
theorem watcher_coverage_on_heartbeat_spec
    (self : bimodal.WatcherCoverageCore) (now_mono_ns : Std.U64) (is_stalled : Bool) :
    bimodal.WatcherCoverageCore.on_heartbeat self now_mono_ns is_stalled ⦃ self' =>
      self'.heartbeats_written.val ≥ self.heartbeats_written.val ∧
      self'.heartbeats_written.val ≥ 1 ∧
      (is_stalled = true →
        self'.stale_heartbeats_written = self.stale_heartbeats_written.saturating_add 1#u64 ∧
        self'.stale_heartbeats_written.val ≥ self.stale_heartbeats_written.val ∧
        self'.stale_heartbeats_written.val ≥ 1) ∧
      (is_stalled = false →
        self'.stale_heartbeats_written = self.stale_heartbeats_written) ∧
      self'.last_hb_mono_ns = now_mono_ns ∧
      self'.has_heartbeat = true ∧
      self'.lines_at_last_hb = self.lines_read ∧
      self'.source_advances_at_last_hb = self.source_advances ∧
      self'.source_advances = self.source_advances ∧
      self'.connected_mono_ns = self.connected_mono_ns ∧
      self'.last_source_advance_mono_ns = self.last_source_advance_mono_ns ∧
      self'.has_source_advance = self.has_source_advance ∧
      self'.conn_gen = self.conn_gen ⦄ := by
  unfold bimodal.WatcherCoverageCore.on_heartbeat
  simp only [core.num.U64.saturating_add, lift]
  have ⟨hge, hpos⟩ := saturating_add_one_ge self.heartbeats_written
  have ⟨hsge, hspos⟩ := saturating_add_one_ge self.stale_heartbeats_written
  cases is_stalled
  · simp [hge, hpos]
  · simp [hge, hpos, hsge, hspos]

/-- Exact characterization and panic-freedom of
    `WatcherCoverageCore::classify_periodic_heartbeat`:
    - returns `.Periodic` iff `source_advances > source_advances_at_last_hb` and either
      `freshness_deadline_ns = 0` or `sourceIdleVal self now_mono_ns < freshness_deadline_ns`;
    - returns `.Stalled` iff `source_advances ≤ source_advances_at_last_hb` or
      (`freshness_deadline_ns > 0` and `sourceIdleVal self now_mono_ns ≥ freshness_deadline_ns`). -/
@[step]
theorem classify_periodic_heartbeat_spec
    (self : bimodal.WatcherCoverageCore) (now_mono_ns freshness_deadline_ns : Std.U64) :
    bimodal.WatcherCoverageCore.classify_periodic_heartbeat self now_mono_ns freshness_deadline_ns
      ⦃ kind =>
        (kind = .Periodic ↔
          self.source_advances.val > self.source_advances_at_last_hb.val ∧
          (freshness_deadline_ns.val = 0 ∨
            sourceIdleVal self now_mono_ns < freshness_deadline_ns.val)) ∧
        (kind = .Stalled ↔
          self.source_advances.val ≤ self.source_advances_at_last_hb.val ∨
          (freshness_deadline_ns.val > 0 ∧
            sourceIdleVal self now_mono_ns ≥ freshness_deadline_ns.val)) ⦄ := by
  unfold bimodal.WatcherCoverageCore.classify_periodic_heartbeat
  by_cases hle : self.source_advances <= self.source_advances_at_last_hb
  · have hle' : self.source_advances.val ≤ self.source_advances_at_last_hb.val := by scalar_tac
    simp [hle]
    omega
  · have hgt' : self.source_advances.val > self.source_advances_at_last_hb.val := by scalar_tac
    simp only [hle, ↓reduceIte]
    by_cases hd : freshness_deadline_ns > 0#u64
    · have hd' : freshness_deadline_ns.val > 0 := by scalar_tac
      simp only [hd, ↓reduceIte]
      step as ⟨idle, hidle, _, _⟩
      by_cases hst : idle >= freshness_deadline_ns
      · have hst' : idle.val ≥ freshness_deadline_ns.val := by scalar_tac
        simp [hst]
        omega
      · have hlt' : idle.val < freshness_deadline_ns.val := by scalar_tac
        simp [hst]
        omega
    · have hd0 : freshness_deadline_ns.val = 0 := by scalar_tac
      simp [hd]
      omega

/-- Headline safety theorem (Fix 3 — silent & dot-only keepalive streams):
    whenever no strictly advancing source timestamp has been observed since the last heartbeat
    (`source_advances ≤ source_advances_at_last_hb`), `classify_periodic_heartbeat` MUST return
    `.Stalled` and NEVER `.Periodic`, regardless of `lines_read`, `has_line`, or
    `freshness_deadline_ns`. -/
theorem stalled_without_source_advance_never_periodic
    (self : bimodal.WatcherCoverageCore) (now_mono_ns freshness_deadline_ns : Std.U64)
    (hno_adv : self.source_advances.val ≤ self.source_advances_at_last_hb.val) :
    bimodal.WatcherCoverageCore.classify_periodic_heartbeat self now_mono_ns freshness_deadline_ns
      ⦃ kind => kind = .Stalled ∧ kind ≠ .Periodic ⦄ := by
  step as ⟨kind, _, hst⟩
  have hk : kind = .Stalled := hst.mpr (Or.inl hno_adv)
  exact ⟨hk, by rw [hk]; intro h; cases h⟩

/-- Headline safety theorem (Fix 3 — freshness deadline expiry):
    whenever `freshness_deadline_ns > 0` and `sourceIdleVal self now_mono_ns ≥ freshness_deadline_ns`,
    `classify_periodic_heartbeat` MUST return `.Stalled` and NEVER `.Periodic`, even if
    `source_advances > source_advances_at_last_hb`. -/
theorem stalled_after_freshness_deadline_never_periodic
    (self : bimodal.WatcherCoverageCore) (now_mono_ns freshness_deadline_ns : Std.U64)
    (hdeadline : freshness_deadline_ns.val > 0)
    (hstale : sourceIdleVal self now_mono_ns ≥ freshness_deadline_ns.val) :
    bimodal.WatcherCoverageCore.classify_periodic_heartbeat self now_mono_ns freshness_deadline_ns
      ⦃ kind => kind = .Stalled ∧ kind ≠ .Periodic ⦄ := by
  step as ⟨kind, _, hst⟩
  have hk : kind = .Stalled := hst.mpr (Or.inr ⟨hdeadline, hstale⟩)
  exact ⟨hk, by rw [hk]; intro h; cases h⟩

/-- Compositional 2-step state-machine safety theorem:
    after emitting a heartbeat (`on_heartbeat self now1 is_stalled`), `source_advances` equals
    `source_advances_at_last_hb`, so any subsequent `classify_periodic_heartbeat` with zero
    intervening advancing source timestamps MUST return `.Stalled` (never `.Periodic`). -/
theorem on_heartbeat_then_no_advance_forces_stalled
    (self : bimodal.WatcherCoverageCore) (now1 now2 deadline : Std.U64) (is_stalled : Bool) :
    (do
      let self' ← bimodal.WatcherCoverageCore.on_heartbeat self now1 is_stalled
      let kind ← bimodal.WatcherCoverageCore.classify_periodic_heartbeat self' now2 deadline
      ok (self', kind)) ⦃ (self', kind) =>
        self'.source_advances = self'.source_advances_at_last_hb ∧
        kind = .Stalled ∧
        kind ≠ .Periodic ⦄ := by
  step as ⟨self', _, _, _, _, _, _, _, hsnap, hadv, _, _, _, _⟩
  step as ⟨kind, _, hst⟩
  have heq : self'.source_advances = self'.source_advances_at_last_hb := by rw [hadv, hsnap]
  have hk : kind = .Stalled := hst.mpr (Or.inl (by rw [heq]))
  exact ⟨heq, hk, by rw [hk]; intro h; cases h⟩

/-- Compositional anti-spoofing theorem (Fix 3 — dot-only `.` keepalive lines):
    receiving a keepalive line (`on_line`) after a heartbeat updates `lines_read` and
    `has_line`, but does not advance `source_advances`, so `classify_periodic_heartbeat`
    still MUST return `.Stalled` (never `.Periodic`). -/
theorem on_heartbeat_then_on_line_forces_stalled
    (self : bimodal.WatcherCoverageCore)
    (hb_mono_ns line_mono_ns now_mono_ns deadline : Std.U64) (is_stalled : Bool) :
    (do
      let s1 ← bimodal.WatcherCoverageCore.on_heartbeat self hb_mono_ns is_stalled
      let s2 ← bimodal.WatcherCoverageCore.on_line s1 line_mono_ns
      let kind ← bimodal.WatcherCoverageCore.classify_periodic_heartbeat s2 now_mono_ns deadline
      ok (s2, kind)) ⦃ (s2, kind) =>
        s2.has_line = true ∧
        s2.lines_read.val ≥ 1 ∧
        s2.source_advances = s2.source_advances_at_last_hb ∧
        kind = .Stalled ∧
        kind ≠ .Periodic ⦄ := by
  step as ⟨s1, _, _, _, _, _, _, _, hsnap1, hadv1, _, _, _, _⟩
  step as ⟨s2, _, hlines2, _, hhas2, _, hadv2, hsnap2, _, _, _, _⟩
  step as ⟨kind, _, hst⟩
  have heq : s2.source_advances = s2.source_advances_at_last_hb := by
    rw [hadv2, hsnap2, hadv1, hsnap1]
  have hk : kind = .Stalled := hst.mpr (Or.inl (by rw [heq]))
  exact ⟨hhas2, hlines2, heq, hk, by rw [hk]; intro h; cases h⟩

/-- Inductive anti-spoofing step: from any state with
    `source_advances ≤ source_advances_at_last_hb`, calling `on_line` alone preserves
    `source_advances ≤ source_advances_at_last_hb` and leaves
    `classify_periodic_heartbeat = .Stalled`. -/
theorem on_line_without_source_advance_remains_stalled
    (self : bimodal.WatcherCoverageCore)
    (line_mono_ns now_mono_ns deadline : Std.U64)
    (hno_adv : self.source_advances.val ≤ self.source_advances_at_last_hb.val) :
    (do
      let s' ← bimodal.WatcherCoverageCore.on_line self line_mono_ns
      let kind ← bimodal.WatcherCoverageCore.classify_periodic_heartbeat s' now_mono_ns deadline
      ok (s', kind)) ⦃ (s', kind) =>
        s'.source_advances.val ≤ s'.source_advances_at_last_hb.val ∧
        kind = .Stalled ∧
        kind ≠ .Periodic ⦄ := by
  step as ⟨s', _, _, _, _, _, hadv, hsnap, _, _, _, _⟩
  step as ⟨kind, _, hst⟩
  have hle : s'.source_advances.val ≤ s'.source_advances_at_last_hb.val := by
    rw [hadv, hsnap]
    exact hno_adv
  have hk : kind = .Stalled := hst.mpr (Or.inl hle)
  exact ⟨hle, hk, by rw [hk]; intro h; cases h⟩

/-- Positive recovery theorem (Fix 3):
    when a strictly newer source event timestamp arrives (`event_unix_ns > last_event_unix_ns`)
    without saturating `source_advances` (`source_advances < u64::MAX`), with
    `source_advances ≥ source_advances_at_last_hb` and `now_mono_ns ≥ connected_mono_ns`,
    `observe_event_time` returns `(true, self')` and `classify_periodic_heartbeat` at
    `now_mono_ns` returns `.Periodic` for any `freshness_deadline_ns`. -/
theorem observe_event_time_advance_enables_periodic
    (self : bimodal.WatcherCoverageCore)
    (event_unix_ns now_mono_ns freshness_deadline_ns : Std.U64)
    (hevent : event_unix_ns.val > self.last_event_unix_ns.val)
    (hnof : self.source_advances.val < 18446744073709551615)
    (hmono_adv : self.source_advances.val ≥ self.source_advances_at_last_hb.val)
    (hconn : now_mono_ns.val ≥ self.connected_mono_ns.val) :
    (do
      let (advanced, self') ←
        bimodal.WatcherCoverageCore.observe_event_time self event_unix_ns now_mono_ns
      let kind ←
        bimodal.WatcherCoverageCore.classify_periodic_heartbeat self' now_mono_ns
          freshness_deadline_ns
      ok (advanced, self', kind)) ⦃ (advanced, self', kind) =>
        advanced = true ∧
        self'.source_advances.val = self.source_advances.val + 1 ∧
        self'.last_event_unix_ns = event_unix_ns ∧
        self'.has_source_advance = true ∧
        self'.last_source_advance_mono_ns = now_mono_ns ∧
        kind = .Periodic ⦄ := by
  step as ⟨advanced, self', hadv_iff, hmax_ev, _, _, _, htrue_upd, _, _, hconn', hsnap'⟩
  have hadv : advanced = true := hadv_iff.mpr hevent
  have ⟨hsa_eq, hlast_mono, hhas_adv⟩ := htrue_upd hadv
  have hsa_val : self'.source_advances.val = self.source_advances.val + 1 := by
    rw [hsa_eq]
    exact saturating_add_one_eq self.source_advances hnof
  have hev_eq : self'.last_event_unix_ns = event_unix_ns := by
    apply UScalar.eq_of_val_eq
    omega
  step as ⟨kind, hper, _⟩
  have hidle0 : sourceIdleVal self' now_mono_ns = 0 := by
    simp only [sourceIdleVal, sourceAnchorVal, hhas_adv, hlast_mono, hconn', true_and, hconn,
      ↓reduceIte]
    omega
  have hk : kind = .Periodic := by
    apply hper.mpr
    refine ⟨?_, ?_⟩
    · rw [hsa_val, hsnap']
      omega
    · rw [hidle0]
      omega
  exact ⟨hadv, hsa_val, hev_eq, hhas_adv, hlast_mono, hk⟩

/-- Exact characterization and panic-freedom of `WatcherCoverageCore::classify_stream_health`:
    - returns `.Stalled` iff either the freshness deadline expired
      (`freshness_deadline_ns > 0 ∧ sourceIdleVal self now_mono_ns ≥ freshness_deadline_ns`)
      or a heartbeat has already been emitted with zero source advances observed
      (`has_source_advance = false ∧ has_heartbeat = true ∧ source_advances = source_advances_at_last_hb`);
    - returns `.Active` otherwise. -/
@[step]
theorem classify_stream_health_spec
    (self : bimodal.WatcherCoverageCore) (now_mono_ns freshness_deadline_ns : Std.U64) :
    bimodal.WatcherCoverageCore.classify_stream_health self now_mono_ns freshness_deadline_ns
      ⦃ health =>
        (health = .Stalled ↔
          (freshness_deadline_ns.val > 0 ∧
            sourceIdleVal self now_mono_ns ≥ freshness_deadline_ns.val) ∨
          (self.has_source_advance = false ∧
            self.has_heartbeat = true ∧
            self.source_advances = self.source_advances_at_last_hb)) ∧
        (health = .Active ↔
          (freshness_deadline_ns.val = 0 ∨
            sourceIdleVal self now_mono_ns < freshness_deadline_ns.val) ∧
          (self.has_source_advance = true ∨
            self.has_heartbeat = false ∨
            self.source_advances ≠ self.source_advances_at_last_hb)) ⦄ := by
  unfold bimodal.WatcherCoverageCore.classify_stream_health
  by_cases hd : freshness_deadline_ns > 0#u64
  · have hd' : freshness_deadline_ns.val > 0 := by scalar_tac
    simp only [hd, ↓reduceIte]
    step as ⟨idle, hidle, _, _⟩
    by_cases hst : idle >= freshness_deadline_ns
    · have hst' : idle.val ≥ freshness_deadline_ns.val := by scalar_tac
      simp [hst]
      omega
    · have hlt' : idle.val < freshness_deadline_ns.val := by scalar_tac
      simp only [hst, ↓reduceIte]
      cases hsa : self.has_source_advance
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hhb : self.has_heartbeat
        · simp
          omega
        · simp only [↓reduceIte]
          by_cases heq : self.source_advances = self.source_advances_at_last_hb
          · simp [heq]
          · simp [heq]
            omega
      · simp
        omega
  · have hd0 : freshness_deadline_ns.val = 0 := by scalar_tac
    simp only [hd, ↓reduceIte]
    cases hsa : self.has_source_advance
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hhb : self.has_heartbeat
      · simp
        omega
      · simp only [↓reduceIte]
        by_cases heq : self.source_advances = self.source_advances_at_last_hb
        · simp [heq]
        · simp [heq]
          omega
    · simp
      omega

end SprinklerProofs.Bimodal
