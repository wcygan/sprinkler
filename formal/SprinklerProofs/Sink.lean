import Aeneas
import SprinklerCore

/-!
# Verified Sink State-Machine Proofs (against Aeneas-extracted `sprinkler_core::sink`)

Proves panic-freedom, `MissingWindow` capacity bounds, `on_invalid_magic` accounting,
in-order sequence progression, `--multi-session` reset behavior, and `BurstTrackerCore.flush`
semantics directly on the Rust MIR extracted from `crates/sprinkler-core/src/sink.rs`.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Sink

@[step]
theorem missing_window_insert_spec (mw : sink.MissingWindow) (seq : Std.U64)
    (hinv : mw.len.val ≤ 1024) :
    sink.MissingWindow.insert mw seq ⦃ (inserted, mw') =>
      mw'.len.val ≤ 1024 ∧
      (inserted = true ↔ mw.len.val < 1024) ⦄ := by
  unfold sink.MissingWindow.insert
  simp only [sink.MISSING_WINDOW_CAP]
  step*

@[step]
theorem missing_window_clear_spec (mw : sink.MissingWindow) :
    sink.MissingWindow.clear mw ⦃ mw' => mw'.len = 0#usize ⦄ := by
  unfold sink.MissingWindow.clear
  step*

theorem on_invalid_magic_spec (st : sink.SinkSeqState) :
    sink.SinkSeqState.on_invalid_magic st ⦃ st' =>
      st'.received = st.received.saturating_add 1#u64 ∧
      st'.invalid_magic = st.invalid_magic.saturating_add 1#u64 ∧
      st'.missing = st.missing ∧
      st'.out_of_order = st.out_of_order ⦄ := by
  unfold sink.SinkSeqState.on_invalid_magic
  simp only [core.num.U64.saturating_add, lift]
  step*

theorem on_stamped_first_packet (st : sink.SinkSeqState) (seq tx_ns : Std.U64)
    (multi_session : Bool) (raw_rx_gap_ns : Option Std.U64)
    (hnone : st.highest_seq = none) :
    sink.SinkSeqState.on_stamped st seq tx_ns multi_session raw_rx_gap_ns ⦃ ((outcome, tx_gap), st') =>
      outcome = .FirstPacket ∧
      tx_gap = none ∧
      st'.received = st.received.saturating_add 1#u64 ∧
      st'.highest_seq = some seq ∧
      st'.missing = st.missing ∧
      st'.out_of_order = st.out_of_order ⦄ := by
  unfold sink.SinkSeqState.on_stamped sink.should_reset_session
  simp only [hnone, core.num.U64.saturating_add, lift]
  cases multi_session <;> step*

theorem on_stamped_inorder (st : sink.SinkSeqState) (hi seq tx_ns : Std.U64)
    (raw_rx_gap_ns : Option Std.U64)
    (hhi : st.highest_seq = some hi)
    (hlt : hi.val < 18446744073709551615)
    (hnext : seq.val = hi.val + 1) :
    sink.SinkSeqState.on_stamped st seq tx_ns false raw_rx_gap_ns ⦃ ((outcome, _), st') =>
      outcome = .InOrder ∧
      st'.received = st.received.saturating_add 1#u64 ∧
      st'.highest_seq = some seq ∧
      st'.missing = st.missing ∧
      st'.out_of_order = st.out_of_order ⦄ := by
  unfold sink.SinkSeqState.on_stamped sink.should_reset_session
  simp only [hhi, Bool.false_eq_true, ↓reduceIte,
    core.num.U64.saturating_add, core.num.U64.saturating_sub, lift]
  have hlt' : hi < core.num.U64.MAX := by
    unfold core.num.U64.MAX
    change hi.val < U64.rMax % 2 ^ 64
    have : U64.rMax = 18446744073709551615 := by decide
    omega
  have hsat : UScalar.saturating_add hi 1#u64 = seq := by
    apply UScalar.eq_of_val_eq
    have h1 : (UScalar.saturating_add hi 1#u64).val = hi.val + 1 := by
      simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max] at hlt ⊢
      have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
      have h1v : (1#u64).bv.toNat = 1 := rfl
      rw [h2, h1v]
      omega
    omega
  simp only [hlt', hsat, ↓reduceIte]
  cases st.last_tx_ns <;> step*

theorem on_stamped_multi_session_reset (st : sink.SinkSeqState) (hi tx_ns : Std.U64)
    (raw_rx_gap_ns : Option Std.U64)
    (hhi : st.highest_seq = some hi)
    (hge : hi.val ≥ 64) :
    sink.SinkSeqState.on_stamped st 0#u64 tx_ns true raw_rx_gap_ns ⦃ ((outcome, tx_gap), st') =>
      outcome = .SessionReset hi ∧
      tx_gap = none ∧
      st'.session_resets = st.session_resets.saturating_add 1#u64 ∧
      st'.highest_seq = some 0#u64 ∧
      st'.missing_window.len = 0#usize ∧
      st'.out_of_order = st.out_of_order ⦄ := by
  unfold sink.SinkSeqState.on_stamped sink.should_reset_session
  simp only [hhi, ↓reduceIte, sink.SESSION_RESET_MIN_HI, sink.SESSION_RESET_IDLE_NS,
    core.num.U64.saturating_add, core.option.Option.unwrap_or, lift]
  have hge' : hi ≥ 64#u64 := by scalar_tac
  cases raw_rx_gap_ns <;> simp only [hge', ↓reduceIte] <;> step*

@[step]
theorem burst_tracker_flush_spec (bt : sink.BurstTrackerCore) :
    sink.BurstTrackerCore.flush bt ⦃ (rec, bt') =>
      bt'.active = false ∧
      bt'.count = 0#u64 ∧
      (rec.isSome = true ↔ bt.active = true ∧ bt.count.val ≥ 3) ⦄ := by
  unfold sink.BurstTrackerCore.flush sink.BurstTrackerCore.new
  cases hact : bt.active
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step*
  · simp only [↓reduceIte]
    by_cases hc : bt.count ≥ 3#u64
    · simp only [hc, ↓reduceIte]
      step*
    · simp only [hc, ↓reduceIte]
      step*

/-- Complete transition specification for `BurstTrackerCore.observe`:
    never panics, opens a new burst (`count = 2`) on the first compressed gap,
    increments `count` on consecutive compressed gaps, and flushes cleanly when
    a normal gap (`gap_ns ≥ threshold_ns`) ends an active burst. -/
theorem burst_tracker_observe_spec
    (bt : sink.BurstTrackerCore) (gap_ns threshold_ns : Std.U64)
    (prev_seq cur_seq : Option Std.U64) (prev_t_ns cur_t_ns prev_unix_ns : Std.U64)
    (prev_tx_ns cur_tx_ns : Option Std.U64) :
    sink.BurstTrackerCore.observe bt gap_ns threshold_ns prev_seq cur_seq
      prev_t_ns cur_t_ns prev_unix_ns prev_tx_ns cur_tx_ns ⦃ (rec, bt') =>
      if gap_ns < threshold_ns then
        rec = none ∧ bt'.active = true ∧
        (if bt.active then bt'.count = bt.count.saturating_add 1#u64 else bt'.count = 2#u64)
      else
        bt'.active = false ∧
        (rec.isSome = true ↔ bt.active = true ∧ bt.count.val ≥ 3) ⦄ := by
  unfold sink.BurstTrackerCore.observe
  simp only [core.num.U64.saturating_add, lift]
  by_cases hlt : gap_ns < threshold_ns
  · simp only [hlt, ↓reduceIte]
    cases hact : bt.active <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step*
  · simp only [hlt, ↓reduceIte]
    cases hact : bt.active <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step*

/-- Large gap-skip (`seq > hi + 1` with `gap > 1024`): skips inserting into `missing_window`
    (preserving `st.missing_window` unchanged without overflowing capacity), advances
    `highest_seq` to `seq`, increments `received` by 1 and `missing` by `gap`, and leaves
    `out_of_order` unchanged. -/
theorem on_stamped_large_gap_skip (st : sink.SinkSeqState) (hi seq tx_ns : Std.U64)
    (raw_rx_gap_ns : Option Std.U64)
    (hhi : st.highest_seq = some hi)
    (hgap_gt : seq.val > hi.val + 1025) :
    sink.SinkSeqState.on_stamped st seq tx_ns false raw_rx_gap_ns ⦃ ((outcome, _), st') =>
      ∃ first last gap,
        outcome = .GapSkipped first last gap ∧
        first.val = hi.val + 1 ∧
        last.val = seq.val - 1 ∧
        gap.val = seq.val - hi.val - 1 ∧
        st'.received = st.received.saturating_add 1#u64 ∧
        st'.missing = st.missing.saturating_add gap ∧
        st'.highest_seq = some seq ∧
        st'.missing_window = st.missing_window ∧
        st'.out_of_order = st.out_of_order ⦄ := by
  unfold sink.SinkSeqState.on_stamped sink.should_reset_session
  simp only [hhi, Bool.false_eq_true, ↓reduceIte, sink.MISSING_WINDOW_CAP,
    core.num.U64.saturating_add, core.num.U64.saturating_sub, lift]
  have hne : seq ≠ UScalar.saturating_add hi 1#u64 := by
    intro heq
    have hsat_val : (UScalar.saturating_add hi 1#u64).val ≤ hi.val + 1 := by
      simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max]
      have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
      have h1v : (1#u64).bv.toNat = 1 := rfl
      rw [h2, h1v]
      omega
    have : seq.val = (UScalar.saturating_add hi 1#u64).val := congrArg UScalar.val heq
    omega
  have hgt : seq > hi := by scalar_tac
  have hcap : (UScalar.cast UScalarTy.U64 1024#usize).val = 1024 := by
    have h1024 : (1024#usize).val = 1024 := by scalar_tac
    simp only [UScalar.cast, UScalar.val, BitVec.zeroExtend, BitVec.toNat_setWidth] at h1024 ⊢
    rw [h1024]; rfl
  cases st.last_tx_ns <;> step*

end SprinklerProofs.Sink
